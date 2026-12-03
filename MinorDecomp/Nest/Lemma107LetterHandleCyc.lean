module

public import MinorDecomp.Nest.Lemma107LetterHandleLayers
public import MinorDecomp.Nest.Lemma107LetterHandleRun
import all MinorDecomp.Nest.PlanarLayersMixed
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate

/-!
# The level cycles of a handle exist

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) draws the level cycles of a
handle from the middles of four paths and four arcs of a cycle (`LetterHandleCycles`). Here we build
them, as for a crosscap (`letterCrossCycles_exists`).

Around the cycle of level `i` the radial paths meet it in the order of `letterHandleAll`: the `X`
radial paths of `A`, those of `B`, the `Y` radial paths of `A` backwards, those of `B` backwards,
and the gap radial paths (`lemma_10_3_part2_order`). With paths `a = 2 + i` and `b = 8n - 3 - i`,
the eight contacts used by the cycle come in the order

`XA(a) < XA(b) < XB(a) < XB(b) < YA(b) < YA(a) < YB(b) < YB(a)`.

The four arcs run from `XA(b)` to `XB(a)`, from `XB(b)` to `YA(b)`, from `YA(a)` to `YB(b)`, and
from `YB(a)` around to `XA(a)`. So the arcs are disjoint, and each holds exactly two of the eight
contacts, its ends.

To see that the eight parts of the cycle meet only at their ends, we give each part a range of
places on the cycle and, for a middle, its path. A point of a part other than its last point lies
on the cycle only at a place in the range of the part, and off the cycle only on the path of the
part. The ranges are disjoint and the paths are distinct.
-/

namespace MinorDecomp

@[expose] public section

set_option maxHeartbeats 2000000 in
/-- **The level cycles of a handle exist** (`ABA^RB^R`, Lemma 10.7). The input is
that of `letterCrossCycles_exists` for two families, with the radial paths around the society in the
order of `letterHandleAll`. For each level we take the contacts of all radial paths with the cycle
in order (`lemma_10_3_part2_order`), the middles of the four paths at the cycle
(`railMiddleAtRing_mixed`), and the four arcs of the cycle between them. -/
theorem letterHandleCycles_exists {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s n : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {g : Fin s} (hg_room : g.1 + 3 * n + 3 < s)
    (rc : RingCropData T hR arcChoice hN g)
    (radX radY : Fin 2 → Fin (8 * n) → Path)
    (hRadX_orth : ∀ φ (k : Fin (8 * n)), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX φ k))
    (hRadY_orth : ∀ φ (k : Fin (8 * n)), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY φ k))
    (bx by_ : Fin 2 → Fin (8 * n) → ℕ)
    (hbx : ∀ φ k, bx φ k + 1 < (radX φ k).verts.length)
    (hby : ∀ φ k, by_ φ k + 1 < (radY φ k).verts.length)
    (hbx_Cg : ∀ φ k, (radX φ k).verts[bx φ k]'(Nat.lt_of_succ_lt (hbx φ k)) ∈ (C g).verts)
    (hby_Cg : ∀ φ k, (radY φ k).verts[by_ φ k]'(Nat.lt_of_succ_lt (hby φ k)) ∈ (C g).verts)
    (E_rect : Fin 2 → Set ℕ)
    (hbx_E : ∀ φ (k : Fin (8 * n)), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ ((radX φ k).subpath 0 (bx φ k)).edges,
        e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect φ)
    (hby_E : ∀ φ (k : Fin (8 * n)), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ ((radY φ k).subpath 0 (by_ φ k)).edges,
        e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect φ)
    (railSub : Fin 2 → Fin (8 * n) → Path)
    (hrailSub_path : ∀ φ k, (railSub φ k).IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n}
      {e | e < rc.S_g.graph.m})
    (hrailSub_proper : ∀ φ k, ∀ v ∈ (railSub φ k).inner, v ∉ rc.S_g.sites)
    (hrailSub_first : ∀ φ k, rc.emb.vEmb (railSub φ k).first =
      (radX φ k).verts[bx φ k]'(Nat.lt_of_succ_lt (hbx φ k)))
    (hrailSub_last : ∀ φ k, rc.emb.vEmb (railSub φ k).last =
      (radY φ k).verts[by_ φ k]'(Nat.lt_of_succ_lt (hby φ k)))
    (hrailSub_Erect : ∀ φ (k : Fin (8 * n)), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ (rc.emb.pushPath (railSub φ k)).edges, e ∈ E_rect φ)
    (hbx_disj_self : ∀ φ k, ∀ v ∈ ((radX φ k).subpath 0 (bx φ k)).verts,
      v ∈ (rc.emb.pushPath (railSub φ k)).verts →
        v = (radX φ k).verts[bx φ k]'(Nat.lt_of_succ_lt (hbx φ k)))
    (hby_disj_self : ∀ φ k, ∀ v ∈ ((radY φ k).subpath 0 (by_ φ k)).verts,
      v ∈ (rc.emb.pushPath (railSub φ k)).verts →
        v = (radY φ k).verts[by_ φ k]'(Nat.lt_of_succ_lt (hby φ k)))
    (hfull_disj : ∀ φ ψ (k₁ k₂ : Fin (8 * n)), (φ ≠ ψ ∨ k₁ ≠ k₂) →
      Disjoint {v | v ∈ (letterMid (radX φ k₁) 0 (bx φ k₁) (rc.emb.pushPath (railSub φ k₁))
        (radY φ k₁) 0 (by_ φ k₁)).verts}
        {v | v ∈ (letterMid (radX ψ k₂) 0 (bx ψ k₂) (rc.emb.pushPath (railSub ψ k₂))
          (radY ψ k₂) 0 (by_ ψ k₂)).verts})
    {gG : ℕ} (radG : Fin gG → Path)
    (hG_orth : ∀ j : Fin gG, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG j))
    (hAll_disj : ∀ a b : Fin (letterHandleAll radX radY radG).length, a ≠ b →
      Disjoint {v | v ∈ (letterHandleAll radX radY radG)[a].verts}
        {v | v ∈ (letterHandleAll radX radY radG)[b].verts})
    (hAll_cyc : CyclicSublist ((letterHandleAll radX radY radG).map Path.first) S.sites) :
    Nonempty (LetterHandleCycles T hR arcChoice hn hN hg_room rc radX radY bx by_ hbx hby
      (fun φ k => rc.emb.pushPath (railSub φ k)) E_rect radG) := by
  classical
  let fullRail (φ : Fin 2) (k : Fin (8 * n)) : Path :=
    letterMid (radX φ k) 0 (bx φ k) (rc.emb.pushPath (railSub φ k)) (radY φ k) 0 (by_ φ k)
  -- The radial paths in the order of `letterHandleAll`.
  let K := 4 * (8 * n) + gG
  have hK_pos : 0 < K := by wr_omega
  have hall_len : (letterHandleAll radX radY radG).length = K := letterHandleAll_length _ _ _
  let R_all : Fin K → Path := fun t => (letterHandleAll radX radY radG)[t.1]'(hall_len.symm ▸ t.2)
  have hget : ∀ (a b : ℕ) (ha : a < (letterHandleAll radX radY radG).length)
      (hb : b < (letterHandleAll radX radY radG).length), a = b →
      (letterHandleAll radX radY radG)[a]'ha = (letterHandleAll radX radY radG)[b]'hb := by
    intros
    subst_vars
    rfl
  let idxX (φ : Fin 2) (k : Fin (8 * n)) : Fin K := ⟨φ.1 * (8 * n) + k.1, by
    have := k.2; have : φ.1 * (8 * n) ≤ 1 * (8 * n) := Nat.mul_le_mul_right _ (by wr_omega)
    wr_omega⟩
  let idxY (φ : Fin 2) (k : Fin (8 * n)) : Fin K := ⟨(2 + φ.1) * (8 * n) + (8 * n - 1 - k.1), by
    have := k.2; have : (2 + φ.1) * (8 * n) ≤ 3 * (8 * n) := Nat.mul_le_mul_right _ (by wr_omega)
    wr_omega⟩
  let idxG (j : Fin gG) : Fin K := ⟨4 * (8 * n) + j.1, by have := j.2; wr_omega⟩
  have hidxX : ∀ φ k, (idxX φ k).1 = φ.1 * (8 * n) + k.1 := fun _ _ => rfl
  have hidxY : ∀ φ k, (idxY φ k).1 = (2 + φ.1) * (8 * n) + (8 * n - 1 - k.1) := fun _ _ => rfl
  have hR_X : ∀ φ k, R_all (idxX φ k) = radX φ k := by
    intro φ k
    fin_cases φ
    · exact (hget _ _ _ _ (by simp [idxX])).trans (letterHandleAll_getX0 k)
    · exact (hget _ _ _ _ (by simp [idxX])).trans (letterHandleAll_getX1 k)
  have hR_Y : ∀ φ k, R_all (idxY φ k) = radY φ k := by
    intro φ k
    fin_cases φ
    · exact (hget _ _ _ _ (by simp [idxY])).trans (letterHandleAll_getY0 k)
    · exact (hget _ _ _ _ (by simp [idxY])).trans (letterHandleAll_getY1 k)
  have hR_G : ∀ j, R_all (idxG j) = radG j := fun j => letterHandleAll_getG j
  have hall_orth : ∀ P ∈ letterHandleAll radX radY radG, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C P := by
    intro P hP
    simp only [letterHandleAll, List.mem_append, List.mem_reverse, List.mem_ofFn] at hP
    rcases hP with (((⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩
    exacts [hRadX_orth _ k, hRadX_orth _ k, hRadY_orth _ k, hRadY_orth _ k, hG_orth j]
  have hR_orth : ∀ t : Fin K, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_all t) := fun t =>
    hall_orth _ (List.getElem_mem _)
  have hR_disj : ∀ a b : Fin K, a ≠ b →
      Disjoint {v | v ∈ (R_all a).verts} {v | v ∈ (R_all b).verts} := fun a b hab =>
    hAll_disj ⟨a.1, hall_len.symm ▸ a.2⟩ ⟨b.1, hall_len.symm ▸ b.2⟩
      (fun h => hab (Fin.ext (Fin.mk.inj h)))
  have hR_cyc : CyclicSublist (List.ofFn fun t : Fin K => (R_all t).first) S.sites := by
    have heq : List.ofFn (fun t : Fin K => (R_all t).first) =
        (letterHandleAll radX radY radG).map Path.first :=
      List.ext_getElem (by rw [List.length_ofFn, List.length_map, hall_len]) fun i _ _ => by
        simp only [R_all, List.getElem_ofFn, List.getElem_map]
    rw [heq]
    exact hAll_cyc
  have hXY_disj : ∀ φ k, Disjoint {v | v ∈ (radX φ k).verts} {v | v ∈ (radY φ k).verts} := by
    intro φ k
    have := hR_disj (idxX φ k) (idxY φ k) (by
      intro h
      have h1 := congrArg Fin.val h
      rw [hidxX, hidxY] at h1
      have := k.2
      have : φ.1 * (8 * n) ≤ 1 * (8 * n) := Nat.mul_le_mul_right _ (by wr_omega)
      have : 2 * (8 * n) ≤ (2 + φ.1) * (8 * n) := Nat.mul_le_mul_right _ (by wr_omega)
      wr_omega)
    rwa [hR_X, hR_Y] at this
  have hΓg_cyc : T.map.IsCycle rc.Γ_g :=
    rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  -- The gap radial paths, cut at their first opening node.
  have htrim : ∀ j : Fin gG, ∃ (fg : ℕ) (hfg : fg < (radG j).verts.length),
      let Pout := (radG j).subpath 0 fg
      (radG j).verts[fg]'hfg ∈ rc.Ω_g ∧
      (radG j).verts[fg]'hfg ∈ (C g).verts ∧
      (∀ t (ht : t < fg), (radG j).verts[t]'(Nat.lt_trans ht hfg) ∉ rc.Ω_g) ∧
      Pout.IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts
        (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
      (∀ r : Fin s, g < r → IsOrthogonalToCycle Pout (C r) ∧
        (∀ v, (v ∈ Pout.verts ∧ v ∈ (C r).verts) ↔
          (v ∈ (radG j).verts ∧ v ∈ (C r).verts))) := fun j => by
    obtain ⟨fg, hfg, hΩ, hCg, hPout, _, _, hnotI, hr⟩ :=
      trimGapRadialAtCrop T hR hCyl arcChoice hs hN rc (hG_orth j)
    refine ⟨fg, hfg, hΩ, hCg, fun t ht hvΩ => hnotI t ht ?_, hPout,
      fun r hgr => ⟨(hr r hgr).1, (hr r hgr).2.1⟩⟩
    exact ((T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep).2.2.1 ▸
      (rc.hΩ_track _).mp hvΩ).1
  choose fg hfg hfg_Ω hfg_Cg hfg_pre hG_out hG_rings using htrim
  -- The contacts with the cycle of each level, in order.
  let ringAt (i : Fin (3 * n + 3)) : Fin s := ⟨g.1 + 1 + i.1, by have := i.2; wr_omega⟩
  have hring_gt : ∀ i : Fin (3 * n + 3), g < ringAt i := fun i => Fin.mk_lt_mk.mpr (by wr_omega)
  let Cori (i : Fin (3 * n + 3)) : Cycle :=
    T.orientedCycle hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i))
  have hCori_cyc : ∀ i, (Cori i).IsCycleIn S.graph := fun i =>
    T.orientedCycle_isCycleIn hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i))
  have hCori_verts_iff : ∀ i v, v ∈ (Cori i).verts ↔ v ∈ (C (ringAt i)).verts := fun i v => by
    change v ∈ (T.orientedCycle hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i))).verts ↔ _
    rw [T.orientedCycle_verts]; unfold TracedMap.orientedVerts; split_ifs <;> simp
  have hCori_edges_iff : ∀ i e, e ∈ (Cori i).edges ↔ e ∈ (C (ringAt i)).edges := fun i e =>
    T.mem_orientedCycle_edges_iff hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i)) e
  have horder_i : ∀ i : Fin (3 * n + 3),
      ∃ (rot : ℕ) (lo hi : Fin K → ℕ),
        (∀ t : Fin K, lo t ≤ hi t ∧ hi t < (Cori i).verts.length) ∧
        (∀ t₁ t₂ : Fin K, t₁ < t₂ → hi t₁ < lo t₂) ∧
        (∀ t : Fin K, ∀ v : ℕ, (v ∈ (R_all t).verts ∧ v ∈ (C (ringAt i)).verts) ↔
          ∃ q, lo t ≤ q ∧ q ≤ hi t ∧ ∃ hq : q < ((Cori i).verts.rotate rot).length,
            ((Cori i).verts.rotate rot)[q]'hq = v) := fun i => by
    obtain ⟨⟨rot, lo, hi, _, hle, hlt, hiff⟩, _⟩ :=
      T.lemma_10_3_part2_order hR hCyl hS.2.1 arcChoice hs hN hK_pos R_all hR_orth hR_disj hR_cyc
        (ringAt i)
    exact ⟨rot, lo, hi, hle, hlt, hiff⟩
  choose rot lo hi hlo_le hhi_lt hcontact_iff using horder_i
  -- The middles of the paths at each cycle.
  have hmid := fun (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) =>
    railMiddleAtRing_mixed T hR hCyl arcChoice hs hN (hring_gt i) rc Set.univ (hRadX_orth φ k)
      (hRadY_orth φ k) (hXY_disj φ k) (hbx φ k) (hby φ k) (hbx_Cg φ k) (hby_Cg φ k)
      (fun _ _ => Or.inr trivial) (fun _ _ => Or.inr trivial)
      (hrailSub_path φ k) (hrailSub_first φ k) (hrailSub_last φ k) (hbx_disj_self φ k)
      (hby_disj_self φ k)
  choose a1 b1 ha1_lt hb1_lt ha1_C hb1_C hPmid_path hPmid_len2 hPmid_f hPmid_l hPmid_v hPmid_I
    hPmid_in hPmid_e using hmid
  let Pmid (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) : Path :=
    letterMid (radX φ k) (a1 i φ k) (bx φ k) (rc.emb.pushPath (railSub φ k)) (radY φ k)
      (b1 i φ k) (by_ φ k)
  have hqX_ex : ∀ i φ k, ∃ q, lo i (idxX φ k) ≤ q ∧ q ≤ hi i (idxX φ k) ∧
      ∃ hq : q < ((Cori i).verts.rotate (rot i)).length,
        ((Cori i).verts.rotate (rot i))[q]'hq = (radX φ k).verts[a1 i φ k]'(Nat.lt_trans
          (ha1_lt i φ k) (Nat.lt_of_succ_lt (hbx φ k))) :=
    fun i φ k => (hcontact_iff i (idxX φ k) _).mp
      ⟨by rw [hR_X φ k]; exact List.getElem_mem _, ha1_C i φ k⟩
  have hqY_ex : ∀ i φ k, ∃ q, lo i (idxY φ k) ≤ q ∧ q ≤ hi i (idxY φ k) ∧
      ∃ hq : q < ((Cori i).verts.rotate (rot i)).length,
        ((Cori i).verts.rotate (rot i))[q]'hq = (radY φ k).verts[b1 i φ k]'(Nat.lt_trans
          (hb1_lt i φ k) (Nat.lt_of_succ_lt (hby φ k))) :=
    fun i φ k => (hcontact_iff i (idxY φ k) _).mp
      ⟨by rw [hR_Y φ k]; exact List.getElem_mem _, hb1_C i φ k⟩
  choose qX hqX_lo hqX_hi hqX_lt hqX_eq using hqX_ex
  choose qY hqY_lo hqY_hi hqY_lt hqY_eq using hqY_ex
  have hqY_ltL : ∀ i φ k, qY i φ k < (Cori i).verts.length := fun i φ k => by
    have := hqY_lt i φ k; rwa [List.length_rotate] at this
  -- The order of the eight contacts of a level.
  let kA (i : Fin (3 * n + 3)) : Fin (8 * n) := letterRailA hn i
  let kB (i : Fin (3 * n + 3)) : Fin (8 * n) := letterRailB hn i
  have hAB : ∀ i, (kA i).1 < (kB i).1 := fun i => by
    have := i.2; dsimp only [kA, kB, letterRailA, letterRailB]; wr_omega
  have hX0 : ∀ k, (idxX 0 k).1 = k.1 := fun k => by simp [idxX]
  have hX1 : ∀ k, (idxX 1 k).1 = 8 * n + k.1 := fun k => by simp [idxX]
  have hY0 : ∀ k, (idxY 0 k).1 = 2 * (8 * n) + (8 * n - 1 - k.1) := fun k => by simp [idxY]
  have hY1 : ∀ k, (idxY 1 k).1 = 3 * (8 * n) + (8 * n - 1 - k.1) := fun k => by simp [idxY]
  have hpos_lt : ∀ i (t₁ t₂ : Fin K) (q₁ q₂ : ℕ), t₁.1 < t₂.1 → q₁ ≤ hi i t₁ → lo i t₂ ≤ q₂ →
      q₁ < q₂ := fun i t₁ t₂ q₁ q₂ h h1 h2 => by
    have := hhi_lt i t₁ t₂ (Fin.lt_def.mpr h); wr_omega
  have hc12 : ∀ i, qX i 0 (kA i) < qX i 0 (kB i) := fun i =>
    hpos_lt i _ _ _ _ (by rw [hX0, hX0]; exact hAB i) (hqX_hi i 0 _) (hqX_lo i 0 _)
  have hc23 : ∀ i, qX i 0 (kB i) < qX i 1 (kA i) := fun i =>
    hpos_lt i _ _ _ _ (by rw [hX0, hX1]; have := (kB i).2; wr_omega) (hqX_hi i 0 _) (hqX_lo i 1 _)
  have hc34 : ∀ i, qX i 1 (kA i) < qX i 1 (kB i) := fun i =>
    hpos_lt i _ _ _ _ (by rw [hX1, hX1]; have := hAB i; wr_omega) (hqX_hi i 1 _) (hqX_lo i 1 _)
  have hc45 : ∀ i, qX i 1 (kB i) < qY i 0 (kB i) := fun i =>
    hpos_lt i _ _ _ _ (by rw [hX1, hY0]; have := (kB i).2; wr_omega) (hqX_hi i 1 _) (hqY_lo i 0 _)
  have hc56 : ∀ i, qY i 0 (kB i) < qY i 0 (kA i) := fun i =>
    hpos_lt i _ _ _ _ (by rw [hY0, hY0]; have := (kB i).2; have := hAB i; wr_omega) (hqY_hi i 0 _)
      (hqY_lo i 0 _)
  have hc67 : ∀ i, qY i 0 (kA i) < qY i 1 (kB i) := fun i =>
    hpos_lt i _ _ _ _ (by rw [hY0, hY1]; have := (kB i).2; wr_omega) (hqY_hi i 0 _) (hqY_lo i 1 _)
  have hc78 : ∀ i, qY i 1 (kB i) < qY i 1 (kA i) := fun i =>
    hpos_lt i _ _ _ _ (by rw [hY1, hY1]; have := (kB i).2; have := hAB i; wr_omega) (hqY_hi i 1 _)
      (hqY_lo i 1 _)
  have hc8L : ∀ i, qY i 1 (kA i) < (Cori i).verts.length := fun i => hqY_ltL i 1 _
  -- The four arcs.
  let arc1 (i : Fin (3 * n + 3)) : Path :=
    cycleArcPath (Cori i) ((rot i + qX i 0 (kB i)) % (Cori i).verts.length)
      ((rot i + qX i 1 (kA i)) % (Cori i).verts.length)
  let arc2 (i : Fin (3 * n + 3)) : Path :=
    cycleArcPath (Cori i) ((rot i + qX i 1 (kB i)) % (Cori i).verts.length)
      ((rot i + qY i 0 (kB i)) % (Cori i).verts.length)
  let arc3 (i : Fin (3 * n + 3)) : Path :=
    cycleArcPath (Cori i) ((rot i + qY i 0 (kA i)) % (Cori i).verts.length)
      ((rot i + qY i 1 (kB i)) % (Cori i).verts.length)
  let arc4 (i : Fin (3 * n + 3)) : Path :=
    cycleArcPath (Cori i) ((rot i + qY i 1 (kA i)) % (Cori i).verts.length)
      ((rot i + qX i 0 (kA i)) % (Cori i).verts.length)
  have h1_props := fun i => rotArcFwd_props (hCori_cyc i) (rot i) (hc23 i)
    (by have := hc34 i; have := hc45 i; have := hc56 i; have := hc67 i; have := hc78 i;
        have := hc8L i; wr_omega)
  have h2_props := fun i => rotArcFwd_props (hCori_cyc i) (rot i) (hc45 i)
    (by have := hc56 i; have := hc67 i; have := hc78 i; have := hc8L i; wr_omega)
  have h3_props := fun i => rotArcFwd_props (hCori_cyc i) (rot i) (hc67 i)
    (by have := hc78 i; have := hc8L i; wr_omega)
  have h4_props := fun i => rotArcWrap_props (hCori_cyc i) (rot i)
    (show qX i 0 (kA i) < qY i 1 (kA i) by
      have := hc12 i; have := hc23 i; have := hc34 i; have := hc45 i; have := hc56 i
      have := hc67 i; have := hc78 i; wr_omega) (hc8L i)
  have hrot_inj : ∀ i (q q' : ℕ) (hq : q < ((Cori i).verts.rotate (rot i)).length)
      (hq' : q' < ((Cori i).verts.rotate (rot i)).length),
      ((Cori i).verts.rotate (rot i))[q]'hq = ((Cori i).verts.rotate (rot i))[q']'hq' →
      q = q' := fun i q q' hq hq' h =>
    (List.Nodup.getElem_inj_iff (List.nodup_rotate.mpr (hCori_cyc i).2.2.1)).mp h
  -- The arcs of a level, and their places on the cycle.
  let arcs (i : Fin (3 * n + 3)) : Fin 4 → Path := ![arc1 i, arc2 i, arc3 i, arc4 i]
  let crng (i : Fin (3 * n + 3)) : Fin 4 → ℕ → Prop := ![
    fun q => qX i 0 (kB i) ≤ q ∧ q ≤ qX i 1 (kA i),
    fun q => qX i 1 (kB i) ≤ q ∧ q ≤ qY i 0 (kB i),
    fun q => qY i 0 (kA i) ≤ q ∧ q ≤ qY i 1 (kB i),
    fun q => qY i 1 (kA i) ≤ q ∨ q ≤ qX i 0 (kA i)]
  let qend (i : Fin (3 * n + 3)) : Fin 4 → ℕ :=
    ![qX i 1 (kA i), qY i 0 (kB i), qY i 1 (kB i), qX i 0 (kA i)]
  have hqend_lt : ∀ i m, qend i m < (Cori i).verts.length := by
    intro i m
    have := hc12 i; have := hc23 i; have := hc34 i; have := hc45 i; have := hc56 i
    have := hc67 i; have := hc78 i; have := hc8L i
    fin_cases m <;> simp [qend] <;> wr_omega
  have harc_pos : ∀ i (m : Fin 4) v, v ∈ (arcs i m).verts ↔
      ∃ (q : ℕ) (hq : q < (Cori i).verts.length), crng i m q ∧
        ((Cori i).verts.rotate (rot i))[q]'(by rw [List.length_rotate]; exact hq) = v := by
    intro i m v
    fin_cases m
    · refine ((h1_props i).2.2.2.2.1 v).trans ?_
      simp only [crng, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, and_assoc]
    · refine ((h2_props i).2.2.2.2.1 v).trans ?_
      simp only [crng, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        and_assoc]
    · refine ((h3_props i).2.2.2.2.1 v).trans ?_
      simp only [crng, Fin.reduceFinMk, Matrix.cons_val, Fin.isValue, and_assoc]
    · exact (h4_props i).2.2.2.2.1 v
  have harc_last : ∀ i m, (arcs i m).last =
      ((Cori i).verts.rotate (rot i))[qend i m]'(by
        rw [List.length_rotate]; exact hqend_lt i m) := by
    intro i m
    fin_cases m
    exacts [(h1_props i).2.2.2.1, (h2_props i).2.2.2.1, (h3_props i).2.2.2.1, (h4_props i).2.2.2.1]
  have harc_path : ∀ i m, (arcs i m).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := by
    intro i m
    fin_cases m
    exacts [(h1_props i).1, (h2_props i).1, (h3_props i).1, (h4_props i).1]
  have harc_eC : ∀ i m, ∀ e ∈ (arcs i m).edges, e ∈ (C (ringAt i)).edges := by
    intro i m e he
    refine (hCori_edges_iff i e).mp ?_
    fin_cases m
    exacts [(h1_props i).2.2.2.2.2 e he, (h2_props i).2.2.2.2.2 e he,
      (h3_props i).2.2.2.2.2 e he, (h4_props i).2.2.2.2.2 e he]
  have harc_inC : ∀ i m, ∀ v ∈ (arcs i m).verts, v ∈ (C (ringAt i)).verts := by
    intro i m v hv
    obtain ⟨q, hq, _, rfl⟩ := (harc_pos i m v).mp hv
    exact (hCori_verts_iff i _).mp (List.mem_rotate.mp (List.getElem_mem _))
  have hcrng_disj : ∀ i (m m' : Fin 4) q, crng i m q → crng i m' q → m = m' := by
    intro i m m' q hm hm'
    have := hc12 i; have := hc23 i; have := hc34 i; have := hc45 i; have := hc56 i
    have := hc67 i; have := hc78 i
    fin_cases m <;> fin_cases m' <;> simp [crng] at hm hm' ⊢ <;> wr_omega
  have harc_vdisj : ∀ i (m m' : Fin 4), m ≠ m' →
      Disjoint {v | v ∈ (arcs i m).verts} {v | v ∈ (arcs i m').verts} := by
    intro i m m' hmm
    refine Set.disjoint_left.mpr fun v h1 h2 => hmm ?_
    obtain ⟨q, hq, hqm, hqv⟩ := (harc_pos i m v).mp h1
    obtain ⟨q', hq', hqm', hqv'⟩ := (harc_pos i m' v).mp h2
    have := hrot_inj i _ _ _ _ (hqv.trans hqv'.symm)
    subst this
    exact hcrng_disj i m m' q hqm hqm'
  have harc_drop : ∀ i m v, v ∈ (arcs i m).verts.dropLast →
      ∃ (q : ℕ) (hq : q < (Cori i).verts.length), crng i m q ∧ q ≠ qend i m ∧
        ((Cori i).verts.rotate (rot i))[q]'(by rw [List.length_rotate]; exact hq) = v := by
    intro i m v hv
    obtain ⟨hv1, hne⟩ := letter_mem_dropLast (harc_path i m).2.1 (harc_path i m).1 hv
    obtain ⟨q, hq, hqm, hqv⟩ := (harc_pos i m v).mp hv1
    refine ⟨q, hq, hqm, fun h => hne ?_, hqv⟩
    rw [harc_last, ← hqv]
    subst h
    rfl
  -- The middles of a level meet the cycle only at their ends, and lie on their whole paths.
  have hPmid_C_only : ∀ i φ k v, v ∈ (Pmid i φ k).verts → v ∈ (C (ringAt i)).verts →
      v = (Pmid i φ k).first ∨ v = (Pmid i φ k).last := fun i φ k v hv hC => by
    by_cases hf : v = (Pmid i φ k).first
    · exact Or.inl hf
    · by_cases hl : v = (Pmid i φ k).last
      · exact Or.inr hl
      · exact ((hPmid_in i φ k v ((Path.mem_inner_iff (hPmid_path i φ k).2.1
          (hPmid_path i φ k).1 v).mpr ⟨hv, hf, hl⟩)).1 hC).elim
  have hPmid_sub_full : ∀ i φ k v, v ∈ (Pmid i φ k).verts → v ∈ (fullRail φ k).verts := by
    intro i φ k v hv
    have hPa0 : ((radX φ k).subpath 0 (bx φ k)).verts ≠ [] := fun h => by
      have := congrArg List.length h; simp [Path.subpath_verts_length] at this
    have hPm0 : (rc.emb.pushPath (railSub φ k)).verts ≠ [] := by
      simp [SocietyEmbed.pushPath, (hrailSub_path φ k).1]
    have hPb0 : ((radY φ k).subpath 0 (by_ φ k)).reverse.verts ≠ [] := fun h => by
      have := congrArg List.length h; simp [Path.reverse, Path.subpath_verts_length] at this
    have hPa_l : ((radX φ k).subpath 0 (bx φ k)).last =
        (rc.emb.pushPath (railSub φ k)).first := by
      rw [Path.subpath_last (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx φ k))]
      cases hv' : (railSub φ k).verts with
      | nil => exact ((hrailSub_path φ k).1 hv').elim
      | cons x xs =>
        simpa [SocietyEmbed.pushPath, Path.first, hv'] using (hrailSub_first φ k).symm
    have hPm_l : (((radX φ k).subpath 0 (bx φ k)).append
        (rc.emb.pushPath (railSub φ k))).last = ((radY φ k).subpath 0 (by_ φ k)).reverse.first := by
      rw [Path.append_last hPa0 hPm0 hPa_l, Path.reverse_first (by
          intro h; have := congrArg List.length h; simp [Path.subpath_verts_length] at this),
        Path.subpath_last (Nat.zero_le _) (Nat.lt_of_succ_lt (hby φ k))]
      have hpos := List.length_pos_of_ne_nil (hrailSub_path φ k).1
      have hll : (rc.emb.pushPath (railSub φ k)).last = rc.emb.vEmb (railSub φ k).last := by
        rw [path_last_eq_end' (by simp [SocietyEmbed.pushPath]; exact hpos),
          path_last_eq_end' hpos]
        simp [SocietyEmbed.pushPath]
      exact hll.trans (hrailSub_last φ k)
    have hPaPm_ne : (((radX φ k).subpath 0 (bx φ k)).append
        (rc.emb.pushPath (railSub φ k))).verts ≠ [] := fun h => by
      have := congrArg List.length h
      simp only [Path.append, List.length_append, List.length_nil] at this
      exact hPa0 (List.eq_nil_of_length_eq_zero (by wr_omega))
    change v ∈ ((((radX φ k).subpath 0 (bx φ k)).append (rc.emb.pushPath (railSub φ k))).append
      ((radY φ k).subpath 0 (by_ φ k)).reverse).verts
    rw [Path.mem_append_verts_iff hPaPm_ne hPb0 hPm_l, Path.mem_append_verts_iff hPa0 hPm0 hPa_l]
    rcases (hPmid_v i φ k v).mp hv with h1 | h2 | h3
    · left; left
      obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt (ha1_lt i φ k))
        (Nat.lt_of_succ_lt (hbx φ k)) v).mp h1
      exact (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx φ k)) _).mpr
        ⟨q, Nat.zero_le q, hq2, hqlt, rfl⟩
    · exact Or.inl (Or.inr h2)
    · right; simp only [Path.reverse, List.mem_reverse]
      obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt (hb1_lt i φ k))
        (Nat.lt_of_succ_lt (hby φ k)) v).mp h3
      exact (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hby φ k)) _).mpr
        ⟨q, Nat.zero_le q, hq2, hqlt, rfl⟩
  have hmid_disj_full : ∀ i (r r' : Fin 2 × Fin (8 * n)), r ≠ r' →
      Disjoint {v | v ∈ (Pmid i r.1 r.2).verts} {v | v ∈ (Pmid i r'.1 r'.2).verts} :=
    fun i r r' hrr => Set.disjoint_left.mpr fun v h1 h2 =>
      Set.disjoint_left.mp (hfull_disj r.1 r'.1 r.2 r'.2
          (not_and_or.mp fun h => hrr (Prod.ext h.1 h.2)))
        (hPmid_sub_full i _ _ v h1) (hPmid_sub_full i _ _ v h2)
  -- A point of a middle other than its last lies on the cycle only at its first contact.
  have hmidF : ∀ i φ k v, v ∈ (Pmid i φ k).verts.dropLast →
      (v ∈ (C (ringAt i)).verts → ∃ (q : ℕ) (hq : q < (Cori i).verts.length), q = qX i φ k ∧
        ((Cori i).verts.rotate (rot i))[q]'(by rw [List.length_rotate]; exact hq) = v) ∧
      v ∈ (fullRail φ k).verts := by
    intro i φ k v hv
    obtain ⟨hv1, hne⟩ := letter_mem_dropLast (hPmid_path i φ k).2.1 (hPmid_path i φ k).1 hv
    refine ⟨fun hC => ?_, hPmid_sub_full i φ k v hv1⟩
    rcases hPmid_C_only i φ k v hv1 hC with hf | hl
    · exact ⟨qX i φ k, by have := hqX_lt i φ k; rwa [List.length_rotate] at this, rfl,
        (hqX_eq i φ k).trans ((hPmid_f i φ k).symm.trans hf.symm)⟩
    · exact (hne hl).elim
  have hmidR : ∀ i φ k v, v ∈ (Pmid i φ k).reverse.verts.dropLast →
      (v ∈ (C (ringAt i)).verts → ∃ (q : ℕ) (hq : q < (Cori i).verts.length), q = qY i φ k ∧
        ((Cori i).verts.rotate (rot i))[q]'(by rw [List.length_rotate]; exact hq) = v) ∧
      v ∈ (fullRail φ k).verts := by
    intro i φ k v hv
    have hrp := Path.reverse_isPathIn (hPmid_path i φ k)
    obtain ⟨hv1, hne⟩ := letter_mem_dropLast hrp.2.1 hrp.1 hv
    have hv1' : v ∈ (Pmid i φ k).verts := List.mem_reverse.mp hv1
    refine ⟨fun hC => ?_, hPmid_sub_full i φ k v hv1'⟩
    rcases hPmid_C_only i φ k v hv1' hC with hf | hl
    · exact (hne (hf.trans (Path.reverse_last (hPmid_path i φ k).1).symm)).elim
    · exact ⟨qY i φ k, hqY_ltL i φ k, rfl,
        (hqY_eq i φ k).trans ((hPmid_l i φ k).symm.trans hl.symm)⟩
  -- The eight parts of the cycle of a level, with their places on the cycle and their paths.
  let segs (i : Fin (3 * n + 3)) : List Path :=
    [Pmid i 0 (kA i), arc3 i, (Pmid i 1 (kB i)).reverse, arc2 i, (Pmid i 0 (kB i)).reverse,
      arc1 i, Pmid i 1 (kA i), arc4 i]
  have hsegs_len : ∀ i, (segs i).length = 8 := fun _ => rfl
  let rng (i : Fin (3 * n + 3)) : Fin 8 → ℕ → Prop := ![
    fun q => q = qX i 0 (kA i),
    fun q => qY i 0 (kA i) ≤ q ∧ q < qY i 1 (kB i),
    fun q => q = qY i 1 (kB i),
    fun q => qX i 1 (kB i) ≤ q ∧ q < qY i 0 (kB i),
    fun q => q = qY i 0 (kB i),
    fun q => qX i 0 (kB i) ≤ q ∧ q < qX i 1 (kA i),
    fun q => q = qX i 1 (kA i),
    fun q => qY i 1 (kA i) ≤ q ∨ q < qX i 0 (kA i)]
  let rail (i : Fin (3 * n + 3)) : Fin 8 → Option (Fin 2 × Fin (8 * n)) :=
    ![some (0, kA i), none, some (1, kB i), none, some (0, kB i), none, some (1, kA i), none]
  let arcOf : Fin 8 → Option (Fin 4) := ![none, some 2, none, some 1, none, some 0, none, some 3]
  have hseg : ∀ i (j : Fin 8) v,
      v ∈ ((segs i)[j.1]'(by rw [hsegs_len]; exact j.2)).verts.dropLast →
      (v ∈ (C (ringAt i)).verts → ∃ (q : ℕ) (hq : q < (Cori i).verts.length), rng i j q ∧
        ((Cori i).verts.rotate (rot i))[q]'(by rw [List.length_rotate]; exact hq) = v) ∧
      (v ∉ (C (ringAt i)).verts → ∃ r, rail i j = some r ∧ v ∈ (fullRail r.1 r.2).verts) := by
    intro i j v hv
    fin_cases j
    · obtain ⟨h1, h2⟩ := hmidF i 0 (kA i) v hv
      exact ⟨h1, fun _ => ⟨_, rfl, h2⟩⟩
    · refine ⟨fun _ => ?_, fun hC => (hC (harc_inC i 2 v
        ((List.dropLast_sublist _).subset hv))).elim⟩
      obtain ⟨q, hq, ⟨h1, h2⟩, h3, h4⟩ := harc_drop i 2 v hv
      exact ⟨q, hq, ⟨h1, lt_of_le_of_ne h2 h3⟩, h4⟩
    · obtain ⟨h1, h2⟩ := hmidR i 1 (kB i) v hv
      exact ⟨h1, fun _ => ⟨_, rfl, h2⟩⟩
    · refine ⟨fun _ => ?_, fun hC => (hC (harc_inC i 1 v
        ((List.dropLast_sublist _).subset hv))).elim⟩
      obtain ⟨q, hq, ⟨h1, h2⟩, h3, h4⟩ := harc_drop i 1 v hv
      exact ⟨q, hq, ⟨h1, lt_of_le_of_ne h2 h3⟩, h4⟩
    · obtain ⟨h1, h2⟩ := hmidR i 0 (kB i) v hv
      exact ⟨h1, fun _ => ⟨_, rfl, h2⟩⟩
    · refine ⟨fun _ => ?_, fun hC => (hC (harc_inC i 0 v
        ((List.dropLast_sublist _).subset hv))).elim⟩
      obtain ⟨q, hq, ⟨h1, h2⟩, h3, h4⟩ := harc_drop i 0 v hv
      exact ⟨q, hq, ⟨h1, lt_of_le_of_ne h2 h3⟩, h4⟩
    · obtain ⟨h1, h2⟩ := hmidF i 1 (kA i) v hv
      exact ⟨h1, fun _ => ⟨_, rfl, h2⟩⟩
    · refine ⟨fun _ => ?_, fun hC => (hC (harc_inC i 3 v
        ((List.dropLast_sublist _).subset hv))).elim⟩
      obtain ⟨q, hq, h1 | h1, h3, h4⟩ := harc_drop i 3 v hv
      · exact ⟨q, hq, Or.inl h1, h4⟩
      · exact ⟨q, hq, Or.inr (lt_of_le_of_ne h1 h3), h4⟩
  have hrng_disj : ∀ i (a b : Fin 8) q, rng i a q → rng i b q → a = b := by
    intro i a b q ha hb
    have := hc12 i; have := hc23 i; have := hc34 i; have := hc45 i; have := hc56 i
    have := hc67 i; have := hc78 i
    fin_cases a <;> fin_cases b <;> simp [rng] at ha hb ⊢ <;> wr_omega
  have hrail_inj : ∀ i (a b : Fin 8) r, rail i a = some r → rail i b = some r → a = b := by
    intro i a b r ha hb
    have := hAB i
    fin_cases a <;> fin_cases b <;> simp [rail] at ha hb ⊢ <;>
      (subst ha; simp [Prod.ext_iff, Fin.ext_iff] at hb; all_goals wr_omega)
  have harcOf_inj : ∀ (a b : Fin 8) m, arcOf a = some m → arcOf b = some m → a = b := by
    intro a b m ha hb
    fin_cases a <;> fin_cases b <;> simp [arcOf] at ha hb ⊢ <;> (subst ha; simp at hb)
  have hV : ∀ i (a b : Fin 8), a ≠ b →
      Disjoint {v | v ∈ ((segs i)[a.1]'(by rw [hsegs_len]; exact a.2)).verts.dropLast}
        {v | v ∈ ((segs i)[b.1]'(by rw [hsegs_len]; exact b.2)).verts.dropLast} := by
    intro i a b hab
    refine Set.disjoint_left.mpr fun v ha hb => ?_
    have ha' := hseg i a v ha
    have hb' := hseg i b v hb
    by_cases hC : v ∈ (C (ringAt i)).verts
    · obtain ⟨q, hq, hqa, hqv⟩ := ha'.1 hC
      obtain ⟨q', hq', hqb, hqv'⟩ := hb'.1 hC
      have hqq := hrot_inj i q q' _ _ (hqv.trans hqv'.symm)
      subst hqq
      exact hab (hrng_disj i a b q hqa hqb)
    · obtain ⟨r, hr, hvr⟩ := ha'.2 hC
      obtain ⟨r', hr', hvr'⟩ := hb'.2 hC
      by_cases hrr : r = r'
      · subst hrr
        exact hab (hrail_inj i a b r hr hr')
      · exact Set.disjoint_left.mp (hfull_disj r.1 r'.1 r.2 r'.2
          (not_and_or.mp fun h => hrr (Prod.ext h.1 h.2))) hvr hvr'
  have hseg_e : ∀ i (j : Fin 8) e, e ∈ ((segs i)[j.1]'(by rw [hsegs_len]; exact j.2)).edges →
      (∃ m, arcOf j = some m ∧ e ∈ (arcs i m).edges) ∨
        (∃ r, rail i j = some r ∧ e ∈ (Pmid i r.1 r.2).edges) := by
    intro i j e he
    fin_cases j
    · exact Or.inr ⟨_, rfl, he⟩
    · exact Or.inl ⟨2, rfl, he⟩
    · exact Or.inr ⟨_, rfl, List.mem_reverse.mp he⟩
    · exact Or.inl ⟨1, rfl, he⟩
    · exact Or.inr ⟨_, rfl, List.mem_reverse.mp he⟩
    · exact Or.inl ⟨0, rfl, he⟩
    · exact Or.inr ⟨_, rfl, he⟩
    · exact Or.inl ⟨3, rfl, he⟩
  have hedge_disj : ∀ {P Q : Path} {V1 E1 V2 E2 : Set ℕ}, P.IsPathIn S.graph V1 E1 →
      Q.IsPathIn S.graph V2 E2 → Disjoint {v | v ∈ P.verts} {v | v ∈ Q.verts} →
      Disjoint {e | e ∈ P.edges} {e | e ∈ Q.edges} := fun hP hQ hd =>
    Set.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp h1
      exact disjoint_paths_no_shared_edge hP hQ hd h2 ⟨q, hq⟩ rfl
  have hE : ∀ i (a b : Fin 8), a ≠ b →
      Disjoint {e | e ∈ ((segs i)[a.1]'(by rw [hsegs_len]; exact a.2)).edges}
        {e | e ∈ ((segs i)[b.1]'(by rw [hsegs_len]; exact b.2)).edges} := by
    intro i a b hab
    refine Set.disjoint_left.mpr fun e ha hb => ?_
    rcases hseg_e i a e ha with ⟨m, hm, hem⟩ | ⟨r, hr, her⟩ <;>
      rcases hseg_e i b e hb with ⟨m', hm', hem'⟩ | ⟨r', hr', her'⟩
    · by_cases hmm : m = m'
      · subst hmm
        exact hab (harcOf_inj a b m hm hm')
      · exact Set.disjoint_left.mp (hedge_disj (harc_path i m) (harc_path i m')
          (harc_vdisj i m m' hmm)) hem hem'
    · exact (hPmid_e i r'.1 r'.2 e her').2.1 (harc_eC i m e hem)
    · exact (hPmid_e i r.1 r.2 e her).2.1 (harc_eC i m' e hem')
    · by_cases hrr : r = r'
      · subst hrr
        exact hab (hrail_inj i a b r hr hr')
      · exact Set.disjoint_left.mp (hedge_disj (hPmid_path i _ _) (hPmid_path i _ _)
          (hmid_disj_full i r r' hrr)) her her'
  -- The cycle of a level, glued from its eight parts.
  let D (i : Fin (3 * n + 3)) : Cycle := gluePathsToCycle (segs i)
  have hD_props : ∀ i : Fin (3 * n + 3),
      (D i).IsCycleIn S.graph ∧
      (∀ v, v ∈ (D i).verts ↔ ∃ P ∈ segs i, v ∈ P.verts) ∧
      (∀ e, e ∈ (D i).edges ↔ ∃ P ∈ segs i, e ∈ P.edges) := fun i => by
    have hrp := fun φ k => Path.reverse_isPathIn (hPmid_path i φ k)
    exact gluePathsToCycle_isCycleIn (segs := segs i) (by rw [hsegs_len]; wr_omega)
      (fun idx => by
        fin_cases idx
        · exact hPmid_path i _ _
        · exact harc_path i 2
        · exact hrp _ _
        · exact harc_path i 1
        · exact hrp _ _
        · exact harc_path i 0
        · exact hPmid_path i _ _
        · exact harc_path i 3)
      (fun idx => by
        fin_cases idx
        · exact hPmid_len2 i _ _
        · exact (h3_props i).2.1
        · show 2 ≤ (Pmid i 1 (kB i)).reverse.verts.length
          rw [show (Pmid i 1 (kB i)).reverse.verts.length = (Pmid i 1 (kB i)).verts.length from
            List.length_reverse]
          exact hPmid_len2 i 1 (kB i)
        · exact (h2_props i).2.1
        · show 2 ≤ (Pmid i 0 (kB i)).reverse.verts.length
          rw [show (Pmid i 0 (kB i)).reverse.verts.length = (Pmid i 0 (kB i)).verts.length from
            List.length_reverse]
          exact hPmid_len2 i 0 (kB i)
        · exact (h1_props i).2.1
        · exact hPmid_len2 i _ _
        · exact (h4_props i).2.1)
      (fun idx => by
        fin_cases idx
        · exact (hPmid_l i 0 (kA i)).trans ((hqY_eq i 0 (kA i)).symm.trans
            (h3_props i).2.2.1.symm)
        · exact ((h3_props i).2.2.2.1.trans (hqY_eq i 1 (kB i))).trans
            ((hPmid_l i 1 (kB i)).symm.trans
            (Path.reverse_first (hPmid_path i 1 (kB i)).1).symm)
        · exact (Path.reverse_last (hPmid_path i 1 (kB i)).1).trans ((hPmid_f i 1 (kB i)).trans
            ((hqX_eq i 1 (kB i)).symm.trans (h2_props i).2.2.1.symm))
        · exact ((h2_props i).2.2.2.1.trans (hqY_eq i 0 (kB i))).trans
            ((hPmid_l i 0 (kB i)).symm.trans
            (Path.reverse_first (hPmid_path i 0 (kB i)).1).symm)
        · exact (Path.reverse_last (hPmid_path i 0 (kB i)).1).trans ((hPmid_f i 0 (kB i)).trans
            ((hqX_eq i 0 (kB i)).symm.trans (h1_props i).2.2.1.symm))
        · exact ((h1_props i).2.2.2.1.trans (hqX_eq i 1 (kA i))).trans (hPmid_f i 1 (kA i)).symm
        · exact (hPmid_l i 1 (kA i)).trans ((hqY_eq i 1 (kA i)).symm.trans
            (h4_props i).2.2.1.symm)
        · simp only [segs, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMod,
            List.getElem_cons_zero]
          exact ((h4_props i).2.2.2.1.trans (hqX_eq i 0 (kA i))).trans (hPmid_f i 0 (kA i)).symm)
      (fun a b hab => hV i ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ (fun h => hab (Fin.ext (Fin.mk.inj h))))
      (fun a b hab => hE i ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ (fun h => hab (Fin.ext (Fin.mk.inj h))))
  have hD_cases : ∀ i v, v ∈ (D i).verts →
      (∃ φ k, (k = kA i ∨ k = kB i) ∧ v ∈ (Pmid i φ k).verts) ∨ ∃ m, v ∈ (arcs i m).verts := by
    intro i v hv
    obtain ⟨P, hP, hvP⟩ := ((hD_props i).2.1 v).mp hv
    simp only [segs, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨0, kA i, Or.inl rfl, hvP⟩
    · exact Or.inr ⟨2, hvP⟩
    · exact Or.inl ⟨1, kB i, Or.inr rfl, List.mem_reverse.mp hvP⟩
    · exact Or.inr ⟨1, hvP⟩
    · exact Or.inl ⟨0, kB i, Or.inr rfl, List.mem_reverse.mp hvP⟩
    · exact Or.inr ⟨0, hvP⟩
    · exact Or.inl ⟨1, kA i, Or.inl rfl, hvP⟩
    · exact Or.inr ⟨3, hvP⟩
  have hD_ecases : ∀ i e, e ∈ (D i).edges →
      (∃ φ k, (k = kA i ∨ k = kB i) ∧ e ∈ (Pmid i φ k).edges) ∨ ∃ m, e ∈ (arcs i m).edges := by
    intro i e he
    obtain ⟨P, hP, heP⟩ := ((hD_props i).2.2 e).mp he
    simp only [segs, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨0, kA i, Or.inl rfl, heP⟩
    · exact Or.inr ⟨2, heP⟩
    · exact Or.inl ⟨1, kB i, Or.inr rfl, List.mem_reverse.mp heP⟩
    · exact Or.inr ⟨1, heP⟩
    · exact Or.inl ⟨0, kB i, Or.inr rfl, List.mem_reverse.mp heP⟩
    · exact Or.inr ⟨0, heP⟩
    · exact Or.inl ⟨1, kA i, Or.inl rfl, heP⟩
    · exact Or.inr ⟨3, heP⟩
  have hmid_seg : ∀ i φ k, (k = kA i ∨ k = kB i) →
      ∃ P ∈ segs i, (∀ v, v ∈ P.verts ↔ v ∈ (Pmid i φ k).verts) ∧
        ∀ e, e ∈ P.edges ↔ e ∈ (Pmid i φ k).edges := by
    intro i φ k hk
    have hr : ∀ P : Path, (∀ v, v ∈ P.reverse.verts ↔ v ∈ P.verts) ∧
        ∀ e, e ∈ P.reverse.edges ↔ e ∈ P.edges := fun P =>
      ⟨fun _ => List.mem_reverse, fun _ => List.mem_reverse⟩
    revert φ
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> rcases hk with rfl | rfl
    · exact ⟨_, by simp [segs], fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    · exact ⟨_, by simp [segs], (hr _).1, (hr _).2⟩
    · exact ⟨_, by simp [segs], fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    · exact ⟨_, by simp [segs], (hr _).1, (hr _).2⟩
  have harc_seg : ∀ i m, arcs i m ∈ segs i := by
    intro i m
    fin_cases m <;> simp [segs, arcs]
  have hD_verts : ∀ i v, v ∈ (D i).verts ↔
      (∃ φ, ∃ k ∈ [kA i, kB i], v ∈ (Pmid i φ k).verts) ∨
        ∃ P ∈ [arc1 i, arc2 i, arc3 i, arc4 i], v ∈ P.verts := by
    intro i v
    constructor
    · intro hv
      rcases hD_cases i v hv with ⟨φ, k, hk, hm⟩ | ⟨m, hm⟩
      · exact Or.inl ⟨φ, k, by rcases hk with rfl | rfl <;> simp, hm⟩
      · refine Or.inr ⟨arcs i m, ?_, hm⟩
        fin_cases m <;> simp [arcs]
    · rintro (⟨φ, k, hk, hm⟩ | ⟨P, hP, hm⟩)
      · obtain ⟨P, hP, hPv, -⟩ := hmid_seg i φ k (by simpa using hk)
        exact ((hD_props i).2.1 v).mpr ⟨P, hP, (hPv v).mpr hm⟩
      · refine ((hD_props i).2.1 v).mpr ⟨P, ?_, hm⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl | rfl | rfl
        exacts [harc_seg i 0, harc_seg i 1, harc_seg i 2, harc_seg i 3]
  have hD_edges : ∀ i e, e ∈ (D i).edges ↔
      (∃ φ, ∃ k ∈ [kA i, kB i], e ∈ (Pmid i φ k).edges) ∨
        ∃ P ∈ [arc1 i, arc2 i, arc3 i, arc4 i], e ∈ P.edges := by
    intro i e
    constructor
    · intro he
      rcases hD_ecases i e he with ⟨φ, k, hk, hm⟩ | ⟨m, hm⟩
      · exact Or.inl ⟨φ, k, by rcases hk with rfl | rfl <;> simp, hm⟩
      · refine Or.inr ⟨arcs i m, ?_, hm⟩
        fin_cases m <;> simp [arcs]
    · rintro (⟨φ, k, hk, hm⟩ | ⟨P, hP, hm⟩)
      · obtain ⟨P, hP, -, hPe⟩ := hmid_seg i φ k (by simpa using hk)
        exact ((hD_props i).2.2 e).mpr ⟨P, hP, (hPe e).mpr hm⟩
      · refine ((hD_props i).2.2 e).mpr ⟨P, ?_, hm⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl | rfl | rfl
        exacts [harc_seg i 0, harc_seg i 1, harc_seg i 2, harc_seg i 3]
  -- Where the parts of a whole path lie.
  have hfull_sub' : ∀ φ (k : Fin (8 * n)) (v : ℕ), v ∈ (fullRail φ k).verts →
      v ∈ ((radX φ k).subpath 0 (bx φ k)).verts ∨ v ∈ (rc.emb.pushPath (railSub φ k)).verts ∨
        v ∈ ((radY φ k).subpath 0 (by_ φ k)).verts := by
    intro φ k v hv
    have h1 : ∀ P Q : Path, v ∈ (P.append Q).verts → v ∈ P.verts ∨ v ∈ Q.verts := fun P Q h => by
      simp only [Path.append, List.mem_append] at h
      exact h.elim Or.inl (fun h' => Or.inr ((List.tail_sublist _).subset h'))
    rcases h1 _ _ hv with h12 | h3
    · rcases h1 _ _ h12 with h1' | h2'
      · exact Or.inl h1'
      · exact Or.inr (Or.inl h2')
    · exact Or.inr (Or.inr (List.mem_reverse.mp h3))
  have hfull_C_iff : ∀ i φ k v, v ∈ (fullRail φ k).verts → v ∈ (C (ringAt i)).verts →
      v ∈ (radX φ k).verts ∨ v ∈ (radY φ k).verts := by
    intro i φ k v hv hC
    rcases hfull_sub' φ k v hv with h1 | h2 | h3
    · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _)
        (Nat.lt_of_succ_lt (hbx φ k)) v).mp h1
      exact Or.inl (List.getElem_mem hqlt)
    · exfalso
      have hvIg := posTrace_inner_to_fullTrace_inner_m T hR arcChoice hN rc
        ((rc.emb.pushPath_isPathIn (hrailSub_path φ k)).2.2.2.1 v h2)
      exact Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (hring_gt i)).1
        (Or.inl hvIg) (Or.inr hC)
    · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _)
        (Nat.lt_of_succ_lt (hby φ k)) v).mp h3
      exact Or.inr (List.getElem_mem hqlt)
  have hCr_edges_Og : ∀ i e, e ∈ (C (ringAt i)).edges →
      e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges := by
    intro i e he
    obtain ⟨_, _, _, _, _, hE_union, _, _, _⟩ :=
      T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    have helt := ((hN.grounded (ringAt i)).1.2.2.2.2.2 ⟨k, hk⟩).1
    have hu : (C (ringAt i)).edges[k]'hk ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges ∪
        (T.outerSubgraph arcChoice rc.Γ_g).edges := by rw [hE_union]; exact helt
    refine hu.resolve_left fun heI => Set.disjoint_left.mp
      (T.lemma_10_3_part1 hR hCyl arcChoice hN (hring_gt i)).2 ?_ (Or.inr (List.getElem_mem hk))
    left; rcases heI with ⟨idx, hd, hm⟩
    exact ⟨idx, (T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ hd), hm⟩
  -- A radial path whose contact lies strictly between two contacts that bound no arc misses the
  -- arcs.
  have hmiss_gen : ∀ i (t t1 t2 : Fin K) (q1 q2 : ℕ), t1 < t → t < t2 → q1 ≤ hi i t1 →
      lo i t2 ≤ q2 → (∀ m q, crng i m q → q1 < q → q < q2 → False) →
      ∀ m, Disjoint {v | v ∈ (arcs i m).verts} {v | v ∈ (R_all t).verts} := by
    intro i t t1 t2 q1 q2 h1 h2 hq1 hq2 hno m
    refine Set.disjoint_left.mpr fun v hva hvt => ?_
    obtain ⟨q, hq, hqm, hqv⟩ := (harc_pos i m v).mp hva
    obtain ⟨q', hq'lo, hq'hi, hq'lt, hq'eq⟩ := (hcontact_iff i t v).mp ⟨hvt, harc_inC i m v hva⟩
    have := hrot_inj i _ _ _ _ (hqv.trans hq'eq.symm)
    have := hhi_lt i t1 t h1
    have := hhi_lt i t t2 h2
    exact hno m q hqm (by wr_omega) (by wr_omega)
  have hrail_arc_miss : ∀ i (k : Fin (8 * n)), (kA i).1 < k.1 → k.1 < (kB i).1 → ∀ m (φ : Fin 2),
      Disjoint {v | v ∈ (arcs i m).verts} {v | v ∈ (radX φ k).verts} ∧
      Disjoint {v | v ∈ (arcs i m).verts} {v | v ∈ (radY φ k).verts} := by
    intro i k hlo hhi m
    have := hc12 i; have := hc23 i; have := hc34 i; have := hc45 i; have := hc56 i
    have := hc67 i; have := hc78 i
    have hk := k.2; have hB := (kB i).2
    have hno : ∀ q1 q2 : ℕ, (q1 = qX i 0 (kA i) ∧ q2 = qX i 0 (kB i)) ∨
        (q1 = qX i 1 (kA i) ∧ q2 = qX i 1 (kB i)) ∨ (q1 = qY i 0 (kB i) ∧ q2 = qY i 0 (kA i)) ∨
        (q1 = qY i 1 (kB i) ∧ q2 = qY i 1 (kA i)) →
        ∀ m q, crng i m q → q1 < q → q < q2 → False := by
      rintro q1 q2 (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) m q hm h1 h2 <;>
        fin_cases m <;> simp [crng] at hm <;> wr_omega
    refine Fin.forall_fin_two.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [← hR_X 0 k]
      exact hmiss_gen i _ (idxX 0 (kA i)) (idxX 0 (kB i)) _ _
        (Fin.lt_def.mpr (by rw [hX0, hX0]; wr_omega)) (Fin.lt_def.mpr (by rw [hX0, hX0]; wr_omega))
        (hqX_hi i 0 _) (hqX_lo i 0 _) (hno _ _ (Or.inl ⟨rfl, rfl⟩)) m
    · rw [← hR_Y 0 k]
      exact hmiss_gen i _ (idxY 0 (kB i)) (idxY 0 (kA i)) _ _
        (Fin.lt_def.mpr (by rw [hY0, hY0]; wr_omega)) (Fin.lt_def.mpr (by rw [hY0, hY0]; wr_omega))
        (hqY_hi i 0 _) (hqY_lo i 0 _) (hno _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) m
    · rw [← hR_X 1 k]
      exact hmiss_gen i _ (idxX 1 (kA i)) (idxX 1 (kB i)) _ _
        (Fin.lt_def.mpr (by rw [hX1, hX1]; wr_omega)) (Fin.lt_def.mpr (by rw [hX1, hX1]; wr_omega))
        (hqX_hi i 1 _) (hqX_lo i 1 _) (hno _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))) m
    · rw [← hR_Y 1 k]
      exact hmiss_gen i _ (idxY 1 (kB i)) (idxY 1 (kA i)) _ _
        (Fin.lt_def.mpr (by rw [hY1, hY1]; wr_omega)) (Fin.lt_def.mpr (by rw [hY1, hY1]; wr_omega))
        (hqY_hi i 1 _) (hqY_lo i 1 _) (hno _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) m
  -- The paths strictly between the two paths of a level miss its cycle.
  have hfull_miss_D : ∀ (i : Fin (3 * n + 3)) φ (k : Fin (8 * n)), (kA i).1 < k.1 →
      k.1 < (kB i).1 → Disjoint {v | v ∈ (fullRail φ k).verts} {v | v ∈ (D i).verts} := by
    intro i φ k hlo hhi
    refine Set.disjoint_left.mpr fun v hvf hvD => ?_
    rcases hD_cases i v hvD with ⟨ψ, k', hk', hm⟩ | ⟨m, ha⟩
    · refine Set.disjoint_left.mp (hfull_disj φ ψ k k' (Or.inr fun h => ?_)) hvf
        (hPmid_sub_full i ψ k' v hm)
      rcases hk' with h' | h' <;> (have := congrArg Fin.val (h.trans h'); wr_omega)
    · rcases hfull_C_iff i φ k v hvf (harc_inC i m v ha) with hX | hY
      · exact Set.disjoint_left.mp (hrail_arc_miss i k hlo hhi m φ).1 ha hX
      · exact Set.disjoint_left.mp (hrail_arc_miss i k hlo hhi m φ).2 ha hY
  have hD_closed : ∀ i v, v ∈ (D i).verts →
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i)))
        (C (ringAt i))).verts := by
    intro i v hv
    rcases hD_cases i v hv with ⟨φ, k, -, hm⟩ | ⟨m, ha⟩
    · exact Or.inl (hPmid_I i φ k v hm)
    · exact Or.inr (harc_inC i m v ha)
  have hD_out_r : ∀ i (r : Fin s), g.1 + 1 + i.1 < r.1 →
      Disjoint {v | v ∈ (D i).verts} {v | v ∈ (C r).verts} ∧
      ∀ v ∈ (D i).verts, v ∈ (T.innerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts := by
    intro i r hr
    have hlt : ringAt i < r := Fin.mk_lt_mk.mpr hr
    have hpart := T.lemma_10_3_part1 hR hCyl arcChoice hN hlt
    refine ⟨Set.disjoint_left.mpr fun v hvD hvC =>
      Set.disjoint_left.mp hpart.1 (hD_closed i v hvD) (Or.inr hvC), fun v hv => ?_⟩
    have hCr_in : ∀ w ∈ (C (ringAt i)).verts, w ∈ (T.innerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts := by
      intro w hw
      have hΓn_cyc := T.fullTrace_isCycle hR (hN.grounded r) (hN.avoids_center r)
      have hV := (T.inner_outer_partition hR hCyl arcChoice hΓn_cyc (hN.separates r)).2.2.2.1
      have hltv : w < S.graph.n := (hN.grounded (ringAt i)).1.2.2.2.2.1 w hw
      have hu : w ∈ (T.innerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts ∪
          (T.outerSubgraph arcChoice
          (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts := hV.symm ▸ hltv
      exact hu.resolve_right fun hO => Set.disjoint_left.mp hpart.1 (Or.inr hw) (Or.inl hO)
    have hmono := hN.fullTrace_inner_mono arcChoice (le_of_lt hlt)
    rcases hD_cases i v hv with ⟨φ, k, -, hm⟩ | ⟨m, ha⟩
    · exact hmono.1 (hPmid_I i φ k v hm)
    · exact hCr_in v (harc_inC i m v ha)
  have hD_disj : ∀ i j : Fin (3 * n + 3), i ≠ j →
      Disjoint {v | v ∈ (D i).verts} {v | v ∈ (D j).verts} := by
    have hpair : ∀ a b : Fin (3 * n + 3), a.1 < b.1 →
        Disjoint {v | v ∈ (D a).verts} {v | v ∈ (D b).verts} := fun a b hab => by
      have hb2 := b.2
      refine Set.disjoint_left.mpr fun v hva hvb => ?_
      rcases hD_cases b v hvb with ⟨φ, k, hk, hm⟩ | ⟨m, ha⟩
      · have hk' : (kA a).1 < k.1 ∧ k.1 < (kB a).1 := by
          rcases hk with rfl | rfl <;> dsimp only [kA, kB, letterRailA, letterRailB] <;>
            exact ⟨by wr_omega, by wr_omega⟩
        exact Set.disjoint_left.mp (hfull_miss_D a φ k hk'.1 hk'.2)
          (hPmid_sub_full b φ k v hm) hva
      · exact Set.disjoint_left.mp (hD_out_r a (ringAt b) (by dsimp only [ringAt]; wr_omega)).1 hva
          (harc_inC b m v ha)
    intro i j hij
    rcases lt_or_gt_of_ne (fun h : i.1 = j.1 => hij (Fin.ext h)) with h | h
    · exact hpair i j h
    · exact (hpair j i h).symm
  -- The cut gap radial paths miss every path.
  have hgap_miss_full : ∀ φ (k : Fin (8 * n)) (R_g : Path) (f0 : ℕ) (hf0 : f0 < R_g.verts.length)
      (hO : (R_g.subpath 0 f0).IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts
        (T.outerSubgraph arcChoice rc.Γ_g).edges)
      (hdX : Disjoint {v | v ∈ R_g.verts} {v | v ∈ (radX φ k).verts})
      (hdY : Disjoint {v | v ∈ R_g.verts} {v | v ∈ (radY φ k).verts}),
      Disjoint {v | v ∈ (fullRail φ k).verts} {v | v ∈ (R_g.subpath 0 f0).verts} := by
    intro φ k R_g f0 hf0 hO hdX hdY; rw [Set.disjoint_left]; intro v hvf hvG
    have hvRg : v ∈ R_g.verts := by
      obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) hf0 v).mp hvG
      exact List.getElem_mem hqlt
    rcases hfull_sub' φ k v hvf with h1 | h2 | h3
    · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _)
        (Nat.lt_of_succ_lt (hbx φ k)) v).mp h1
      exact Set.disjoint_left.mp hdX hvRg (List.getElem_mem hqlt)
    · rcases pushRail_inter_outer_m T hR hCyl arcChoice hN rc (hrailSub_path φ k)
        (hrailSub_proper φ k) h2 (hO.2.2.2.1 v hvG) with h | h
      · exact Set.disjoint_left.mp hdX hvRg ((h.trans (hrailSub_first φ k)) ▸ List.getElem_mem _)
      · exact Set.disjoint_left.mp hdY hvRg ((h.trans (hrailSub_last φ k)) ▸ List.getElem_mem _)
    · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _)
        (Nat.lt_of_succ_lt (hby φ k)) v).mp h3
      exact Set.disjoint_left.mp hdY hvRg (List.getElem_mem hqlt)
  have hgapM : ∀ φ (k : Fin (8 * n)) (j : Fin gG),
      Disjoint {v | v ∈ (fullRail φ k).verts} {v | v ∈ ((radG j).subpath 0 (fg j)).verts} := by
    intro φ k j
    have hφ := φ.2; have hk2 := k.2; have hj2 := j.2
    have h1 : φ.1 * (8 * n) ≤ 1 * (8 * n) := Nat.mul_le_mul_right _ (by wr_omega)
    have h2 : (2 + φ.1) * (8 * n) ≤ 3 * (8 * n) := Nat.mul_le_mul_right _ (by wr_omega)
    refine hgap_miss_full φ k (radG j) (fg j) (hfg j) (hG_out j) ?_ ?_
    · have := hR_disj (idxG j) (idxX φ k) (fun h => by
        have := congrArg Fin.val h; rw [hidxX] at this; dsimp only [idxG] at this; wr_omega)
      rwa [hR_G, hR_X] at this
    · have := hR_disj (idxG j) (idxY φ k) (fun h => by
        have := congrArg Fin.val h; rw [hidxY] at this; dsimp only [idxG] at this; wr_omega)
      rwa [hR_G, hR_Y] at this
  -- The contacts of the gap radial paths come after the last contact of the level, so they lie on
  -- `arc4`.
  have hc18 : ∀ i, qX i 0 (kA i) < qY i 1 (kA i) := fun i => by
    have := hc12 i; have := hc23 i; have := hc34 i; have := hc45 i; have := hc56 i
    have := hc67 i; have := hc78 i; wr_omega
  have hGidx : ∀ i (j : Fin gG), qY i 1 (kA i) < lo i (idxG j) := fun i j =>
    lt_of_le_of_lt (hqY_hi i 1 (kA i)) (hhi_lt i (idxY 1 (kA i)) (idxG j)
      (Fin.lt_def.mpr (by rw [hY1]; have := (kA i).2; show _ < 4 * (8 * n) + j.1; wr_omega)))
  have hG_V : ∀ i (j : Fin gG) v, (v ∈ ((radG j).subpath 0 (fg j)).verts ∧ v ∈ (D i).verts) ↔
      (v ∈ (radG j).verts ∧ v ∈ (C (ringAt i)).verts) := fun i j v => by
    constructor
    · rintro ⟨hvP, hvD⟩
      rcases hD_cases i v hvD with ⟨φ, k, -, hm⟩ | ⟨m, ha⟩
      · exact (Set.disjoint_left.mp (hgapM φ k j) (hPmid_sub_full i φ k v hm) hvP).elim
      · exact ((hG_rings j (ringAt i) (hring_gt i)).2 v).mp ⟨hvP, harc_inC i m v ha⟩
    · intro hRC
      have hvP := ((hG_rings j (ringAt i) (hring_gt i)).2 v).mpr hRC |>.1
      obtain ⟨q, hq_lo, _, hq_lt, hq_eq⟩ :=
        (hcontact_iff i (idxG j) v).mp ⟨by rw [hR_G]; exact hRC.1, hRC.2⟩
      have := hGidx i j
      refine ⟨hvP, ((hD_props i).2.1 v).mpr ⟨arcs i 3, harc_seg i 3, ?_⟩⟩
      exact (harc_pos i 3 v).mpr ⟨q, by rwa [List.length_rotate] at hq_lt,
        show qY i 1 (kA i) ≤ q ∨ q ≤ qX i 0 (kA i) from Or.inl (by wr_omega), hq_eq⟩
  have hDe_or : ∀ i (j : Fin gG), ∀ e ∈ (D i).edges, e ∈ (Cori i).edges ∨
      ∀ q : Fin ((radG j).subpath 0 (fg j)).edges.length,
        ((radG j).subpath 0 (fg j)).edges[q] ≠ e := fun i j e heD => by
    rcases hD_ecases i e heD with ⟨φ, k, -, hm⟩ | ⟨m, ha⟩
    · have hmiss : Disjoint {v | v ∈ ((radG j).subpath 0 (fg j)).verts}
          {v | v ∈ (Pmid i φ k).verts} := Set.disjoint_left.mpr fun v hvG hvM =>
        Set.disjoint_left.mp (hgapM φ k j) (hPmid_sub_full i φ k v hvM) hvG
      exact Or.inr fun q heq =>
        disjoint_paths_no_shared_edge (hG_out j) (hPmid_path i φ k) hmiss hm q heq
    · exact Or.inl ((hCori_edges_iff i e).mpr (harc_eC i m e ha))
  -- The edges of a middle lie outside the restriction cycle or in the rectangle of its family.
  have hmid_E : ∀ i φ (k : Fin (8 * n)), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 → ∀ e ∈ (Pmid i φ k).edges,
      e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect φ := by
    intro i φ k hk1 hk2 e he
    simp only [Pmid, letterMid, Path.append, Path.reverse, List.mem_append,
      List.mem_reverse] at he
    rcases he with (h1 | h2) | h3
    · obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_edges_iff (le_of_lt (ha1_lt i φ k))
        (by have := (hRadX_orth φ k).1.1.2.2.1; have := hbx φ k; wr_omega) e).mp h1
      exact hbx_E φ k hk1 hk2 _ ((Path.mem_subpath_edges_iff (Nat.zero_le _)
        (by have := (hRadX_orth φ k).1.1.2.2.1; have := hbx φ k; wr_omega) _).mpr
        ⟨q, Nat.zero_le _, hq2, hqlt, rfl⟩)
    · exact Or.inr (hrailSub_Erect φ k hk1 hk2 e h2)
    · obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_edges_iff (le_of_lt (hb1_lt i φ k))
        (by have := (hRadY_orth φ k).1.1.2.2.1; have := hby φ k; wr_omega) e).mp h3
      exact hby_E φ k hk1 hk2 _ ((Path.mem_subpath_edges_iff (Nat.zero_le _)
        (by have := (hRadY_orth φ k).1.1.2.2.1; have := hby φ k; wr_omega) _).mpr
        ⟨q, Nat.zero_le _, hq2, hqlt, rfl⟩)
  have harc_all : ∀ i (m : Fin 4),
      (arcs i m).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      2 ≤ (arcs i m).verts.length ∧
      (∀ v ∈ (arcs i m).verts, v ∈ (C (ringAt i)).verts) ∧
      (∀ e ∈ (arcs i m).edges, e ∈ (C (ringAt i)).edges) ∧
      ∀ e ∈ (arcs i m).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges := fun i m =>
    ⟨harc_path i m, by
      fin_cases m
      exacts [(h1_props i).2.1, (h2_props i).2.1, (h3_props i).2.1, (h4_props i).2.1],
      harc_inC i m, harc_eC i m, fun e he => hCr_edges_Og i e (harc_eC i m e he)⟩
  refine ⟨{
    ax := a1, ay := b1, hax := ha1_lt, hay := hb1_lt, hax_C := ha1_C, hay_C := hb1_C
    hmid := fun i φ k => ⟨hPmid_path i φ k, hPmid_len2 i φ k, hPmid_f i φ k, hPmid_l i φ k,
      hPmid_I i φ k, fun v hv => (hPmid_in i φ k v hv).1, fun e he => (hPmid_e i φ k e he).2.1⟩
    hmid_verts := hPmid_v
    arc1 := arc1, arc2 := arc2, arc3 := arc3, arc4 := arc4
    harc := fun i P hP => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl
      exacts [harc_all i 0, harc_all i 1, harc_all i 2, harc_all i 3]
    harc1 := fun i => ⟨(h1_props i).2.2.1.trans (hqX_eq i 0 (kB i)),
      (h1_props i).2.2.2.1.trans (hqX_eq i 1 (kA i))⟩
    harc2 := fun i => ⟨(h2_props i).2.2.1.trans (hqX_eq i 1 (kB i)),
      (h2_props i).2.2.2.1.trans (hqY_eq i 0 (kB i))⟩
    harc3 := fun i => ⟨(h3_props i).2.2.1.trans (hqY_eq i 0 (kA i)),
      (h3_props i).2.2.2.1.trans (hqY_eq i 1 (kB i))⟩
    harc4 := fun i => ⟨(h4_props i).2.2.1.trans (hqY_eq i 1 (kA i)),
      (h4_props i).2.2.2.1.trans (hqX_eq i 0 (kA i))⟩
    harc_disj := fun i => by
      have h := harc_vdisj i
      refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
        (List.Pairwise.cons ?_ List.Pairwise.nil))) <;>
        intro Q hQ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      · rcases hQ with rfl | rfl | rfl
        exacts [h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide)]
      · rcases hQ with rfl | rfl
        exacts [h 1 2 (by decide), h 1 3 (by decide)]
      · subst hQ
        exact h 2 3 (by decide)
    D := D
    hD_eq := fun _ => rfl
    hD_cyc := fun i => (hD_props i).1
    hD_verts := hD_verts
    hD_edges := hD_edges
    hD_E := fun i e he => by
      rcases hD_ecases i e he with ⟨φ, k, hk, hm⟩ | ⟨m, ha⟩
      · have hr : 2 ≤ k.1 ∧ k.1 ≤ 8 * n - 3 := by
          have := i.2
          rcases hk with rfl | rfl <;> dsimp only [kA, kB, letterRailA, letterRailB] <;>
            exact ⟨by wr_omega, by wr_omega⟩
        exact (hmid_E i φ k hr.1 hr.2 e hm).imp_right fun h => ⟨φ, h⟩
      · exact Or.inl (hCr_edges_Og i e (harc_eC i m e ha))
    hD_disj := hD_disj
    hD_out := hD_out_r
    hfull_miss := hfull_miss_D
    fg := fg, hfg := hfg
    hG_trim := fun j => ⟨hfg_Ω j, hfg_Cg j, hfg_pre j, hG_out j, fun i => by
      have hL := (hCori_cyc i).1
      obtain ⟨hne_ar, hsteps_ar, hmod_ar⟩ := rotArc_mod_wrap hL (rot i) (hc18 i) (hc8L i)
      refine ⟨gapRadial_orth_to_arcCycle (hCori_cyc i) (hCori_edges_iff i) (hG_out j)
        (hG_rings j (ringAt i) (hring_gt i)).1
        (fun v => (hG_V i j v).trans ((hG_rings j (ringAt i) (hring_gt i)).2 v).symm)
        (hDe_or i j) (Nat.mod_lt _ hL) (Nat.mod_lt _ hL) hne_ar
        (fun e he => ((hD_props i).2.2 e).mpr ⟨arcs i 3, harc_seg i 3, he⟩)
        (fun v hvP hvC => ?_), hG_V i j⟩
      have hvR := ((hG_rings j (ringAt i) (hring_gt i)).2 v).mp ⟨hvP, hvC⟩ |>.1
      obtain ⟨qu, hqu_lo, _, hqu_lt, hqu_eq⟩ :=
        (hcontact_iff i (idxG j) v).mp ⟨hR_G j ▸ hvR, hvC⟩
      have hqu_ltL : qu < (Cori i).verts.length := by rwa [List.length_rotate] at hqu_lt
      have := hGidx i j
      refine ⟨qu - qY i 1 (kA i), by rw [hsteps_ar]; wr_omega, ?_⟩
      rw [← hqu_eq, List.getElem_rotate, Nat.add_comm qu (rot i)]
      congr 1
      rw [hmod_ar (qu - qY i 1 (kA i)) (by wr_omega),
        show qY i 1 (kA i) + (qu - qY i 1 (kA i)) = qu by wr_omega, Nat.mod_eq_of_lt hqu_ltL]⟩
    hG_order := fun i w hw =>
      gap_sublist_arcWrap_m (hCori_cyc i) (rot i) (hc18 i) (hc8L i) R_all
        (lo i) (hi i) (hhi_lt i) (hcontact_iff i) idxG (fun _ _ h => Fin.mk_lt_mk.mpr (by
          have := Fin.lt_def.mp h; wr_omega))
        (hGidx i) w (fun j => by rw [hR_G]; exact (hG_V i j (w j)).mp (hw j))
    hgap_miss := hgapM }⟩

end

end MinorDecomp

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunCropA
public import MinorDecomp.Nest.BandAlgoCropProcs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 1 Radial path path-Contact Scanner (Call 7) for Crosscap Lemma 10.7
(`BandAlgoLetterCrossRunCropRays`)

Implements and verifies `lcRunCropRays` (call 7 of `bandLetterCrossRun`): loops over `j < r`
calling `cropLastInMask` on the `X` radial path `j` and `Y` radial path `r + j` against `omMask`,
writing `cr.bX0`, `cr.bY0`, and the four extreme contact vertices
`[cr.x0, cr.xLast, cr.yFirst, cr.yLast]`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Time cost (with explicit numeral constant) of `lcRunCropRays`. -/
def lcRunCropRaysCost (cylLen : ℕ) : ℕ := 500 * cylLen + 300

/-- Stage 1 radial path path-contact scanner (call 7): computes `bX0[j]`, `bY0[j]` for `j < r` and
writes the four extreme contact vertices `[x0, xLast, yFirst, yLast]` to `pExt`. -/
wram_def lcRunCropRays (lastInMask : ℕ) (pCyl, s, r, pOmMask, pBX0, pBY0, pExt) {
  baseX := 9 + 2 * s
  for j in 0 .. r {
    stX := mem[pCyl + 1 + (baseX + j)]
    enX := mem[pCyl + 1 + (baseX + j + 1)]
    lenX := enX - stX
    bx := lastInMask(pOmMask, pCyl + stX, lenX)
    mem[pBX0 + j] := bx
    stY := mem[pCyl + 1 + (baseX + r + j)]
    enY := mem[pCyl + 1 + (baseX + r + j + 1)]
    lenY := enY - stY
    by0 := lastInMask(pOmMask, pCyl + stY, lenY)
    mem[pBY0 + j] := by0
  }
  st0 := mem[pCyl + 1 + baseX]
  b0 := mem[pBX0]
  x0 := mem[pCyl + st0 + b0]
  stL := mem[pCyl + 1 + (baseX + (r - 1))]
  bL := mem[pBX0 + (r - 1)]
  xL := mem[pCyl + stL + bL]
  stY0 := mem[pCyl + 1 + (baseX + r)]
  bY0 := mem[pBY0]
  yF := mem[pCyl + stY0 + bY0]
  stYL := mem[pCyl + 1 + (baseX + r + (r - 1))]
  bYL := mem[pBY0 + (r - 1)]
  yL := mem[pCyl + stYL + bYL]
  mem[pExt] := x0
  mem[pExt + 1] := xL
  mem[pExt + 2] := yF
  mem[pExt + 3] := yL
  return 0
}

/-- Specification of `lcRunCropRays`. -/
noncomputable def lcRunCropRaysSpec (w : ℕ) : Spec (Lemma107Idx × List ℕ) where
  pre := fun (idx, Ω_raw) args =>
    let M := idx.T.map; let G := idx.S.graph
    ⨆ (pCyl : ℕ) (pOmMask : ℕ) (pBX0 : ℕ) (pBY0 : ℕ) (pExt : ℕ),
      ⌜args = [pCyl, idx.s, idx.r, pOmMask, pBX0, pBY0, pExt] ∧
        LcRunCropFacts idx ∧
        (∃ h : idx.c + Wall.lemma106L idx.p + 1 < idx.s,
          Ω_raw = (idx.T.fullTrace idx.hR (idx.hN.grounded ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩)
            (idx.hN.avoids_center ⟨idx.c + Wall.lemma106L idx.p + 1, h⟩)).map fun z => M.labN z.1 - 1) ∧
        pCyl + idx.cylEnc.length < 2 ^ w ∧ pOmMask + G.n < 2 ^ w ∧
        pBX0 + idx.r < 2 ^ w ∧ pBY0 + idx.r < 2 ^ w ∧ pExt + 4 < 2 ^ w ∧
        9 + 2 * idx.s + 2 * idx.r + 2 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pOmMask (markListMask G.n Ω_raw) *
      Assn.free pBX0 idx.r * Assn.free pBY0 idx.r * Assn.free pExt 4
  post := fun (idx, Ω_raw) args ret =>
    let cr := letterCrossCropDet idx
    let G := idx.S.graph
    ⨆ (pCyl : ℕ) (pOmMask : ℕ) (pBX0 : ℕ) (pBY0 : ℕ) (pExt : ℕ),
      ⌜args = [pCyl, idx.s, idx.r, pOmMask, pBX0, pBY0, pExt] ∧ ret = 0⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.list pOmMask (markListMask G.n Ω_raw) *
      Assn.list pBX0 cr.bX0 * Assn.list pBY0 cr.bY0 *
      Assn.list pExt [cr.x0, cr.xLast, cr.yFirst, cr.yLast]

end

private def raysPref (mask : List ℕ) (K : ℕ) (P : Fin K → Path) (off r k : ℕ) : List ℕ :=
  (List.range k).map (fun j => lastIdxInMask mask (if h : off + j < K then (P ⟨off + j, h⟩).verts else [])) ++
  List.replicate (r - k) 0

private lemma raysPref_zero (mask : List ℕ) (K : ℕ) (P : Fin K → Path) (off r : ℕ) :
    raysPref mask K P off r 0 = List.replicate r 0 := by simp [raysPref]

private lemma raysPref_step (mask : List ℕ) (K : ℕ) (P : Fin K → Path) (off r k : ℕ) (hk : k < r) :
    (raysPref mask K P off r k).set k
      (lastIdxInMask mask (if h : off + k < K then (P ⟨off + k, h⟩).verts else [])) =
    raysPref mask K P off r (k + 1) := by
  unfold raysPref
  have hlen : ((List.range k).map fun j =>
      lastIdxInMask mask (if h : off + j < K then (P ⟨off + j, h⟩).verts else [])).length = k := by simp
  have h := surf_set_acc
    ((List.range k).map fun j => lastIdxInMask mask (if h : off + j < K then (P ⟨off + j, h⟩).verts else []))
    (show 0 < r - k by wr_omega)
    (lastIdxInMask mask (if h : off + k < K then (P ⟨off + k, h⟩).verts else []))
  rw [hlen] at h
  rw [h, show r - k - 1 = r - (k + 1) by wr_omega]
  simp [List.range_succ]

private lemma raysPref_full_X (mask : List ℕ) (K : ℕ) (P : Fin K → Path) (r : ℕ) :
    raysPref mask K P 0 r r =
      (List.range r).map fun j => lastIdxInMask mask (if h : j < K then P ⟨j, h⟩ else ⟨[], []⟩).verts := by
  unfold raysPref; simp only [Nat.sub_self, List.replicate_zero, List.append_nil, Nat.zero_add]
  apply List.map_congr_left; intro j _; split_ifs <;> rfl

private lemma raysPref_full_Y (mask : List ℕ) (K : ℕ) (P : Fin K → Path) (r : ℕ) :
    raysPref mask K P r r r =
      (List.range r).map fun j => lastIdxInMask mask (if h : r + j < K then P ⟨r + j, h⟩ else ⟨[], []⟩).verts := by
  unfold raysPref; simp only [Nat.sub_self, List.replicate_zero, List.append_nil]
  apply List.map_congr_left; intro j _; split_ifs <;> rfl

private def raysRemCost (K : ℕ) (P : Fin K → Path) (r k : ℕ) : ℕ :=
  ((List.range (r - k)).map fun t =>
    let j := k + t
    let lx := if h : j < K then (P ⟨j, h⟩).verts.length else 0
    let ly := if h : r + j < K then (P ⟨r + j, h⟩).verts.length else 0
    120 * lx + 120 * ly + 220).sum

private lemma raysRemCost_step (K : ℕ) (P : Fin K → Path) {r k : ℕ} (hk : k < r) :
    raysRemCost K P r k =
      (120 * (if h : k < K then (P ⟨k, h⟩).verts.length else 0) +
       120 * (if h : r + k < K then (P ⟨r + k, h⟩).verts.length else 0) + 220) +
      raysRemCost K P r (k + 1) := by
  unfold raysRemCost
  rw [show r - k = (r - (k + 1)) + 1 by wr_omega, List.range_succ_eq_map, List.map_cons,
    List.sum_cons, Nat.add_zero]
  congr 1
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, show k + (t + 1) = k + 1 + t by wr_omega]

private lemma raysRemCost_zero_le (idx : Lemma107Idx) (h2r : 2 * idx.r ≤ idx.K) :
    raysRemCost idx.K idx.P idx.r 0 ≤
      120 * idx.cylEnc.length + 220 * idx.r := by
  have hsum := lcRun_cyl_sum_rays_le idx.T idx.hR idx.arcChoice idx.hN idx.P
  let f : ℕ → ℕ := fun k => if h : k < idx.K then (idx.P ⟨k, h⟩).verts.length else 0
  have hsplit : ∀ m, ((List.range m).map fun t => 120 * f t + 120 * f (idx.r + t) + 220).sum =
      120 * ((List.range m).map f).sum +
      120 * ((List.range m).map fun t => f (idx.r + t)).sum + 220 * m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, ih]
      wr_omega
  have h2sum : ((List.range idx.r).map f).sum + ((List.range idx.r).map fun t => f (idx.r + t)).sum =
      ((List.range (2 * idx.r)).map f).sum := by
    have h2 : List.range (2 * idx.r) = List.range idx.r ++ (List.range idx.r).map (idx.r + ·) := by
      rw [show 2 * idx.r = idx.r + idx.r by wr_omega, List.range_add]
    rw [h2, List.map_append, List.sum_append, List.map_map]; rfl
  have hleK : ((List.range (2 * idx.r)).map f).sum ≤ ((List.range idx.K).map f).sum := by
    have hK : List.range idx.K = List.range (2 * idx.r) ++
        (List.range (idx.K - 2 * idx.r)).map (2 * idx.r + ·) := by
      conv_lhs => rw [show idx.K = 2 * idx.r + (idx.K - 2 * idx.r) by wr_omega]
      rw [List.range_add]
    conv_rhs => rw [hK, List.map_append, List.sum_append]
    wr_omega
  have hrem0 : raysRemCost idx.K idx.P idx.r 0 =
      ((List.range idx.r).map fun t => 120 * f t + 120 * f (idx.r + t) + 220).sum := by
    unfold raysRemCost; rw [Nat.sub_zero]; simp only [Nat.zero_add, f]
  rw [hrem0, hsplit idx.r]
  have hsum' : ((List.range idx.K).map f).sum ≤ idx.cylEnc.length := hsum
  wr_omega

set_option maxHeartbeats 800000 in
/-- Verification of `lcRunCropRays` (call 7) with explicit linear cost. -/
public theorem lcRunCropRays_meets {w : ℕ} {p : Program} {fn lastInMask : ℕ}
    (hproc : p.procs[fn]? = some (lcRunCropRays lastInMask))
    (hLM : Meets w p lastInMask ((cropLastInMaskSpec w).withCost fun x _ => cropLastInMaskCost x.2.length)) :
    Meets w p fn ((lcRunCropRaysSpec w).withCost fun x _ => lcRunCropRaysCost x.1.cylEnc.length) := by
  sep_enter ⟨idx, Ω_raw⟩ with hf hOm_eq hpCyl hpOm hpBX hpBY hpExt hwBase hw4
  obtain ⟨hg_lt, hOm_def⟩ := hOm_eq
  rw [hOm_def] at *
  generalize hls_eq : cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P = ls
  have henc_ls : idx.cylEnc = encParts ls := by rw [← hls_eq]; rfl
  have hlen_ls : ls.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length := by
    rw [← hls_eq]; exact lcRun_cylParts_len idx
  have hrayV : ∀ (k : ℕ) (hk : k < idx.K), ls.getD (9 + 2 * idx.s + k) [] = (idx.P ⟨k, hk⟩).verts :=
    fun k hk => by rw [← hls_eq]; exact lcRun_cylParts_getD_rayV idx hk
  have h2r : 2 * idx.r ≤ idx.K := hf.h2r_le_K
  have hr_pos : 0 < idx.r := hf.hr_pos
  have hpCyl' : pCyl + (encParts ls).length < 2 ^ w := henc_ls ▸ hpCyl
  have hr_le_enc : idx.r ≤ (encParts ls).length := henc_ls ▸ (lcRun_cylParts_size_bounds idx hf).2.2.2.2.2.2.2.1
  have hlen_enc : ls.length < (encParts ls).length := by rw [encParts_length]; wr_omega
  have hcost0 : raysRemCost idx.K idx.P idx.r 0 ≤ 120 * (encParts ls).length + 220 * idx.r :=
    henc_ls ▸ raysRemCost_zero_le idx h2r
  have hcost_eq : lcRunCropRaysCost idx.cylEnc.length = lcRunCropRaysCost (encParts ls).length := by
    rw [henc_ls]
  have hLinks : cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P = ls ∧ idx.cylEnc = encParts ls :=
    ⟨hls_eq, henc_ls⟩
  clear hls_eq henc_ls hpCyl
  wr_set omMask := markListMask idx.S.graph.n
    ((idx.T.fullTrace idx.hR (idx.hN.grounded ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩)
      (idx.hN.avoids_center ⟨idx.c + Wall.lemma106L idx.p + 1, hf.hg_lt⟩)).map fun z =>
        idx.T.map.labN z.1 - 1)
  sep_apply (congrArg (Assn.list pCyl) hLinks.2)
  rw [hcost_eq]
  dsimp only [lcRunCropRaysCost]
  sep_step
  sep_apply (show Assn.free pBX0 idx.r = Assn.list pBX0 (raysPref omMask idx.K idx.P 0 idx.r 0) by
    rw [raysPref_zero]; rfl)
  sep_apply (show Assn.free pBY0 idx.r = Assn.list pBY0 (raysPref omMask idx.K idx.P idx.r idx.r 0) by
    rw [raysPref_zero]; rfl)
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pCyl, idx.s, idx.r, pOmMask, pBX0, pBY0, pExt, 9 + 2 * idx.s, j,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     j ≤ idx.r, raysRemCost idx.K idx.P idx.r j + 160,
     [Assn.list pCyl (encParts ls), Assn.list pOmMask omMask,
      Assn.list pBX0 (raysPref omMask idx.K idx.P 0 idx.r j),
      Assn.list pBY0 (raysPref omMask idx.K idx.P idx.r idx.r j),
      Assn.free pExt 4]⟩) with ⟨st1, st2, st3, st4, st5, st6, st7, st8⟩
  · have hj : j < idx.r := by wr_omega
    have hjK : j < idx.K := by wr_omega
    have hrjK : idx.r + j < idx.K := by wr_omega
    have hidxX : 9 + 2 * idx.s + j < ls.length := by wr_omega
    have hidxY : 9 + 2 * idx.s + idx.r + j < ls.length := by wr_omega
    have hstX_eq := encParts_getD_start ls (i := 9 + 2 * idx.s + j) (by wr_omega)
    have henX_eq := encParts_getD_start ls (i := 9 + 2 * idx.s + j + 1) (by wr_omega)
    have hsuccX := partStart_succ ls hidxX
    have hstY_eq := encParts_getD_start ls (i := 9 + 2 * idx.s + idx.r + j) (by wr_omega)
    have henY_eq := encParts_getD_start ls (i := 9 + 2 * idx.s + idx.r + j + 1) (by wr_omega)
    have hsuccY := partStart_succ ls hidxY
    have hrayX := hrayV j hjK
    have hrayY := hrayV (idx.r + j) hrjK
    have hstep := raysRemCost_step idx.K idx.P hj
    rw [dite_eq_left hjK, dite_eq_left hrjK] at hstep
    have hlenPrefX : (raysPref omMask idx.K idx.P 0 idx.r j).length = idx.r := by
      simp [raysPref]; wr_omega
    have hlenPrefY : (raysPref omMask idx.K idx.P idx.r idx.r j).length = idx.r := by
      simp [raysPref]; wr_omega
    sep_step; have hstX' : stX = partStart ls (9 + 2 * idx.s + j) := by
      rw [hstX, ← List.getD_eq_getElem _ 0, show 2 * idx.s + j + 10 = 9 + 2 * idx.s + j + 1 by wr_omega]
      exact hstX_eq
    subst hstX'
    sep_step; have henX' : enX = partStart ls (9 + 2 * idx.s + j + 1) := by
      rw [henX, ← List.getD_eq_getElem _ 0, show 2 * idx.s + j + 11 = 9 + 2 * idx.s + j + 1 + 1 by wr_omega]
      exact henX_eq
    subst henX'
    sep_step; have hlenX' : lenX = (idx.P ⟨j, hjK⟩).verts.length := by
      rw [hlenX, hsuccX, hrayX]; wr_omega
    subst hlenX'
    sep_apply (lcRun_encParts_split1 pCyl ls hidxX)
    rw [hrayX]
    have hX_rays : ∀ v ∈ (idx.P ⟨j, hjK⟩).verts, v < omMask.length := fun v hv => by
      simp [omMask, markListMask_length]; exact hf.hRays_lt ⟨j, hjK⟩ v hv
    have hX_om_w : pOmMask + omMask.length < 2 ^ w := by simp [omMask, markListMask_length]; wr_omega
    have hX_le : partStart ls (9 + 2 * idx.s + j) + (idx.P ⟨j, hjK⟩).verts.length ≤ (encParts ls).length := by
      have := partStart_add_le ls hidxX; rwa [hrayX] at this
    sep_step from (omMask, (idx.P ⟨j, hjK⟩).verts)
    sep_apply (show Assn.list pCyl ((encParts ls).take (partStart ls (9 + 2 * idx.s + j))) *
        Assn.list (pCyl + partStart ls (9 + 2 * idx.s + j)) (idx.P ⟨j, hjK⟩).verts *
        Assn.list (pCyl + partStart ls (9 + 2 * idx.s + j) + (idx.P ⟨j, hjK⟩).verts.length)
          ((encParts ls).drop (partStart ls (9 + 2 * idx.s + j) + (idx.P ⟨j, hjK⟩).verts.length)) =
        Assn.list pCyl (encParts ls) by
      have := lcRun_encParts_split1 pCyl ls hidxX; rw [hrayX] at this; exact this.symm)
    sep_step
    have hsetX : (raysPref omMask idx.K idx.P 0 idx.r j).set j
        (lastIdxInMask omMask (idx.P ⟨j, hjK⟩).verts) = raysPref omMask idx.K idx.P 0 idx.r (j + 1) := by
      have h := raysPref_step omMask idx.K idx.P 0 idx.r j hj
      simp only [Nat.zero_add, dite_eq_left hjK] at h; exact h
    rw [hbx, hsetX]
    sep_step; have hstY' : stY = partStart ls (9 + 2 * idx.s + idx.r + j) := by
      rw [hstY, ← List.getD_eq_getElem _ 0,
        show 2 * idx.s + idx.r + j + 10 = 9 + 2 * idx.s + idx.r + j + 1 by wr_omega]
      exact hstY_eq
    subst hstY'
    sep_step; have henY' : enY = partStart ls (9 + 2 * idx.s + idx.r + j + 1) := by
      rw [henY, ← List.getD_eq_getElem _ 0,
        show 2 * idx.s + idx.r + j + 11 = 9 + 2 * idx.s + idx.r + j + 1 + 1 by wr_omega]
      exact henY_eq
    subst henY'
    sep_step; have hlenY' : lenY = (idx.P ⟨idx.r + j, hrjK⟩).verts.length := by
      rw [hlenY, hsuccY, show 9 + 2 * idx.s + idx.r + j = 9 + 2 * idx.s + (idx.r + j) by wr_omega,
        hrayY]; wr_omega
    subst hlenY'
    sep_apply (lcRun_encParts_split1 pCyl ls hidxY)
    rw [show 9 + 2 * idx.s + idx.r + j = 9 + 2 * idx.s + (idx.r + j) by wr_omega, hrayY]
    have hY_rays : ∀ v ∈ (idx.P ⟨idx.r + j, hrjK⟩).verts, v < omMask.length := fun v hv => by
      simp [omMask, markListMask_length]; exact hf.hRays_lt ⟨idx.r + j, hrjK⟩ v hv
    have hY_le : partStart ls (9 + 2 * idx.s + (idx.r + j)) + (idx.P ⟨idx.r + j, hrjK⟩).verts.length ≤
        (encParts ls).length := by
      have := partStart_add_le ls hidxY
      rwa [show 9 + 2 * idx.s + idx.r + j = 9 + 2 * idx.s + (idx.r + j) by wr_omega, hrayY] at this
    sep_step from (omMask, (idx.P ⟨idx.r + j, hrjK⟩).verts)
    sep_apply (show Assn.list pCyl ((encParts ls).take (partStart ls (9 + 2 * idx.s + (idx.r + j)))) *
        Assn.list (pCyl + partStart ls (9 + 2 * idx.s + (idx.r + j))) (idx.P ⟨idx.r + j, hrjK⟩).verts *
        Assn.list (pCyl + partStart ls (9 + 2 * idx.s + (idx.r + j)) + (idx.P ⟨idx.r + j, hrjK⟩).verts.length)
          ((encParts ls).drop (partStart ls (9 + 2 * idx.s + (idx.r + j)) + (idx.P ⟨idx.r + j, hrjK⟩).verts.length)) =
        Assn.list pCyl (encParts ls) by
      have := lcRun_encParts_split1 pCyl ls (show 9 + 2 * idx.s + (idx.r + j) < ls.length by wr_omega)
      rw [hrayY] at this; exact this.symm)
    have hsetY : (raysPref omMask idx.K idx.P idx.r idx.r j).set j
        (lastIdxInMask omMask (idx.P ⟨idx.r + j, hrjK⟩).verts) =
        raysPref omMask idx.K idx.P idx.r idx.r (j + 1) := by
      have h := raysPref_step omMask idx.K idx.P idx.r idx.r j hj
      simp only [dite_eq_left hrjK] at h; exact h
    subst hby0
    dsimp only [cropLastInMaskCost]
    sep_step
  -- Post-loop: read extreme contacts `[x0, xLast, yFirst, yLast]`
  generalize hcr_eq : letterCrossCropDet idx = cr
  have hcr_fields := hf.hRawG_eq
  rw [hcr_eq] at hcr_fields
  have hcrLink : True ∧ letterCrossCropDet idx = cr := ⟨trivial, hcr_eq⟩
  clear hcr_eq hcost_eq hcost0
  have hcr_bX0 : cr.bX0 = raysPref omMask idx.K idx.P 0 idx.r idx.r := by
    rw [raysPref_full_X]
    exact hcr_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcr_bY0 : cr.bY0 = raysPref omMask idx.K idx.P idx.r idx.r idx.r := by
    rw [raysPref_full_Y]
    exact hcr_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← hcr_bX0, ← hcr_bY0]
  have hb_lt := hcr_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hx0_eq : cr.x0 = (idx.P ⟨0, by wr_omega⟩).verts.getD (cr.bX0.getD 0 0) 0 :=
    hcr_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hxL_eq : cr.xLast = (idx.P ⟨idx.r - 1, by wr_omega⟩).verts.getD (cr.bX0.getD (idx.r - 1) 0) 0 :=
    hcr_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hyF_eq : cr.yFirst = (idx.P ⟨idx.r, by wr_omega⟩).verts.getD (cr.bY0.getD 0 0) 0 :=
    hcr_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hyL_eq : cr.yLast = (idx.P ⟨idx.r + (idx.r - 1), by wr_omega⟩).verts.getD (cr.bY0.getD (idx.r - 1) 0) 0 :=
    hcr_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb0_lt := (hb_lt 0 hr_pos).1
  have hbL_lt := (hb_lt (idx.r - 1) (by wr_omega)).1
  have hby0_lt : cr.bY0.getD 0 0 < (idx.P ⟨idx.r, by wr_omega⟩).verts.length := by
    simpa using (hb_lt 0 hr_pos).2
  have hbyL_lt := (hb_lt (idx.r - 1) (by wr_omega)).2
  have hst_r0 := encParts_getD_start ls (i := 9 + 2 * idx.s) (by wr_omega)
  have hst_rL := encParts_getD_start ls (i := 9 + 2 * idx.s + (idx.r - 1)) (by wr_omega)
  have hst_y0 := encParts_getD_start ls (i := 9 + 2 * idx.s + idx.r) (by wr_omega)
  have hst_yL := encParts_getD_start ls (i := 9 + 2 * idx.s + idx.r + (idx.r - 1)) (by wr_omega)
  have hle_r0 := partStart_add_le ls (i := 9 + 2 * idx.s) (by wr_omega)
  have hle_rL := partStart_add_le ls (i := 9 + 2 * idx.s + (idx.r - 1)) (by wr_omega)
  have hle_y0 := partStart_add_le ls (i := 9 + 2 * idx.s + idx.r) (by wr_omega)
  have hle_yL := partStart_add_le ls (i := 9 + 2 * idx.s + (idx.r + (idx.r - 1))) (by wr_omega)
  have hray0 : ls.getD (9 + 2 * idx.s) [] = (idx.P ⟨0, by wr_omega⟩).verts := by
    simpa [Nat.add_zero] using hrayV 0 (by wr_omega)
  have hrayL := hrayV (idx.r - 1) (by wr_omega)
  have hrayY0 := hrayV idx.r (by wr_omega)
  have hrayYL := hrayV (idx.r + (idx.r - 1)) (by wr_omega)
  rw [hray0] at hle_r0
  rw [hrayL] at hle_rL
  rw [hrayY0] at hle_y0
  rw [hrayYL] at hle_yL
  have hle_yL' : partStart ls (9 + 2 * idx.s + idx.r + (idx.r - 1)) +
      (idx.P ⟨idx.r + (idx.r - 1), by wr_omega⟩).verts.length ≤ (encParts ls).length := by
    rw [Nat.add_assoc]; exact hle_yL
  have hpart_r0 := encParts_getD_part ls (i := 9 + 2 * idx.s) (by wr_omega)
    (j := cr.bX0.getD 0 0) (by rw [hray0]; exact hb0_lt)
  rw [hray0] at hpart_r0
  have hpart_rL := encParts_getD_part ls (i := 9 + 2 * idx.s + (idx.r - 1)) (by wr_omega)
    (j := cr.bX0.getD (idx.r - 1) 0) (by rw [hrayL]; exact hbL_lt)
  rw [hrayL] at hpart_rL
  have hpart_y0 := encParts_getD_part ls (i := 9 + 2 * idx.s + idx.r) (by wr_omega)
    (j := cr.bY0.getD 0 0) (by rw [hrayY0]; exact hby0_lt)
  rw [hrayY0] at hpart_y0
  have hpart_yL := encParts_getD_part ls (i := 9 + 2 * idx.s + (idx.r + (idx.r - 1))) (by wr_omega)
    (j := cr.bY0.getD (idx.r - 1) 0) (by rw [hrayYL]; exact hbyL_lt)
  rw [hrayYL] at hpart_yL
  have hlen_bX0 : cr.bX0.length = idx.r := by rw [hcr_bX0]; simp [raysPref]
  have hlen_bY0 : cr.bY0.length = idx.r := by rw [hcr_bY0]; simp [raysPref]
  clear hcr_fields
  sep_step; have hst0' : st0 = partStart ls (9 + 2 * idx.s) := by
    rw [hst0, ← List.getD_eq_getElem _ 0, show 2 * idx.s + 10 = 9 + 2 * idx.s + 1 by wr_omega]; exact hst_r0
  subst hst0'
  sep_step; have hb0' : b0 = cr.bX0.getD 0 0 := by rw [hb0, ← List.getD_eq_getElem _ 0]
  subst hb0'
  sep_step; have hx0' : x0 = cr.x0 := by
    rw [hx0, ← List.getD_eq_getElem _ 0, hx0_eq]; exact hpart_r0
  subst hx0'
  sep_step; have hstL' : stL = partStart ls (9 + 2 * idx.s + (idx.r - 1)) := by
    rw [hstL, ← List.getD_eq_getElem _ 0,
      show 2 * idx.s + (idx.r - 1) + 10 = 9 + 2 * idx.s + (idx.r - 1) + 1 by wr_omega]; exact hst_rL
  subst hstL'
  sep_step; have hbL' : bL = cr.bX0.getD (idx.r - 1) 0 := by rw [hbL, ← List.getD_eq_getElem _ 0]
  subst hbL'
  sep_step; have hxL' : xL = cr.xLast := by
    rw [hxL, ← List.getD_eq_getElem _ 0, hxL_eq]; exact hpart_rL
  subst hxL'
  sep_step; have hstY0' : stY0 = partStart ls (9 + 2 * idx.s + idx.r) := by
    rw [hstY0, ← List.getD_eq_getElem _ 0,
      show 2 * idx.s + idx.r + 10 = 9 + 2 * idx.s + idx.r + 1 by wr_omega]; exact hst_y0
  subst hstY0'
  sep_step; have hbY0' : bY0 = cr.bY0.getD 0 0 := by rw [hbY0, ← List.getD_eq_getElem _ 0]
  subst hbY0'
  sep_step; have hyF' : yF = cr.yFirst := by
    rw [hyF, ← List.getD_eq_getElem _ 0, hyF_eq]; exact hpart_y0
  subst hyF'
  sep_step; have hstYL' : stYL = partStart ls (9 + 2 * idx.s + idx.r + (idx.r - 1)) := by
    rw [hstYL, ← List.getD_eq_getElem _ 0,
      show 2 * idx.s + idx.r + (idx.r - 1) + 10 = 9 + 2 * idx.s + idx.r + (idx.r - 1) + 1 by wr_omega]
    exact hst_yL
  subst hstYL'
  sep_step; have hbYL' : bYL = cr.bY0.getD (idx.r - 1) 0 := by rw [hbYL, ← List.getD_eq_getElem _ 0]
  subst hbYL'
  sep_step; have hyL' : yL = cr.yLast := by
    rw [hyL, ← List.getD_eq_getElem _ 0, hyL_eq,
      show partStart ls (9 + 2 * idx.s + idx.r + (idx.r - 1)) =
        partStart ls (9 + 2 * idx.s + (idx.r + (idx.r - 1))) by rw [Nat.add_assoc]]
    exact hpart_yL
  subst hyL'
  sep_apply (show Assn.free pExt 4 = Assn.list pExt [0, 0, 0, 0] from rfl)
  sep_step; sep_step; sep_step; sep_step
  sep_apply (congrArg (Assn.list pCyl) hLinks.2.symm)
  rw [← hcrLink.2]
  sep_step

end MinorDecomp

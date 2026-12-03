module

public import MinorDecomp.Drivers.GrowForest
public import MinorDecomp.Drivers.PlanarTargetModule
public import MinorDecomp.Drivers.PlanarFits
public import MinorDecomp.Drivers.DecomposeQuery
public import MinorDecomp.Drivers.DecomposePlanar
public import MinorDecomp.Drivers.DecomposeSmallBounds
public import MinorDecomp.Drivers.Society
public import MinorDecomp.Drivers.UnrootedAnswer
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith

/-!
# The outer driver `Decompose(G, H)` (Section 2 & Theorem 2.1)

This file implements the single deterministic word-RAM driver `Decompose(G, H)` of Section 2
("The two algorithms"; Section 5, "Proof of Theorem 2.1") reading
`H.encode ++ G.encode` at run time from address `0`, linking:
* `targetPlanarity` (`PlanarTargetModule.lean`),
* `RootedMinor` (`RootedMinorContract`),
* `WidthTest` (`WidthTestContract`),
* `Split` (`SplitContract`),
* `SmallDecomposition` (`SmallDecompositionContract`), and
* `runGrowForest` (`GrowForest.lean`).

To ensure clean memory ownership without needing to preserve discarded scratch from subroutines
(`targetPlanarity`, `fittingPlanarWidth`, `runGrowForest`), `decomposeMain` computes at run time
`scratch = (H.size + G.size + 2) ^ E` for a fixed exponent `E` (independent of `H` and `G`)
large enough that `input.length ≤ scratch` and every branch's output length `words.length ≤ scratch`.
All subroutines run at heap addresses `≥ scratch`, leaving `[0, scratch)` untouched until the final
disjoint copy `copy(out, 0, outLen)`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Planarity MinorDecomp.Wram
open scoped Classical

/-! ## Helper procedures: fixed-exponent power and disjoint block copy -/

/-- Compute `x ^ e` for a fixed constant exponent `e : ℕ` in `O(e)` steps. -/
wram_def powConst (e : ℕ) (x) {
  acc := 1
  for i in 0 .. e {
    acc := acc * x
  }
  return acc
}

def powConstSpec (w e : ℕ) : Spec ℕ where
  pre := fun x args =>
    ⌜args = [x] ∧ 1 ≤ x ∧ 1 < 2 ^ w ∧ e < 2 ^ w ∧ x ^ e < 2 ^ w⌝
  post := fun x args v =>
    ⌜args = [x] ∧ v = x ^ e⌝

theorem powConst_meets {w e : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some (powConst e)) :
    Meets w p f ((powConstSpec w e).withCost fun _ _ => 20 * e + 20) := by
  sep_enter x with hx hw he hpow
  sep_step
  sep_for fun i =>
      ⟨[x, x ^ i, i], i ≤ e, 8 * (e - i) + 2, []⟩
  · have hle : x ^ (i + 1) ≤ x ^ e := Nat.pow_le_pow_right hx (by wr_omega)
    have hmul : x ^ i * x = x ^ (i + 1) := (Nat.pow_succ x i).symm
    have hfit : x ^ i * x < 2 ^ w := by rw [hmul]; wr_omega
    sep_run
  · sep_run

/-- Disjoint copy from `Assn.list src xs` into an arbitrary owned `Assn.block dst xs.length`. -/
def copyToBlockSpec (w : ℕ) : Spec (List ℕ) where
  pre := fun xs args => ⨆ (src : ℕ) (dst : ℕ),
    ⌜args = [src, dst, xs.length] ∧ 1 < 2 ^ w⌝ *
    Assn.list src xs * Assn.block dst xs.length
  post := fun xs args v => ⨆ (src : ℕ) (dst : ℕ),
    ⌜args = [src, dst, xs.length] ∧ v = 0⌝ *
    Assn.list src xs * Assn.list dst xs

theorem copyToBlock_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some WordRAM.Std.copy) :
    Meets w p f ((copyToBlockSpec w).withCost fun xs _ => 17 * xs.length + 10) := by
  have hm := WordRAM.Std.copy_meets (w := w) hp
  refine ⟨WordRAM.Std.copy, hp, fun xs args => ?_⟩
  refine Tri.mono_pre ?_ (fun ρ => le_rfl)
  intro st ω h hf cr hpre hd hin hok hwok
  obtain ⟨hρ, hpre'⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hsp, hc2⟩ := hpre'
  obtain ⟨src, hsrc_app⟩ := (Assn.iSup_apply _ _ _).mp hsp
  obtain ⟨dst, hdst_app⟩ := (Assn.iSup_apply _ _ _).mp hsrc_app
  obtain ⟨h1a, h1b, c1a, c1b, hd1ab, rfl, rfl, hsrc_p, hblk⟩ := hdst_app
  obtain ⟨⟨hargs, hw2⟩, hxs⟩ := Assn.pure_mul_apply.mp hsrc_p
  obtain ⟨ys, hys_app⟩ := (Assn.iSup_apply _ _ _).mp hblk
  obtain ⟨hlen, hys⟩ := Assn.pure_mul_apply.mp hys_app
  have hpre_c : (fun ρ => ⌜ρ = argRegs args⌝ *
      ((WordRAM.Std.copySpec w).withCost fun x _ => 17 * x.1.length + 10).pre (xs, ys) args)
      st.regs ((h1a.union h1b).union h2) ((c1a + c1b) + c2) := by
    refine Assn.pure_mul_apply.mpr ⟨hρ, ?_⟩
    refine ⟨h1a.union h1b, h2, c1a + c1b, c2, hd12, rfl, rfl, ?_, hc2⟩
    refine (Assn.iSup_apply _ _ _).mpr ⟨src, (Assn.iSup_apply _ _ _).mpr ⟨dst, ?_⟩⟩
    exact ⟨h1a, h1b, c1a, c1b, hd1ab, rfl, rfl,
      Assn.pure_mul_apply.mpr ⟨⟨hargs, hlen, hw2⟩, hxs⟩, hys⟩
  obtain ⟨o, st', cost, h', c', hrun, hpost, hd', hin', hok', hcost⟩ :=
    (hm.tri hp (xs, ys) args) st ω ((h1a.union h1b).union h2) hf ((c1a + c1b) + c2)
      hpre_c hd hin hok hwok
  refine ⟨o, st', cost, h', c', hrun, ?_, hd', hin', hok', hcost⟩
  obtain ⟨ha, hb, ca, cb, hdab, rfl, rfl, hp', hgc⟩ := hpost
  obtain ⟨src', hsrc'⟩ := (Assn.iSup_apply _ _ _).mp hp'
  obtain ⟨dst', hdst'⟩ := (Assn.iSup_apply _ _ _).mp hsrc'
  obtain ⟨ha1, ha2, ca1, ca2, hda12, rfl, rfl, hp1, hp2⟩ := hdst'
  obtain ⟨⟨hargs', hv⟩, hxs'⟩ := Assn.pure_mul_apply.mp hp1
  refine ⟨ha1.union ha2, hb, ca1 + ca2, cb, hdab, rfl, rfl, ?_, hgc⟩
  refine (Assn.iSup_apply _ _ _).mpr ⟨src', (Assn.iSup_apply _ _ _).mpr ⟨dst', ?_⟩⟩
  exact ⟨ha1, ha2, ca1, ca2, hda12, rfl, rfl, Assn.pure_mul_apply.mpr ⟨⟨hargs', hv⟩, hxs'⟩, hp2⟩

/-! ## Semantic helper lemmas for Theorem 2.1 branches -/

theorem AlmostEmbedding.BoundedBy.mono {E : AlmostEmbedding} {β₁ β₂ : ℕ}
    (h : E.BoundedBy β₁) (hle : β₁ ≤ β₂) : E.BoundedBy β₂ :=
  ⟨h.1.trans hle, h.2.1.trans (Int.ofNat_le.mpr hle), h.2.2.1.trans hle,
    fun W hW b hb => (h.2.2.2 W hW b hb).trans hle⟩

theorem Decomposition.IsValid.mono {H G : Graph} {D : Decomposition} {β₁ β₂ : ℕ}
    (h : D.IsValid H G β₁) (hle : β₁ ≤ β₂) : D.IsValid H G β₂ := by
  refine ⟨h.1, fun t s hadj => (h.2.1 t s hadj).trans hle, h.2.2.1, fun t => ?_⟩
  have ht := h.2.2.2 t
  cases hd : D.embeddings.getD t none with
  | none => rw [hd] at ht; exact ht.trans hle
  | some E => rw [hd] at ht; exact ⟨ht.1, ht.2.1.mono hle, ht.2.2⟩

theorem IsDecompositionAnswer.mono {H G : Graph} {β₁ β₂ : ℕ} {out : List ℕ}
    (h : IsDecompositionAnswer H G β₁ out) (hle : β₁ ≤ β₂) :
    IsDecompositionAnswer H G β₂ out := by
  rcases h with hM | ⟨hno, D, hD, hout⟩
  · exact Or.inl hM
  · exact Or.inr ⟨hno, D, hD.mono hle, hout⟩

/-- When `H` is simple with `0` vertices, `[0, 0, 0]` encodes the empty `H`-minor model. -/
theorem emptyTarget_answer {H G : Graph} {β : ℕ} (hH : H.IsSimple) (hHn : H.n = 0) :
    IsDecompositionAnswer H G β [0, 0, 0] := by
  have hHm : H.m = 0 := by
    cases he : H.edges with
    | nil => simp [Graph.m, he]
    | cons e es =>
      have hlt := (hH.1 e (he ▸ List.mem_cons_self)).1
      wr_omega
  refine Or.inl ⟨⟨[], []⟩, ⟨by simp [hHn], by simp [hHm],
    fun _ hu => by wr_omega, fun _ hu => by wr_omega, fun _ hu => by wr_omega,
    fun j => absurd j.isLt (by wr_omega)⟩, rfl⟩

/-- Length bounds for the tagged minor-model answer extracted from an unrooted witness. -/
theorem unrootedHit_length_le {H G : Graph} {W : RowWitness}
    (hW : W.IsValid G [] (unrootedRow H)) :
    let words := 0 :: (MinorModel.mk W.branches W.joinEdges).encode
    words.length ≤ W.encode.length ∧
    words.length ≤ (H.size + 3) * (G.size + 1) := by
  intro words
  have h1 : words.length = 1 + (encLists W.branches).length + (encList W.joinEdges).length := by
    simp only [words, MinorModel.encode, List.length_cons, List.length_append]
    wr_omega
  have hWlen : W.encode.length =
      (encLists W.branches).length + (encLists W.branchTrees).length + (encList W.joinEdges).length := by
    simp only [RowWitness.encode, List.length_append]
  have hTpos : 1 ≤ (encLists W.branchTrees).length := by
    simp only [encLists, List.length_cons]; wr_omega
  have hleW : words.length ≤ W.encode.length := by wr_omega
  have hBsum : (W.branches.flatMap encList).length ≤ H.n * (G.n + 1) := by
    have haux : ∀ k ≤ W.branches.length,
        ((W.branches.take k).flatMap encList).length ≤ k * (G.n + 1) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hklt : k < W.branches.length := by wr_omega
        have hkH : k < H.n := by have := hW.1; simp [unrootedRow] at this; wr_omega
        rw [List.take_succ_eq_append_getElem hklt, List.flatMap_append, List.length_append,
          List.flatMap_singleton, encList, List.length_cons]
        have hbk : (W.branches[k]'hklt).length ≤ G.n := by
          have hget : W.branches.getD k [] = W.branches[k]'hklt := List.getD_eq_getElem _ _ hklt
          obtain ⟨hnd, hlt, _⟩ := hW.2.2.2.1 k hkH
          rw [hget] at hnd hlt
          have hsub : (W.branches[k]'hklt).toFinset ⊆ Finset.range G.n := fun v hv =>
            Finset.mem_range.mpr (hlt v hv)
          have hc := Finset.card_le_card hsub
          rwa [List.toFinset_card_of_nodup hnd, Finset.card_range] at hc
        have hprev := ih (Nat.le_of_lt hklt)
        rw [Nat.succ_mul]
        wr_omega
    have hfull := haux W.branches.length le_rfl
    rw [List.take_length] at hfull
    have hbl : W.branches.length = H.n := hW.1
    rwa [hbl] at hfull
  have hBlen : (encLists W.branches).length ≤ 1 + H.n * (G.n + 1) := by
    simp only [encLists, List.length_cons]; wr_omega
  have hJlen : (encList W.joinEdges).length = 1 + H.m := by
    have hjl : W.joinEdges.length = H.m := hW.2.2.1
    simp only [encList, List.length_cons, hjl]; wr_omega
  have hlin : words.length ≤ (H.size + 3) * (G.size + 1) := by
    have hGn : G.n ≤ G.size := Nat.le_add_right _ _
    have hsz : H.size = H.n + H.m := rfl
    wr_nlinarith
  exact ⟨hleW, hlin⟩

/-- Length of `(unrootedRow H).encode` is `H.encode.length + H.n + 1`. -/
theorem unrootedRow_encode_length (H : Graph) :
    (unrootedRow H).encode.length = H.encode.length + H.n + 1 := by
  have h := unrootedAllowed_length H
  simp only [encodeConcreteRows, List.length_cons, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at h
  wr_omega

/-! ## The outer driver procedure `decomposeMain` -/

/-- The single deterministic entry procedure `Decompose(G, H)` (Section 2;
Section 5). Reads `H.encode ++ G.encode` from address `0`, writes the tagged
answer (`0 :: M.encode` or `1 :: D.encode`) at address `0`, and returns its word length. -/
wram_def decomposeMain (powEP powWtFitsP planarP rmFitsP planWidthFitsP spFitsP smallP queryP
    writeMinorP planDecompP spBoundP growForestP copyP : ℕ) (len) {
  hn := mem[0]
  if hn {
    hm := mem[1]
    hlen := 2 + hm + hm
    g := hlen
    gn := mem[g]
    gm := mem[g + 1]
    glen := 2 + gm + gm
    gsz := gn + gm
    base := hn + hm + gn + gm + 2
    scratch := powEP(base)
    isPlanar := planarP(0, scratch)
    h1 := scratch + (8 * hm + (hn + 1 + 2 * hm) + (hn + 1 + 2 * hm)) + 64 * (hn + hm + 2)
    rows := hlen + hn + 2
    h2 := rmFitsP(0, hn, gsz + rows, h1)
    rmOk := mem[h1]
    if isPlanar {
      k := planWidthFitsP(hn, gsz, h2)
      wtFitsSp := powWtFitsP(gsz + gsz + 2)
      h3 := h2 + wtFitsSp
      ok := rmOk * k
      if ok {
        v := queryP(0, h3)
        qh := h3 + rows
        qOut := mem[qh]
        qLen := mem[qh + 1]
        if qLen {
          ansLen := writeMinorP(qOut + hlen + hn + 1, v)
          tmp := copyP(v, 0, ansLen)
          return ansLen
        } else {
          v2 := planDecompP(k, g, glen, v)
          outPtr := mem[v]
          outLen := mem[v + 1]
          tmp := copyP(outPtr, 0, outLen)
          return outLen
        }
      } else {
        v := smallP(0, len, h3)
        outPtr := mem[h3]
        outLen := mem[h3 + 1]
        tmp := copyP(outPtr, 0, outLen)
        return outLen
      }
    } else {
      h3 := spFitsP(0, hlen, gsz, h2)
      spOk := mem[h2]
      ok := rmOk * spOk
      if ok {
        v := queryP(0, h3)
        qh := h3 + rows
        qOut := mem[qh]
        qLen := mem[qh + 1]
        if qLen {
          ansLen := writeMinorP(qOut + hlen + hn + 1, v)
          tmp := copyP(v, 0, ansLen)
          return ansLen
        } else {
          v2 := spBoundP(0, hlen, gsz, v)
          R := mem[v]
          v3 := growForestP(0, hlen, g, R, v2)
          outPtr := mem[v2]
          outLen := mem[v2 + 1]
          tmp := copyP(outPtr, 0, outLen)
          return outLen
        }
      } else {
        v := smallP(0, len, h3)
        outPtr := mem[h3]
        outLen := mem[h3 + 1]
        tmp := copyP(outPtr, 0, outLen)
        return outLen
      }
    }
  } else {
    mem[0] := 0
    mem[1] := 0
    mem[2] := 0
    return 3
  }
}

/-! ## Entry specification, space, time, and structural bounds -/

/-- Unified structural bound covering all branches of `Decompose(G, H)`. -/
def decomposeBeta (R β_sp β_sm : List ℕ → ℕ) (target : List ℕ) : ℕ :=
  max (max (6 * R target) (β_sp target))
    (max (widthTestBound (planarForcingBound (target.getD 0 0))) (β_sm target))

/-- Active-branch heap space after the planarity test and threshold testers. -/
noncomputable def decomposeBranchSpace
    (R : List ℕ → ℕ) (θ_rm : ℕ × ℕ → ℕ) (T_rm : ℕ × ℕ → ℕ → ℕ)
    (C_wt θ_wt : ℕ → ℕ) (θ_sp : List ℕ → ℕ) (T_bsp : List ℕ → ℕ → ℕ)
    (d_sm splitSpaceCoeff : ℕ) (H G : Graph) : ℕ :=
  let rows := H.encode.length + H.n + 2
  let rmBud := T_rm (0, H.n) (G.size + rows)
  let k := planarForcingBound H.n
  if H.EmbedsIn 2 True then
    if θ_rm (0, H.n) ≤ G.size + rows ∧ k ≤ G.size ∧ θ_wt k ≤ G.size then
      rows + rmBud + max rmBud (C_wt k * (G.size + 1) + decomposePlanarOutputSpace C_wt k G.size)
    else
      smallDecompositionSpace d_sm H G
  else
    if θ_rm (0, H.n) ≤ G.size + rows ∧ θ_sp H.encode ≤ G.size then
      rows + rmBud + max rmBud (T_bsp H.encode G.size + growForestSpace (R H.encode) splitSpaceCoeff G)
    else
      smallDecompositionSpace d_sm H G

/-- Total word-size capacity needed by `decomposeMain` on `(H, G)`. -/
def decomposeTotalSpace
    (E dF_rm dF_wt dF_sp : ℕ) (branchSpace : ℕ) (H G : Graph) : ℕ :=
  let base := H.size + G.size + 2
  let scratch := base ^ E
  let planSp := planarIncidenceSpace H.n H.m + planaritySpace H.n H.m
  let rows := H.encode.length + H.n + 2
  let rmFitsSp := fitsSpace2 dF_rm 0 H.n (G.size + rows)
  let branchFitsSp := max (fitsSpace dF_wt G.size G.size) (fitsSpace dF_sp H.encode.length G.size)
  scratch + planSp + rmFitsSp + branchFitsSp + branchSpace + 10

/-- Active-branch step budget for `decomposeMain`. -/
noncomputable def decomposeTime
    (E dF_wt d_sm : ℕ)
    (R L : List ℕ → ℕ)
    (θ_rm : ℕ × ℕ → ℕ) (T_rm T_frm : ℕ × ℕ → ℕ → ℕ)
    (C_wt θ_wt : ℕ → ℕ) (T_fwt : ℕ → ℕ → ℕ)
    (θ_sp : List ℕ → ℕ) (T_fsp T_bsp : List ℕ → ℕ → ℕ)
    (T_sm : List ℕ → ℕ → ℕ)
    (splitTimeCoeff : ℕ) (H G : Graph) : ℕ :=
  let rows := H.encode.length + H.n + 2
  let rmBud := T_rm (0, H.n) (G.size + rows)
  let k := planarForcingBound H.n
  let planSp := planarIncidenceSpace H.n H.m + planaritySpace H.n H.m
  let preCost :=
    (20 * E + 20) + (20 * (dF_wt + 1) + 20) +
    planSp + 8300 * (H.n + H.m + 1) +
    T_frm (0, H.n) (G.size + rows) + 500
  let hitCost := 117 * rmBud + 200
  let smCost := T_sm H.encode G.size + 17 * smallDecompositionSpace d_sm H G + 100
  let queryCost := rmBud + 17 * H.encode.length + 150
  preCost +
    if H.EmbedsIn 2 True then
      (1150 * H.n + (if k ≤ G.size then T_fwt k G.size else 0) + 200) +
      if θ_rm (0, H.n) ≤ G.size + rows ∧ k ≤ G.size ∧ θ_wt k ≤ G.size then
        queryCost + max hitCost
          ((18 * C_wt k + 160) * (G.size + 1) + 17 * decomposePlanarOutputSpace C_wt k G.size + 100)
      else
        smCost
    else
      T_fsp H.encode G.size +
      if θ_rm (0, H.n) ≤ G.size + rows ∧ θ_sp H.encode ≤ G.size then
        queryCost + max hitCost
          (T_bsp H.encode G.size + growForestTime (R H.encode) (L H.encode) splitTimeCoeff G +
            17 * growOutputCoeff (R H.encode) (L H.encode) * (G.size + 1) + 100)
      else
        smCost

/-- Branch-aware output-length bound for `decomposeMain`. -/
noncomputable def decomposeOutBound
    (R L : List ℕ → ℕ) (θ_rm : ℕ × ℕ → ℕ)
    (C_wt θ_wt : ℕ → ℕ) (θ_sp : List ℕ → ℕ) (d_sm : ℕ) (H G : Graph) : ℕ :=
  let rows := H.encode.length + H.n + 2
  let k := planarForcingBound H.n
  if H.n = 0 then 3
  else if H.EmbedsIn 2 True then
    if θ_rm (0, H.n) ≤ G.size + rows ∧ k ≤ G.size ∧ θ_wt k ≤ G.size then
      max ((H.size + 3) * (G.size + 1)) (decomposePlanarOutputSpace C_wt k G.size)
    else
      smallDecompositionSpace d_sm H G
  else
    if θ_rm (0, H.n) ≤ G.size + rows ∧ θ_sp H.encode ≤ G.size then
      max ((H.size + 3) * (G.size + 1)) (growOutputCoeff (R H.encode) (L H.encode) * (G.size + 1))
    else
      smallDecompositionSpace d_sm H G

/-- Top-level entry specification for procedure `0` (`decomposeMain`) on `H.encode ++ G.encode`. -/
def decomposeEntrySpec (w : ℕ) (β : List ℕ → ℕ)
    (Fit : Graph → Graph → Prop) (Time OutLen : Graph → Graph → ℕ) :
    Spec (Graph × Graph) where
  pre := fun (H, G) args =>
    let inp := H.encode ++ G.encode
    ⌜args = [inp.length] ∧ H.IsSimple ∧ G.IsSimple ∧ Fit H G⌝ * $ (Time H G : ℤ) *
    (Assn.list 0 inp * Assn.free inp.length (2 ^ w - inp.length))
  post := fun (H, G) _ v =>
    ⨆ out : List ℕ,
      ⌜v = out.length ∧ out.length ≤ OutLen H G ∧ IsDecompositionAnswer H G (β H.encode) out⌝ *
      Assn.list 0 out

/-! ## Helper lemmas for `decomposeMain_meets` -/

private theorem block_zero_split_for_copy {input : List ℕ} {scratch outLen : ℕ}
    (hin : input.length ≤ scratch) (hout : outLen ≤ scratch) :
    Assn.list 0 input * Assn.free input.length (scratch - input.length) ≤
      Assn.block 0 outLen * Assn.block outLen (scratch - outLen) := by
  have h1 : Assn.list 0 input * Assn.free input.length (scratch - input.length) ≤
      Assn.block 0 input.length * Assn.block input.length (scratch - input.length) :=
    Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.free_le_block _ _)
  have h2 : Assn.block 0 input.length * Assn.block input.length (scratch - input.length) =
      Assn.block 0 scratch := by
    simpa only [Nat.zero_add, Nat.add_sub_of_le hin] using
      (Assn.block_add 0 input.length (scratch - input.length)).symm
  have h3 : Assn.block 0 scratch = Assn.block 0 outLen * Assn.block outLen (scratch - outLen) := by
    simpa only [Nat.zero_add, Nat.add_sub_of_le hout] using
      Assn.block_add 0 outLen (scratch - outLen)
  rw [h2, h3] at h1
  exact h1

private theorem graph_encode_head_cells (H : Graph) (a : ℕ) :
    Assn.list a H.encode = (a ↦ H.n) * (a + 1 ↦ H.m) * Assn.list (a + 2) (edgeCells H.edges) := by
  simp only [Graph.encode, encPairs, edgeCells, Assn.list_cons, Graph.m, mul_assoc]

private theorem free_for_unrooted_answer (out : ℕ) (W : RowWitness) (rem : ℕ) :
    let bLen := (encLists W.branches).length
    let jLen := (encList W.joinEdges).length
    Assn.free out (1 + bLen + jLen + rem) =
      (out ↦ 0) * Assn.list (out + 1) (List.replicate bLen 0) *
      Assn.list (out + 1 + bLen) (List.replicate jLen 0) *
      Assn.free (out + (1 + bLen + jLen)) rem := by
  intro bLen jLen
  rw [Assn.free_add' out (1 + bLen + jLen) rem]
  have h1 : 1 + bLen + jLen = 1 + (bLen + jLen) := by wr_omega
  rw [h1, Assn.free_add', Assn.free_add' (out + 1)]
  simp only [show Assn.free out 1 = (out ↦ 0) by simp [Assn.free_succ], mul_assoc]
  rfl

/-! ## Main verification of `decomposeMain` -/

/-- Word-size and scratch-size side condition for `decomposeMain_meets`. -/
def DecomposeMainFit (w E dF_rm dF_wt dF_sp d_sm splitSpaceCoeff splitTimeCoeff : ℕ)
    (R : List ℕ → ℕ) (θ_rm : ℕ × ℕ → ℕ) (T_rm : ℕ × ℕ → ℕ → ℕ)
    (C_wt θ_wt : ℕ → ℕ) (θ_sp : List ℕ → ℕ) (T_sp T_bsp : List ℕ → ℕ → ℕ)
    (H G : Graph) : Prop :=
  let base := H.size + G.size + 2
  let scratch := base ^ E
  let rows := H.encode.length + H.n + 2
  let brSp := decomposeBranchSpace R θ_rm T_rm C_wt θ_wt θ_sp T_bsp d_sm splitSpaceCoeff H G
  5 < 2 ^ w ∧
  E < 2 ^ w ∧ dF_wt + 1 < 2 ^ w ∧
  15 * H.n < 2 ^ w ∧
  (H.encode ++ G.encode).length ≤ scratch ∧
  smallDecompositionSpace d_sm H G ≤ scratch ∧
  (θ_rm (0, H.n) ≤ G.size + rows → T_rm (0, H.n) (G.size + rows) ≤ scratch) ∧
  (H.EmbedsIn 2 True → planarForcingBound H.n ≤ G.size → θ_wt (planarForcingBound H.n) ≤ G.size →
    decomposePlanarOutputSpace C_wt (planarForcingBound H.n) G.size ≤ scratch) ∧
  (¬ H.EmbedsIn 2 True → θ_sp H.encode ≤ G.size →
    4 * R H.encode < 2 ^ w ∧ G.n * (10 * R H.encode) < 2 ^ w ∧
    R H.encode < 2 ^ w ∧
    6 + 2 * growForestHeapBudget (R H.encode) splitSpaceCoeff G ≤ scratch ∧
    (∀ n ≤ G.size, ∀ u m, 0 < u → n ≤ (6 * R H.encode + 1) * (u + m) →
      T_sp H.encode n ≤ splitSpaceCoeff * (u + m)) ∧
    (∀ n ≤ G.size, ∀ u m, 0 < u → n ≤ (6 * R H.encode + 1) * (u + m) →
      T_sp H.encode n ≤ splitTimeCoeff * (u + m))) ∧
  decomposeTotalSpace E dF_rm dF_wt dF_sp brSp H G < 2 ^ w

set_option maxHeartbeats 1600000 in
/-- Verification of `decomposeMain` for any fixed exponent `E` and any valid `Split` space/time
coefficients `splitSpaceCoeff`, `splitTimeCoeff`. -/
theorem decomposeMain_meets
    {w E dF_rm dF_wt dF_sp d_sm splitSpaceCoeff splitTimeCoeff : ℕ}
    {p : Program}
    {f powEP powWtFitsP planarP rmFitsP planWidthFitsP spFitsP smallP queryP
      writeMinorP planDecompP spBoundP growForestP copyP : ℕ}
    {R β_sp L : List ℕ → ℕ}
    {θ_rm : ℕ × ℕ → ℕ} {T_rm T_frm : ℕ × ℕ → ℕ → ℕ}
    {C_wt θ_wt : ℕ → ℕ} {T_fwt : ℕ → ℕ → ℕ}
    {θ_sp : List ℕ → ℕ} {T_sp T_fsp T_bsp : List ℕ → ℕ → ℕ}
    {β_sm : List ℕ → ℕ} {T_sm : List ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (decomposeMain powEP powWtFitsP planarP rmFitsP planWidthFitsP
      spFitsP smallP queryP writeMinorP planDecompP spBoundP growForestP copyP))
    (hpowE : Meets w p powEP ((powConstSpec w E).withCost fun _ _ => 20 * E + 20))
    (hpowWt : Meets w p powWtFitsP
      ((powConstSpec w (dF_wt + 1)).withCost fun _ _ => 20 * (dF_wt + 1) + 20))
    (hplanar : Meets w p planarP ((testPlanarTargetInputSpec w).withCost fun x _ =>
      8300 * (x.1.n + x.1.m + 1)))
    (hrmFits : Meets w p rmFitsP (thresholdFitsSpec2 w θ_rm dF_rm T_frm))
    (hplanWidthFits : Meets w p planWidthFitsP (fittingPlanarWidthSpec w dF_wt θ_wt T_fwt))
    (hspFits : Meets w p spFitsP (splitFitsSpec w θ_sp dF_sp T_fsp))
    (hsmall : Meets w p smallP (smallDecompositionSpec w d_sm β_sm T_sm))
    (hquery : Meets w p queryP (decomposeQuerySpec w T_rm))
    (hwriteMinor : Meets w p writeMinorP
      ((writeUnrootedAnswerSpec w).withCost fun W _ => 100 * W.encode.length + 150))
    (hplanDecomp : Meets w p planDecompP ((decomposePlanarSpec w C_wt).withCost fun (H, G, _) _ =>
      (18 * C_wt (planarForcingBound H.n) + 160) * (G.size + 1)))
    (hspBound : Meets w p spBoundP (splitBoundSpec w R β_sp T_bsp))
    (hspBetaFit : ∀ H G : Graph, ¬ H.EmbedsIn 2 True → θ_sp H.encode ≤ G.size →
      DecomposeMainFit w E dF_rm dF_wt dF_sp d_sm splitSpaceCoeff splitTimeCoeff
        R θ_rm T_rm C_wt θ_wt θ_sp T_sp T_bsp H G →
      β_sp H.encode < 2 ^ w)
    (hgrowForest : Meets w p growForestP (runGrowForestSpec w R β_sp L T_sp splitSpaceCoeff splitTimeCoeff))
    (hcopy : Meets w p copyP ((copyToBlockSpec w).withCost fun xs _ => 17 * xs.length + 10)) :
    Meets w p f (decomposeEntrySpec w (decomposeBeta R β_sp β_sm)
      (DecomposeMainFit w E dF_rm dF_wt dF_sp d_sm splitSpaceCoeff splitTimeCoeff
        R θ_rm T_rm C_wt θ_wt θ_sp T_sp T_bsp)
      (decomposeTime E dF_wt d_sm R L θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp T_sm splitTimeCoeff)
      (decomposeOutBound R L θ_rm C_wt θ_wt θ_sp d_sm)) := by
  sep_enter ⟨H, G⟩ with hH hG hFit
  have hFit_orig := hFit
  obtain ⟨hw, hEFit, hdFwtFit, h15HFit, hin_le_sc, hsm_le_sc, hrm_le_sc, hpl_le_sc, hgr_fit, htot_lt⟩ := hFit
  let inp := H.encode ++ G.encode
  have hHenc : H.encode.length = 2 + H.m + H.m := by rw [graph_encode_length]; wr_omega
  have hGenc : G.encode.length = 2 + G.m + G.m := by rw [graph_encode_length]; wr_omega
  have hinp_len : inp.length = H.encode.length + G.encode.length := List.length_append
  have htot_unfold : decomposeTotalSpace E dF_rm dF_wt dF_sp
      (decomposeBranchSpace R θ_rm T_rm C_wt θ_wt θ_sp T_bsp d_sm splitSpaceCoeff H G) H G < 2 ^ w := htot_lt
  unfold decomposeTotalSpace at htot_unfold
  dsimp only at htot_unfold
  -- Split `Assn.list 0 inp` into `H.encode` and `G.encode`, read `hn := mem[0]`.
  sep_apply Assn.list_append 0 H.encode G.encode
  rw [Nat.zero_add]
  sep_apply graph_encode_head_cells H 0
  sep_step
  sep_step
  · -- Branch A: `0 < H.n`.
    have hHn_pos : 0 < H.n := Nat.pos_of_ne_zero hcond
    sep_step
    sep_apply (graph_encode_head_cells H 0).symm
    sep_step
    sep_step
    have hlen_eq : hlen = H.encode.length := by wr_omega
    rw [hlen_eq]
    sep_apply graph_encode_head_cells G H.encode.length
    sep_step
    sep_step
    sep_apply (graph_encode_head_cells G H.encode.length).symm
    have hE_ne0 : E ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hin_le_sc
      change inp.length ≤ 1 at hin_le_sc
      wr_omega
    have hbase_le_sc : H.size + G.size + 2 ≤ (H.size + G.size + 2) ^ E :=
      Nat.le_self_pow hE_ne0 (H.size + G.size + 2)
    have hbase_lt_w : H.n + H.m + G.n + G.m + 2 < 2 ^ w := by
      unfold Graph.size at hbase_le_sc htot_unfold; wr_omega
    have hgsz_lt_w : G.n + G.m < 2 ^ w := by wr_omega
    sep_step
    sep_step
    have hgsz_eq : gsz = G.size := hgsz
    rw [hgsz_eq]
    sep_step
    have hbase_eq : base = H.size + G.size + 2 := by unfold Graph.size; wr_omega
    rw [hbase_eq]
    have hbase_ge2 : 1 ≤ H.size + G.size + 2 := by wr_omega
    have hsc_lt : (H.size + G.size + 2) ^ E < 2 ^ w := by wr_omega
    sep_step from (H.size + G.size + 2)
    rw [hscratch]
    let sc := (H.size + G.size + 2) ^ E
    let planSp := planarIncidenceSpace H.n H.m + planaritySpace H.n H.m
    let rwLen := H.encode.length + H.n + 2
    let rmFitsSp := fitsSpace2 dF_rm 0 H.n (G.size + rwLen)
    let brSp := decomposeBranchSpace R θ_rm T_rm C_wt θ_wt θ_sp T_bsp d_sm splitSpaceCoeff H G
    let brFits := max (fitsSpace dF_wt G.size G.size) (fitsSpace dF_sp H.encode.length G.size)
    have htot_bd : sc + planSp + rmFitsSp + brFits + brSp + 10 < 2 ^ w := htot_unfold
    -- Split `Assn.free inp.length (2 ^ w - inp.length)` into:
    -- `[inp.length, sc)`, `[sc, sc + planSp + rmFitsSp + brFits + brSp)`, and the untouched tail.
    have hfree_sc : 2 ^ w - inp.length =
        (sc - inp.length) + ((planSp + (rmFitsSp + (brFits + brSp))) +
          (2 ^ w - (sc + planSp + rmFitsSp + brFits + brSp))) := by
      have : inp.length ≤ sc := hin_le_sc
      wr_omega
    sep_apply (congrArg (Assn.free inp.length) hfree_sc)
    sep_apply Assn.free_add' inp.length (sc - inp.length) _
    have hsc_addr : inp.length + (sc - inp.length) = sc := Nat.add_sub_of_le hin_le_sc
    rw [hsc_addr]
    sep_apply Assn.free_add' sc (planSp + (rmFitsSp + (brFits + brSp))) _
    sep_apply Assn.free_add' sc planSp (rmFitsSp + (brFits + brSp))
    -- Pull `planSp` credits into `Assn.tank` for `targetPlanarity(0, sc)`.
    apply SE.pull_free_to_tank (a := sc) (n := planSp)
    sep_apply (show Assn.tank sc planSp =
        Assn.tank sc (planarIncidenceSpace H.n H.m + (planaritySpace H.n H.m + 0)) by
      dsimp only [planSp]; rw [Nat.add_zero])
    have hHfit : 0 + H.encode.length < 2 ^ w := by wr_omega
    have hpl_fit : sc + planarIncidenceSpace H.n H.m + planaritySpace H.n H.m < 2 ^ w := by
      dsimp only [planSp] at htot_bd; wr_omega
    have hpl_fit_u : (H.size + G.size + 2) ^ E +
        (8 * H.m + (H.n + 1 + 2 * H.m) + (H.n + 1 + 2 * H.m)) + 64 * (H.n + H.m + 2) < 2 ^ w := by
      dsimp only [sc, planSp, planarIncidenceSpace, planaritySpace] at htot_bd; wr_omega
    have h64H_fit : 64 * (H.n + H.m + 2) < 2 ^ w := by
      dsimp only [planSp, planarIncidenceSpace, planaritySpace] at htot_bd; wr_omega
    have hincH_fit : (H.size + G.size + 2) ^ E +
        (8 * H.m + (H.n + 1 + 2 * H.m) + (H.n + 1 + 2 * H.m)) < 2 ^ w := by
      dsimp only [sc, planSp, planarIncidenceSpace, planaritySpace] at htot_bd; wr_omega
    sep_step from (H, 0) with hisP_bit hisP_iff
    sep_step
    sep_step
    have hh1_eq : h1 = sc + planSp := by
      dsimp only [sc, planSp, planarIncidenceSpace, planaritySpace]; wr_omega
    have hrows_eq : rows = rwLen := by dsimp only [rwLen]; wr_omega
    rw [hh1_eq, hrows_eq]
    -- Call `rmFitsP(0, H.n, G.size + rwLen, sc + planSp)`.
    have hrm_fit : sc + planSp + rmFitsSp + (brFits + brSp) < 2 ^ w := by wr_omega
    sep_step from (0, H.n, G.size + rwLen, brFits + brSp) with hh2_lo hh2_hi
    sep_step
    sep_step
    · -- Subbranch A1: `H` is planar (`isPlanar = 1`).
      have hisP1 : isPlanar = 1 := by wr_omega
      have hHplanar : H.EmbedsIn 2 True := hisP_iff.mp hisP1
      let kVal := planarForcingBound H.n
      let wtFSp := fitsSpace dF_wt G.size G.size
      have hwtFits_le : wtFSp ≤ brFits := le_max_left _ _
      have hrem_split : brFits + brSp = wtFSp + ((brFits - wtFSp) + brSp) := by wr_omega
      sep_apply (congrArg (Assn.free h2) hrem_split)
      sep_apply Assn.free_add' h2 wtFSp ((brFits - wtFSp) + brSp)
      have hwt_fit : h2 + wtFSp < 2 ^ w := by wr_omega
      sep_step from (H.n, G.size)
      have hk_eq : k = if kVal ≤ G.size ∧ θ_wt kVal ≤ G.size then kVal else 0 := by assumption
      have h2gsz_fit : G.size + G.size + 2 < 2 ^ w := by
        have hle : G.size + G.size + 2 ≤ wtFSp :=
          Nat.le_self_pow (Nat.succ_ne_zero dF_wt) (G.size + G.size + 2)
        wr_omega
      have hwt_pow_lt : (G.size + G.size + 2) ^ (dF_wt + 1) < 2 ^ w := by
        change wtFSp < 2 ^ w; wr_omega
      sep_step from (G.size + G.size + 2)
      have hwtFitsSp_eq : wtFitsSp = wtFSp := by assumption
      rw [hwtFitsSp_eq]
      sep_step
      have hrmOk_le1 : rmOk ≤ 1 := by
        have : rmOk = if θ_rm (0, H.n) ≤ G.size + rwLen then 1 else 0 := by assumption
        split_ifs at this <;> wr_omega
      have hk_lt_w : k < 2 ^ w := by
        rw [hk_eq]; split_ifs <;> wr_omega
      have hok_lt : rmOk * k < 2 ^ w := by
        calc rmOk * k ≤ 1 * k := Nat.mul_le_mul_right _ hrmOk_le1
          _ = k := Nat.one_mul _
          _ < 2 ^ w := hk_lt_w
      sep_step
      sep_step
      · -- Subbranch A1a: `ok ≠ 0` (both `rmFits` and `planWidthFits` passed!).
        have hrm_ok : θ_rm (0, H.n) ≤ G.size + rwLen := by
          have : rmOk = if θ_rm (0, H.n) ≤ G.size + rwLen then 1 else 0 := by assumption
          by_contra hno
          rw [ite_eq_right hno] at this
          have : rmOk * k = 0 := by rw [this]; simp
          exact hcond_2 this
        have hwt_ok : kVal ≤ G.size ∧ θ_wt kVal ≤ G.size := by
          by_contra hno
          rw [ite_eq_right hno] at hk_eq
          have : rmOk * k = 0 := by rw [hk_eq]; simp
          exact hcond_2 this
        have hk_val : k = kVal := hk_eq.trans (ite_eq_left hwt_ok)
        let rmBud := T_rm (0, H.n) (G.size + rwLen)
        let plBud := C_wt kVal * (G.size + 1) + decomposePlanarOutputSpace C_wt kVal G.size
        have hbrSp_eq : brSp = rwLen + rmBud + max rmBud plBud := by
          dsimp only [brSp, decomposeBranchSpace]
          rw [ite_eq_left hHplanar, ite_eq_left ⟨hrm_ok, hwt_ok.1, hwt_ok.2⟩]
        have hrows_enc : (encodeConcreteRows [unrootedRow H]).length = rwLen :=
          unrootedAllowed_length H
        have hbrSp_split : (brFits - wtFSp) + brSp =
            (encodeConcreteRows [unrootedRow H]).length +
            (T_rm (0, H.n) (G.size + (encodeConcreteRows [unrootedRow H]).length) +
              (max rmBud plBud + (brFits - wtFSp))) := by
          rw [hrows_enc, hbrSp_eq]; dsimp only [rmBud]; wr_omega
        sep_apply (congrArg (Assn.free (h2 + wtFSp)) hbrSp_split)
        sep_apply (Assn.list_append 0 H.encode G.encode).symm
        have hq_fit : h2 + wtFSp + (encodeConcreteRows [unrootedRow H]).length +
            T_rm (0, H.n) (G.size + (encodeConcreteRows [unrootedRow H]).length) +
            (max rmBud plBud + (brFits - wtFSp)) < 2 ^ w := by
          rw [hrows_enc]; rw [hbrSp_eq] at htot_bd; dsimp only [rmBud] at htot_bd ⊢; wr_omega
        sep_step from (H, G, max rmBud plBud + (brFits - wtFSp)) with
          hq_lo hq_hi hv_le hq_res
        rw [hrows_enc] at hq_lo hv_le ⊢
        sep_step
        sep_step
        sep_step
        sep_step
        · -- Hit: `qLen ≠ 0` (`res = some (R, W)`).
          cases hres_eq : res with
          | none =>
            simp only [hres_eq, rootedQueryWords, List.length_nil] at hqLen
            exact (hcond_3 hqLen).elim
          | some rwPair =>
            obtain ⟨Rrow, W⟩ := rwPair
            rw [hres_eq] at hq_res hq_hi hqLen
            have hR_eq : Rrow = unrootedRow H := List.mem_singleton.mp hq_res.1
            subst hR_eq
            have hWvalid : W.IsValid G [] (unrootedRow H) := hq_res.2
            have hModel : (MinorModel.mk W.branches W.joinEdges).IsModel H G :=
              unrootedWitness_isModel hH hWvalid
            let minorWords := 0 :: (MinorModel.mk W.branches W.joinEdges).encode
            obtain ⟨hm_le_W, hm_lin⟩ := unrootedHit_length_le hWvalid
            have hW_le_rm : W.encode.length ≤ rmBud := by
              simp only [rootedQueryWords, List.length_append] at hq_hi
              wr_omega
            have hm_le_rm : minorWords.length ≤ rmBud := hm_le_W.trans hW_le_rm
            have hm_le_sc : minorWords.length ≤ sc := hm_le_rm.trans (hrm_le_sc hrm_ok)
            have hrow_len : (unrootedRow H).encode.length = H.encode.length + H.n + 1 :=
              unrootedRow_encode_length H
            simp only [rootedQueryWords]
            sep_apply Assn.list_append outPtr (unrootedRow H).encode W.encode
            rw [hrow_len]
            -- Split `Assn.free v ...` for `writeUnrootedAnswer`.
            have hm_eq_sum : 1 + (encLists W.branches).length + (encList W.joinEdges).length =
                minorWords.length := by
              simp only [minorWords, MinorModel.encode, List.length_cons, List.length_append]; wr_omega
            have hv_free_split : max rmBud plBud + (brFits - wtFSp) =
                1 + (encLists W.branches).length + (encList W.joinEdges).length +
                (max rmBud plBud - minorWords.length + (brFits - wtFSp)) := by
              have : rmBud ≤ max rmBud plBud := le_max_left _ _; wr_omega
            sep_apply (congrArg (Assn.free v) hv_free_split)
            sep_apply free_for_unrooted_answer v W _
            have hWfit : outPtr + H.encode.length + H.n + 1 + W.encode.length < 2 ^ w := by
              simp only [rootedQueryWords, List.length_append, hrow_len] at hq_hi
              wr_omega
            have hv_out_fit : v + 1 + (encLists W.branches).length + (encList W.joinEdges).length < 2 ^ w := by
              wr_omega
            have harg_off : outPtr + H.encode.length + H.n + 1 = outPtr + (H.encode.length + H.n + 1) := by wr_omega
            rw [← harg_off]
            sep_step from W
            -- Copy `minorWords` from `v` to `0`.
            sep_apply (Assn.list_append 0 H.encode G.encode).symm
            sep_apply block_zero_split_for_copy hin_le_sc hm_le_sc
            sep_step from minorWords
            have hans : IsDecompositionAnswer H G (decomposeBeta R β_sp β_sm H.encode) minorWords :=
              Or.inl ⟨MinorModel.mk W.branches W.joinEdges, hModel, rfl⟩
            have hout_bd : minorWords.length ≤
                decomposeOutBound R L θ_rm C_wt θ_wt θ_sp d_sm H G := by
              unfold decomposeOutBound
              rw [ite_eq_right (Nat.ne_of_gt hHn_pos), ite_eq_left hHplanar,
                ite_eq_left ⟨hrm_ok, hwt_ok.1, hwt_ok.2⟩]
              exact hm_lin.trans (le_max_left _ _)
            sep_run
            refine ((Assn.noDebt_credits ?_).mul ?_).le_gc
            · have htime_cmp :
                  (20 * E + 20) + planSp + 8300 * (H.n + H.m + 1) + T_frm (0, H.n) (G.size + rwLen) +
                  (1150 * H.n + T_fwt kVal G.size + 200) + (20 * (dF_wt + 1) + 20) +
                  (rmBud + 17 * H.encode.length + 150) +
                  (100 * W.encode.length + 150) + (17 * minorWords.length + 10) + 300 ≤
                  decomposeTime E dF_wt d_sm R L θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp
                    T_sm splitTimeCoeff H G := by
                unfold decomposeTime
                dsimp only
                rw [ite_eq_left hHplanar, ite_eq_left hwt_ok.1, ite_eq_left ⟨hrm_ok, hwt_ok.1, hwt_ok.2⟩]
                have hmax : 117 * rmBud + 200 ≤ max (117 * rmBud + 200)
                    ((18 * C_wt kVal + 160) * (G.size + 1) +
                      17 * decomposePlanarOutputSpace C_wt kVal G.size + 100) := le_max_left _ _
                dsimp only [rwLen, rmBud, kVal, planSp] at hmax hW_le_rm hm_le_rm ⊢
                wr_omega
              have hcast := Int.ofNat_le.mpr htime_cmp
              dsimp only [kVal, rmBud] at hcast
              push_cast at hcast ⊢
              rw [ite_eq_left hwt_ok.1]
              wr_linarith
            · exact (Assn.noDebt_block _ _).mul
                ((Assn.noDebt_free _ _).mul ((Assn.noDebt_tank _ _).mul
                  ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_block _ _).mul
                    ((Assn.noDebt_list _ _).mul ((Assn.noDebt_pointsTo _ _).mul
                      ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_block _ _).mul
                        ((Assn.noDebt_list _ _).mul ((Assn.noDebt_block _ _).mul
                          ((Assn.noDebt_free _ _).mul ((Assn.noDebt_list _ _).mul
                            (Assn.noDebt_list _ _)))))))))))))
        · -- Miss: `qLen = 0` (`res = none`), call `decomposePlanar`.
          have hres_none : res = none := (rootedQueryWords_length_eq_zero_iff res).mp (hqLen.symm.trans hcond_3)
          have hnoMinor : ¬ H.HasMinor G := (unrootedQuery_correct hH hq_res).1 hres_none
          rw [hk_val]
          have hv_pl_split : max rmBud plBud + (brFits - wtFSp) =
              plBud + (max rmBud plBud - plBud + (brFits - wtFSp)) := by
            have : plBud ≤ max rmBud plBud := le_max_right _ _; wr_omega
          sep_apply (congrArg (Assn.free v) hv_pl_split)
          have hglen_eq : glen = G.encode.length := by wr_omega
          rw [hglen_eq]
          have hGfit : H.encode.length + G.encode.length < 2 ^ w := by wr_omega
          have hk_lt_w' : kVal < 2 ^ w := by wr_omega
          have hpl_sp_fit : v + plBud + (max rmBud plBud - plBud + (brFits - wtFSp)) < 2 ^ w := by wr_omega
          sep_step from (H, G, max rmBud plBud - plBud + (brFits - wtFSp)) with
            hpl_lo hpl_words_le hpl_ans hpl_v2_le
          sep_step
          sep_step
          -- Copy `words` from `outPtr` to `0`.
          have hwords_le_sc : words.length ≤ sc :=
            hpl_words_le.trans (hpl_le_sc hHplanar hwt_ok.1 hwt_ok.2)
          sep_apply (Assn.list_append 0 H.encode G.encode).symm
          sep_apply block_zero_split_for_copy hin_le_sc hwords_le_sc
          sep_step from words
          have hbeta_le : widthTestBound kVal ≤ decomposeBeta R β_sp β_sm H.encode := by
            unfold decomposeBeta
            have h0 : H.encode.getD 0 0 = H.n := rfl
            rw [h0]
            exact le_trans (le_max_left _ _) (le_max_right _ _)
          have hans : IsDecompositionAnswer H G (decomposeBeta R β_sp β_sm H.encode) words :=
            hpl_ans.mono hbeta_le
          have hout_bd : words.length ≤ decomposeOutBound R L θ_rm C_wt θ_wt θ_sp d_sm H G := by
            unfold decomposeOutBound
            rw [ite_eq_right (Nat.ne_of_gt hHn_pos), ite_eq_left hHplanar,
              ite_eq_left ⟨hrm_ok, hwt_ok.1, hwt_ok.2⟩]
            exact hpl_words_le.trans (le_max_right _ _)
          sep_run
          refine ((Assn.noDebt_credits ?_).mul ?_).le_gc
          · have htime_cmp :
                (20 * E + 20) + planSp + 8300 * (H.n + H.m + 1) + T_frm (0, H.n) (G.size + rwLen) +
                (1150 * H.n + T_fwt kVal G.size + 200) + (20 * (dF_wt + 1) + 20) +
                (rmBud + 17 * H.encode.length + 150) +
                (18 * C_wt kVal + 160) * (G.size + 1) + (17 * words.length + 10) + 300 ≤
                decomposeTime E dF_wt d_sm R L θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp
                  T_sm splitTimeCoeff H G := by
              unfold decomposeTime
              dsimp only
              rw [ite_eq_left hHplanar, ite_eq_left hwt_ok.1, ite_eq_left ⟨hrm_ok, hwt_ok.1, hwt_ok.2⟩]
              have hmax : (18 * C_wt kVal + 160) * (G.size + 1) +
                  17 * decomposePlanarOutputSpace C_wt kVal G.size + 100 ≤
                  max (117 * rmBud + 200) ((18 * C_wt kVal + 160) * (G.size + 1) +
                    17 * decomposePlanarOutputSpace C_wt kVal G.size + 100) := le_max_right _ _
              dsimp only [rwLen, rmBud, kVal, planSp] at hmax ⊢
              wr_omega
            have hcast := Int.ofNat_le.mpr htime_cmp
            dsimp only [kVal, rmBud] at hcast
            push_cast at hcast ⊢
            rw [ite_eq_left hwt_ok.1]
            wr_linarith
          · exact (Assn.noDebt_block _ _).mul
              ((Assn.noDebt_free _ _).mul ((Assn.noDebt_tank _ _).mul
                ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_block _ _).mul
                  ((Assn.noDebt_list _ _).mul ((Assn.noDebt_pointsTo _ _).mul
                    ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_block _ _).mul
                      ((Assn.noDebt_list _ _).mul ((Assn.noDebt_block _ _).mul
                        ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_pointsTo _ _).mul
                          ((Assn.noDebt_block _ _).mul ((Assn.noDebt_free _ _).mul
                            (Assn.noDebt_list _ _)))))))))))))))
      · -- Subbranch A1b: `ok = 0` (below threshold in planar branch → `smallP`).
        have hnot_all : ¬ (θ_rm (0, H.n) ≤ G.size + rwLen ∧ kVal ≤ G.size ∧ θ_wt kVal ≤ G.size) := by
          rintro ⟨h1, h2, h3⟩
          have hrm1 : rmOk = 1 := by
            have : rmOk = if θ_rm (0, H.n) ≤ G.size + rwLen then 1 else 0 := by assumption
            rw [this, ite_eq_left h1]
          have hkpos : 0 < kVal := planarForcingBound_pos H.n
          have hk1 : k = kVal := hk_eq.trans (ite_eq_left ⟨h2, h3⟩)
          have hok0 : rmOk * k = 0 := hcond_2
          rw [hrm1, hk1, Nat.one_mul] at hok0
          wr_omega
        have hbrSp_eq : brSp = smallDecompositionSpace d_sm H G := by
          dsimp only [brSp, decomposeBranchSpace]
          rw [ite_eq_left hHplanar, ite_eq_right hnot_all]
        have hsm_split : (brFits - wtFSp) + brSp =
            smallDecompositionSpace d_sm H G + (brFits - wtFSp) := by
          rw [hbrSp_eq]; wr_omega
        sep_apply (congrArg (Assn.free (h2 + wtFSp)) hsm_split)
        sep_apply (Assn.list_append 0 H.encode G.encode).symm
        have hinp_fit : 0 + inp.length < 2 ^ w := by wr_omega
        have hsm_fit : h2 + wtFSp + smallDecompositionSpace d_sm H G + (brFits - wtFSp) < 2 ^ w := by
          rw [hbrSp_eq] at htot_bd; wr_omega
        sep_step from (H, G, brFits - wtFSp) with
          hsm_lo hsm_hi hsm_v_le hsm_ans
        sep_step
        sep_step
        have hout_le_sm : out.length ≤ smallDecompositionSpace d_sm H G := by wr_omega
        have hout_le_sc : out.length ≤ sc := hout_le_sm.trans hsm_le_sc
        sep_apply block_zero_split_for_copy hin_le_sc hout_le_sc
        sep_step from out
        have hbeta_le : β_sm H.encode ≤ decomposeBeta R β_sp β_sm H.encode := by
          unfold decomposeBeta; exact le_trans (le_max_right _ _) (le_max_right _ _)
        have hans : IsDecompositionAnswer H G (decomposeBeta R β_sp β_sm H.encode) out :=
          hsm_ans.mono hbeta_le
        have hout_bd : out.length ≤ decomposeOutBound R L θ_rm C_wt θ_wt θ_sp d_sm H G := by
          unfold decomposeOutBound
          rw [ite_eq_right (Nat.ne_of_gt hHn_pos), ite_eq_left hHplanar, ite_eq_right hnot_all]
          exact hout_le_sm
        sep_run
        refine ((Assn.noDebt_credits ?_).mul ?_).le_gc
        · have htime_cmp :
              (20 * E + 20) + planSp + 8300 * (H.n + H.m + 1) + T_frm (0, H.n) (G.size + rwLen) +
              (1150 * H.n + (if kVal ≤ G.size then T_fwt kVal G.size else 0) + 200) +
              (20 * (dF_wt + 1) + 20) +
              T_sm H.encode G.size + (17 * out.length + 10) + 300 ≤
              decomposeTime E dF_wt d_sm R L θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp
                T_sm splitTimeCoeff H G := by
            unfold decomposeTime
            dsimp only
            rw [ite_eq_left hHplanar, ite_eq_right hnot_all]
            dsimp only [rwLen, kVal, planSp] at *
            wr_omega
          have hcast := Int.ofNat_le.mpr htime_cmp
          push_cast at hcast ⊢
          wr_linarith
        · exact (Assn.noDebt_block _ _).mul
            ((Assn.noDebt_free _ _).mul ((Assn.noDebt_tank _ _).mul
              ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_block _ _).mul
                ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_pointsTo _ _).mul
                  ((Assn.noDebt_block _ _).mul ((Assn.noDebt_block _ _).mul
                    ((Assn.noDebt_free _ _).mul (Assn.noDebt_list _ _))))))))))
    · -- Subbranch A2: `H` is non-planar (`isPlanar = 0`).
      have hisP0 : isPlanar = 0 := hcond_1
      have hHnonplan : ¬ H.EmbedsIn 2 True := fun hp => by
        have := hisP_iff.mpr hp; wr_omega
      let spFitsSp := fitsSpace dF_sp H.encode.length G.size
      have hspFits_le : spFitsSp ≤ brFits := le_max_right _ _
      have hrem_split : brFits + brSp = spFitsSp + ((brFits - spFitsSp) + brSp) := by wr_omega
      sep_apply (congrArg (Assn.free h2) hrem_split)
      have hsp_fits_fit : h2 + spFitsSp + ((brFits - spFitsSp) + brSp) < 2 ^ w := by wr_omega
      sep_step from (H, G.size, (brFits - spFitsSp) + brSp) with hh3_lo hh3_hi
      sep_step
      have hrmOk_le1 : rmOk ≤ 1 := by
        have : rmOk = if θ_rm (0, H.n) ≤ G.size + rwLen then 1 else 0 := by assumption
        split_ifs at this <;> wr_omega
      have hspOk_le1 : spOk ≤ 1 := by
        have : spOk = if θ_sp H.encode ≤ G.size then 1 else 0 := by assumption
        split_ifs at this <;> wr_omega
      have hok_lt : rmOk * spOk < 2 ^ w := by
        have : rmOk * spOk ≤ 1 := Nat.mul_le_mul hrmOk_le1 hspOk_le1
        wr_omega
      sep_step
      sep_step
      · -- Subbranch A2a: `ok ≠ 0` (both `rmFits` and `spFits` passed!).
        have hrm_ok : θ_rm (0, H.n) ≤ G.size + rwLen := by
          have : rmOk = if θ_rm (0, H.n) ≤ G.size + rwLen then 1 else 0 := by assumption
          by_contra hno
          rw [ite_eq_right hno] at this
          have : rmOk * spOk = 0 := by rw [this]; simp
          exact hcond_2 this
        have hsp_ok : θ_sp H.encode ≤ G.size := by
          have : spOk = if θ_sp H.encode ≤ G.size then 1 else 0 := by assumption
          by_contra hno
          rw [ite_eq_right hno] at this
          have : rmOk * spOk = 0 := by rw [this]; simp
          exact hcond_2 this
        let rmBud := T_rm (0, H.n) (G.size + rwLen)
        let grBud := T_bsp H.encode G.size + growForestSpace (R H.encode) splitSpaceCoeff G
        have hbrSp_eq : brSp = rwLen + rmBud + max rmBud grBud := by
          dsimp only [brSp, decomposeBranchSpace]
          rw [ite_eq_right hHnonplan, ite_eq_left ⟨hrm_ok, hsp_ok⟩]
        have hrows_enc : (encodeConcreteRows [unrootedRow H]).length = rwLen :=
          unrootedAllowed_length H
        have hbrSp_split : (brFits - spFitsSp) + brSp =
            (encodeConcreteRows [unrootedRow H]).length +
            (T_rm (0, H.n) (G.size + (encodeConcreteRows [unrootedRow H]).length) +
              (max rmBud grBud + (brFits - spFitsSp))) := by
          rw [hrows_enc, hbrSp_eq]; dsimp only [rmBud]; wr_omega
        sep_apply (congrArg (Assn.free h3) hbrSp_split)
        sep_apply (Assn.list_append 0 H.encode G.encode).symm
        have hq_fit : h3 + (encodeConcreteRows [unrootedRow H]).length +
            T_rm (0, H.n) (G.size + (encodeConcreteRows [unrootedRow H]).length) +
            (max rmBud grBud + (brFits - spFitsSp)) < 2 ^ w := by
          rw [hrows_enc]; rw [hbrSp_eq] at htot_bd; dsimp only [rmBud] at htot_bd ⊢; wr_omega
        sep_step from (H, G, max rmBud grBud + (brFits - spFitsSp)) with
          hq_lo hq_hi hv_le hq_res
        rw [hrows_enc] at hq_lo hv_le ⊢
        sep_step
        sep_step
        sep_step
        sep_step
        · -- Hit: `qLen ≠ 0` (`res = some (R, W)`).
          cases hres_eq : res with
          | none =>
            simp only [hres_eq, rootedQueryWords, List.length_nil] at hqLen
            exact (hcond_3 hqLen).elim
          | some rwPair =>
            obtain ⟨Rrow, W⟩ := rwPair
            rw [hres_eq] at hq_res hq_hi hqLen
            have hR_eq : Rrow = unrootedRow H := List.mem_singleton.mp hq_res.1
            subst hR_eq
            have hWvalid : W.IsValid G [] (unrootedRow H) := hq_res.2
            have hModel : (MinorModel.mk W.branches W.joinEdges).IsModel H G :=
              unrootedWitness_isModel hH hWvalid
            let minorWords := 0 :: (MinorModel.mk W.branches W.joinEdges).encode
            obtain ⟨hm_le_W, hm_lin⟩ := unrootedHit_length_le hWvalid
            have hW_le_rm : W.encode.length ≤ rmBud := by
              simp only [rootedQueryWords, List.length_append] at hq_hi
              wr_omega
            have hm_le_rm : minorWords.length ≤ rmBud := hm_le_W.trans hW_le_rm
            have hm_le_sc : minorWords.length ≤ sc := hm_le_rm.trans (hrm_le_sc hrm_ok)
            have hrow_len : (unrootedRow H).encode.length = H.encode.length + H.n + 1 :=
              unrootedRow_encode_length H
            simp only [rootedQueryWords]
            sep_apply Assn.list_append outPtr (unrootedRow H).encode W.encode
            rw [hrow_len]
            have hm_eq_sum : 1 + (encLists W.branches).length + (encList W.joinEdges).length =
                minorWords.length := by
              simp only [minorWords, MinorModel.encode, List.length_cons, List.length_append]; wr_omega
            have hv_free_split : max rmBud grBud + (brFits - spFitsSp) =
                1 + (encLists W.branches).length + (encList W.joinEdges).length +
                (max rmBud grBud - minorWords.length + (brFits - spFitsSp)) := by
              have : rmBud ≤ max rmBud grBud := le_max_left _ _; wr_omega
            sep_apply (congrArg (Assn.free v) hv_free_split)
            sep_apply free_for_unrooted_answer v W _
            have hWfit : outPtr + H.encode.length + H.n + 1 + W.encode.length < 2 ^ w := by
              simp only [rootedQueryWords, List.length_append, hrow_len] at hq_hi
              wr_omega
            have hv_out_fit : v + 1 + (encLists W.branches).length + (encList W.joinEdges).length < 2 ^ w := by
              wr_omega
            have harg_off : outPtr + H.encode.length + H.n + 1 = outPtr + (H.encode.length + H.n + 1) := by wr_omega
            rw [← harg_off]
            sep_step from W
            sep_apply (Assn.list_append 0 H.encode G.encode).symm
            sep_apply block_zero_split_for_copy hin_le_sc hm_le_sc
            sep_step from minorWords
            have hans : IsDecompositionAnswer H G (decomposeBeta R β_sp β_sm H.encode) minorWords :=
              Or.inl ⟨MinorModel.mk W.branches W.joinEdges, hModel, rfl⟩
            have hout_bd : minorWords.length ≤
                decomposeOutBound R L θ_rm C_wt θ_wt θ_sp d_sm H G := by
              unfold decomposeOutBound
              rw [ite_eq_right (Nat.ne_of_gt hHn_pos), ite_eq_right hHnonplan, ite_eq_left ⟨hrm_ok, hsp_ok⟩]
              exact hm_lin.trans (le_max_left _ _)
            sep_run
            refine ((Assn.noDebt_credits ?_).mul ?_).le_gc
            · have htime_cmp :
                  (20 * E + 20) + planSp + 8300 * (H.n + H.m + 1) + T_frm (0, H.n) (G.size + rwLen) +
                  T_fsp H.encode G.size + (rmBud + 17 * H.encode.length + 150) +
                  (100 * W.encode.length + 150) + (17 * minorWords.length + 10) + 300 ≤
                  decomposeTime E dF_wt d_sm R L θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp
                    T_sm splitTimeCoeff H G := by
                unfold decomposeTime
                dsimp only
                rw [ite_eq_right hHnonplan, ite_eq_left ⟨hrm_ok, hsp_ok⟩]
                have hmax : 117 * rmBud + 200 ≤ max (117 * rmBud + 200)
                    (T_bsp H.encode G.size + growForestTime (R H.encode) (L H.encode) splitTimeCoeff G +
                      17 * growOutputCoeff (R H.encode) (L H.encode) * (G.size + 1) + 100) :=
                  le_max_left _ _
                dsimp only [rwLen, rmBud, planSp] at hmax hW_le_rm hm_le_rm ⊢
                wr_omega
              have hcast := Int.ofNat_le.mpr htime_cmp
              dsimp only [rmBud] at hcast
              push_cast at hcast ⊢
              wr_linarith
            · exact (Assn.noDebt_block _ _).mul
                ((Assn.noDebt_free _ _).mul ((Assn.noDebt_tank _ _).mul
                  ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_block _ _).mul
                    ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_block _ _).mul
                      ((Assn.noDebt_list _ _).mul ((Assn.noDebt_pointsTo _ _).mul
                        ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_block _ _).mul
                          ((Assn.noDebt_list _ _).mul ((Assn.noDebt_block _ _).mul
                            ((Assn.noDebt_free _ _).mul ((Assn.noDebt_list _ _).mul
                              (Assn.noDebt_list _ _)))))))))))))))
        · -- Miss: `qLen = 0` (`res = none`), call `spBoundP` then `runGrowForest`.
          have hres_none : res = none := (rootedQueryWords_length_eq_zero_iff res).mp (hqLen.symm.trans hcond_3)
          have hnoMinor : ¬ H.HasMinor G := (unrootedQuery_correct hH hq_res).1 hres_none
          obtain ⟨h4R_fit, h10R_fit, hR_fit, hgr_words_sc, hsp_space_ok, hsp_time_ok⟩ :=
            hgr_fit hHnonplan hsp_ok
          have hbeta_sp_fit : β_sp H.encode < 2 ^ w := hspBetaFit H G hHnonplan hsp_ok hFit_orig
          have hv_gr_split : max rmBud grBud + (brFits - spFitsSp) =
              T_bsp H.encode G.size +
              (growForestSpace (R H.encode) splitSpaceCoeff G +
                (max rmBud grBud - grBud + (brFits - spFitsSp))) := by
            have : grBud ≤ max rmBud grBud := le_max_right _ _
            dsimp only [grBud] at this ⊢; wr_omega
          sep_apply (congrArg (Assn.free v) hv_gr_split)
          have hspb_fit : v + T_bsp H.encode G.size +
              (growForestSpace (R H.encode) splitSpaceCoeff G +
                (max rmBud grBud - grBud + (brFits - spFitsSp))) < 2 ^ w := by wr_omega
          sep_step from (H, G.size,
              growForestSpace (R H.encode) splitSpaceCoeff G +
                (max rmBud grBud - grBud + (brFits - spFitsSp))) with hv2_lo hv2_hi
          sep_step
          have hGfit : H.encode.length + G.encode.length < 2 ^ w := by wr_omega
          have hgf_fit : v2 + growForestSpace (R H.encode) splitSpaceCoeff G +
              (max rmBud grBud - grBud + (brFits - spFitsSp)) < 2 ^ w := by wr_omega
          sep_step from (H, G, max rmBud grBud - grBud + (brFits - spFitsSp)) with
            hgf_eq hgf_lo hgf_sc_le hgf_lin_le hgf_ans hgf_v3_le
          sep_step
          sep_step
          -- Copy `words` from `outPtr` to `0`.
          have hwords_le_sc : words.length ≤ sc := hgf_sc_le.trans hgr_words_sc
          sep_apply (Assn.list_append 0 H.encode G.encode).symm
          sep_apply block_zero_split_for_copy hin_le_sc hwords_le_sc
          sep_step from words
          have hbeta_le : max (6 * R H.encode) (β_sp H.encode) ≤ decomposeBeta R β_sp β_sm H.encode := by
            unfold decomposeBeta; exact le_max_left _ _
          have hans : IsDecompositionAnswer H G (decomposeBeta R β_sp β_sm H.encode) words :=
            hgf_ans.mono hbeta_le
          have hout_bd : words.length ≤ decomposeOutBound R L θ_rm C_wt θ_wt θ_sp d_sm H G := by
            unfold decomposeOutBound
            rw [ite_eq_right (Nat.ne_of_gt hHn_pos), ite_eq_right hHnonplan, ite_eq_left ⟨hrm_ok, hsp_ok⟩]
            exact hgf_lin_le.trans (le_max_right _ _)
          sep_run
          refine ((Assn.noDebt_credits ?_).mul ?_).le_gc
          · have htime_cmp :
                (20 * E + 20) + planSp + 8300 * (H.n + H.m + 1) + T_frm (0, H.n) (G.size + rwLen) +
                T_fsp H.encode G.size + (rmBud + 17 * H.encode.length + 150) +
                T_bsp H.encode G.size + growForestTime (R H.encode) (L H.encode) splitTimeCoeff G +
                (17 * words.length + 10) + 300 ≤
                decomposeTime E dF_wt d_sm R L θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp
                  T_sm splitTimeCoeff H G := by
              unfold decomposeTime
              dsimp only
              rw [ite_eq_right hHnonplan, ite_eq_left ⟨hrm_ok, hsp_ok⟩]
              have hmax : T_bsp H.encode G.size +
                  growForestTime (R H.encode) (L H.encode) splitTimeCoeff G +
                  17 * growOutputCoeff (R H.encode) (L H.encode) * (G.size + 1) + 100 ≤
                  max (117 * rmBud + 200) (T_bsp H.encode G.size +
                    growForestTime (R H.encode) (L H.encode) splitTimeCoeff G +
                    17 * growOutputCoeff (R H.encode) (L H.encode) * (G.size + 1) + 100) :=
                le_max_right _ _
              have h17 : 17 * words.length ≤
                  17 * growOutputCoeff (R H.encode) (L H.encode) * (G.size + 1) := by
                rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 17 hgf_lin_le
              dsimp only [rwLen, rmBud, planSp] at hmax ⊢
              wr_omega
            have hcast := Int.ofNat_le.mpr htime_cmp
            dsimp only [rmBud] at hcast
            push_cast at hcast ⊢
            wr_linarith
          · exact (Assn.noDebt_block _ _).mul
              ((Assn.noDebt_free _ _).mul ((Assn.noDebt_tank _ _).mul
                ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_block _ _).mul
                  ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_block _ _).mul
                    ((Assn.noDebt_list _ _).mul ((Assn.noDebt_pointsTo _ _).mul
                      ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_block _ _).mul
                        ((Assn.noDebt_list _ _).mul ((Assn.noDebt_block _ _).mul
                          ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_pointsTo _ _).mul
                            ((Assn.noDebt_block _ _).mul ((Assn.noDebt_pointsTo _ _).mul
                              ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_block _ _).mul
                                ((Assn.noDebt_free _ _).mul
                                  (Assn.noDebt_list _ _))))))))))))))))))))
      · -- Subbranch A2b: `ok = 0` (below threshold in non-planar branch → `smallP`).
        have hnot_all : ¬ (θ_rm (0, H.n) ≤ G.size + rwLen ∧ θ_sp H.encode ≤ G.size) := by
          rintro ⟨h1, h2⟩
          have hrm1 : rmOk = 1 := by
            have : rmOk = if θ_rm (0, H.n) ≤ G.size + rwLen then 1 else 0 := by assumption
            rw [this, ite_eq_left h1]
          have hsp1 : spOk = 1 := by
            have : spOk = if θ_sp H.encode ≤ G.size then 1 else 0 := by assumption
            rw [this, ite_eq_left h2]
          have hok0 : rmOk * spOk = 0 := hcond_2
          rw [hrm1, hsp1] at hok0
          wr_omega
        have hbrSp_eq : brSp = smallDecompositionSpace d_sm H G := by
          dsimp only [brSp, decomposeBranchSpace]
          rw [ite_eq_right hHnonplan, ite_eq_right hnot_all]
        have hsm_split : (brFits - spFitsSp) + brSp =
            smallDecompositionSpace d_sm H G + (brFits - spFitsSp) := by
          rw [hbrSp_eq]; wr_omega
        sep_apply (congrArg (Assn.free h3) hsm_split)
        sep_apply (Assn.list_append 0 H.encode G.encode).symm
        have hinp_fit : 0 + inp.length < 2 ^ w := by wr_omega
        have hsm_fit : h3 + smallDecompositionSpace d_sm H G + (brFits - spFitsSp) < 2 ^ w := by
          rw [hbrSp_eq] at htot_bd; wr_omega
        sep_step from (H, G, brFits - spFitsSp) with
          hsm_lo hsm_hi hsm_v_le hsm_ans
        sep_step
        sep_step
        have hout_le_sm : out.length ≤ smallDecompositionSpace d_sm H G := by wr_omega
        have hout_le_sc : out.length ≤ sc := hout_le_sm.trans hsm_le_sc
        sep_apply block_zero_split_for_copy hin_le_sc hout_le_sc
        sep_step from out
        have hbeta_le : β_sm H.encode ≤ decomposeBeta R β_sp β_sm H.encode := by
          unfold decomposeBeta; exact le_trans (le_max_right _ _) (le_max_right _ _)
        have hans : IsDecompositionAnswer H G (decomposeBeta R β_sp β_sm H.encode) out :=
          hsm_ans.mono hbeta_le
        have hout_bd : out.length ≤ decomposeOutBound R L θ_rm C_wt θ_wt θ_sp d_sm H G := by
          unfold decomposeOutBound
          rw [ite_eq_right (Nat.ne_of_gt hHn_pos), ite_eq_right hHnonplan, ite_eq_right hnot_all]
          exact hout_le_sm
        sep_run
        refine ((Assn.noDebt_credits ?_).mul ?_).le_gc
        · have htime_cmp :
              (20 * E + 20) + planSp + 8300 * (H.n + H.m + 1) + T_frm (0, H.n) (G.size + rwLen) +
              T_fsp H.encode G.size + T_sm H.encode G.size + (17 * out.length + 10) + 300 ≤
              decomposeTime E dF_wt d_sm R L θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp
                T_sm splitTimeCoeff H G := by
            unfold decomposeTime
            dsimp only
            rw [ite_eq_right hHnonplan, ite_eq_right hnot_all]
            dsimp only [rwLen, planSp] at *
            wr_omega
          have hcast := Int.ofNat_le.mpr htime_cmp
          push_cast at hcast ⊢
          wr_linarith
        · exact (Assn.noDebt_block _ _).mul
            ((Assn.noDebt_free _ _).mul ((Assn.noDebt_tank _ _).mul
              ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_block _ _).mul
                ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_block _ _).mul
                  ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_pointsTo _ _).mul
                    ((Assn.noDebt_block _ _).mul ((Assn.noDebt_block _ _).mul
                      ((Assn.noDebt_free _ _).mul (Assn.noDebt_list _ _))))))))))))
  · -- Branch B: `H.n = 0`.
    have hHn0 : H.n = 0 := hcond
    have hHm0 : H.m = 0 := by
      cases he : H.edges with
      | nil => simp [Graph.m, he]
      | cons e es =>
        have hlt := (hH.1 e (he ▸ List.mem_cons_self)).1
        wr_omega
    have hHedges0 : edgeCells H.edges = [] := by
      cases he : H.edges with
      | nil => rfl
      | cons e es =>
        have hlt := (hH.1 e (he ▸ List.mem_cons_self)).1
        wr_omega
    have hHenc2 : H.encode.length = 2 := by wr_omega
    rw [hHedges0, hHenc2]
    sep_apply (show Assn.list 2 ([] : List ℕ) = 1 from Assn.list_nil 2)
    sep_apply graph_encode_head_cells G 2
    sep_step
    sep_step
    sep_step
    sep_apply (show (0 ↦ 0) * (1 ↦ 0) * (2 ↦ 0) = Assn.list 0 [0, 0, 0] by
      simp [Assn.list_cons, mul_assoc])
    have hans0 : IsDecompositionAnswer H G (decomposeBeta R β_sp β_sm H.encode) [0, 0, 0] :=
      emptyTarget_answer hH hHn0
    have hout0 : ([0, 0, 0] : List ℕ).length ≤
        decomposeOutBound R L θ_rm C_wt θ_wt θ_sp d_sm H G := by
      unfold decomposeOutBound
      rw [ite_eq_left hHn0]
      decide
    have htime0 : 500 ≤ decomposeTime E dF_wt d_sm R L θ_rm T_rm T_frm C_wt θ_wt T_fwt
        θ_sp T_fsp T_bsp T_sm splitTimeCoeff H G := by
      unfold decomposeTime
      dsimp only
      wr_omega
    sep_run

/-! ## Linking the single deterministic program `Decompose(G, H)` -/

/-- Driver module for `Decompose(G, H)` with `"decompose"` at position `0`. -/
def decomposeMod (E dF_wt : ℕ)
    (rmQuery rmFits wtEntry wtFits _spEntry spFits spBound smEntry : String) : Module String :=
  ⟨[("decompose", fun i => decomposeMain (i "dec:powE") (i "dec:powWtFits")
      (i "pl:targetPlanarity") (i ("rm:" ++ rmFits)) (i "dec:planWidthFits")
      (i ("sp:" ++ spFits)) (i ("sm:" ++ smEntry)) (i "dec:query")
      (i "dec:writeMinor") (i "dec:planDecomp") (i ("sp:" ++ spBound))
      (i "growForest") (i "dec:copy")),
    ("dec:powE", fun _ => powConst E),
    ("dec:powWtFits", fun _ => powConst (dF_wt + 1)),
    ("dec:copy", fun _ => WordRAM.Std.copy),
    ("dec:forcingPow", fun _ => forcingMulPow),
    ("dec:forcingBound", fun i => cappedForcingBound (i "dec:forcingPow")),
    ("dec:planWidthFits", fun i => fittingPlanarWidth (i "dec:forcingBound") (i ("wt:" ++ wtFits))),
    ("dec:prepareUnrooted", fun i => prepareUnrooted (i "dec:copy")),
    ("dec:testUnrooted", fun i => testUnrooted (i "dec:prepareUnrooted") (i ("rm:" ++ rmQuery))),
    ("dec:query", fun i => decomposeQuery (i "dec:testUnrooted")),
    ("dec:skipLists", fun i => skipEncodedLists (i "dec:skipLists")),
    ("dec:writeMinor", fun i => writeUnrootedAnswer (i "dec:skipLists") (i "dec:copy")),
    ("dec:writePlanar", fun i => writePlanarAnswer (i "dec:copy")),
    ("dec:planDecomp", fun i => decomposePlanar (i ("wt:" ++ wtEntry)) (i "dec:writePlanar"))]⟩

theorem decomposeMod_noRand (E dF_wt : ℕ)
    (rmQuery rmFits wtEntry wtFits spEntry spFits spBound smEntry : String) :
    (decomposeMod E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound smEntry).NoRand := by
  unfold decomposeMod
  wram_no_rand

/-- Complete linked module list of `Decompose(G, H)`: `"decompose"` is procedure `0`. -/
def decomposeMods (E dF_wt : ℕ)
    (rmQuery rmFits wtEntry wtFits spEntry spFits spBound smEntry : String)
    (mRM mWT mSp mSm : Module String) : List (Module String) :=
  decomposeMod E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound smEntry ::
  growForestModules ("sp:" ++ spEntry) ++
  planarTargetModules.map (renameModule ("pl:" ++ ·)) ++
  [renameModule ("rm:" ++ ·) mRM,
   renameModule ("wt:" ++ ·) mWT,
   renameModule ("sp:" ++ ·) mSp,
   renameModule ("sm:" ++ ·) mSm]

/-- The single deterministic word-RAM program `Decompose(G, H)`. -/
def decomposeProg (E dF_wt : ℕ)
    (rmQuery rmFits wtEntry wtFits spEntry spFits spBound smEntry : String)
    (mRM mWT mSp mSm : Module String) : Program :=
  link (decomposeMods E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound smEntry mRM mWT mSp mSm)

private lemma str_prefix_injective (p : String) : Function.Injective (p ++ ·) := by
  intro a b h
  have hl : (p ++ a).toList = (p ++ b).toList := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  exact String.toList_inj.mp (List.append_cancel_left hl)

private lemma str_prefix_ne_two {p q : String} (hpq : p.toList.take 2 ≠ q.toList.take 2)
    (hp2 : p.toList.length ≥ 2) (hq2 : q.toList.length ≥ 2)
    (a b : String) : p ++ a ≠ q ++ b := by
  intro h
  have hl := congrArg (fun s => s.toList.take 2) h
  rw [String.toList_append, String.toList_append, List.take_append_of_le_length hp2,
    List.take_append_of_le_length hq2] at hl
  exact hpq hl

private lemma linkNames_append (ms₁ ms₂ : List (Module String)) :
    linkNames (ms₁ ++ ms₂) = linkNames ms₁ ++ linkNames ms₂ := by
  unfold linkNames
  induction ms₁ with
  | nil => simp [linkProcs]
  | cons m ms ih =>
    simp only [List.cons_append, linkProcs_cons, List.map_append, List.append_assoc, ih]

private lemma linkNames_map_rename (f : String → String) (ms : List (Module String)) :
    linkNames (ms.map (renameModule f)) = (linkNames ms).map f := by
  unfold linkNames
  induction ms with
  | nil => simp [linkProcs]
  | cons m ms ih =>
    simp only [List.map_cons, linkProcs_cons, List.map_append, ih]
    congr 1
    exact renameModule_names f m

private lemma mem_prefixed_of_ne_take3 {l l' : List String} {p : String}
    (hp : p.toList.length = 3)
    (h : ∀ s ∈ l, s.toList.take 3 ≠ p.toList) :
    ∀ x ∈ l, ∀ y ∈ List.map (p ++ ·) l', x ≠ y := by
  intro x hx y hy heq
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
  have h1 := h x hx
  rw [heq, String.toList_append, List.take_append_of_le_length (by wr_omega), List.take_of_length_le (by wr_omega)] at h1
  exact h1 rfl

theorem decomposeMods_names_nodup (E dF_wt : ℕ)
    (rmQuery rmFits wtEntry wtFits spEntry spFits spBound smEntry : String)
    {mRM mWT mSp mSm : Module String}
    (hRM : mRM.names.Nodup) (hWT : mWT.names.Nodup)
    (hSp : mSp.names.Nodup) (hSm : mSm.names.Nodup) :
    (linkNames (decomposeMods E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound smEntry
      mRM mWT mSp mSm)).Nodup := by
  let baseMods := decomposeMod E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound smEntry ::
    growForestModules ("sp:" ++ spEntry)
  have hbase_names : linkNames baseMods =
      ["decompose", "dec:powE", "dec:powWtFits", "dec:copy", "dec:forcingPow",
        "dec:forcingBound", "dec:planWidthFits", "dec:prepareUnrooted", "dec:testUnrooted",
        "dec:query", "dec:skipLists", "dec:writeMinor", "dec:writePlanar", "dec:planDecomp"] ++
      linkNames (growForestModules ("sp:" ++ spEntry)) := by
    simp [baseMods, linkNames, linkProcs_cons, decomposeMod]
  have hbase_eq : linkNames baseMods =
      ["decompose", "dec:powE", "dec:powWtFits", "dec:copy", "dec:forcingPow",
        "dec:forcingBound", "dec:planWidthFits", "dec:prepareUnrooted", "dec:testUnrooted",
        "dec:query", "dec:skipLists", "dec:writeMinor", "dec:writePlanar", "dec:planDecomp"] ++
      growForestModule.names ++
      ["grow", "grow.splitSetup", "grow.split", "grow.weights", "grow.setup",
        "grow.mark", "grow.markList", "grow.buckets", "grow.bucket",
        "grow.vertexPairs", "grow.edgePairs", "grow.emit", "grow.saveRecord",
        "grow.appendRecord", "grow.openFrame", "grow.scan", "grow.traverseAt"] ++
      growTraversalModule.names ++ growChildModule.names ++ growNodeModule.names ++
      growDrawingModule.names ++ incMod.names ++ compOffMod.names ++ adjMod.names ++
      arrayMod.names := by
    rw [hbase_names, growForestModules_names]
    simp only [List.append_assoc]
  have hbase_nd : (linkNames baseMods).Nodup := by
    rw [hbase_eq, growChildModule_names, growNodeModule_names, growDrawingModule_names]
    exact nodup_of_check (by decide)
  have hbase_no_pref : ∀ p ∈ (["pl:", "rm:", "wt:", "sp:", "sm:"] : List String),
      ∀ s ∈ linkNames baseMods, s.toList.take 3 ≠ p.toList := by
    rw [hbase_eq, growChildModule_names, growNodeModule_names, growDrawingModule_names]
    decide
  have hln : linkNames (decomposeMods E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound smEntry
      mRM mWT mSp mSm) =
      linkNames baseMods ++
      ((linkNames planarTargetModules).map ("pl:" ++ ·) ++
       (mRM.names.map ("rm:" ++ ·) ++
        (mWT.names.map ("wt:" ++ ·) ++
         (mSp.names.map ("sp:" ++ ·) ++ mSm.names.map ("sm:" ++ ·))))) := by
    have hmods_eq : decomposeMods E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound smEntry
        mRM mWT mSp mSm =
        baseMods ++ (planarTargetModules.map (renameModule ("pl:" ++ ·)) ++
        [renameModule ("rm:" ++ ·) mRM, renameModule ("wt:" ++ ·) mWT,
         renameModule ("sp:" ++ ·) mSp, renameModule ("sm:" ++ ·) mSm]) := by
      simp only [decomposeMods, baseMods, List.cons_append, List.append_assoc]
    rw [hmods_eq, linkNames_append, linkNames_append, linkNames_map_rename]
    congr 2
    simp [linkNames, linkProcs_cons, linkProcs_nil, renameModule, Module.names, List.map_map]
    rfl
  rw [hln]
  have hpl_nd : ((linkNames planarTargetModules).map ("pl:" ++ ·)).Nodup :=
    planarTargetModules_names_nodup.map (str_prefix_injective "pl:")
  have hrm_nd : (mRM.names.map ("rm:" ++ ·)).Nodup := hRM.map (str_prefix_injective "rm:")
  have hwt_nd : (mWT.names.map ("wt:" ++ ·)).Nodup := hWT.map (str_prefix_injective "wt:")
  have hsp_nd : (mSp.names.map ("sp:" ++ ·)).Nodup := hSp.map (str_prefix_injective "sp:")
  have hsm_nd : (mSm.names.map ("sm:" ++ ·)).Nodup := hSm.map (str_prefix_injective "sm:")
  have hsp_sm : (mSp.names.map ("sp:" ++ ·) ++ mSm.names.map ("sm:" ++ ·)).Nodup :=
    List.nodup_append.mpr ⟨hsp_nd, hsm_nd, fun x hx y hy => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact str_prefix_ne_two (by decide) (by decide) (by decide) a b⟩
  have hwt_rest : (mWT.names.map ("wt:" ++ ·) ++ (mSp.names.map ("sp:" ++ ·) ++ mSm.names.map ("sm:" ++ ·))).Nodup :=
    List.nodup_append.mpr ⟨hwt_nd, hsp_sm, fun x hx y hy => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      rcases List.mem_append.mp hy with hy | hy <;> obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      · exact str_prefix_ne_two (by decide) (by decide) (by decide) a b
      · exact str_prefix_ne_two (by decide) (by decide) (by decide) a b⟩
  have hrm_rest : (mRM.names.map ("rm:" ++ ·) ++
      (mWT.names.map ("wt:" ++ ·) ++ (mSp.names.map ("sp:" ++ ·) ++ mSm.names.map ("sm:" ++ ·)))).Nodup :=
    List.nodup_append.mpr ⟨hrm_nd, hwt_rest, fun x hx y hy => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
        exact str_prefix_ne_two (by decide) (by decide) (by decide) a b
      · rcases List.mem_append.mp hy with hy | hy <;> obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
        · exact str_prefix_ne_two (by decide) (by decide) (by decide) a b
        · exact str_prefix_ne_two (by decide) (by decide) (by decide) a b⟩
  have hpl_rest : ((linkNames planarTargetModules).map ("pl:" ++ ·) ++
      (mRM.names.map ("rm:" ++ ·) ++
       (mWT.names.map ("wt:" ++ ·) ++ (mSp.names.map ("sp:" ++ ·) ++ mSm.names.map ("sm:" ++ ·))))).Nodup :=
    List.nodup_append.mpr ⟨hpl_nd, hrm_rest, fun x hx y hy => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
        exact str_prefix_ne_two (by decide) (by decide) (by decide) a b
      · rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
          exact str_prefix_ne_two (by decide) (by decide) (by decide) a b
        · rcases List.mem_append.mp hy with hy | hy <;> obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
          · exact str_prefix_ne_two (by decide) (by decide) (by decide) a b
          · exact str_prefix_ne_two (by decide) (by decide) (by decide) a b⟩
  refine List.nodup_append.mpr ⟨hbase_nd, hpl_rest, fun x hx y hy => ?_⟩
  rcases List.mem_append.mp hy with hy | hy
  · exact mem_prefixed_of_ne_take3 (p := "pl:") (by decide) (hbase_no_pref "pl:" (by simp)) x hx y hy
  · rcases List.mem_append.mp hy with hy | hy
    · exact mem_prefixed_of_ne_take3 (p := "rm:") (by decide) (hbase_no_pref "rm:" (by simp)) x hx y hy
    · rcases List.mem_append.mp hy with hy | hy
      · exact mem_prefixed_of_ne_take3 (p := "wt:") (by decide) (hbase_no_pref "wt:" (by simp)) x hx y hy
      · rcases List.mem_append.mp hy with hy | hy
        · exact mem_prefixed_of_ne_take3 (p := "sp:") (by decide) (hbase_no_pref "sp:" (by simp)) x hx y hy
        · exact mem_prefixed_of_ne_take3 (p := "sm:") (by decide) (hbase_no_pref "sm:" (by simp)) x hx y hy

theorem decomposeProg_isDeterministic (E dF_wt : ℕ)
    (rmQuery rmFits wtEntry wtFits spEntry spFits spBound smEntry : String)
    {mRM mWT mSp mSm : Module String}
    (hRM : mRM.NoRand) (hWT : mWT.NoRand) (hSp : mSp.NoRand) (hSm : mSm.NoRand) :
    (decomposeProg E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound smEntry
      mRM mWT mSp mSm).IsDeterministic := by
  refine link_isDeterministic fun m hm => ?_
  unfold decomposeMods at hm
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hm
  rcases hm with (((rfl | hm) | ⟨m₀, hm₀, rfl⟩) | (rfl | rfl | rfl | rfl))
  · exact decomposeMod_noRand E dF_wt rmQuery rmFits wtEntry wtFits spEntry spFits spBound smEntry
  · exact growForestModules_noRand ("sp:" ++ spEntry) m hm
  · refine renameModule_noRand ("pl:" ++ ·) ?_
    simp only [planarTargetModules, planarityModules, List.mem_cons, List.not_mem_nil, or_false] at hm₀
    rcases hm₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (unfold planarTargetModule; wram_no_rand)
            | (unfold adjMod; wram_no_rand)
            | (unfold planarityEntryMod; wram_no_rand)
            | (unfold arrayMod; wram_no_rand)
            | (unfold bucketMod; wram_no_rand)
            | (unfold dfsOrientMod; wram_no_rand)
            | (unfold lowptMod; wram_no_rand)
            | (unfold solverMod; wram_no_rand)
            | (unfold embedMod; wram_no_rand)
  · exact renameModule_noRand ("rm:" ++ ·) hRM
  · exact renameModule_noRand ("wt:" ++ ·) hWT
  · exact renameModule_noRand ("sp:" ++ ·) hSp
  · exact renameModule_noRand ("sm:" ++ ·) hSm

end MinorDecomp

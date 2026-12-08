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
import MinorDecomp.Wram.FastArithHook

/-!
# The main driver `decomposeMain` (Section 2 & Theorem 2.1)

This file implements the main deterministic word-RAM procedure `decomposeMain` of Section 2
("The two algorithms"; Section 5, "Proof of Theorem 2.1") reading `H.encode ++ G.encode` at run
time from address `0`, calling:
* `targetPlanarity` (`PlanarTargetModule.lean`),
* `RootedMinor` (`RootedMinorContract`),
* `WidthTest` (`WidthTestContract`),
* `Split` (`SplitContract`), and
* `runGrowForest` (`GrowForest.lean`).

When `H.n = 0` or the runtime threshold tests pass, `decomposeMain` writes the tagged answer
(`0 :: M.encode` or `1 :: D.encode`) at address `0` and returns its positive word length. When the
threshold tests fail, `decomposeMain` returns `0` with `H.encode ++ G.encode` untouched at address
`0` and the rest of memory `[inp.length, 2 ^ w)` available as an `Assn.block` for the top-level
procedure `decomposeTop` (`DecomposeTop.lean`) to call the small-input fallback `decomposeSmall`
(`DecomposeSmall.lean`) directly.

To ensure clean memory ownership without needing to preserve discarded scratch from subroutines
(`targetPlanarity`, `fittingPlanarWidth`, `runGrowForest`), `decomposeMain` computes at run time
`scratch = (H.size + G.size + 2) ^ E` for a fixed exponent `E` (independent of `H` and `G`)
large enough that `input.length ≤ scratch` and every above-threshold branch's output length
`words.length ≤ scratch`. All subroutines run at heap addresses `≥ scratch`, leaving `[0, scratch)`
untouched until the final disjoint copy `copy(out, 0, outLen)`.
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

/-- Every valid decomposition answer has at least one word (its leading tag `0` or `1`). -/
theorem isDecompositionAnswer_length_pos {H G : Graph} {β : ℕ} {out : List ℕ}
    (h : IsDecompositionAnswer H G β out) : 1 ≤ out.length := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp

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

/-- The main deterministic driver `decomposeMain` (Section 2; Section 5). Reads
`H.encode ++ G.encode` from address `0`. When `H.n = 0` or the runtime threshold tests pass, writes
the tagged answer (`0 :: M.encode` or `1 :: D.encode`) at address `0` and returns its positive word
length; when the threshold tests fail, returns `0` with `H.encode ++ G.encode` untouched. -/
wram_def decomposeMain (powEP powWtFitsP planarP rmFitsP planWidthFitsP spFitsP queryP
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
        return 0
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
        return 0
      }
    }
  } else {
    mem[0] := 0
    mem[1] := 0
    mem[2] := 0
    return 3
  }
}

/-! ## Entry specification, threshold predicate, space, time, and structural bounds -/

/-- Unified structural bound covering all branches of `Decompose(G, H)`. The third argument
`θ_tot` bounds `G.n` on inputs below the runtime thresholds. -/
def decomposeBeta (R β_sp θ_tot : List ℕ → ℕ) (target : List ℕ) : ℕ :=
  max (max (6 * R target) (β_sp target))
    (max (widthTestBound (planarForcingBound (target.getD 0 0))) (θ_tot target))

/-- Joint size threshold below which `decomposeMain` returns `0` and defers to the small-input
fallback. -/
def decomposeThreshold (θ_rm : ℕ × ℕ → ℕ) (θ_wt : ℕ → ℕ) (θ_sp : List ℕ → ℕ)
    (target : List ℕ) : ℕ :=
  let hn := target.getD 0 0
  let k := planarForcingBound hn
  max (θ_rm (0, hn)) (max (max k (θ_wt k)) (θ_sp target))

/-- Pure predicate saying the runtime threshold tests in `decomposeMain` fail (so `decomposeMain`
returns `0`). -/
def DecomposeThresholdFails (θ_rm : ℕ × ℕ → ℕ) (θ_wt : ℕ → ℕ) (θ_sp : List ℕ → ℕ)
    (H G : Graph) : Prop :=
  let rows := H.encode.length + H.n + 2
  let k := planarForcingBound H.n
  0 < H.n ∧
    if H.EmbedsIn 2 True then
      ¬ (θ_rm (0, H.n) ≤ G.size + rows ∧ k ≤ G.size ∧ θ_wt k ≤ G.size)
    else
      ¬ (θ_rm (0, H.n) ≤ G.size + rows ∧ θ_sp H.encode ≤ G.size)

/-- Whenever the runtime threshold tests fail, `G.size` is strictly below `decomposeThreshold`. -/
theorem graph_size_lt_decomposeThreshold_of_fails
    {θ_rm : ℕ × ℕ → ℕ} {θ_wt : ℕ → ℕ} {θ_sp : List ℕ → ℕ} {H G : Graph}
    (h : DecomposeThresholdFails θ_rm θ_wt θ_sp H G) :
    G.size < decomposeThreshold θ_rm θ_wt θ_sp H.encode := by
  unfold decomposeThreshold
  have h0 : H.encode.getD 0 0 = H.n := rfl
  rw [h0]
  by_contra hlt
  have hge : max (θ_rm (0, H.n)) (max (max (planarForcingBound H.n)
      (θ_wt (planarForcingBound H.n))) (θ_sp H.encode)) ≤ G.size := Nat.le_of_not_lt hlt
  have hrm : θ_rm (0, H.n) ≤ G.size + (H.encode.length + H.n + 2) :=
    le_trans (le_max_left _ _) (le_trans hge (Nat.le_add_right _ _))
  unfold DecomposeThresholdFails at h
  dsimp only at h
  by_cases hP : H.EmbedsIn 2 True
  · rw [ite_eq_left hP] at h
    exact h.2 ⟨hrm,
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hge,
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hge⟩
  · rw [ite_eq_right hP] at h
    exact h.2 ⟨hrm, le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hge⟩

/-- Active-branch heap space after the planarity test and threshold testers in `decomposeMain`. -/
noncomputable def decomposeBranchSpace
    (R : List ℕ → ℕ) (θ_rm : ℕ × ℕ → ℕ) (T_rm : ℕ × ℕ → ℕ → ℕ)
    (C_wt θ_wt : ℕ → ℕ) (θ_sp : List ℕ → ℕ) (T_bsp : List ℕ → ℕ → ℕ)
    (splitSpaceCoeff : ℕ) (H G : Graph) : ℕ :=
  let rows := H.encode.length + H.n + 2
  let rmBud := T_rm (0, H.n) (G.size + rows)
  let k := planarForcingBound H.n
  if H.EmbedsIn 2 True then
    if θ_rm (0, H.n) ≤ G.size + rows ∧ k ≤ G.size ∧ θ_wt k ≤ G.size then
      rows + rmBud + max rmBud (C_wt k * (G.size + 1) + decomposePlanarOutputSpace C_wt k G.size)
    else
      0
  else
    if θ_rm (0, H.n) ≤ G.size + rows ∧ θ_sp H.encode ≤ G.size then
      rows + rmBud + max rmBud (T_bsp H.encode G.size + growForestSpace (R H.encode) splitSpaceCoeff G)
    else
      0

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

/-- Active-branch step budget for `decomposeMain`. Below the threshold `decomposeMain` returns `0`
in constant extra time. -/
noncomputable def decomposeMainTime
    (E dF_wt : ℕ)
    (R L : List ℕ → ℕ)
    (θ_rm : ℕ × ℕ → ℕ) (T_rm T_frm : ℕ × ℕ → ℕ → ℕ)
    (C_wt θ_wt : ℕ → ℕ) (T_fwt : ℕ → ℕ → ℕ)
    (θ_sp : List ℕ → ℕ) (T_fsp T_bsp : List ℕ → ℕ → ℕ)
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
  let queryCost := rmBud + 17 * H.encode.length + 150
  preCost +
    if H.EmbedsIn 2 True then
      (1150 * H.n + (if k ≤ G.size then T_fwt k G.size else 0) + 200) +
      if θ_rm (0, H.n) ≤ G.size + rows ∧ k ≤ G.size ∧ θ_wt k ≤ G.size then
        queryCost + max hitCost
          ((18 * C_wt k + 160) * (G.size + 1) + 17 * decomposePlanarOutputSpace C_wt k G.size + 100)
      else
        100
    else
      T_fsp H.encode G.size +
      if θ_rm (0, H.n) ≤ G.size + rows ∧ θ_sp H.encode ≤ G.size then
        queryCost + max hitCost
          (T_bsp H.encode G.size + growForestTime (R H.encode) (L H.encode) splitTimeCoeff G +
            17 * growOutputCoeff (R H.encode) (L H.encode) * (G.size + 1) + 100)
      else
        100

/-- Branch-aware output-length bound for the above-threshold answers of `decomposeMain`. -/
noncomputable def decomposeMainOutBound
    (R L : List ℕ → ℕ) (θ_rm : ℕ × ℕ → ℕ)
    (C_wt θ_wt : ℕ → ℕ) (θ_sp : List ℕ → ℕ) (H G : Graph) : ℕ :=
  let rows := H.encode.length + H.n + 2
  let k := planarForcingBound H.n
  if H.n = 0 then 3
  else if H.EmbedsIn 2 True then
    if θ_rm (0, H.n) ≤ G.size + rows ∧ k ≤ G.size ∧ θ_wt k ≤ G.size then
      max ((H.size + 3) * (G.size + 1)) (decomposePlanarOutputSpace C_wt k G.size)
    else
      0
  else
    if θ_rm (0, H.n) ≤ G.size + rows ∧ θ_sp H.encode ≤ G.size then
      max ((H.size + 3) * (G.size + 1)) (growOutputCoeff (R H.encode) (L H.encode) * (G.size + 1))
    else
      0

/-- Top-level entry specification for procedure `0` (`decomposeTop`) on `H.encode ++ G.encode`. -/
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

/-- Postcondition branch of `decomposeMainSpec`: either `some out` (valid answer of positive length
at address `0`, with `¬ Fails H G`) or `none` (return value `0`, `Fails H G`, input untouched at
address `0`, and remaining memory `[inp.length, 2 ^ w)` owned as an `Assn.block`). -/
def decomposeMainPost (w : ℕ) (β : List ℕ → ℕ)
    (Fails : Graph → Graph → Prop) (OutLen : Graph → Graph → ℕ)
    (H G : Graph) (v : ℕ) : Option (List ℕ) → Assn
  | some out =>
      ⌜v = out.length ∧ 1 ≤ v ∧ ¬ Fails H G ∧ out.length ≤ OutLen H G ∧
        IsDecompositionAnswer H G (β H.encode) out⌝ *
      Assn.list 0 out
  | none =>
      let inp := H.encode ++ G.encode
      ⌜v = 0 ∧ Fails H G⌝ *
      Assn.list 0 inp * Assn.block inp.length (2 ^ w - inp.length)

/-- Specification of `decomposeMain`: returns `out.length ≥ 1` with the answer at address `0`
when `¬ Fails H G`, or returns `0` with `H.encode ++ G.encode` untouched and the rest of memory
as an `Assn.block` when `Fails H G`. -/
def decomposeMainSpec (w : ℕ) (β : List ℕ → ℕ)
    (Fit Fails : Graph → Graph → Prop) (Time OutLen : Graph → Graph → ℕ) :
    Spec (Graph × Graph) where
  pre := fun (H, G) args =>
    let inp := H.encode ++ G.encode
    ⌜args = [inp.length] ∧ H.IsSimple ∧ G.IsSimple ∧ Fit H G⌝ * $ (Time H G : ℤ) *
    (Assn.list 0 inp * Assn.free inp.length (2 ^ w - inp.length))
  post := fun (H, G) _ v =>
    ⨆ res : Option (List ℕ), decomposeMainPost w β Fails OutLen H G v res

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

private theorem dm_drop_pt_blk (a v b n : ℕ) : (a ↦ v) * Assn.block b n ≤ Assn.gc :=
  ((Assn.noDebt_pointsTo a v).mul (Assn.noDebt_block b n)).le_gc

private theorem dm_drop_q_dead (h qh outPtr qLen v : ℕ) (rows : List ℕ) :
    Assn.list h rows * (qh ↦ outPtr) * (qh + 1 ↦ qLen) *
      Assn.block (qh + 2) (outPtr - (qh + 2)) *
      Assn.block (outPtr + qLen) (v - (outPtr + qLen)) ≤ Assn.gc :=
  (((((Assn.noDebt_list h rows).mul (Assn.noDebt_pointsTo qh outPtr)).mul
    (Assn.noDebt_pointsTo (qh + 1) qLen)).mul (Assn.noDebt_block _ _)).mul
      (Assn.noDebt_block _ _)).le_gc

private theorem dm_drop_out_dead (h outPtr outLen v rem : ℕ) :
    (h ↦ outPtr) * (h + 1 ↦ outLen) * Assn.block (h + 2) (outPtr - (h + 2)) *
      Assn.free v rem ≤ Assn.gc :=
  ((((Assn.noDebt_pointsTo h outPtr).mul (Assn.noDebt_pointsTo (h + 1) outLen)).mul
    (Assn.noDebt_block _ _)).mul (Assn.noDebt_free v rem)).le_gc

private theorem dm_drop_spbound_dead (h r b v : ℕ) :
    (h ↦ r) * (h + 1 ↦ b) * Assn.block (h + 2) (v - (h + 2)) ≤ Assn.gc :=
  (((Assn.noDebt_pointsTo h r).mul (Assn.noDebt_pointsTo (h + 1) b)).mul
    (Assn.noDebt_block _ _)).le_gc

private theorem dm_input_to_copy_blk {H G : Graph} {sc outLen : ℕ}
    (hin : (H.encode ++ G.encode).length ≤ sc) (hout : outLen ≤ sc) :
    Assn.list 0 H.encode * Assn.list H.encode.length G.encode *
      Assn.free (H.encode ++ G.encode).length (sc - (H.encode ++ G.encode).length) ≤
    Assn.block 0 outLen * Assn.gc := by
  have h0 : Assn.list 0 H.encode * Assn.list H.encode.length G.encode =
      Assn.list 0 (H.encode ++ G.encode) := by
    rw [Assn.list_append, Nat.zero_add]
  rw [h0]
  exact (block_zero_split_for_copy hin hout).trans
    (Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_block _ _).le_gc)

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

private theorem list_dom_of_range {a : ℕ} {l : List ℕ} {h : Heap} {c : ℤ}
    (hl : Assn.list a l h c) {b : ℕ} (hlo : a ≤ b) (hhi : b < a + l.length) :
    h b ≠ none := by
  induction l generalizing a h c with
  | nil => simp at hhi; wr_omega
  | cons x xs ih =>
    obtain ⟨h₁, h₂, c₁, c₂, -, rfl, -, ⟨rfl, -⟩, h₂'⟩ := hl
    by_cases hba : b = a
    · subst hba
      rw [Heap.union_apply_of_some (Heap.single_apply_self b x)]
      simp
    · rw [Heap.union_apply_of_none (Heap.single_apply_of_ne hba)]
      simp only [List.length_cons] at hhi
      exact ih h₂' (by wr_omega) (by wr_omega)

/-- Raw postcondition of `decomposeMain` before restoring the suffix `[inp.length, 2 ^ w)`
as an `Assn.block` in the `none` (`v = 0`) branch. -/
private def decomposeMainPostRaw (β : List ℕ → ℕ)
    (Fails : Graph → Graph → Prop) (OutLen : Graph → Graph → ℕ)
    (H G : Graph) (v : ℕ) : Option (List ℕ) → Assn
  | some out =>
      ⌜v = out.length ∧ 1 ≤ v ∧ ¬ Fails H G ∧ out.length ≤ OutLen H G ∧
        IsDecompositionAnswer H G (β H.encode) out⌝ *
      Assn.list 0 out
  | none =>
      ⌜v = 0 ∧ Fails H G⌝ * Assn.list 0 (H.encode ++ G.encode)

private def decomposeMainSpecRaw (w : ℕ) (β : List ℕ → ℕ)
    (Fit Fails : Graph → Graph → Prop) (Time OutLen : Graph → Graph → ℕ) :
    Spec (Graph × Graph) where
  pre := fun (H, G) args =>
    let inp := H.encode ++ G.encode
    ⌜args = [inp.length] ∧ H.IsSimple ∧ G.IsSimple ∧ Fit H G⌝ * $ (Time H G : ℤ) *
    (Assn.list 0 inp * Assn.free inp.length (2 ^ w - inp.length))
  post := fun (H, G) _ v =>
    ⨆ res : Option (List ℕ), decomposeMainPostRaw β Fails OutLen H G v res

/-- Because the precondition of `decomposeMain` owns the entire word-addressed memory `[0, 2 ^ w)`,
any frame `hf` is disjoint from `[0, 2 ^ w)`. Thus whenever the `v = 0` branch leaves `Assn.list 0 inp`
intact, the remaining suffix `[inp.length, 2 ^ w)` can be restored as an `Assn.block`. -/
private theorem meets_decomposeMain_restore_block {w : ℕ} {p : Program} {f : ℕ}
    {β : List ℕ → ℕ} {Fit Fails : Graph → Graph → Prop} {Time OutLen : Graph → Graph → ℕ}
    (hm : Meets w p f (decomposeMainSpecRaw w β Fit Fails Time OutLen))
    (hFit_len : ∀ H G, Fit H G → (H.encode ++ G.encode).length ≤ 2 ^ w) :
    Meets w p f (decomposeMainSpec w β Fit Fails Time OutLen) := by
  obtain ⟨body, hproc, ht⟩ := hm
  refine ⟨body, hproc, fun ⟨H, G⟩ args => ?_⟩
  intro st ω h hf c hpre hd hin hok hwok
  obtain ⟨o, st', k, h', c', hrun, hpost, hd', hin', hok', hcost⟩ :=
    ht (H, G) args st ω h hf c hpre hd hin hok hwok
  obtain ⟨-, hpre1⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨h1, h2, c1, c2, -, rfl, -, hpc, hmem_pre⟩ := hpre1
  obtain ⟨⟨-, -, -, hFit⟩, -⟩ := Assn.pure_mul_apply.mp hpc
  have hlen_le : (H.encode ++ G.encode).length ≤ 2 ^ w := hFit_len H G hFit
  obtain ⟨ha, hb, ca, cb, hdab, rfl, rfl, hres_app, hcb_nn⟩ := hpost
  obtain ⟨res, hres⟩ := (Assn.iSup_apply _ _ _).mp hres_app
  cases res with
  | some out =>
    refine ⟨o, st', k, ha.union hb, ca + cb, hrun, ?_, hd', hin', hok', hcost⟩
    exact ⟨ha, hb, ca, cb, hdab, rfl, rfl,
      (Assn.iSup_apply _ _ _).mpr ⟨some out, hres⟩, hcb_nn⟩
  | none =>
    let inp := H.encode ++ G.encode
    obtain ⟨⟨hv0, hFails⟩, hlist_inp⟩ := Assn.pure_mul_apply.mp hres
    have hhf_none : ∀ a < 2 ^ w, hf a = none := by
      intro a ha_lt
      have hfull : Assn.list 0 (inp ++ List.replicate (2 ^ w - inp.length) 0) h2 c2 := by
        rw [Assn.list_append, Nat.zero_add]; exact hmem_pre
      have hh2_some : h2 a ≠ none :=
        list_dom_of_range hfull (Nat.zero_le a) (by simp; wr_omega)
      have hd2 : h2.Disjoint hf := (Heap.disjoint_union_left.mp hd).2
      rcases hd2 a with h2n | hfn
      · exact (hh2_some h2n).elim
      · exact hfn
    let ys : List ℕ := List.ofFn fun i : Fin (2 ^ w - inp.length) => st'.mem (inp.length + i.1)
    have hys_len : ys.length = 2 ^ w - inp.length := List.length_ofFn
    have hys_at : ListAt st'.mem inp.length ys := fun i hi => by
      simp only [ys, List.getElem_ofFn]
    obtain ⟨hblk, hblk_list, hblk_in, hblk_ok⟩ :=
      Assn.exists_list_of_listAt (w := w) hys_at (by rw [hys_len]; dsimp only [inp]; wr_omega)
    have hda_blk : ha.Disjoint hblk := by
      intro a
      by_cases hlt : a < inp.length
      · refine Or.inr ?_
        by_contra hne
        have := Assn.list_dom hblk_list hne
        wr_omega
      · refine Or.inl ?_
        by_contra hne
        have := Assn.list_dom hlist_inp hne
        dsimp only [inp] at hlt
        wr_omega
    have hha_in : ha.In st'.mem := ((Heap.in_union hdab).mp ((Heap.in_union hd').mp hin').1).1
    have hha_ok : ha.AddrOk w := (Heap.addrOk_union.mp hok').1
    have hnew_ok : (ha.union hblk).AddrOk w := Heap.addrOk_union.mpr ⟨hha_ok, hblk_ok⟩
    have hnew_disj : (ha.union hblk).Disjoint hf := fun a => by
      by_cases hsome : (ha.union hblk) a = none
      · exact Or.inl hsome
      · cases hv : (ha.union hblk) a with
        | none => exact (hsome hv).elim
        | some v => exact Or.inr (hhf_none a (hnew_ok a v hv))
    have hnew_in : ((ha.union hblk).union hf).In st'.mem :=
      (Heap.in_union hnew_disj).mpr ⟨(Heap.in_union hda_blk).mpr ⟨hha_in, hblk_in⟩,
        ((Heap.in_union hd').mp hin').2⟩
    have hblk_assn : Assn.block inp.length (2 ^ w - inp.length) hblk 0 :=
      Assn.list_le_block hys_len hblk 0 hblk_list
    refine ⟨o, st', k, ha.union hblk, ca + cb, hrun, ?_, hnew_disj, hnew_in, hnew_ok, hcost⟩
    refine ⟨ha.union hblk, Heap.empty, ca, cb, Heap.disjoint_empty_right _,
      (Heap.union_empty _).symm, rfl, ?_, hcb_nn⟩
    refine (Assn.iSup_apply _ _ _).mpr ⟨none, ?_⟩
    refine ⟨ha, hblk, ca, 0, hda_blk, rfl, by wr_omega, ?_, hblk_assn⟩
    exact Assn.pure_mul_apply.mpr ⟨⟨hv0, hFails⟩, hlist_inp⟩

/-! ## Main verification of `decomposeMain` -/

/-- Word-size and scratch-size side condition for `decomposeMain_meets`. -/
def DecomposeMainFit (w E dF_rm dF_wt dF_sp splitSpaceCoeff splitTimeCoeff : ℕ)
    (R : List ℕ → ℕ) (θ_rm : ℕ × ℕ → ℕ) (T_rm : ℕ × ℕ → ℕ → ℕ)
    (C_wt θ_wt : ℕ → ℕ) (θ_sp : List ℕ → ℕ) (T_sp T_bsp : List ℕ → ℕ → ℕ)
    (H G : Graph) : Prop :=
  let base := H.size + G.size + 2
  let scratch := base ^ E
  let rows := H.encode.length + H.n + 2
  let brSp := decomposeBranchSpace R θ_rm T_rm C_wt θ_wt θ_sp T_bsp splitSpaceCoeff H G
  5 < 2 ^ w ∧
  E < 2 ^ w ∧ dF_wt + 1 < 2 ^ w ∧
  15 * H.n < 2 ^ w ∧
  (H.encode ++ G.encode).length ≤ scratch ∧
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

private theorem se_dm_fail_ret {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn}
    {β : List ℕ → ℕ} {Fails : Graph → Graph → Prop} {OutLen : Graph → Graph → ℕ}
    {H G : Graph}
    (hw : 1 < 2 ^ w)
    (hHs : Hs.prod ≤ Assn.list 0 (H.encode ++ G.encode) * Assn.gc)
    (hFail : Fails H G) (hCred : (2 : ℤ) ≤ c) :
    SE w p names l c Hs (.ret (.const 0))
      (fun o _ => ⨆ res : Option (List ℕ), decomposeMainPostRaw β Fails OutLen H G o.value res) := by
  refine SE.ret (EvalsTo.const (Nat.lt_trans Nat.zero_lt_one hw)) rfl rfl ?_
  have h1 : $ (c - 2) * Hs.prod ≤
      ($ (c - 2) * Assn.gc) * Assn.list 0 (H.encode ++ G.encode) := by
    calc $ (c - 2) * Hs.prod
        ≤ $ (c - 2) * (Assn.list 0 (H.encode ++ G.encode) * Assn.gc) :=
          Assn.mul_le_mul_of_le le_rfl hHs
      _ = ($ (c - 2) * Assn.gc) * Assn.list 0 (H.encode ++ G.encode) := by ac_rfl
  refine h1.trans ?_
  have hgc : $ (c - 2) * Assn.gc ≤ Assn.gc :=
    ((Assn.noDebt_credits (Int.sub_nonneg.mpr hCred)).mul Assn.noDebt_gc).le_gc
  calc ($ (c - 2) * Assn.gc) * Assn.list 0 (H.encode ++ G.encode)
      ≤ Assn.gc * Assn.list 0 (H.encode ++ G.encode) := Assn.mul_le_mul_of_le hgc le_rfl
    _ = Assn.list 0 (H.encode ++ G.encode) * Assn.gc := mul_comm _ _
    _ ≤ decomposeMainPostRaw β Fails OutLen H G 0 none * Assn.gc := by
      refine Assn.mul_le_mul_of_le ?_ le_rfl
      intro h₀ c₀ hx
      dsimp only [decomposeMainPostRaw]
      exact Assn.pure_mul_apply.mpr ⟨⟨rfl, hFail⟩, hx⟩
    _ ≤ (⨆ res : Option (List ℕ), decomposeMainPostRaw β Fails OutLen H G 0 res) * Assn.gc :=
      Assn.mul_le_mul_of_le (le_iSup (fun res => decomposeMainPostRaw β Fails OutLen H G 0 res) none) le_rfl

private theorem se_dm_copy_ret {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {copyP rTmp rSrc rLen : ℕ}
    {β : List ℕ → ℕ} {Fails : Graph → Graph → Prop} {OutLen : Graph → Graph → ℕ}
    {H G : Graph} {src : ℕ} {words : List ℕ}
    (hcopy : Meets w p copyP ((copyToBlockSpec w).withCost fun xs _ => 17 * xs.length + 10))
    (hw : 1 < 2 ^ w)
    (hrSrc : l.getD rSrc 0 = src) (hrLen : l.getD rLen 0 = words.length)
    (hrTmp : rTmp < l.length) (hrNe : rLen ≠ rTmp)
    (hHs : Hs.prod ≤ Assn.list src words * Assn.block 0 words.length * Assn.gc)
    (hNotFail : ¬ Fails H G) (hOut : words.length ≤ OutLen H G)
    (hAns : IsDecompositionAnswer H G (β H.encode) words)
    (hCred : (17 * words.length + 17 : ℤ) ≤ c) :
    SE w p names l c Hs
      (.seq (.call rTmp copyP [.reg rSrc, .const 0, .reg rLen]) (.ret (.reg rLen)))
      (fun o _ => ⨆ res : Option (List ℕ), decomposeMainPostRaw β Fails OutLen H G o.value res) := by
  let costC : ℤ := (17 * words.length + 10 : ℕ)
  refine SE.call_seq hcopy words (vs := [src, 0, words.length])
    (c₁ := c - costC) (Hs₁ := [Assn.gc]) (n := 5)
    (EvalsArgs.cons ((EvalsTo.reg rSrc).congr_val hrSrc)
      (EvalsArgs.cons (EvalsTo.const (Nat.lt_trans Nat.zero_lt_one hw))
        (EvalsArgs.cons ((EvalsTo.reg rLen).congr_val hrLen) EvalsArgs.nil)))
    ?_ hrTmp rfl fun v => ?_
  · have hcs : $ c = $ costC * $ (c - costC) := by
      rw [← Assn.credits_add]; congr 1; ring
    have hpre : Assn.list src words * Assn.block 0 words.length ≤
        (copyToBlockSpec w).pre words [src, 0, words.length] := by
      refine le_trans ?_ (le_iSup _ src)
      refine le_trans ?_ (le_iSup _ 0)
      rw [mul_assoc]
      exact fun _ _ hx => Assn.pure_mul_apply.mpr ⟨⟨rfl, hw⟩, hx⟩
    calc $ c * Hs.prod
        ≤ ($ costC * $ (c - costC)) * (Assn.list src words * Assn.block 0 words.length * Assn.gc) := by
          rw [hcs]; exact Assn.mul_le_mul_of_le le_rfl hHs
      _ = (Assn.list src words * Assn.block 0 words.length * $ costC) *
            ($ (c - costC) * [Assn.gc].prod) := by
          simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl
      _ ≤ ((copyToBlockSpec w).withCost fun xs _ => 17 * xs.length + 10).pre words
            [src, 0, words.length] * ($ (c - costC) * [Assn.gc].prod) := by
          refine Assn.mul_le_mul_of_le ?_ le_rfl
          dsimp only [Spec.withCost, costC]
          exact Assn.mul_le_mul_of_le hpre le_rfl
  · have hrLen' : argRegs (l.set rTmp v) rLen = words.length := by
      rw [argRegs_apply, List.getD_eq_getElem?_getD, List.getElem?_set_ne hrNe.symm,
        ← List.getD_eq_getElem?_getD, hrLen]
    refine SE.ret ((EvalsTo.reg rLen).congr_val hrLen') rfl rfl ?_
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      Spec.withCost, copyToBlockSpec]
    have hpos : 1 ≤ words.length := isDecompositionAnswer_length_pos hAns
    have hcred' : (0 : ℤ) ≤ c - costC - 5 - 2 := by
      clear * - hCred; dsimp only [costC]; omega
    intro h₀ c₀ hmem
    obtain ⟨hc, hrest, cc, crest, hdc, rfl, rfl, hcred_c, hgc_post⟩ := hmem
    obtain ⟨hgc1, h2, cgc1, c2, hdgc2, rfl, rfl, hgc1_p, hpost_sup⟩ := hgc_post
    obtain ⟨src', hsrc'⟩ := (Assn.iSup_apply _ _ _).mp hpost_sup
    obtain ⟨dst', hdst'⟩ := (Assn.iSup_apply _ _ _).mp hsrc'
    obtain ⟨h2a, h2b, c2a, c2b, hd2, rfl, rfl, hp1, hdst_list⟩ := hdst'
    obtain ⟨⟨heq, _⟩, hsrc_list⟩ := Assn.pure_mul_apply.mp hp1
    injection heq with hsrc_eq htail
    injection htail with hdst_eq _
    subst hsrc_eq; subst hdst_eq
    have hgc_ok : Assn.gc (hc.union (hgc1.union h2a)) (cc + (cgc1 + c2a)) := by
      have hc_nn : 0 ≤ cc := (Assn.noDebt_credits hcred').le_gc hc cc hcred_c
      have h2a_nn : 0 ≤ c2a := (Assn.noDebt_list src words).le_gc h2a c2a hsrc_list
      exact add_nonneg hc_nn (add_nonneg hgc1_p h2a_nn)
    have hpost_ok : (⨆ res : Option (List ℕ),
        decomposeMainPostRaw β Fails OutLen H G words.length res) h2b c2b := by
      refine (Assn.iSup_apply _ _ _).mpr ⟨some words, ?_⟩
      dsimp only [decomposeMainPostRaw]
      exact Assn.pure_mul_apply.mpr ⟨⟨rfl, hpos, hNotFail, hOut, hAns⟩, hdst_list⟩
    have hd_c_2b : hc.Disjoint h2b :=
      (Heap.disjoint_union_right.mp (Heap.disjoint_union_right.mp hdc).2).2
    have hd_gc1_2b : hgc1.Disjoint h2b := (Heap.disjoint_union_right.mp hdgc2).2
    have hd_fin : h2b.Disjoint (hc.union (hgc1.union h2a)) :=
      Heap.disjoint_union_right.mpr
        ⟨hd_c_2b.symm, Heap.disjoint_union_right.mpr ⟨hd_gc1_2b.symm, hd2.symm⟩⟩
    refine ⟨h2b, hc.union (hgc1.union h2a), c2b, cc + (cgc1 + c2a), hd_fin, ?_, ?_, hpost_ok, hgc_ok⟩
    · rw [Heap.union_comm hd_fin, Heap.union_assoc, Heap.union_assoc]
    · ring

private theorem se_dm_hit_ret {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {writeMinorP copyP rOut rHlen rHn rV rAns rTmp : ℕ}
    {β : List ℕ → ℕ} {Fails : Graph → Graph → Prop} {OutLen : Graph → Graph → ℕ}
    {H G : Graph} {qOut qh qLen v sc rmBud remFree : ℕ}
    {res : Option (ConcreteRow × RowWitness)}
    (hwriteMinor : Meets w p writeMinorP
      ((writeUnrootedAnswerSpec w).withCost fun W _ => 100 * W.encode.length + 150))
    (hcopy : Meets w p copyP ((copyToBlockSpec w).withCost fun xs _ => 17 * xs.length + 10))
    (hw : 5 < 2 ^ w) (hH : H.IsSimple)
    (hq_lo : qh + 2 ≤ qOut) (hq_hi : qOut + (rootedQueryWords res).length ≤ v)
    (hv_le : v ≤ qh + rmBud) (hv_lt : v + remFree < 2 ^ w)
    (hq_res : RootedQueryResult G [] (by simp) [unrootedRow H] res)
    (hqLen : qLen = (rootedQueryWords res).length) (hqLen_ne : qLen ≠ 0)
    (hrm_le_rem : rmBud ≤ remFree)
    (hin_le_sc : (H.encode ++ G.encode).length ≤ sc) (hrm_le_sc : rmBud ≤ sc)
    (hNotFail : ¬ Fails H G) (hOut : (H.size + 3) * (G.size + 1) ≤ OutLen H G)
    (hrOut : l.getD rOut 0 = qOut) (hrHlen : l.getD rHlen 0 = H.encode.length)
    (hrHn : l.getD rHn 0 = H.n) (hrV : l.getD rV 0 = v)
    (hrAns : rAns < l.length) (hrTmp : rTmp < l.length)
    (hVneAns : rV ≠ rAns) (hAnsneTmp : rAns ≠ rTmp)
    (hHs : Hs.prod ≤ Assn.list 0 H.encode * Assn.list H.encode.length G.encode *
      Assn.free (H.encode ++ G.encode).length (sc - (H.encode ++ G.encode).length) *
      Assn.list qOut (rootedQueryWords res) * Assn.free v remFree)
    (hCred : (117 * rmBud + 180 : ℤ) ≤ c) :
    SE w p names l c Hs
      (.seq (.call rAns writeMinorP
        [.bin .add (.bin .add (.bin .add (.reg rOut) (.reg rHlen)) (.reg rHn)) (.const 1), .reg rV])
        (.seq (.call rTmp copyP [.reg rV, .const 0, .reg rAns]) (.ret (.reg rAns))))
      (fun o _ => ⨆ res : Option (List ℕ), decomposeMainPostRaw β Fails OutLen H G o.value res) := by
  cases hres_eq : res with
  | none =>
    simp only [hres_eq, rootedQueryWords, List.length_nil] at hqLen
    exact (hqLen_ne hqLen).elim
  | some rwPair =>
    obtain ⟨Rrow, W⟩ := rwPair
    rw [hres_eq] at hq_res hq_hi hHs
    have hR_eq : Rrow = unrootedRow H := List.mem_singleton.mp hq_res.1
    subst hR_eq
    have hWvalid : W.IsValid G [] (unrootedRow H) := hq_res.2
    have hModel : (MinorModel.mk W.branches W.joinEdges).IsModel H G :=
      unrootedWitness_isModel hH hWvalid
    let minorWords := 0 :: (MinorModel.mk W.branches W.joinEdges).encode
    obtain ⟨hm_le_W, hm_lin⟩ := unrootedHit_length_le hWvalid
    have hrow_len : (unrootedRow H).encode.length = H.encode.length + H.n + 1 :=
      unrootedRow_encode_length H
    have hq_hi' : qOut + (H.encode.length + H.n + 1 + W.encode.length) ≤ v := by
      simpa only [rootedQueryWords, List.length_append, hrow_len] using hq_hi
    have hW_le_rm : W.encode.length ≤ rmBud := by clear * - hq_lo hq_hi' hv_le; omega
    have hm_le_rm : minorWords.length ≤ rmBud := hm_le_W.trans hW_le_rm
    have hm_le_sc : minorWords.length ≤ sc := hm_le_rm.trans hrm_le_sc
    have hm_eq_sum : 1 + (encLists W.branches).length + (encList W.joinEdges).length =
        minorWords.length := by
      clear * -
      simp only [minorWords, MinorModel.encode, List.length_cons, List.length_append]; omega
    have hWfit : qOut + H.encode.length + H.n + 1 + W.encode.length < 2 ^ w := by
      clear * - hq_hi' hv_lt; omega
    have hv_out_fit : v + 1 + (encLists W.branches).length + (encList W.joinEdges).length < 2 ^ w := by
      clear * - hm_eq_sum hm_le_rm hrm_le_rem hv_lt; omega
    let wAddr := qOut + H.encode.length + H.n + 1
    let costW : ℤ := (100 * W.encode.length + 150 : ℕ)
    have hw1 : 1 < 2 ^ w := Nat.lt_trans (by decide : 1 < 5) hw
    have hwAddr_lt : wAddr < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hWfit
    have harg0 : EvalsTo w (argRegs l) Hs.prod
        (.bin .add (.bin .add (.bin .add (.reg rOut) (.reg rHlen)) (.reg rHn)) (.const 1)) wAddr :=
      EvalsTo.add
        (EvalsTo.add
          (EvalsTo.add ((EvalsTo.reg rOut).congr_val hrOut)
            ((EvalsTo.reg rHlen).congr_val hrHlen)
            (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hwAddr_lt))
          ((EvalsTo.reg rHn).congr_val hrHn)
          (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hwAddr_lt))
        (EvalsTo.const hw1) hwAddr_lt
    refine SE.call_seq hwriteMinor W (vs := [wAddr, v])
      (c₁ := c - costW) (Hs₁ := [Assn.block 0 minorWords.length, Assn.gc]) (n := 10)
      (EvalsArgs.cons harg0 (EvalsArgs.cons ((EvalsTo.reg rV).congr_val hrV) EvalsArgs.nil))
      ?_ hrAns rfl fun ansLen => ?_
    · have hcs : $ c = $ costW * $ (c - costW) := by
        rw [← Assn.credits_add]; congr 1; ring
      have hq_split : Assn.list qOut (rootedQueryWords (some (unrootedRow H, W))) ≤
          Assn.list wAddr W.encode * Assn.gc := by
        simp only [rootedQueryWords]
        rw [Assn.list_append, hrow_len,
          show qOut + (H.encode.length + H.n + 1) = wAddr by
            dsimp only [wAddr]; simp only [Nat.add_assoc],
          mul_comm]
        exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_list _ _).le_gc
      have hv_split : Assn.free v remFree ≤
          (v ↦ 0) * Assn.list (v + 1) (List.replicate (encLists W.branches).length 0) *
          Assn.list (v + 1 + (encLists W.branches).length) (List.replicate (encList W.joinEdges).length 0) *
          Assn.gc := by
        have heq : remFree = 1 + (encLists W.branches).length + (encList W.joinEdges).length +
            (remFree - minorWords.length) := by
          clear * - hm_eq_sum hm_le_rm hrm_le_rem; omega
        rw [heq, free_for_unrooted_answer v W (remFree - minorWords.length)]
        exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
      have hcomb : Hs.prod ≤
          (Assn.list wAddr W.encode * (v ↦ 0) *
            Assn.list (v + 1) (List.replicate (encLists W.branches).length 0) *
            Assn.list (v + 1 + (encLists W.branches).length) (List.replicate (encList W.joinEdges).length 0)) *
          (Assn.block 0 minorWords.length * Assn.gc) := by
        have hstep := hHs.trans (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (dm_input_to_copy_blk hin_le_sc hm_le_sc) hq_split) hv_split)
        refine hstep.trans (le_of_eq ?_)
        have hgc3 : Assn.gc * Assn.gc * Assn.gc = Assn.gc := by
          rw [Assn.gc_mul_gc, Assn.gc_mul_gc]
        calc Assn.block 0 minorWords.length * Assn.gc * (Assn.list wAddr W.encode * Assn.gc) *
              ((v ↦ 0) * Assn.list (v + 1) (List.replicate (encLists W.branches).length 0) *
                Assn.list (v + 1 + (encLists W.branches).length) (List.replicate (encList W.joinEdges).length 0) *
                Assn.gc)
            = (Assn.list wAddr W.encode * (v ↦ 0) *
                Assn.list (v + 1) (List.replicate (encLists W.branches).length 0) *
                Assn.list (v + 1 + (encLists W.branches).length) (List.replicate (encList W.joinEdges).length 0)) *
              (Assn.block 0 minorWords.length * (Assn.gc * Assn.gc * Assn.gc)) := by ac_rfl
          _ = _ := by rw [hgc3]
      have hpre_w : Assn.list wAddr W.encode * (v ↦ 0) *
          Assn.list (v + 1) (List.replicate (encLists W.branches).length 0) *
          Assn.list (v + 1 + (encLists W.branches).length) (List.replicate (encList W.joinEdges).length 0) ≤
          (writeUnrootedAnswerSpec w).pre W [wAddr, v] := by
        refine le_trans ?_ (le_iSup _ wAddr)
        refine le_trans ?_ (le_iSup _ v)
        intro h₀ c₀ hx
        dsimp only [writeUnrootedAnswerSpec]
        rw [mul_assoc, mul_assoc, mul_assoc]
        exact Assn.pure_mul_apply.mpr ⟨⟨rfl, hw1, hWfit, hv_out_fit⟩, by simpa only [mul_assoc] using hx⟩
      calc $ c * Hs.prod
          ≤ ($ costW * $ (c - costW)) *
              ((Assn.list wAddr W.encode * (v ↦ 0) *
                Assn.list (v + 1) (List.replicate (encLists W.branches).length 0) *
                Assn.list (v + 1 + (encLists W.branches).length) (List.replicate (encList W.joinEdges).length 0)) *
              (Assn.block 0 minorWords.length * Assn.gc)) := by
            rw [hcs]; exact Assn.mul_le_mul_of_le le_rfl hcomb
        _ = ((Assn.list wAddr W.encode * (v ↦ 0) *
              Assn.list (v + 1) (List.replicate (encLists W.branches).length 0) *
              Assn.list (v + 1 + (encLists W.branches).length) (List.replicate (encList W.joinEdges).length 0)) *
              $ costW) * ($ (c - costW) * [Assn.block 0 minorWords.length, Assn.gc].prod) := by
            simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl
        _ ≤ ((writeUnrootedAnswerSpec w).withCost fun W _ => 100 * W.encode.length + 150).pre W [wAddr, v] *
              ($ (c - costW) * [Assn.block 0 minorWords.length, Assn.gc].prod) := by
            refine Assn.mul_le_mul_of_le ?_ le_rfl
            dsimp only [Spec.withCost, costW]
            exact Assn.mul_le_mul_of_le hpre_w le_rfl
    · -- Unpack `writeUnrootedAnswerSpec.post` to get `ansLen = minorWords.length` and `Assn.list v minorWords`.
      have hpost_le : ([Assn.block 0 minorWords.length, Assn.gc] ++
          [((writeUnrootedAnswerSpec w).withCost fun W _ => 100 * W.encode.length + 150).post W [wAddr, v] ansLen]).prod ≤
          ⌜ansLen = minorWords.length⌝ * (Assn.list v minorWords * Assn.block 0 minorWords.length * Assn.gc) := by
        simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one,
          Spec.withCost, writeUnrootedAnswerSpec]
        intro h₀ c₀ hmem
        obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hblk_gc, hpost_w⟩ := hmem
        obtain ⟨a', ha'⟩ := (Assn.iSup_apply _ _ _).mp hpost_w
        obtain ⟨out', hout'⟩ := (Assn.iSup_apply _ _ _).mp ha'
        obtain ⟨h2a, h2b, c2a, c2b, hd2, rfl, rfl, hp1, hlist_out⟩ := hout'
        obtain ⟨⟨heq, hans⟩, hlist_a⟩ := Assn.pure_mul_apply.mp hp1
        injection heq with ha_eq htail
        injection htail with hout_eq _
        subst ha_eq; subst hout_eq
        refine Assn.pure_mul_apply.mpr ⟨hans, ?_⟩
        obtain ⟨h1a, h1b, c1a, c1b, hd1, rfl, rfl, hblk, hgc1⟩ := hblk_gc
        have hgc_comb : Assn.gc (h1b.union h2a) (c1b + c2a) :=
          add_nonneg hgc1 ((Assn.noDebt_list wAddr W.encode).le_gc h2a c2a hlist_a)
        have hd1a_2a : h1a.Disjoint h2a :=
          (Heap.disjoint_union_left.mp (Heap.disjoint_union_right.mp hd12).1).1
        have hd1b_2a : h1b.Disjoint h2a :=
          (Heap.disjoint_union_left.mp (Heap.disjoint_union_right.mp hd12).1).2
        have hd1a_2b : h1a.Disjoint h2b :=
          (Heap.disjoint_union_left.mp (Heap.disjoint_union_right.mp hd12).2).1
        have hd1b_2b : h1b.Disjoint h2b :=
          (Heap.disjoint_union_left.mp (Heap.disjoint_union_right.mp hd12).2).2
        have hd_fin : (h2b.union h1a).Disjoint (h1b.union h2a) :=
          Heap.disjoint_union_left.mpr
            ⟨Heap.disjoint_union_right.mpr ⟨hd1b_2b.symm, hd2.symm⟩,
             Heap.disjoint_union_right.mpr ⟨hd1, hd1a_2a⟩⟩
        refine ⟨h2b.union h1a, h1b.union h2a, c2b + c1a, c1b + c2a, hd_fin, ?_, ?_,
          ⟨h2b, h1a, c2b, c1a, hd1a_2b.symm, rfl, rfl, hlist_out, hblk⟩, hgc_comb⟩
        · calc (h1a.union h1b).union (h2a.union h2b)
              = (h1a.union h1b).union (h2b.union h2a) := by rw [Heap.union_comm hd2]
            _ = h1a.union (h1b.union (h2b.union h2a)) := Heap.union_assoc _ _ _
            _ = h1a.union ((h1b.union h2b).union h2a) := by rw [Heap.union_assoc]
            _ = h1a.union ((h2b.union h1b).union h2a) := by rw [Heap.union_comm hd1b_2b]
            _ = (h1a.union h2b).union (h1b.union h2a) := by rw [Heap.union_assoc, Heap.union_assoc]
            _ = (h2b.union h1a).union (h1b.union h2a) := by rw [Heap.union_comm hd1a_2b]
        · ring
      refine Tri.mono_pre (Tri.pure_pre fun (hans_eq : ansLen = minorWords.length) =>
          se_dm_copy_ret (names := names) (l := l.set rAns ansLen) (c := c - costW - 10) (src := v)
            (Hs := [Assn.list v minorWords * Assn.block 0 minorWords.length * Assn.gc])
            hcopy hw1
            (by rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hVneAns.symm,
                  ← List.getD_eq_getElem?_getD, hrV])
            (by rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hrAns]; exact hans_eq)
            (by simpa [List.length_set] using hrTmp) hAnsneTmp
            (by simp only [List.prod_cons, List.prod_nil, mul_one]; exact le_rfl)
            hNotFail (hm_lin.trans hOut)
            (Or.inl ⟨MinorModel.mk W.branches W.joinEdges, hModel, rfl⟩)
            (by dsimp only [costW, minorWords] at hm_le_rm ⊢; clear * - hW_le_rm hm_le_rm hCred; push_cast; omega)) fun ρ => ?_
      have h1 : ⌜ρ = argRegs (l.set rAns ansLen)⌝ * $ (c - costW - 10) *
          ([Assn.block 0 minorWords.length, Assn.gc] ++
            [((writeUnrootedAnswerSpec w).withCost fun W _ => 100 * W.encode.length + 150).post W
              [wAddr, v] ansLen]).prod ≤
          ⌜ρ = argRegs (l.set rAns ansLen)⌝ * $ (c - costW - 10) *
            (⌜ansLen = minorWords.length⌝ *
              (Assn.list v minorWords * Assn.block 0 minorWords.length * Assn.gc)) :=
        Assn.mul_le_mul_of_le le_rfl hpost_le
      refine h1.trans (le_of_eq ?_)
      simp only [List.prod_cons, List.prod_nil, mul_one]
      ac_rfl

set_option maxHeartbeats 1600000 in
private theorem decomposeMain_meets_raw
    {w E dF_rm dF_wt dF_sp splitSpaceCoeff splitTimeCoeff : ℕ}
    {p : Program}
    {f powEP powWtFitsP planarP rmFitsP planWidthFitsP spFitsP queryP
      writeMinorP planDecompP spBoundP growForestP copyP : ℕ}
    {R β_sp L θ_tot : List ℕ → ℕ}
    {θ_rm : ℕ × ℕ → ℕ} {T_rm T_frm : ℕ × ℕ → ℕ → ℕ}
    {C_wt θ_wt : ℕ → ℕ} {T_fwt : ℕ → ℕ → ℕ}
    {θ_sp : List ℕ → ℕ} {T_sp T_fsp T_bsp : List ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (decomposeMain powEP powWtFitsP planarP rmFitsP planWidthFitsP
      spFitsP queryP writeMinorP planDecompP spBoundP growForestP copyP))
    (hpowE : Meets w p powEP ((powConstSpec w E).withCost fun _ _ => 20 * E + 20))
    (hpowWt : Meets w p powWtFitsP
      ((powConstSpec w (dF_wt + 1)).withCost fun _ _ => 20 * (dF_wt + 1) + 20))
    (hplanar : Meets w p planarP ((testPlanarTargetInputSpec w).withCost fun x _ =>
      8300 * (x.1.n + x.1.m + 1)))
    (hrmFits : Meets w p rmFitsP (thresholdFitsSpec2 w θ_rm dF_rm T_frm))
    (hplanWidthFits : Meets w p planWidthFitsP (fittingPlanarWidthSpec w dF_wt θ_wt T_fwt))
    (hspFits : Meets w p spFitsP (splitFitsSpec w θ_sp dF_sp T_fsp))
    (hquery : Meets w p queryP (decomposeQuerySpec w T_rm))
    (hwriteMinor : Meets w p writeMinorP
      ((writeUnrootedAnswerSpec w).withCost fun W _ => 100 * W.encode.length + 150))
    (hplanDecomp : Meets w p planDecompP ((decomposePlanarSpec w C_wt).withCost fun (H, G, _) _ =>
      (18 * C_wt (planarForcingBound H.n) + 160) * (G.size + 1)))
    (hspBound : Meets w p spBoundP (splitBoundSpec w R β_sp T_bsp))
    (hspBetaFit : ∀ H G : Graph, ¬ H.EmbedsIn 2 True → θ_sp H.encode ≤ G.size →
      DecomposeMainFit w E dF_rm dF_wt dF_sp splitSpaceCoeff splitTimeCoeff
        R θ_rm T_rm C_wt θ_wt θ_sp T_sp T_bsp H G →
      β_sp H.encode < 2 ^ w)
    (hgrowForest : Meets w p growForestP (runGrowForestSpec w R β_sp L T_sp splitSpaceCoeff splitTimeCoeff))
    (hcopy : Meets w p copyP ((copyToBlockSpec w).withCost fun xs _ => 17 * xs.length + 10)) :
    Meets w p f (decomposeMainSpecRaw w (decomposeBeta R β_sp θ_tot)
      (DecomposeMainFit w E dF_rm dF_wt dF_sp splitSpaceCoeff splitTimeCoeff
        R θ_rm T_rm C_wt θ_wt θ_sp T_sp T_bsp)
      (DecomposeThresholdFails θ_rm θ_wt θ_sp)
      (decomposeMainTime E dF_wt R L θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp splitTimeCoeff)
      (decomposeMainOutBound R L θ_rm C_wt θ_wt θ_sp)) := by
  sep_enter ⟨H, G⟩ with hH hG hFit
  have hFit_orig := hFit
  obtain ⟨hw, hEFit, hdFwtFit, h15HFit, hin_le_sc, hrm_le_sc, hpl_le_sc, hgr_fit, htot_lt⟩ := hFit
  let inp := H.encode ++ G.encode
  have hHenc : H.encode.length = 2 + H.m + H.m := by rw [graph_encode_length]; wr_omega
  have hGenc : G.encode.length = 2 + G.m + G.m := by rw [graph_encode_length]; wr_omega
  have hinp_len : inp.length = H.encode.length + G.encode.length := List.length_append
  have htot_unfold : decomposeTotalSpace E dF_rm dF_wt dF_sp
      (decomposeBranchSpace R θ_rm T_rm C_wt θ_wt θ_sp T_bsp splitSpaceCoeff H G) H G < 2 ^ w := htot_lt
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
    have hlen_eq : hlen = H.encode.length := by clear * - hhlen hHenc; omega
    subst hlen_eq; clear hhlen
    sep_apply graph_encode_head_cells G H.encode.length
    sep_step
    sep_step
    sep_apply (graph_encode_head_cells G H.encode.length).symm
    have hE_ne0 : E ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hin_le_sc
      change inp.length ≤ 1 at hin_le_sc
      clear * - hin_le_sc hinp_len hHenc hGenc; omega
    have hbase_le_sc : H.size + G.size + 2 ≤ (H.size + G.size + 2) ^ E :=
      Nat.le_self_pow hE_ne0 (H.size + G.size + 2)
    have hbase_lt_w : H.n + H.m + G.n + G.m + 2 < 2 ^ w := by
      clear * - hbase_le_sc htot_unfold; unfold Graph.size at hbase_le_sc htot_unfold; omega
    have hgsz_lt_w : G.n + G.m < 2 ^ w := by clear * - hbase_lt_w; omega
    sep_step
    sep_step
    have hgsz_eq : gsz = G.size := hgsz
    subst hgsz_eq; clear hgsz
    sep_step
    have hbase_eq : base = H.size + G.size + 2 := by clear * - hbase; unfold Graph.size; omega
    subst hbase_eq; clear hbase
    have hbase_ge2 : 1 ≤ H.size + G.size + 2 := by omega
    have hsc_lt : (H.size + G.size + 2) ^ E < 2 ^ w := by clear * - htot_unfold; omega
    sep_step from (H.size + G.size + 2)
    subst hscratch
    clear hE_ne0 hbase_ge2 hsc_lt hbase_lt_w
    let sc := (H.size + G.size + 2) ^ E
    let planSp := planarIncidenceSpace H.n H.m + planaritySpace H.n H.m
    let rwLen := H.encode.length + H.n + 2
    let rmFitsSp := fitsSpace2 dF_rm 0 H.n (G.size + rwLen)
    let brSp := decomposeBranchSpace R θ_rm T_rm C_wt θ_wt θ_sp T_bsp splitSpaceCoeff H G
    let brFits := max (fitsSpace dF_wt G.size G.size) (fitsSpace dF_sp H.encode.length G.size)
    have htot_bd : sc + planSp + rmFitsSp + brFits + brSp + 10 < 2 ^ w := htot_unfold
    clear htot_lt htot_unfold
    have hw1 : 1 < 2 ^ w := Nat.lt_trans (by decide : 1 < 5) hw
    have hGfit : H.encode.length + G.encode.length < 2 ^ w := by
      clear * - hin_le_sc hinp_len htot_bd; dsimp only [inp] at hinp_len; omega
    have hHfit : 0 + H.encode.length < 2 ^ w := by clear * - hGfit; omega
    have hglen_eq : glen = G.encode.length := by clear * - hglen hGenc; omega
    subst hglen_eq; clear hglen
    -- Split `Assn.free inp.length (2 ^ w - inp.length)` into:
    -- `[inp.length, sc)`, `[sc, sc + planSp + rmFitsSp + brFits + brSp)`, and the untouched tail.
    have hfree_sc : 2 ^ w - inp.length =
        (sc - inp.length) + ((planSp + (rmFitsSp + (brFits + brSp))) +
          (2 ^ w - (sc + planSp + rmFitsSp + brFits + brSp))) := by
      clear * - hin_le_sc htot_bd
      have : inp.length ≤ sc := hin_le_sc
      omega
    sep_apply (congrArg (Assn.free inp.length) hfree_sc)
    sep_apply Assn.free_add' inp.length (sc - inp.length) _
    have hsc_addr : inp.length + (sc - inp.length) = sc := Nat.add_sub_of_le hin_le_sc
    rw [hsc_addr]
    clear hfree_sc hsc_addr
    sep_apply Assn.free_add' sc (planSp + (rmFitsSp + (brFits + brSp))) _
    sep_apply (Assn.noDebt_free (sc + (planSp + (rmFitsSp + (brFits + brSp)))) _).le_gc
    sep_apply Assn.free_add' sc planSp (rmFitsSp + (brFits + brSp))
    -- Pull `planSp` credits into `Assn.tank` for `targetPlanarity(0, sc)`.
    apply SE.pull_free_to_tank (a := sc) (n := planSp)
    sep_apply (show Assn.tank sc planSp =
        Assn.tank sc (planarIncidenceSpace H.n H.m + (planaritySpace H.n H.m + 0)) by
      dsimp only [planSp]; rw [Nat.add_zero])
    have hpl_fit : sc + planarIncidenceSpace H.n H.m + planaritySpace H.n H.m < 2 ^ w := by
      clear * - htot_bd; dsimp only [planSp] at htot_bd; omega
    have hpl_fit_u : (H.size + G.size + 2) ^ E +
        (8 * H.m + (H.n + 1 + 2 * H.m) + (H.n + 1 + 2 * H.m)) + 64 * (H.n + H.m + 2) < 2 ^ w := by
      clear * - hpl_fit; dsimp only [sc, planarIncidenceSpace, planaritySpace] at hpl_fit; omega
    have h64H_fit : 64 * (H.n + H.m + 2) < 2 ^ w :=
      Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hpl_fit_u
    have hincH_fit : (H.size + G.size + 2) ^ E +
        (8 * H.m + (H.n + 1 + 2 * H.m) + (H.n + 1 + 2 * H.m)) < 2 ^ w :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hpl_fit_u
    sep_step from (H, 0) with hisP_bit hisP_iff
    sep_apply (Assn.noDebt_tank _ 0).le_gc
    sep_step
    clear hpl_fit hpl_fit_u h64H_fit hincH_fit
    sep_step
    have hh1_eq : h1 = sc + planSp := by
      clear * - hh1; dsimp only [sc, planSp, planarIncidenceSpace, planaritySpace]; omega
    have hrows_eq : rows = rwLen := by clear * - hrows; dsimp only [rwLen]; omega
    subst hh1_eq hrows_eq
    clear hh1 hrows
    -- Call `rmFitsP(0, H.n, G.size + rwLen, sc + planSp)`.
    have hrm_fit : sc + planSp + rmFitsSp + (brFits + brSp) < 2 ^ w := by
      clear * - htot_bd; omega
    have hgsz_rw_lt : G.size + rwLen < 2 ^ w := by
      clear * - htot_bd hbase_le_sc hHenc
      dsimp only [rwLen, sc, planSp, planaritySpace, Graph.size] at *
      omega
    sep_step from (0, H.n, G.size + rwLen, brFits + brSp) with hh2_lo hh2_hi
    have hh2_tot : h2 + brFits + brSp < 2 ^ w := by clear * - hh2_hi htot_bd; omega
    clear hrm_fit hgsz_rw_lt htot_bd hh2_lo hh2_hi hbase_le_sc hHenc hGenc hinp_len
    sep_step
    sep_apply dm_drop_pt_blk (sc + planSp) _ (sc + planSp + 1) _
    sep_step
    · -- Subbranch A1: `H` is planar (`isPlanar = 1`).
      have hisP1 : isPlanar = 1 := by clear * - hisP_bit hcond_1; omega
      have hHplanar : H.EmbedsIn 2 True := hisP_iff.mp hisP1
      clear hisP1 hisP_bit hisP_iff hgr_fit hFit_orig hHfit
      let kVal := planarForcingBound H.n
      let wtFSp := fitsSpace dF_wt G.size G.size
      have hwtFits_le : wtFSp ≤ brFits := le_max_left _ _
      have hrem_split : brFits + brSp = wtFSp + ((brFits - wtFSp) + brSp) := by
        clear * - hwtFits_le; omega
      sep_apply (congrArg (Assn.free h2) hrem_split)
      clear hrem_split
      sep_apply Assn.free_add' h2 wtFSp ((brFits - wtFSp) + brSp)
      have hwt_fit : h2 + wtFSp < 2 ^ w := by
        clear * - hh2_tot hwtFits_le; omega
      sep_step from (H.n, G.size)
      have hk_eq : k = if kVal ≤ G.size ∧ θ_wt kVal ≤ G.size then kVal else 0 := by assumption
      have h2gsz_fit : G.size + G.size + 2 < 2 ^ w := by
        have hle : G.size + G.size + 2 ≤ wtFSp :=
          Nat.le_self_pow (Nat.succ_ne_zero dF_wt) (G.size + G.size + 2)
        clear * - hle hwt_fit; omega
      have hwt_pow_lt : (G.size + G.size + 2) ^ (dF_wt + 1) < 2 ^ w :=
        Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hwt_fit
      sep_step from (G.size + G.size + 2)
      clear hwt_fit h2gsz_fit hwt_pow_lt hdFwtFit h15HFit
      have hwtFitsSp_eq : wtFitsSp = wtFSp := by assumption
      subst hwtFitsSp_eq
      sep_step
      have hrmOk_le1 : rmOk ≤ 1 := by
        have : rmOk = if θ_rm (0, H.n) ≤ G.size + rwLen then 1 else 0 := by assumption
        split_ifs at this <;> omega
      have hk_lt_w : k < 2 ^ w := by
        rw [hk_eq]; split_ifs with hk_if
        · clear * - hgsz_lt_w hk_if; unfold Graph.size at *; omega
        · exact Nat.lt_trans Nat.zero_lt_one hw1
      have hok_lt : rmOk * k < 2 ^ w := by
        calc rmOk * k ≤ 1 * k := Nat.mul_le_mul_right _ hrmOk_le1
          _ = k := Nat.one_mul _
          _ < 2 ^ w := hk_lt_w
      clear hrmOk_le1 hgsz_lt_w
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
        have hnot_fail : ¬ DecomposeThresholdFails θ_rm θ_wt θ_sp H G := by
          intro hf
          unfold DecomposeThresholdFails at hf
          dsimp only at hf
          rw [ite_eq_left hHplanar] at hf
          exact hf.2 ⟨hrm_ok, hwt_ok.1, hwt_ok.2⟩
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
          clear * - hrows_enc hbrSp_eq; rw [hrows_enc, hbrSp_eq]; dsimp only [rmBud]; omega
        sep_apply (congrArg (Assn.free (h2 + wtFSp)) hbrSp_split)
        clear hbrSp_split
        sep_apply (Assn.list_append 0 H.encode G.encode).symm
        have hq_fit : h2 + wtFSp + (encodeConcreteRows [unrootedRow H]).length +
            T_rm (0, H.n) (G.size + (encodeConcreteRows [unrootedRow H]).length) +
            (max rmBud plBud + (brFits - wtFSp)) < 2 ^ w := by
          clear * - hh2_tot hwtFits_le hrows_enc hbrSp_eq
          rw [hrows_enc]; rw [hbrSp_eq] at hh2_tot; dsimp only [rmBud] at hh2_tot ⊢; omega
        sep_step from (H, G, max rmBud plBud + (brFits - wtFSp)) with
          hq_lo hq_hi hv_le hq_res
        rw [hrows_enc] at hq_lo hv_le hq_fit ⊢
        have hv_lt : v + (max rmBud plBud + (brFits - wtFSp)) < 2 ^ w := by
          clear * - hv_le hq_fit; omega
        clear hq_fit hh2_tot hbrSp_eq hwtFits_le hrows_enc
        sep_step
        sep_step
        sep_step
        sep_apply dm_drop_q_dead (h2 + wtFSp) (h2 + wtFSp + rwLen) outPtr
          (rootedQueryWords res).length v (encodeConcreteRows [unrootedRow H])
        sep_step
        · -- Hit: `qLen ≠ 0` (`res = some (R, W)`).
          refine se_dm_hit_ret (remFree := max rmBud plBud + (brFits - wtFSp))
            hwriteMinor hcopy hw hH hq_lo hq_hi hv_le hv_lt
            hq_res hqLen hcond_3 (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
            hin_le_sc (hrm_le_sc hrm_ok) hnot_fail ?_
            rfl rfl rfl rfl (by simp) (by simp) (by decide) (by decide) ?_ ?_
          · unfold decomposeMainOutBound
            rw [ite_eq_right (Nat.ne_of_gt hHn_pos), ite_eq_left hHplanar,
              ite_eq_left ⟨hrm_ok, hwt_ok.1, hwt_ok.2⟩]
            exact le_max_left _ _
          · simp only [List.prod_cons, List.prod_nil, mul_one]; exact le_of_eq (by ac_rfl)
          · clear * - hHplanar hrm_ok hwt_ok planSp rwLen kVal rmBud
            have htime_cmp :
                (20 * E + 20) + planSp + 8300 * (H.n + H.m + 1) + T_frm (0, H.n) (G.size + rwLen) +
                (1150 * H.n + T_fwt kVal G.size + 200) + (20 * (dF_wt + 1) + 20) +
                (rmBud + 17 * H.encode.length + 150) + (117 * rmBud + 180) + 300 ≤
                decomposeMainTime E dF_wt R L θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp
                  splitTimeCoeff H G := by
              unfold decomposeMainTime
              dsimp only
              rw [ite_eq_left hHplanar, ite_eq_left hwt_ok.1, ite_eq_left ⟨hrm_ok, hwt_ok.1, hwt_ok.2⟩]
              have hmax : 117 * rmBud + 200 ≤ max (117 * rmBud + 200)
                  ((18 * C_wt kVal + 160) * (G.size + 1) +
                    17 * decomposePlanarOutputSpace C_wt kVal G.size + 100) := le_max_left _ _
              dsimp only [rwLen, rmBud, kVal, planSp] at hmax ⊢
              omega
            have hcast := Int.ofNat_le.mpr htime_cmp
            dsimp only [kVal, rmBud] at hcast
            push_cast at hcast ⊢
            rw [ite_eq_left hwt_ok.1]
            clear * - hcast
            omega
        · -- Miss: `qLen = 0` (`res = none`), call `decomposePlanar`.
          have hres_none : res = none := (rootedQueryWords_length_eq_zero_iff res).mp (hqLen.symm.trans hcond_3)
          have hnoMinor : ¬ H.HasMinor G := (unrootedQuery_correct hH hq_res).1 hres_none
          sep_apply (Assn.noDebt_list outPtr (rootedQueryWords res)).le_gc
          rw [hk_val]
          have hv_pl_split : max rmBud plBud + (brFits - wtFSp) =
              plBud + (max rmBud plBud - plBud + (brFits - wtFSp)) := by
            have : plBud ≤ max rmBud plBud := le_max_right _ _
            clear * - this; omega
          sep_apply (congrArg (Assn.free v) hv_pl_split)
          clear hv_pl_split
          have hk_lt_w' : kVal < 2 ^ w := by rw [← hk_val]; exact hk_lt_w
          have hpl_sp_fit : v + plBud + (max rmBud plBud - plBud + (brFits - wtFSp)) < 2 ^ w := by
            have : plBud ≤ max rmBud plBud := le_max_right _ _
            clear * - hv_lt this; omega
          clear hv_lt hq_lo hq_hi hv_le hq_res hqLen hcond_3
          sep_step from (H, G, max rmBud plBud - plBud + (brFits - wtFSp)) with
            hpl_lo hpl_words_le hpl_ans hpl_v2_le
          sep_step
          sep_step
          sep_apply dm_drop_out_dead v _ _ v2 _
          -- Copy `words` from `out` to `0`.
          have hwords_le_sc : words.length ≤ sc :=
            hpl_words_le.trans (hpl_le_sc hHplanar hwt_ok.1 hwt_ok.2)
          sep_apply dm_input_to_copy_blk hin_le_sc hwords_le_sc
          have hbeta_le : widthTestBound kVal ≤ decomposeBeta R β_sp θ_tot H.encode := by
            unfold decomposeBeta
            have h0 : H.encode.getD 0 0 = H.n := rfl
            rw [h0]
            exact le_trans (le_max_left _ _) (le_max_right _ _)
          refine se_dm_copy_ret hcopy hw1 rfl rfl (by simp) (by decide)
            ?_ hnot_fail ?_ (hpl_ans.mono hbeta_le) ?_
          · simp only [List.prod_cons, List.prod_nil, mul_one]
            exact (le_of_eq (by ac_rfl)).trans (Assn.le_mul_gc _)
          · unfold decomposeMainOutBound
            rw [ite_eq_right (Nat.ne_of_gt hHn_pos), ite_eq_left hHplanar,
              ite_eq_left ⟨hrm_ok, hwt_ok.1, hwt_ok.2⟩]
            exact hpl_words_le.trans (le_max_right _ _)
          · clear * - hHplanar hrm_ok hwt_ok hpl_words_le planSp rwLen kVal rmBud
            have htime_cmp :
                (20 * E + 20) + planSp + 8300 * (H.n + H.m + 1) + T_frm (0, H.n) (G.size + rwLen) +
                (1150 * H.n + T_fwt kVal G.size + 200) + (20 * (dF_wt + 1) + 20) +
                (rmBud + 17 * H.encode.length + 150) +
                (18 * C_wt kVal + 160) * (G.size + 1) + (17 * words.length + 17) + 300 ≤
                decomposeMainTime E dF_wt R L θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp
                  splitTimeCoeff H G := by
              unfold decomposeMainTime
              dsimp only
              rw [ite_eq_left hHplanar, ite_eq_left hwt_ok.1, ite_eq_left ⟨hrm_ok, hwt_ok.1, hwt_ok.2⟩]
              have hmax : (18 * C_wt kVal + 160) * (G.size + 1) +
                  17 * decomposePlanarOutputSpace C_wt kVal G.size + 100 ≤
                  max (117 * rmBud + 200) ((18 * C_wt kVal + 160) * (G.size + 1) +
                    17 * decomposePlanarOutputSpace C_wt kVal G.size + 100) := le_max_right _ _
              dsimp only [rwLen, rmBud, kVal, planSp] at hmax ⊢
              omega
            have hcast := Int.ofNat_le.mpr htime_cmp
            dsimp only [kVal, rmBud] at hcast
            push_cast at hcast ⊢
            rw [ite_eq_left hwt_ok.1]
            clear * - hcast
            omega
      · -- Subbranch A1b: `ok = 0` (below threshold in planar branch → `return 0`).
        have hnot_all : ¬ (θ_rm (0, H.n) ≤ G.size + rwLen ∧ kVal ≤ G.size ∧ θ_wt kVal ≤ G.size) := by
          rintro ⟨h1, h2, h3⟩
          have hrm1 : rmOk = 1 := by
            have : rmOk = if θ_rm (0, H.n) ≤ G.size + rwLen then 1 else 0 := by assumption
            rw [this, ite_eq_left h1]
          have hkpos : 0 < kVal := planarForcingBound_pos H.n
          have hk1 : k = kVal := hk_eq.trans (ite_eq_left ⟨h2, h3⟩)
          have hok0 : rmOk * k = 0 := hcond_2
          rw [hrm1, hk1, Nat.one_mul] at hok0
          clear * - hkpos hok0; omega
        have hfails : DecomposeThresholdFails θ_rm θ_wt θ_sp H G := by
          unfold DecomposeThresholdFails
          dsimp only
          rw [ite_eq_left hHplanar]
          exact ⟨hHn_pos, hnot_all⟩
        sep_apply (Assn.list_append 0 H.encode G.encode).symm
        refine se_dm_fail_ret hw1 ?_ hfails ?_
        · simp only [List.prod_cons, List.prod_nil, mul_one]
          exact Assn.mul_le_mul_of_le le_rfl
            ((Assn.noDebt_free _ _).mul (Assn.noDebt_free _ _)).le_gc
        · clear * - hHplanar hnot_all planSp rwLen kVal
          have htime_cmp :
              (20 * E + 20) + planSp + 8300 * (H.n + H.m + 1) + T_frm (0, H.n) (G.size + rwLen) +
              (1150 * H.n + (if kVal ≤ G.size then T_fwt kVal G.size else 0) + 200) +
              (20 * (dF_wt + 1) + 20) + 300 ≤
              decomposeMainTime E dF_wt R L θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp
                splitTimeCoeff H G := by
            unfold decomposeMainTime
            dsimp only
            rw [ite_eq_left hHplanar, ite_eq_right hnot_all]
            dsimp only [rwLen, kVal, planSp] at *
            omega
          have hcast := Int.ofNat_le.mpr htime_cmp
          dsimp only [kVal] at hcast
          push_cast at hcast ⊢
          clear * - hcast
          omega
    · -- Subbranch A2: `H` is non-planar (`isPlanar = 0`).
      have hisP0 : isPlanar = 0 := hcond_1
      have hHnonplan : ¬ H.EmbedsIn 2 True := fun hp => by
        have := hisP_iff.mpr hp; clear * - this hisP0; omega
      clear hisP0 hisP_bit hisP_iff hpl_le_sc hdFwtFit h15HFit hgsz_lt_w
      let spFitsSp := fitsSpace dF_sp H.encode.length G.size
      have hspFits_le : spFitsSp ≤ brFits := le_max_right _ _
      have hrem_split : brFits + brSp = spFitsSp + ((brFits - spFitsSp) + brSp) := by
        clear * - hspFits_le; omega
      sep_apply (congrArg (Assn.free h2) hrem_split)
      clear hrem_split
      have hsp_fits_fit : h2 + spFitsSp + ((brFits - spFitsSp) + brSp) < 2 ^ w := by
        clear * - hh2_tot hspFits_le; omega
      sep_step from (H, G.size, (brFits - spFitsSp) + brSp) with hh3_lo hh3_hi
      have hh3_tot : h3 + (brFits - spFitsSp) + brSp < 2 ^ w := by
        clear * - hh3_hi hsp_fits_fit; omega
      clear hsp_fits_fit hh2_tot hh3_lo hh3_hi hspFits_le
      sep_step
      sep_apply dm_drop_pt_blk h2 _ (h2 + 1) _
      have hrmOk_le1 : rmOk ≤ 1 := by
        have : rmOk = if θ_rm (0, H.n) ≤ G.size + rwLen then 1 else 0 := by assumption
        split_ifs at this <;> omega
      have hspOk_le1 : spOk ≤ 1 := by
        have : spOk = if θ_sp H.encode ≤ G.size then 1 else 0 := by assumption
        split_ifs at this <;> omega
      have hok_lt : rmOk * spOk < 2 ^ w :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul hrmOk_le1 hspOk_le1) hw1
      clear hrmOk_le1 hspOk_le1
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
        have hnot_fail : ¬ DecomposeThresholdFails θ_rm θ_wt θ_sp H G := by
          intro hf
          unfold DecomposeThresholdFails at hf
          dsimp only at hf
          rw [ite_eq_right hHnonplan] at hf
          exact hf.2 ⟨hrm_ok, hsp_ok⟩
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
          clear * - hrows_enc hbrSp_eq; rw [hrows_enc, hbrSp_eq]; dsimp only [rmBud]; omega
        sep_apply (congrArg (Assn.free h3) hbrSp_split)
        clear hbrSp_split
        sep_apply (Assn.list_append 0 H.encode G.encode).symm
        have hq_fit : h3 + (encodeConcreteRows [unrootedRow H]).length +
            T_rm (0, H.n) (G.size + (encodeConcreteRows [unrootedRow H]).length) +
            (max rmBud grBud + (brFits - spFitsSp)) < 2 ^ w := by
          clear * - hh3_tot hrows_enc hbrSp_eq
          rw [hrows_enc]; rw [hbrSp_eq] at hh3_tot; dsimp only [rmBud] at hh3_tot ⊢; omega
        sep_step from (H, G, max rmBud grBud + (brFits - spFitsSp)) with
          hq_lo hq_hi hv_le hq_res
        rw [hrows_enc] at hq_lo hv_le hq_fit ⊢
        have hv_lt : v + (max rmBud grBud + (brFits - spFitsSp)) < 2 ^ w := by
          clear * - hv_le hq_fit; omega
        clear hq_fit hh3_tot hbrSp_eq hrows_enc
        sep_step
        sep_step
        sep_step
        sep_apply dm_drop_q_dead h3 (h3 + rwLen) outPtr
          (rootedQueryWords res).length v (encodeConcreteRows [unrootedRow H])
        sep_step
        · -- Hit: `qLen ≠ 0` (`res = some (R, W)`).
          refine se_dm_hit_ret (remFree := max rmBud grBud + (brFits - spFitsSp))
            hwriteMinor hcopy hw hH hq_lo hq_hi hv_le hv_lt
            hq_res hqLen hcond_3 (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
            hin_le_sc (hrm_le_sc hrm_ok) hnot_fail ?_
            rfl rfl rfl rfl (by simp) (by simp) (by decide) (by decide) ?_ ?_
          · unfold decomposeMainOutBound
            rw [ite_eq_right (Nat.ne_of_gt hHn_pos), ite_eq_right hHnonplan,
              ite_eq_left ⟨hrm_ok, hsp_ok⟩]
            exact le_max_left _ _
          · simp only [List.prod_cons, List.prod_nil, mul_one]; exact le_of_eq (by ac_rfl)
          · clear * - hHnonplan hrm_ok hsp_ok planSp rwLen rmBud
            have htime_cmp :
                (20 * E + 20) + planSp + 8300 * (H.n + H.m + 1) + T_frm (0, H.n) (G.size + rwLen) +
                T_fsp H.encode G.size + (rmBud + 17 * H.encode.length + 150) +
                (117 * rmBud + 180) + 300 ≤
                decomposeMainTime E dF_wt R L θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp
                  splitTimeCoeff H G := by
              unfold decomposeMainTime
              dsimp only
              rw [ite_eq_right hHnonplan, ite_eq_left ⟨hrm_ok, hsp_ok⟩]
              have hmax : 117 * rmBud + 200 ≤ max (117 * rmBud + 200)
                  (T_bsp H.encode G.size + growForestTime (R H.encode) (L H.encode) splitTimeCoeff G +
                    17 * growOutputCoeff (R H.encode) (L H.encode) * (G.size + 1) + 100) :=
                le_max_left _ _
              dsimp only [rwLen, rmBud, planSp] at hmax ⊢
              omega
            have hcast := Int.ofNat_le.mpr htime_cmp
            dsimp only [rmBud] at hcast
            push_cast at hcast ⊢
            clear * - hcast
            omega
        · -- Miss: `qLen = 0` (`res = none`), call `spBoundP` then `runGrowForest`.
          have hres_none : res = none := (rootedQueryWords_length_eq_zero_iff res).mp (hqLen.symm.trans hcond_3)
          have hnoMinor : ¬ H.HasMinor G := (unrootedQuery_correct hH hq_res).1 hres_none
          sep_apply (Assn.noDebt_list outPtr (rootedQueryWords res)).le_gc
          obtain ⟨h4R_fit, h10R_fit, hR_fit, hgr_words_sc, hsp_space_ok, hsp_time_ok⟩ :=
            hgr_fit hHnonplan hsp_ok
          have hbeta_sp_fit : β_sp H.encode < 2 ^ w := hspBetaFit H G hHnonplan hsp_ok hFit_orig
          have hv_gr_split : max rmBud grBud + (brFits - spFitsSp) =
              T_bsp H.encode G.size +
              (growForestSpace (R H.encode) splitSpaceCoeff G +
                (max rmBud grBud - grBud + (brFits - spFitsSp))) := by
            have : grBud ≤ max rmBud grBud := le_max_right _ _
            clear * - this; dsimp only [grBud] at this ⊢; omega
          sep_apply (congrArg (Assn.free v) hv_gr_split)
          clear hv_gr_split
          have hspb_fit : v + T_bsp H.encode G.size +
              (growForestSpace (R H.encode) splitSpaceCoeff G +
                (max rmBud grBud - grBud + (brFits - spFitsSp))) < 2 ^ w := by
            have : grBud ≤ max rmBud grBud := le_max_right _ _
            clear * - hv_lt this; dsimp only [grBud] at this ⊢; omega
          clear hv_lt hq_lo hq_hi hv_le hq_res hqLen hcond_3 hFit_orig hgr_fit
          sep_step from (H, G.size,
              growForestSpace (R H.encode) splitSpaceCoeff G +
                (max rmBud grBud - grBud + (brFits - spFitsSp))) with hv2_lo hv2_hi
          sep_step
          sep_apply dm_drop_spbound_dead v _ _ v2
          have hgf_fit : v2 + growForestSpace (R H.encode) splitSpaceCoeff G +
              (max rmBud grBud - grBud + (brFits - spFitsSp)) < 2 ^ w := by
            clear * - hv2_hi hspb_fit; omega
          clear hspb_fit hv2_lo hv2_hi
          sep_step from (H, G, max rmBud grBud - grBud + (brFits - spFitsSp)) with
            hgf_eq hgf_lo hgf_sc_le hgf_lin_le hgf_ans hgf_v3_le
          sep_step
          sep_step
          sep_apply dm_drop_out_dead v2 _ _ v3 _
          -- Copy `words` from `out` to `0`.
          have hwords_le_sc : words.length ≤ sc := hgf_sc_le.trans hgr_words_sc
          sep_apply dm_input_to_copy_blk hin_le_sc hwords_le_sc
          have hbeta_le : max (6 * R H.encode) (β_sp H.encode) ≤ decomposeBeta R β_sp θ_tot H.encode := by
            unfold decomposeBeta; exact le_max_left _ _
          refine se_dm_copy_ret hcopy hw1 rfl rfl (by simp) (by decide)
            ?_ hnot_fail ?_ (hgf_ans.mono hbeta_le) ?_
          · simp only [List.prod_cons, List.prod_nil, mul_one]
            exact (le_of_eq (by ac_rfl)).trans (Assn.le_mul_gc _)
          · unfold decomposeMainOutBound
            rw [ite_eq_right (Nat.ne_of_gt hHn_pos), ite_eq_right hHnonplan,
              ite_eq_left ⟨hrm_ok, hsp_ok⟩]
            exact hgf_lin_le.trans (le_max_right _ _)
          · clear * - hHnonplan hrm_ok hsp_ok hgf_lin_le planSp rwLen rmBud
            have htime_cmp :
                (20 * E + 20) + planSp + 8300 * (H.n + H.m + 1) + T_frm (0, H.n) (G.size + rwLen) +
                T_fsp H.encode G.size + (rmBud + 17 * H.encode.length + 150) +
                T_bsp H.encode G.size + growForestTime (R H.encode) (L H.encode) splitTimeCoeff G +
                (17 * words.length + 17) + 300 ≤
                decomposeMainTime E dF_wt R L θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp
                  splitTimeCoeff H G := by
              unfold decomposeMainTime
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
              omega
            have hcast := Int.ofNat_le.mpr htime_cmp
            dsimp only [rmBud] at hcast
            push_cast at hcast ⊢
            clear * - hcast
            omega
      · -- Subbranch A2b: `ok = 0` (below threshold in non-planar branch → `return 0`).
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
          clear * - hok0; omega
        have hfails : DecomposeThresholdFails θ_rm θ_wt θ_sp H G := by
          unfold DecomposeThresholdFails
          dsimp only
          rw [ite_eq_right hHnonplan]
          exact ⟨hHn_pos, hnot_all⟩
        sep_apply (Assn.list_append 0 H.encode G.encode).symm
        refine se_dm_fail_ret hw1 ?_ hfails ?_
        · simp only [List.prod_cons, List.prod_nil, mul_one]
          exact Assn.mul_le_mul_of_le le_rfl
            ((Assn.noDebt_free _ _).mul (Assn.noDebt_free _ _)).le_gc
        · clear * - hHnonplan hnot_all planSp rwLen
          have htime_cmp :
              (20 * E + 20) + planSp + 8300 * (H.n + H.m + 1) + T_frm (0, H.n) (G.size + rwLen) +
              T_fsp H.encode G.size + 300 ≤
              decomposeMainTime E dF_wt R L θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp
                splitTimeCoeff H G := by
            unfold decomposeMainTime
            dsimp only
            rw [ite_eq_right hHnonplan, ite_eq_right hnot_all]
            dsimp only [rwLen, planSp] at *
            omega
          have hcast := Int.ofNat_le.mpr htime_cmp
          push_cast at hcast ⊢
          clear * - hcast
          omega
  · -- Branch B: `H.n = 0`.
    clear htot_lt htot_unfold hFit_orig hrm_le_sc hpl_le_sc hgr_fit hin_le_sc hEFit hdFwtFit h15HFit
    have hHn0 : H.n = 0 := hcond
    have hnot_fail : ¬ DecomposeThresholdFails θ_rm θ_wt θ_sp H G := fun hf => by
      have : 0 < H.n := hf.1; wr_omega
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
    have hans0 : IsDecompositionAnswer H G (decomposeBeta R β_sp θ_tot H.encode) [0, 0, 0] :=
      emptyTarget_answer hH hHn0
    have hout0 : ([0, 0, 0] : List ℕ).length ≤
        decomposeMainOutBound R L θ_rm C_wt θ_wt θ_sp H G := by
      unfold decomposeMainOutBound
      rw [ite_eq_left hHn0]
      decide
    have htime0 : 500 ≤ decomposeMainTime E dF_wt R L θ_rm T_rm T_frm C_wt θ_wt T_fwt
        θ_sp T_fsp T_bsp splitTimeCoeff H G := by
      unfold decomposeMainTime
      dsimp only
      wr_omega
    sep_step
    sep_exists (some [0, 0, 0])
    dsimp only [decomposeMainPostRaw]
    sep_entail

/-- Verification of `decomposeMain` for any fixed exponent `E` and any valid `Split` space/time
coefficients `splitSpaceCoeff`, `splitTimeCoeff`. -/
theorem decomposeMain_meets
    {w E dF_rm dF_wt dF_sp splitSpaceCoeff splitTimeCoeff : ℕ}
    {p : Program}
    {f powEP powWtFitsP planarP rmFitsP planWidthFitsP spFitsP queryP
      writeMinorP planDecompP spBoundP growForestP copyP : ℕ}
    {R β_sp L θ_tot : List ℕ → ℕ}
    {θ_rm : ℕ × ℕ → ℕ} {T_rm T_frm : ℕ × ℕ → ℕ → ℕ}
    {C_wt θ_wt : ℕ → ℕ} {T_fwt : ℕ → ℕ → ℕ}
    {θ_sp : List ℕ → ℕ} {T_sp T_fsp T_bsp : List ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (decomposeMain powEP powWtFitsP planarP rmFitsP planWidthFitsP
      spFitsP queryP writeMinorP planDecompP spBoundP growForestP copyP))
    (hpowE : Meets w p powEP ((powConstSpec w E).withCost fun _ _ => 20 * E + 20))
    (hpowWt : Meets w p powWtFitsP
      ((powConstSpec w (dF_wt + 1)).withCost fun _ _ => 20 * (dF_wt + 1) + 20))
    (hplanar : Meets w p planarP ((testPlanarTargetInputSpec w).withCost fun x _ =>
      8300 * (x.1.n + x.1.m + 1)))
    (hrmFits : Meets w p rmFitsP (thresholdFitsSpec2 w θ_rm dF_rm T_frm))
    (hplanWidthFits : Meets w p planWidthFitsP (fittingPlanarWidthSpec w dF_wt θ_wt T_fwt))
    (hspFits : Meets w p spFitsP (splitFitsSpec w θ_sp dF_sp T_fsp))
    (hquery : Meets w p queryP (decomposeQuerySpec w T_rm))
    (hwriteMinor : Meets w p writeMinorP
      ((writeUnrootedAnswerSpec w).withCost fun W _ => 100 * W.encode.length + 150))
    (hplanDecomp : Meets w p planDecompP ((decomposePlanarSpec w C_wt).withCost fun (H, G, _) _ =>
      (18 * C_wt (planarForcingBound H.n) + 160) * (G.size + 1)))
    (hspBound : Meets w p spBoundP (splitBoundSpec w R β_sp T_bsp))
    (hspBetaFit : ∀ H G : Graph, ¬ H.EmbedsIn 2 True → θ_sp H.encode ≤ G.size →
      DecomposeMainFit w E dF_rm dF_wt dF_sp splitSpaceCoeff splitTimeCoeff
        R θ_rm T_rm C_wt θ_wt θ_sp T_sp T_bsp H G →
      β_sp H.encode < 2 ^ w)
    (hgrowForest : Meets w p growForestP (runGrowForestSpec w R β_sp L T_sp splitSpaceCoeff splitTimeCoeff))
    (hcopy : Meets w p copyP ((copyToBlockSpec w).withCost fun xs _ => 17 * xs.length + 10)) :
    Meets w p f (decomposeMainSpec w (decomposeBeta R β_sp θ_tot)
      (DecomposeMainFit w E dF_rm dF_wt dF_sp splitSpaceCoeff splitTimeCoeff
        R θ_rm T_rm C_wt θ_wt θ_sp T_sp T_bsp)
      (DecomposeThresholdFails θ_rm θ_wt θ_sp)
      (decomposeMainTime E dF_wt R L θ_rm T_rm T_frm C_wt θ_wt T_fwt θ_sp T_fsp T_bsp splitTimeCoeff)
      (decomposeMainOutBound R L θ_rm C_wt θ_wt θ_sp)) := by
  refine meets_decomposeMain_restore_block
    (decomposeMain_meets_raw hp hpowE hpowWt hplanar hrmFits hplanWidthFits hspFits
      hquery hwriteMinor hplanDecomp hspBound hspBetaFit hgrowForest hcopy)
    fun H G hFit => ?_
  have hin := hFit.2.2.2.2.1
  have htot := hFit.2.2.2.2.2.2.2.2
  unfold decomposeTotalSpace at htot
  dsimp only at htot
  wr_omega

end MinorDecomp

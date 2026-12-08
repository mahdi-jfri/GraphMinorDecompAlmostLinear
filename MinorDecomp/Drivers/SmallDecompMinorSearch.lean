module

public import MinorDecomp.Drivers.SmallDecompMinorCheck
public import MinorDecomp.Drivers.SmallSocietyFirstAnswer
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Bounded exhaustive H-minor search, Wagner planarity test, and small-input fallback

Using `checkTaggedMinor` (`SmallDecompMinorCheck.lean`) and `scanFirstAnswer`
(`SmallSocietyFirstAnswer.lean`), this file builds and verifies:
1. `hasMinorSearch`: decides `H.HasMinor G` in `O(H.size + G.size)` words of reusable `Assn.block`
   workspace and computable time `hasMinorSearchTime H.size G.size`, returning the first valid
   deduplicated tagged encoding `0 :: M.encode` when `H.HasMinor G` holds.
2. `smallPlanarTest`: decides `H.EmbedsIn 2 True` via Wagner's theorem (`planar_iff_no_k5_k33`)
   using two calls to `hasMinorSearch` on `K_5` and `K_{3,3}`, preserving 100% of its `Assn.block`
   workspace (zero cells dropped to `Assn.gc`).
3. `writeTrivialDecomp` and `smallMinorFallback`: on any pair `(H, G)` with `G.n ≤ β`, finds an
   `H`-minor model or emits the single-bag trivial decomposition `1 :: (trivialDecomp G).encode`,
   preserving 100% of its `Assn.block` workspace.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Length bound on deduplicated tagged minor models -/

theorem isDedupTaggedMinor_length_le {H G : Graph} {ws : List ℕ}
    (h : IsDedupTaggedMinor H G ws) :
    ws.length ≤ minorWordBound H.size G.size := by
  obtain ⟨M, ⟨⟨hblen, helen, hlt, _, hdisj, _⟩, hnd⟩, rfl⟩ := h
  have hflat_nd : M.branch.flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨hnd, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.disjoint_iff_ne]
    intro u hu v hv huv; subst huv
    have hd := hdisj i (hblen ▸ hi) j (hblen ▸ hj) (Nat.ne_of_lt hij)
    rw [Set.disjoint_left] at hd
    exact hd (by rw [MinorModel.branchSet, Set.mem_ofPred_eq, List.getD_eq_getElem _ _ hi]; exact hu)
      (by rw [MinorModel.branchSet, Set.mem_ofPred_eq, List.getD_eq_getElem _ _ hj]; exact hv)
  have hsub : M.branch.flatten.toFinset ⊆ Finset.range G.n := by
    intro v hv
    obtain ⟨b, hb, hvb⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hv)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    exact Finset.mem_range.mpr (hlt i (hblen ▸ hi) v (by
      rw [MinorModel.branchSet, Set.mem_ofPred_eq, List.getD_eq_getElem _ _ hi]; exact hvb))
  have hsum : (M.branch.map List.length).sum ≤ G.n := by
    have hc := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hflat_nd, Finset.card_range, List.length_flatten] at hc
  have hlen_enc : (M.branch.flatMap encList).length = M.branch.length + (M.branch.map List.length).sum := by
    induction M.branch with
    | nil => simp
    | cons b bs ih =>
      simp only [List.flatMap_cons, encList, List.length_append, List.length_cons,
        List.map_cons, List.sum_cons, ih]
      wr_omega
  simp only [List.length_cons, MinorModel.encode, List.length_append, encLists, encList, hlen_enc,
    hblen, helen, minorWordBound, Graph.size]
  wr_omega

/-! ## Candidate adapter for `scanFirstAnswer` -/

/-- Context bundled into the `info` frame for `scanFirstAnswer`. -/
structure MinorCandData (w : ℕ) where
  H : Graph
  G : Graph
  hPtr : ℕ
  gPtr : ℕ
  scratch : ℕ
  hH : H.IsSimple
  hG : G.IsSimple
  hw2 : 2 < 2 ^ w
  hHn : H.n < 2 ^ w
  hhPtr : hPtr + H.encode.length < 2 ^ w
  hgPtr : gPtr + G.encode.length < 2 ^ w
  hscr : scratch + 2 * G.n < 2 ^ w

/-- Owned memory referenced by `info` during `hasMinorSearch`. -/
def minorCandFrame {w : ℕ} (d : MinorCandData w) (info : ℕ) : Assn :=
  ⌜info + 4 < 2 ^ w⌝ *
  Assn.list info [d.hPtr, d.gPtr, d.scratch, minorWordBound d.H.size d.G.size] *
  Assn.list d.hPtr d.H.encode *
  Assn.list d.gPtr d.G.encode *
  Assn.block d.scratch (2 * d.G.n)

/-- Candidate checker adapter matching `depthCandidateSpec`. -/
wram_def checkMinorCand (checkMinor : ℕ) (info, cand, len) {
  hPtr := mem[info]
  gPtr := mem[info + 1]
  scratch := mem[info + 2]
  lim := mem[info + 3]
  if lim < len {
    return 0
  } else {
    res := checkMinor(cand, len, hPtr, gPtr, scratch)
    return res
  }
}

/-- Uniform per-candidate step cost bound depending only on `(H.size, G.size)`. -/
def checkMinorCandCost (hs gs : ℕ) : ℕ :=
  checkTaggedMinorCost hs hs gs gs (minorWordBound hs gs) + 120

private theorem checkTaggedMinorCost_mono {hn₁ hm₁ gn₁ gm₁ len₁ hn₂ hm₂ gn₂ gm₂ len₂ : ℕ}
    (h1 : hn₁ ≤ hn₂) (h2 : hm₁ ≤ hm₂) (h3 : gn₁ ≤ gn₂) (h4 : gm₁ ≤ gm₂) (h5 : len₁ ≤ len₂) :
    checkTaggedMinorCost hn₁ hm₁ gn₁ gm₁ len₁ ≤ checkTaggedMinorCost hn₂ hm₂ gn₂ gm₂ len₂ := by
  unfold checkTaggedMinorCost parseMinorBranchesCost checkMinorConnectivityCost
  have ha : (hn₁ + 1) * (14 * gn₁ + 180) ≤ (hn₂ + 1) * (14 * gn₂ + 180) :=
    Nat.mul_le_mul (by wr_omega) (by wr_omega)
  have hb : (110 * gm₁ + 220) * gn₁ ≤ (110 * gm₂ + 220) * gn₂ :=
    Nat.mul_le_mul (by wr_omega) h3
  wr_omega

theorem checkMinorCand_meets {w : ℕ} {p : Program} {f checkMinor : ℕ}
    (hp : p.procs[f]? = some (checkMinorCand checkMinor))
    (hchk : Meets w p checkMinor (checkTaggedMinorSpec w)) :
    Meets w p f (depthCandidateSpec w (minorCandFrame (w := w))
      (fun d ws => IsDedupTaggedMinor d.H d.G ws)
      (fun d _ => checkMinorCandCost d.H.size d.G.size)) := by
  sep_enter ⟨d, info, ws⟩ with ha
  unfold checkMinorCandCost
  sep_apply (show minorCandFrame d info =
      ⌜info + 4 < 2 ^ w⌝ *
      Assn.list info [d.hPtr, d.gPtr, d.scratch, minorWordBound d.H.size d.G.size] *
      Assn.list d.hPtr d.H.encode *
      Assn.list d.gPtr d.G.encode *
      Assn.block d.scratch (2 * d.G.n) from rfl)
  have hinfo : info + 4 < 2 ^ w := by assumption
  have hw2 : 2 < 2 ^ w := d.hw2
  have hH := d.hH
  have hG := d.hG
  have hHn := d.hHn
  have hhPtr := d.hhPtr
  have hgPtr := d.hgPtr
  have hscr := d.hscr
  sep_step; subst hhPtr_1
  sep_step; subst hgPtr_1
  sep_step; subst hscratch
  sep_step; subst hlim
  sep_step
  · -- `minorWordBound d.H.size d.G.size < ws.length`: cannot be a dedup minor model.
    have hno : ¬ IsDedupTaggedMinor d.H d.G ws := fun h => by
      have := isDedupTaggedMinor_length_le h; wr_omega
    sep_apply (show Assn.list info [d.hPtr, d.gPtr, d.scratch, minorWordBound d.H.size d.G.size] *
        Assn.list d.hPtr d.H.encode * Assn.list d.gPtr d.G.encode * Assn.block d.scratch (2 * d.G.n) ≤
        minorCandFrame d info by unfold minorCandFrame; sep_entail)
    sep_run
  · -- `ws.length ≤ minorWordBound d.H.size d.G.size`: run `checkTaggedMinor`.
    have hcost_le : checkTaggedMinorCost d.H.n d.H.m d.G.n d.G.m ws.length ≤
        checkTaggedMinorCost d.H.size d.H.size d.G.size d.G.size (minorWordBound d.H.size d.G.size) :=
      checkTaggedMinorCost_mono (by simp [Graph.size]) (by simp [Graph.size])
        (by simp [Graph.size]) (by simp [Graph.size]) (by wr_omega)
    sep_step from (d.H, d.G, ws)
    have hres_bit : res = 0 ∨ res = 1 := by assumption
    have hres_le : res ≤ 1 := by rcases hres_bit with rfl | rfl <;> wr_omega
    sep_apply (show Assn.list info [d.hPtr, d.gPtr, d.scratch, minorWordBound d.H.size d.G.size] *
        Assn.list d.hPtr d.H.encode * Assn.list d.gPtr d.G.encode * Assn.block d.scratch (2 * d.G.n) ≤
        minorCandFrame d info by unfold minorCandFrame; sep_entail)
    sep_run

/-! ## Procedure 1: `hasMinorSearch` -/

/-- Workspace size (in words) required by `hasMinorSearch`. -/
def hasMinorSearchSpace (hs gs : ℕ) : ℕ :=
  2 * hs + 4 * gs + 7

/-- Step time bound (computable in `H.size, G.size`) for `hasMinorSearch`. -/
def hasMinorSearchTime (hs gs : ℕ) : ℕ :=
  scanFirstAnswerCost (checkMinorCandCost hs gs) (minorWordBound hs gs) (minorDigitBase hs gs) + 250

/-- Decide `H.HasMinor G` by bounded exhaustive search over deduplicated tagged minor models.
Returns `0` if `¬ H.HasMinor G`, or `ws.length + 1` with `0 :: M.encode` stored at
`work + 4 + 2 * G.n` if `H.HasMinor G`. -/
wram_def hasMinorSearch (scanFirst : ℕ) (hPtr, gPtr, work) {
  hn := mem[hPtr]
  hm := mem[hPtr + 1]
  gn := mem[gPtr]
  gm := mem[gPtr + 1]
  hs := hn + hm
  gs := gn + gm
  lim := hs + hs + gs + gs + 3
  base := hs + gs + 2
  scratch := work + 4
  buf := scratch + gn + gn
  mem[work] := hPtr
  mem[work + 1] := gPtr
  mem[work + 2] := scratch
  mem[work + 3] := lim
  r := scanFirst(work, buf, lim, base)
  return r
}

def hasMinorSearchSpec (w : ℕ) : Spec (Graph × Graph) where
  pre := fun (H, G) args => ⨆ (hPtr : ℕ) (gPtr : ℕ) (work : ℕ),
    ⌜args = [hPtr, gPtr, work] ∧
      H.IsSimple ∧ G.IsSimple ∧
      3 < 2 ^ w ∧ hPtr + H.encode.length < 2 ^ w ∧ gPtr + G.encode.length < 2 ^ w ∧
      work + hasMinorSearchSpace H.size G.size + 1 < 2 ^ w⌝ *
    Assn.list hPtr H.encode * Assn.list gPtr G.encode *
    Assn.block work (hasMinorSearchSpace H.size G.size) *
    $ (hasMinorSearchTime H.size G.size : ℤ)
  post := fun (H, G) args r => ⨆ (hPtr : ℕ) (gPtr : ℕ) (work : ℕ) (ws : List ℕ),
    ⌜args = [hPtr, gPtr, work] ∧ ws.length ≤ minorWordBound H.size G.size ∧
      (r = 0 ↔ ¬ H.HasMinor G) ∧
      (r ≠ 0 → r = ws.length + 1 ∧ IsDedupTaggedMinor H G ws)⌝ *
    Assn.list hPtr H.encode * Assn.list gPtr G.encode *
    Assn.block work (4 + 2 * G.n) *
    Assn.list (work + 4 + 2 * G.n) ws *
    Assn.block (work + 4 + 2 * G.n + ws.length)
      (hasMinorSearchSpace H.size G.size - (4 + 2 * G.n + ws.length))

theorem hasMinorSearch_meets {w : ℕ} {p : Program} {f scanFirst : ℕ}
    (hp : p.procs[f]? = some (hasMinorSearch scanFirst))
    (hscan : Meets w p scanFirst (scanFirstAnswerSpec w (minorCandFrame (w := w))
      (fun d ws => IsDedupTaggedMinor d.H d.G ws)
      (fun d => checkMinorCandCost d.H.size d.G.size))) :
    Meets w p f (hasMinorSearchSpec w) := by
  sep_enter ⟨H, G⟩ with hH hG hw3 hhPtr hgPtr hwork
  unfold hasMinorSearchTime
  have hHenc : 2 ≤ H.encode.length := by rw [graph_encode_length]; wr_omega
  have hGenc : 2 ≤ G.encode.length := by rw [graph_encode_length]; wr_omega
  have hH0 : H.encode[0]'(by wr_omega) = H.n := rfl
  have hH1 : H.encode[1]'(by wr_omega) = H.m := rfl
  have hG0 : G.encode[0]'(by wr_omega) = G.n := rfl
  have hG1 : G.encode[1]'(by wr_omega) = G.m := rfl
  have hHn_lt : H.n < 2 ^ w := by unfold hasMinorSearchSpace Graph.size at hwork; wr_omega
  have hlim_eq : H.n + H.m + (H.n + H.m) + (G.n + G.m) + (G.n + G.m) + 3 =
      minorWordBound H.size G.size := by unfold minorWordBound Graph.size; wr_omega
  have hbase_eq : H.n + H.m + (G.n + G.m) + 2 = minorDigitBase H.size G.size := by
    unfold minorDigitBase Graph.size; wr_omega
  have hsp_split : hasMinorSearchSpace H.size G.size =
      4 + (2 * G.n + (minorWordBound H.size G.size +
        (hasMinorSearchSpace H.size G.size - (4 + 2 * G.n + minorWordBound H.size G.size)))) := by
    unfold hasMinorSearchSpace minorWordBound Graph.size; wr_omega
  sep_apply (congrArg (Assn.block work) hsp_split)
  sep_apply Assn.block_add work 4 _
  sep_apply Assn.block_add (work + 4) (2 * G.n) _
  sep_apply Assn.block_add (work + 4 + 2 * G.n) (minorWordBound H.size G.size) _
  sep_apply (show Assn.block work 4 = ⨆ u : List ℕ, ⌜u.length = 4⌝ * Assn.list work u from rfl)
  obtain ⟨u0, u1, u2, u3, rfl⟩ : ∃ u0 u1 u2 u3, u = [u0, u1, u2, u3] := by
    rcases u with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | _⟩⟩⟩⟩ <;> simp at h
    exact ⟨u0, u1, u2, u3, rfl⟩
  sep_apply (show Assn.list work [u0, u1, u2, u3] =
      (work ↦ u0) * (work + 1 ↦ u1) * (work + 2 ↦ u2) * (work + 3 ↦ u3) by
    simp [Assn.list_cons, mul_assoc])
  sep_step; rw [hH0] at hhn; subst hhn
  sep_step; rw [hH1] at hhm; subst hhm
  sep_step; rw [hG0] at hgn; subst hgn
  sep_step; rw [hG1] at hgm; subst hgm
  iterate 10 sep_step
  let d : MinorCandData w := {
    H := H, G := G, hPtr := hPtr, gPtr := gPtr, scratch := work + 4
    hH := hH, hG := hG, hw2 := by wr_omega, hHn := hHn_lt
    hhPtr := hhPtr, hgPtr := hgPtr
    hscr := by unfold hasMinorSearchSpace Graph.size at hwork; wr_omega
  }
  have hinfo_fit : work + 4 < 2 ^ w := by unfold hasMinorSearchSpace at hwork; wr_omega
  have hlim' : lim = minorWordBound H.size G.size := by
    unfold minorWordBound Graph.size; wr_omega
  have hbase' : base = minorDigitBase H.size G.size := by
    unfold minorDigitBase Graph.size; wr_omega
  have hbuf' : buf = work + 4 + 2 * G.n := by wr_omega
  sep_apply (show (work ↦ hPtr) * (work + 1 ↦ gPtr) * (work + 2 ↦ work + 4) *
      (work + 3 ↦ lim) =
      Assn.list work [d.hPtr, d.gPtr, d.scratch, minorWordBound d.H.size d.G.size] by
    rw [hlim']; simp [d, Assn.list_cons, mul_assoc])
  have hframe_eq : Assn.list work [d.hPtr, d.gPtr, d.scratch, minorWordBound d.H.size d.G.size] *
      Assn.list d.hPtr d.H.encode * Assn.list d.gPtr d.G.encode * Assn.block d.scratch (2 * d.G.n) ≤
      minorCandFrame d work := by
    unfold minorCandFrame
    sep_entail
  sep_apply hframe_eq
  rw [hlim', hbase', hbuf']
  have hbuf_fit : work + 4 + 2 * G.n + minorWordBound H.size G.size + 1 < 2 ^ w := by
    unfold hasMinorSearchSpace Graph.size at hwork
    unfold minorWordBound Graph.size; wr_omega
  have hbase_pos : 0 < minorDigitBase H.size G.size := by unfold minorDigitBase; wr_omega
  sep_step from (d, work, minorWordBound H.size G.size, minorDigitBase H.size G.size)
  sep_apply (show minorCandFrame d work =
      ⌜work + 4 < 2 ^ w⌝ *
      Assn.list work [d.hPtr, d.gPtr, d.scratch, minorWordBound d.H.size d.G.size] *
      Assn.list d.hPtr d.H.encode *
      Assn.list d.gPtr d.G.encode *
      Assn.block d.scratch (2 * d.G.n) from rfl)
  have hiff_minor : r = 0 ↔ ¬ H.HasMinor G := by
    rw [hasMinor_iff_exists_dedupTaggedMinor]
    have hscan0 : r = 0 ↔ ∀ ys : List ℕ, ys.length ≤ minorWordBound H.size G.size →
        (∀ v ∈ ys, v < minorDigitBase H.size G.size) → ¬ IsDedupTaggedMinor H G ys := by assumption
    rw [hscan0]
    constructor
    · rintro h ⟨ys, hys, hlen, hdig⟩; exact h ys hlen hdig hys
    · intro h ys hlen hdig hys; exact h ⟨ys, hys, hlen, hdig⟩
  have hfound : r ≠ 0 → r = ws.length + 1 ∧ IsDedupTaggedMinor H G ws := fun hr => by
    have hscan1 : r ≠ 0 → r = ws.length + 1 ∧
        firstBoundedCandidate (IsDedupTaggedMinor H G) (minorDigitBase H.size G.size) ws := by assumption
    have ⟨hlen_r, hfirst⟩ := hscan1 hr
    exact ⟨hlen_r, hfirst.1.2.1⟩
  have hpre_blk : Assn.list work [d.hPtr, d.gPtr, d.scratch, minorWordBound d.H.size d.G.size] *
      Assn.block (work + 4) (2 * G.n) ≤ Assn.block work (4 + 2 * G.n) := by
    rw [Assn.block_add]
    exact Assn.mul_le_mul_of_le (Assn.list_le_block (a := work) rfl) le_rfl
  have htail_blk : Assn.block (work + 4 + 2 * G.n + ws.length) (minorWordBound H.size G.size - ws.length) *
      Assn.block (work + 4 + 2 * G.n + minorWordBound H.size G.size)
        (hasMinorSearchSpace H.size G.size - (4 + 2 * G.n + minorWordBound H.size G.size)) =
      Assn.block (work + 4 + 2 * G.n + ws.length)
        (hasMinorSearchSpace H.size G.size - (4 + 2 * G.n + ws.length)) := by
    have haddr : work + 4 + 2 * G.n + ws.length + (minorWordBound H.size G.size - ws.length) =
        work + 4 + 2 * G.n + minorWordBound H.size G.size := by wr_omega
    have hsum : (minorWordBound H.size G.size - ws.length) +
        (hasMinorSearchSpace H.size G.size - (4 + 2 * G.n + minorWordBound H.size G.size)) =
        hasMinorSearchSpace H.size G.size - (4 + 2 * G.n + ws.length) := by
      unfold hasMinorSearchSpace minorWordBound Graph.size at *; wr_omega
    rw [← haddr, ← Assn.block_add, hsum]
  sep_apply hpre_blk
  sep_apply htail_blk
  sep_run
  dsimp only [d]; wr_omega

/-! ## Procedure 2: `writeK5`, `writeK33`, and `smallPlanarTest` -/

theorem completeGraph5_encode :
    (completeGraph 5).encode =
      [5, 10, 0, 1, 0, 2, 0, 3, 0, 4, 1, 2, 1, 3, 1, 4, 2, 3, 2, 4, 3, 4] := by
  decide

theorem completeGraph5_isSimple : (completeGraph 5).IsSimple := by
  unfold Graph.IsSimple Graph.IsValid
  decide

theorem completeGraph5_size : (completeGraph 5).size = 15 := by decide

theorem completeBipartite33_encode :
    (completeBipartite 3 3).encode =
      [6, 9, 0, 3, 0, 4, 0, 5, 1, 3, 1, 4, 1, 5, 2, 3, 2, 4, 2, 5] := by
  decide

theorem completeBipartite33_isSimple : (completeBipartite 3 3).IsSimple := by
  unfold Graph.IsSimple Graph.IsValid
  decide

theorem completeBipartite33_size : (completeBipartite 3 3).size = 15 := by decide

/-- Write `(completeGraph 5).encode` (22 words) into `dst[0..21]`. -/
wram_def writeK5 (dst) {
  mem[dst] := 5
  mem[dst + 1] := 10
  mem[dst + 2] := 0; mem[dst + 3] := 1
  mem[dst + 4] := 0; mem[dst + 5] := 2
  mem[dst + 6] := 0; mem[dst + 7] := 3
  mem[dst + 8] := 0; mem[dst + 9] := 4
  mem[dst + 10] := 1; mem[dst + 11] := 2
  mem[dst + 12] := 1; mem[dst + 13] := 3
  mem[dst + 14] := 1; mem[dst + 15] := 4
  mem[dst + 16] := 2; mem[dst + 17] := 3
  mem[dst + 18] := 2; mem[dst + 19] := 4
  mem[dst + 20] := 3; mem[dst + 21] := 4
  return 0
}

def writeK5Spec (w : ℕ) : Spec Unit where
  pre := fun _ args => ⨆ dst : ℕ,
    ⌜args = [dst] ∧ 22 < 2 ^ w ∧ dst + 22 < 2 ^ w⌝ *
    Assn.block dst 22 * $ (140 : ℤ)
  post := fun _ args r => ⨆ dst : ℕ,
    ⌜args = [dst] ∧ r = 0⌝ *
    Assn.list dst (completeGraph 5).encode

private theorem block_succ_eq (a n : ℕ) :
    Assn.block a (n + 1) = (⨆ v : ℕ, a ↦ v) * Assn.block (a + 1) n := by
  rw [Nat.add_comm n 1, Assn.block_add]
  congr 1
  apply le_antisymm
  · refine iSup_le fun l => Assn.pure_mul_le.mpr fun hl => ?_
    rcases l with _ | ⟨v, _ | _⟩ <;> simp at hl
    exact le_iSup_of_le v (by simp)
  · refine iSup_le fun v => by simpa [Assn.list_singleton] using Assn.list_le_block (a := a) (l := [v]) rfl

theorem writeK5_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writeK5) :
    Meets w p f (writeK5Spec w) := by
  sep_enter _ with hw22 hdst
  sep_apply (show Assn.block dst 22 = Assn.block dst 11 * Assn.block (dst + 11) 11 by
    rw [← Assn.block_add])
  repeat (first | sep_apply block_succ_eq | sep_step)
  rw [completeGraph5_encode]
  sep_apply (show (dst ↦ 5) * (dst + 1 ↦ 10) * (dst + 2 ↦ 0) * (dst + 3 ↦ 1) *
      (dst + 4 ↦ 0) * (dst + 5 ↦ 2) * (dst + 6 ↦ 0) * (dst + 7 ↦ 3) *
      (dst + 8 ↦ 0) * (dst + 9 ↦ 4) * (dst + 10 ↦ 1) * (dst + 11 ↦ 2) *
      (dst + 12 ↦ 1) * (dst + 13 ↦ 3) * (dst + 14 ↦ 1) * (dst + 15 ↦ 4) *
      (dst + 16 ↦ 2) * (dst + 17 ↦ 3) * (dst + 18 ↦ 2) * (dst + 19 ↦ 4) *
      (dst + 20 ↦ 3) * (dst + 21 ↦ 4) =
      Assn.list dst [5, 10, 0, 1, 0, 2, 0, 3, 0, 4, 1, 2, 1, 3, 1, 4, 2, 3, 2, 4, 3, 4] by
    simp [Assn.list_cons, mul_assoc])
  simp only [List.prod_cons, List.prod_nil, Assn.block_zero, mul_one]
  rw [mul_comm]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))

/-- Write `(completeBipartite 3 3).encode` (20 words) into `dst[0..19]`. -/
wram_def writeK33 (dst) {
  mem[dst] := 6
  mem[dst + 1] := 9
  mem[dst + 2] := 0; mem[dst + 3] := 3
  mem[dst + 4] := 0; mem[dst + 5] := 4
  mem[dst + 6] := 0; mem[dst + 7] := 5
  mem[dst + 8] := 1; mem[dst + 9] := 3
  mem[dst + 10] := 1; mem[dst + 11] := 4
  mem[dst + 12] := 1; mem[dst + 13] := 5
  mem[dst + 14] := 2; mem[dst + 15] := 3
  mem[dst + 16] := 2; mem[dst + 17] := 4
  mem[dst + 18] := 2; mem[dst + 19] := 5
  return 0
}

def writeK33Spec (w : ℕ) : Spec Unit where
  pre := fun _ args => ⨆ dst : ℕ,
    ⌜args = [dst] ∧ 20 < 2 ^ w ∧ dst + 20 < 2 ^ w⌝ *
    Assn.block dst 20 * $ (140 : ℤ)
  post := fun _ args r => ⨆ dst : ℕ,
    ⌜args = [dst] ∧ r = 0⌝ *
    Assn.list dst (completeBipartite 3 3).encode

theorem writeK33_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writeK33) :
    Meets w p f (writeK33Spec w) := by
  sep_enter _ with hw20 hdst
  repeat (first | sep_apply block_succ_eq | sep_step)
  rw [completeBipartite33_encode]
  sep_apply (show (dst ↦ 6) * (dst + 1 ↦ 9) * (dst + 2 ↦ 0) * (dst + 3 ↦ 3) *
      (dst + 4 ↦ 0) * (dst + 5 ↦ 4) * (dst + 6 ↦ 0) * (dst + 7 ↦ 5) *
      (dst + 8 ↦ 1) * (dst + 9 ↦ 3) * (dst + 10 ↦ 1) * (dst + 11 ↦ 4) *
      (dst + 12 ↦ 1) * (dst + 13 ↦ 5) * (dst + 14 ↦ 2) * (dst + 15 ↦ 3) *
      (dst + 16 ↦ 2) * (dst + 17 ↦ 4) * (dst + 18 ↦ 2) * (dst + 19 ↦ 5) =
      Assn.list dst [6, 9, 0, 3, 0, 4, 0, 5, 1, 3, 1, 4, 1, 5, 2, 3, 2, 4, 2, 5] by
    simp [Assn.list_cons, mul_assoc])
  simp only [List.prod_cons, List.prod_nil, Assn.block_zero, mul_one]
  rw [mul_comm]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))

/-- Workspace size (in words) required by `smallPlanarTest`. -/
def smallPlanarTestSpace (hs : ℕ) : ℕ :=
  22 + hasMinorSearchSpace 15 hs

/-- Computable step time bound for `smallPlanarTest` (depends only on `H.size`). -/
def smallPlanarTestTime (hs : ℕ) : ℕ :=
  2 * hasMinorSearchTime 15 hs + 400

/-- Decide `H.EmbedsIn 2 True` via Wagner's theorem using `hasMinorSearch` on `K_5` and `K_{3,3}`,
preserving 100% of its `Assn.block` workspace. -/
wram_def smallPlanarTest (wK5 wK33 hMinor : ℕ) (hPtr, work) {
  t := wK5(work)
  r5 := hMinor(work, hPtr, work + 22)
  if r5 == 0 {
    t := wK33(work)
    r33 := hMinor(work, hPtr, work + 22)
    if r33 == 0 {
      return 1
    } else {
      return 0
    }
  } else {
    return 0
  }
}

def smallPlanarTestSpec (w : ℕ) : Spec Graph where
  pre := fun H args => ⨆ (hPtr : ℕ) (work : ℕ),
    ⌜args = [hPtr, work] ∧
      H.IsSimple ∧ 22 < 2 ^ w ∧ hPtr + H.encode.length < 2 ^ w ∧
      work + smallPlanarTestSpace H.size + 1 < 2 ^ w⌝ *
    Assn.list hPtr H.encode * Assn.block work (smallPlanarTestSpace H.size) *
    $ (smallPlanarTestTime H.size : ℤ)
  post := fun H args r => ⨆ (hPtr : ℕ) (work : ℕ),
    ⌜args = [hPtr, work] ∧ (r = 0 ∨ r = 1) ∧ (r = 1 ↔ H.EmbedsIn 2 True)⌝ *
    Assn.list hPtr H.encode * Assn.block work (smallPlanarTestSpace H.size)

private theorem block_rejoin_search (work n sp : ℕ) (ws : List ℕ) (h : n + ws.length ≤ sp) :
    Assn.block work n * Assn.list (work + n) ws * Assn.block (work + n + ws.length) (sp - (n + ws.length)) ≤
      Assn.block work sp := by
  have h1 : Assn.list (work + n) ws ≤ Assn.block (work + n) ws.length := Assn.list_le_block rfl
  have h2 : Assn.block (work + n) ws.length * Assn.block (work + n + ws.length) (sp - (n + ws.length)) =
      Assn.block (work + n) (sp - n) := by
    rw [← Assn.block_add]; congr 1; wr_omega
  have h3 : Assn.block work n * Assn.block (work + n) (sp - n) = Assn.block work sp := by
    rw [← Assn.block_add]; congr 1; wr_omega
  calc Assn.block work n * Assn.list (work + n) ws * Assn.block (work + n + ws.length) (sp - (n + ws.length))
      ≤ Assn.block work n * Assn.block (work + n) ws.length *
          Assn.block (work + n + ws.length) (sp - (n + ws.length)) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h1) le_rfl
    _ = Assn.block work n * (Assn.block (work + n) ws.length *
          Assn.block (work + n + ws.length) (sp - (n + ws.length))) := mul_assoc _ _ _
    _ = Assn.block work n * Assn.block (work + n) (sp - n) := by rw [h2]
    _ = Assn.block work sp := h3

theorem smallPlanarTest_meets {w : ℕ} {p : Program} {f wK5 wK33 hMinor : ℕ}
    (hp : p.procs[f]? = some (smallPlanarTest wK5 wK33 hMinor))
    (h5 : Meets w p wK5 (writeK5Spec w))
    (h33 : Meets w p wK33 (writeK33Spec w))
    (hm : Meets w p hMinor (hasMinorSearchSpec w)) :
    Meets w p f (smallPlanarTestSpec w) := by
  sep_enter H with hH hw22 hhPtr hwork
  unfold smallPlanarTestTime
  have hsp_eq : smallPlanarTestSpace H.size = 22 + hasMinorSearchSpace 15 H.size := rfl
  sep_apply (congrArg (Assn.block work) hsp_eq)
  sep_apply Assn.block_add work 22 (hasMinorSearchSpace 15 H.size)
  sep_step from ()
  have hk5_len : (completeGraph 5).encode.length = 22 := by rw [completeGraph5_encode]; rfl
  have hk5_sz : (completeGraph 5).size = 15 := completeGraph5_size
  have hk5_s : (completeGraph 5).IsSimple := completeGraph5_isSimple
  have hk5_fit : work + 22 + hasMinorSearchSpace (completeGraph 5).size H.size + 1 < 2 ^ w := by
    rw [hk5_sz]; wr_omega
  sep_apply (show Assn.block (work + 22) (hasMinorSearchSpace 15 H.size) =
      Assn.block (work + 22) (hasMinorSearchSpace (completeGraph 5).size H.size) by rw [hk5_sz])
  sep_step from (completeGraph 5, H)
  have hre5 : Assn.block (work + 22) (4 + 2 * H.n) * Assn.list (work + 22 + 4 + 2 * H.n) ws *
      Assn.block (work + 22 + 4 + 2 * H.n + ws.length)
        (hasMinorSearchSpace (completeGraph 5).size H.size - (4 + 2 * H.n + ws.length)) ≤
      Assn.block (work + 22) (hasMinorSearchSpace 15 H.size) := by
    rw [hk5_sz]
    have hle : 4 + 2 * H.n + ws.length ≤ hasMinorSearchSpace 15 H.size := by
      rw [hk5_sz] at *
      unfold hasMinorSearchSpace minorWordBound Graph.size at *; wr_omega
    simpa only [Nat.add_assoc] using block_rejoin_search (work + 22) (4 + 2 * H.n)
      (hasMinorSearchSpace 15 H.size) ws hle
  sep_apply hre5
  sep_apply Assn.list_le_block (a := work) hk5_len
  have hr5_iff : r5 = 0 ↔ ¬ (completeGraph 5).HasMinor H := by assumption
  sep_step
  · -- `r5 = 0`: no `K_5`-minor. Now test `K_{3,3}`.
    have hno5 : ¬ (completeGraph 5).HasMinor H := hr5_iff.mp hcond
    sep_apply (show Assn.block work 22 = Assn.block work 20 * Assn.block (work + 20) 2 by
      rw [← Assn.block_add])
    sep_step from ()
    have hk33_len : (completeBipartite 3 3).encode.length = 20 := by rw [completeBipartite33_encode]; rfl
    have hk33_sz : (completeBipartite 3 3).size = 15 := completeBipartite33_size
    have hk33_s : (completeBipartite 3 3).IsSimple := completeBipartite33_isSimple
    have hk33_fit : work + 22 + hasMinorSearchSpace (completeBipartite 3 3).size H.size + 1 < 2 ^ w := by
      rw [hk33_sz]; wr_omega
    sep_apply (show Assn.block (work + 22) (hasMinorSearchSpace 15 H.size) =
        Assn.block (work + 22) (hasMinorSearchSpace (completeBipartite 3 3).size H.size) by rw [hk33_sz])
    sep_step from (completeBipartite 3 3, H)
    have hr33_iff : r33 = 0 ↔ ¬ (completeBipartite 3 3).HasMinor H := by assumption
    have hre33 : Assn.block (work + 22) (4 + 2 * H.n) * Assn.list (work + 22 + 4 + 2 * H.n) ws_1 *
        Assn.block (work + 22 + 4 + 2 * H.n + ws_1.length)
          (hasMinorSearchSpace (completeBipartite 3 3).size H.size - (4 + 2 * H.n + ws_1.length)) ≤
        Assn.block (work + 22) (hasMinorSearchSpace 15 H.size) := by
      rw [hk33_sz]
      have hle : 4 + 2 * H.n + ws_1.length ≤ hasMinorSearchSpace 15 H.size := by
        rw [hk33_sz] at *
        unfold hasMinorSearchSpace minorWordBound Graph.size at *; wr_omega
      simpa only [Nat.add_assoc] using block_rejoin_search (work + 22) (4 + 2 * H.n)
        (hasMinorSearchSpace 15 H.size) ws_1 hle
    sep_apply hre33
    sep_apply Assn.list_le_block (a := work) hk33_len
    sep_apply (show Assn.block work 20 * Assn.block (work + 20) 2 = Assn.block work 22 by
      rw [← Assn.block_add])
    sep_apply (show Assn.block work 22 * Assn.block (work + 22) (hasMinorSearchSpace 15 H.size) =
        Assn.block work (smallPlanarTestSpace H.size) by
      rw [← Assn.block_add]; rfl)
    sep_step
    · -- `r33 = 0`: neither `K_5` nor `K_{3,3}` minor → planar!
      have hno33 : ¬ (completeBipartite 3 3).HasMinor H := hr33_iff.mp hcond_1
      have hplan : H.EmbedsIn 2 True := (planar_iff_no_k5_k33 hH).mpr ⟨hno5, hno33⟩
      sep_run
      rw [hk5_sz, hk33_sz]; wr_omega
    · -- `r33 ≠ 0`: has `K_{3,3}`-minor → non-planar!
      have hhas33 : (completeBipartite 3 3).HasMinor H := by
        by_contra hno33; exact hcond_1 (hr33_iff.mpr hno33)
      have hnonplan : ¬ H.EmbedsIn 2 True := fun hp => ((planar_iff_no_k5_k33 hH).mp hp).2 hhas33
      sep_run
      rw [hk5_sz, hk33_sz]; wr_omega
  · -- `r5 ≠ 0`: has `K_5`-minor → non-planar!
    have hhas5 : (completeGraph 5).HasMinor H := by
      by_contra hno5; exact hcond (hr5_iff.mpr hno5)
    have hnonplan : ¬ H.EmbedsIn 2 True := fun hp => ((planar_iff_no_k5_k33 hH).mp hp).1 hhas5
    sep_apply (show Assn.block work 22 * Assn.block (work + 22) (hasMinorSearchSpace 15 H.size) =
        Assn.block work (smallPlanarTestSpace H.size) by
      rw [← Assn.block_add]; rfl)
    sep_run
    rw [hk5_sz]; wr_omega

/-! ## Procedure 3: `writeTrivialDecomp` and `smallMinorFallback` -/

/-- Emit `1 :: (trivialDecomp G).encode = [1, 1, G.n] ++ List.range G.n ++ [0, 1, 0]` at `dst`,
returning its length `G.n + 6`. -/
wram_def writeTrivialDecomp (gPtr, dst) {
  gn := mem[gPtr]
  mem[dst] := 1
  mem[dst + 1] := 1
  mem[dst + 2] := gn
  for i in 0 .. gn {
    mem[dst + 3 + i] := i
  }
  mem[dst + 3 + gn] := 0
  mem[dst + 3 + gn + 1] := 1
  mem[dst + 3 + gn + 2] := 0
  return gn + 6
}

def writeTrivialDecompSpec (w : ℕ) : Spec Graph where
  pre := fun G args => ⨆ (gPtr : ℕ) (dst : ℕ),
    ⌜args = [gPtr, dst] ∧ 6 < 2 ^ w ∧ gPtr + G.encode.length < 2 ^ w ∧ dst + G.n + 6 < 2 ^ w⌝ *
    Assn.list gPtr G.encode * Assn.block dst (G.n + 6) * $ (20 * G.n + 100 : ℤ)
  post := fun G args r => ⨆ (gPtr : ℕ) (dst : ℕ),
    ⌜args = [gPtr, dst] ∧ r = G.n + 6⌝ *
    Assn.list gPtr G.encode * Assn.list dst (1 :: (trivialDecomp G).encode)

theorem writeTrivialDecomp_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writeTrivialDecomp) :
    Meets w p f (writeTrivialDecompSpec w) := by
  sep_enter G with hw6 hgPtr hdst
  have hGenc : 1 ≤ G.encode.length := by rw [graph_encode_length]; wr_omega
  have hG0 : G.encode[0]'(by wr_omega) = G.n := rfl
  sep_step; rw [hG0] at hgn; subst hgn
  have hblk : Assn.block dst (G.n + 6) =
      Assn.block dst 3 * Assn.block (dst + 3) G.n * Assn.block (dst + 3 + G.n) 3 := by
    rw [show G.n + 6 = 3 + G.n + 3 by wr_omega, Assn.block_add, Assn.block_add, ← Nat.add_assoc]
  sep_apply hblk
  sep_apply (show Assn.block dst 3 = ⨆ a : List ℕ, ⌜a.length = 3⌝ * Assn.list dst a from rfl)
  obtain ⟨a0, a1, a2, rfl⟩ : ∃ a0 a1 a2, a = [a0, a1, a2] := by
    rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at h
    exact ⟨a0, a1, a2, rfl⟩
  sep_apply (show Assn.list dst [a0, a1, a2] = (dst ↦ a0) * (dst + 1 ↦ a1) * (dst + 2 ↦ a2) by
    simp [Assn.list_cons, mul_assoc])
  sep_apply (show Assn.block (dst + 3) G.n = ⨆ mid : List ℕ, ⌜mid.length = G.n⌝ * Assn.list (dst + 3) mid from rfl)
  sep_apply (show Assn.block (dst + 3 + G.n) 3 = ⨆ b : List ℕ, ⌜b.length = 3⌝ * Assn.list (dst + 3 + G.n) b from rfl)
  obtain ⟨b0, b1, b2, rfl⟩ : ∃ b0 b1 b2, b = [b0, b1, b2] := by
    rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩ <;> simp at h_2
    exact ⟨b0, b1, b2, rfl⟩
  sep_apply (show Assn.list (dst + 3 + G.n) [b0, b1, b2] =
      (dst + 3 + G.n ↦ b0) * (dst + 3 + G.n + 1 ↦ b1) * (dst + 3 + G.n + 2 ↦ b2) by
    simp [Assn.list_cons, mul_assoc])
  iterate 3 sep_step
  sep_for (fun i =>
    ⟨[gPtr, dst, G.n, i], i ≤ G.n, 10 * (G.n - i) + 50,
      [Assn.list gPtr G.encode, (dst ↦ 1), (dst + 1 ↦ 1), (dst + 2 ↦ G.n),
       Assn.list (dst + 3) (List.range i ++ mid.drop i),
       (dst + 3 + G.n ↦ b0), (dst + 3 + G.n + 1 ↦ b1), (dst + 3 + G.n + 2 ↦ b2)]⟩)
  · sep_run
    rw [List.range_succ]
    have hdrop : mid.drop i = mid[i]'(by wr_omega) :: mid.drop (i + 1) :=
      List.drop_eq_getElem_cons (by wr_omega)
    rw [hdrop, List.set_append_right _ _ (by simp), List.length_range, Nat.sub_self,
      List.set_cons_zero, List.append_assoc, List.singleton_append]
  · iterate 3 sep_step
    have hcomb : (dst ↦ 1) * (dst + 1 ↦ 1) * (dst + 2 ↦ G.n) *
        Assn.list (dst + 3) (List.range G.n ++ mid.drop G.n) *
        (dst + 3 + G.n ↦ 0) * (dst + 3 + G.n + 1 ↦ 1) * (dst + 3 + G.n + 2 ↦ 0) =
        Assn.list dst (1 :: (trivialDecomp G).encode) := by
      rw [trivialDecomp_tagged_encode, List.drop_eq_nil_of_le (by wr_omega), List.append_nil]
      simp [Assn.list_append, Assn.list_cons, mul_assoc]
    sep_apply hcomb
    sep_run

/-- Workspace size (in words) required by `smallMinorFallback`. -/
def smallMinorFallbackSpace (hs gs : ℕ) : ℕ :=
  2 + hasMinorSearchSpace hs gs + gs + 6

/-- Computable step time bound for `smallMinorFallback`. -/
def smallMinorFallbackTime (hs gs : ℕ) : ℕ :=
  hasMinorSearchTime hs gs + 25 * gs + 200

/-- Decide `H.HasMinor G`; on hit return `0 :: M.encode`, on miss emit the trivial one-bag
decomposition `1 :: (trivialDecomp G).encode`. Preserves 100% of its `Assn.block` workspace. -/
wram_def smallMinorFallback (hMinor wTriv : ℕ) (hPtr, gPtr, h) {
  r := hMinor(hPtr, gPtr, h + 2)
  if r == 0 {
    outLen := wTriv(gPtr, h + 2)
    mem[h] := h + 2
    mem[h + 1] := outLen
    return h + 2 + outLen
  } else {
    gn := mem[gPtr]
    out := h + 6 + gn + gn
    outLen := r - 1
    mem[h] := out
    mem[h + 1] := outLen
    return out + outLen
  }
}

def smallMinorFallbackSpec (w : ℕ) : Spec (Graph × Graph × ℕ) where
  pre := fun (H, G, β) args => ⨆ (hPtr : ℕ) (gPtr : ℕ) (h : ℕ),
    let sp := smallMinorFallbackSpace H.size G.size
    ⌜args = [hPtr, gPtr, h] ∧
      H.IsSimple ∧ G.IsSimple ∧ G.n ≤ β ∧ 6 < 2 ^ w ∧
      hPtr + H.encode.length < 2 ^ w ∧ gPtr + G.encode.length < 2 ^ w ∧
      h + sp + 1 < 2 ^ w⌝ *
    Assn.list hPtr H.encode * Assn.list gPtr G.encode * Assn.block h sp *
    $ (smallMinorFallbackTime H.size G.size : ℤ)
  post := fun (H, G, β) args v => ⨆ (hPtr : ℕ) (gPtr : ℕ) (h : ℕ) (p : ℕ) (out : List ℕ),
    let sp := smallMinorFallbackSpace H.size G.size
    ⌜args = [hPtr, gPtr, h] ∧ h + 2 ≤ p ∧ v = p + out.length ∧ v ≤ h + sp ∧
      IsDecompositionAnswer H G β out⌝ *
    Assn.list hPtr H.encode * Assn.list gPtr G.encode *
    (h ↦ p) * (h + 1 ↦ out.length) *
    Assn.block (h + 2) (p - (h + 2)) * Assn.list p out *
    Assn.block (p + out.length) (h + sp - (p + out.length))

theorem smallMinorFallback_meets {w : ℕ} {p : Program} {f hMinor wTriv : ℕ}
    (hp : p.procs[f]? = some (smallMinorFallback hMinor wTriv))
    (hm : Meets w p hMinor (hasMinorSearchSpec w))
    (ht : Meets w p wTriv (writeTrivialDecompSpec w)) :
    Meets w p f (smallMinorFallbackSpec w) := by
  sep_enter ⟨H, G, β⟩ with hH hG hβ hw6 hhPtr hgPtr hh
  unfold smallMinorFallbackTime
  let sp := smallMinorFallbackSpace H.size G.size
  have hsp_def : sp = 2 + hasMinorSearchSpace H.size G.size + (G.size + 6) := rfl
  sep_apply (show Assn.block h sp =
      Assn.block h 2 * Assn.block (h + 2) (hasMinorSearchSpace H.size G.size) *
      Assn.block (h + 2 + hasMinorSearchSpace H.size G.size) (G.size + 6) by
    rw [hsp_def, Assn.block_add, Assn.block_add, ← Nat.add_assoc])
  sep_apply (show Assn.block h 2 = ⨆ u : List ℕ, ⌜u.length = 2⌝ * Assn.list h u from rfl)
  obtain ⟨u0, u1, rfl⟩ : ∃ u0 u1, u = [u0, u1] := by
    rcases u with _ | ⟨u0, _ | ⟨u1, _ | _⟩⟩ <;> simp at h_1
    exact ⟨u0, u1, rfl⟩
  sep_apply (show Assn.list h [u0, u1] = (h ↦ u0) * (h + 1 ↦ u1) by
    simp [Assn.list_cons])
  sep_step from (H, G)
  have hws_le : ws.length ≤ minorWordBound H.size G.size := by assumption
  have hr_iff : r = 0 ↔ ¬ H.HasMinor G := by assumption
  have hr_hit : r ≠ 0 → r = ws.length + 1 ∧ IsDedupTaggedMinor H G ws := by assumption
  sep_step
  · -- `r = 0`: no `H`-minor → write trivial decomposition at `h + 2`.
    have hno : ¬ H.HasMinor G := hr_iff.mp hcond
    have hre : Assn.block (h + 2) (4 + 2 * G.n) * Assn.list (h + 2 + 4 + 2 * G.n) ws *
        Assn.block (h + 2 + 4 + 2 * G.n + ws.length)
          (hasMinorSearchSpace H.size G.size - (4 + 2 * G.n + ws.length)) ≤
        Assn.block (h + 2) (hasMinorSearchSpace H.size G.size) := by
      have hle : 4 + 2 * G.n + ws.length ≤ hasMinorSearchSpace H.size G.size := by
        unfold hasMinorSearchSpace minorWordBound Graph.size at *; wr_omega
      simpa only [Nat.add_assoc] using block_rejoin_search (h + 2) (4 + 2 * G.n)
        (hasMinorSearchSpace H.size G.size) ws hle
    sep_apply hre
    sep_apply (show Assn.block (h + 2) (hasMinorSearchSpace H.size G.size) *
        Assn.block (h + 2 + hasMinorSearchSpace H.size G.size) (G.size + 6) =
        Assn.block (h + 2) (G.n + 6) * Assn.block (h + 2 + (G.n + 6)) (sp - (2 + (G.n + 6))) by
      rw [← Assn.block_add, ← Assn.block_add]
      congr 1; unfold sp smallMinorFallbackSpace hasMinorSearchSpace Graph.size; wr_omega)
    have htriv_le : h + 2 + (G.n + 6) ≤ h + smallMinorFallbackSpace H.size G.size := by
      unfold smallMinorFallbackSpace hasMinorSearchSpace Graph.size; wr_omega
    have hgn_le_gsz : G.n ≤ G.size := Nat.le_add_right _ _
    sep_step from G
    iterate 2 sep_step
    have hans : IsDecompositionAnswer H G β (1 :: (trivialDecomp G).encode) :=
      trivialDecomp_valid hG hno hβ
    have hlen_triv : (1 :: (trivialDecomp G).encode).length = G.n + 6 :=
      trivialDecomp_tagged_encode_length G
    have hrem_eq : h + 2 + (G.n + 6) = h + 2 + (1 :: (trivialDecomp G).encode).length := by wr_omega
    have hrem_len : sp - (2 + (G.n + 6)) = h + sp - (h + 2 + (1 :: (trivialDecomp G).encode).length) := by
      unfold sp smallMinorFallbackSpace hasMinorSearchSpace Graph.size; wr_omega
    rw [hrem_eq, hrem_len, houtLen, ← hlen_triv]
    sep_run
    simp only [Nat.sub_self, Assn.block_zero, one_mul]
    sep_entail
  · -- `r ≠ 0`: found `ws = 0 :: M.encode` at `h + 6 + 2 * G.n`!
    obtain ⟨hr_len, M, hM, hws_eq⟩ := hr_hit hcond
    have hans : IsDecompositionAnswer H G β ws := Or.inl ⟨M, hM.1, hws_eq⟩
    have hGenc : 1 ≤ G.encode.length := by rw [graph_encode_length]; wr_omega
    have hG0 : G.encode[0]'(by wr_omega) = G.n := rfl
    have hbound_sp : h + 6 + G.n + G.n + ws.length ≤ h + smallMinorFallbackSpace H.size G.size := by
      unfold smallMinorFallbackSpace hasMinorSearchSpace minorWordBound Graph.size at *; wr_omega
    sep_step; rw [hG0] at hgn; subst hgn
    iterate 4 sep_step
    have hout_addr : h + 6 + G.n + G.n = h + 2 + (4 + 2 * G.n) := by wr_omega
    have hout_len : r - 1 = ws.length := by wr_omega
    have htail_merge : Assn.block (h + 2 + 4 + 2 * G.n + ws.length)
          (hasMinorSearchSpace H.size G.size - (4 + 2 * G.n + ws.length)) *
        Assn.block (h + 2 + hasMinorSearchSpace H.size G.size) (G.size + 6) =
        Assn.block (h + 2 + 4 + 2 * G.n + ws.length)
          (h + sp - (h + 2 + 4 + 2 * G.n + ws.length)) := by
      have hle : 4 + 2 * G.n + ws.length ≤ hasMinorSearchSpace H.size G.size := by
        unfold hasMinorSearchSpace minorWordBound Graph.size at *; wr_omega
      have ha : h + 2 + 4 + 2 * G.n + ws.length +
          (hasMinorSearchSpace H.size G.size - (4 + 2 * G.n + ws.length)) =
          h + 2 + hasMinorSearchSpace H.size G.size := by wr_omega
      rw [← ha, ← Assn.block_add]
      congr 1; unfold sp smallMinorFallbackSpace; wr_omega
    sep_apply htail_merge
    rw [hout_len]
    sep_run

/-! ## Bundled module `smallMinorMod` -/

/-- Module containing the exhaustive `H`-minor search, Wagner planarity test, and small-input
fallback. Assumes `arrayMod` (`"fill"`) and `smallMinorCheckMod` (`"sm:checkMinor"`) are linked
alongside it. -/
def smallMinorMod : Module String where
  procs := [
    ("sm:advanceDigit", fun _ => advanceDigitArray),
    ("sm:checkCand", fun idx => checkMinorCand (idx "sm:checkMinor")),
    ("sm:scanDepth", fun idx => scanDepthCandidates (idx "sm:checkCand") (idx "sm:advanceDigit")),
    ("sm:scanFirst", fun idx => scanFirstAnswer (idx "fill") (idx "sm:scanDepth")),
    ("sm:hasMinor", fun idx => hasMinorSearch (idx "sm:scanFirst")),
    ("sm:writeK5", fun _ => writeK5),
    ("sm:writeK33", fun _ => writeK33),
    ("sm:planarTest", fun idx => smallPlanarTest
      (idx "sm:writeK5") (idx "sm:writeK33") (idx "sm:hasMinor")),
    ("sm:writeTriv", fun _ => writeTrivialDecomp),
    ("sm:fallback", fun idx => smallMinorFallback (idx "sm:hasMinor") (idx "sm:writeTriv"))
  ]

theorem smallMinorMod_noRand : smallMinorMod.NoRand := by
  intro ⟨n, b⟩ hb idx
  simp only [smallMinorMod, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with h | h | h | h | h | h | h | h | h | h <;>
    injection h with _ hb' <;> subst hb' <;>
    simp [Stmt.NoRand, forRange, forUp, advanceDigitArray, checkMinorCand, scanDepthCandidates,
      scanFirstAnswer, hasMinorSearch, writeK5, writeK33, smallPlanarTest, writeTrivialDecomp,
      smallMinorFallback]

theorem smallMinorMod_placed_meets {w : ℕ} {P : Program} {idx : String → ℕ}
    (hpl : smallMinorMod.Placed P idx)
    (hchk_mod : smallMinorCheckMod.Placed P idx)
    (harr : arrayMod.Placed P idx) :
    Meets w P (idx "sm:planarTest") (smallPlanarTestSpec w) ∧
    Meets w P (idx "sm:fallback") (smallMinorFallbackSpec w) := by
  have hfill : P.procs[idx "fill"]? = some WordRAM.Std.fill :=
    arrayMod_get harr (by first | mem_step | simp [arrayMod])
  have hchk : Meets w P (idx "sm:checkMinor") (checkTaggedMinorSpec w) :=
    smallMinorCheckMod_placed_meets hchk_mod harr
  have hadv : Meets w P (idx "sm:advanceDigit") (advanceDigitArraySpec w) :=
    advanceDigitArray_meets (hpl "sm:advanceDigit" (fun _ => advanceDigitArray) (by first | mem_step | simp [smallMinorMod]))
  have hcand : Meets w P (idx "sm:checkCand") (depthCandidateSpec w (minorCandFrame (w := w))
      (fun d ws => IsDedupTaggedMinor d.H d.G ws)
      (fun d _ => checkMinorCandCost d.H.size d.G.size)) :=
    checkMinorCand_meets (hpl "sm:checkCand" (fun i => checkMinorCand (i "sm:checkMinor"))
      (by first | mem_step | simp [smallMinorMod])) hchk
  have hdepth : Meets w P (idx "sm:scanDepth") (scanFirstCandidateSpec w (minorCandFrame (w := w))
      (fun d ws => IsDedupTaggedMinor d.H d.G ws)
      (fun d _ => checkMinorCandCost d.H.size d.G.size)) :=
    scanFirstCandidate_meets (hpl "sm:scanDepth"
      (fun i => scanDepthCandidates (i "sm:checkCand") (i "sm:advanceDigit"))
      (by first | mem_step | simp [smallMinorMod])) hcand hadv
  have hfirst : Meets w P (idx "sm:scanFirst") (scanFirstAnswerSpec w (minorCandFrame (w := w))
      (fun d ws => IsDedupTaggedMinor d.H d.G ws)
      (fun d => checkMinorCandCost d.H.size d.G.size)) :=
    scanFirstAnswer_meets (hpl "sm:scanFirst"
      (fun i => scanFirstAnswer (i "fill") (i "sm:scanDepth"))
      (by first | mem_step | simp [smallMinorMod])) hfill hdepth
  have hminor : Meets w P (idx "sm:hasMinor") (hasMinorSearchSpec w) :=
    hasMinorSearch_meets (hpl "sm:hasMinor" (fun i => hasMinorSearch (i "sm:scanFirst"))
      (by first | mem_step | simp [smallMinorMod])) hfirst
  have hk5 : Meets w P (idx "sm:writeK5") (writeK5Spec w) :=
    writeK5_meets (hpl "sm:writeK5" (fun _ => writeK5) (by first | mem_step | simp [smallMinorMod]))
  have hk33 : Meets w P (idx "sm:writeK33") (writeK33Spec w) :=
    writeK33_meets (hpl "sm:writeK33" (fun _ => writeK33) (by first | mem_step | simp [smallMinorMod]))
  have htriv : Meets w P (idx "sm:writeTriv") (writeTrivialDecompSpec w) :=
    writeTrivialDecomp_meets (hpl "sm:writeTriv" (fun _ => writeTrivialDecomp)
      (by first | mem_step | simp [smallMinorMod]))
  exact ⟨
    smallPlanarTest_meets (hpl "sm:planarTest"
      (fun i => smallPlanarTest (i "sm:writeK5") (i "sm:writeK33") (i "sm:hasMinor"))
      (by first | mem_step | simp [smallMinorMod])) hk5 hk33 hminor,
    smallMinorFallback_meets (hpl "sm:fallback"
      (fun i => smallMinorFallback (i "sm:hasMinor") (i "sm:writeTriv"))
      (by first | mem_step | simp [smallMinorMod])) hminor htriv
  ⟩

end MinorDecomp

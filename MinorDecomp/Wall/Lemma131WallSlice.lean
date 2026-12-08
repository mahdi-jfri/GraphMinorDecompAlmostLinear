module

public import MinorDecomp.Wall.Lemma131Math
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Top-left subwall CSR and branch-table slicing for Lemma 13.1

Implements and verifies two parameter-independent Word-RAM procedures used in the first step of
**Lemma 13.1** (`lem:wall-state`, Section 13) to pass from the input `H × H`
wall `W` to its top-left `Q × Q` subwall `W₀ = W.properSubwallAt hQodd hQ3 hQH`:

1. `sliceWallBt`: copies the top-left `Q × 2Q` subtable of `wallBranchTable W` (`H × 2H`) row by
   row via `copySlice` and zeros the two odd-height corners `(0, 2Q - 1)` and `(Q - 1, 0)`.
2. `sliceGridCsr`: slices any row-major CSR grid `(srcO, srcB)` of `rows × srcCols` lists to a
   `rows × dstCols` CSR grid `(dstO, dstB)` via `copySlice`, optionally clearing `(0, dstCols - 1)`
   and `(rows - 1, 0)`. Calling `sliceGridCsr` with `(Q, 2H-1, 2Q-1, 1, 1)` slices `wallHorizVerts`
   and `wallHorizEdges`; calling it with `(Q-1, 2H, 2Q, 0, 0)` slices `wallVertVerts` and
   `wallVertEdges`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Wall

private lemma set_take_append_drop {A D : List ℕ} {k v : ℕ}
    (hkA : k < A.length) (hkD : k < D.length) (hAk : A[k]'hkA = v) :
    (A.take k ++ D.drop k).set k v = A.take (k + 1) ++ D.drop (k + 1) := by
  have h1 : (A.take k).length = k := by simp; wr_omega
  rw [List.set_append, if_neg (by wr_omega), h1, Nat.sub_self, List.take_succ_eq_append_getElem hkA,
    hAk, List.append_assoc, List.singleton_append]
  congr 1
  rcases hdrop : D.drop k with _ | ⟨x, xs⟩
  · have := congrArg List.length hdrop; simp at this; wr_omega
  · have htl : xs = D.drop (k + 1) := by
      have := List.drop_eq_getElem_cons hkD
      rw [hdrop] at this; exact (List.cons.inj this).2
    simp [htl]

/-! ## 1. Branch-table slicer (`sliceWallBt`) -/

/-- Pure specification of `sliceWallBt`: top-left `Q × 2Q` slice of `src` (`H × 2H`), zeroing
the two odd-height wall corners `(0, 2Q - 1)` and `(Q - 1, 0)`. -/
def sliceBtList (src : List ℕ) (H Q : ℕ) : List ℕ :=
  (List.range (Q * (2 * Q))).map fun idx =>
    let r := idx / (2 * Q)
    let c := idx % (2 * Q)
    if (r = 0 ∧ c + 1 = 2 * Q) ∨ (r + 1 = Q ∧ c = 0) then 0
    else src.getD (r * (2 * H) + c) 0

/-- Raw top-left `k × 2Q` rows copied from `src` (`H × 2H`) before zeroing the two corners. -/
def sliceBtRaw (src : List ℕ) (H Q k : ℕ) : List ℕ :=
  (List.range k).flatMap fun r => (src.drop (r * (2 * H))).take (2 * Q)

lemma sliceBtRaw_length {src : List ℕ} {H Q k : ℕ} (hQH : Q ≤ H) (hk : k ≤ Q)
    (hsrcl : src.length = H * (2 * H)) :
    (sliceBtRaw src H Q k).length = k * (2 * Q) := by
  induction k with
  | zero => simp [sliceBtRaw]
  | succ k ih =>
    have hstep : sliceBtRaw src H Q (k + 1) =
        sliceBtRaw src H Q k ++ (src.drop (k * (2 * H))).take (2 * Q) := by
      simp [sliceBtRaw, List.range_succ, List.flatMap_append]
    rw [hstep, List.length_append, ih (by wr_omega)]
    have hle : k * (2 * H) + 2 * Q ≤ src.length := by
      rw [hsrcl]
      have h1 : (k + 1) * (2 * H) ≤ H * (2 * H) := Nat.mul_le_mul_right _ (by wr_omega)
      have h2 : (k + 1) * (2 * H) = k * (2 * H) + 2 * H := by ring
      wr_omega
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by wr_omega)]
    ring

lemma sliceBtRaw_getElem {src : List ℕ} {H Q k idx : ℕ} (hQ1 : 1 ≤ Q) (hQH : Q ≤ H) (hk : k ≤ Q)
    (hsrcl : src.length = H * (2 * H)) (hidx : idx < (sliceBtRaw src H Q k).length) :
    (sliceBtRaw src H Q k)[idx]'hidx = src.getD ((idx / (2 * Q)) * (2 * H) + idx % (2 * Q)) 0 := by
  induction k generalizing idx with
  | zero => simp [sliceBtRaw] at hidx
  | succ k ih =>
    have h2Q : 0 < 2 * Q := by wr_omega
    have htot := sliceBtRaw_length hQH hk hsrcl
    have hlt : idx < (k + 1) * (2 * Q) := htot ▸ hidx
    have hprev := sliceBtRaw_length hQH (by wr_omega : k ≤ Q) hsrcl
    have hstep : sliceBtRaw src H Q (k + 1) =
        sliceBtRaw src H Q k ++ (src.drop (k * (2 * H))).take (2 * Q) := by
      simp [sliceBtRaw, List.range_succ, List.flatMap_append]
    by_cases h : idx < k * (2 * Q)
    · have h1 : idx < (sliceBtRaw src H Q k).length := by wr_omega
      have hget : (sliceBtRaw src H Q (k + 1))[idx]'hidx = (sliceBtRaw src H Q k)[idx]'h1 := by
        simp only [hstep, List.getElem_append_left h1]
      rw [hget]
      exact ih (by wr_omega) h1
    · have hge : (sliceBtRaw src H Q k).length ≤ idx := by wr_omega
      have hk1 : (k + 1) * (2 * Q) = k * (2 * Q) + 2 * Q := by ring
      have hsub_lt : idx - k * (2 * Q) < 2 * Q := by wr_omega
      have hdecomp : idx = (idx - k * (2 * Q)) + (2 * Q) * k := by
        have : k * (2 * Q) = (2 * Q) * k := Nat.mul_comm _ _
        wr_omega
      have hdiv : idx / (2 * Q) = k := by
        calc idx / (2 * Q)
            = ((idx - k * (2 * Q)) + (2 * Q) * k) / (2 * Q) := by congr 1
          _ = (idx - k * (2 * Q)) / (2 * Q) + k := Nat.add_mul_div_left _ _ h2Q
          _ = 0 + k := by rw [Nat.div_eq_of_lt hsub_lt]
          _ = k := Nat.zero_add k
      have hmod : idx % (2 * Q) = idx - k * (2 * Q) := by
        calc idx % (2 * Q)
            = ((idx - k * (2 * Q)) + (2 * Q) * k) % (2 * Q) := by congr 1
          _ = (idx - k * (2 * Q)) % (2 * Q) := Nat.add_mul_mod_self_left _ _ _
          _ = idx - k * (2 * Q) := Nat.mod_eq_of_lt hsub_lt
      have hrem_len : ((src.drop (k * (2 * H))).take (2 * Q)).length = 2 * Q := by
        rw [List.length_take, List.length_drop, hsrcl, Nat.min_eq_left]
        have h1 : (k + 1) * (2 * H) ≤ H * (2 * H) := Nat.mul_le_mul_right _ (by wr_omega)
        have h2 : (k + 1) * (2 * H) = k * (2 * H) + 2 * H := by ring
        wr_omega
      have hget : (sliceBtRaw src H Q (k + 1))[idx]'hidx =
          ((src.drop (k * (2 * H))).take (2 * Q))[idx - (sliceBtRaw src H Q k).length]'(by wr_omega) := by
        simp only [hstep, List.getElem_append_right hge]
      rw [hget, List.getElem_take, List.getElem_drop, hdiv, hmod]
      have hsrc_lt : k * (2 * H) + (idx - k * (2 * Q)) < src.length := by
        rw [hsrcl]
        have h1 : (k + 1) * (2 * H) ≤ H * (2 * H) := Nat.mul_le_mul_right _ (by wr_omega)
        have h2 : (k + 1) * (2 * H) = k * (2 * H) + 2 * H := by ring
        wr_omega
      have hidx_eq : k * (2 * H) + (idx - (sliceBtRaw src H Q k).length) =
          k * (2 * H) + (idx - k * (2 * Q)) := by rw [hprev]
      rw [← List.getD_eq_getElem src 0 (by rw [hidx_eq]; exact hsrc_lt), hidx_eq]

lemma sliceBtRaw_set_corners {src : List ℕ} {H Q : ℕ} (hQ2 : 2 ≤ Q) (hQH : Q ≤ H)
    (hsrcl : src.length = H * (2 * H)) :
    ((sliceBtRaw src H Q Q).set (2 * Q - 1) 0).set ((Q - 1) * (2 * Q)) 0 =
      sliceBtList src H Q := by
  have hlen := sliceBtRaw_length hQH le_rfl hsrcl
  have h2Q_le : 2 * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ hQ2
  have hc1_lt : 2 * Q - 1 < Q * (2 * Q) := by wr_omega
  have hc2_eq : (Q - 1) * (2 * Q) + 2 * Q = Q * (2 * Q) := by
    rw [← Nat.succ_mul]; congr 1; wr_omega
  have hc2_lt : (Q - 1) * (2 * Q) < Q * (2 * Q) := by wr_omega
  have h2Q : 0 < 2 * Q := by wr_omega
  apply List.ext_getElem
  · simp [sliceBtList, hlen]
  · intro idx h1 h2
    have hidx : idx < Q * (2 * Q) := by simpa [sliceBtList] using h2
    simp only [sliceBtList, List.getElem_map, List.getElem_range]
    by_cases h2eq : idx = (Q - 1) * (2 * Q)
    · subst h2eq
      rw [List.getElem_set_self (by simp [hlen, hc2_lt])]
      have hdiv : ((Q - 1) * (2 * Q)) / (2 * Q) = Q - 1 := Nat.mul_div_cancel _ h2Q
      have hmod : ((Q - 1) * (2 * Q)) % (2 * Q) = 0 := Nat.mul_mod_left _ _
      rw [hdiv, hmod, if_pos (Or.inr ⟨by wr_omega, rfl⟩)]
    · rw [List.getElem_set_ne (Ne.symm h2eq)]
      by_cases h1eq : idx = 2 * Q - 1
      · subst h1eq
        rw [List.getElem_set_self (by simp [hlen, hc1_lt])]
        have hdiv : (2 * Q - 1) / (2 * Q) = 0 := Nat.div_eq_of_lt (by wr_omega)
        have hmod : (2 * Q - 1) % (2 * Q) = 2 * Q - 1 := Nat.mod_eq_of_lt (by wr_omega)
        rw [hdiv, hmod, if_pos (Or.inl ⟨rfl, by wr_omega⟩)]
      · rw [List.getElem_set_ne (Ne.symm h1eq)]
        rw [sliceBtRaw_getElem (by wr_omega) hQH le_rfl hsrcl (by wr_omega)]
        have hnot : ¬ ((idx / (2 * Q) = 0 ∧ idx % (2 * Q) + 1 = 2 * Q) ∨
            (idx / (2 * Q) + 1 = Q ∧ idx % (2 * Q) = 0)) := by
          rintro (⟨hr, hc⟩ | ⟨hr, hc⟩)
          · have hda := Nat.div_add_mod idx (2 * Q)
            rw [hr] at hda; wr_omega
          · have hda := Nat.div_add_mod idx (2 * Q)
            have hr' : idx / (2 * Q) = Q - 1 := by wr_omega
            rw [hr', hc, Nat.mul_comm] at hda; wr_omega
        rw [if_neg hnot]

lemma sliceBtList_eq_wallBranchTable {G : Graph} {H Q : ℕ}
    (hQodd : Odd Q) (hQ3 : 3 ≤ Q) (hQH : Q ≤ H) (W : Wall G H H) :
    sliceBtList (wallBranchTable W) H Q = wallBranchTable (W.properSubwallAt hQodd hQ3 hQH) := by
  let W₀ := W.properSubwallAt hQodd hQ3 hQH
  have hbt := properSubwallAt_wallBranchTable hQodd hQ3 hQH W
  apply List.ext_getElem
  · simp [sliceBtList, wallBranchTable_length]
  · intro idx h1 h2
    have hidx : idx < Q * (2 * Q) := by simpa [sliceBtList] using h1
    have hpos : 0 < 2 * Q := by wr_omega
    let r := idx / (2 * Q)
    let c := idx % (2 * Q)
    have hr : r < Q := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hc : c < 2 * Q := Nat.mod_lt idx hpos
    have hrc : r * (2 * Q) + c = idx := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod idx (2 * Q)
    have h0 := hbt r hr c hc
    rw [hrc, List.getD_eq_getElem _ _ h2] at h0
    rw [h0]
    simp only [sliceBtList, List.getElem_map, List.getElem_range]
    change (if (r = 0 ∧ c + 1 = 2 * Q) ∨ (r + 1 = Q ∧ c = 0) then 0 else _) = _
    have hcond : ((r = 0 ∧ c + 1 = 2 * Q) ∨ (r + 1 = Q ∧ c = 0)) ↔
        ((r = 0 ∧ c = 2 * Q - 1) ∨ (r = Q - 1 ∧ c = 0)) := by wr_omega
    by_cases h : (r = 0 ∧ c + 1 = 2 * Q) ∨ (r + 1 = Q ∧ c = 0)
    · rw [if_pos h, if_pos (hcond.mp h)]
    · rw [if_neg h, if_neg (mt hcond.mpr h)]

/-- Word-RAM procedure `sliceWallBt`: copies the top-left `Q × 2Q` rows of `src` (`H × 2H`) into
`dst` via `copyP` (`copySlice`), then zeros the two odd-height corners `(0, 2Q - 1)` and `(Q - 1, 0)`. -/
wram_def sliceWallBt (copyP : ℕ) (src, dst, H, Q) {
  srcW := H + H
  dstW := Q + Q
  sBase := 0
  dBase := 0
  for r in 0 .. Q {
    tmp := copyP(src, sBase, dst, dBase, dstW)
    sBase := sBase + srcW
    dBase := dBase + dstW
  }
  mem[dst + dstW - 1] := 0
  mem[dst + (Q - 1) * dstW] := 0
  return dBase
}

/-- Specification of `sliceWallBt`. -/
def sliceWallBtSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (src, H, Q) args =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, pDst, H, Q] ∧
        2 ≤ Q ∧ Q ≤ H ∧ src.length = H * (2 * H) ∧
        pSrc + H * (2 * H) < 2 ^ w ∧
        pDst + Q * (2 * Q) < 2 ^ w ∧
        H * (2 * H) + 2 * H < 2 ^ w⌝ *
      Assn.list pSrc src * Assn.free pDst (Q * (2 * Q))
  post := fun (src, H, Q) args ret =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, pDst, H, Q] ∧ ret = Q * (2 * Q)⌝ *
      Assn.list pSrc src * Assn.list pDst (sliceBtList src H Q)

/-- Explicit linear step bound for `sliceWallBt`. -/
def sliceWallBtCost (Q : ℕ) : ℕ := 21 * (2 * Q) * Q + 50 * Q + 80

theorem sliceWallBt_meets {w : ℕ} {p : Program} {f copyP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (sliceWallBt copyP))
    (hcopy : Meets w p copyP ((WordRAM.Std.copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((sliceWallBtSpec w).withCost fun x _ => sliceWallBtCost x.2.2) := by
  sep_enter ⟨src, H, Q⟩ with hQ2 hQH hsrcl hpSrc hpDst hHfit
  dsimp only [sliceWallBtCost]
  let D := List.replicate (Q * (2 * Q)) 0
  have hDlen : D.length = Q * (2 * Q) := List.length_replicate
  have h2Q : Q + Q = 2 * Q := by wr_omega
  have h2H : H + H = 2 * H := by wr_omega
  have h2H_lt : 2 * H < 2 ^ w := by
    have : 2 * (2 * H) ≤ H * (2 * H) := Nat.mul_le_mul_right _ (by wr_omega)
    wr_omega
  have h2Q_lt : 2 * Q < 2 ^ w := by wr_omega
  have hfree0 : Assn.free pDst (Q * (2 * Q)) = Assn.list pDst (sliceBtRaw src H Q 0 ++ D.drop (0 * (2 * Q))) := by
    simp [Assn.free, sliceBtRaw, D]
  sep_apply hfree0
  sep_step; sep_step; sep_step; sep_step
  sep_for fun r =>
    ⟨[pSrc, pDst, H, Q, 2 * H, 2 * Q, r * (2 * H), r * (2 * Q), r, 0],
     r ≤ Q,
     21 * (2 * Q) * (Q - r) + 35 * (Q - r) + 30,
     [Assn.list pSrc src, Assn.list pDst (sliceBtRaw src H Q r ++ D.drop (r * (2 * Q)))]⟩
  · -- Loop body: r < Q
    have hraw_len := sliceBtRaw_length (src := src) hQH (by wr_omega : r ≤ Q) hsrcl
    have hrQ_le : r * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
    have hcur_len : (sliceBtRaw src H Q r ++ D.drop (r * (2 * Q))).length = Q * (2 * Q) := by
      rw [List.length_append, hraw_len, List.length_drop, hDlen]; wr_omega
    have hs_le : r * (2 * H) + 2 * Q ≤ src.length := by
      rw [hsrcl]
      have h1 : (r + 1) * (2 * H) ≤ H * (2 * H) := Nat.mul_le_mul_right _ (by wr_omega)
      have h2 : (r + 1) * (2 * H) = r * (2 * H) + 2 * H := by ring
      wr_omega
    have hd_le : r * (2 * Q) + 2 * Q ≤ Q * (2 * Q) := by
      have h1 : (r + 1) * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
      have h2 : (r + 1) * (2 * Q) = r * (2 * Q) + 2 * Q := by ring
      wr_omega
    have hs_next_lt : r * (2 * H) + 2 * H < 2 ^ w := by
      have h1 : (r + 1) * (2 * H) ≤ H * (2 * H) := Nat.mul_le_mul_right _ (by wr_omega)
      have h2 : (r + 1) * (2 * H) = r * (2 * H) + 2 * H := by ring
      wr_omega
    have hd_next_lt : r * (2 * Q) + 2 * Q < 2 ^ w := by wr_omega
    have hstep_list : (sliceBtRaw src H Q r ++ D.drop (r * (2 * Q))).take (r * (2 * Q)) ++
        (((src.drop (r * (2 * H))).take (2 * Q)) ++
         (sliceBtRaw src H Q r ++ D.drop (r * (2 * Q))).drop (r * (2 * Q) + 2 * Q)) =
        sliceBtRaw src H Q (r + 1) ++ D.drop ((r + 1) * (2 * Q)) := by
      have hnil : (sliceBtRaw src H Q r).drop (r * (2 * Q) + 2 * Q) = [] :=
        List.drop_eq_nil_of_le (by rw [hraw_len]; wr_omega)
      rw [List.take_left' hraw_len, List.drop_append, hnil,
          List.nil_append, hraw_len, Nat.add_sub_cancel_left, List.drop_drop, ← List.append_assoc]
      congr 1
      · simp [sliceBtRaw, List.range_succ, List.flatMap_append]
      · congr 1; ring
    sep_step -- tmp := copyP(src, sBase, dst, dBase, dstW)
    rw [hstep_list]
    sep_run
    · subst hsBase; ring
  · -- Post-loop: zero the two corners
    have hrawQ_len := sliceBtRaw_length (src := src) hQH le_rfl hsrcl
    have hdropQ : D.drop (Q * (2 * Q)) = [] := List.drop_of_length_le (by wr_omega)
    rw [hdropQ, List.append_nil]
    have h2Q_le : 2 * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ hQ2
    have hc2_eq : (Q - 1) * (2 * Q) + 2 * Q = Q * (2 * Q) := by
      rw [← Nat.succ_mul]; congr 1; wr_omega
    have h1lt : 2 * Q - 1 < (sliceBtRaw src H Q Q).length := by wr_omega
    have h2lt : (Q - 1) * (2 * Q) < (sliceBtRaw src H Q Q).length := by wr_omega
    have hc1_addr : pDst + 2 * Q - 1 = pDst + (2 * Q - 1) := by wr_omega
    sep_step -- mem[dst + dstW - 1] := 0
    sep_step -- mem[dst + (Q - 1) * dstW] := 0
    rw [sliceBtRaw_set_corners hQ2 hQH hsrcl]
    sep_run

/-! ## 2. Generic CSR row-grid slicer (`sliceGridCsr`) -/

/-- Pure specification of `sliceGridCsr`: row-major `rows × dstCols` list function obtained from
a `rows × srcCols` list function `gSrc`, optionally emptying `(0, dstCols - 1)` and `(rows - 1, 0)`. -/
def sliceGridFn (gSrc : ℕ → List ℕ) (rows srcCols dstCols skipTR skipBL : ℕ) (idx : ℕ) : List ℕ :=
  if dstCols = 0 then []
  else
    let r := idx / dstCols
    let c := idx % dstCols
    if (skipTR = 1 ∧ r = 0 ∧ c + 1 = dstCols) ∨ (skipBL = 1 ∧ r + 1 = rows ∧ c = 0) then []
    else gSrc (r * srcCols + c)

lemma sliceGridFn_horizVerts {G : Graph} {H Q : ℕ}
    (hQodd : Odd Q) (hQ3 : 3 ≤ Q) (hQH : Q ≤ H) (W : Wall G H H) :
    ∀ idx < Q * (2 * Q - 1),
      sliceGridFn (wallHorizVerts W) Q (2 * H - 1) (2 * Q - 1) 1 1 idx =
        wallHorizVerts (W.properSubwallAt hQodd hQ3 hQH) idx := by
  intro idx hidx
  have hdw : 0 < 2 * Q - 1 := by wr_omega
  let r := idx / (2 * Q - 1)
  let c := idx % (2 * Q - 1)
  have hr : r < Q := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hc : c < 2 * Q - 1 := Nat.mod_lt idx hdw
  have hrc : r * (2 * Q - 1) + c = idx := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod idx (2 * Q - 1)
  have h := properSubwallAt_wallHorizVerts hQodd hQ3 hQH W r hr c hc
  rw [hrc] at h
  rw [h]
  unfold sliceGridFn
  simp only [show 2 * Q - 1 ≠ 0 by wr_omega, ↓reduceIte, true_and]
  change (if (r = 0 ∧ c + 1 = 2 * Q - 1) ∨ (r + 1 = Q ∧ c = 0) then [] else _) = _
  have hiff : ((r = 0 ∧ c + 1 = 2 * Q - 1) ∨ (r + 1 = Q ∧ c = 0)) ↔
      ((r = 0 ∧ c = 2 * Q - 2) ∨ (r = Q - 1 ∧ c = 0)) := by wr_omega
  by_cases hcor : (r = 0 ∧ c + 1 = 2 * Q - 1) ∨ (r + 1 = Q ∧ c = 0)
  · rw [if_pos hcor, if_pos (hiff.mp hcor)]
  · rw [if_neg hcor, if_neg (mt hiff.mpr hcor)]

lemma sliceGridFn_horizEdges {G : Graph} {H Q : ℕ}
    (hQodd : Odd Q) (hQ3 : 3 ≤ Q) (hQH : Q ≤ H) (W : Wall G H H) :
    ∀ idx < Q * (2 * Q - 1),
      sliceGridFn (wallHorizEdges W) Q (2 * H - 1) (2 * Q - 1) 1 1 idx =
        wallHorizEdges (W.properSubwallAt hQodd hQ3 hQH) idx := by
  intro idx hidx
  have hdw : 0 < 2 * Q - 1 := by wr_omega
  let r := idx / (2 * Q - 1)
  let c := idx % (2 * Q - 1)
  have hr : r < Q := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hc : c < 2 * Q - 1 := Nat.mod_lt idx hdw
  have hrc : r * (2 * Q - 1) + c = idx := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod idx (2 * Q - 1)
  have h := properSubwallAt_wallHorizEdges hQodd hQ3 hQH W r hr c hc
  rw [hrc] at h
  rw [h]
  unfold sliceGridFn
  simp only [show 2 * Q - 1 ≠ 0 by wr_omega, ↓reduceIte, true_and]
  change (if (r = 0 ∧ c + 1 = 2 * Q - 1) ∨ (r + 1 = Q ∧ c = 0) then [] else _) = _
  have hiff : ((r = 0 ∧ c + 1 = 2 * Q - 1) ∨ (r + 1 = Q ∧ c = 0)) ↔
      ((r = 0 ∧ c = 2 * Q - 2) ∨ (r = Q - 1 ∧ c = 0)) := by wr_omega
  by_cases hcor : (r = 0 ∧ c + 1 = 2 * Q - 1) ∨ (r + 1 = Q ∧ c = 0)
  · rw [if_pos hcor, if_pos (hiff.mp hcor)]
  · rw [if_neg hcor, if_neg (mt hiff.mpr hcor)]

lemma sliceGridFn_vertVerts {G : Graph} {H Q : ℕ}
    (hQodd : Odd Q) (hQ3 : 3 ≤ Q) (hQH : Q ≤ H) (W : Wall G H H) :
    ∀ idx < (Q - 1) * (2 * Q),
      sliceGridFn (wallVertVerts W) (Q - 1) (2 * H) (2 * Q) 0 0 idx =
        wallVertVerts (W.properSubwallAt hQodd hQ3 hQH) idx := by
  intro idx hidx
  have hdw : 0 < 2 * Q := by wr_omega
  let r := idx / (2 * Q)
  let c := idx % (2 * Q)
  have hr : r < Q - 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hc : c < 2 * Q := Nat.mod_lt idx hdw
  have hrc : r * (2 * Q) + c = idx := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod idx (2 * Q)
  have h := properSubwallAt_wallVertVerts hQodd hQ3 hQH W r hr c hc
  rw [hrc] at h
  rw [h]
  unfold sliceGridFn
  simp [r, c, show 2 * Q ≠ 0 by wr_omega]

lemma sliceGridFn_vertEdges {G : Graph} {H Q : ℕ}
    (hQodd : Odd Q) (hQ3 : 3 ≤ Q) (hQH : Q ≤ H) (W : Wall G H H) :
    ∀ idx < (Q - 1) * (2 * Q),
      sliceGridFn (wallVertEdges W) (Q - 1) (2 * H) (2 * Q) 0 0 idx =
        wallVertEdges (W.properSubwallAt hQodd hQ3 hQH) idx := by
  intro idx hidx
  have hdw : 0 < 2 * Q := by wr_omega
  let r := idx / (2 * Q)
  let c := idx % (2 * Q)
  have hr : r < Q - 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hc : c < 2 * Q := Nat.mod_lt idx hdw
  have hrc : r * (2 * Q) + c = idx := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod idx (2 * Q)
  have h := properSubwallAt_wallVertEdges hQodd hQ3 hQH W r hr c hc
  rw [hrc] at h
  rw [h]
  unfold sliceGridFn
  simp [r, c, show 2 * Q ≠ 0 by wr_omega]

lemma adj_congr {o b n : ℕ} {f g : ℕ → List ℕ} (h : ∀ i < n, f i = g i) :
    Assn.adj o b n f = Assn.adj o b n g := by
  have hst : ∀ u ≤ n, start f u = start g u := by
    intro u hu
    unfold start
    congr 1
    apply List.map_congr_left
    intro z hz
    rw [List.mem_range] at hz
    rw [h z (by wr_omega)]
  have hoff : offsets n f = offsets n g := by
    unfold offsets
    apply List.map_congr_left
    intro z hz
    rw [List.mem_range] at hz
    exact hst z (by wr_omega)
  have htar : ∀ u ≤ n, targets u f = targets u g := by
    intro u hu
    induction u with
    | zero => rfl
    | succ u ih =>
      rw [targets_succ, targets_succ, ih (by wr_omega), h u (by wr_omega)]
  simp only [Assn.adj, hoff, htar n le_rfl]

private lemma div_mod_step {idx W : ℕ} (hW : 0 < W) :
    (if idx % W + 1 = W then 0 else idx % W + 1) = (idx + 1) % W ∧
    (if idx % W + 1 = W then idx / W + 1 else idx / W) = (idx + 1) / W := by
  have hmod := Nat.mod_lt idx hW
  have hda := Nat.div_add_mod idx W
  by_cases h : idx % W + 1 = W
  · rw [if_pos h, if_pos h]
    have heq : idx + 1 = W * (idx / W + 1) := by wr_nlinarith
    rw [heq, Nat.mul_mod_right, Nat.mul_div_right _ hW]; exact ⟨rfl, rfl⟩
  · rw [if_neg h, if_neg h]
    have hlt : idx % W + 1 < W := by wr_omega
    have heq : idx + 1 = (idx % W + 1) + W * (idx / W) := by wr_omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
      Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hlt, Nat.zero_add]
    exact ⟨rfl, rfl⟩

private lemma targets_drop_take {srcN u : ℕ} {gSrc : ℕ → List ℕ} (hu : u < srcN) :
    ((targets srcN gSrc).drop (start gSrc u)).take (gSrc u).length = gSrc u := by
  apply List.ext_getElem
  · have hlen := length_targets srcN gSrc
    have hmo := start_mono gSrc (show u + 1 ≤ srcN by wr_omega)
    rw [start_succ] at hmo
    simp [hlen]; wr_omega
  · intro r h1 h2
    have hlt : start gSrc u + r < (targets srcN gSrc).length := by
      rw [length_targets]
      have hmo := start_mono gSrc (show u + 1 ≤ srcN by wr_omega)
      rw [start_succ] at hmo; wr_omega
    simp only [List.getElem_take, List.getElem_drop]
    have hgd := targets_getD (n := srcN) (G := gSrc) hu h2
    rwa [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ h2] at hgd

private lemma land_lor_bool (a b c d e f : Prop) [Decidable a] [Decidable b] [Decidable c]
    [Decidable d] [Decidable e] [Decidable f] :
    (((if a then 1 else 0) &&& ((if b then 1 else 0) &&& (if c then 1 else 0))) |||
     ((if d then 1 else 0) &&& ((if e then 1 else 0) &&& (if f then 1 else 0)))) =
    if (a ∧ b ∧ c) ∨ (d ∧ e ∧ f) then 1 else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;>
    by_cases hd : d <;> by_cases he : e <;> by_cases hf : f <;>
    simp [ha, hb, hc, hd, he, hf]

/-- Word-RAM procedure `sliceGridCsr`: slices a `rows × srcCols` CSR grid `(srcO, srcB)` into a
`rows × dstCols` CSR grid `(dstO, dstB)`, using `copyP` (`copySlice`) for each non-skipped entry.
Returns the total written length `start gDst (rows * dstCols)`. -/
wram_def sliceGridCsr (copyP : ℕ)
    (srcO, srcB, dstO, dstB, rows, srcCols, dstCols, skipTR, skipBL) {
  total := rows * dstCols
  pos := 0
  row := 0
  col := 0
  srcBase := 0
  for idx in 0 .. total {
    mem[dstO + idx] := pos
    sk := ((skipTR == 1) &&& ((row == 0) &&& (col + 1 == dstCols))) |||
          ((skipBL == 1) &&& ((row + 1 == rows) &&& (col == 0)))
    if sk == 0 {
      sIdx := srcBase + col
      lo := mem[srcO + sIdx]
      hi := mem[srcO + sIdx + 1]
      len := hi - lo
      tmp := copyP(srcB, lo, dstB, pos, len)
      pos := pos + len
    }
    col := col + 1
    if col == dstCols {
      col := 0
      row := row + 1
      srcBase := srcBase + srcCols
    }
  }
  mem[dstO + total] := pos
  return pos
}

/-- Specification of `sliceGridCsr`. -/
def sliceGridCsrSpec (w : ℕ) :
    Spec ((ℕ → List ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (gSrc, srcN, rows, srcCols, dstCols, skipTR, skipBL, cap) args =>
    ⨆ (srcO : ℕ) (srcB : ℕ) (dstO : ℕ) (dstB : ℕ),
      ⌜args = [srcO, srcB, dstO, dstB, rows, srcCols, dstCols, skipTR, skipBL] ∧
        0 < dstCols ∧ dstCols ≤ srcCols ∧ rows * srcCols ≤ srcN ∧
        start (sliceGridFn gSrc rows srcCols dstCols skipTR skipBL) (rows * dstCols) ≤ cap ∧
        srcO + srcN + 1 < 2 ^ w ∧
        srcB + start gSrc srcN < 2 ^ w ∧
        dstO + rows * dstCols + 1 < 2 ^ w ∧
        dstB + cap < 2 ^ w ∧
        rows * srcCols + srcCols < 2 ^ w⌝ *
      Assn.adj srcO srcB srcN gSrc *
      Assn.free dstO (rows * dstCols + 1) *
      Assn.free dstB cap
  post := fun (gSrc, srcN, rows, srcCols, dstCols, skipTR, skipBL, cap) args ret =>
    let gDst := sliceGridFn gSrc rows srcCols dstCols skipTR skipBL
    let mDst := start gDst (rows * dstCols)
    ⨆ (srcO : ℕ) (srcB : ℕ) (dstO : ℕ) (dstB : ℕ),
      ⌜args = [srcO, srcB, dstO, dstB, rows, srcCols, dstCols, skipTR, skipBL] ∧
        ret = mDst⌝ *
      Assn.adj srcO srcB srcN gSrc *
      Assn.adj dstO dstB (rows * dstCols) gDst *
      Assn.free (dstB + mDst) (cap - mDst)

/-- Explicit linear step bound for `sliceGridCsr`. -/
def sliceGridCsrCost (rows dstCols mDst : ℕ) : ℕ :=
  160 * (rows * dstCols) + 21 * mDst + 60

theorem sliceGridCsr_meets {w : ℕ} {p : Program} {f copyP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (sliceGridCsr copyP))
    (hcopy : Meets w p copyP ((WordRAM.Std.copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((sliceGridCsrSpec w).withCost fun x _ =>
      sliceGridCsrCost x.2.2.1 x.2.2.2.2.1
        (start (sliceGridFn x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1)
          (x.2.2.1 * x.2.2.2.2.1))) := by
  sep_enter ⟨gSrc, srcN, rows, srcCols, dstCols, skipTR, skipBL, cap⟩ with
    hdw hcd hrsc hcap hsrcO hsrcB hdstO hdstB hrfit
  dsimp only [sliceGridCsrCost]
  let Do := List.replicate (rows * dstCols + 1) 0
  let Db := List.replicate cap 0
  have hDoLen : Do.length = rows * dstCols + 1 := List.length_replicate
  have hDbLen : Db.length = cap := List.length_replicate
  let gDst := sliceGridFn gSrc rows srcCols dstCols skipTR skipBL
  let tot := rows * dstCols
  let mDst := start gDst tot
  have hmDst_le : mDst ≤ cap := hcap
  have hOlen : (offsets srcN gSrc).length = srcN + 1 := length_offsets srcN gSrc
  have hBlen : (targets srcN gSrc).length = start gSrc srcN := length_targets srcN gSrc
  have hoff_len : (offsets tot gDst).length = tot + 1 := length_offsets tot gDst
  have htot_lt : tot < 2 ^ w := by wr_omega
  have hst0 : start gDst 0 = 0 := start_zero gDst
  have hfreeO : Assn.free dstO (rows * dstCols + 1) =
      Assn.list dstO ((offsets tot gDst).take 0 ++ Do.drop 0) := by
    simp [Assn.free, Do]
  have hfreeB : Assn.free dstB cap =
      Assn.list dstB (targets 0 gDst ++ Db.drop (start gDst 0)) := by
    simp [Assn.free, Db, targets, start_zero]
  have hadjS : Assn.adj srcO srcB srcN gSrc =
      Assn.list srcO (offsets srcN gSrc) * Assn.list srcB (targets srcN gSrc) := rfl
  sep_apply hadjS
  sep_apply hfreeO
  sep_apply hfreeB
  sep_step; sep_step; sep_step; sep_step; sep_step
  have htot_eq : rows * dstCols = tot := rfl
  have hmDst_eq : start (sliceGridFn gSrc rows srcCols dstCols skipTR skipBL) (rows * dstCols) = mDst := rfl
  sep_for (fun idx (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[srcO, srcB, dstO, dstB, rows, srcCols, dstCols, skipTR, skipBL,
      tot, start gDst idx, idx / dstCols, idx % dstCols, (idx / dstCols) * srcCols,
      idx, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
     idx ≤ tot,
     140 * (tot - idx) + 21 * (mDst - start gDst idx) + 20,
     [Assn.list srcO (offsets srcN gSrc), Assn.list srcB (targets srcN gSrc),
      Assn.list dstO ((offsets tot gDst).take idx ++ Do.drop idx),
      Assn.list dstB (targets idx gDst ++ Db.drop (start gDst idx))]⟩) with st
  · -- Loop body at idx < tot
    have hidx_lt : idx < tot := by wr_omega
    have hr_lt : idx / dstCols < rows := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hc_lt : idx % dstCols < dstCols := Nat.mod_lt idx hdw
    have hsIdx_lt : idx / dstCols * srcCols + idx % dstCols < srcN := by
      have h1 : (idx / dstCols + 1) * srcCols ≤ rows * srcCols := Nat.mul_le_mul_right _ (by wr_omega)
      have h2 : (idx / dstCols + 1) * srcCols = idx / dstCols * srcCols + srcCols := by ring
      wr_omega
    have hbase_next_lt : idx / dstCols * srcCols + srcCols < 2 ^ w := by
      have h1 : (idx / dstCols + 1) * srcCols ≤ rows * srcCols := Nat.mul_le_mul_right _ (by wr_omega)
      have h2 : (idx / dstCols + 1) * srcCols = idx / dstCols * srcCols + srcCols := by ring
      wr_omega
    have hpos_le : start gDst idx ≤ mDst := start_mono gDst (by wr_omega)
    have hpos_next_le : start gDst (idx + 1) ≤ mDst := start_mono gDst (by wr_omega)
    have hst_succ : start gDst (idx + 1) = start gDst idx + (gDst idx).length := start_succ gDst idx
    have hdm := div_mod_step (idx := idx) (W := dstCols) hdw
    have hcurO_set : ((offsets tot gDst).take idx ++ Do.drop idx).set idx (start gDst idx) =
        (offsets tot gDst).take (idx + 1) ++ Do.drop (idx + 1) :=
      set_take_append_drop (by wr_omega) (by wr_omega) (by simp [offsets])
    have hcurB_len : (targets idx gDst ++ Db.drop (start gDst idx)).length = cap := by
      rw [List.length_append, length_targets, List.length_drop, hDbLen]; wr_omega
    sep_step -- mem[dstO + idx] := pos
    rw [hcurO_set]
    sep_step -- sk := ...
    rw [land_lor_bool] at hsk
    sep_step -- if sk == 0
    · -- Non-skipped: copy slice
      have hns : ¬ ((skipTR = 1 ∧ idx / dstCols = 0 ∧ idx % dstCols + 1 = dstCols) ∨
          (skipBL = 1 ∧ idx / dstCols + 1 = rows ∧ idx % dstCols = 0)) := by
        intro h; rw [if_pos h] at hsk; wr_omega
      have hg_eq : gDst idx = gSrc (idx / dstCols * srcCols + idx % dstCols) := by
        dsimp only [gDst]; unfold sliceGridFn
        rw [if_neg (by wr_omega), if_neg hns]
      have hlo_eq : (offsets srcN gSrc)[idx / dstCols * srcCols + idx % dstCols]'(by wr_omega) =
          start gSrc (idx / dstCols * srcCols + idx % dstCols) := by
        have := offsets_getD (n := srcN) gSrc (show idx / dstCols * srcCols + idx % dstCols ≤ srcN by wr_omega)
        rwa [List.getD_eq_getElem] at this
      have hhi_eq : (offsets srcN gSrc)[idx / dstCols * srcCols + idx % dstCols + 1]'(by wr_omega) =
          start gSrc (idx / dstCols * srcCols + idx % dstCols) +
            (gSrc (idx / dstCols * srcCols + idx % dstCols)).length := by
        have := offsets_getD (n := srcN) gSrc (show idx / dstCols * srcCols + idx % dstCols + 1 ≤ srcN by wr_omega)
        rw [List.getD_eq_getElem, start_succ] at this; exact this
      have hst_src_le : start gSrc (idx / dstCols * srcCols + idx % dstCols) +
          (gSrc (idx / dstCols * srcCols + idx % dstCols)).length ≤ start gSrc srcN := by
        rw [← start_succ]; exact start_mono gSrc (by wr_omega)
      have htar_eq : (targets idx gDst ++ Db.drop (start gDst idx)).take (start gDst idx) ++
          (((targets srcN gSrc).drop (start gSrc (idx / dstCols * srcCols + idx % dstCols))).take
            (gSrc (idx / dstCols * srcCols + idx % dstCols)).length ++
           (targets idx gDst ++ Db.drop (start gDst idx)).drop
            (start gDst idx + (gSrc (idx / dstCols * srcCols + idx % dstCols)).length)) =
          targets (idx + 1) gDst ++ Db.drop (start gDst (idx + 1)) := by
        have hnil : (targets idx gDst).drop
            (start gDst idx + (gSrc (idx / dstCols * srcCols + idx % dstCols)).length) = [] :=
          List.drop_eq_nil_of_le (by rw [length_targets]; wr_omega)
        rw [List.take_left' (length_targets idx gDst),
            targets_drop_take hsIdx_lt, List.drop_append, hnil,
            List.nil_append, length_targets, Nat.add_sub_cancel_left, List.drop_drop,
            ← List.append_assoc, ← hg_eq, ← targets_succ, ← hst_succ]
      have hpos_add : start gDst idx + (gSrc (idx / dstCols * srcCols + idx % dstCols)).length =
          start gDst (idx + 1) := by rw [← hg_eq, ← hst_succ]
      sep_step; sep_step; subst sIdx -- sIdx := srcBase + col
      sep_step; sep_step; subst lo; rw [hlo_eq] -- lo := mem[srcO + sIdx]
      sep_step; sep_step; subst hi; rw [hhi_eq] -- hi := mem[srcO + sIdx + 1]
      sep_step; sep_step; subst len; rw [Nat.add_sub_cancel_left] -- len := hi - lo
      sep_step; sep_step; rw [htar_eq] -- copyP
      sep_step; subst pos; rw [hpos_add] -- pos := pos + len
      sep_run
      all_goals
        have h1 := hdm.1; have h2 := hdm.2
        split_ifs at h1 h2
        all_goals first | wr_omega | (rw [← h2]; ring) | rw [h2]
    · -- Skipped: gDst idx = []
      have hsk_true : (skipTR = 1 ∧ idx / dstCols = 0 ∧ idx % dstCols + 1 = dstCols) ∨
          (skipBL = 1 ∧ idx / dstCols + 1 = rows ∧ idx % dstCols = 0) := by
        by_contra hn; rw [if_neg hn] at hsk; wr_omega
      have hg_eq : gDst idx = [] := by
        dsimp only [gDst]; unfold sliceGridFn
        rw [if_neg (by wr_omega), if_pos hsk_true]
      have htar_eq : targets (idx + 1) gDst = targets idx gDst := by
        rw [targets_succ, hg_eq, List.append_nil]
      have hst_eq : start gDst (idx + 1) = start gDst idx := by
        rw [hst_succ, hg_eq]; simp
      sep_run
      all_goals
        try (rw [htar_eq]; rw [hst_eq])
        all_goals
          have h1 := hdm.1; have h2 := hdm.2
          split_ifs at h1 h2
          all_goals first | wr_omega | (rw [← h2]; try ring) | (rw [h2]; try ring) | (rw [hst_eq]; wr_omega)
  · -- Post-loop: write mem[dstO + total] := pos and return pos
    have hO_set : ((offsets tot gDst).take tot ++ Do.drop tot).set tot mDst = offsets tot gDst := by
      have h := set_take_append_drop (A := offsets tot gDst) (D := Do) (k := tot) (v := mDst)
        (by wr_omega) (by wr_omega) (by simp [offsets, mDst])
      rw [h, List.take_of_length_le (by wr_omega), List.drop_of_length_le (by wr_omega), List.append_nil]
    sep_step -- mem[dstO + total] := pos
    rw [hO_set]
    have hdrop_rep : Db.drop mDst = List.replicate (cap - mDst) 0 := List.drop_replicate
    have hB_split : Assn.list dstB (targets tot gDst ++ Db.drop mDst) =
        Assn.list dstB (targets tot gDst) * Assn.free (dstB + mDst) (cap - mDst) := by
      rw [hdrop_rep, Assn.list_append, length_targets]; rfl
    sep_apply hB_split
    sep_step -- return pos
    simp only [Assn.adj]
    sep_entail
    · dsimp only [tot, mDst]; wr_omega

end MinorDecomp.Wall

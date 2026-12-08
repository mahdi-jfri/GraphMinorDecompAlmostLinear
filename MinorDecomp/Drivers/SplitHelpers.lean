module

public import MinorDecomp.Drivers.SplitHeavyCompProcs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Heavy-component finder and helper module for Lemma 5.1 (`SplitHelpers`)

Completes the helper layer for `SplitMain.lean` (Lemma 5.1, Balanced split):

1. `compOff_eq_label_filter` and `compOffNbr_union_le`: pure graph lemmas connecting `IsCompOff`
   to `Graph.compOff` and bounding `(J.compOffNbr (K₀ ∪ D) w₀ hw₀).card`.
2. `splitFindHeavyComp`: computes the components of `J - K₀` via `incBuild` + `compOff`, sums
   vertex weights per component without overflow (`weights.sum < 2 ^ w`), finds the unique heavy
   component (if any), and extracts `K = K₀ ∪ Y` and `D = X ++ Y` (`Y = B ∩ C_heavy`).
3. `splitHelpersMod`: linkable deterministic Word-RAM module packaging all helper procedures from
   `SplitSmallBag`, `SplitHeavyCompProcs`, and `SplitHelpers`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Wram
open scoped BigOperators

/-! ## 1. `splitFindHeavyComp` -/

/-- Scratch space (in words) of `splitFindHeavyComp`. -/
def splitHeavyCompSpace (n m : ℕ) : ℕ :=
  (n + 1 + (m + m) + (m + m)) + (n + (n + 1) + (m + m) + n + n + 1) + n

/-- Compute `K` (`K.Nodup`, `K.toFinset = K₀ ∪ Y`) and `D = X ++ Y` where `Y = B ∩ C_heavy` for
the unique heavy component of `J - K₀` (or `Y = ∅` if all components have weight `≤ weights.sum / 2`). -/
wram_def splitFindHeavyComp (incP compOffP fillP accumP findIdP collectP : ℕ)
    (jPtr, k0Ptr, wtPtr, bPtr, bLen, xPtr, xLen, outKPtr, outDPtr, infoPtr, h) {
  n := mem[jPtr]
  m := mem[jPtr + 1]
  h1 := incP(jPtr, h)
  c := compOffP(h, h + n + 1, n, k0Ptr, h1)
  compWtPtr := h1 + n + n + 1 + m + m + n + n + 1
  tmp := fillP(compWtPtr, n, 0)
  totWt := accumP(wtPtr, n, h1, c, compWtPtr)
  heavyCid := findIdP(compWtPtr, c, totWt, n)
  tmp := collectP(k0Ptr, n, h1, heavyCid, bPtr, bLen, xPtr, xLen, outKPtr, outDPtr, infoPtr)
  return 0
}

/-- Input bundle for `splitFindHeavyComp`. -/
structure SplitHeavyCompInput where
  J : Graph
  K₀ : Finset ℕ
  k0Mark : List ℕ
  weights : List ℕ
  B : List ℕ
  X : List ℕ
  r : ℕ

/-- Specification of `splitFindHeavyComp`. -/
def splitFindHeavyCompSpec (w : ℕ) : Spec SplitHeavyCompInput where
  pre := fun s args => ⨆ (jPtr : ℕ) (k0Ptr : ℕ) (wtPtr : ℕ) (bPtr : ℕ) (xPtr : ℕ)
      (outKPtr : ℕ) (outDPtr : ℕ) (infoPtr : ℕ) (h : ℕ),
    let sp := splitHeavyCompSpace s.J.n s.J.m
    ⌜args = [jPtr, k0Ptr, wtPtr, bPtr, s.B.length, xPtr, s.X.length,
        outKPtr, outDPtr, infoPtr, h] ∧
      s.J.IsValid ∧ s.K₀ ⊆ Finset.range s.J.n ∧
      s.k0Mark.length = s.J.n ∧ (∀ u < s.J.n, s.k0Mark.getD u 0 ≠ 0 ↔ u ∈ s.K₀) ∧
      s.weights.length = s.J.n ∧ s.weights.sum < 2 ^ w ∧
      s.B.Nodup ∧ (∀ v ∈ s.B, v < s.J.n) ∧
      s.X.toFinset ⊆ Finset.range s.J.n ∧
      jPtr + s.J.encode.length < 2 ^ w ∧
      outKPtr + s.J.n < 2 ^ w ∧ outDPtr + (s.X.length + s.J.n) < 2 ^ w ∧
      infoPtr + 2 < 2 ^ w ∧ h + sp + s.r < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list k0Ptr s.k0Mark *
    Assn.list wtPtr s.weights *
    Assn.list bPtr s.B *
    Assn.list xPtr s.X *
    Assn.block outKPtr s.J.n *
    Assn.block outDPtr (s.X.length + s.J.n) *
    Assn.block infoPtr 2 *
    Assn.tank h (sp + s.r)
  post := fun s args ret => ⨆ (jPtr : ℕ) (k0Ptr : ℕ) (wtPtr : ℕ) (bPtr : ℕ) (xPtr : ℕ)
      (outKPtr : ℕ) (outDPtr : ℕ) (infoPtr : ℕ) (h : ℕ)
      (K : List ℕ) (D : List ℕ) (Y : Finset ℕ),
    let sp := splitHeavyCompSpace s.J.n s.J.m
    ⌜args = [jPtr, k0Ptr, wtPtr, bPtr, s.B.length, xPtr, s.X.length,
        outKPtr, outDPtr, infoPtr, h] ∧
      ret = 0 ∧
      K.Nodup ∧ K.length ≤ s.J.n ∧ K.toFinset = s.K₀ ∪ Y ∧
      D.toFinset = s.X.toFinset ∪ Y ∧ D.length = s.X.length + Y.card ∧
      D.length ≤ s.X.length + s.J.n ∧
      Y ⊆ s.B.toFinset ∧
      ((∃ (w₀ : ℕ) (hw₀ : w₀ < s.J.n ∧ w₀ ∉ s.K₀),
          s.weights.sum < 2 * ∑ u ∈ s.J.compOff s.K₀ w₀ hw₀, s.weights.getD u 0 ∧
          Y = s.B.toFinset ∩ s.J.compOff s.K₀ w₀ hw₀) ∨
        ((∀ (w₀ : ℕ) (hw₀ : w₀ < s.J.n ∧ w₀ ∉ s.K₀),
          2 * ∑ u ∈ s.J.compOff s.K₀ w₀ hw₀, s.weights.getD u 0 ≤ s.weights.sum) ∧ Y = ∅))⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list k0Ptr s.k0Mark *
    Assn.list wtPtr s.weights *
    Assn.list bPtr s.B *
    Assn.list xPtr s.X *
    Assn.list outKPtr K * Assn.block (outKPtr + K.length) (s.J.n - K.length) *
    Assn.list outDPtr D * Assn.block (outDPtr + D.length) (s.X.length + s.J.n - D.length) *
    (infoPtr ↦ K.length) * (infoPtr + 1 ↦ D.length) *
    Assn.block h sp * Assn.tank (h + sp) s.r

/-- Bridge from `IsCompOff` to `Graph.compOff`: the set of vertices `< J.n` with label `k < c`
equals `J.compOff K₀ w₀ hw₀` for any witness `w₀` of label `k`. -/
private lemma compOff_eq_label_filter {J : Graph} {K₀ : Finset ℕ} {k0Mark L : List ℕ}
    {N : ℕ → List ℕ} {c : ℕ}
    (hK₀V : K₀ ⊆ Finset.range J.n) (hk0L : k0Mark.length = J.n)
    (hk0Iff : ∀ u < J.n, k0Mark.getD u 0 ≠ 0 ↔ u ∈ K₀)
    (hO : IsCompOff J (markSet k0Mark) c L N)
    {w₀ : ℕ} (hw₀ : w₀ < J.n ∧ w₀ ∉ K₀) :
    J.compOff K₀ w₀ hw₀ = (Finset.range J.n).filter (fun u => L.getD u 0 = L.getD w₀ 0) := by
  have hms : ∀ u, u ∈ markSet k0Mark ↔ u ∈ K₀ := fun u => by
    simp only [markSet, Set.mem_ofPred_eq, hk0L]
    exact ⟨fun ⟨hu, hnz⟩ => (hk0Iff u hu).mp hnz,
      fun huK => ⟨Finset.mem_range.mp (hK₀V huK), (hk0Iff u (Finset.mem_range.mp (hK₀V huK))).mpr huK⟩⟩
  have hw₀m : w₀ ∉ markSet k0Mark := fun h => hw₀.2 ((hms w₀).mp h)
  have hLw_lt : L.getD w₀ 0 < c := hO.2.2.2.1 w₀ hw₀.1 hw₀m
  ext u
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hu
    have hu' := J.compOff_mem_lt_and_notMem hu
    have hum : u ∉ markSet k0Mark := fun h => hu'.2 ((hms u).mp h)
    obtain ⟨_, hreach⟩ := J.mem_compOff_iff.mp hu
    have hreach' : (J.adj.induce {z : ℕ | z < J.n ∧ z ∉ markSet k0Mark}).Reachable
        ⟨w₀, hw₀.1, hw₀m⟩ ⟨u, hu'.1, hum⟩ := by
      have hmap : ∀ {a b : {z : ℕ // z < J.n ∧ z ∉ K₀}},
          (J.adj.induce {z : ℕ | z < J.n ∧ z ∉ K₀}).Walk a b →
          (J.adj.induce {z : ℕ | z < J.n ∧ z ∉ markSet k0Mark}).Reachable
            ⟨a.1, a.2.1, fun h => a.2.2 ((hms a.1).mp h)⟩
            ⟨b.1, b.2.1, fun h => b.2.2 ((hms b.1).mp h)⟩ := by
        intro a b p; induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a d e had _ ih =>
          have had' : (J.adj.induce {z : ℕ | z < J.n ∧ z ∉ markSet k0Mark}).Adj
              ⟨a.1, a.2.1, fun h => a.2.2 ((hms a.1).mp h)⟩
              ⟨d.1, d.2.1, fun h => d.2.2 ((hms d.1).mp h)⟩ := had
          exact (SimpleGraph.Adj.reachable had').trans ih
      obtain ⟨p⟩ := hreach; exact hmap p
    exact ⟨hu'.1, ((hO.2.2.2.2.1 w₀ hw₀.1 hw₀m u hu'.1 hum).mpr hreach').symm⟩
  · rintro ⟨hu_lt, hLu⟩
    have hum : u ∉ markSet k0Mark := by
      intro hmem
      have hLn := hO.2.2.1 u hu_lt hmem
      have hc_le := hO.2.1
      wr_omega
    have huK : u ∉ K₀ := fun h => hum ((hms u).mpr h)
    have hreach' := (hO.2.2.2.2.1 w₀ hw₀.1 hw₀m u hu_lt hum).mp hLu.symm
    have hreach : (J.adj.induce {z : ℕ | z < J.n ∧ z ∉ K₀}).Reachable ⟨w₀, hw₀⟩ ⟨u, hu_lt, huK⟩ := by
      have hmap : ∀ {a b : {z : ℕ // z < J.n ∧ z ∉ markSet k0Mark}},
          (J.adj.induce {z : ℕ | z < J.n ∧ z ∉ markSet k0Mark}).Walk a b →
          (J.adj.induce {z : ℕ | z < J.n ∧ z ∉ K₀}).Reachable
            ⟨a.1, a.2.1, fun h => a.2.2 ((hms a.1).mpr h)⟩
            ⟨b.1, b.2.1, fun h => b.2.2 ((hms b.1).mpr h)⟩ := by
        intro a b p; induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a d e had _ ih =>
          have had' : (J.adj.induce {z : ℕ | z < J.n ∧ z ∉ K₀}).Adj
              ⟨a.1, a.2.1, fun h => a.2.2 ((hms a.1).mpr h)⟩
              ⟨d.1, d.2.1, fun h => d.2.2 ((hms d.1).mpr h)⟩ := had
          exact (SimpleGraph.Adj.reachable had').trans ih
      obtain ⟨p⟩ := hreach'; exact hmap p
    exact J.mem_compOff_iff.mpr ⟨⟨hu_lt, huK⟩, hreach⟩

/-- Component neighbourhood bound when enlarging `K₀` by `D`:
`(J.compOffNbr (K₀ ∪ D) w₀ hw₀).card ≤ (max_nbr_K₀) + D.card`. -/
theorem compOffNbr_union_le {J : Graph} (hJ : J.IsValid) {K₀ D : Finset ℕ} {bound : ℕ}
    (hK₀_nbr : ∀ (w : ℕ) (hw : w < J.n ∧ w ∉ K₀), (J.compOffNbr K₀ w hw).card ≤ bound)
    {w₀ : ℕ} (hw₀ : w₀ < J.n ∧ w₀ ∉ K₀ ∪ D) :
    (J.compOffNbr (K₀ ∪ D) w₀ hw₀).card ≤ bound + D.card := by
  have hw₀' : w₀ < J.n ∧ w₀ ∉ K₀ := ⟨hw₀.1, fun h => hw₀.2 (Finset.mem_union_left D h)⟩
  have hCsub : J.compOff (K₀ ∪ D) w₀ hw₀ ⊆ J.compOff K₀ w₀ hw₀' := fun u hu => by
    obtain ⟨hu', ⟨p⟩⟩ := J.mem_compOff_iff.mp hu
    have hsub : ∀ z ∈ ({x : ℕ | x < J.n ∧ x ∉ K₀ ∪ D} : Set ℕ), z < J.n ∧ z ∉ K₀ :=
      fun z hz => ⟨hz.1, fun h => hz.2 (Finset.mem_union_left D h)⟩
    let emb : (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ K₀ ∪ D}) →g
        (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ K₀}) :=
      ⟨fun z => ⟨z.1, hsub z.1 z.2⟩, fun h => h⟩
    exact J.mem_compOff_iff.mpr ⟨hsub u hu', ⟨p.map emb⟩⟩
  rw [J.compOffNbr_eq_openNbr_compOff hJ hw₀]
  have hsub_nbr : J.openNbr (J.compOff (K₀ ∪ D) w₀ hw₀) ⊆
      J.openNbr (J.compOff K₀ w₀ hw₀') ∪ D := fun u hu => by
    have huKD : u ∈ K₀ ∪ D := by
      rw [← J.compOffNbr_eq_openNbr_compOff hJ hw₀] at hu
      exact J.compOffNbr_subset hw₀ hu
    rcases Finset.mem_union.mp huKD with huK₀ | huD
    · refine Finset.mem_union_left D ?_
      rcases Graph.mem_openNbr.mp hu with ⟨hu_lt, _, a, haC, hau⟩
      exact Graph.mem_openNbr.mpr ⟨hu_lt, fun ha0 => (J.compOff_mem_lt_and_notMem ha0).2 huK₀,
        a, hCsub haC, hau⟩
    · exact Finset.mem_union_right _ huD
  calc (J.openNbr (J.compOff (K₀ ∪ D) w₀ hw₀)).card
      ≤ (J.openNbr (J.compOff K₀ w₀ hw₀') ∪ D).card := Finset.card_le_card hsub_nbr
    _ ≤ (J.openNbr (J.compOff K₀ w₀ hw₀')).card + D.card := Finset.card_union_le _ _
    _ ≤ bound + D.card := by
        rw [← J.compOffNbr_eq_openNbr_compOff hJ hw₀']; exact Nat.add_le_add_right (hK₀_nbr w₀ hw₀') _

private abbrev heavyCompNames : List String :=
  ["jPtr", "k0Ptr", "wtPtr", "bPtr", "bLen", "xPtr", "xLen", "outKPtr", "outDPtr", "infoPtr", "h",
   "n", "m", "h1", "c", "compWtPtr", "tmp", "totWt", "heavyCid"]

/-- Back half of `splitFindHeavyComp_meets`: runs `fillP`, `accumP`, `findIdP`, `collectP`,
reconstructs `Assn.block h sp`, and proves the heavy-component specification for `(K, D, Y)`. -/
private lemma splitFindHeavyComp_tail {w : ℕ} {p : Program}
    {fillP accumP findIdP collectP Kinc Kcomp : ℕ}
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hacc : Meets w p accumP ((splitAccumWeightsSpec w).withCost fun x _ => 95 * x.1.length + 50))
    (hfind : Meets w p findIdP ((splitFindHeavyIdSpec w).withCost fun x _ => 60 * x.2.1 + 45))
    (hcoll : Meets w p collectP ((splitCollectKDSpec w).withCost fun s _ =>
      100 * s.k0Mark.length + 100 * s.B.length + 20 * s.X.length + 120))
    {s : SplitHeavyCompInput}
    {jPtr k0Ptr wtPtr bPtr xPtr outKPtr outDPtr infoPtr h c : ℕ}
    {budget : ℤ} {L : List ℕ} {N : ℕ → List ℕ}
    (hJ : s.J.IsValid) (hK₀V : s.K₀ ⊆ Finset.range s.J.n)
    (hk0L : s.k0Mark.length = s.J.n) (hk0Iff : ∀ u < s.J.n, s.k0Mark.getD u 0 ≠ 0 ↔ u ∈ s.K₀)
    (hwtL : s.weights.length = s.J.n) (hwtSum : s.weights.sum < 2 ^ w)
    (hBnd : s.B.Nodup) (hBlt : ∀ v ∈ s.B, v < s.J.n) (hBlen_le : s.B.length ≤ s.J.n)
    (hO : IsCompOff s.J (markSet s.k0Mark) c L N) (hst_le : start N c ≤ s.J.m + s.J.m)
    (hkOutF : outKPtr + s.J.n < 2 ^ w) (hdOutF : outDPtr + (s.X.length + s.J.n) < 2 ^ w)
    (hinfoF : infoPtr + 2 < 2 ^ w) (hspFit : h + splitHeavyCompSpace s.J.n s.J.m + s.r < 2 ^ w)
    (hw4 : 4 < 2 ^ w)
    (hbud : (400 * (s.J.size + s.X.length + 1) : ℤ) ≤ budget) :
    let n := s.J.n; let m := s.J.m
    let spInc := n + 1 + (m + m) + (m + m)
    let spComp := n + (n + 1) + (m + m) + n + n + 1
    SE w p heavyCompNames
      [jPtr, k0Ptr, wtPtr, bPtr, s.B.length, xPtr, s.X.length, outKPtr, outDPtr, infoPtr, h,
       n, m, h + spInc, c, 0, 0, 0, 0]
      budget
      [Assn.list wtPtr s.weights, Assn.list bPtr s.B, Assn.list xPtr s.X,
       Assn.block outKPtr n, Assn.block outDPtr (s.X.length + n), Assn.block infoPtr 2,
       Assn.list jPtr s.J.encode, incAssn h (h + n + 1) (h + n + 1 + (m + m)) s.J,
       Assn.list k0Ptr s.k0Mark,
       Assn.list (h + spInc) L,
       Assn.adj (h + spInc + n) (h + spInc + n + n + 1) c N,
       Assn.block (h + spInc + n + (c + 1)) (n - c),
       Assn.block (h + spInc + n + n + 1 + start N c) (m + m - start N c),
       Assn.block (h + spInc + n + n + 1 + (m + m)) (n + n + 1),
       Assn.tank (h + spInc + spComp) (n + s.r)]
      (Stmt.assign 15
        (Expr.bin BinOp.add
          (Expr.bin BinOp.add
            (Expr.bin BinOp.add
              (Expr.bin BinOp.add
                (Expr.bin BinOp.add
                  (Expr.bin BinOp.add
                    (Expr.bin BinOp.add
                      (Expr.bin BinOp.add (Expr.reg 13) (Expr.reg 11))
                      (Expr.reg 11))
                    (Expr.const 1))
                  (Expr.reg 12))
                (Expr.reg 12))
              (Expr.reg 11))
            (Expr.reg 11))
          (Expr.const 1)) ;;
       Stmt.call 16 fillP [Expr.reg 15, Expr.reg 11, Expr.const 0] ;;
       Stmt.call 17 accumP [Expr.reg 2, Expr.reg 11, Expr.reg 13, Expr.reg 14, Expr.reg 15] ;;
       Stmt.call 18 findIdP [Expr.reg 15, Expr.reg 14, Expr.reg 17, Expr.reg 11] ;;
       Stmt.call 16 collectP
         [Expr.reg 1, Expr.reg 11, Expr.reg 13, Expr.reg 18, Expr.reg 3, Expr.reg 4,
          Expr.reg 5, Expr.reg 6, Expr.reg 7, Expr.reg 8, Expr.reg 9] ;;
       Stmt.ret (Expr.const 0))
      (fun o _ =>
        ((splitFindHeavyCompSpec w).withCost fun s _ =>
          (Kinc + Kcomp + 500) * (s.J.size + s.X.length + 1)).post s
          [jPtr, k0Ptr, wtPtr, bPtr, s.B.length, xPtr, s.X.length, outKPtr, outDPtr, infoPtr, h]
          o.value) := by
  intro n m spInc spComp
  wr_set sp := splitHeavyCompSpace n m
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hcw_fit : h + spInc + n + n + 1 + m + m + n + n + 1 < 2 ^ w := by
    unfold sp splitHeavyCompSpace at hspFit; dsimp only [spInc, spComp, n, m] at hspFit ⊢; wr_omega
  dsimp only [heavyCompNames]
  sep_step -- compWtPtr
  subst hcompWtPtr
  have hcw_a : h + spInc + n + n + 1 + m + m + n + n + 1 = h + spInc + spComp := by
    dsimp [spComp]; wr_omega
  rw [hcw_a]
  sep_apply Assn.tank_take (h + spInc + spComp) n s.r
  sep_step from (List.replicate n 0, 0) -- fillP
  simp only [List.length_replicate]
  have hL_len_wt : L.length = s.weights.length := by rw [hO.1, hwtL]
  have hc_le_wt : c ≤ s.weights.length := by rw [hwtL]; exact hO.2.1
  have hn_wt : n = s.weights.length := hwtL.symm
  sep_apply (show Assn.list (h + spInc + spComp) (List.replicate n 0) =
      Assn.list (h + spInc + spComp) (List.replicate s.weights.length 0) by rw [hn_wt])
  sep_step from (s.weights, L, c) with _ hcwL hcwEq -- accumP
  subst htotWt
  sep_step from (cw, c, s.weights.sum) with _ hheavy_spec -- findIdP
  have hk0_L_n : ∀ u < s.k0Mark.length, s.k0Mark.getD u 0 ≠ 0 → L.getD u 0 = s.k0Mark.length := by
    rw [hk0L]; exact fun u hu hnz => hO.2.2.1 u hu ⟨by rw [hk0L]; exact hu, hnz⟩
  have hheavy_le : heavyCid ≤ n := by
    rcases hheavy_spec with ⟨hlt, _⟩ | ⟨heq, _⟩
    · have := hO.2.1; wr_omega
    · wr_omega
  sep_step from (⟨s.k0Mark, L, heavyCid, s.B, s.X⟩ : SplitCollectKDInput)
    with _ hK_nd hK_le hy_nd hy_le -- collectP
  rw [hk0L] at hK_nd hK_le hy_nd hy_le ⊢
  sep_apply sh_incAssn_le_block h hJ
  have hcomp_re :
      Assn.list (h + spInc) L *
      Assn.adj (h + spInc + n) (h + spInc + n + n + 1) c N *
      Assn.block (h + spInc + n + (c + 1)) (n - c) *
      Assn.block (h + spInc + n + n + 1 + start N c) (m + m - start N c) ≤
      Assn.block (h + spInc) (n + (n + 1) + (m + m)) := by
    rw [← adj_eq]
    have h1 := Assn.list_le_block (a := h + spInc) hO.1
    have h2 := Assn.list_le_block (a := h + spInc + n) (length_offsets c N)
    have h3 := Assn.list_le_block (a := h + spInc + n + n + 1) (length_targets c N)
    have h2' := le_trans (Assn.mul_le_mul_of_le h2 (le_refl (Assn.block (h + spInc + n + (c + 1)) (n - c))))
      (le_of_eq (sh_block_add_eq (a := h + spInc + n) (b := h + spInc + n + (c + 1)) (k := c + 1) (m := n - c) rfl))
    have h3' := le_trans (Assn.mul_le_mul_of_le h3 (le_refl (Assn.block (h + spInc + n + n + 1 + start N c) (m + m - start N c))))
      (le_of_eq (sh_block_add_eq (a := h + spInc + n + n + 1) (b := h + spInc + n + n + 1 + start N c) (k := start N c) (m := m + m - start N c) rfl))
    have hc1 : c + 1 + (n - c) = n + 1 := by have := hO.2.1; wr_omega
    have hs1 : start N c + (m + m - start N c) = m + m := by wr_omega
    rw [hc1] at h2'; rw [hs1] at h3'
    have h12 := le_trans (Assn.mul_le_mul_of_le h1 h2') (le_of_eq (sh_block_add_eq rfl))
    have h123 := le_trans (Assn.mul_le_mul_of_le h12 h3') (le_of_eq (sh_block_add_eq (by wr_omega)))
    exact le_trans (le_of_eq (by ac_rfl)) h123
  sep_apply hcomp_re
  sep_apply Assn.list_le_block (a := h + spInc + spComp) (by rw [hcwL, hwtL] : cw.length = n)
  have hmerge_sp :
      Assn.block h spInc *
      Assn.block (h + spInc) (n + (n + 1) + (m + m)) *
      Assn.block (h + spInc + n + n + 1 + (m + m)) (n + n + 1) *
      Assn.block (h + spInc + spComp) n = Assn.block h sp := by
    rw [sh_block_add_eq rfl, sh_block_add_eq (by wr_omega), sh_block_add_eq (by dsimp [spComp]; wr_omega)]
    congr 1; unfold sp splitHeavyCompSpace; dsimp only [spInc, spComp]; wr_omega
  sep_apply hmerge_sp
  rw [show h + spInc + spComp + n = h + sp by unfold sp splitHeavyCompSpace; dsimp [spInc, spComp]; wr_omega]
  wr_set k0L := markedVertsList s.k0Mark n
  wr_set yL := if heavyCid < n then s.B.filter (fun v => decide (L.getD v 0 = heavyCid)) else []
  wr_set Y : Finset ℕ := yL.toFinset
  have hk0L_fin : k0L.toFinset = s.K₀ := by
    ext v; simp only [k0L, List.mem_toFinset, mem_markedVertsList]
    exact ⟨fun ⟨hv, hnz⟩ => (hk0Iff v hv).mp hnz,
      fun hvK => ⟨Finset.mem_range.mp (hK₀V hvK), (hk0Iff v (Finset.mem_range.mp (hK₀V hvK))).mpr hvK⟩⟩
  have hK_fin : (k0L ++ yL).toFinset = s.K₀ ∪ Y := by
    rw [List.toFinset_append, hk0L_fin]
  have hD_fin : (s.X ++ yL).toFinset = s.X.toFinset ∪ Y := List.toFinset_append ..
  have hD_len : (s.X ++ yL).length = s.X.length + Y.card := by
    rw [List.length_append, List.toFinset_card_of_nodup hy_nd]
  have hY_sub_B : Y ⊆ s.B.toFinset := by
    intro v hv; simp only [Y, yL, List.mem_toFinset] at hv ⊢
    split_ifs at hv with hlt
    · exact (List.mem_filter.mp hv).1
    · simp at hv
  have hms : ∀ u, u ∈ markSet s.k0Mark ↔ u ∈ s.K₀ := fun u => by
    simp only [markSet, Set.mem_ofPred_eq, hk0L]
    exact ⟨fun ⟨hu, hnz⟩ => (hk0Iff u hu).mp hnz,
      fun huK => ⟨Finset.mem_range.mp (hK₀V huK), (hk0Iff u (Finset.mem_range.mp (hK₀V huK))).mpr huK⟩⟩
  have hY_spec :
      (∃ (w₀ : ℕ) (hw₀ : w₀ < n ∧ w₀ ∉ s.K₀),
        s.weights.sum < 2 * ∑ u ∈ s.J.compOff s.K₀ w₀ hw₀, s.weights.getD u 0 ∧
        Y = s.B.toFinset ∩ s.J.compOff s.K₀ w₀ hw₀) ∨
      ((∀ (w₀ : ℕ) (hw₀ : w₀ < n ∧ w₀ ∉ s.K₀),
        2 * ∑ u ∈ s.J.compOff s.K₀ w₀ hw₀, s.weights.getD u 0 ≤ s.weights.sum) ∧ Y = ∅) := by
    rcases hheavy_spec with ⟨hhc_lt, hhc_gt⟩ | ⟨hhc_eq, hall_le⟩
    · left
      obtain ⟨w₀, hw₀_lt, hw₀_m, hLw₀⟩ := hO.2.2.2.2.2.1 heavyCid hhc_lt
      have hw₀ : w₀ < n ∧ w₀ ∉ s.K₀ := ⟨hw₀_lt, fun h => hw₀_m ((hms w₀).mpr h)⟩
      have hcomp_eq := compOff_eq_label_filter hK₀V hk0L hk0Iff hO hw₀
      rw [hLw₀] at hcomp_eq
      have hcw_val : cw.getD heavyCid 0 = ∑ u ∈ s.J.compOff s.K₀ w₀ hw₀, s.weights.getD u 0 := by
        rw [hcwEq heavyCid hhc_lt, compWtPrefix, hwtL, ← hcomp_eq]
      refine ⟨w₀, hw₀, by rwa [← hcw_val], ?_⟩
      ext v
      have hlt_n : heavyCid < n := lt_of_lt_of_le hhc_lt hO.2.1
      simp only [Y, yL, ite_eq_left hlt_n, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
        Finset.mem_inter, hcomp_eq, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨hvB, hvL⟩ => ⟨hvB, hBlt v hvB, hvL⟩, fun ⟨hvB, _, hvL⟩ => ⟨hvB, hvL⟩⟩
    · right
      have hhc_n : heavyCid = n := by rw [hhc_eq, hcwL, hwtL]
      have hY_emp : Y = ∅ := by simp [Y, yL, hhc_n]
      refine ⟨fun w₀ hw₀ => ?_, hY_emp⟩
      have hw₀_m : w₀ ∉ markSet s.k0Mark := fun h => hw₀.2 ((hms w₀).mp h)
      have hLw₀_lt : L.getD w₀ 0 < c := hO.2.2.2.1 w₀ hw₀.1 hw₀_m
      have hcomp_eq := compOff_eq_label_filter hK₀V hk0L hk0Iff hO hw₀
      have hcw_val : cw.getD (L.getD w₀ 0) 0 = ∑ u ∈ s.J.compOff s.K₀ w₀ hw₀, s.weights.getD u 0 := by
        rw [hcwEq _ hLw₀_lt, compWtPrefix, hwtL, ← hcomp_eq]
      rw [← hcw_val]; exact hall_le _ hLw₀_lt
  sep_step -- ret 0
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of jPtr (Assn.le_iSup_of k0Ptr (Assn.le_iSup_of wtPtr (Assn.le_iSup_of bPtr
    (Assn.le_iSup_of xPtr (Assn.le_iSup_of outKPtr (Assn.le_iSup_of outDPtr
    (Assn.le_iSup_of infoPtr (Assn.le_iSup_of h (Assn.le_iSup_of (k0L ++ yL)
    (Assn.le_iSup_of (s.X ++ yL) (Assn.le_iSup_of Y le_rfl)))))))))))) le_rfl)
  sep_entail
  have hsz : s.J.size = n + m := rfl
  have hc_le : c ≤ n := hO.2.1
  rw [hwtL]
  dsimp only [n] at hsz hBlen_le hc_le ⊢
  push_cast at hbud ⊢; wr_omega

theorem splitFindHeavyComp_meets {w : ℕ} {p : Program}
    {f incP compOffP fillP accumP findIdP collectP Kinc Kcomp : ℕ}
    (hp : p.procs[f]? = some (splitFindHeavyComp incP compOffP fillP accumP findIdP collectP))
    (hinc : Meets w p incP ((incBuildSpec w).withCost fun x _ => Kinc * (x.1.size + 1)))
    (hcomp : Meets w p compOffP ((compOffSpec w).withCost fun x _ => Kcomp * (x.1.size + 1)))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hacc : Meets w p accumP ((splitAccumWeightsSpec w).withCost fun x _ => 95 * x.1.length + 50))
    (hfind : Meets w p findIdP ((splitFindHeavyIdSpec w).withCost fun x _ => 60 * x.2.1 + 45))
    (hcoll : Meets w p collectP ((splitCollectKDSpec w).withCost fun s _ =>
      100 * s.k0Mark.length + 100 * s.B.length + 20 * s.X.length + 120)) :
    Meets w p f ((splitFindHeavyCompSpec w).withCost fun s _ =>
      (Kinc + Kcomp + 500) * (s.J.size + s.X.length + 1)) := by
  sep_enter s with hJ hK₀V hk0L hk0Iff hwtL hwtSum hBnd hBlt hXsub
    hjFit hkOutF hdOutF hinfoF hspFit hw4
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hje_len := graph_encode_length s.J
  wr_set n := s.J.n
  wr_set m := s.J.m
  wr_set spInc := n + 1 + (m + m) + (m + m)
  wr_set spComp := n + (n + 1) + (m + m) + n + n + 1
  wr_set sp := splitHeavyCompSpace n m
  have hBlen_le : s.B.length ≤ n := by
    rw [← List.toFinset_card_of_nodup hBnd]
    exact (Finset.card_le_card fun v hv => Finset.mem_range.mpr (hBlt v (List.mem_toFinset.mp hv))).trans (by simp)
  have hsp_eq : sp + s.r = spInc + (spComp + (n + s.r)) := by
    unfold sp splitHeavyCompSpace; dsimp only [spInc, spComp]; wr_omega
  rw [hsp_eq]
  sep_apply sh_graph_encode_split jPtr s.J
  sep_step with hn_s; subst hn_s
  sep_step with hm_s; subst hm_s
  sep_apply (sh_graph_encode_split jPtr s.J).symm
  sep_step from (s.J, spComp + (n + s.r)) with hh1_s -- incP
  subst hh1_s
  have hh1_a : h + n + 1 + (m + m) + (m + m) = h + spInc := by dsimp [spInc]; wr_omega
  rw [hh1_a]
  sep_apply Wram.incAssn_eq h (h + n + 1) (h + n + 1 + (m + m)) s.J
  sep_step from (s.J, s.k0Mark, n + s.r) -- compOffP
  sep_apply (Wram.incAssn_eq h (h + n + 1) (h + n + 1 + (m + m)) s.J).symm
  sep_apply (show compOffAssn (h + spInc) s.J (markSet s.k0Mark) c =
      ⨆ (L : List ℕ) (N : ℕ → List ℕ),
        ⌜IsCompOff s.J (markSet s.k0Mark) c L N ∧ start N c ≤ m + m⌝ *
        Assn.list (h + spInc) L *
        Assn.adj (h + spInc + n) (h + spInc + n + n + 1) c N *
        Assn.block (h + spInc + n + (c + 1)) (n - c) *
        Assn.block (h + spInc + n + n + 1 + start N c) (m + m - start N c) from rfl)
  have hO : IsCompOff s.J (markSet s.k0Mark) c L N := by assumption
  have hst_le : start N c ≤ m + m := by assumption
  refine splitFindHeavyComp_tail (Kinc := Kinc) (Kcomp := Kcomp) hfill hacc hfind hcoll
    hJ hK₀V hk0L hk0Iff hwtL hwtSum hBnd hBlt hBlen_le hO hst_le hkOutF hdOutF hinfoF hspFit hw4 ?_
  have hK1 : Kinc * (s.J.size + 1) ≤ Kinc * (s.J.size + s.X.length + 1) :=
    Nat.mul_le_mul_left Kinc (by wr_omega)
  have hK2 : Kcomp * (s.J.size + 1) ≤ Kcomp * (s.J.size + s.X.length + 1) :=
    Nat.mul_le_mul_left Kcomp (by wr_omega)
  have hnat : Kinc * (s.J.size + 1) + Kcomp * (s.J.size + 1) +
      400 * (s.J.size + s.X.length + 1) + 100 ≤
      (Kinc + Kcomp + 500) * (s.J.size + s.X.length + 1) := by
    have hdist : (Kinc + Kcomp + 500) * (s.J.size + s.X.length + 1) =
        Kinc * (s.J.size + s.X.length + 1) + Kcomp * (s.J.size + s.X.length + 1) +
        500 * (s.J.size + s.X.length + 1) := by ring
    rw [hdist]; wr_omega
  have hZ : ((Kinc * (s.J.size + 1) + Kcomp * (s.J.size + 1) +
      400 * (s.J.size + s.X.length + 1) + 100 : ℕ) : ℤ) ≤
      (((Kinc + Kcomp + 500) * (s.J.size + s.X.length + 1) : ℕ) : ℤ) :=
    Int.ofNat_le.mpr hnat
  clear * - hZ; push_cast at hZ ⊢; wr_linarith

/-! ## 2. Linkable module `splitHelpersMod` -/

/-- Linkable Word-RAM module for all helper procedures (`SplitSmallBag`, `SplitHeavyCompProcs`,
and `SplitHelpers`).
Requires `splitBound` (`"splitForcingBound"`), `torsoBuildMod` (`"buildTorsoEdges"`),
`orderedBagsMod` (`"ordMarkList"`), `wramGraphMod` (`"incBuild"`, `"compOff"`), and
`arrayMod` (`"fill"`, `"copy"`). -/
def splitHelpersMod : WordRAM.Module String :=
  ⟨[("splitComputeHR", fun idx => splitComputeHR (idx "splitForcingBound")),
    ("splitZeroCase", fun _ => splitZeroCase),
    ("splitSmallBag", fun idx => splitSmallBag (idx "fill") (idx "ordMarkList")
      (idx "buildTorsoEdges") (idx "copy")),
    ("splitSkipConcreteRow", fun _ => splitSkipConcreteRow),
    ("splitClog2", fun _ => splitClog2),
    ("splitAccumWeights", fun _ => splitAccumWeights),
    ("splitFindHeavyId", fun _ => splitFindHeavyId),
    ("splitCollectKD", fun idx => splitCollectKD (idx "copy")),
    ("splitFindHeavyComp", fun idx => splitFindHeavyComp (idx "incBuild") (idx "compOff")
      (idx "fill") (idx "splitAccumWeights") (idx "splitFindHeavyId") (idx "splitCollectKD"))]⟩

theorem splitHelpersMod_noRand : splitHelpersMod.NoRand := by
  unfold splitHelpersMod; wram_no_rand

end MinorDecomp

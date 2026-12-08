module

public import MinorDecomp.Lean.BodlRecTail
public import MinorDecomp.Lean.BodlBigLift
public import MinorDecomp.Lean.BodlUnc
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.1: the work area, the cost, and the recurrence

The program of Main Lemma 4.1 (`the:highlevel:bodl`) calls itself on a graph with
fewer vertices. One round on `n` vertices uses at most `brP R k * n` words and
`brS R k * n` steps besides the recursive call, where `R = RT(k)` is the factor of the time of the
improvement step `𝒜`. The paper's recurrence is
`T(n, k) ≤ RT(k) · O(kn) + O(k² n) + T(n (1 - 1 / O(k³)), k)`. Here the new graph has
`n - d` vertices with `n ≤ 128 k³ d`, and so
`brZ R k n = 128 k³ · brP R k · n` and `brCost R k n = 128 k³ · brS R k · n + 100` satisfy the
recurrence (`brZ_step`, `brCost_step`).

The other definitions are the exact areas and costs of the two cases of one round:
`bmA`, `bmC` for a matching (Case 1), and `bjA`, `bjC` for a set of simplicial vertices
(Case 2). The lemmas `bm_area`, `bm_cost`, `bj_area` and `bj_cost` bound them.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The room of one round, per vertex. -/
def brP (R k : ℕ) : ℕ := 1000 * k * (k + R)

/-- The work area of Main Lemma 4.1 on `n` vertices. -/
def brZ (R k n : ℕ) : ℕ := 128 * k ^ 3 * brP R k * n

/-- The cost of one round, per vertex. -/
def brS (R k : ℕ) : ℕ := 100000 * k * (k + R)

/-- The cost of Main Lemma 4.1 on `n` vertices. -/
def brCost (R k n : ℕ) : ℕ := 128 * k ^ 3 * brS R k * n + 100

/-- The recurrence for the work area: the new graph has `n - d` vertices, with `n ≤ 128 k³ d`. -/
lemma brZ_step {R k n n' d : ℕ} (h : n' + d = n) (hd : n ≤ 128 * k ^ 3 * d) :
    brZ R k n' + brP R k * n ≤ brZ R k n := by
  subst h
  have := Nat.mul_le_mul_left (brP R k) hd
  unfold brZ
  wr_nlinarith [this]

/-- The recurrence for the cost. -/
lemma brCost_step {R k n n' d : ℕ} (h : n' + d = n) (hd : n ≤ 128 * k ^ 3 * d) :
    brCost R k n' + brS R k * n ≤ brCost R k n := by
  subst h
  have := Nat.mul_le_mul_left (brS R k) hd
  unfold brCost
  wr_nlinarith [this]

/-- The work area holds the numbers that the first steps of a round need. -/
lemma brZ_ge {R k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    64 * k * k * k * (n + 1) + 8 * k + 4 * k * k + 200 * k + 30 ≤ brZ R k n := by
  unfold brZ brP
  have h1 : 1 ≤ k * k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : 1 ≤ k * k * k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h3 : k * k * k ≤ k * k * k * n := Nat.le_mul_of_pos_right _ hn
  have h4 : k * k * k * n ≤ k ^ 3 * (k * (k + R)) * n := by
    have : k * k * k * 1 ≤ k * k * k * (k * (k + R)) :=
      Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
    wr_nlinarith
  wr_nlinarith

/-! ## Bounds of the parts of one round -/

lemma gsRowCost_mono {a b : ℕ} (h : a ≤ b) : gsRowCost a ≤ gsRowCost b := by
  unfold gsRowCost
  have := Nat.mul_le_mul h (Nat.add_le_add_right (Nat.mul_le_mul_left 70 h) 80)
  wr_omega

lemma gsTrisSum_le (G : Graph) (vl : List ℕ) (k w : ℕ) :
    gsTrisSum G vl k w ≤ w * gsRowCost (4 * k) := by
  induction w with
  | zero => simp [gsTrisSum]
  | succ w ih =>
    rw [gsTrisSum_succ, Nat.succ_mul]
    split_ifs with h
    · have := gsRowCost_mono h.2
      wr_omega
    · wr_omega

lemma gsBuildCost_le (G : Graph) (vl : List ℕ) (k : ℕ) :
    gsBuildCost G vl k ≤ G.n * gsRowCost (4 * k) + 50 * G.n + 110 * G.m + 100 := by
  have := gsTrisSum_le G vl k G.n
  unfold gsBuildCost gsTrisCost
  wr_omega

lemma gsGraph_m_le {G : Graph} (hG : G.IsValid) (vl : List ℕ) (k : ℕ) :
    (gsGraph G vl k).m ≤ 8 * k * G.m + G.m := by
  have hT := length_gsTri_le hG vl k
  have hO := length_gsOldP_le G vl G.m
  rw [gsOldP_m] at hO
  have : (gsGraph G vl k).m = (gsTri G vl k).length + (gsOld G vl).length := by
    simp [gsGraph, Graph.m]
  wr_omega

/-- The cost of Lemma 5.8. -/
lemma mosCost_le {G : Graph} (hG : G.IsValid) {k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ G.n)
    (hm : G.m ≤ k * G.n) (hvl : (mmVerts (mmRun G.edges)).length ≤ G.n) :
    mosCost G k ≤ 30000 * (k * k * G.n) := by
  have hb := gsBuildCost_le G (mmVerts (mmRun G.edges)) k
  have hs := gsGraph_m_le hG (mmVerts (mmRun G.edges)) k
  have hkm : k * G.m ≤ k * (k * G.n) := Nat.mul_le_mul_left k hm
  have hkn : G.n ≤ k * G.n := Nat.le_mul_of_pos_left _ hk
  have hkkn : k * G.n ≤ k * (k * G.n) := Nat.le_mul_of_pos_left _ hk
  unfold mosCost mosStarCost incBuildCost niSparsifierCost mosY niSparsifierTank
  unfold gsRowCost at hb
  wr_nlinarith

/-- The facts on `n`, `m` and `k` that the bounds use. -/
structure RoundOk (k n m : ℕ) : Prop where
  hk : 1 ≤ k
  hn : 1 ≤ n
  hm : m ≤ k * n

/-- The output area of the recursive call in Case 1. -/
def bmL1 (k n c : ℕ) : ℕ := (k + 4) * (n - c / 2 + 1)

/-- The area of one round in Case 1 (a matching with `c` vertices), besides the recursive call:
`π`, `G / M`, the sparsifier, the output of the call, the work area and the output of Lemma 5.7,
and the work area of `𝒜` and Lemma 5.11. -/
def bmA (R k n m c : ℕ) : ℕ :=
  n + (2 + (m + m)) + niSparsifierTank (n - c / 2) m + bmL1 k n c +
    ((n - c / 2) + (n - c / 2) + (n - c / 2) + 1) + 2 * bmL1 k n c +
    (22 * R * (n + m + 2 * bmL1 k n c) + 2 * n + 10)

/-- The area of one round in Case 1. -/
def bmZ (R k n m c : ℕ) : ℕ := bmA R k n m c + brZ R k (n - c / 2)

/-- The cost of one round in Case 1, besides the recursive call. -/
def bmC (R k n m c : ℕ) : ℕ :=
  (50 * n + 80 * m + 100) + niSparsifierTank (n - c / 2) m + niSparsifierCost (n - c / 2) m +
    ucTDCost n (n - c / 2) (bmL1 k n c) +
    (801 * (R * (n + m + 2 * bmL1 k n c)) + 20 * n + 17 * ((k + 4) * (n + 1)) + 700) + 1000

lemma bmL1_le {k n m c : ℕ} (h : RoundOk k n m) (hc : 2 ≤ c) : bmL1 k n c ≤ 5 * (k * n) := by
  have h1 : n - c / 2 + 1 ≤ n := by have := h.hn; wr_omega
  have h2 : (k + 4) * (n - c / 2 + 1) ≤ (k + 4) * n := Nat.mul_le_mul_left _ h1
  have h3 : n ≤ k * n := Nat.le_mul_of_pos_left _ h.hk
  unfold bmL1
  wr_nlinarith

/-- Lemma 5.8 and Case 1 fit in `brP R k * n` words. -/
lemma bm_area {R k n m c : ℕ} (h : RoundOk k n m) (hc : 2 ≤ c) :
    mosWork n m k + bmA R k n m c ≤ brP R k * n := by
  have hL := bmL1_le h hc (m := m)
  have hm := h.hm
  have hkm : k * m ≤ k * (k * n) := Nat.mul_le_mul_left k hm
  have hkn : n ≤ k * n := Nat.le_mul_of_pos_left _ h.hk
  have hkkn : k * n ≤ k * (k * n) := Nat.le_mul_of_pos_left _ h.hk
  have hRm : R * m ≤ R * (k * n) := Nat.mul_le_mul_left R hm
  have hRL : R * bmL1 k n c ≤ R * (5 * (k * n)) := Nat.mul_le_mul_left R hL
  have hRn : R * n ≤ R * (k * n) := Nat.mul_le_mul_left R hkn
  have hn2 : n - c / 2 ≤ n := Nat.sub_le _ _
  have hn1 := h.hn
  unfold mosWork mosZ mosY bmA niSparsifierTank brP
  wr_nlinarith

/-- Lemma 5.8 and Case 1 take at most `brS R k * n` steps. -/
lemma bm_cost {G : Graph} (hG : G.IsValid) {R k c : ℕ} (h : RoundOk k G.n G.m) (hc : 2 ≤ c)
    (hvl : (mmVerts (mmRun G.edges)).length ≤ G.n) :
    mosCost G k + bmC R k G.n G.m c + 1000 ≤ brS R k * G.n := by
  have hmos := mosCost_le hG h.hk h.hn h.hm hvl
  have hL := bmL1_le h hc (m := G.m)
  have hm := h.hm
  have hkn : G.n ≤ k * G.n := Nat.le_mul_of_pos_left _ h.hk
  have hkkn : k * G.n ≤ k * (k * G.n) := Nat.le_mul_of_pos_left _ h.hk
  have hRm : R * G.m ≤ R * (k * G.n) := Nat.mul_le_mul_left R hm
  have hRL : R * bmL1 k G.n c ≤ R * (5 * (k * G.n)) := Nat.mul_le_mul_left R hL
  have hRn : R * G.n ≤ R * (k * G.n) := Nat.mul_le_mul_left R hkn
  have hn2 : G.n - c / 2 ≤ G.n := Nat.sub_le _ _
  have hn1 := h.hn
  unfold bmC ucTDCost niSparsifierTank niSparsifierCost brS
  wr_nlinarith

/-- The output area of the recursive call in Case 2. -/
def bjL1 (k n K : ℕ) : ℕ := (k + 4) * (n - K + 1)

/-- The output area of Lemmas 5.4 and 5.5 in Case 2. -/
def bjL3 (k n m K : ℕ) : ℕ := bjL1 k n K + 2 * m + 4 * K

/-- The work area of Lemmas 5.4 and 5.5 in Case 2 (see `bgLiftZ_le`). -/
def bjLift (k n m K : ℕ) : ℕ := n + 6 * m + 21 * bjL1 k n K + 2 * (n - K) + 7 * K + 15

/-- The area of one round in Case 2 (a set `I'` of `K` simplicial vertices, with `G * I'` of `ms`
edges), besides the recursive call: the work area of building `G * I'`, the sparsifier, the
output of the call, the work area and the output of Lemma 5.4 or 5.5, and the work area of `𝒜`
and Lemma 5.11. -/
def bjA (R k n m K ms : ℕ) : ℕ :=
  elZ n m k + niSparsifierTank (n - K) ms + bjL1 k n K + bjLift k n m K + bjL3 k n m K +
    (22 * R * (n + m + bjL3 k n m K) + 2 * n + 10)

/-- The cost of one round in Case 2, besides building `G * I'` and the recursive call. -/
def bjC (R k n m K ms : ℕ) : ℕ :=
  niSparsifierTank (n - K) ms + niSparsifierCost (n - K) ms +
    (800 * m + 80 * n + 1250 * bjL1 k n K + 40 * (n - K) + 1000 * K + 2520) +
    (801 * (R * (n + m + bjL3 k n m K)) + 20 * n + 17 * ((k + 4) * (n + 1)) + 700) + 1000

lemma bjL1_le {k n m K : ℕ} (h : RoundOk k n m) (hK : 1 ≤ K) : bjL1 k n K ≤ 5 * (k * n) := by
  have h1 : n - K + 1 ≤ n := by have := h.hn; wr_omega
  have h2 : (k + 4) * (n - K + 1) ≤ (k + 4) * n := Nat.mul_le_mul_left _ h1
  have h3 : n ≤ k * n := Nat.le_mul_of_pos_left _ h.hk
  unfold bjL1
  wr_nlinarith

/-- Lemma 5.8 and Case 2 fit in `brP R k * n` words. -/
lemma bj_area {R k n m KI K ms : ℕ} (h : RoundOk k n m) (hK : 1 ≤ K) (hKn : K ≤ n)
    (hKI : KI ≤ n) (hms : ms ≤ 8 * k * m + m) :
    mosWork n m k + (KI + KI) + bjA R k n m K ms ≤ brP R k * n := by
  have hL := bjL1_le h hK (m := m)
  have hm := h.hm
  have hkm : k * m ≤ k * (k * n) := Nat.mul_le_mul_left k hm
  have hkn : n ≤ k * n := Nat.le_mul_of_pos_left _ h.hk
  have hkkn : k * n ≤ k * (k * n) := Nat.le_mul_of_pos_left _ h.hk
  have hRm : R * m ≤ R * (k * n) := Nat.mul_le_mul_left R hm
  have hRL : R * bjL1 k n K ≤ R * (5 * (k * n)) := Nat.mul_le_mul_left R hL
  have hRn : R * n ≤ R * (k * n) := Nat.mul_le_mul_left R hkn
  have hRK : R * K ≤ R * (k * n) := Nat.mul_le_mul_left R (hKn.trans hkn)
  have hn2 : n - K ≤ n := Nat.sub_le _ _
  have hn1 := h.hn
  unfold mosWork mosZ mosY bjA bjL3 bjLift elZ niSparsifierTank brP
  wr_nlinarith

/-- Lemma 5.8 and Case 2 take at most `brS R k * n` steps. -/
lemma bj_cost {G : Graph} (hG : G.IsValid) {R k : ℕ} {I : List ℕ} (h : RoundOk k G.n G.m)
    (hK : 1 ≤ I.length) (hKn : I.length ≤ G.n) {KI : ℕ} (hKI : KI ≤ G.n)
    (hvl : (mmVerts (mmRun G.edges)).length ≤ G.n) :
    mosCost G k + (70 * KI + 20) + elBuildCost G I k +
      bjC R k G.n G.m I.length (gsGraph G (elPhi G.n I) k).m + 1000 ≤ brS R k * G.n := by
  have hmos := mosCost_le hG h.hk h.hn h.hm hvl
  have hb := gsBuildCost_le G (elPhi G.n I) k
  have hs := gsGraph_m_le hG (elPhi G.n I) k
  have hL := bjL1_le h hK (m := G.m)
  have hm := h.hm
  have hkm : k * G.m ≤ k * (k * G.n) := Nat.mul_le_mul_left k hm
  have hkn : G.n ≤ k * G.n := Nat.le_mul_of_pos_left _ h.hk
  have hkkn : k * G.n ≤ k * (k * G.n) := Nat.le_mul_of_pos_left _ h.hk
  have hRm : R * G.m ≤ R * (k * G.n) := Nat.mul_le_mul_left R hm
  have hRL : R * bjL1 k G.n I.length ≤ R * (5 * (k * G.n)) := Nat.mul_le_mul_left R hL
  have hRn : R * G.n ≤ R * (k * G.n) := Nat.mul_le_mul_left R hkn
  have hRK : R * I.length ≤ R * (k * G.n) := Nat.mul_le_mul_left R (hKn.trans hkn)
  have hn2 : G.n - I.length ≤ G.n := Nat.sub_le _ _
  have hn1 := h.hn
  unfold bjC bjL3 elBuildCost niSparsifierTank niSparsifierCost brS
  unfold gsRowCost at hb
  wr_nlinarith

/-- The work area of Lemma 5.5 is linear in `n`, `m`, `‖D‖`, `n'` and `|I|`. -/
lemma bgLiftZ_le (G : Graph) (D : TreeDecomp) (n' KI : ℕ) :
    bgLiftZ G D n' KI ≤ G.n + 6 * G.m + 21 * D.encode.length + 2 * n' + 7 * KI + 15 := by
  have h1 := start_bagFn_take D.bags (le_refl D.bags.length)
  rw [List.take_length] at h1
  have h2 := length_encLists D.bags
  have h3 := length_encPairs D.treeEdges
  have h4 : D.encode.length = (encLists D.bags).length + (encPairs D.treeEdges).length := by
    simp [TreeDecomp.encode]
  unfold bgLiftZ lfPrepZ lfPrepB tdLoadZ tdLoadA bgOutZ TreeDecomp.k
  wr_omega

/-- The work area of Lemma 5.4 is at most that of Lemma 5.5. -/
lemma smLiftZ_le (G : Graph) (D : TreeDecomp) (n' KI : ℕ) :
    smLiftZ G D n' KI ≤ bgLiftZ G D n' KI := by
  unfold smLiftZ bgLiftZ bgOutZ
  wr_omega

end MinorDecomp

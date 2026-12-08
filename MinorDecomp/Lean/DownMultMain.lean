module

public import MinorDecomp.Lean.DownMultLoop
public import MinorDecomp.Lean.SmallAdhesionCost
import WordRAM.Std.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 9.4 as a program

**Korhonen, Lemma 9.4** (`lem:algdownwlsemiconmult`):

> There is an algorithm that, given a rooted superbranch decomposition `𝒯` of a hypergraph `G`
> and an integer `k` so that `𝒯` is downwards semi-internally connected, `(2k, k)`-unbreakable,
> and `adhsize(𝒯) ≤ 2k`, in time `O(k ‖𝒯‖)` outputs a rooted superbranch decomposition `𝒯'` with
> the same properties and with the multiplicity of each torso at most `3`.

`muMain` lists the nodes from the root down (`saBfs`) and runs the loop `muLoop` over them. The
hypotheses are those of the output of Lemma 9.2 (`ScOut`), and the output is the input of
Lemma 9.9 (`DwHyp`).

The turn of a node `t` with torso size `s` costs at most `muTnB k K s`, which is affine in `s`
(`muTn_le`). The torso sizes of the internal nodes sum to at most `3 (2k + 1) |E(G)|`, and there
are at most `2 |E(G)|` nodes, so the loop costs at most `muTotal k K G = O(k² |E(G)|)` for the
scratch size `K = 4k` of the splits (`muSum_le`). This is the bound `O(k ‖𝒯‖)` of the paper,
since `‖𝒯‖ = O(k |E(G)|)` here. The room of the store and the tank words are bounded the same
way (`muTotalU`, `muTotalT`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Finset

namespace MinorDecomp

open SBDState

variable {G : HGraph ℕ ℕ}

/-! ## The bounds -/

/-- A bound on the steps of a turn with torso size `s`, affine in `s`. -/
def muTnB (k K s : ℕ) : ℕ := s * (1700 * K + 7800) + (2 * k + 1) * (780 * s + 740) + 120

lemma muTn_le {k K s d : ℕ} (hd : d ≤ s) : muTn k K s d ≤ muTnB k K s := by
  have h1 : muCr K d ≤ s * (1700 * K + 7800) := by
    unfold muCr muCs; exact Nat.mul_le_mul_right _ (by wr_omega)
  have h2 : muRest k 0 s d ≤ (2 * k + 1) * (780 * s + 740) := by
    unfold muRest muRd; rw [Nat.sub_zero]; exact Nat.mul_le_mul_left _ (by wr_omega)
  unfold muTn muTnB
  wr_omega

/-- The degree of an internal node is at most the size of its torso. -/
lemma nDeg_le_nSize {S : SBDState} (hV : S.Valid G) {x : ℕ} (hx : x < S.capN)
    (hxa : S.nActive.getD x 0 = 1) (hxl : S.nIsLeaf.getD x 0 = 0) :
    S.nDeg.getD x 0 ≤ S.nSize.getD x 0 := by
  let xN : S.ActiveNode := ⟨x, hx, hxa⟩
  have e : S.nSize.getD x 0 = S.nDeg.getD x 0 +
      ((S.nodeHalfEdges x).map fun h => S.teAdhLen.getD (S.hEdge.getD h 0) 0).sum :=
    hV.node_size_eq xN (hV.two_le_degree' xN hxl)
  wr_omega

/-- The sum over a top-down order is the sum over the nodes. -/
lemma SBDState.IsTopOrder.muSum_eq {S : SBDState} {q : List ℕ} (h : S.IsTopOrder q) (f : ℕ → ℕ) :
    muSum f q = ∑ t ∈ S.activeSet, f t := by
  unfold muSum
  have hq : q.toFinset = S.activeSet := by
    ext t
    rw [List.mem_toFinset, h.mem_iff, mem_activeSet]
  rw [← hq, List.sum_toFinset _ h.nodup]

/-- A sum of a function bounded by `a + b · ‖torso(t)‖` over a top-down order is at most
`(2a + 3 (2k + 1) b) |E(G)|`. -/
lemma muSum_le {S : SBDState} {q : List ℕ} {k : ℕ} (hVA : S.ValidAdh G)
    (hadh : hVA.1.toSBD.adhSize ≤ 2 * k) (h : S.IsTopOrder q) (f : ℕ → ℕ) (a b : ℕ)
    (hf : ∀ t ∈ S.activeSet, f t ≤ a + saF S t * b) :
    muSum f q ≤ (2 * a + 3 * (2 * k + 1) * b) * G.edges.card := by
  rw [h.muSum_eq]
  have hc := hVA.1.card_active_le
  have hs : ∑ t ∈ S.activeSet, saF S t ≤ 3 * (2 * k + 1) * G.edges.card :=
    hVA.sum_saF_le.trans (by gcongr)
  calc ∑ t ∈ S.activeSet, f t
      ≤ ∑ t ∈ S.activeSet, (a + saF S t * b) := sum_le_sum hf
    _ = S.activeSet.card * a + (∑ t ∈ S.activeSet, saF S t) * b := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, sum_mul]
    _ ≤ (2 * G.edges.card) * a + (3 * (2 * k + 1) * G.edges.card) * b := by gcongr
    _ = (2 * a + 3 * (2 * k + 1) * b) * G.edges.card := by ring

/-- **The steps of Lemma 9.4**: `O(k²) · |E(G)|` for `K = 4k`. -/
def muTotal (k K : ℕ) (G : HGraph ℕ ℕ) : ℕ :=
  (2 * ((2 * k + 1) * 740 + 120) + 3 * (2 * k + 1) * (1700 * K + 7800 + (2 * k + 1) * 780)) *
    G.edges.card

/-- The room of the store used by Lemma 9.4, and a bound on the torso sizes. -/
def muTotalU (k K : ℕ) (G : HGraph ℕ ℕ) : ℕ := (3 * (2 * k + 1) * (3 * K + 4)) * G.edges.card

/-- The tank words of Lemma 9.4. -/
def muTotalT (k : ℕ) (G : HGraph ℕ ℕ) : ℕ :=
  (2 * (2 * k + 4) + 3 * (2 * k + 1) * (4 * k + 10)) * G.edges.card

section Bounds

variable {S : SBDState} {q : List ℕ} {k K : ℕ}

lemma muF_le (hV : S.Valid G) {t : ℕ} (ht : t ∈ S.activeSet) :
    muF S k K t ≤ ((2 * k + 1) * 740 + 120) + saF S t * (1700 * K + 7800 + (2 * k + 1) * 780) := by
  obtain ⟨htc, hta⟩ := (mem_activeSet).mp ht
  unfold muF saF
  split_ifs with hl
  · have h1 := muTn_le (k := k) (K := K) (nDeg_le_nSize hV htc hta hl)
    have e : muTnB k K (S.nSize.getD t 0) = ((2 * k + 1) * 740 + 120) +
        S.nSize.getD t 0 * (1700 * K + 7800 + (2 * k + 1) * 780) := by
      unfold muTnB; ring
    rw [e] at h1
    exact h1
  · wr_omega

lemma muFU_le (hV : S.Valid G) {t : ℕ} (ht : t ∈ S.activeSet) :
    muFU S K t ≤ 0 + saF S t * (3 * K + 4) := by
  obtain ⟨htc, hta⟩ := (mem_activeSet).mp ht
  unfold muFU saF
  split_ifs with hl
  · have := nDeg_le_nSize hV htc hta hl
    rw [zero_add]
    exact Nat.mul_le_mul_right _ (by wr_omega)
  · wr_omega

lemma muFT_le (hV : S.Valid G) {t : ℕ} (ht : t ∈ S.activeSet) :
    muFT S k t ≤ (2 * k + 4) + saF S t * (4 * k + 10) := by
  obtain ⟨htc, hta⟩ := (mem_activeSet).mp ht
  unfold muFT saF
  split_ifs with hl
  · have := nDeg_le_nSize hV htc hta hl
    unfold muTk muBufW
    have e : (2 * k + 1) * (2 * S.nSize.getD t 0 + 1) =
        2 * k + 1 + S.nSize.getD t 0 * (4 * k + 2) := by ring
    have e2 : S.nSize.getD t 0 * (4 * k + 10) = S.nSize.getD t 0 * (4 * k + 2) +
        8 * S.nSize.getD t 0 := by ring
    wr_omega
  · wr_omega

/-- A torso size is at most the sum of all of them. -/
lemma saF_le_total (hVA : S.ValidAdh G) (hadh : hVA.1.toSBD.adhSize ≤ 2 * k) {t : ℕ}
    (ht : t ∈ S.activeSet) : saF S t ≤ 3 * (2 * k + 1) * G.edges.card := by
  have h1 : saF S t ≤ ∑ t' ∈ S.activeSet, saF S t' :=
    single_le_sum (f := fun t' => saF S t') (fun _ _ => Nat.zero_le _) ht
  have hs : ∑ t ∈ S.activeSet, saF S t ≤ 3 * (2 * k + 1) * G.edges.card :=
    hVA.sum_saF_le.trans (by gcongr)
  wr_omega

end Bounds

/-! ## The program -/

/-- **Lemma 9.4.** List the nodes from the root down, then run the turns in this order. -/
wram_def muMain (bfsP loopP : ℕ)
    (sbdDescP, qP, kk, hpP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P) {
  hdrP := mem[sbdDescP]
  nParEdgeP := mem[sbdDescP + 7]
  nEdgeHeadP := mem[sbdDescP + 8]
  hNodeP := mem[sbdDescP + 12]
  hOppP := mem[sbdDescP + 13]
  hEdgeP := mem[sbdDescP + 14]
  hNextP := mem[sbdDescP + 16]
  root := mem[hdrP + 4]
  n := bfsP(nParEdgeP, nEdgeHeadP, hNodeP, hOppP, hEdgeP, hNextP, root, qP)
  z := loopP(sbdDescP, qP, n, kk, hpP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P)
  return 0
}

/-- The input of `muMain`: the store `S`, the room `M`, the scratch areas of the splits, the tank
at `b` of `R` words with its pointer at `hp`, and a buffer `q0` for the order of the nodes. -/
structure MuMainIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  S : SBDState
  M : ℕ
  sc : MuScr
  hp : ℕ
  b : ℕ
  R : ℕ
  q0 : List ℕ

/-- **Lemma 9.4.** From the output of Lemma 9.2 (`ScOut`), `muMain` reaches
the input of Lemma 9.9 (`DwHyp`) in the same arrays, using at most `M` new entries of each array
of the store and at most `muTotalT k G` words of the tank. -/
def muMainSpec (w : ℕ) : Spec MuMainIn where
  pre := fun x args => ⨆ (qP : ℕ),
    ⌜args = [x.L.descP, qP, 2 * x.k, x.hp, x.sc.cP, x.sc.vOutP, x.sc.bdOutP, x.sc.gBdOutP,
        x.sc.tcP, x.sc.moP, x.sc.ohP, x.sc.o2P, x.sc.om2P] ∧
      1 ≤ x.k ∧ ScOut x.G x.k x.S ∧ DwCaps w x.S x.M ∧
      x.L.AddrsOk x.S w ∧ muTotalU x.k x.sc.K x.G ≤ x.M ∧ 4 * x.k ≤ x.sc.K ∧
      MuScr.Ok w x.sc ∧ muTotalT x.k x.G ≤ x.R ∧ x.b + x.R < 2 ^ w ∧
      x.q0.length = x.S.capN ∧ qP + x.S.capN < 2 ^ w⌝ *
    sbdAssn x.L x.S * Assn.list qP x.q0 * x.sc.assn * (x.hp ↦ x.b) * Assn.tank x.b x.R
  post := fun x args _ => ⨆ (qP : ℕ) (S' : SBDState) (q : List ℕ) (b' : ℕ) (R' : ℕ),
    ⌜args = [x.L.descP, qP, 2 * x.k, x.hp, x.sc.cP, x.sc.vOutP, x.sc.bdOutP, x.sc.gBdOutP,
        x.sc.tcP, x.sc.moP, x.sc.ohP, x.sc.o2P, x.sc.om2P] ∧
      DwHyp x.G x.k S' ∧ S'.capN = x.S.capN ∧ DwRes x.L w x.S x.M S' ∧
      x.R ≤ R' + muTotalT x.k x.G ∧ b' + R' < 2 ^ w ∧ q.length = x.S.capN⌝ *
    sbdAssn x.L S' * Assn.list qP q * x.sc.assn * (x.hp ↦ b') * Assn.tank b' R'

set_option maxHeartbeats 4000000 in
theorem muMain_meets {w : ℕ} {p : Program} {f bfsP loopP : ℕ}
    (hp : p.procs[f]? = some (muMain bfsP loopP))
    (hbfs : Meets w p bfsP ((saBfsSpec w).withCost fun x _ => 100 * bfsWork x.2.2.1 [] + 60))
    (hloop : Meets w p loopP ((muLpSpec w).withCost fun x _ =>
      muSum (muF x.S0 x.k x.sc.K) x.q + 40 * x.q.length + 40)) :
    Meets w p f ((muMainSpec w).withCost fun x _ =>
      muTotal x.k x.sc.K x.G + 800 * x.G.edges.card + 200) := by
  sep_enter ⟨G, L, k, S, M, sc, hpP, b, R, q0⟩ with
    hk hSc hcap hAd hMU hK hsc hRT hbR hq0 hqP
  have hVA := hSc.1
  have hV : S.Valid G := hVA.1
  have hadh := hSc.2.1 hV
  have hD := hAd.descP; have hH' := hAd.hdrP
  have hbw := hV.bfsWork_le
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root).symm
  sep_apply (sbd_list_23_eq L).symm
  sep_apply (sbdNodeAssn_unfold L S)
  sep_apply (sbdEdgeAssn_unfold L S)
  sep_apply (bfsAssn_unfold L S).symm
  sep_step from (G, L, S, q0)
  have hqlen : q.length = S.capN := by assumption
  have hnc : n ≤ S.capN := by assumption
  have htop : S.IsTopOrder (q.take n) := by assumption
  have hnE := htop.n_eq (by wr_omega)
  have hcard := hV.card_active_le
  have hsF : muSum (muF S k sc.K) (q.take n) ≤ muTotal k sc.K G := by
    have := muSum_le hVA hadh htop _ _ _ fun t ht => muF_le (k := k) (K := sc.K) hV ht
    unfold muTotal; exact this
  have hsU : muSum (muFU S sc.K) (q.take n) ≤ muTotalU k sc.K G := by
    have := muSum_le hVA hadh htop _ _ _ fun t ht => muFU_le (K := sc.K) hV ht
    unfold muTotalU; simpa using this
  have hsT : muSum (muFT S k) (q.take n) ≤ muTotalT k G := by
    have := muSum_le hVA hadh htop _ _ _ fun t ht => muFT_le (k := k) hV ht
    unfold muTotalT; exact this
  have hMs : ∀ y ∈ q.take n, S.nIsLeaf.getD y 0 = 0 → S.nSize.getD y 0 ≤ M := by
    intro y hy hyl
    have hya := (htop.mem_iff y).mp hy
    have h1 := saF_le_total hVA hadh (mem_activeSet.mpr hya)
    have h2 : saF S y = S.nSize.getD y 0 := by unfold saF; simp only [hyl, ↓reduceIte]
    have h3 : 3 * (2 * k + 1) * G.edges.card ≤ muTotalU k sc.K G := by
      unfold muTotalU
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by wr_omega))
    wr_omega
  have htl : (q.take n).length = n := by rw [List.length_take]; wr_omega
  sep_apply (bfsAssn_unfold L S)
  sep_apply (sbdEdgeAssn_unfold L S).symm
  sep_apply (sbdNodeAssn_unfold L S).symm
  sep_apply (sbdAssn_unfold L S).symm
  sep_apply (list_split qP (xs := q) (h := n) (by wr_omega))
  have hqP' : qP + (q.take n).length < 2 ^ w := by wr_omega
  sep_step from (⟨G, L, k, S, q.take n, M, sc, hpP, b, R⟩ : MuLpIn)
  have hRes2 : DwRes L w S M S' :=
    (‹DwRes L w S (muSum (muFU S sc.K) (List.take n q)) S'›).mono (by wr_omega)
  sep_apply (list_join qP (xs := q.take n) (ys := q.drop n) htl)
  sep_run

end MinorDecomp

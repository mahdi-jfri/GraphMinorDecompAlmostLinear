module

public import MinorDecomp.Lean.Thm12Stages
public import MinorDecomp.Lean.Thm12TorsoMath
public import MinorDecomp.Lean.Thm12VMap
public import MinorDecomp.Lean.LocalSearchWl
public import MinorDecomp.Lean.UnbrLeanTop

/-!
# One torso: its primal graph and Main Lemma 4.9 (for Theorem 1.2)

In the proof of Theorem 1.2, Korhonen computes, for each internal node
`t`, the primal graph `P(torso(t))` from `torso(t)`, and a `k`-lean tree decomposition of it by
Main Lemma 4.9. The program `thTorso` does this for one node `t`:

1. `thCollect` lists the arena hyperedges of `torso(t)`;
2. `lsPrimal` builds the primal graph `H` of these hyperedges, with its vertices numbered
   `0, …, n - 1`, and its incidence lists;
3. `simpleShadow` removes the repeated edges of `H`, which gives the simple graph `Pt`;
4. `thVMap` writes the map `vMap` from the vertices of `Pt` to the vertices of `G`, and
   `hgClearMarks` clears the marks that `lsPrimal` left in the arena;
5. Main Lemma 4.9 (`ml49`) computes a `k`-lean tree decomposition `D` of `Pt`. By Claim
   `themainalgklean:claimunb` (`isUnbreakable_of_primal_copy`), `Pt` is `(s + k, k)`-unbreakable
   when `torso(t)` is `(s, k)`-unbreakable.

It writes the record `(|V(Pt)|, vMap, D)` of Main Lemma 4.8 and its row of four words. Each arena
hyperedge has at most `K = k + 1` vertices (`card_arena_inc_le`), so all work areas are bounded in
terms of `K`, the degree `a` of `t`, and the rate `Q` of Main Lemma 4.9 (`Ml49Rate`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

open SBDState

/-- **The rates `Q` and `Qc` of Main Lemma 4.9** at `s` and `k`: for a simple graph with `n`
vertices and `m ≤ n²` edges, the output rooms and the work area of `ml49` are at most `Q (n + 1)` or
`Q (n + m + 1)`, its cost is at most `Qc (n + m + 1)`, and the word facts of `ml49` hold when
`Q (n + m + 1)` fits in a word. The program computes `Q` to size its areas; `Qc` only bounds the
time. -/
def Ml49Rate (w s k Q Qc : ℕ) : Prop :=
  ∀ n m, m ≤ n * n → ml49Lb n s k ≤ Q * (n + 1) ∧ ml49Le n s k ≤ Q * (n + 1) ∧
    ml49Z n m s k ≤ Q * (n + m + 1) ∧ ml49Cost n m s k ≤ Qc * (n + m + 1) ∧
    (Q * (n + m + 1) < 2 ^ w → Ml49Words w n s k)

/-- The words that `thTorso` uses for a node of degree `a`: the hyperedges, the buffers of
`lsPrimal`, its tank, the tank of `simpleShadow`, the map, the two output areas of `ml49` and its
work area. Here `K = k + 1` bounds the size of the hyperedges. -/
def thTorsoX (k Q a : ℕ) : ℕ :=
  a + (k + 1) * a + (k + 1) * a + 2 + (2 + 2 * ((k + 1) * ((k + 1) * a))) +
    ((k + 1) * a + 1 + 4 * ((k + 1) * ((k + 1) * a))) +
    (2 + 3 * ((k + 1) * ((k + 1) * a)) + (k + 1) * a) + (k + 1) * a +
    Q * ((k + 1) * a + 1) + Q * ((k + 1) * a + 1) +
    Q * ((k + 1) * a + (k + 1) * ((k + 1) * a) + 1)

/-- The cost of `thTorso` for a node of degree `a`. -/
def thTorsoCost (k Q Qc a : ℕ) : ℕ :=
  thTorsoX k Q a + Qc * ((k + 1) * a + (k + 1) * ((k + 1) * a) + 1) + 350 * ((k + 2) * (k + 2) * a + 1) +
    simpleShadowCost ((k + 1) * a) ((k + 1) * ((k + 1) * a)) + 130 * ((k + 1) * a) + 1500

/-- **One torso.** List the arena hyperedges of `torso(t)`, build the simple primal graph `Pt` of
them, write the map of its vertices, run Main Lemma 4.9 with `s` on `Pt`, and write the row
`(|V(Pt)|, vP, bP, eP)` of the record at `rowP`. Returns the end of the area of `t`. -/
wram_def thTorso (colP primP shP vmP ml49P clrP : ℕ)
    (hgD, nHeadP, hNextP, hTorsoEP, vGlobP, k, s, Q, t, a, cur, rowP) {
  z := colP(nHeadP, hNextP, hTorsoEP, t, cur)
  K := k + 1
  ka := K * a
  kka := K * ka
  vOutP := cur + a
  bdOutP := vOutP + ka
  hdr := bdOutP + ka
  gBuf := hdr + 2
  tankP := gBuf + 2 + 2 * kka
  h2 := primP(hgD, cur, a, vOutP, bdOutP, hdr, gBuf, tankP)
  n := mem[hdr]
  m := mem[gBuf + 1]
  sh := tankP + (ka + 1 + 4 * kka)
  z := shP(tankP, tankP + n + 1, tankP + n + 1 + (m + m), n, m, sh)
  m2 := mem[sh + 1]
  vP := sh + (2 + 3 * kka + ka)
  z := vmP(vOutP, vGlobP, n, vP)
  z := clrP(hgD, vOutP, n)
  lb := Q * (ka + 1)
  ob := vP + ka
  oe := ob + lb
  W := oe + lb
  z := ml49P(sh, n, m2, s, k, W, ob, oe)
  mem[rowP] := n
  mem[rowP + 1] := vP
  mem[rowP + 2] := ob
  mem[rowP + 3] := oe
  return W + Q * (ka + kka + 1)
}

/-- The input of `thTorso`: the hypergraph, the store, `k`, the bound `s` on the torsos, the rate
`Q`, and the node `t`. -/
structure ThTorsoIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  s : ℕ
  Q : ℕ
  Qc : ℕ
  S : SBDState
  t : ℕ

/-- The spec of `thTorso`. Pre: the store is the output of Main Lemma 4.7 with `(s, k)`-unbreakable
torsos, `G` has rank at most `2`, `Q` is a rate of Main Lemma 4.9 at `s + k` and `k`, `t` is an
internal node, and the area at `cur` is clear. Post: the store is unchanged, and a right record of
`t` for Main Lemma 4.8 lies in the area, with its row at `rowP`. -/
def thTorsoSpec (w : ℕ) : Spec ThTorsoIn where
  pre := fun x args => ⨆ (cur : ℕ) (rowP : ℕ),
    ⌜args = [x.L.hgL.descP, x.L.nEdgeHeadP, x.L.hNextP, x.L.hTorsoEP, x.L.vGlobP, x.k,
        x.s + x.k, x.Q, x.t, (x.S.nodeHalfEdges x.t).length, cur, rowP] ∧
      1 ≤ x.k ∧ 1 ≤ x.Q ∧ x.G.rank ≤ 2 ∧ Ml49Rate w (x.s + x.k) x.k x.Q x.Qc ∧
      ML47Post x.G x.k x.s x.S ∧ x.t < x.S.capN ∧ x.S.IsIntNode x.t ∧ x.L.AddrsOk x.S w ∧
      cur + thTorsoX x.k x.Q (x.S.nodeHalfEdges x.t).length < 2 ^ w ∧ rowP + 4 < 2 ^ w⌝ *
    sbdAssn x.L x.S * Assn.free cur (thTorsoX x.k x.Q (x.S.nodeHalfEdges x.t).length) *
      Assn.list rowP [0, 0, 0, 0]
  post := fun x args r => ⨆ (cur : ℕ) (rowP : ℕ) (T : TorsoLean),
    ⌜args = [x.L.hgL.descP, x.L.nEdgeHeadP, x.L.hNextP, x.L.hTorsoEP, x.L.vGlobP, x.k,
        x.s + x.k, x.Q, x.t, (x.S.nodeHalfEdges x.t).length, cur, rowP] ∧
      r = cur + thTorsoX x.k x.Q (x.S.nodeHalfEdges x.t).length ∧
      (∀ (hVA : x.S.ValidAdh x.G) (tN : x.S.ActiveNode), tN.1 = x.t →
        2 ≤ x.S.activeTree.degree tN → T.Ok (hVA.1.toSBD.torso tN) x.k) ∧
      T.AddrsOk w ∧ T.size ≤ thTorsoX x.k x.Q (x.S.nodeHalfEdges x.t).length⌝ *
    sbdAssn x.L x.S * T.assn * Assn.list rowP [T.Pt.n, T.vP, T.bP, T.eP] * Assn.gc

private lemma tt_free_two (a : ℕ) : Assn.free a 2 = (a ↦ 0) * (a + 1 ↦ 0) := by
  simp [Assn.free, Assn.list_cons]

/-- The area of `thTorso` after the hyperedges, cut into its parts. -/
private lemma tt_carve {cur a k Q ka kka vO bO hd gB tk sh vP ob oe W : ℕ}
    (eka : ka = (k + 1) * a) (ekka : kka = (k + 1) * ka) (e1 : vO = cur + a) (e2 : bO = vO + ka)
    (e3 : hd = bO + ka) (e4 : gB = hd + 2) (e5 : tk = gB + 2 + 2 * kka)
    (e6 : sh = tk + (ka + 1 + 4 * kka)) (e7 : vP = sh + (2 + 3 * kka + ka)) (e8 : ob = vP + ka)
    (e9 : oe = ob + Q * (ka + 1)) (e10 : W = oe + Q * (ka + 1)) :
    Assn.free (cur + a) (thTorsoX k Q a - a) =
      Assn.free vO ka * Assn.free bO ka * ((hd ↦ 0) * (hd + 1 ↦ 0)) *
      ((gB ↦ 0) * (gB + 1 ↦ 0)) * Assn.free (gB + 2) (2 * kka) *
      Assn.free tk (ka + 1 + 4 * kka) * Assn.free sh (2 + 3 * kka + ka) * Assn.free vP ka *
      Assn.free ob (Q * (ka + 1)) * Assn.free oe (Q * (ka + 1)) *
      Assn.free W (Q * (ka + kka + 1)) := by
  have hX : thTorsoX k Q a = a + (ka + ka + 2 + 2 + 2 * kka + (ka + 1 + 4 * kka) +
      (2 + 3 * kka + ka) + ka + Q * (ka + 1) + Q * (ka + 1) + Q * (ka + kka + 1)) := by
    subst eka ekka; unfold thTorsoX; ring
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  rw [hX, Nat.add_sub_cancel_left, ← tt_free_two, ← tt_free_two]
  simp only [Assn.free_add', ← Nat.add_assoc, mul_assoc]

/-- The sum of `f` over a list is at most its length times a bound on `f`. -/
private lemma tt_sum_le {l : List ℕ} {f : ℕ → ℕ} {c : ℕ} (h : ∀ e ∈ l, f e ≤ c) :
    (l.map f).sum ≤ c * l.length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h e List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem e hx)
    rw [Nat.mul_succ]; wr_omega

private lemma tt_row (r a b c d : ℕ) :
    Assn.list r [a, b, c, d] = (r ↦ a) * (r + 1 ↦ b) * (r + 2 ↦ c) * (r + 3 ↦ d) := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]

/-- A list that runs past `ob + Lb` overlaps any list that starts at `ob + Lb`. -/
private lemma tt_bot {ob Lb : ℕ} {L L' : List ℕ} (hL : Lb < L.length) (hL' : L' ≠ []) :
    Assn.list ob L * Assn.list (ob + Lb) L' = ⊥ := by
  obtain ⟨y, r', rfl⟩ : ∃ y r', L' = y :: r' := by
    cases L' with
    | nil => exact absurd rfl hL'
    | cons y r' => exact ⟨y, r', rfl⟩
  obtain ⟨x, r, hr⟩ : ∃ x r, L.drop Lb = x :: r := by
    cases hd : L.drop Lb with
    | nil => rw [List.drop_eq_nil_iff] at hd; wr_omega
    | cons x r => exact ⟨x, r, rfl⟩
  rw [← List.take_append_drop Lb L, Assn.list_append, hr, Assn.list_cons, Assn.list_cons,
    List.length_take, Nat.min_eq_left hL.le]
  calc Assn.list ob (List.take Lb L) * ((ob + Lb ↦ x) * Assn.list (ob + Lb + 1) r) *
        ((ob + Lb ↦ y) * Assn.list (ob + Lb + 1) r')
      = ((ob + Lb ↦ x) * (ob + Lb ↦ y)) * (Assn.list ob (List.take Lb L) *
          Assn.list (ob + Lb + 1) r * Assn.list (ob + Lb + 1) r') := by ac_rfl
    _ = ⊥ := by rw [Assn.pointsTo_mul_pointsTo_same, Assn.bot_mul]

/-- The output of Main Lemma 4.9 fits in its room, since the next list starts right after it. -/
private lemma tt_room {ob Lb : ℕ} {L L' : List ℕ} (hL' : L' ≠ []) :
    Assn.list ob L * Assn.list (ob + Lb) L' ≤
      ⌜L.length ≤ Lb⌝ * (Assn.list ob L * Assn.list (ob + Lb) L') := by
  by_cases hL : L.length ≤ Lb
  · exact Assn.le_pure_mul hL le_rfl
  · rw [tt_bot (by wr_omega) hL']; exact bot_le

/-- The same, when a block of at least one word starts right after it. -/
private lemma tt_room_block {ob Lb n : ℕ} {L : List ℕ} (hn : n ≠ 0) :
    Assn.list ob L * Assn.block (ob + Lb) n ≤
      ⌜L.length ≤ Lb⌝ * (Assn.list ob L * Assn.block (ob + Lb) n) := by
  by_cases hL : L.length ≤ Lb
  · exact Assn.le_pure_mul hL le_rfl
  · rw [Assn.block, Assn.mul_iSup]
    refine Assn.iSup_le_iff'.mpr fun l => ?_
    rw [mul_left_comm]
    refine Assn.pure_mul_le.mpr fun hl => ?_
    rw [tt_bot (by wr_omega) (by rintro rfl; simp at hl; wr_omega)]
    exact bot_le

set_option maxHeartbeats 2000000 in
theorem thTorso_meets {w : ℕ} {p : Program} {f colP primP shP vmP ml49P clrP : ℕ}
    (hp : p.procs[f]? = some (thTorso colP primP shP vmP ml49P clrP))
    (hcol : Meets w p colP ((thCollectSpec w).withCost fun x _ =>
      50 * (x.S.nodeHalfEdges x.t).length + 30))
    (hprim : Meets w p primP ((lsPrimalSpec w).withCost fun x _ =>
      350 * lsCliqWork x.2.1.toHGraph x.2.2.1 + 800))
    (hsh : Meets w p shP ((simpleShadowSpec w).withCost fun x _ =>
      simpleShadowCost x.1.n x.1.m))
    (hvm : Meets w p vmP ((thVMapSpec w).withCost fun x _ => 40 * x.2.2 + 30))
    (h49 : Meets w p ml49P ((ml49Spec w).withCost fun x _ => ml49Cost x.G.n x.G.m x.s x.k))
    (hclr : Meets w p clrP ((hgClearMarksSpec w).withCost fun x _ => 40 * x.2.2.2.2 + 40)) :
    Meets w p f ((thTorsoSpec w).withCost fun x _ =>
      thTorsoCost x.k x.Q x.Qc (x.S.nodeHalfEdges x.t).length) := by
  sep_enter ⟨G, L, k, s, Q, Qc, S, t⟩ with hk hQ hr hrate hpost htc hint hAd hcur hrow
  obtain ⟨hVA, hSmall, hUnb⟩ := hpost
  have hV := hVA.1
  wr_set a := (S.nodeHalfEdges t).length with ha
  let tN : S.ActiveNode := ⟨t, htc, hint.1⟩
  have ht : 2 ≤ S.activeTree.degree tN := hV.two_le_degree' tN hint.2
  have ha3 : 3 ≤ a := by
    have := three_le_nDeg hV htc hint.1 hint.2
    rw [← (hV.node_dll t htc hint.1).2.1] at this; exact this
  have hka1 : k + 1 ≤ (k + 1) * a := Nat.le_mul_of_pos_right _ (by wr_omega)
  -- The hyperedges of `torso(t)`.
  have hX : thTorsoX k Q a = a + (thTorsoX k Q a - a) := by unfold thTorsoX; wr_omega
  rw [hX, Assn.free_add']
  simp only [Assn.free]
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbdNodeAssn_unfold L S)
  sep_apply (sbdEdgeAssn_unfold L S)
  sep_apply (thCollectAssn_unfold L S).symm
  have hact : S.nActive.getD t 0 = 1 := hint.1
  sep_step from (⟨G, L, S, t, List.replicate a 0⟩ : ThCollectIn)
  have hA : A = S.torsoArena t := by
    have hl : A.length = (S.torsoArena t).length := by
      rw [length_torsoArena]; simpa using h_2
    rw [← h_1, ← hl, List.take_length]
  subst hA
  clear hcol
  -- The sizes of the hyperedges.
  have hcard : ∀ e ∈ S.torsoArena t, (S.hg.toHGraph.inc e).card ≤ k + 1 := fun e he =>
    card_arena_inc_le hVA hk hSmall hr tN ht (List.mem_toFinset.mpr he)
  have hsumI : lsSumInc S.hg.toHGraph (S.torsoArena t) ≤ (k + 1) * a := by
    have := tt_sum_le hcard; rwa [length_torsoArena] at this
  have hsumS : lsSumSq S.hg.toHGraph (S.torsoArena t) ≤ (k + 1) * ((k + 1) * a) := by
    have := tt_sum_le (f := fun e => lsSq (S.hg.toHGraph.inc e).card) (c := (k + 1) * (k + 1))
      (fun e he => Nat.mul_le_mul (hcard e he) (hcard e he))
    rw [length_torsoArena] at this; unfold lsSumSq; rw [← mul_assoc]; exact this
  have hcliq : lsCliqWork S.hg.toHGraph (S.torsoArena t) ≤ (k + 2) * (k + 2) * a + 1 := by
    have := lsCliqWork_le_rank S.hg.toHGraph (S.torsoArena t) hcard
    rwa [length_torsoArena] at this
  have hcur' := hcur
  unfold thTorsoX at hcur'
  sep_step
  sep_step; subst hka
  sep_step; subst hkka
  iterate 5 sep_step
  -- The work areas.
  wr_set ka := (k + 1) * a with hka
  wr_set kka := (k + 1) * ka with hkka
  sep_apply (show Assn.list (cur + a) (List.replicate (thTorsoX k Q a - a) 0) =
    Assn.free (cur + a) (thTorsoX k Q a - a) from rfl)
  sep_apply (tt_carve (cur := cur) (a := a) (k := k) (Q := Q) (ka := ka) (kka := kka)
    (vO := cur + a) (bO := bdOutP) (hd := hdr) (gB := hdr + 2) (tk := tankP)
    (sh := tankP + (ka + 1 + 4 * kka)) (vP := tankP + (ka + 1 + 4 * kka) + (2 + 3 * kka + ka))
    (ob := tankP + (ka + 1 + 4 * kka) + (2 + 3 * kka + ka) + ka)
    (oe := tankP + (ka + 1 + 4 * kka) + (2 + 3 * kka + ka) + ka + Q * (ka + 1))
    (W := tankP + (ka + 1 + 4 * kka) + (2 + 3 * kka + ka) + ka + Q * (ka + 1) + Q * (ka + 1))
    rfl rfl rfl hbdOutP hhdr rfl htankP rfl rfl rfl rfl rfl)
  -- The primal graph of the hyperedges (`lsPrimal`).
  th_tank tankP (ka + 1 + 4 * kka)
  sep_apply (show Assn.tank tankP (ka + 1 + 4 * kka) =
    Assn.tank tankP ((List.map (fun e => (S.hg.toHGraph.inc e).card) (S.torsoArena t)).sum + 1 +
      4 * (List.map (fun e => lsSq (S.hg.toHGraph.inc e).card) (S.torsoArena t)).sum +
      (ka + 1 + 4 * kka - (lsSumInc S.hg.toHGraph (S.torsoArena t) + 1 +
        4 * lsSumSq S.hg.toHGraph (S.torsoArena t)))) by
      congr 1; simp only [lsSumInc, lsSumSq] at hsumI hsumS ⊢; wr_omega)
  sep_apply (thCollectAssn_unfold L S)
  sep_apply (sbdArenaAssn_unfold L S)
  simp only [Assn.free]
  have hhgV := hV.hg_valid
  have hndA := torsoArena_nodup hV tN ht
  have hAe : ∀ e ∈ S.torsoArena t, e ∈ S.hg.toHGraph.edges := fun e he =>
    torsoArena_mem_edges hV tN ht he
  have hlenA := length_torsoArena S t
  have hrI : (List.map (fun e => (S.hg.toHGraph.inc e).card) (S.torsoArena t)).sum ≤ ka := hsumI
  have hrS : (List.map (fun e => lsSq (S.hg.toHGraph.inc e).card) (S.torsoArena t)).sum ≤ kka :=
    hsumS
  have hAd1 := hAd.hgDescP
  have hAd2 := hAd.hgVDegP
  have hAd3 := hAd.hgVMarkP
  have hAd4 := hAd.hgEIncHeadP
  have hAd5 := hAd.hgIncVP
  have hAd6 := hAd.hgEiNextP
  sep_step from (L.hgL, S.hg, S.torsoArena t, List.replicate ka 0, List.replicate ka 0,
    List.replicate (2 * kka) 0, ka + 1 + 4 * kka - (lsSumInc S.hg.toHGraph (S.torsoArena t) + 1 +
      4 * lsSumSq S.hg.toHGraph (S.torsoArena t)))
  -- The primal graph `H` and its sizes.
  clear hprim
  wr_set H := lsPrimalGraph S.hg vMark (S.torsoArena t) vLen with hH
  have hout : LsPrimalOut S.hg (S.torsoArena t) (List.replicate ka 0) vOut' (List.replicate ka 0)
      bdOut' vMark vLen bdLen := h_6
  have hHn : H.n = vLen := rfl
  have hvL : vLen ≤ ka := by
    have := hout.vLen_le; simpa using this
  have hHm : H.m ≤ kka := hout.m_le.trans hrS
  have hHv : H.IsValid := hout.primal.valid
  sep_apply (ls_encode_split (hdr + 2) H)
  sep_step
  sep_step
  sep_step
  -- The simple graph `Pt` (`simpleShadow`).
  th_tank (tankP + (ka + 1 + 4 * kka)) (2 + 3 * kka + ka)
  sep_apply (show Assn.tank (tankP + (ka + 1 + 4 * kka)) (2 + 3 * kka + ka) =
    Assn.tank (tankP + (ka + 1 + 4 * kka))
      (1 + 1 + (H.m + H.m) + H.m + H.n + (2 + 3 * kka + ka - (2 + 3 * H.m + H.n))) by
      congr 1; wr_omega)
  sep_step from (H, 2 + 3 * kka + ka - (2 + 3 * H.m + H.n))
  subst hsh_1
  clear hsh
  sep_apply (show simpleShadowAssn (tankP + (ka + 1 + 4 * kka)) H =
      ⨆ (Gs : Graph) (origE : List ℕ),
        ⌜IsSimpleShadow H Gs origE ∧ Gs.m ≤ H.m⌝ *
        Assn.list (tankP + (ka + 1 + 4 * kka)) Gs.encode *
        Assn.block (tankP + (ka + 1 + 4 * kka) + 1 + 1 + (Gs.m + Gs.m)) (H.m + H.m - (Gs.m + Gs.m)) *
        Assn.list (tankP + (ka + 1 + 4 * kka) + 1 + 1 + (H.m + H.m)) origE *
        Assn.block (tankP + (ka + 1 + 4 * kka) + 1 + 1 + (H.m + H.m) + Gs.m) (H.m - Gs.m) *
        Assn.block (tankP + (ka + 1 + 4 * kka) + 1 + 1 + (H.m + H.m) + H.m) H.n from rfl)
  have hGs : IsSimpleShadow H Gs origE := by assumption
  have hGsm : Gs.m ≤ H.m := by assumption
  have hGsn : Gs.n = H.n := hGs.1
  have hGsS : Gs.IsSimple := hGs.2.1
  have hGsA : Gs.adj = H.adj := hGs.2.2.1
  sep_apply (ls_encode_split (tankP + (ka + 1 + 4 * kka)) Gs)
  sep_step
  sep_step
  subst hvP
  -- The map of the vertices (`thVMap`), and the marks cleared (`hgClearMarks`).
  have hvO : vOut'.length = ka := by rw [hout.len_vOut, List.length_replicate]
  have hinS : ∀ v ∈ vOut'.take vLen, v < S.hg.capV := fun v hv =>
    ls_lt_capV_of_mem_edgeVerts hhgV hAe (hout.v_set ▸ List.mem_toFinset.mpr hv)
  have hmemT : ∀ i < vLen, vOut'.getD i 0 ∈ vOut'.take vLen := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    exact List.mem_iff_getElem.mpr ⟨i, by simp; wr_omega, by simp⟩
  have hlt : ∀ i < vLen, vOut'.getD i 0 < S.vGlob.length := fun i hi => by
    rw [hV.len_vGlob]; exact hinS _ (hmemT i hi)
  have hvG := hAd.vGlobP
  rw [← hV.len_vGlob] at hvG
  sep_apply (show Assn.list (tankP + (ka + 1 + 4 * kka) + (2 + 3 * kka + ka)) (List.replicate ka 0) =
      Assn.list (tankP + (ka + 1 + 4 * kka) + (2 + 3 * kka + ka)) (List.replicate vLen 0) *
      Assn.list (tankP + (ka + 1 + 4 * kka) + (2 + 3 * kka + ka) + vLen)
        (List.replicate (ka - vLen) 0) by
    rw [← list_replicate_split, Nat.add_sub_cancel' hvL])
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step from (vOut', S.vGlob, vLen)
  have hmO := hout.mark_out
  have hlM := hout.len_vMark
  sep_step from (L.hgL, S.hg, vMark, vOut', vLen)
  -- Main Lemma 4.9 on `Pt`. We drop the facts that the later steps do not use, so that each
  -- `omega` of `sep_step` runs on a small context.
  clear hvm hclr hX h_1 h_2 hcard hAe hndA hlenA hrI hrS hsumI hsumS h_3 h_4 h_5 hh2 hz
    hinS hmemT hlt hmO hlM hAd1 hAd2 hAd3 hAd4 hAd5 hAd6 hact hhgV h h_7 hka1 hvG hSmall hr
  iterate 4 sep_step
  have hGm2 : Gs.m ≤ Gs.n * Gs.n := Graph.m_le_sq_of_isSimple hGsS
  obtain ⟨hR1, hR2, hR3, hR4, hR5⟩ := hrate Gs.n Gs.m hGm2
  have hnk : Gs.n ≤ ka := by wr_omega
  have hmk : Gs.m ≤ kka := by wr_omega
  have hQ1 : Q * (Gs.n + 1) ≤ Q * (ka + 1) := Nat.mul_le_mul_left _ (by wr_omega)
  have hQ2 : Q * (Gs.n + Gs.m + 1) ≤ Q * (ka + kka + 1) := Nat.mul_le_mul_left _ (by wr_omega)
  have hQc2 : Qc * (Gs.n + Gs.m + 1) ≤ Qc * (ka + kka + 1) := Nat.mul_le_mul_left _ (by wr_omega)
  have hWords := hR5 (by unfold thTorsoX at hcur; wr_omega)
  have hZ1 : 1 ≤ ml49Z Gs.n Gs.m (s + k) k := by
    unfold ml49Z; split_ifs
    · unfold mlI; wr_omega
    · unfold mlSmallZ; wr_omega
  have hcopy := torso_copy hVA tN ht (H := H) hout.primal (Pt := Gs)
    (vMap := thVMapList vOut' S.vGlob vLen) hGsn hGsA
    (fun i hi => getD_thVMapList vOut' S.vGlob (by wr_omega))
  have hGsU : Gs.IsUnbreakable (s + k) k :=
    isUnbreakable_of_primal_copy hcopy.1 hcopy.2.1 hcopy.2.2 (hUnb tN ht)
  sep_apply (ls_encode_split (tankP + (ka + 1 + 4 * kka)) Gs).symm
  sep_apply (show Assn.list (tankP + (ka + 1 + 4 * kka) + (2 + 3 * kka + ka) + ka + Q * (ka + 1) +
        Q * (ka + 1)) (List.replicate (Q * (ka + kka + 1)) 0) =
      Assn.list (tankP + (ka + 1 + 4 * kka) + (2 + 3 * kka + ka) + ka + Q * (ka + 1) +
        Q * (ka + 1)) (List.replicate (ml49Z Gs.n Gs.m (s + k) k) 0) *
      Assn.list (tankP + (ka + 1 + 4 * kka) + (2 + 3 * kka + ka) + ka + Q * (ka + 1) +
        Q * (ka + 1) + ml49Z Gs.n Gs.m (s + k) k)
        (List.replicate (Q * (ka + kka + 1) - ml49Z Gs.n Gs.m (s + k) k) 0) by
    rw [← list_replicate_split, Nat.add_sub_cancel' (by wr_omega)])
  have hvG' : vLen = Gs.n := by wr_omega
  sep_step from (⟨Gs, s + k, k, Q * (ka + 1), Q * (ka + 1)⟩ : Ml49Arg)
  clear h49 hrate hR1 hR2 hR3 hR5 hWords hcopy hGsU hUnb hGm2
  -- The output fits in its rooms.
  subst hW hlb
  have hQk : 1 ≤ Q * (ka + 1) := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by wr_omega) (by wr_omega))
  sep_apply (tt_room (ob := ob) (Lb := Q * (ka + 1))
    (L := encLists D.bags ++ List.replicate (Q * (ka + 1) - (encLists D.bags).length) 0)
    (L' := encPairs D.treeEdges ++ List.replicate (Q * (ka + 1) - (encPairs D.treeEdges).length) 0)
    (List.ne_nil_of_length_pos (by simp; wr_omega)))
  sep_apply (tt_room_block (ob := ob + Q * (ka + 1)) (Lb := Q * (ka + 1))
    (L := encPairs D.treeEdges ++ List.replicate (Q * (ka + 1) - (encPairs D.treeEdges).length) 0)
    (n := ml49Z Gs.n Gs.m (s + k) k) (by wr_omega))
  have hbl : (encLists D.bags).length ≤ Q * (ka + 1) := by
    have := ‹(encLists D.bags ++ List.replicate (Q * (ka + 1) - (encLists D.bags).length) 0).length
      ≤ Q * (ka + 1)›
    simp at this; wr_omega
  have hel : (encPairs D.treeEdges).length ≤ Q * (ka + 1) := by
    have := ‹(encPairs D.treeEdges ++
      List.replicate (Q * (ka + 1) - (encPairs D.treeEdges).length) 0).length ≤ Q * (ka + 1)›
    simp at this; wr_omega
  sep_apply (Assn.list_append (a := ob) (l₁ := encLists D.bags)
    (l₂ := List.replicate (Q * (ka + 1) - (encLists D.bags).length) 0))
  sep_apply (Assn.list_append (a := ob + Q * (ka + 1)) (l₁ := encPairs D.treeEdges)
    (l₂ := List.replicate (Q * (ka + 1) - (encPairs D.treeEdges).length) 0))
  -- The record.
  sep_apply (tt_row rowP 0 0 0 0)
  iterate 4 sep_step
  sep_apply (tt_row rowP vLen (tankP + (ka + 1 + 4 * kka) + (2 + 3 * kka + ka)) ob
    (ob + Q * (ka + 1))).symm
  wr_set T : TorsoLean := ⟨Gs, thVMapList vOut' S.vGlob vLen, D,
    tankP + (ka + 1 + 4 * kka) + (2 + 3 * kka + ka), ob, ob + Q * (ka + 1)⟩ with hT
  sep_apply (show Assn.list (tankP + (ka + 1 + 4 * kka) + (2 + 3 * kka + ka))
      (thVMapList vOut' S.vGlob vLen) * Assn.list ob (encLists D.bags) *
      Assn.list (ob + Q * (ka + 1)) (encPairs D.treeEdges) = T.assn from rfl)
  sep_apply (sbdArenaAssn_unfold L S).symm
  sep_apply (sbdEdgeAssn_unfold L S).symm
  sep_apply (sbdNodeAssn_unfold L S).symm
  sep_apply (sbdAssn_unfold L S).symm
  sep_apply (show Assn.list rowP [vLen, tankP + (ka + 1 + 4 * kka) + (2 + 3 * kka + ka), ob,
      ob + Q * (ka + 1)] = Assn.list rowP [T.Pt.n, T.vP, T.bP, T.eP] by rw [hT, h_1])
  -- The facts of the post.
  have hXe : thTorsoX k Q a = a + ka + ka + 2 + (2 + 2 * kka) + (ka + 1 + 4 * kka) +
      (2 + 3 * kka + ka) + ka + Q * (ka + 1) + Q * (ka + 1) + Q * (ka + kka + 1) := by
    rw [hkka, hka]; unfold thTorsoX; ring
  have hCe : thTorsoCost k Q Qc a = thTorsoX k Q a + Qc * (ka + kka + 1) +
      350 * ((k + 2) * (k + 2) * a + 1) +
      simpleShadowCost ka kka + 130 * ka + 1500 := by
    rw [hkka, hka]; rfl
  have haka : a ≤ ka := by rw [hka]; exact Nat.le_mul_of_pos_left _ (by wr_omega)
  have hok : ∀ (hVA' : S.ValidAdh G) (tN' : S.ActiveNode), tN'.1 = t →
      2 ≤ S.activeTree.degree tN' → T.Ok (hVA'.1.toSBD.torso tN') k := by
    intro hVA' tN' h1 h2
    obtain rfl : tN' = tN := Subtype.ext h1
    have hlen : T.vMap.length = H.n := by rw [hT]; simp only; rw [length_thVMapList, h_10]
    exact torsoLean_ok hVA' tN h2 hout.primal (T := T) hGsn hGsA hGsS.1 hlen
      (fun i hi => getD_thVMapList vOut' S.vGlob (by have : i < H.n := hi; wr_omega)) h
  have hTad : T.AddrsOk w := by
    rw [hT]; unfold TorsoLean.AddrsOk; simp only [length_thVMapList]
    rw [hXe] at hcur; wr_omega
  have hTs : T.size ≤ thTorsoX k Q a := by
    rw [hT]; unfold TorsoLean.size TreeDecomp.encode; simp only [List.length_append]
    rw [hXe]; wr_omega
  have hcost : 50 * (S.nodeHalfEdges t).length + 30 + (ka + 1 + 4 * kka) + 51 +
      (350 * lsCliqWork S.hg.toHGraph (S.torsoArena t) + 800) + (2 + 3 * kka + ka) + 31 +
      simpleShadowCost H.n H.m + 37 + (40 * vLen + 30) + 6 + (40 * vLen + 40) + 27 +
      ml49Cost Gs.n Gs.m (s + k) k + 32 + 20 ≤ thTorsoCost k Q Qc a := by
    rw [hCe, hXe, ← ha]; unfold simpleShadowCost; wr_omega
  have hret : ob + Q * (ka + 1) + Q * (ka + 1) + Q * (ka + kka + 1) =
      cur + thTorsoX k Q (S.nodeHalfEdges t).length := by
    rw [← ha, hXe]; wr_omega
  sep_run
  all_goals try sep_entail
  apply Assn.NoDebt.le_gc
  repeat' first
    | apply Assn.NoDebt.mul
    | exact Assn.noDebt_credits (by push_cast; wr_omega)
    | exact Assn.noDebt_list _ _
    | exact Assn.noDebt_pointsTo _ _
    | exact Assn.noDebt_block _ _

end MinorDecomp

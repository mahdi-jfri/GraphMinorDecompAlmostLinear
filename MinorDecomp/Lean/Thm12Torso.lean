module

public import MinorDecomp.Lean.Thm12Stages
public import MinorDecomp.Lean.Thm12TorsoMath
public import MinorDecomp.Lean.Thm12VMap
public import MinorDecomp.Lean.LocalSearchWl
public import MinorDecomp.Lean.UnbrLeanTop
import MinorDecomp.Wram.FastArithHook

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

/-- The part of `sbdAssn` untouched by `thCollect`. -/
@[irreducible] private def ttSbdNoCol (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.descP L.descList *
  Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
  Assn.list L.nActiveP S.nActive * Assn.list L.nIsLeafP S.nIsLeaf *
  Assn.list L.nLeafEdgeP S.nLeafEdge * Assn.list L.nDegP S.nDeg *
  Assn.list L.nSizeP S.nSize * Assn.list L.nParEdgeP S.nParEdge *
  Assn.list L.teActiveP S.teActive * Assn.list L.teAdhHeadP S.teAdhHead *
  Assn.list L.teAdhLenP S.teAdhLen * Assn.list L.hNodeP S.hNode *
  Assn.list L.hOppP S.hOpp * Assn.list L.hEdgeP S.hEdge * Assn.list L.hPrevP S.hPrev *
  sbdAdhAssn L S * sbdArenaAssn L S

private lemma tt_sbd_split_col (L : SBDLayout) (S : SBDState) :
    sbdAssn L S = ttSbdNoCol L S * thCollectAssn L S := by
  rw [ttSbdNoCol.eq_def]
  unfold sbdAssn sbdNodeAssn sbdEdgeAssn thCollectAssn
  ac_rfl

/-- The part of `sbdAssn` untouched by `lsPrimal`, `thVMap`, and `hgClearMarks`. -/
@[irreducible] private def ttSbdNoHg (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.descP L.descList *
  Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
  sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S *
  Assn.list L.eToHP S.eToH * Assn.list L.gMarkP S.gMark

private lemma tt_sbd_split_hg (L : SBDLayout) (S : SBDState) :
    sbdAssn L S = ttSbdNoHg L S * hgAssn L.hgL S.hg * Assn.list L.vGlobP S.vGlob := by
  rw [ttSbdNoHg.eq_def]
  unfold sbdAssn sbdArenaAssn
  ac_rfl

private def ttTail1 (Q ka kka : ℕ) : ℕ :=
  (2 + 3 * kka + ka) + ka + Q * (ka + 1) + Q * (ka + 1) + Q * (ka + kka + 1)

private def ttTail2 (Q ka kka : ℕ) : ℕ :=
  ka + Q * (ka + 1) + Q * (ka + 1) + Q * (ka + kka + 1)

private def ttTail3 (Q ka kka : ℕ) : ℕ :=
  Q * (ka + 1) + Q * (ka + 1) + Q * (ka + kka + 1)

/-- Carve only the `lsPrimal` work areas, keeping the rest in one `Assn.free`. -/
private lemma tt_carve_prim {cur a k Q ka kka vO bO hd gB tk : ℕ}
    (eka : ka = (k + 1) * a) (ekka : kka = (k + 1) * ka) (e1 : vO = cur + a) (e2 : bO = vO + ka)
    (e3 : hd = bO + ka) (e4 : gB = hd + 2) (e5 : tk = gB + 2 + 2 * kka) :
    Assn.free (cur + a) (thTorsoX k Q a - a) =
      Assn.free vO ka * Assn.free bO ka * ((hd ↦ 0) * (hd + 1 ↦ 0)) *
      ((gB ↦ 0) * (gB + 1 ↦ 0)) * Assn.free (gB + 2) (2 * kka) *
      Assn.free tk (ka + 1 + 4 * kka) * Assn.free (tk + (ka + 1 + 4 * kka)) (ttTail1 Q ka kka) := by
  have hX : thTorsoX k Q a = a + (ka + ka + 2 + 2 + 2 * kka + (ka + 1 + 4 * kka) +
      ttTail1 Q ka kka) := by
    subst eka ekka; unfold thTorsoX ttTail1; ring
  subst e1 e2 e3 e4 e5
  rw [hX, Nat.add_sub_cancel_left, ← tt_free_two, ← tt_free_two]
  simp only [Assn.free_add', ← Nat.add_assoc, mul_assoc]

private lemma tt_carve_sh (sh Q ka kka : ℕ) :
    Assn.free sh (ttTail1 Q ka kka) =
      Assn.free sh (2 + 3 * kka + ka) * Assn.free (sh + (2 + 3 * kka + ka)) (ttTail2 Q ka kka) := by
  rw [show ttTail1 Q ka kka = (2 + 3 * kka + ka) + ttTail2 Q ka kka by
    unfold ttTail1 ttTail2; ring, Assn.free_add']

private lemma tt_carve_vp (vP Q ka kka : ℕ) :
    Assn.free vP (ttTail2 Q ka kka) =
      Assn.free vP ka * Assn.free (vP + ka) (ttTail3 Q ka kka) := by
  rw [show ttTail2 Q ka kka = ka + ttTail3 Q ka kka by unfold ttTail2 ttTail3; ring, Assn.free_add']

private lemma tt_carve_ml49 {ob oe W lb Q ka kka z : ℕ}
    (elb : lb = Q * (ka + 1)) (eoe : oe = ob + lb) (eW : W = oe + lb)
    (hz : z ≤ Q * (ka + kka + 1)) :
    Assn.free ob (ttTail3 Q ka kka) =
      Assn.list ob (List.replicate lb 0) * Assn.list oe (List.replicate lb 0) *
      Assn.list W (List.replicate z 0) * Assn.list (W + z) (List.replicate (Q * (ka + kka + 1) - z) 0) := by
  subst elb eoe eW
  rw [show ttTail3 Q ka kka = Q * (ka + 1) + (Q * (ka + 1) + (z + (Q * (ka + kka + 1) - z))) by
    unfold ttTail3; wr_omega]
  simp only [Assn.free_add', ← Nat.add_assoc, mul_assoc]
  rfl

private lemma tt_prim_bounds {cur a k Q ka kka bdOutP hdr tankP B : ℕ}
    (hcur : cur + thTorsoX k Q a < B) (eka : ka = (k + 1) * a) (ekka : kka = (k + 1) * ka)
    (e1 : bdOutP = cur + a + ka) (e2 : hdr = bdOutP + ka) (e3 : tankP = hdr + 2 + 2 + 2 * kka) :
    tankP + (ka + 1 + 4 * kka) + ttTail1 Q ka kka = cur + thTorsoX k Q a ∧
    cur + a < B ∧ cur + a + ka < B ∧ bdOutP + ka < B ∧ hdr + 2 < B ∧
    hdr + 2 + 2 + 2 * kka < B ∧ tankP + (ka + 1 + 4 * kka) < B ∧ a + ka + 2 < B := by
  have hEnd : tankP + (ka + 1 + 4 * kka) + ttTail1 Q ka kka = cur + thTorsoX k Q a := by
    subst e1 e2 e3 eka ekka; unfold thTorsoX ttTail1; ring
  have hB : tankP + (ka + 1 + 4 * kka) + ttTail1 Q ka kka < B := hEnd.symm ▸ hcur
  have h6 : tankP + (ka + 1 + 4 * kka) < B := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hB
  have h5 : hdr + 2 + 2 + 2 * kka < B := e3 ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h6
  have h4 : hdr + 2 < B := Nat.lt_of_le_of_lt (by wr_omega : hdr + 2 ≤ hdr + 2 + 2 + 2 * kka) h5
  have h3 : bdOutP + ka < B := e2 ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h4
  have h2 : cur + a + ka < B := e1 ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h3
  have h1 : cur + a < B := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h2
  have h7 : a + ka + 2 < B := Nat.lt_of_le_of_lt (by subst e1 e2; wr_omega) h4
  exact ⟨hEnd, h1, h2, h3, h4, h5, h6, h7⟩

private lemma tt_tail1_split {sh Q ka kka B : ℕ} (h : sh + ttTail1 Q ka kka < B) :
    sh + (2 + 3 * kka + ka) + ttTail2 Q ka kka = sh + ttTail1 Q ka kka ∧
    sh + (2 + 3 * kka + ka) < B := by
  have he : sh + (2 + 3 * kka + ka) + ttTail2 Q ka kka = sh + ttTail1 Q ka kka := by
    unfold ttTail1 ttTail2; ring
  exact ⟨he, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (he.symm ▸ h)⟩

private lemma tt_tail2_split {vP Q ka kka B : ℕ} (h : vP + ttTail2 Q ka kka < B) :
    vP + ka + ttTail3 Q ka kka = vP + ttTail2 Q ka kka ∧ vP + ka < B := by
  have he : vP + ka + ttTail3 Q ka kka = vP + ttTail2 Q ka kka := by
    unfold ttTail2 ttTail3; ring
  exact ⟨he, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (he.symm ▸ h)⟩

private lemma tt_tail3_bounds {ob oe lb Q ka kka B : ℕ}
    (h : ob + ttTail3 Q ka kka < B) (elb : lb = Q * (ka + 1)) (eoe : oe = ob + lb) :
    oe + lb + Q * (ka + kka + 1) = ob + ttTail3 Q ka kka ∧
    oe + lb + Q * (ka + kka + 1) < B ∧ oe + lb < B ∧ ob + lb < B ∧
    Q * (ka + kka + 1) < B ∧ lb < B := by
  have he : oe + lb + Q * (ka + kka + 1) = ob + ttTail3 Q ka kka := by
    subst elb eoe; unfold ttTail3; ring
  have hB : oe + lb + Q * (ka + kka + 1) < B := he.symm ▸ h
  have h1 : oe + lb < B := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hB
  have h2 : ob + lb < B := eoe ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h1
  have h3 : Q * (ka + kka + 1) < B := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hB
  have h4 : lb < B := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h2
  exact ⟨he, hB, h1, h2, h3, h4⟩

private lemma tt_gc_prim (cur bdOutP hd gB tk' : ℕ) (A bd es rest : List ℕ)
    (vLen bdLen hn hm rem' : ℕ) :
    Assn.list cur A * Assn.list bdOutP bd * (hd ↦ vLen) * (hd + 1 ↦ bdLen) *
      (gB ↦ hn) * (gB + 1 ↦ hm) * Assn.list (gB + 2) es * Assn.list (gB + 2 + (hm + hm)) rest *
      Assn.tank tk' rem' ≤ Assn.gc :=
  ((((((((Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
    (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_tank _ _)

private lemma tt_sh_to_gc (sh : ℕ) (H : Graph) :
    simpleShadowAssn sh H ≤
      ⨆ (Gs : Graph) (origE : List ℕ), ⌜IsSimpleShadow H Gs origE ∧ Gs.m ≤ H.m⌝ *
        Assn.list sh Gs.encode * Assn.gc := by
  refine Assn.iSup_le_iff'.mpr fun Gs => Assn.iSup_le_iff'.mpr fun origE => ?_
  refine Assn.le_iSup_of Gs (Assn.le_iSup_of origE ?_)
  have hnd : (Assn.block (sh + 1 + 1 + (Gs.m + Gs.m)) (H.m + H.m - (Gs.m + Gs.m)) *
      Assn.list (sh + 1 + 1 + (H.m + H.m)) origE *
      Assn.block (sh + 1 + 1 + (H.m + H.m) + Gs.m) (H.m - Gs.m) *
      Assn.block (sh + 1 + 1 + (H.m + H.m) + H.m) H.n).NoDebt :=
    (((Assn.noDebt_block _ _).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_block _ _)).mul (Assn.noDebt_block _ _)
  simpa only [mul_assoc] using Assn.mul_le_mul_of_le
    (le_rfl : (⌜IsSimpleShadow H Gs origE ∧ Gs.m ≤ H.m⌝ * Assn.list sh Gs.encode) ≤ _) hnd.le_gc

private lemma tt_gc_sh (tk sh' rem : ℕ) (H : Graph) :
    Wram.incAssn tk (tk + H.n + 1) (tk + H.n + 1 + (H.m + H.m)) H *
      Assn.tank sh' rem ≤ Assn.gc := by
  have hinc : (Wram.incAssn tk (tk + H.n + 1) (tk + H.n + 1 + (H.m + H.m)) H).NoDebt := by
    rw [Wram.incAssn_eq, Assn.adj]
    exact ((Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)
  exact hinc.mul (Assn.noDebt_tank _ _)

private lemma tt_gc_vout (vOutP vP' : ℕ) (vOut rem : List ℕ) :
    Assn.list vOutP vOut * Assn.list vP' rem ≤ Assn.gc :=
  (Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)

private lemma tt_gc_ml49 (sh ob' oe' W W' z : ℕ) (gEnc padB padE wRem : List ℕ) :
    Assn.list sh gEnc * Assn.list ob' padB * Assn.list oe' padE *
      Assn.block W z * Assn.list W' wRem ≤ Assn.gc :=
  ((((Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_block _ _)).mul
    (Assn.noDebt_list _ _)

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
  sep_apply (tt_sbd_split_col L S)
  have hact : S.nActive.getD t 0 = 1 := hint.1
  sep_step from (⟨G, L, S, t, List.replicate a 0⟩ : ThCollectIn)
  have hA : A = S.torsoArena t := by
    have hl : A.length = (S.torsoArena t).length := by
      rw [length_torsoArena]; simpa using h_2
    rw [← h_1, ← hl, List.take_length]
  subst hA
  clear hcol
  sep_apply (tt_sbd_split_col L S).symm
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
  -- The `lsPrimal` work areas (leaving the rest folded in `ttTail1`).
  wr_set ka := (k + 1) * a with hka
  wr_set kka := (k + 1) * ka with hkka
  obtain ⟨htk_end, hcura_lt, hvo_lt, hbo_lt, hhd_lt, hgb_lt, htk_sh_lt, haka2_lt⟩ :=
    tt_prim_bounds hcur hka hkka hbdOutP hhdr htankP
  have htk_all_lt : tankP + (ka + 1 + 4 * kka) + ttTail1 Q ka kka < 2 ^ w := htk_end.symm ▸ hcur
  sep_apply (show Assn.list (cur + a) (List.replicate (thTorsoX k Q a - a) 0) =
    Assn.free (cur + a) (thTorsoX k Q a - a) from rfl)
  sep_apply (tt_carve_prim (cur := cur) (a := a) (k := k) (Q := Q) (ka := ka) (kka := kka)
    (vO := cur + a) (bO := bdOutP) (hd := hdr) (gB := hdr + 2) (tk := tankP)
    rfl rfl rfl hbdOutP hhdr rfl htankP)
  clear hcur' hbdOutP hhdr htankP
  -- The primal graph of the hyperedges (`lsPrimal`).
  th_tank tankP (ka + 1 + 4 * kka)
  sep_apply (show Assn.tank tankP (ka + 1 + 4 * kka) =
    Assn.tank tankP ((List.map (fun e => (S.hg.toHGraph.inc e).card) (S.torsoArena t)).sum + 1 +
      4 * (List.map (fun e => lsSq (S.hg.toHGraph.inc e).card) (S.torsoArena t)).sum +
      (ka + 1 + 4 * kka - (lsSumInc S.hg.toHGraph (S.torsoArena t) + 1 +
        4 * lsSumSq S.hg.toHGraph (S.torsoArena t)))) by
      congr 1; simp only [lsSumInc, lsSumSq] at hsumI hsumS ⊢; wr_omega)
  sep_apply (tt_sbd_split_hg L S)
  sep_apply (show Assn.free (cur + a) ka = Assn.list (cur + a) (List.replicate ka 0) from rfl)
  sep_apply (show Assn.free bdOutP ka = Assn.list bdOutP (List.replicate ka 0) from rfl)
  sep_apply (show Assn.free (hdr + 2 + 2) (2 * kka) =
    Assn.list (hdr + 2 + 2) (List.replicate (2 * kka) 0) from rfl)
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
  have haka : a ≤ ka := by rw [hka]; exact Nat.le_mul_of_pos_left _ (by wr_omega)
  sep_step from (L.hgL, S.hg, S.torsoArena t, List.replicate ka 0, List.replicate ka 0,
    List.replicate (2 * kka) 0, ka + 1 + 4 * kka - (lsSumInc S.hg.toHGraph (S.torsoArena t) + 1 +
      4 * lsSumSq S.hg.toHGraph (S.torsoArena t)))
  -- The primal graph `H` and its sizes.
  clear hprim hbo_lt hgb_lt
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
  -- Absorb all 9 dead `lsPrimal` atoms into `Assn.gc` and carve `simpleShadow` buffer.
  sep_apply (tt_gc_prim cur bdOutP hdr (hdr + 2) _ (S.torsoArena t) bdOut' (edgeCells H.edges) _
    vLen bdLen H.n H.m _)
  rw [← hsh_1]
  have hsh_end : sh + ttTail1 Q ka kka = cur + thTorsoX k Q a := hsh_1.symm ▸ htk_end
  have hsh_all_lt : sh + ttTail1 Q ka kka < 2 ^ w := hsh_1.symm ▸ htk_all_lt
  obtain ⟨hsh_sp, hsh_lt⟩ := tt_tail1_split hsh_all_lt
  clear htk_end htk_all_lt hsh_1 hhd_lt hcura_lt
  sep_apply (tt_carve_sh sh Q ka kka)
  -- The simple graph `Pt` (`simpleShadow`).
  th_tank sh (2 + 3 * kka + ka)
  sep_apply (show Assn.tank sh (2 + 3 * kka + ka) =
    Assn.tank sh (1 + 1 + (H.m + H.m) + H.m + H.n + (2 + 3 * kka + ka - (2 + 3 * H.m + H.n))) by
      congr 1; wr_omega)
  sep_step from (H, 2 + 3 * kka + ka - (2 + 3 * H.m + H.n))
  clear hsh htk_sh_lt
  sep_apply (tt_sh_to_gc sh H)
  have hGs : IsSimpleShadow H Gs origE := by assumption
  have hGsm : Gs.m ≤ H.m := by assumption
  have hGsn : Gs.n = H.n := hGs.1
  have hGsS : Gs.IsSimple := hGs.2.1
  have hGsA : Gs.adj = H.adj := hGs.2.2.1
  sep_apply (ls_encode_split sh Gs)
  sep_step
  sep_step
  -- Absorb `incAssn` + shadow tank, and carve `vP` buffer.
  sep_apply (tt_gc_sh tankP _ _ H)
  rw [← hvP]
  have hvP_end : vP + ttTail2 Q ka kka = cur + thTorsoX k Q a := by
    rw [hvP, hsh_sp, hsh_end]
  have hvP_all_lt : vP + ttTail2 Q ka kka < 2 ^ w := hvP_end.symm ▸ hcur
  obtain ⟨hvP_sp, hvP_lt⟩ := tt_tail2_split hvP_all_lt
  clear hsh_end hsh_all_lt hsh_sp hvP
  sep_apply (tt_carve_vp vP Q ka kka)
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
  sep_apply (show Assn.free vP ka =
      Assn.list vP (List.replicate vLen 0) * Assn.list (vP + vLen) (List.replicate (ka - vLen) 0) by
    simp only [Assn.free]; rw [← list_replicate_split, Nat.add_sub_cancel' hvL])
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step from (vOut', S.vGlob, vLen)
  have hmO := hout.mark_out
  have hlM := hout.len_vMark
  sep_step from (L.hgL, S.hg, vMark, vOut', vLen)
  -- Refold `sbdAssn L S` and drop `vOut'` + `vP` tail into `Assn.gc` BEFORE `ml49`!
  sep_apply (tt_sbd_split_hg L S).symm
  sep_apply (tt_gc_vout (cur + a) (vP + vLen) vOut' (List.replicate (ka - vLen) 0))
  -- Main Lemma 4.9 on `Pt`.
  clear hvm hclr hX h_1 h_2 hcard hAe hndA hlenA hrI hrS hsumI hsumS h_3 h_4 h_5 hh2 hz
    hinS hmemT hlt hmO hlM hAd1 hAd2 hAd3 hAd4 hAd5 hAd6 hact hhgV h h_7 hka1 hvG hSmall hr hvo_lt
  have hob_end : vP + ka + ttTail3 Q ka kka = cur + thTorsoX k Q a := by rw [hvP_sp, hvP_end]
  have hob_all_lt : vP + ka + ttTail3 Q ka kka < 2 ^ w := hob_end.symm ▸ hcur
  have hlb_pre : Q * (ka + 1) < 2 ^ w := Nat.lt_of_le_of_lt (by unfold ttTail3; wr_omega) hob_all_lt
  have hob_lb_pre : vP + ka + Q * (ka + 1) < 2 ^ w := Nat.lt_of_le_of_lt (by unfold ttTail3; wr_omega) hob_all_lt
  have hoe_lb_pre : vP + ka + Q * (ka + 1) + Q * (ka + 1) < 2 ^ w := Nat.lt_of_le_of_lt (by unfold ttTail3; wr_omega) hob_all_lt
  clear hvP_end hvP_all_lt hvP_sp
  iterate 4 sep_step
  obtain ⟨hml_sp, hml_lt, hoe_lt, hob_lt, hWq_lt, hlb_lt⟩ := tt_tail3_bounds hob_all_lt hlb hoe
  have hret : oe + lb + Q * (ka + kka + 1) = cur + thTorsoX k Q (S.nodeHalfEdges t).length := by
    rw [← ha, hml_sp, hob_end]
  clear hob_end hob_all_lt hlb_pre hob_lb_pre hoe_lb_pre
  have hGm2 : Gs.m ≤ Gs.n * Gs.n := Graph.m_le_sq_of_isSimple hGsS
  obtain ⟨hR1, hR2, hR3, hR4, hR5⟩ := hrate Gs.n Gs.m hGm2
  have hnk : Gs.n ≤ ka := by wr_omega
  have hmk : Gs.m ≤ kka := by wr_omega
  have hQ1 : Q * (Gs.n + 1) ≤ Q * (ka + 1) := Nat.mul_le_mul_left _ (by wr_omega)
  have hQ2 : Q * (Gs.n + Gs.m + 1) ≤ Q * (ka + kka + 1) := Nat.mul_le_mul_left _ (by wr_omega)
  have hQc2 : Qc * (Gs.n + Gs.m + 1) ≤ Qc * (ka + kka + 1) := Nat.mul_le_mul_left _ (by wr_omega)
  have hWords := hR5 (Nat.lt_of_le_of_lt hQ2 hWq_lt)
  have hZ1 : 1 ≤ ml49Z Gs.n Gs.m (s + k) k := by
    unfold ml49Z; split_ifs
    · unfold mlI; wr_omega
    · unfold mlSmallZ; wr_omega
  have hcopy := torso_copy hVA tN ht (H := H) hout.primal (Pt := Gs)
    (vMap := thVMapList vOut' S.vGlob vLen) hGsn hGsA
    (fun i hi => getD_thVMapList vOut' S.vGlob (by wr_omega))
  have hGsU : Gs.IsUnbreakable (s + k) k :=
    isUnbreakable_of_primal_copy hcopy.1 hcopy.2.1 hcopy.2.2 (hUnb tN ht)
  sep_apply (ls_encode_split sh Gs).symm
  sep_apply (tt_carve_ml49 (ob := vP + ka) (oe := oe) (W := oe + lb) hlb hoe rfl
    (le_trans hR3 hQ2))
  have hvG' : vLen = Gs.n := by wr_omega
  sep_step from (⟨Gs, s + k, k, lb, lb⟩ : Ml49Arg)
  clear h49 hrate hR1 hR2 hR3 hR5 hWords hcopy hGsU hUnb hGm2 hml_sp
  -- The output fits in its rooms.
  have hQk : 1 ≤ lb := by rw [hlb]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by wr_omega) (by wr_omega))
  sep_apply (tt_room (ob := vP + ka) (Lb := lb)
    (L := encLists D.bags ++ List.replicate (lb - (encLists D.bags).length) 0)
    (L' := encPairs D.treeEdges ++ List.replicate (lb - (encPairs D.treeEdges).length) 0)
    (List.ne_nil_of_length_pos (by simp; wr_omega)))
  sep_apply (tt_room_block (ob := oe) (Lb := lb)
    (L := encPairs D.treeEdges ++ List.replicate (lb - (encPairs D.treeEdges).length) 0)
    (n := ml49Z Gs.n Gs.m (s + k) k) (by wr_omega))
  have hbl : (encLists D.bags).length ≤ lb := by
    have := ‹(encLists D.bags ++ List.replicate (lb - (encLists D.bags).length) 0).length ≤ lb›
    simp at this; wr_omega
  have hel : (encPairs D.treeEdges).length ≤ lb := by
    have := ‹(encPairs D.treeEdges ++ List.replicate (lb - (encPairs D.treeEdges).length) 0).length ≤ lb›
    simp at this; wr_omega
  sep_apply (Assn.list_append (a := vP + ka) (l₁ := encLists D.bags)
    (l₂ := List.replicate (lb - (encLists D.bags).length) 0))
  sep_apply (Assn.list_append (a := oe) (l₁ := encPairs D.treeEdges)
    (l₂ := List.replicate (lb - (encPairs D.treeEdges).length) 0))
  -- Absorb `Gs.encode`, padding lists, and `ml49` work blocks into `Assn.gc`.
  sep_apply (tt_gc_ml49 sh (vP + ka + (encLists D.bags).length) (oe + (encPairs D.treeEdges).length)
    (oe + lb) (oe + lb + ml49Z Gs.n Gs.m (s + k) k) (ml49Z Gs.n Gs.m (s + k) k) Gs.encode _ _ _)
  -- The record.
  sep_apply (tt_row rowP 0 0 0 0)
  iterate 4 sep_step
  sep_apply (tt_row rowP vLen vP (vP + ka) oe).symm
  wr_set T : TorsoLean := ⟨Gs, thVMapList vOut' S.vGlob vLen, D, vP, vP + ka, oe⟩ with hT
  sep_apply (show Assn.list vP (thVMapList vOut' S.vGlob vLen) * Assn.list (vP + ka) (encLists D.bags) *
      Assn.list oe (encPairs D.treeEdges) = T.assn from rfl)
  sep_apply (show Assn.list rowP [vLen, vP, vP + ka, oe] =
      Assn.list rowP [T.Pt.n, T.vP, T.bP, T.eP] by rw [hT, h_1])
  -- The facts of the post.
  have hXe : thTorsoX k Q a = a + ka + ka + 2 + (2 + 2 * kka) + (ka + 1 + 4 * kka) +
      (2 + 3 * kka + ka) + ka + Q * (ka + 1) + Q * (ka + 1) + Q * (ka + kka + 1) := by
    rw [hkka, hka]; unfold thTorsoX; ring
  have hCe : thTorsoCost k Q Qc a = thTorsoX k Q a + Qc * (ka + kka + 1) +
      350 * ((k + 2) * (k + 2) * a + 1) +
      simpleShadowCost ka kka + 130 * ka + 1500 := by
    rw [hkka, hka]; rfl
  have hok : ∀ (hVA' : S.ValidAdh G) (tN' : S.ActiveNode), tN'.1 = t →
      2 ≤ S.activeTree.degree tN' → T.Ok (hVA'.1.toSBD.torso tN') k := by
    intro hVA' tN' h1 h2
    obtain rfl : tN' = tN := Subtype.ext h1
    have hlen : T.vMap.length = H.n := by rw [hT]; simp only; rw [length_thVMapList, h_10]
    exact torsoLean_ok hVA' tN h2 hout.primal (T := T) hGsn hGsA hGsS.1 hlen
      (fun i hi => getD_thVMapList vOut' S.vGlob (by have : i < H.n := hi; wr_omega)) h
  have hTad : T.AddrsOk w := by
    rw [hT]; unfold TorsoLean.AddrsOk; simp only [length_thVMapList]
    refine ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_left hvL vP) hvP_lt,
      Nat.lt_of_le_of_lt (Nat.add_le_add_left hbl (vP + ka)) hob_lt,
      Nat.lt_of_le_of_lt (Nat.add_le_add_left hel oe) hoe_lt⟩
  have hTs : T.size ≤ thTorsoX k Q a := by
    rw [hT]; unfold TorsoLean.size TreeDecomp.encode; simp only [List.length_append]
    rw [hXe, ← hlb]; wr_omega
  have hcost : 50 * (S.nodeHalfEdges t).length + 30 + (ka + 1 + 4 * kka) + 51 +
      (350 * lsCliqWork S.hg.toHGraph (S.torsoArena t) + 800) + (2 + 3 * kka + ka) + 31 +
      simpleShadowCost H.n H.m + 37 + (40 * vLen + 30) + 6 + (40 * vLen + 40) + 27 +
      ml49Cost Gs.n Gs.m (s + k) k + 32 + 20 ≤ thTorsoCost k Q Qc a := by
    rw [hCe, hXe, ← ha]; unfold simpleShadowCost; wr_omega
  have hkk1 : ka + kka + 1 < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hQ) hWq_lt
  clear * - hret hok hTad hTs hcost hml_lt hWq_lt hkk1 ha h_1 hT
  sep_run

end MinorDecomp

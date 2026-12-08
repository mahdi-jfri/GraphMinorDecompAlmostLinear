module

public import MinorDecomp.Lean.MainLemmaSpecs
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 1.2: Main Lemmas 4.3 to 4.7 on the stored decomposition

The proof of Theorem 1.2 runs Main Lemmas 4.3, 4.4, 4.5, 4.6 and 4.7
one after the other on the superbranch decomposition that Main Lemma 4.2 builds. All of them
change the store in place. This file gives Main Lemmas 4.3 and 4.6 the form of a stage: their
work areas are cut from one zero area (`thDwStage`, `thSaStage`). Then `thStages` runs the five
lemmas, and keeps track of the room of the store with `DwCaps` and `DwRes`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open SBDState

/-! ## Main Lemma 4.6 as a stage -/

/-- Main Lemma 4.6, with its work areas cut from one zero area at `sc`: the order of the nodes
(`capN` words), the buffer of touched vertices (`M` words) and two cells. -/
wram_def thSaStage (saP : ℕ) (descP, k, capN, M, sc) {
  tcP := sc + capN
  o2P := tcP + M
  z := saP(descP, k, sc, tcP, o2P)
  return 0
}

/-- The input of `thSaStage`: the store and the size `M` of the buffer. -/
structure ThSaIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  S : SBDState
  M : ℕ

/-- **Main Lemma 4.6 as a stage.** From `SAPre` to `SADone`, using at most `saBound k G` new
entries of each array of the store. -/
def thSaSpec (w : ℕ) : Spec ThSaIn where
  pre := fun x args => ⨆ sc : ℕ,
    ⌜args = [x.L.descP, x.k, x.S.capN, x.M, sc] ∧ SAPre x.G x.k x.S ∧ x.L.AddrsOk x.S w ∧
      SACaps x.G w x.k x.S x.M ∧ sc + x.S.capN + x.M + 2 < 2 ^ w⌝ *
    sbdAssn x.L x.S * Assn.free sc (x.S.capN + x.M + 2)
  post := fun x args r => ⨆ (sc : ℕ) (S' : SBDState),
    ⌜args = [x.L.descP, x.k, x.S.capN, x.M, sc] ∧ r = 0 ∧ SADone x.G x.k S' ∧
      DwRes x.L w x.S (saBound x.k x.G) S'⌝ *
    sbdAssn x.L S' * Assn.block sc (x.S.capN + x.M + 2)

/-- The three work areas of Main Lemma 4.6 come back as one block. -/
private lemma sa_areas_le (sc capN M : ℕ) {q tc : List ℕ} (hq : q.length = capN)
    (htc : tc.length = M) (b0 b1 : ℕ) :
    Assn.list sc q * Assn.list (sc + capN) tc * (sc + capN + M ↦ b0) *
        (sc + capN + M + 1 ↦ b1) ≤ Assn.block sc (capN + M + 2) := by
  rw [Assn.block_add, Assn.block_add, mul_assoc (Assn.list sc q * _), ← Nat.add_assoc]
  exact Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.list_le_block hq) (Assn.list_le_block htc))
    (cells_le_block_two _ b0 b1)

/-- The zero area of `thSaStage` cut into its three work areas. -/
private lemma sa_free_eq (sc capN M : ℕ) :
    Assn.free sc (capN + M + 2) =
      Assn.list sc (List.replicate capN 0) * Assn.list (sc + capN) (List.replicate M 0) *
        (sc + capN + M ↦ 0) * (sc + capN + M + 1 ↦ 0) := by
  rw [Assn.free_add', Assn.free_add']
  simp only [Assn.free, List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil,
    mul_one, mul_assoc, Nat.add_assoc]

theorem thSaStage_meets {w : ℕ} {p : Program} {f saP : ℕ}
    (hp : p.procs[f]? = some (thSaStage saP))
    (hsa : Meets w p saP ((saMainSpec w).withCost fun x _ =>
      (4200 * x.k + 5500) * x.G.edges.card + 200)) :
    Meets w p f ((thSaSpec w).withCost fun x _ =>
      (4200 * x.k + 5500) * x.G.edges.card + 300) := by
  sep_enter ⟨G, L, k, S, M⟩ with hpre hAd hcap hsc
  sep_apply (sa_free_eq sc S.capN M)
  sep_step
  sep_step
  sep_step from (⟨G, L, k, S, List.replicate S.capN 0, List.replicate M 0⟩ : SAMainIn)
  sep_apply (sa_areas_le sc S.capN M (q := q) (tc := tc') (by assumption)
    (by simpa using ‹tc'.length = (List.replicate M 0).length›) b0 b1)
  sep_run
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | assumption | wr_omega

/-! ## Main Lemma 4.3 as a stage -/

/-- The size of the zero area of `thDwStage`: three arrays indexed by the nodes, sixteen areas
of `M` words, the scratch areas of Lemma 9.4 (`20 k + 10` words) and fourteen cells. -/
def thDwZ (capN M k : ℕ) : ℕ := 3 * capN + 16 * M + 20 * k + 24

/-- Main Lemma 4.3, with its work areas cut from one zero area at `sc`. The argument `nb` is
`2 · 2^{2k}`. -/
wram_def thDwStage (dwP : ℕ) (descP, k, nb, capN, M, sc) {
  psP := sc + capN
  ps2P := psP + capN
  bufP := ps2P + capN
  hpP := bufP + M
  hp2P := hpP + 1 + M
  hp3P := hp2P + 1 + M
  aP := hp3P + 1 + M
  fP := aP + M
  tP := fP + M
  stP := tP + M
  outP := stP + M
  hP := outP + 1 + M
  nodeOutP := hP + 4
  vOutP := nodeOutP + M
  bdOutP := vOutP + M
  gBdOutP := bdOutP + M
  tcP := gBdOutP + M
  moP := tcP + 2 * M
  ohP := moP + M
  o2P := ohP + 2
  om2P := o2P + 2
  cQ := om2P + 2
  vQ := cQ + 2
  bQ := vQ + 4 * k
  gQ := bQ + 4 * k
  tQ := gQ + 4 * k
  mQ := tQ + 8 * k
  oQ := mQ + 2
  o2Q := oQ + 2
  om2Q := o2Q + 2
  mem[hpP] := hpP + 1
  mem[hp2P] := hp2P + 1
  mem[hp3P] := hp3P + 1
  z := dwP(descP, sc, psP, ps2P, bufP, 2 * k, nb, hpP, hp2P, hp3P, aP, fP, tP, stP, outP, hP,
    nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P,
    cQ, vQ, bQ, gQ, tQ, mQ, oQ, o2Q, om2Q)
  return 0
}

/-- The input of `thDwStage`: the store and the size `M` of the work areas. -/
structure ThDwIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  S : SBDState
  M : ℕ

/-- **Main Lemma 4.3 as a stage.** From the output of Main Lemma 4.2 to `DwOut`, using at most
`3 M` new entries of each array of the store, where `M` bounds the work of Lemmas 9.2, 9.4 and
9.9. -/
def thDwSpec (w : ℕ) : Spec ThDwIn where
  pre := fun x args => ⨆ (nb : ℕ) (sc : ℕ),
    ⌜args = [x.L.descP, x.k, nb, x.S.capN, x.M, sc] ∧ nb = 2 * 2 ^ (2 * x.k) ∧ 1 ≤ x.k ∧
      (∃ hVA : x.S.ValidAdh x.G, hVA.1.toSBD.IsUnbreakable (2 * x.k) x.k ∧
        hVA.1.toSBD.adhSize ≤ 2 * x.k) ∧
      3 ≤ x.G.edges.card ∧ DwCaps w x.S (3 * x.M) ∧ dwTotal x.k x.G ≤ x.M ∧
      muTotalU x.k (4 * x.k) x.G ≤ x.M ∧ muTotalT x.k x.G ≤ x.M ∧ x.L.AddrsOk x.S w ∧
      sc + thDwZ x.S.capN x.M x.k < 2 ^ w⌝ *
    sbdAssn x.L x.S * Assn.free sc (thDwZ x.S.capN x.M x.k)
  post := fun x args r => ⨆ (nb : ℕ) (sc : ℕ) (S' : SBDState),
    ⌜args = [x.L.descP, x.k, nb, x.S.capN, x.M, sc] ∧ r = 0 ∧ DwOut x.G x.k S' ∧
      DwRes x.L w x.S (3 * x.M) S'⌝ *
    sbdAssn x.L S' * Assn.gc

/-- Turn the clear cells at place `i` of the list of atoms into a tank, paying `n` credits (as
`SE.ml_tank_at` of `UnbrLeanSolve.lean`). -/
theorem SE.th_tank_at {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} (i a n : ℕ) (hi : Hs[i]? = some (Assn.list a (List.replicate n 0)))
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l (c - (n : ℤ)) (Hs.set i (Assn.tank a n)) s Q) :
    SE w p names l c Hs s Q := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
  unfold SE at h ⊢
  have h1 : Hs = Hs.take i ++ Assn.list a (List.replicate n 0) :: Hs.drop (i + 1) := by
    rw [← hget, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  have h2 : Hs.set i (Assn.tank a n) = Hs.take i ++ Assn.tank a n :: Hs.drop (i + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  have heq : (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) =
      (fun ρ => ⌜ρ = argRegs l⌝ * $ (c - (n : ℤ)) * (Hs.set i (Assn.tank a n)).prod) := by
    funext ρ
    rw [h2]
    conv_lhs => rw [h1]
    rw [List.prod_append, List.prod_cons, List.prod_append, List.prod_cons, Assn.tank, Assn.free]
    have hcr : $ c = $ (c - (n : ℤ)) * $ (n : ℤ) := by
      rw [← Assn.credits_add]; congr 1; wr_omega
    rw [hcr]; ac_rfl
  rwa [heq]

/-- Turn the clear area at `a` of `n` words, wherever it is in the list of atoms, into a tank. -/
macro "th_tank " a:term:max n:term:max : tactic => `(tactic| first
  | refine SE.th_tank_at 0 $a $n rfl ?_ | refine SE.th_tank_at 1 $a $n rfl ?_
  | refine SE.th_tank_at 2 $a $n rfl ?_ | refine SE.th_tank_at 3 $a $n rfl ?_
  | refine SE.th_tank_at 4 $a $n rfl ?_ | refine SE.th_tank_at 5 $a $n rfl ?_
  | refine SE.th_tank_at 6 $a $n rfl ?_ | refine SE.th_tank_at 7 $a $n rfl ?_
  | refine SE.th_tank_at 8 $a $n rfl ?_ | refine SE.th_tank_at 9 $a $n rfl ?_
  | refine SE.th_tank_at 10 $a $n rfl ?_ | refine SE.th_tank_at 11 $a $n rfl ?_
  | refine SE.th_tank_at 12 $a $n rfl ?_ | refine SE.th_tank_at 13 $a $n rfl ?_
  | refine SE.th_tank_at 14 $a $n rfl ?_ | refine SE.th_tank_at 15 $a $n rfl ?_
  | refine SE.th_tank_at 16 $a $n rfl ?_ | refine SE.th_tank_at 17 $a $n rfl ?_
  | refine SE.th_tank_at 18 $a $n rfl ?_ | refine SE.th_tank_at 19 $a $n rfl ?_
  | refine SE.th_tank_at 20 $a $n rfl ?_ | refine SE.th_tank_at 21 $a $n rfl ?_
  | refine SE.th_tank_at 22 $a $n rfl ?_ | refine SE.th_tank_at 23 $a $n rfl ?_
  | refine SE.th_tank_at 24 $a $n rfl ?_ | refine SE.th_tank_at 25 $a $n rfl ?_
  | refine SE.th_tank_at 26 $a $n rfl ?_ | refine SE.th_tank_at 27 $a $n rfl ?_
  | refine SE.th_tank_at 28 $a $n rfl ?_ | refine SE.th_tank_at 29 $a $n rfl ?_
  | refine SE.th_tank_at 30 $a $n rfl ?_ | refine SE.th_tank_at 31 $a $n rfl ?_
  | refine SE.th_tank_at 32 $a $n rfl ?_ | refine SE.th_tank_at 33 $a $n rfl ?_
  | refine SE.th_tank_at 34 $a $n rfl ?_ | refine SE.th_tank_at 35 $a $n rfl ?_
  | refine SE.th_tank_at 36 $a $n rfl ?_ | refine SE.th_tank_at 37 $a $n rfl ?_
  | refine SE.th_tank_at 38 $a $n rfl ?_ | refine SE.th_tank_at 39 $a $n rfl ?_
  | refine SE.th_tank_at 40 $a $n rfl ?_ | refine SE.th_tank_at 41 $a $n rfl ?_
  | refine SE.th_tank_at 42 $a $n rfl ?_ | refine SE.th_tank_at 43 $a $n rfl ?_
  | refine SE.th_tank_at 44 $a $n rfl ?_ | refine SE.th_tank_at 45 $a $n rfl ?_)

private lemma th_free_one (a : ℕ) : Assn.free a 1 = (a ↦ 0) := by
  simp [Assn.free]

private lemma th_free_two (a : ℕ) : Assn.free a 2 = (a ↦ 0) * (a + 1 ↦ 0) := by
  simp [Assn.free, Assn.list_cons]

private lemma th_free_four (a : ℕ) :
    Assn.free a 4 = (a ↦ 0) * (a + 1 ↦ 0) * (a + 2 ↦ 0) * (a + 3 ↦ 0) := by
  simp only [Assn.free, List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil,
    mul_one, mul_assoc]

private lemma dw_carve_reassoc (hPre hBuf hHp hC3A hTc hC3B hO2 hOm2 hMu : Assn) :
    hPre * hBuf * hHp * hC3A * hTc * hC3B * hO2 * hOm2 * hMu =
      (hPre * hHp) * (hBuf * ((hTc * hO2) * (hC3A * hC3B * hOm2))) * hMu := by
  ac_rfl

private lemma dw_carve_le {sc capN M k ps ps2 buf hpA hp2 hp3 a f t st out h no vo bo gbo tc mo oh
    o2 om2 c vq bq gq tq mq oq o2q om2q : ℕ}
    (e1 : ps = sc + capN) (e2 : ps2 = ps + capN) (e3 : buf = ps2 + capN) (e4 : hpA = buf + M)
    (e5 : hp2 = hpA + 1 + M) (e6 : hp3 = hp2 + 1 + M) (e7 : a = hp3 + 1 + M) (e8 : f = a + M)
    (e9 : t = f + M) (e10 : st = t + M) (e11 : out = st + M) (e12 : h = out + 1 + M)
    (e13 : no = h + 4) (e14 : vo = no + M) (e15 : bo = vo + M) (e16 : gbo = bo + M)
    (e17 : tc = gbo + M) (e18 : mo = tc + 2 * M) (e19 : oh = mo + M) (e20 : o2 = oh + 2)
    (e21 : om2 = o2 + 2) (e22 : c = om2 + 2) (e23 : vq = c + 2) (e24 : bq = vq + 4 * k)
    (e25 : gq = bq + 4 * k) (e26 : tq = gq + 4 * k) (e27 : mq = tq + 8 * k) (e28 : oq = mq + 2)
    (e29 : o2q = oq + 2) (e30 : om2q = o2q + 2) :
    Assn.free sc (thDwZ capN M k) ≤
      (Assn.free sc capN * Assn.free ps capN * Assn.free ps2 capN *
        ((hpA ↦ 0) * Assn.free (hpA + 1) M * (hp2 ↦ 0) * Assn.free (hp2 + 1) M *
         (hp3 ↦ 0) * Assn.free (hp3 + 1) M)) *
      DwScr.assn ⟨M, buf, a, f, t, st, out, h, no, vo, bo, gbo, tc, mo, oh, o2, om2⟩ *
      MuScr.assn ⟨c, vq, bq, gq, tq, mq, oq, o2q, om2q, 4 * k⟩ := by
  have heq : Assn.free sc (thDwZ capN M k) =
      (Assn.free sc capN * Assn.free ps capN * Assn.free ps2 capN) *
      Assn.free buf M *
      ((hpA ↦ 0) * Assn.free (hpA + 1) M * (hp2 ↦ 0) * Assn.free (hp2 + 1) M *
       (hp3 ↦ 0) * Assn.free (hp3 + 1) M) *
      (Assn.free a M * Assn.free f M * Assn.free t M * Assn.free st M *
       Assn.free out 1 * Assn.free (out + 1) M * Assn.free h 4 *
       Assn.free no M * Assn.free vo M * Assn.free bo M * Assn.free gbo M) *
      Assn.free tc (2 * M) *
      (Assn.free mo M * Assn.free oh 2) *
      Assn.free o2 2 *
      Assn.free om2 2 *
      (Assn.free c 2 * Assn.free vq (4 * k) * Assn.free bq (4 * k) * Assn.free gq (4 * k) *
        Assn.free tq (2 * (4 * k)) * Assn.free mq 2 * Assn.free oq 2 * Assn.free o2q 2 *
        Assn.free om2q 2) := by
    subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24
      e25 e26 e27 e28 e29 e30
    rw [show 2 * (4 * k) = 8 * k by ring, ← th_free_one, ← th_free_one, ← th_free_one]
    rw [show thDwZ capN M k = capN + capN + capN + M + 1 + M + 1 + M + 1 + M + M + M + M + M + 1 +
      M + 4 + M + M + M + M + 2 * M + M + 2 + 2 + 2 + 2 + 4 * k + 4 * k + 4 * k + 8 * k + 2 + 2 +
      2 + 2 by unfold thDwZ; wr_omega]
    simp only [Assn.free_add', ← Nat.add_assoc, mul_assoc]
  rw [heq, dw_carve_reassoc, DwScr.assn_eq, DwScr.c3Assn_eq, DwScr.kidsAssn_eq, DwScr.c3RestAssn_eq]
  unfold MuScr.assn
  dsimp only
  have h1 :
      Assn.free a M * Assn.free f M * Assn.free t M * Assn.free st M *
        Assn.free out 1 * Assn.free (out + 1) M * Assn.free h 4 *
        Assn.free no M * Assn.free vo M * Assn.free bo M * Assn.free gbo M ≤
      Assn.block a M * Assn.block f M * Assn.block t M * Assn.block st M *
        Assn.block out 1 * Assn.block (out + 1) M * Assn.block h 4 *
        Assn.block no M * Assn.block vo M * Assn.block bo M * Assn.block gbo M :=
    Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.free_le_block _ _)
          (Assn.free_le_block _ _)) (Assn.free_le_block _ _)) (Assn.free_le_block _ _))
        (Assn.free_le_block _ _)) (Assn.free_le_block _ _)) (Assn.free_le_block _ _))
      (Assn.free_le_block _ _)) (Assn.free_le_block _ _)) (Assn.free_le_block _ _))
      (Assn.free_le_block _ _)
  have hc3 :
      (Assn.free a M * Assn.free f M * Assn.free t M * Assn.free st M *
        Assn.free out 1 * Assn.free (out + 1) M * Assn.free h 4 *
        Assn.free no M * Assn.free vo M * Assn.free bo M * Assn.free gbo M) *
        (Assn.free mo M * Assn.free oh 2) * Assn.free om2 2 ≤
      Assn.block a M * Assn.block f M * Assn.block t M * Assn.block st M *
        Assn.block out 1 * Assn.block (out + 1) M * Assn.block h 4 *
        Assn.block no M * Assn.block vo M * Assn.block bo M * Assn.block gbo M *
        Assn.block mo M * Assn.block oh 2 * Assn.block om2 2 := by
    have h2 := Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le h1 (Assn.mul_le_mul_of_le (Assn.free_le_block mo M)
        (Assn.free_le_block oh 2))) (Assn.free_le_block om2 2)
    simpa only [mul_assoc] using h2
  have hmu :
      Assn.free c 2 * Assn.free vq (4 * k) * Assn.free bq (4 * k) * Assn.free gq (4 * k) *
        Assn.free tq (2 * (4 * k)) * Assn.free mq 2 * Assn.free oq 2 * Assn.free o2q 2 *
        Assn.free om2q 2 ≤
      Assn.block c 2 * Assn.block vq (4 * k) * Assn.block bq (4 * k) * Assn.block gq (4 * k) *
        Assn.block tq (2 * (4 * k)) * Assn.block mq 2 * Assn.block oq 2 * Assn.block o2q 2 *
        Assn.block om2q 2 :=
    Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.free_le_block _ _) (Assn.free_le_block _ _))
        (Assn.free_le_block _ _)) (Assn.free_le_block _ _)) (Assn.free_le_block _ _))
      (Assn.free_le_block _ _)) (Assn.free_le_block _ _)) (Assn.free_le_block _ _))
      (Assn.free_le_block _ _)
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl
    (Assn.mul_le_mul_of_le (Assn.free_le_block _ _)
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.free_le_block _ _)
        (Assn.free_le_block _ _)) hc3))) hmu

theorem thDwStage_meets {w : ℕ} {p : Program} {f dwP : ℕ}
    (hp : p.procs[f]? = some (thDwStage dwP))
    (hdw : Meets w p dwP ((dw43Spec w).withCost fun x _ =>
      2 * dwTotal x.k x.G + muTotal x.k (4 * x.k) x.G + 2400 * x.G.edges.card + 1000)) :
    Meets w p f ((thDwSpec w).withCost fun x _ =>
      2 * dwTotal x.k x.G + muTotal x.k (4 * x.k) x.G + 2400 * x.G.edges.card + 3 * x.M +
        1500) := by
  sep_enter ⟨G, L, k, S, M⟩ with hnb hk hpre h3 hcap hdT hmU hmT hAd hsc
  have hsc' : sc + (3 * S.capN + 16 * M + 20 * k + 24) < 2 ^ w := hsc
  iterate 30 sep_step
  sep_apply (dw_carve_le (sc := sc) (capN := S.capN) (M := M) (k := k) (ps := psP) (ps2 := ps2P)
    (buf := bufP) (hpA := bufP + M) (hp2 := hp2P) (hp3 := hp3P) (a := aP) (f := aP + M) (t := tP)
    (st := tP + M) (out := outP) (h := hP) (no := hP + 4) (vo := vOutP) (bo := vOutP + M)
    (gbo := gBdOutP) (tc := gBdOutP + M) (mo := moP) (oh := moP + M) (o2 := o2P) (om2 := o2P + 2)
    (c := cQ) (vq := cQ + 2) (bq := bQ) (gq := gQ) (tq := tQ) (mq := mQ) (oq := mQ + 2)
    (o2q := o2Q) (om2q := o2Q + 2) (by wr_omega) (by wr_omega) (by wr_omega) rfl (by wr_omega) (by wr_omega)
    (by wr_omega) rfl (by wr_omega) rfl (by wr_omega) (by wr_omega) rfl (by wr_omega) rfl (by wr_omega) rfl
    (by wr_omega) rfl (by wr_omega) rfl (by wr_omega) rfl (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
    rfl (by wr_omega) rfl)
  th_tank (bufP + M + 1) M
  th_tank (hp2P + 1) M
  th_tank (hp3P + 1) M
  simp only [List.set_cons_succ, List.set_cons_zero, Assn.free]
  sep_step
  sep_step
  sep_step
  have hdwOk : DwScr.Ok w ⟨M, bufP, aP, aP + M, tP, tP + M, outP, hP, hP + 4, vOutP, vOutP + M,
      gBdOutP, gBdOutP + M, moP, moP + M, o2P, o2P + 2⟩ := by
    unfold DwScr.Ok; dsimp only; wr_omega
  have hMu : MuScr.Ok w ⟨cQ, cQ + 2, bQ, gQ, tQ, mQ, mQ + 2, o2Q, o2Q + 2, 4 * k⟩ := by
    unfold MuScr.Ok; dsimp only; wr_omega
  have hqP : sc + S.capN < 2 ^ w := by wr_omega
  have hpsP : psP + S.capN < 2 ^ w := by wr_omega
  have hps2 : ps2P + S.capN < 2 ^ w := by wr_omega
  have hhpP : bufP + M < 2 ^ w := by wr_omega
  have hhp3 : hp3P < 2 ^ w := by wr_omega
  have hb1 : bufP + M + 1 + M < 2 ^ w := by wr_omega
  have hb2 : hp2P + 1 + M < 2 ^ w := by wr_omega
  have hb3 : hp3P + 1 + M < 2 ^ w := by wr_omega
  sep_step from (⟨G, L, k, S, bufP + M + 1, M, hp2P + 1, M, hp3P + 1, M,
    List.replicate S.capN 0,
    ⟨M, bufP, aP, aP + M, tP, tP + M, outP, hP, hP + 4, vOutP, vOutP + M, gBdOutP, gBdOutP + M,
      moP, moP + M, o2P, o2P + 2⟩,
    ⟨cQ, cQ + 2, bQ, gQ, tQ, mQ, mQ + 2, o2Q, o2Q + 2, 4 * k⟩⟩ : Dw43In)
  sep_run

/-! ## The five stages -/

/-- The parameter `s` of Main Lemma 4.5: the bound `2^{(c + 1)(k + 1)}` on the torsos of the
output of Main Lemma 4.4, made at least `k + 1`. -/
def th45S (c44 k : ℕ) : ℕ := ml44S (c44 + 1) k


namespace SBDState

variable {G : HGraph ℕ ℕ} {S : SBDState}

/-- The output of Main Lemma 4.3 is the input of Main Lemma 4.4, with `s = dwBound k`. -/
lemma ml44Pre_of_dwOut {k : ℕ} (h : DwOut G k S) : ML44Pre G k (dwBound k) S := by
  obtain ⟨hVA, hadh, hwl, hunb⟩ := h
  refine ⟨hVA, hadh hVA.1, fun u hu => hwl u.1 u.2.1 u.2.2 hu, fun t ht => ?_⟩
  have h0 : S.nIsLeaf.getD t.1 0 = 0 := by
    rcases (hVA.1.leaf_flag t).2 with h | h
    · exact h
    · exact absurd ((hVA.1.leaf_flag t).1.mp h) (Nat.not_le.mpr ht)
  have := hunb t.1 t.2.1 t.2.2 h0
  rwa [bagOf_eq hVA.1 t] at this

/-- Torsos that are `(s, k)`-unbreakable are `(s', k)`-unbreakable for `s ≤ s'`. -/
lemma MixedOut.mono {k s s' : ℕ} (h : MixedOut G k s S) (hs : s ≤ s') : MixedOut G k s' S := by
  obtain ⟨hVA, hmix, hone, hunb, hadh⟩ := h
  exact ⟨hVA, hmix, hone, fun t ht => (hunb t ht).mono hs le_rfl subset_rfl, hadh⟩

/-- The bound on the torsos of the output of Main Lemma 4.4 is at most the parameter `s` given to
Main Lemma 4.5. -/
lemma ml44S_le_th45S (c k : ℕ) : ml44S c k ≤ th45S c k :=
  Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by wr_omega))

/-- The parameter `s` of Main Lemma 4.5 is at least `k`, as that lemma asks. -/
lemma le_th45S (c k : ℕ) : k ≤ th45S c k := by
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h2 : 2 ^ k ≤ 2 ^ ((c + 1) * (k + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (by wr_nlinarith)
  unfold th45S ml44S; wr_omega

/-- The room for Main Lemma 4.6 from the room of the stages. -/
lemma sACaps_of_dwCaps {w k M M' : ℕ} (h : DwCaps w S M') (hM : saBound k G ≤ M)
    (hM' : M ≤ M') : SACaps G w k S M :=
  ⟨by have := h.vCap; wr_omega, by have := h.eCap; wr_omega, by have := h.iCap; wr_omega, hM, h.wV,
    by have := h.wNum; wr_omega, by have := h.wTot; wr_omega, by have := h.wI; wr_omega,
    by have := h.wM; wr_omega⟩

/-- Less room is still room. -/
lemma DwCaps.mono {L : SBDLayout} {w M M' : ℕ} (h : DwCaps w S M) (hA : L.AddrsOk S w)
    (hM : M' ≤ M) : DwCaps w S M' :=
  h.of_res (DwRes.init hA) (by wr_omega)

end SBDState

/-- The size of the zero area of `thStages`. -/
def thStZ (capN M k R : ℕ) : ℕ := thDwZ capN M k + R + R + (capN + M + 2) + R

/-- **Main Lemmas 4.3 to 4.7.** The arguments are the store, `k`, `nb = 2 · 2^{2k}`,
`sDw = dwBound k` (the bound of Main Lemma 4.3), `s45` (the parameter `s` of Main Lemma 4.5),
`capN`, the size `M` of the work areas of Main Lemmas 4.3 and 4.6, the size `R` of the scratch
areas of Main Lemmas 4.4, 4.5 and 4.7, and a zero area at `sc`. -/
wram_def thStages (dwP h44P h45P saP h47P : ℕ) (descP, k, nb, sDw, s45, capN, M, R, sc) {
  z := dwP(descP, k, nb, capN, M, sc)
  sc2 := sc + 3 * capN + 16 * M + 20 * k + 24
  z := h44P(descP, k, sDw, capN, sc2, R)
  sc3 := sc2 + R
  z := h45P(descP, k, s45, capN, sc3, R)
  sc4 := sc3 + R
  z := saP(descP, k, capN, M, sc4)
  sc5 := sc4 + capN + M + 2
  z := h47P(descP, k, 0, capN, sc5, R)
  return 0
}

/-- The input of `thStages`. -/
structure ThStIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  S : SBDState
  M : ℕ
  R : ℕ

/-- The time bound of Main Lemma 4.4 in `thStages`. -/
def thB44 (c44 k : ℕ) (G : HGraph ℕ ℕ) : ℕ := 2 ^ (c44 * (k + 1) ^ 2) * (G.size + 1)

/-- The time bound of Main Lemma 4.5 in `thStages`. -/
def thB45 (c44 c45 k : ℕ) (G : HGraph ℕ ℕ) : ℕ :=
  (th45S c44 k + 1) ^ (c45 * (k + 1)) * (G.size + 1)

/-- The time bound of Main Lemma 4.7 in `thStages`. -/
def thB47 (c47 k : ℕ) (G : HGraph ℕ ℕ) : ℕ := (k + 1) ^ (c47 * (k + 1) ^ 2) * (G.size + 1)

/-- The room that `thStages` uses in the store: `M` for each of the three parts of Main
Lemma 4.3 and for Main Lemma 4.6, and the time bounds of Main Lemmas 4.4, 4.5 and 4.7. -/
def thStRoom (c44 c45 c47 M k : ℕ) (G : HGraph ℕ ℕ) : ℕ :=
  4 * M + thB44 c44 k G + thB45 c44 c45 k G + thB47 c47 k G

/-- What `thStages` needs: the output of Main Lemma 4.2 on a normal hypergraph with multiplicity
`1` and rank at most `2`, room `thStRoom` in the store, work areas of `M` words for Main Lemmas 4.3 and
4.6, and scratch areas of `R` words for Main Lemmas 4.4, 4.5 and 4.7. -/
structure ThStIn.Ok (w c44 c45 c47 : ℕ) (x : ThStIn) : Prop where
  k1 : 1 ≤ x.k
  e3 : 3 ≤ x.G.edges.card
  mult : x.G.multiplicity ≤ 1
  rank : x.G.rank ≤ 2
  normal : x.G.IsNormal
  pre : ∃ hVA : x.S.ValidAdh x.G, hVA.1.toSBD.IsUnbreakable (2 * x.k) x.k ∧
    hVA.1.toSBD.adhSize ≤ 2 * x.k
  addrs : x.L.AddrsOk x.S w
  uni : x.S.UniCaps
  caps : DwCaps w x.S (thStRoom c44 c45 c47 x.M x.k x.G)
  dwT : dwTotal x.k x.G ≤ x.M
  muU : muTotalU x.k (4 * x.k) x.G ≤ x.M
  muT : muTotalT x.k x.G ≤ x.M
  sa : saBound x.k x.G ≤ x.M
  r44 : thB44 c44 x.k x.G + c44 * (x.S.capSum + 1) ≤ x.R
  r45 : thB45 c44 c45 x.k x.G + c45 * (x.S.capSum + 1) ≤ x.R
  r47 : thB47 c47 x.k x.G + c47 * (x.S.capSum + 1) ≤ x.R

/-- **Main Lemmas 4.3 to 4.7 on the store.** From the output of Main Lemma 4.2, `thStages`
reaches a store whose internal separations have order `< k` and are doubly well-linked, and whose
torsos are `(ml47S c47 k, k)`-unbreakable. -/
def thStSpec (w c44 c45 c47 : ℕ) : Spec ThStIn where
  pre := fun x args => ⨆ (nb : ℕ) (sDw : ℕ) (s45 : ℕ) (sc : ℕ),
    ⌜args = [x.L.descP, x.k, nb, sDw, s45, x.S.capN, x.M, x.R, sc] ∧ nb = 2 * 2 ^ (2 * x.k) ∧
      sDw = dwBound x.k ∧ s45 = th45S c44 x.k ∧ x.Ok w c44 c45 c47 ∧
      sc + thStZ x.S.capN x.M x.k x.R < 2 ^ w⌝ *
    sbdAssn x.L x.S * Assn.free sc (thStZ x.S.capN x.M x.k x.R)
  post := fun x args r => ⨆ (nb : ℕ) (sDw : ℕ) (s45 : ℕ) (sc : ℕ) (S' : SBDState),
    ⌜args = [x.L.descP, x.k, nb, sDw, s45, x.S.capN, x.M, x.R, sc] ∧ r = 0 ∧
      ML47Post x.G x.k (ml47S c47 x.k) S' ∧ DwRes x.L w x.S (thStRoom c44 c45 c47 x.M x.k x.G) S'⌝ *
    sbdAssn x.L S' * Assn.gc

/-- The cost of `thStages`. -/
def thStCost (c44 c45 c47 : ℕ) (x : ThStIn) : ℕ :=
  2 * dwTotal x.k x.G + muTotal x.k (4 * x.k) x.G + 2400 * x.G.edges.card + 3 * x.M +
    2 ^ (c44 * (x.k + 1) ^ 2) * (x.G.size + 1) +
    (th45S c44 x.k + 1) ^ (c45 * (x.k + 1)) * (x.G.size + 1) +
    (4200 * x.k + 5500) * x.G.edges.card +
    (x.k + 1) ^ (c47 * (x.k + 1) ^ 2) * (x.G.size + 1) + 2500 + 3 * x.R

private lemma st_free_eq (sc capN M k R : ℕ) :
    Assn.free sc (thStZ capN M k R) =
      Assn.free sc (thDwZ capN M k) * Assn.free (sc + 3 * capN + 16 * M + 20 * k + 24) R *
      Assn.free (sc + 3 * capN + 16 * M + 20 * k + 24 + R) R *
      Assn.free (sc + 3 * capN + 16 * M + 20 * k + 24 + R + R) (capN + M + 2) *
      Assn.free (sc + 3 * capN + 16 * M + 20 * k + 24 + R + R + capN + M + 2) R := by
  unfold thStZ
  rw [Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
  simp only [thDwZ, ← Nat.add_assoc]

/-- Turn the clear cells `list a (replicate n 0)`, the atom at place `i`, into a tank, paying `n`
credits (a copy of `SE.tl_tank_at` of `BodlLiftLoad.lean`). -/
theorem SE.st_tank_at {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} (i a n : ℕ) (hi : Hs[i]? = some (Assn.list a (List.replicate n 0)))
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l (c - (n : ℤ)) (Hs.set i (Assn.tank a n)) s Q) :
    SE w p names l c Hs s Q := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
  unfold SE at h ⊢
  have h1 : Hs = Hs.take i ++ Assn.list a (List.replicate n 0) :: Hs.drop (i + 1) := by
    rw [← hget, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  have h2 : Hs.set i (Assn.tank a n) = Hs.take i ++ Assn.tank a n :: Hs.drop (i + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  have heq : (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) =
      (fun ρ => ⌜ρ = argRegs l⌝ * $ (c - (n : ℤ)) * (Hs.set i (Assn.tank a n)).prod) := by
    funext ρ
    rw [h2]
    conv_lhs => rw [h1]
    rw [List.prod_append, List.prod_cons, List.prod_append, List.prod_cons, Assn.tank, Assn.free]
    have hcr : $ c = $ (c - (n : ℤ)) * $ (n : ℤ) := by
      rw [← Assn.credits_add]; congr 1; wr_omega
    rw [hcr]; ac_rfl
  rwa [heq]

set_option maxHeartbeats 2000000 in
theorem thStages_meets {w c44 c45 c47 : ℕ} {p : Program} {f dwP h44P h45P saP h47P : ℕ}
    (hp : p.procs[f]? = some (thStages dwP h44P h45P saP h47P))
    (hdw : Meets w p dwP ((thDwSpec w).withCost fun x _ =>
      2 * dwTotal x.k x.G + muTotal x.k (4 * x.k) x.G + 2400 * x.G.edges.card + 3 * x.M + 1500))
    (h44 : Meets w p h44P ((ml44Spec w dwBound c44).withCost fun x _ => ml44Bound c44 x))
    (h45 : Meets w p h45P ((ml45Spec w c45).withCost fun x _ => ml45Bound c45 x))
    (hsa : Meets w p saP ((thSaSpec w).withCost fun x _ =>
      (4200 * x.k + 5500) * x.G.edges.card + 300))
    (h47 : Meets w p h47P ((ml47Spec w c47).withCost fun x _ => ml47Bound c47 x)) :
    Meets w p f ((thStSpec w c44 c45 c47).withCost fun x _ => thStCost c44 c45 c47 x) := by
  sep_enter ⟨G, L, k, S, M, R⟩ with hnb hsDw hs45 hOk hsc
  obtain ⟨hk, h3, hmult, hrank, hnorm, hpre, hAd, hU0, hcap, hdT, hmU, hmT, hsa0, hr44, hr45,
    hr47⟩ := hOk
  dsimp only at hk h3 hmult hrank hnorm hpre hAd hU0 hcap hdT hmU hmT hsa0 hr44 hr45 hr47
  have hsc' : sc + (3 * S.capN + 16 * M + 20 * k + 24) + R + R + (S.capN + M + 2) + R < 2 ^ w := by
    unfold thStZ thDwZ at hsc; wr_omega
  sep_apply (st_free_eq sc S.capN M k R)
  wr_set b4 := thB44 c44 k G with hb4
  wr_set b5 := thB45 c44 c45 k G with hb5
  wr_set b7 := thB47 c47 k G with hb7
  unfold thStRoom at hcap
  -- Main Lemma 4.3
  have hcap1 : DwCaps w S (3 * M) := hcap.mono hAd (by wr_omega)
  have hZ1 : sc + thDwZ S.capN M k < 2 ^ w := by unfold thDwZ; wr_omega
  sep_step from (⟨G, L, k, S, M⟩ : ThDwIn)
  rename' S' => S1, h_1 => hO1, h_2 => hR1
  -- Main Lemma 4.4
  have hP44 : ML44Pre G k (dwBound k) S1 := ml44Pre_of_dwOut hO1
  have hcap2 : DwCaps w S1 (M + b4 + b5 + b7) := hcap.of_res hR1 (by wr_omega)
  have hAd1 := hR1.addrs
  have hU1 : S1.UniCaps := hR1.uniCaps hU0
  have hcN1 := hR1.capN
  have e44 : ml44Bound c44 ⟨G, L, k, dwBound k, S1, M + b4 + b5 + b7, R⟩ = b4 := rfl
  have hB44 : ml44Bound c44 ⟨G, L, k, dwBound k, S1, M + b4 + b5 + b7, R⟩ ≤ M + b4 + b5 + b7 := by
    rw [e44]; wr_omega
  have hB44' : ml44Bound c44 ⟨G, L, k, dwBound k, S1, M + b4 + b5 + b7, R⟩ +
      c44 * (S1.capSum + 1) ≤ R := by
    rw [e44, hR1.capSum_eq]; exact hr44
  have hsc2 : sc + 3 * S.capN + 16 * M + 20 * k + 24 + R < 2 ^ w := by wr_omega
  subst hsDw
  rw [← hcN1]
  sep_step
  first
    | refine SE.st_tank_at 0 _ R rfl ?_ | refine SE.st_tank_at 1 _ R rfl ?_
    | refine SE.st_tank_at 2 _ R rfl ?_ | refine SE.st_tank_at 3 _ R rfl ?_
    | refine SE.st_tank_at 4 _ R rfl ?_ | refine SE.st_tank_at 5 _ R rfl ?_
    | refine SE.st_tank_at 6 _ R rfl ?_ | refine SE.st_tank_at 7 _ R rfl ?_
    | refine SE.st_tank_at 8 _ R rfl ?_ | refine SE.st_tank_at 9 _ R rfl ?_
  simp only [List.set_cons_succ, List.set_cons_zero]
  sep_step from (⟨G, L, k, dwBound k, S1, M + b4 + b5 + b7, R⟩ : StageIn)
  rename' S' => S2, h_1 => hO2, h_2 => hR2
  -- Main Lemma 4.5
  have hcap3 : DwCaps w S2 (M + b5 + b7) := hcap2.of_res hR2 (by rw [e44]; wr_omega)
  have hcN2 := hR2.capN
  have hP45 : MixedOut G k (th45S c44 k) S2 := hO2.mono (ml44S_le_th45S c44 k)
  have hks := le_th45S c44 k
  have e45 : ml45Bound c45 ⟨G, L, k, th45S c44 k, S2, M + b5 + b7, R⟩ = b5 := rfl
  have hB45 : ml45Bound c45 ⟨G, L, k, th45S c44 k, S2, M + b5 + b7, R⟩ ≤ M + b5 + b7 := by
    rw [e45]; wr_omega
  have hB45' : ml45Bound c45 ⟨G, L, k, th45S c44 k, S2, M + b5 + b7, R⟩ + c45 * (S2.capSum + 1) ≤
      R := by
    rw [e45, hR2.capSum_eq, hR1.capSum_eq]; exact hr45
  have hAd2 := hR2.addrs
  have hU2 : S2.UniCaps := hR2.uniCaps hU1
  subst hs45
  rw [← hcN2]
  sep_step
  first
    | refine SE.st_tank_at 0 _ R rfl ?_ | refine SE.st_tank_at 1 _ R rfl ?_
    | refine SE.st_tank_at 2 _ R rfl ?_ | refine SE.st_tank_at 3 _ R rfl ?_
    | refine SE.st_tank_at 4 _ R rfl ?_ | refine SE.st_tank_at 5 _ R rfl ?_
    | refine SE.st_tank_at 6 _ R rfl ?_ | refine SE.st_tank_at 7 _ R rfl ?_
    | refine SE.st_tank_at 8 _ R rfl ?_ | refine SE.st_tank_at 9 _ R rfl ?_
  simp only [List.set_cons_succ, List.set_cons_zero]
  sep_step from (⟨G, L, k, th45S c44 k, S2, M + b5 + b7, R⟩ : StageIn)
  rename' S' => S3, h_1 => hO3, h_2 => hR3
  -- Main Lemma 4.6
  have hcap4 : DwCaps w S3 (M + b7) := hcap3.of_res hR3 (by rw [e45]; wr_omega)
  have hcN3 := hR3.capN
  have hSA : SACaps G w k S3 M := sACaps_of_dwCaps hcap4 hsa0 (by wr_omega)
  have hAd3 := hR3.addrs
  rw [← hcN3]
  sep_step
  sep_step from (⟨G, L, k, S3, M⟩ : ThSaIn)
  rename' S' => S4, h_1 => hO4, h_2 => hR4
  -- Main Lemma 4.7
  have hcap5 : DwCaps w S4 b7 := hcap4.of_res hR4 (by wr_omega)
  have hcN4 := hR4.capN
  have hP47 : ML47Pre G k S4 := ⟨hmult, hrank, hnorm, hO4⟩
  have hAd4 := hR4.addrs
  have hU4 : S4.UniCaps := hR4.uniCaps (hR3.uniCaps hU2)
  have e47 : ml47Bound c47 ⟨G, L, k, 0, S4, b7, R⟩ = b7 := rfl
  have hB47 : ml47Bound c47 ⟨G, L, k, 0, S4, b7, R⟩ ≤ b7 := by rw [e47]
  have hB47' : ml47Bound c47 ⟨G, L, k, 0, S4, b7, R⟩ + c47 * (S4.capSum + 1) ≤ R := by
    rw [e47, hR4.capSum_eq, hR3.capSum_eq, hR2.capSum_eq, hR1.capSum_eq]; exact hr47
  rw [← hcN4]
  sep_step
  first
    | refine SE.st_tank_at 0 _ R rfl ?_ | refine SE.st_tank_at 1 _ R rfl ?_
    | refine SE.st_tank_at 2 _ R rfl ?_ | refine SE.st_tank_at 3 _ R rfl ?_
    | refine SE.st_tank_at 4 _ R rfl ?_ | refine SE.st_tank_at 5 _ R rfl ?_
    | refine SE.st_tank_at 6 _ R rfl ?_ | refine SE.st_tank_at 7 _ R rfl ?_
    | refine SE.st_tank_at 8 _ R rfl ?_ | refine SE.st_tank_at 9 _ R rfl ?_
  simp only [List.set_cons_succ, List.set_cons_zero]
  sep_step from (⟨G, L, k, 0, S4, b7, R⟩ : StageIn)
  rename' S' => S5, h_1 => hO5, h_2 => hR5
  have hR : DwRes L w S (thStRoom c44 c45 c47 M k G) S5 :=
    ((((hR1.trans hR2).trans hR3).trans hR4).trans hR5).mono
      (by unfold thStRoom; rw [e44, e45, e47]; wr_omega)
  have hc : 2 * dwTotal k G + muTotal k (4 * k) G + 2400 * G.edges.card + 3 * M + 1500 + 25 +
      R + R + R +
      ml44Bound c44 ⟨G, L, k, dwBound k, S1, M + b4 + b5 + b7, R⟩ + 13 +
      ml45Bound c45 ⟨G, L, k, th45S c44 k, S2, M + b5 + b7, R⟩ + 13 +
      ((4200 * k + 5500) * G.edges.card + 300) + 16 + ml47Bound c47 ⟨G, L, k, 0, S4, b7, R⟩ + 10 ≤
      thStCost c44 c45 c47 ⟨G, L, k, S, M, R⟩ := by
    rw [e44, e45, e47, hb4, hb5, hb7]; unfold thStCost thB44 thB45 thB47; dsimp only; wr_omega
  sep_run
  all_goals try sep_entail
  generalize (4200 * k + 5500) * G.edges.card = X at hc ⊢
  exact Assn.NoDebt.le_gc ((Assn.noDebt_credits (by wr_omega)).mul (Assn.noDebt_block _ _))

end MinorDecomp

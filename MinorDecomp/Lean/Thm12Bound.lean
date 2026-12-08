module

public import MinorDecomp.Lean.Thm12RT
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 1.2: a closed form bound of the rate `RT(k)`

The rate `thRT c44 c45 c47 c48 k` of the step `𝒜` is a long sum of products of numbers that
depend on `k`. The largest of them come from Main Lemma 4.9 with `s = k^{O(k)}`, such as
`(s + 1)^{6k + 2}`, and they are at most `2^{O(k³)}`. The entry of `LeanContract` must compute an
upper bound of `RT(k)` at run time, so we need a bound in a closed form that a short program can
compute. This file proves `thRT c44 c45 c47 c48 k ≤ 2^{c (k + 1)³}` with `c = thBc c44 c45 c47 c48`
times a fixed number (`thRT_le_closed`).

The method: fix a base `B ≥ 2^{30}`. If `a ≤ B^i` and `b ≤ B^j`, then `a + b ≤ B^{i + j + 1}` and
`a b ≤ B^{i + j}`. The tactic `rtbnd` applies these rules down an expression, so it bounds every
sum of products of numbers that are at most a power of `B`. Each number with an exponent that
grows with `k`, such as `4^k`, is bounded by hand. Then `B = 2^{c' (k + 1)³}` bounds all of them.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## Bounds by powers of a base -/

section PowBound

variable {B : ℕ}

theorem rtB_add (hB : 2 ≤ B) {a b i j : ℕ} (ha : a ≤ B ^ i) (hb : b ≤ B ^ j) :
    a + b ≤ B ^ (i + j + 1) := by
  have h1 : B ^ i ≤ B ^ (i + j) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have h2 : B ^ j ≤ B ^ (i + j) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have h3 : B ^ (i + j + 1) = B ^ (i + j) * B := pow_succ _ _
  have h4 : B ^ (i + j) * 2 ≤ B ^ (i + j) * B := Nat.mul_le_mul_left _ hB
  wr_omega

theorem rtB_mul {a b i j : ℕ} (ha : a ≤ B ^ i) (hb : b ≤ B ^ j) : a * b ≤ B ^ (i + j) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hb

theorem rtB_pow {a i : ℕ} (n : ℕ) (ha : a ≤ B ^ i) : a ^ n ≤ B ^ (i * n) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left ha n

theorem rtB_lit {n : ℕ} (h : n ≤ B) : n ≤ B ^ 1 := by rw [pow_one]; exact h

theorem rtB_ite (hB : 2 ≤ B) {c : Prop} [Decidable c] {a b i j : ℕ} (ha : a ≤ B ^ i)
    (hb : b ≤ B ^ j) : (if c then a else b) ≤ B ^ (i + j + 1) := by
  split_ifs
  · exact le_trans (Nat.le_add_right a b) (rtB_add hB ha hb)
  · exact le_trans (Nat.le_add_left b a) (rtB_add hB ha hb)

theorem rtB_le (hB : 2 ≤ B) {a e E : ℕ} (ha : a ≤ B ^ e) (hE : e ≤ E) : a ≤ B ^ E :=
  le_trans ha (Nat.pow_le_pow_right (by wr_omega) hE)

/-! The forms that the tactic `rtbnd` uses: each names the exponent of its result, and checks
it by evaluation (`Nat.ble`). -/

theorem rtB_add' (hB : 2 ≤ B) (e : ℕ) {a b i j : ℕ} (ha : a ≤ B ^ i) (hb : b ≤ B ^ j)
    (he : Nat.ble (i + j + 1) e = true) : a + b ≤ B ^ e :=
  rtB_le hB (rtB_add hB ha hb) (Nat.le_of_ble_eq_true he)

theorem rtB_mul' (hB : 2 ≤ B) (e : ℕ) {a b i j : ℕ} (ha : a ≤ B ^ i) (hb : b ≤ B ^ j)
    (he : Nat.ble (i + j) e = true) : a * b ≤ B ^ e :=
  rtB_le hB (rtB_mul ha hb) (Nat.le_of_ble_eq_true he)

theorem rtB_pow' (hB : 2 ≤ B) (e n : ℕ) {a i : ℕ} (ha : a ≤ B ^ i)
    (he : Nat.ble (i * n) e = true) : a ^ n ≤ B ^ e :=
  rtB_le hB (rtB_pow n ha) (Nat.le_of_ble_eq_true he)

theorem rtB_ite' (hB : 2 ≤ B) (e : ℕ) (c : Prop) (inst : Decidable c) {a b i j : ℕ}
    (ha : a ≤ B ^ i) (hb : b ≤ B ^ j) (he : Nat.ble (i + j + 1) e = true) :
    @ite ℕ c inst a b ≤ B ^ e :=
  rtB_le hB (rtB_ite hB ha hb) (Nat.le_of_ble_eq_true he)

theorem rtB_lit' (hL : 1000000000 ≤ B) (n : ℕ) (hn : Nat.ble n 1000000000 = true) :
    n ≤ B ^ 1 :=
  rtB_lit (le_trans (Nat.le_of_ble_eq_true hn) hL)

theorem rtB_le' (hB : 2 ≤ B) (E : ℕ) {a e : ℕ} (ha : a ≤ B ^ e) (he : Nat.ble e E = true) :
    a ≤ B ^ E :=
  rtB_le hB ha (Nat.le_of_ble_eq_true he)

end PowBound

namespace RtBnd

open Lean Meta Elab Tactic

/-- `e` is a natural number literal; its value. -/
meta def numVal? (e : Lean.Expr) : Option Nat :=
  if e.isRawNatLit then e.rawNatLit?
  else if e.isAppOfArity ``OfNat.ofNat 3 then (e.getArg! 1).rawNatLit?
  else none

/-- The proof of `true = true`. -/
meta def bleTrue : Lean.Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- The sides of `a ≤ b` over `ℕ`. -/
meta def natLe? (t : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
  match t.getAppFnArgs with
  | (``LE.le, #[_, _, a, b]) => some (a, b)
  | _ => none

/-- A hypothesis `a ≤ B ^ i` with `i` a numeral, for the atom `a`. -/
meta def findAtom (B a : Lean.Expr) : MetaM (Option (Lean.Expr × Nat)) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let some (l, r) := natLe? t | continue
    let (``HPow.hPow, #[_, _, _, _, b, i]) := r.getAppFnArgs | continue
    let some iv := numVal? i | continue
    unless b == B || (← withReducible (isDefEq b B)) do continue
    if l == a || (← withReducible (isDefEq l a)) then return some (d.toExpr, iv)
  return none

/-- A proof of `e ≤ B ^ i` and the number `i`. -/
meta partial def bound (B hB hL e : Lean.Expr) : MetaM (Lean.Expr × Nat) := do
  let e ← instantiateMVars e
  if let some n := numVal? e then
    if n ≤ 1000000000 then
      return (← mkAppM ``rtB_lit' #[hL, mkNatLit n, bleTrue], 1)
  if let some r ← findAtom B e then return r
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    let (pa, i) ← bound B hB hL a
    let (pb, j) ← bound B hB hL b
    return (← mkAppM ``rtB_add' #[hB, mkNatLit (i + j + 1), pa, pb, bleTrue], i + j + 1)
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    let (pa, i) ← bound B hB hL a
    let (pb, j) ← bound B hB hL b
    return (← mkAppM ``rtB_mul' #[hB, mkNatLit (i + j), pa, pb, bleTrue], i + j)
  | (``HPow.hPow, #[_, _, _, _, a, n]) =>
    let some nv := numVal? n | throwError "rtbnd: no bound for {e}"
    let (pa, i) ← bound B hB hL a
    return (← mkAppM ``rtB_pow' #[hB, mkNatLit (i * nv), n, pa, bleTrue], i * nv)
  | (``ite, #[_, c, inst, a, b]) =>
    let (pa, i) ← bound B hB hL a
    let (pb, j) ← bound B hB hL b
    return (← mkAppM ``rtB_ite' #[hB, mkNatLit (i + j + 1), c, inst, pa, pb, bleTrue],
      i + j + 1)
  | _ => throwError "rtbnd: no bound for {e}"

/-- `rtbnd` proves a goal `e ≤ B ^ E`, with `E` a numeral, for a sum of products of numerals
at most `10^9`, of powers by numerals, and of atoms with a hypothesis `a ≤ B ^ i` in the
context. It uses `hB : 2 ≤ B` and `hL : 1000000000 ≤ B` from the context. -/
syntax (name := rtbndStx) "rtbnd" : tactic

@[tactic rtbndStx] meta def evalRtbnd : Tactic := fun _ => withMainContext do
  let g ← getMainGoal
  let t ← whnfR (← instantiateMVars (← g.getType))
  let some (e, r) := natLe? t.consumeMData | throwError "rtbnd: the goal is not `e ≤ B ^ E`: {t}"
  let (``HPow.hPow, #[_, _, _, _, B, E]) := r.getAppFnArgs |
    throwError "rtbnd: the goal is not `e ≤ B ^ E`"
  let some Ev := numVal? E | throwError "rtbnd: the exponent is not a numeral"
  let lctx ← getLCtx
  let some hB := lctx.findFromUserName? `hB | throwError "rtbnd: no hypothesis hB"
  let some hL := lctx.findFromUserName? `hL | throwError "rtbnd: no hypothesis hL"
  let (p, i) ← bound B hB.toExpr hL.toExpr e
  unless i ≤ Ev do throwError "rtbnd: the exponent {i} is larger than {Ev}"
  let pf ← mkAppM ``rtB_le' #[hB.toExpr, E, p, bleTrue]
  g.assign pf
  replaceMainGoal []

end RtBnd

/-! ## The rate of Main Lemma 4.9 -/

section Ml49

variable {B s k : ℕ}

/-- The cost of one run of Lemma 15.13 on `n ≤ B` vertices and `m ≤ B²` edges. -/
lemma mlRunCost_bnd (hB : 2 ≤ B) (hL : 1000000000 ≤ B) {n m P : ℕ} (hk : k ≤ B ^ 1)
    (hs : s ≤ B ^ 1) (hn : n ≤ B ^ 1) (hm : m ≤ B ^ 2) (hP : P ≤ B ^ 10) (h4 : 4 ^ k ≤ B ^ 1)
    (hs6 : (s + 1) ^ (6 * k + 2) ≤ B ^ 1) (hs2 : (s + s + 2) ^ (k + k) ≤ B ^ 1)
    (hbag : bagPot k (Finset.range n) ≤ B ^ 3) :
    mlRunCost n m P s k ≤ B ^ 1000 := by
  simp only [mlRunCost, slLeanCost, slStepCost, slFindCost, slLayerCost, slRowCost, slPairCost,
    slBigCost, slBigTurn, slSmallBound, slAlphaCost, slLeafCost, slMinBound, slCutN, slWtsCost,
    slWtvCost, Flow.disjointPathsCost, slMinSpace, slRefineCost, rfStepCost, incBuildCost, mlI]
  rtbnd

/-- **The rate `ml49Qc` is at most a power of `B`**, when `k`, `s` and the numbers with an
exponent that grows with `k` are at most `B`. -/
lemma ml49Qc_bnd (hB : 2 ≤ B) (hL : 1000000000 ≤ B) (hk : k ≤ B ^ 1) (hs : s ≤ B ^ 1)
    (h4 : 4 ^ k ≤ B ^ 1) (h44 : 4 ^ (4 * k) ≤ B ^ 1) (hs6 : (s + 1) ^ (6 * k + 2) ≤ B ^ 1)
    (hs2 : (s + s + 2) ^ (k + k) ≤ B ^ 1) (hss : (2 * s) ^ (k + 2) ≤ B ^ 1)
    (hbag : ∀ n, n ≤ B ^ 1 → bagPot k (Finset.range n) ≤ B ^ 3) :
    ml49Qc s k ≤ B ^ 20000 := by
  have hPb : mlPb s k ≤ B ^ 10 := by unfold mlPb; rtbnd
  have hss' : s * s ≤ B ^ 2 := rtB_mul hs hs
  have hrun := mlRunCost_bnd hB hL hk hs hs hss' hPb h4 hs6 hs2 (hbag s hs)
  have hQb : ml49Qb s k ≤ B ^ 5000 := by
    simp only [ml49Qb, lpW, alW, lpIterCost, mlLeafRunCost, mlLeafGCost]
    rtbnd
  have hQs : ml49Qs s k ≤ B ^ 5000 := by
    unfold ml49Qs
    refine Finset.sup_le fun n hn => Finset.sup_le fun m hm => ?_
    simp only [Finset.mem_range] at hn hm
    have hn1 : n ≤ B ^ 1 := by
      have := hss; wr_omega
    have hm2 : m ≤ B ^ 2 := by
      have h1 : n ≤ B := by rw [pow_one] at hn1; exact hn1
      have h2 : n * n ≤ B ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul h1 h1
      wr_omega
    have hPs : mlPs n k ≤ B ^ 10 := by unfold mlPs; rtbnd
    have hrun' := mlRunCost_bnd hB hL hk hs hn1 hm2 hPs h4 hs6 hs2 (hbag n hn1)
    simp only [ml49Cost, mlBigCost, mlBigCoreCost, lpW, alW, lpIterCost, mlLeafRunCost,
      mlLeafGCost, incBuildCost, mlI]
    rtbnd
  exact rtB_le hB (rtB_add hB hQb hQs) (by norm_num)

end Ml49

/-! ## The rate of `𝒜` -/

/-- **The rate of `𝒜` is at most a power of `B`**, when the numbers that it reads are. -/
lemma thRT_bnd {B : ℕ} (x : ThPar) (hB : 2 ≤ B) (hL : 1000000000 ≤ B) (hk : x.k ≤ B ^ 1)
    (hc44 : x.c44 ≤ B ^ 1) (hc45 : x.c45 ≤ B ^ 1) (hc47 : x.c47 ≤ B ^ 1) (hc48 : x.c48 ≤ B ^ 1)
    (hMr : thMr x.k ≤ B ^ 2) (he44 : x.e44 ≤ B ^ 1) (hs45 : x.s45 ≤ B ^ 1)
    (he45 : x.e45 ≤ B ^ 1) (hs47 : x.s47 ≤ B ^ 1) (he47 : x.e47 ≤ B ^ 1) (h4 : 4 ^ x.k ≤ B ^ 1)
    (h8 : 8 ^ x.k ≤ B ^ 1) (hQ : x.Q ≤ B ^ 1000) (hQc : ml49Qc (x.s47 + x.k) x.k ≤ B ^ 20000) :
    x.uCost + x.uArea + x.uTop + x.uR48 + 500 ≤ B ^ 1000000 := by
  have hT : x.uTorso ≤ B ^ 100000 := by
    simp only [ThPar.uTorso, thTorsoCost, thTorsoX, simpleShadowCost]
    rtbnd
  have hC : x.uC ≤ B ^ 1000 := by
    simp only [ThPar.uC, ThPar.uroom, ThPar.uSR, ThPar.eS]
    rtbnd
  have hTT : x.uTT ≤ B ^ 10000 := by
    simp only [ThPar.uTT, ThPar.tX]
    rtbnd
  have hR : x.uR48 ≤ B ^ 20000 := by
    simp only [ThPar.uR48]
    rtbnd
  simp only [ThPar.uCost, ThPar.uArea, ThPar.uTop, ThPar.uroom, ThPar.uSR, ThPar.eS,
    ThPar.uRst, ThPar.nb, ThPar.dwB, thParCost, thPaCost, thPbCost, thPcCost, thPdCost]
  rtbnd

/-! ## The base `B = 2^{c (k + 1)³}` -/

/-- The constant `c` of the base `B = 2^{c (k + 1)³}`. It is large enough that `B` bounds each
number of the rate whose exponent grows with `k`. -/
def thBc (c44 c45 c47 c48 : ℕ) : ℕ := 30 + c44 + c48 + 6 * (c47 + 4) + (c44 + 2) * (c45 + 1)

/-- The exponent `E` with `RT(k) ≤ B^E`. -/
def thBE : ℕ := 1000000

/-- A power of a number at most `2^σ` is at most `2^{σ n}`. -/
private lemma pow_le_two_pow {b σ : ℕ} (n : ℕ) (h : b ≤ 2 ^ σ) : b ^ n ≤ 2 ^ (σ * n) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left h n

/-- **The closed form bound of the rate:** `RT(k) ≤ 2^{c E (k + 1)³}` with `c = thBc` and
`E = thBE`. -/
theorem thRT_le_closed (c44 c45 c47 c48 k : ℕ) :
    thRT c44 c45 c47 c48 k ≤ 2 ^ (thBc c44 c45 c47 c48 * thBE * (k + 1) ^ 3) := by
  obtain ⟨c, hc⟩ : ∃ c, c = thBc c44 c45 c47 c48 := ⟨_, rfl⟩
  rw [← hc]
  have hcv : c = 30 + c44 + c48 + 6 * (c47 + 4) + (c44 + 2) * (c45 + 1) := by rw [hc]; rfl
  obtain ⟨a, ha⟩ : ∃ a, a = k + 1 := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := by wr_omega
  have haa1 : 1 ≤ a * a := Nat.mul_le_mul ha1 ha1
  have haaa : a * a ≤ a * a * a := Nat.le_mul_of_pos_right _ (by wr_omega)
  have haA : a ≤ a * a * a := le_trans (Nat.le_mul_of_pos_right _ (by wr_omega)) haaa
  obtain ⟨A, hA⟩ : ∃ A, A = a * a * a := ⟨_, rfl⟩
  rw [← hA] at haaa haA
  have hA1 : 1 ≤ A := le_trans ha1 haA
  have hcA : c ≤ c * A := Nat.le_mul_of_pos_right _ hA1
  obtain ⟨B, hBdef⟩ : ∃ B, B = 2 ^ (c * A) := ⟨_, rfl⟩
  have hpow : ∀ t, t ≤ c * A → 2 ^ t ≤ B ^ 1 := fun t ht => by
    rw [hBdef, pow_one]; exact Nat.pow_le_pow_right (by norm_num) ht
  have hlin : ∀ t, t ≤ c * A → t ≤ B ^ 1 := fun t ht =>
    le_trans (Nat.lt_pow_self (by norm_num)).le (hpow t ht)
  have h30 : 2 ^ 30 ≤ B := by
    have := hpow 30 (le_trans (by wr_omega) hcA); rwa [pow_one] at this
  have hL : 1000000000 ≤ B := le_trans (by norm_num) h30
  have hB : 2 ≤ B := le_trans (by norm_num) hL
  have hlit : ∀ n, n ≤ 1000000000 → n ≤ B ^ 1 := fun n hn => by rw [pow_one]; wr_omega
  -- `t ≤ c A` for the exponents, from `u ≤ c` and `v ≤ A`
  have hmul : ∀ u v, u ≤ c → v ≤ A → u * v ≤ c * A := fun u v hu hv => Nat.mul_le_mul hu hv
  -- arithmetic of the exponents
  have hc45c : c45 ≤ c := by
    have : c45 ≤ (c44 + 2) * (c45 + 1) :=
      le_trans (by wr_omega : c45 ≤ c45 + 1) (Nat.le_mul_of_pos_left _ (by wr_omega))
    wr_omega
  have he45e : ((c44 + 1) * a + 1) * (c45 * a) ≤ ((c44 + 2) * (c45 + 1)) * (a * a) := by
    calc ((c44 + 1) * a + 1) * (c45 * a) ≤ ((c44 + 2) * a) * ((c45 + 1) * a) := by
          refine Nat.mul_le_mul ?_ (Nat.mul_le_mul_right _ (by wr_omega))
          rw [show (c44 + 2) * a = (c44 + 1) * a + a by ring]; wr_omega
      _ = ((c44 + 2) * (c45 + 1)) * (a * a) := by ring
  have hkaa : k ≤ a * a := le_trans (by wr_omega : k ≤ a) (Nat.le_mul_of_pos_right _ (by wr_omega))
  have hσa : (c47 + 1) * (a * a) + 3 ≤ (c47 + 4) * (a * a) := by
    rw [show (c47 + 4) * (a * a) = (c47 + 1) * (a * a) + 3 * (a * a) by ring]; wr_omega
  -- the numbers of `x = thP0 …` that the rate reads
  wr_set x := thP0 c44 c45 c47 c48 k with hx
  have hxk : x.k = k := rfl
  have hk : x.k ≤ B ^ 1 := hlin _ (by rw [hxk]; exact le_trans (by wr_omega) (hmul 1 A (by wr_omega) le_rfl))
  have hc44 : x.c44 ≤ B ^ 1 := hlin _ (le_trans (show c44 ≤ c by wr_omega) hcA)
  have hc45 : x.c45 ≤ B ^ 1 := hlin _ (le_trans hc45c hcA)
  have hc47 : x.c47 ≤ B ^ 1 := hlin _ (le_trans (show c47 ≤ c by wr_omega) hcA)
  have hc48 : x.c48 ≤ B ^ 1 := hlin _ (le_trans (show c48 ≤ c by wr_omega) hcA)
  have hMr : thMr x.k ≤ B ^ 2 := by
    rw [hxk]; unfold thMr
    have h1 : (2000000 : ℕ) ≤ B ^ 1 := hlit _ (by norm_num)
    have h2 : 2 ^ (16 * (k + 1)) ≤ B ^ 1 :=
      hpow _ (by rw [← ha]; exact hmul 16 a (by wr_omega) haA)
    exact rtB_mul h1 h2
  have he44 : x.e44 ≤ B ^ 1 := by
    show 1 * 2 ^ (c44 * (k + 1) * (k + 1)) ≤ B ^ 1
    rw [one_mul, ← ha, Nat.mul_assoc]
    exact hpow _ (hmul _ _ (by wr_omega) haaa)
  have hs45 : x.s45 ≤ B ^ 1 := by
    show 1 * 2 ^ ((c44 + 1) * (k + 1)) ≤ B ^ 1
    rw [one_mul, ← ha]
    exact hpow _ (hmul _ _ (by wr_omega) haA)
  have he45 : x.e45 ≤ B ^ 1 := by
    show 1 * (1 * 2 ^ ((c44 + 1) * (k + 1)) + 1) ^ (c45 * (k + 1)) ≤ B ^ 1
    rw [one_mul, one_mul, ← ha]
    have h1 : 2 ^ ((c44 + 1) * a) + 1 ≤ 2 ^ ((c44 + 1) * a + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := (c44 + 1) * a); wr_omega
    refine le_trans (pow_le_two_pow _ h1) (hpow _ ?_)
    exact le_trans he45e (hmul _ _ (by wr_omega) haaa)
  have hs47le : x.s47 ≤ 2 ^ (c47 * (a * a)) := by
    show 1 * (k + 1) ^ (c47 * (k + 1)) ≤ _
    rw [one_mul, ← ha]
    refine le_trans (pow_le_two_pow _ (Nat.lt_two_pow_self).le) (Nat.pow_le_pow_right (by norm_num)
      (le_of_eq (by ring)))
  have hs47 : x.s47 ≤ B ^ 1 := le_trans hs47le (hpow _ (hmul _ _ (by wr_omega) haaa))
  have he47 : x.e47 ≤ B ^ 1 := by
    show 1 * (k + 1) ^ (c47 * (k + 1) * (k + 1)) ≤ B ^ 1
    rw [one_mul, ← ha]
    refine le_trans (pow_le_two_pow _ (Nat.lt_two_pow_self).le) (hpow _ ?_)
    calc a * (c47 * a * a) = c47 * (a * a * a) := by ring
      _ ≤ c * A := hmul _ _ (by wr_omega) hA.ge
  have h4 : 4 ^ x.k ≤ B ^ 1 := by
    rw [hxk, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact hpow _ (le_trans (by wr_omega) (hmul 2 a (by wr_omega) haA))
  have h8 : 8 ^ x.k ≤ B ^ 1 := by
    rw [hxk, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
    exact hpow _ (le_trans (by wr_omega) (hmul 3 a (by wr_omega) haA))
  have h44 : 4 ^ (4 * x.k) ≤ B ^ 1 := by
    have h48 : (4 : ℕ) ^ (4 * k) = 2 ^ (8 * k) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
    rw [hxk, h48]
    exact hpow _ (le_trans (by wr_omega) (hmul 8 a (by wr_omega) haA))
  -- the numbers built from `s = s47 + k`, all at most `2^σ` with `σ = (c47 + 1) a² + 3`
  have hT : x.s47 + x.k + (x.s47 + x.k) + 2 ≤ 2 ^ ((c47 + 1) * (a * a) + 3) := by
    have hkT : x.k < 2 ^ (a * a) := by
      rw [hxk]; exact lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num)
        hkaa)
    have h1 : 2 ^ (c47 * (a * a)) ≤ 2 ^ ((c47 + 1) * (a * a)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by wr_omega))
    have h2 : 2 ^ (a * a) ≤ 2 ^ ((c47 + 1) * (a * a)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (by wr_omega))
    have h3 : 2 ^ ((c47 + 1) * (a * a) + 3) = 8 * 2 ^ ((c47 + 1) * (a * a)) := by
      rw [pow_add]; ring
    have h4' := Nat.one_le_two_pow (n := (c47 + 1) * (a * a))
    wr_omega
  have hσ : ∀ n, n ≤ 6 * a → ((c47 + 1) * (a * a) + 3) * n ≤ c * A := fun n hn => by
    calc ((c47 + 1) * (a * a) + 3) * n ≤ ((c47 + 4) * (a * a)) * (6 * a) :=
          Nat.mul_le_mul hσa hn
      _ = (6 * (c47 + 4)) * (a * a * a) := by ring
      _ ≤ c * A := hmul _ _ (by wr_omega) hA.ge
  have hs : x.s47 + x.k ≤ B ^ 1 :=
    le_trans (by wr_omega) (le_trans hT (hpow _ (by simpa using hσ 1 (by wr_omega))))
  have hs6 : (x.s47 + x.k + 1) ^ (6 * x.k + 2) ≤ B ^ 1 :=
    le_trans (pow_le_two_pow _ (le_trans (by wr_omega) hT)) (hpow _ (hσ _ (by wr_omega)))
  have hs2 : (x.s47 + x.k + (x.s47 + x.k) + 2) ^ (x.k + x.k) ≤ B ^ 1 :=
    le_trans (pow_le_two_pow _ hT) (hpow _ (hσ _ (by wr_omega)))
  have hss : (2 * (x.s47 + x.k)) ^ (x.k + 2) ≤ B ^ 1 :=
    le_trans (pow_le_two_pow _ (le_trans (by wr_omega) hT)) (hpow _ (hσ _ (by wr_omega)))
  have hss2 : (x.s47 + x.k + (x.s47 + x.k)) ^ (x.k + 2) ≤ B ^ 1 :=
    le_trans (pow_le_two_pow _ (le_trans (by wr_omega) hT)) (hpow _ (hσ _ (by wr_omega)))
  have hbag : ∀ n, n ≤ B ^ 1 → bagPot x.k (Finset.range n) ≤ B ^ 3 := fun n hn => by
    refine le_trans (bagPot_range_le n x.k) ?_
    rw [pow_one] at hn h44
    have hn1 : n + 1 ≤ B * B := by
      have := Nat.mul_le_mul_right B hB
      wr_omega
    calc 4 ^ (4 * x.k) * (n + 1) ≤ B * (B * B) := Nat.mul_le_mul h44 hn1
      _ = B ^ 3 := by ring
  have hQ : x.Q ≤ B ^ 1000 := by
    simp only [ThPar.Q, ml49Qa, ml49X]
    rtbnd
  have hQc := ml49Qc_bnd hB hL hk hs h4 h44 hs6 hs2 hss hbag
  have hRT := thRT_bnd x hB hL hk hc44 hc45 hc47 hc48 hMr he44 hs45 he45 hs47 he47 h4 h8 hQ hQc
  have heq : 2 ^ (c * thBE * (k + 1) ^ 3) = B ^ 1000000 := by
    rw [hBdef, ← pow_mul, hA, ha]; unfold thBE; congr 1; ring
  rw [heq]
  exact hRT

end MinorDecomp

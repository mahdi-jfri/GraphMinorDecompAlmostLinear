module

public import MinorDecomp.Rim.SquareDyn
public import MinorDecomp.Rim.Theorem91
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Template decomposition and polynomial size bound for `squareGridDynFormula p`

This file decomposes `(squareGridDynFormula p).encode` into small `List EmitAtom` templates
(independent of `p`) iterated over `0 .. N`, `(grid h h).edges`, and `0 .. L` (where
`h = hParam p`, `N = h * h`, `L = ringLen h 0`), and proves:

* `msoToDyn_renameVS`: a single structural lemma relating `msoToDyn` across vertex-set renamings
  so every template equivalence holds without unfolding `noK5NoK33In`.
* `squareGridDynFormula_encode_eq`: exact decomposition of `(squareGridDynFormula p).encode`.
* `squareGridDynFormula_encode_length_le`: explicit polynomial bound
  `(squareGridDynFormula p).encode.length ≤ squareEmitLenBound p` (`O(p^8)`).
* `computable_squareGridDynFormula_encode`: `Computable (fun p => (squareGridDynFormula p).encode)`.
-/

@[expose] public section

open MinorDecomp.Mso MinorDecomp.Dyn

namespace MinorDecomp

/-! ## Minimal template atoms and `dynMapVS` / `compileDynVS` -/

/-- One word emitted by a parameterized template taking `(a, b, c)`. -/
inductive EmitAtom where
  | lit (v : ℕ)
  | aAdd (k : ℕ)
  | bAdd (k : ℕ)
  | cAdd (k : ℕ)

/-- Evaluate an `EmitAtom` on parameters `(a, b, c)`. -/
def EmitAtom.eval (a b c : ℕ) : EmitAtom → ℕ
  | .lit v => v
  | .aAdd k => a + k
  | .bAdd k => b + k
  | .cAdd k => c + k

/-- Rename vertex-set variables in a `Dyn.MSO2Formula`. -/
def dynMapVS {numColors : ℕ} (f : ℕ → ℕ) : MSO2Formula numColors → MSO2Formula numColors
  | .bot => .bot
  | .vEq x y => .vEq x y
  | .eEq e₁ e₂ => .eEq e₁ e₂
  | .inc x e => .inc x e
  | .vMem x X => .vMem x (f X)
  | .eMem e Y => .eMem e Y
  | .col c x => .col c x
  | .neg φ => .neg (dynMapVS f φ)
  | .and φ₁ φ₂ => .and (dynMapVS f φ₁) (dynMapVS f φ₂)
  | .existsV x φ => .existsV x (dynMapVS f φ)
  | .existsE e φ => .existsE e (dynMapVS f φ)
  | .existsVS X φ => .existsVS (f X) (dynMapVS f φ)
  | .existsES Y φ => .existsES Y (dynMapVS f φ)

/-- Compile a `Dyn.MSO2Formula 1` into a `List EmitAtom` substituting vertex-set names via `fVS`. -/
def compileDynVS (fVS : ℕ → EmitAtom) : MSO2Formula 1 → List EmitAtom
  | .bot => [.lit 0]
  | .vEq x y => [.lit 1, .lit x, .lit y]
  | .eEq e₁ e₂ => [.lit 2, .lit e₁, .lit e₂]
  | .inc x e => [.lit 3, .lit x, .lit e]
  | .vMem x X => [.lit 4, .lit x, fVS X]
  | .eMem e Y => [.lit 5, .lit e, .lit Y]
  | .col c x => [.lit 6, .lit c.1, .lit x]
  | .neg φ => .lit 7 :: compileDynVS fVS φ
  | .and φ₁ φ₂ => .lit 8 :: (compileDynVS fVS φ₁ ++ compileDynVS fVS φ₂)
  | .existsV x φ => .lit 9 :: .lit x :: compileDynVS fVS φ
  | .existsE e φ => .lit 10 :: .lit e :: compileDynVS fVS φ
  | .existsVS X φ => .lit 11 :: fVS X :: compileDynVS fVS φ
  | .existsES Y φ => .lit 12 :: .lit Y :: compileDynVS fVS φ

theorem eval_compileDynVS (fVS : ℕ → EmitAtom) (a b c : ℕ) :
    ∀ φ : MSO2Formula 1,
      (compileDynVS fVS φ).map (EmitAtom.eval a b c) =
        (dynMapVS (fun X => (fVS X).eval a b c) φ).encode
  | .bot => rfl
  | .vEq _ _ => rfl
  | .eEq _ _ => rfl
  | .inc _ _ => rfl
  | .vMem _ _ => rfl
  | .eMem _ _ => rfl
  | .col _ _ => rfl
  | .neg φ => by simp [compileDynVS, dynMapVS, MSO2Formula.encode, EmitAtom.eval, eval_compileDynVS fVS a b c φ]
  | .and φ₁ φ₂ => by
    simp [compileDynVS, dynMapVS, MSO2Formula.encode, EmitAtom.eval, eval_compileDynVS fVS a b c φ₁,
      eval_compileDynVS fVS a b c φ₂]
  | .existsV _ φ => by simp [compileDynVS, dynMapVS, MSO2Formula.encode, EmitAtom.eval, eval_compileDynVS fVS a b c φ]
  | .existsE _ φ => by simp [compileDynVS, dynMapVS, MSO2Formula.encode, EmitAtom.eval, eval_compileDynVS fVS a b c φ]
  | .existsVS _ φ => by simp [compileDynVS, dynMapVS, MSO2Formula.encode, EmitAtom.eval, eval_compileDynVS fVS a b c φ]
  | .existsES _ φ => by simp [compileDynVS, dynMapVS, MSO2Formula.encode, EmitAtom.eval, eval_compileDynVS fVS a b c φ]

/-! ## Generic vertex-set renaming for `Mso.Formula` and `msoToDyn` -/

/-- Lift a vertex-set renaming `σ : Fin nV₁ → Fin nV₂` under one vertex-set binder. -/
def liftFinVS {nV₁ nV₂ : ℕ} (σ : Fin nV₁ → Fin nV₂) : Fin (nV₁ + 1) → Fin (nV₂ + 1) :=
  Fin.cases 0 (fun i => (σ i).succ)

/-- Rename vertex-set variables in an `Mso.Formula` along `σ : Fin nV₁ → Fin nV₂`. -/
def Mso.Formula.renameVS {lv le : ℕ} :
    {nv ne nV₁ nV₂ nE : ℕ} → (Fin nV₁ → Fin nV₂) →
      Mso.Formula lv le nv ne nV₁ nE → Mso.Formula lv le nv ne nV₂ nE
  | _, _, _, _, _, _, .vEq x y => .vEq x y
  | _, _, _, _, _, _, .eEq e₁ e₂ => .eEq e₁ e₂
  | _, _, _, _, _, _, .inc x e => .inc x e
  | _, _, _, _, _, _, .vLab c x => .vLab c x
  | _, _, _, _, _, _, .eLab c e => .eLab c e
  | _, _, _, _, _, σ, .vMem x X => .vMem x (σ X)
  | _, _, _, _, _, _, .eMem e Y => .eMem e Y
  | _, _, _, _, _, _, .bot => .bot
  | _, _, _, _, _, σ, .neg φ => .neg (φ.renameVS σ)
  | _, _, _, _, _, σ, .and φ ψ => .and (φ.renameVS σ) (ψ.renameVS σ)
  | _, _, _, _, _, σ, .exV φ => .exV (φ.renameVS σ)
  | _, _, _, _, _, σ, .exE φ => .exE (φ.renameVS σ)
  | _, _, _, _, _, σ, .exVS φ => .exVS (φ.renameVS (liftFinVS σ))
  | _, _, _, _, _, σ, .exES φ => .exES (φ.renameVS σ)

/-- Key structural lemma: renaming vertex-set variables commutes with `msoToDyn` via `dynMapVS`,
whenever `g` agrees with `σ` on `{0, …, nV₁ - 1}` and shifts `nV₁ + k ↦ nV₂ + k`. -/
theorem msoToDyn_renameVS :
    ∀ {nv ne nV₁ nV₂ nE : ℕ} (σ : Fin nV₁ → Fin nV₂) (g : ℕ → ℕ)
      (φ : Mso.Formula 2 1 nv ne nV₁ nE),
      (∀ X : Fin nV₁, g (nV₁ - 1 - X.1) = nV₂ - 1 - (σ X).1) →
      (∀ k : ℕ, g (nV₁ + k) = nV₂ + k) →
      msoToDyn (φ.renameVS σ) = dynMapVS g (msoToDyn φ)
  | _, _, _, _, _, _, _, .vEq _ _, _, _ => rfl
  | _, _, _, _, _, _, _, .eEq _ _, _, _ => rfl
  | _, _, _, _, _, _, _, .inc _ _, _, _ => rfl
  | _, _, _, _, _, _, _, .vLab c _, _, _ => by
      dsimp only [Mso.Formula.renameVS, msoToDyn]; split_ifs <;> rfl
  | _, _, _, _, _, _, _, .eLab _ _, _, _ => rfl
  | _, _, _, _, _, σ, g, .vMem _ X, hσ, _ => by
      simp only [Mso.Formula.renameVS, msoToDyn, dynMapVS, hσ X]
  | _, _, _, _, _, _, _, .eMem _ _, _, _ => rfl
  | _, _, _, _, _, _, _, .bot, _, _ => rfl
  | _, _, _, _, _, σ, g, .neg φ, hσ, hsh => by
      simp only [Mso.Formula.renameVS, msoToDyn, dynMapVS, msoToDyn_renameVS σ g φ hσ hsh]
  | _, _, _, _, _, σ, g, .and φ ψ, hσ, hsh => by
      simp only [Mso.Formula.renameVS, msoToDyn, dynMapVS,
        msoToDyn_renameVS σ g φ hσ hsh, msoToDyn_renameVS σ g ψ hσ hsh]
  | _, _, _, _, _, σ, g, .exV φ, hσ, hsh => by
      simp only [Mso.Formula.renameVS, msoToDyn, dynMapVS, msoToDyn_renameVS σ g φ hσ hsh]
  | _, _, _, _, _, σ, g, .exE φ, hσ, hsh => by
      simp only [Mso.Formula.renameVS, msoToDyn, dynMapVS, msoToDyn_renameVS σ g φ hσ hsh]
  | _, _, nV₁, nV₂, _, σ, g, .exVS φ, hσ, hsh => by
      simp only [Mso.Formula.renameVS, msoToDyn, dynMapVS]
      have h0 : g nV₁ = nV₂ := by simpa using hsh 0
      rw [h0]
      congr 1
      refine msoToDyn_renameVS (liftFinVS σ) g φ ?_ (fun k => by
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hsh (k + 1))
      intro X
      refine Fin.cases ?_ (fun Y => ?_) X
      · simp [liftFinVS, h0]
      · simp only [liftFinVS, Fin.cases_succ, Fin.val_succ]
        have h1 : nV₁ + 1 - 1 - (Y.1 + 1) = nV₁ - 1 - Y.1 := by wr_omega
        have h2 : nV₂ + 1 - 1 - ((σ Y).1 + 1) = nV₂ - 1 - (σ Y).1 := by wr_omega
        rw [h1, h2, hσ Y]
  | _, _, _, _, _, σ, g, .exES φ, hσ, hsh => by
      simp only [Mso.Formula.renameVS, msoToDyn, dynMapVS, msoToDyn_renameVS σ g φ hσ hsh]

/-! ## `msoToDyn` on `conj`, `disj`, and `exVSN` -/

theorem encode_msoToDyn_conj {nv ne nV nE : ℕ} (fs : List (Mso.Formula 2 1 nv ne nV nE)) :
    (msoToDyn (Mso.Formula.conj fs)).encode =
      (fs.flatMap fun φ => 8 :: (msoToDyn φ).encode) ++ [7, 0] := by
  induction fs with
  | nil => rfl
  | cons φ tl ih =>
    simp only [Mso.Formula.conj, msoToDyn, MSO2Formula.encode, List.flatMap_cons,
      List.cons_append, List.append_assoc, ih]

theorem encode_msoToDyn_disj {nv ne nV nE : ℕ} (fs : List (Mso.Formula 2 1 nv ne nV nE)) :
    (msoToDyn (Mso.Formula.disj fs)).encode =
      (fs.flatMap fun φ => [7, 8, 7] ++ (msoToDyn φ).encode ++ [7]) ++ [0] := by
  induction fs with
  | nil => rfl
  | cons φ tl ih =>
    simp only [Mso.Formula.disj, Mso.Formula.or, msoToDyn, MSO2Formula.encode, List.flatMap_cons,
      List.cons_append, List.nil_append, List.append_assoc, ih]

theorem encode_msoToDyn_exVSN {nv ne nE : ℕ} :
    ∀ (k nV : ℕ) (φ : Mso.Formula 2 1 nv ne (nV + k) nE),
      (msoToDyn (Mso.Formula.exVSN k φ)).encode =
        ((List.range k).flatMap fun i => [11, nV + i]) ++ (msoToDyn φ).encode
  | 0, _, _ => by simp [Mso.Formula.exVSN]
  | k + 1, nV, φ => by
    simp only [Mso.Formula.exVSN, encode_msoToDyn_exVSN k nV (.exVS φ), msoToDyn,
      MSO2Formula.encode, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.append_assoc, List.cons_append, List.nil_append]

/-! ## Concrete templates for `squareGridDynFormula p` -/

/-- Constant 18-word outer header of `squareGridDynFormula p`. -/
def sqHdr : List ℕ :=
  [11, 0, 8, 8, 4, 0, 0, 7, 9, 1, 8, 4, 1, 0, 7, 1, 1, 0]

/-- Prototype formula for `vConnected`. -/
def protoVConn : Mso.Formula 2 1 0 0 1 1 := Mso.Formula.vConnected 0
/-- Prototype formula for `vDisjoint`. -/
def protoVDisj : Mso.Formula 2 1 0 0 2 1 := Mso.Formula.vDisjoint 1 0
/-- Prototype formula for grid-edge adjacency between two branches. -/
def protoEdgeBetw : Mso.Formula 2 1 0 0 2 1 :=
  .exV (.exV (.and (.vMem 1 1) (.and (.vMem 0 0) (Mso.Formula.adj 1 0))))
/-- Prototype formula for Clauses 5 and 6 (using `iVL = 0`). -/
def protoC5 : Mso.Formula 2 1 0 0 1 1 :=
  .allE (.imp (.eMem 0 0)
    (.exV (.exV (.and (.neg (.vEq 1 0))
      (.and (.vMem 1 0) (.and (.vMem 0 0) (.and (.inc 1 0) (.inc 0 0))))))))
def protoC6 : Mso.Formula 2 1 0 0 1 1 :=
  .allV (.imp (.vMem 0 0) (Mso.Formula.degTwoInE 0 0))
/-- Prototype formula for `segConnectedInE`. -/
def protoSegConn : Mso.Formula 2 1 0 0 2 1 := Mso.Formula.segConnectedInE 1 0 0
/-- Prototype formula for `uniqueEdgeBetweenInE`. -/
def protoUniqEdge : Mso.Formula 2 1 0 0 2 1 := Mso.Formula.uniqueEdgeBetweenInE 1 0 0
/-- Prototype formula for `noEdgeBetweenInE`. -/
def protoNoEdge : Mso.Formula 2 1 0 0 2 1 := Mso.Formula.noEdgeBetweenInE 1 0 0
/-- Prototype formula for Clauses 9a–11b (with `0=Pkt, 1=B, 2=VL, 3=Ctr, 4=X`). -/
def protoC9to11 : Mso.Formula 2 1 0 0 5 1 :=
  Mso.Formula.conj [
    Mso.Formula.isCompOff 1 2,
    Mso.Formula.vSubset 3 1,
    .allV (.iff (.vMem 0 0) (.or (.vMem 0 1) (.vMem 0 2))),
    .allV (.imp (.vMem 0 0) (.neg (.vLab ⟨1, by wr_omega⟩ 0))),
    Mso.Formula.noK5NoK33In 0,
    Mso.Formula.vSingleton 4,
    Mso.Formula.vSubset 4 3 ]

def fVSVConn : ℕ → EmitAtom | 0 => .aAdd 0 | k + 1 => .cAdd k
def fVS2 : ℕ → EmitAtom | 0 => .aAdd 0 | 1 => .bAdd 0 | k + 2 => .cAdd k
def fVS1 : ℕ → EmitAtom | 0 => .aAdd 0 | k + 1 => .cAdd k
def fVS9to11 : ℕ → EmitAtom
  | 0 => .lit 0 | 1 => .bAdd 0 | 2 => .aAdd 0 | 3 => .aAdd 1 | 4 => .aAdd 2 | k + 5 => .cAdd k

def tplVConnC : List EmitAtom := .lit 8 :: compileDynVS fVSVConn (msoToDyn protoVConn)
def tplVDisjC : List EmitAtom := .lit 8 :: compileDynVS fVS2 (msoToDyn protoVDisj)
def tplEdgeBetwC : List EmitAtom := .lit 8 :: compileDynVS fVS2 (msoToDyn protoEdgeBetw)
def tplC4Hdr : List EmitAtom :=
  [.lit 8, .lit 7, .lit 9, .lit 1, .lit 7, .lit 7, .lit 8, .lit 7, .lit 7,
   .lit 4, .lit 1, .aAdd 0, .lit 7]
def tplC56 : List EmitAtom :=
  (.lit 8 :: compileDynVS fVS1 (msoToDyn protoC5)) ++
  (.lit 8 :: compileDynVS fVS1 (msoToDyn protoC6))
def tplSegConnC : List EmitAtom := .lit 8 :: compileDynVS fVS2 (msoToDyn protoSegConn)
def tplUniqEdgeC : List EmitAtom := .lit 8 :: compileDynVS fVS2 (msoToDyn protoUniqEdge)
def tplNoEdgeC : List EmitAtom := .lit 8 :: compileDynVS fVS2 (msoToDyn protoNoEdge)
def tplC9to11 : List EmitAtom := compileDynVS fVS9to11 (msoToDyn protoC9to11)

/-! ## `renameVS` preservation for MSO combinators -/

private lemma renameVS_conj {lv le nv ne nV₁ nV₂ nE : ℕ} (σ : Fin nV₁ → Fin nV₂)
    (fs : List (Mso.Formula lv le nv ne nV₁ nE)) :
    (Mso.Formula.conj fs).renameVS σ = Mso.Formula.conj (fs.map (Mso.Formula.renameVS σ)) := by
  induction fs with
  | nil => rfl
  | cons φ tl ih => simp [Mso.Formula.conj, Mso.Formula.renameVS, ih]

private lemma renameVS_vSubset {lv le nv ne nV₁ nV₂ nE : ℕ} (σ : Fin nV₁ → Fin nV₂)
    (X Y : Fin nV₁) :
    (Mso.Formula.vSubset X Y : Mso.Formula lv le nv ne nV₁ nE).renameVS σ =
      Mso.Formula.vSubset (σ X) (σ Y) := rfl

private lemma renameVS_adj {lv le nv ne nV₁ nV₂ nE : ℕ} (σ : Fin nV₁ → Fin nV₂)
    (x y : Fin nv) :
    (Mso.Formula.adj x y : Mso.Formula lv le nv ne nV₁ nE).renameVS σ =
      Mso.Formula.adj x y := rfl

private lemma renameVS_vDisjoint {lv le nv ne nV₁ nV₂ nE : ℕ} (σ : Fin nV₁ → Fin nV₂)
    (X Y : Fin nV₁) :
    (Mso.Formula.vDisjoint X Y : Mso.Formula lv le nv ne nV₁ nE).renameVS σ =
      Mso.Formula.vDisjoint (σ X) (σ Y) := rfl

private lemma renameVS_vConnected {lv le nv ne nV₁ nV₂ nE : ℕ} (σ : Fin nV₁ → Fin nV₂)
    (X : Fin nV₁) :
    (Mso.Formula.vConnected X : Mso.Formula lv le nv ne nV₁ nE).renameVS σ =
      Mso.Formula.vConnected (σ X) := rfl

private lemma renameVS_isCompOff {lv le nv ne nV₁ nV₂ nE : ℕ} (σ : Fin nV₁ → Fin nV₂)
    (B X : Fin nV₁) :
    (Mso.Formula.isCompOff B X : Mso.Formula lv le nv ne nV₁ nE).renameVS σ =
      Mso.Formula.isCompOff (σ B) (σ X) := rfl

private lemma renameVS_exVSN {lv le nv ne nE : ℕ} :
    ∀ (k : ℕ) {nV₁ nV₂ : ℕ} (σ : Fin nV₁ → Fin nV₂)
      (φ : Mso.Formula lv le nv ne (nV₁ + k) nE),
      (Mso.Formula.exVSN k φ).renameVS σ =
        Mso.Formula.exVSN k (φ.renameVS (fun x : Fin (nV₁ + k) =>
          if h : x.1 < k then ⟨x.1, by wr_omega⟩
          else ⟨k + (σ ⟨x.1 - k, by wr_omega⟩).1, by wr_omega⟩))
  | 0, nV₁, nV₂, σ, φ => by
    simp only [Mso.Formula.exVSN]
    congr 1; funext x
    simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, Nat.zero_add, Fin.eta]
  | k + 1, nV₁, nV₂, σ, φ => by
    simp only [Mso.Formula.exVSN]
    rw [renameVS_exVSN k σ (.exVS φ)]
    congr 1
    simp only [Mso.Formula.renameVS]
    congr 1; congr 1
    funext x
    by_cases hx0 : x.1 = 0
    · have hx : x = 0 := Fin.ext hx0
      subst hx
      simp [liftFinVS]
    · have hpred : x = (⟨x.1 - 1, by wr_omega⟩ : Fin (nV₁ + k)).succ := Fin.ext (by simp; wr_omega)
      rw [hpred]
      simp only [liftFinVS, Fin.cases_succ, Fin.val_succ]
      by_cases hlt : x.1 - 1 < k
      · simp only [hlt, ↓reduceDIte, show x.1 - 1 + 1 < k + 1 by wr_omega]
        exact Fin.ext (by simp)
      · simp only [hlt, ↓reduceDIte, show ¬ x.1 - 1 + 1 < k + 1 by wr_omega]
        apply Fin.ext
        simp only [Fin.val_succ]
        have heq : x.1 - 1 - k = x.1 - 1 + 1 - (k + 1) := by wr_omega
        have hfin : (⟨x.1 - 1 - k, by wr_omega⟩ : Fin nV₁) = ⟨x.1 - 1 + 1 - (k + 1), by wr_omega⟩ := Fin.ext heq
        rw [hfin]; wr_omega

private lemma renameVS_hasMinorIn {lv le nv ne nV₁ nV₂ nE : ℕ} (σ : Fin nV₁ → Fin nV₂)
    (H : Graph) (U : Fin nV₁) :
    (Mso.Formula.hasMinorIn H U : Mso.Formula lv le nv ne nV₁ nE).renameVS σ =
      Mso.Formula.hasMinorIn H (σ U) := by
  unfold Mso.Formula.hasMinorIn
  rw [renameVS_exVSN]
  congr 1
  simp only [Mso.Formula.renameVS, renameVS_conj, List.map_map, List.map_flatMap]
  congr 1
  · congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Mso.Formula.renameVS, renameVS_vSubset, renameVS_vConnected]
    have h1 : (if h : (Mso.Formula.boundVS (nV := nV₁) i).1 < H.n then
        (⟨(Mso.Formula.boundVS (nV := nV₁) i).1, by wr_omega⟩ : Fin (nV₂ + H.n))
        else ⟨H.n + (σ ⟨(Mso.Formula.boundVS (nV := nV₁) i).1 - H.n, by wr_omega⟩).1, by wr_omega⟩) =
        Mso.Formula.boundVS i := by
      simp [Mso.Formula.boundVS, i.2]
    have h2 : (if h : (Mso.Formula.shiftVS H.n U).1 < H.n then
        (⟨(Mso.Formula.shiftVS H.n U).1, by wr_omega⟩ : Fin (nV₂ + H.n))
        else ⟨H.n + (σ ⟨(Mso.Formula.shiftVS H.n U).1 - H.n, by wr_omega⟩).1, by wr_omega⟩) =
        Mso.Formula.shiftVS H.n (σ U) := by
      simp only [Mso.Formula.shiftVS, show ¬ H.n + U.1 < H.n by wr_omega, ↓reduceDIte,
        Nat.add_sub_cancel_left, Fin.eta]
    rw [h1, h2]
  · congr 1
    · congr 1
      refine List.flatMap_congr fun i _ => ?_
      rw [List.map_filterMap]
      refine List.filterMap_congr fun j _ => ?_
      split_ifs with hij
      · simp only [Option.map_some, renameVS_vDisjoint]
        congr 1; congr 1 <;> simp [Mso.Formula.boundVS, i.2, j.2]
      · rfl
    · congr 1
      rw [List.map_filterMap]
      refine List.filterMap_congr fun e _ => ?_
      split_ifs with he
      · simp only [Option.map_some, Mso.Formula.renameVS, renameVS_adj, Mso.Formula.boundVS,
          he.1, he.2, ↓reduceDIte]
      · rfl

private lemma renameVS_noK5NoK33In {lv le nv ne nV₁ nV₂ nE : ℕ} (σ : Fin nV₁ → Fin nV₂)
    (U : Fin nV₁) :
    (Mso.Formula.noK5NoK33In U : Mso.Formula lv le nv ne nV₁ nE).renameVS σ =
      Mso.Formula.noK5NoK33In (σ U) := by
  simp [Mso.Formula.noK5NoK33In, Mso.Formula.renameVS, renameVS_hasMinorIn]

/-! ## Exact decomposition of `(squareGridDynFormula p).encode` -/

/-- Words for Clause 1 (`vConnected` over all `N` branches). -/
def sqC1Words (N : ℕ) : List ℕ :=
  8 :: ((List.range N).flatMap fun g => tplVConnC.map (EmitAtom.eval (N - g) 0 (N + 4))) ++ [7, 0]

/-- Words for Clause 2 (`vDisjoint` over all pairs `g₁ < g₂ < N`). -/
def sqC2Words (N : ℕ) : List ℕ :=
  8 :: ((List.range N).flatMap fun g₁ =>
    (List.range N).flatMap fun g₂ =>
      if g₁ < g₂ then tplVDisjC.map (EmitAtom.eval (N - g₁) (N - g₂) 0) else []) ++ [7, 0]

/-- Words for Clause 3 (grid adjacencies over `(grid h h).edges`). -/
def sqC3Words (h N : ℕ) : List ℕ :=
  8 :: ((grid h h).edges.flatMap fun e =>
    tplEdgeBetwC.map (EmitAtom.eval (N - e.1) (N - e.2) 0)) ++ [7, 0]

/-- Words for Clause 4 (`VL ⊆ ⋃ ring`). -/
def sqC4Words (h N L : ℕ) : List ℕ :=
  tplC4Hdr.map (EmitAtom.eval (N + 1) 0 0) ++
  ((List.range L).flatMap fun k => [7, 8, 7, 4, 1, N - ringVert h 0 k, 7]) ++ [0]

/-- Words for Clauses 5 and 6. -/
def sqC56Words (N : ℕ) : List ℕ :=
  tplC56.map (EmitAtom.eval (N + 1) 0 0)

/-- Words for Clause 7 (`segConnectedInE` over `0 .. L - 1`). -/
def sqC7Words (h N L : ℕ) : List ℕ :=
  8 :: ((List.range L).flatMap fun k =>
    tplSegConnC.map (EmitAtom.eval (N + 1) (N - ringVert h 0 k) (N + 4))) ++ [7, 0]

/-- Words for Clause 8a (`uniqueEdgeBetweenInE` around the cycle). -/
def sqC8aWords (h N L : ℕ) : List ℕ :=
  8 :: ((List.range L).flatMap fun k =>
    tplUniqEdgeC.map (EmitAtom.eval (N - ringVert h 0 k) (N - ringVert h 0 ((k + 1) % L)) 0)) ++ [7, 0]

/-- Words for Clause 8b (`noEdgeBetweenInE` for non-consecutive cycle pairs). -/
def sqC8bWords (h N L : ℕ) : List ℕ :=
  8 :: ((List.range L).flatMap fun k₁ =>
    (List.range L).flatMap fun k₂ =>
      if k₁ < k₂ ∧ k₂ ≠ (k₁ + 1) % L ∧ k₁ ≠ (k₂ + 1) % L then
        tplNoEdgeC.map (EmitAtom.eval (N - ringVert h 0 k₁) (N - ringVert h 0 k₂) 0)
      else []) ++ [7, 0]

/-- Words for Clauses 9a–11b plus closing `[7, 0]`. -/
def sqC9to11Words (N cIdx : ℕ) : List ℕ :=
  tplC9to11.map (EmitAtom.eval (N + 1) (N - cIdx) (N + 4))

/-- Helper: `finRange n` flatMap equals `range n` flatMap. -/
private lemma flatMap_finRange_eq {α : Type*} (n : ℕ) (f : ℕ → List α) :
    (List.finRange n).flatMap (fun i => f i.1) = (List.range n).flatMap f := by
  have h : List.finRange n = (List.range n).attach.map fun ⟨i, hi⟩ => ⟨i, List.mem_range.mp hi⟩ := by
    apply List.ext_getElem (by simp); intro i h1 h2; simp
  rw [h, List.flatMap_map]
  have h1 : ∀ (l : List ℕ), l.attach.flatMap (fun x => f x.1) = l.flatMap f := by
    intro l; induction l with
    | nil => rfl
    | cons a tl ih => simp [List.attach_cons, List.flatMap_cons, List.flatMap_map, ih]
  exact h1 (List.range n)

private lemma flatMap_flatMap' {α β γ : Type*} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap fun x => (f x).flatMap g := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [List.flatMap_cons, List.flatMap_append, ih]

private def hasNoCAdd : List EmitAtom → Bool
  | [] => true
  | .cAdd _ :: _ => false
  | _ :: tl => hasNoCAdd tl

private lemma map_eval_noCAdd (tpl : List EmitAtom) (h : hasNoCAdd tpl = true) (a b c₁ c₂ : ℕ) :
    tpl.map (EmitAtom.eval a b c₁) = tpl.map (EmitAtom.eval a b c₂) := by
  induction tpl with
  | nil => rfl
  | cons x tl ih =>
    cases x with
    | cAdd _ => simp [hasNoCAdd] at h
    | lit v => simp only [hasNoCAdd] at h; simp [EmitAtom.eval, ih h]
    | aAdd k => simp only [hasNoCAdd] at h; simp [EmitAtom.eval, ih h]
    | bAdd k => simp only [hasNoCAdd] at h; simp [EmitAtom.eval, ih h]

/-- Exact structural decomposition of `(squareGridDynFormula p).encode` for every `p : ℕ`. -/
theorem squareGridDynFormula_encode_eq (p : ℕ) :
    let h := hParam p
    let N := h * h
    let L := ringLen h 0
    let cIdx := gridVertex h (gridCenterRow p) (gridCenterRow p)
    (squareGridDynFormula p).encode =
      sqHdr ++
      ((List.range (N + 3)).flatMap fun i => [11, 1 + i]) ++ [12, 0] ++
      sqC1Words N ++ sqC2Words N ++ sqC3Words h N ++ sqC4Words h N L ++
      sqC56Words N ++ sqC7Words h N L ++ sqC8aWords h N L ++ sqC8bWords h N L ++
      sqC9to11Words N cIdx := by
  intro h N L cIdx
  have hh5 : 5 ≤ h := hParam_ge_five p
  have hL8 : 8 ≤ L := ringLen_pos (by wr_omega)
  have hc_lt : gridCenterRow p < h := by have := hParam_eq p; wr_omega
  have hcIdx_lt : cIdx < N := gridVertex_lt hc_lt hc_lt
  unfold squareGridDynFormula squareGridQuery
  simp only [MSO2Formula.encode]
  -- Peel off `sqHdr` and `exVSN N (.exVS (.exVS (.exVS (.exES _))))`
  rw [encode_msoToDyn_exVSN N 1]
  simp only [msoToDyn, MSO2Formula.encode]
  have hpref : ∀ rest : List ℕ,
      11 :: 0 :: 8 :: (8 :: ([4, 0, 0] ++ 7 :: 9 :: 1 :: 8 :: ([4, 1, 0] ++ [7, 1, 1, 0])) ++
        (((List.range N).flatMap fun i => [11, 1 + i]) ++
         11 :: (1 + N) :: 11 :: (1 + N + 1) :: 11 :: (1 + N + 1 + 1) :: 12 :: 0 :: rest)) =
      sqHdr ++ ((List.range (N + 3)).flatMap fun i => [11, 1 + i]) ++ [12, 0] ++ rest := by
    intro rest
    have hr : List.range (N + 3) = List.range N ++ [N, N + 1, N + 2] := by
      rw [show N + 3 = N + 1 + 1 + 1 by wr_omega, List.range_succ, List.range_succ, List.range_succ]
      simp [List.append_assoc]
    rw [hr, List.flatMap_append]
    simp only [sqHdr, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.append_assoc]
    have h1 : 1 + N + 1 = 1 + (N + 1) := by wr_omega
    have h2 : 1 + (N + 1) + 1 = 1 + (N + 2) := by wr_omega
    rw [h1, h2]
  rw [hpref]
  simp only [List.append_assoc]
  congr 1; congr 1; congr 1
  -- Now compare the 16-clause `conj`!
  -- Split off the last 7 clauses as `protoC9to11.renameVS σ9`!
  let iPkt : Fin (1 + N + 3) := ⟨0, by wr_omega⟩
  let iB   : Fin (1 + N + 3) := ⟨1, by wr_omega⟩
  let iVL  : Fin (1 + N + 3) := ⟨2, by wr_omega⟩
  let iBr  (g : Fin N) : Fin (1 + N + 3) := ⟨3 + g.1, by wr_omega⟩
  let iX   : Fin (1 + N + 3) := ⟨3 + N, by wr_omega⟩
  let gRing (k : Fin L) : Fin N := ⟨ringVert h 0 k.1, ringVert_lt (by wr_omega) k.2⟩
  let gCtr : Fin N := ⟨cIdx, hcIdx_lt⟩
  -- Rewrite the `conj` list as 9 head clauses ++ 7 tail clauses!
  have htail_eq :
      Mso.Formula.conj [
        Mso.Formula.isCompOff iB iVL,
        Mso.Formula.vSubset (iBr gCtr) iB,
        .allV (.iff (.vMem 0 iPkt) (.or (.vMem 0 iB) (.vMem 0 iVL))),
        .allV (.imp (.vMem 0 iPkt) (.neg (.vLab ⟨1, by wr_omega⟩ 0))),
        Mso.Formula.noK5NoK33In iPkt,
        Mso.Formula.vSingleton iX,
        Mso.Formula.vSubset iX (iBr gCtr) ] =
      protoC9to11.renameVS (fun x : Fin 5 => match x.1 with
        | 0 => iPkt | 1 => iB | 2 => iVL | 3 => iBr gCtr | _ => iX) := by
    simp only [protoC9to11, renameVS_conj, List.map_cons, List.map_nil, renameVS_isCompOff,
      renameVS_vSubset, renameVS_noK5NoK33In]
    rfl
  -- Helper lemmas evaluating each template via `msoToDyn_renameVS` + `eval_compileDynVS`
  have hvconn : ∀ g : Fin N,
      8 :: (msoToDyn (Mso.Formula.vConnected (iBr g) : Mso.Formula 2 1 0 0 (1 + N + 3) 1)).encode =
        tplVConnC.map (EmitAtom.eval (N - g.1) 0 (N + 4)) := by
    intro g
    have hren : (Mso.Formula.vConnected (iBr g) : Mso.Formula 2 1 0 0 (1 + N + 3) 1) =
        protoVConn.renameVS (fun _ => iBr g) := rfl
    rw [hren, msoToDyn_renameVS _ (fun k => (fVSVConn k).eval (N - g.1) 0 (N + 4)) protoVConn]
    · simp only [tplVConnC, List.map_cons, EmitAtom.eval, eval_compileDynVS]
    · intro X; simp [fVSVConn, EmitAtom.eval, iBr]; wr_omega
    · intro k; rw [Nat.add_comm 1 k]; simp [fVSVConn, EmitAtom.eval]; wr_omega
  have hvdisj : ∀ g₁ g₂ : Fin N,
      8 :: (msoToDyn (Mso.Formula.vDisjoint (iBr g₁) (iBr g₂) : Mso.Formula 2 1 0 0 (1 + N + 3) 1)).encode =
        tplVDisjC.map (EmitAtom.eval (N - g₁.1) (N - g₂.1) 0) := by
    intro g₁ g₂
    have hren : (Mso.Formula.vDisjoint (iBr g₁) (iBr g₂) : Mso.Formula 2 1 0 0 (1 + N + 3) 1) =
        protoVDisj.renameVS (fun x : Fin 2 => if x.1 = 1 then iBr g₁ else iBr g₂) := rfl
    rw [hren, msoToDyn_renameVS _ (fun k => (fVS2 k).eval (N - g₁.1) (N - g₂.1) (N + 4)) protoVDisj]
    · have hnoC : tplVDisjC.map (EmitAtom.eval (N - g₁.1) (N - g₂.1) (N + 4)) =
          tplVDisjC.map (EmitAtom.eval (N - g₁.1) (N - g₂.1) 0) :=
        map_eval_noCAdd tplVDisjC (by decide) _ _ _ _
      rw [← hnoC]; simp only [tplVDisjC, List.map_cons, EmitAtom.eval, eval_compileDynVS]
    · intro X; fin_cases X <;> simp [fVS2, EmitAtom.eval, iBr] <;> wr_omega
    · intro k; rw [Nat.add_comm 2 k]; simp [fVS2, EmitAtom.eval]; wr_omega
  have hedge : ∀ g₁ g₂ : Fin N,
      8 :: (msoToDyn (.exV (.exV (.and (.vMem 1 (iBr g₁)) (.and (.vMem 0 (iBr g₂))
          (Mso.Formula.adj 1 0)))) : Mso.Formula 2 1 0 0 (1 + N + 3) 1)).encode =
        tplEdgeBetwC.map (EmitAtom.eval (N - g₁.1) (N - g₂.1) 0) := by
    intro g₁ g₂
    have hren : (.exV (.exV (.and (.vMem 1 (iBr g₁)) (.and (.vMem 0 (iBr g₂))
        (Mso.Formula.adj 1 0)))) : Mso.Formula 2 1 0 0 (1 + N + 3) 1) =
        protoEdgeBetw.renameVS (fun x : Fin 2 => if x.1 = 1 then iBr g₁ else iBr g₂) := rfl
    rw [hren, msoToDyn_renameVS _ (fun k => (fVS2 k).eval (N - g₁.1) (N - g₂.1) (N + 4)) protoEdgeBetw]
    · have hnoC : tplEdgeBetwC.map (EmitAtom.eval (N - g₁.1) (N - g₂.1) (N + 4)) =
          tplEdgeBetwC.map (EmitAtom.eval (N - g₁.1) (N - g₂.1) 0) :=
        map_eval_noCAdd tplEdgeBetwC (by decide) _ _ _ _
      rw [← hnoC]; simp only [tplEdgeBetwC, List.map_cons, EmitAtom.eval, eval_compileDynVS]
    · intro X; fin_cases X <;> simp [fVS2, EmitAtom.eval, iBr] <;> wr_omega
    · intro k; rw [Nat.add_comm 2 k]; simp [fVS2, EmitAtom.eval]; wr_omega
  have hseg : ∀ k : Fin L,
      8 :: (msoToDyn (Mso.Formula.segConnectedInE iVL (iBr (gRing k)) 0 :
          Mso.Formula 2 1 0 0 (1 + N + 3) 1)).encode =
        tplSegConnC.map (EmitAtom.eval (N + 1) (N - ringVert h 0 k.1) (N + 4)) := by
    intro k
    have hren : (Mso.Formula.segConnectedInE iVL (iBr (gRing k)) 0 :
        Mso.Formula 2 1 0 0 (1 + N + 3) 1) =
        protoSegConn.renameVS (fun x : Fin 2 => if x.1 = 1 then iVL else iBr (gRing k)) := rfl
    rw [hren, msoToDyn_renameVS _ (fun j => (fVS2 j).eval (N + 1) (N - ringVert h 0 k.1) (N + 4)) protoSegConn]
    · simp only [tplSegConnC, List.map_cons, EmitAtom.eval, eval_compileDynVS]
    · intro X; fin_cases X <;> simp [fVS2, EmitAtom.eval, iVL, iBr, gRing] <;> wr_omega
    · intro j; rw [Nat.add_comm 2 j]; simp [fVS2, EmitAtom.eval]; wr_omega
  have huniq : ∀ k : Fin L,
      8 :: (msoToDyn (Mso.Formula.uniqueEdgeBetweenInE (iBr (gRing k))
          (iBr (gRing ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩)) 0 :
          Mso.Formula 2 1 0 0 (1 + N + 3) 1)).encode =
        tplUniqEdgeC.map (EmitAtom.eval (N - ringVert h 0 k.1) (N - ringVert h 0 ((k.1 + 1) % L)) 0) := by
    intro k
    let k' : Fin L := ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩
    have hren : (Mso.Formula.uniqueEdgeBetweenInE (iBr (gRing k)) (iBr (gRing k')) 0 :
        Mso.Formula 2 1 0 0 (1 + N + 3) 1) =
        protoUniqEdge.renameVS (fun x : Fin 2 => if x.1 = 1 then iBr (gRing k) else iBr (gRing k')) := rfl
    rw [hren, msoToDyn_renameVS _ (fun j => (fVS2 j).eval (N - ringVert h 0 k.1) (N - ringVert h 0 k'.1) (N + 4)) protoUniqEdge]
    · have hnoC : tplUniqEdgeC.map (EmitAtom.eval (N - ringVert h 0 k.1) (N - ringVert h 0 k'.1) (N + 4)) =
          tplUniqEdgeC.map (EmitAtom.eval (N - ringVert h 0 k.1) (N - ringVert h 0 k'.1) 0) :=
        map_eval_noCAdd tplUniqEdgeC (by decide) _ _ _ _
      rw [← hnoC]; simp only [tplUniqEdgeC, List.map_cons, EmitAtom.eval, eval_compileDynVS]
    · intro X; fin_cases X <;> simp [fVS2, EmitAtom.eval, iBr, gRing, k'] <;> wr_omega
    · intro j; rw [Nat.add_comm 2 j]; simp [fVS2, EmitAtom.eval]; wr_omega
  have hnoedg : ∀ k₁ k₂ : Fin L,
      8 :: (msoToDyn (Mso.Formula.noEdgeBetweenInE (iBr (gRing k₁)) (iBr (gRing k₂)) 0 :
          Mso.Formula 2 1 0 0 (1 + N + 3) 1)).encode =
        tplNoEdgeC.map (EmitAtom.eval (N - ringVert h 0 k₁.1) (N - ringVert h 0 k₂.1) 0) := by
    intro k₁ k₂
    have hren : (Mso.Formula.noEdgeBetweenInE (iBr (gRing k₁)) (iBr (gRing k₂)) 0 :
        Mso.Formula 2 1 0 0 (1 + N + 3) 1) =
        protoNoEdge.renameVS (fun x : Fin 2 => if x.1 = 1 then iBr (gRing k₁) else iBr (gRing k₂)) := rfl
    rw [hren, msoToDyn_renameVS _ (fun j => (fVS2 j).eval (N - ringVert h 0 k₁.1) (N - ringVert h 0 k₂.1) (N + 4)) protoNoEdge]
    · have hnoC : tplNoEdgeC.map (EmitAtom.eval (N - ringVert h 0 k₁.1) (N - ringVert h 0 k₂.1) (N + 4)) =
          tplNoEdgeC.map (EmitAtom.eval (N - ringVert h 0 k₁.1) (N - ringVert h 0 k₂.1) 0) :=
        map_eval_noCAdd tplNoEdgeC (by decide) _ _ _ _
      rw [← hnoC]; simp only [tplNoEdgeC, List.map_cons, EmitAtom.eval, eval_compileDynVS]
    · intro X; fin_cases X <;> simp [fVS2, EmitAtom.eval, iBr, gRing] <;> wr_omega
    · intro j; rw [Nat.add_comm 2 j]; simp [fVS2, EmitAtom.eval]; wr_omega
  have hc56 :
      8 :: (msoToDyn (protoC5.renameVS (fun _ => iVL) : Mso.Formula 2 1 0 0 (1 + N + 3) 1)).encode ++
      8 :: (msoToDyn (protoC6.renameVS (fun _ => iVL) : Mso.Formula 2 1 0 0 (1 + N + 3) 1)).encode =
        sqC56Words N := by
    rw [msoToDyn_renameVS _ (fun j => (fVS1 j).eval (N + 1) 0 (N + 4)) protoC5,
        msoToDyn_renameVS _ (fun j => (fVS1 j).eval (N + 1) 0 (N + 4)) protoC6]
    · have hnoC : tplC56.map (EmitAtom.eval (N + 1) 0 (N + 4)) =
          tplC56.map (EmitAtom.eval (N + 1) 0 0) :=
        map_eval_noCAdd tplC56 (by decide) _ _ _ _
      unfold sqC56Words; rw [← hnoC]
      simp only [tplC56, List.map_append, List.map_cons, EmitAtom.eval, eval_compileDynVS]
    · intro X; simp [fVS1, EmitAtom.eval, iVL]; wr_omega
    · intro j; rw [Nat.add_comm 1 j]; simp [fVS1, EmitAtom.eval]; wr_omega
    · intro X; simp [fVS1, EmitAtom.eval, iVL]; wr_omega
    · intro j; rw [Nat.add_comm 1 j]; simp [fVS1, EmitAtom.eval]; wr_omega
  have hc9to11 :
      (msoToDyn (protoC9to11.renameVS (fun x : Fin 5 => match x.1 with
        | 0 => iPkt | 1 => iB | 2 => iVL | 3 => iBr gCtr | _ => iX))).encode =
        sqC9to11Words N cIdx := by
    rw [msoToDyn_renameVS _ (fun j => (fVS9to11 j).eval (N + 1) (N - cIdx) (N + 4)) protoC9to11]
    · simp only [sqC9to11Words, tplC9to11, eval_compileDynVS]
    · intro X; fin_cases X <;> simp [fVS9to11, EmitAtom.eval, iPkt, iB, iVL, iBr, iX, gCtr] <;> wr_omega
    · intro j; rw [Nat.add_comm 5 j]; simp [fVS9to11, EmitAtom.eval]; wr_omega
  -- Match each of the first 9 clauses and the 7-clause tail cleanly!
  have h1 : 8 :: (msoToDyn (Mso.Formula.conj ((List.finRange N).map fun g =>
      Mso.Formula.vConnected (iBr g)) : Mso.Formula 2 1 0 0 (1 + N + 3) 1)).encode = sqC1Words N := by
    rw [encode_msoToDyn_conj, List.flatMap_map]
    simp only [hvconn]
    exact congrArg (fun xs => 8 :: xs ++ [7, 0])
      (flatMap_finRange_eq N fun g => tplVConnC.map (EmitAtom.eval (N - g) 0 (N + 4)))
  have h2 : 8 :: (msoToDyn (Mso.Formula.conj ((List.finRange N).flatMap fun g₁ =>
      (List.finRange N).filterMap fun g₂ =>
        if g₁.1 < g₂.1 then some (Mso.Formula.vDisjoint (iBr g₁) (iBr g₂)) else none) :
        Mso.Formula 2 1 0 0 (1 + N + 3) 1)).encode = sqC2Words N := by
    rw [encode_msoToDyn_conj, flatMap_flatMap']
    unfold sqC2Words
    congr 1; congr 1
    rw [← flatMap_finRange_eq]
    refine List.flatMap_congr fun g₁ _ => ?_
    rw [← flatMap_finRange_eq]
    induction (List.finRange N) with
    | nil => rfl
    | cons g₂ tl ih =>
      simp only [List.filterMap_cons, List.flatMap_cons]
      split_ifs with hlt
      · simp only [List.flatMap_cons, hvdisj, ih]
      · simp only [List.nil_append, ih]
  have h3 : 8 :: (msoToDyn (Mso.Formula.conj ((grid h h).edges.filterMap fun e =>
      if he : e.1 < N ∧ e.2 < N then
        some (.exV (.exV (.and (.vMem 1 (iBr ⟨e.1, he.1⟩))
          (.and (.vMem 0 (iBr ⟨e.2, he.2⟩)) (Mso.Formula.adj 1 0)))))
      else none) : Mso.Formula 2 1 0 0 (1 + N + 3) 1)).encode = sqC3Words h N := by
    rw [encode_msoToDyn_conj]
    unfold sqC3Words
    congr 1; congr 1
    have hval := grid_isValid h h
    have hloop : ∀ (es : List (ℕ × ℕ)), (∀ e ∈ es, e.1 < N ∧ e.2 < N) →
        (es.filterMap fun e => if he : e.1 < N ∧ e.2 < N then
          some ((.exV (.exV (.and (.vMem 1 (iBr ⟨e.1, he.1⟩))
            (.and (.vMem 0 (iBr ⟨e.2, he.2⟩)) (Mso.Formula.adj 1 0)))) :
              Mso.Formula 2 1 0 0 (1 + N + 3) 1)) else none).flatMap
          (fun φ => 8 :: (msoToDyn φ).encode) =
        es.flatMap fun e => tplEdgeBetwC.map (EmitAtom.eval (N - e.1) (N - e.2) 0) := by
      intro es hes; induction es with
      | nil => rfl
      | cons e tl ih =>
        have he := hes e (List.mem_cons_self ..)
        simp only [List.filterMap_cons, dite_eq_left_of_eq_true (eq_true he), List.flatMap_cons,
          hedge ⟨e.1, he.1⟩ ⟨e.2, he.2⟩]
        rw [ih (fun e' he' => hes e' (List.mem_cons_of_mem e he'))]
    exact hloop (grid h h).edges (fun e he => hval e he)
  have h4 : 8 :: (msoToDyn (.allV (.imp (.vMem 0 iVL)
      (Mso.Formula.disj ((List.finRange L).map fun k => .vMem 0 (iBr (gRing k))))) :
        Mso.Formula 2 1 0 0 (1 + N + 3) 1)).encode = sqC4Words h N L := by
    simp only [Mso.Formula.allV, Mso.Formula.imp, Mso.Formula.or, msoToDyn, MSO2Formula.encode]
    rw [encode_msoToDyn_disj, List.flatMap_map]
    unfold sqC4Words tplC4Hdr
    simp only [List.map_cons, List.map_nil, EmitAtom.eval, Nat.add_zero, Nat.zero_add,
      Fin.val_zero, Nat.sub_zero, List.cons_append, List.nil_append, msoToDyn,
      MSO2Formula.encode, iVL, iBr, gRing]
    have hsub1 : 1 + N + 3 - 1 - 2 = N + 1 := by wr_omega
    rw [hsub1]
    have hmap : (List.finRange L).flatMap (fun k => [7, 8, 7, 4, 1, 1 + N + 3 - 1 - (3 + ringVert h 0 k.1), 7]) =
        (List.range L).flatMap (fun k => [7, 8, 7, 4, 1, N - ringVert h 0 k, 7]) := by
      rw [← flatMap_finRange_eq]
      refine List.flatMap_congr fun k _ => ?_
      have : 1 + N + 3 - 1 - (3 + ringVert h 0 k.1) = N - ringVert h 0 k.1 := by wr_omega
      rw [this]
    have h4' : 8 :: 7 :: 9 :: 1 :: 7 :: 7 :: 8 :: (7 :: 7 :: 4 :: 1 :: (N + 1) ::
        (7 :: ((List.finRange L).flatMap (fun k => [7, 8, 7, 4, 1, 1 + N + 3 - 1 - (3 + ringVert h 0 k.1), 7]) ++ [0]))) =
        8 :: 7 :: 9 :: 1 :: 7 :: 7 :: 8 :: 7 :: 7 :: 4 :: 1 :: (N + 1) :: 7 ::
        ((List.range L).flatMap (fun k => [7, 8, 7, 4, 1, N - ringVert h 0 k, 7]) ++ [0]) := by
      rw [hmap]
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using h4'
  have h7 : 8 :: (msoToDyn (Mso.Formula.conj ((List.finRange L).map fun k =>
      Mso.Formula.segConnectedInE iVL (iBr (gRing k)) 0) : Mso.Formula 2 1 0 0 (1 + N + 3) 1)).encode =
      sqC7Words h N L := by
    rw [encode_msoToDyn_conj, List.flatMap_map]
    simp only [hseg]
    exact congrArg (fun xs => 8 :: xs ++ [7, 0])
      (flatMap_finRange_eq L fun k => tplSegConnC.map (EmitAtom.eval (N + 1) (N - ringVert h 0 k) (N + 4)))
  have h8a : 8 :: (msoToDyn (Mso.Formula.conj ((List.finRange L).map fun k =>
      Mso.Formula.uniqueEdgeBetweenInE (iBr (gRing k))
        (iBr (gRing ⟨(k.1 + 1) % L, Nat.mod_lt _ (Fin.pos k)⟩)) 0) :
        Mso.Formula 2 1 0 0 (1 + N + 3) 1)).encode = sqC8aWords h N L := by
    rw [encode_msoToDyn_conj, List.flatMap_map]
    simp only [huniq]
    exact congrArg (fun xs => 8 :: xs ++ [7, 0])
      (flatMap_finRange_eq L fun k => tplUniqEdgeC.map (EmitAtom.eval (N - ringVert h 0 k)
        (N - ringVert h 0 ((k + 1) % L)) 0))
  have h8b : 8 :: (msoToDyn (Mso.Formula.conj ((List.finRange L).flatMap fun k₁ =>
      (List.finRange L).filterMap fun k₂ =>
        if k₁.1 < k₂.1 ∧ k₂.1 ≠ (k₁.1 + 1) % L ∧ k₁.1 ≠ (k₂.1 + 1) % L then
          some (Mso.Formula.noEdgeBetweenInE (iBr (gRing k₁)) (iBr (gRing k₂)) 0)
        else none) : Mso.Formula 2 1 0 0 (1 + N + 3) 1)).encode = sqC8bWords h N L := by
    rw [encode_msoToDyn_conj, flatMap_flatMap']
    unfold sqC8bWords
    congr 1; congr 1
    rw [← flatMap_finRange_eq]
    refine List.flatMap_congr fun k₁ _ => ?_
    rw [← flatMap_finRange_eq]
    induction (List.finRange L) with
    | nil => rfl
    | cons k₂ tl ih =>
      simp only [List.filterMap_cons, List.flatMap_cons]
      split_ifs with hlt
      · simp only [List.flatMap_cons, hnoedg, ih]
      · simp only [List.nil_append, ih]
  -- Assemble all 9 + 7 pieces by peeling `conj` one clause at a time without unfolding `noK5NoK33In`!
  have hstep : ∀ (a : Mso.Formula 2 1 0 0 (1 + N + 3) 1) (tl : List _),
      (msoToDyn (Mso.Formula.conj (a :: tl))).encode =
        (8 :: (msoToDyn a).encode) ++ (msoToDyn (Mso.Formula.conj tl)).encode := fun _ _ => rfl
  rw [hstep, hstep, hstep, hstep, hstep, hstep, hstep, hstep, hstep]
  have h5_eq : (protoC5.renameVS (fun _ => iVL) : Mso.Formula 2 1 0 0 (1 + N + 3) 1) =
      .allE (.imp (.eMem 0 0) (.exV (.exV (.and (.neg (.vEq 1 0))
        (.and (.vMem 1 iVL) (.and (.vMem 0 iVL) (.and (.inc 1 0) (.inc 0 0)))))))) := rfl
  have h6_eq : (protoC6.renameVS (fun _ => iVL) : Mso.Formula 2 1 0 0 (1 + N + 3) 1) =
      .allV (.imp (.vMem 0 iVL) (Mso.Formula.degTwoInE 0 0)) := rfl
  dsimp only [iPkt, iB, iVL, iBr, iX, gRing, gCtr] at h1 h2 h3 h4 h5_eq h6_eq h7 h8a h8b htail_eq
  have hgoal :
      (8 :: (msoToDyn (Mso.Formula.conj ((List.finRange N).map fun g =>
          Mso.Formula.vConnected ⟨3 + g.1, by wr_omega⟩) : Mso.Formula 2 1 0 0 (1 + N + 3) 1)).encode) ++
      ((8 :: (msoToDyn (Mso.Formula.conj ((List.finRange N).flatMap fun g₁ =>
          (List.finRange N).filterMap fun g₂ =>
            if g₁.1 < g₂.1 then some (Mso.Formula.vDisjoint ⟨3 + g₁.1, by wr_omega⟩ ⟨3 + g₂.1, by wr_omega⟩)
            else none) : Mso.Formula 2 1 0 0 (1 + N + 3) 1)).encode) ++
      ((8 :: (msoToDyn (Mso.Formula.conj ((grid h h).edges.filterMap fun e =>
          if he : e.1 < N ∧ e.2 < N then
            some (.exV (.exV (.and (.vMem 1 ⟨3 + e.1, by wr_omega⟩)
              (.and (.vMem 0 ⟨3 + e.2, by wr_omega⟩) (Mso.Formula.adj 1 0)))))
          else none) : Mso.Formula 2 1 0 0 (1 + N + 3) 1)).encode) ++
      ((8 :: (msoToDyn (.allV (.imp (.vMem 0 ⟨2, by wr_omega⟩)
          (Mso.Formula.disj ((List.finRange L).map fun k => .vMem 0 ⟨3 + ringVert h 0 k.1, by have : ringVert h 0 k.1 < N := ringVert_lt (by wr_omega) k.2; wr_omega⟩))) :
            Mso.Formula 2 1 0 0 (1 + N + 3) 1)).encode) ++
      ((8 :: (msoToDyn (protoC5.renameVS (fun _ => iVL))).encode) ++
      ((8 :: (msoToDyn (protoC6.renameVS (fun _ => iVL))).encode) ++
      ((8 :: (msoToDyn (Mso.Formula.conj ((List.finRange L).map fun k =>
          Mso.Formula.segConnectedInE ⟨2, by wr_omega⟩ ⟨3 + ringVert h 0 k.1, by have : ringVert h 0 k.1 < N := ringVert_lt (by wr_omega) k.2; wr_omega⟩ 0) :
            Mso.Formula 2 1 0 0 (1 + N + 3) 1)).encode) ++
      ((8 :: (msoToDyn (Mso.Formula.conj ((List.finRange L).map fun k =>
          Mso.Formula.uniqueEdgeBetweenInE ⟨3 + ringVert h 0 k.1, by have : ringVert h 0 k.1 < N := ringVert_lt (by wr_omega) k.2; wr_omega⟩
            ⟨3 + ringVert h 0 ((k.1 + 1) % L), by have : ringVert h 0 ((k.1 + 1) % L) < N := ringVert_lt (by wr_omega) (Nat.mod_lt (k.1 + 1) (Fin.pos k)); wr_omega⟩ 0) :
            Mso.Formula 2 1 0 0 (1 + N + 3) 1)).encode) ++
      ((8 :: (msoToDyn (Mso.Formula.conj ((List.finRange L).flatMap fun k₁ =>
          (List.finRange L).filterMap fun k₂ =>
            if k₁.1 < k₂.1 ∧ k₂.1 ≠ (k₁.1 + 1) % L ∧ k₁.1 ≠ (k₂.1 + 1) % L then
              some (Mso.Formula.noEdgeBetweenInE ⟨3 + ringVert h 0 k₁.1, by have : ringVert h 0 k₁.1 < N := ringVert_lt (by wr_omega) k₁.2; wr_omega⟩
                ⟨3 + ringVert h 0 k₂.1, by have : ringVert h 0 k₂.1 < N := ringVert_lt (by wr_omega) k₂.2; wr_omega⟩ 0)
            else none) : Mso.Formula 2 1 0 0 (1 + N + 3) 1)).encode) ++
      (msoToDyn (protoC9to11.renameVS (fun x : Fin 5 => match x.1 with
        | 0 => iPkt | 1 => iB | 2 => iVL | 3 => iBr gCtr | _ => iX))).encode)))))))) =
      sqC1Words N ++ (sqC2Words N ++ (sqC3Words h N ++ (sqC4Words h N L ++
      (sqC56Words N ++ (sqC7Words h N L ++ (sqC8aWords h N L ++ (sqC8bWords h N L ++
      sqC9to11Words N cIdx))))))) := by
    rw [h1, h2, h3, h4, h7, h8a, h8b, hc9to11]
    simp only [← List.append_assoc]
    rw [show sqC1Words N ++ sqC2Words N ++ sqC3Words h N ++ sqC4Words h N L ++
        (8 :: (msoToDyn (protoC5.renameVS (fun _ => iVL))).encode) ++
        (8 :: (msoToDyn (protoC6.renameVS (fun _ => iVL))).encode) =
        sqC1Words N ++ sqC2Words N ++ sqC3Words h N ++ sqC4Words h N L ++
        ((8 :: (msoToDyn (protoC5.renameVS (fun _ => iVL))).encode) ++
         (8 :: (msoToDyn (protoC6.renameVS (fun _ => iVL))).encode)) by simp [List.append_assoc]]
    rw [hc56]
  rw [← hgoal, htail_eq, h5_eq, h6_eq]
  rfl

/-! ## Exact decomposition of `(permittedPairFormula d).encode` -/

/-- Words emitted for `(vNotInBound 0 base d hk).encodeBody`: `5 * d + 2` words. -/
def vNotInBoundWords (base d : ℕ) : List ℕ :=
  ((List.range d).flatMap fun i => [9, 8, 0, 0, base + i]) ++ [8, 7]

theorem encodeBody_conj {lv le nv ne nV nE : ℕ} (fs : List (Mso.Formula lv le nv ne nV nE)) :
    (Mso.Formula.conj fs).encodeBody =
      (fs.flatMap fun φ => 9 :: φ.encodeBody) ++ [8, 7] := by
  induction fs with
  | nil => rfl
  | cons φ tl ih =>
    simp only [Mso.Formula.conj, Mso.Formula.encodeBody, List.flatMap_cons, List.cons_append,
      List.append_assoc, ih]

theorem encodeBody_exVN {lv le nv ne nV nE : ℕ} :
    ∀ (k : ℕ) (φ : Mso.Formula lv le (nv + k) ne nV nE),
      (exVN k φ).encodeBody = List.replicate k 10 ++ φ.encodeBody
  | 0, _ => rfl
  | k + 1, φ => by
    simp only [exVN, encodeBody_exVN k (.exV φ), Mso.Formula.encodeBody, List.replicate_succ']
    simp [List.append_assoc]

theorem encodeBody_vNotInBound {lv le nv ne nV nE : ℕ} (v : Fin nv) (hv : v.1 = 0)
    (base d : ℕ) (hk : base + d ≤ nv) :
    (vNotInBound v base d hk : Mso.Formula lv le nv ne nV nE).encodeBody =
      vNotInBoundWords base d := by
  unfold vNotInBound vNotInBoundWords
  rw [encodeBody_conj, List.flatMap_map]
  congr 1
  simpa [Mso.Formula.encodeBody, hv] using
    flatMap_finRange_eq d (fun i => [9, 8, 0, 0, base + i])

def permStaticClauses1to11 : List (Mso.Formula 7 4 0 0 2 2) :=
  [ Mso.Formula.allV (Mso.Formula.iff (.vMem 0 0) (.exE (.and (.eMem 0 1) (.inc 0 0)))),
    Mso.Formula.allE (Mso.Formula.imp (.eMem 0 1)
      (.and (Mso.Formula.or (.eLab 0 0) (.eLab 1 0))
        (.exV (.exV (.and (.neg (.vEq 1 0)) (.and (.inc 1 0) (.inc 0 0))))))),
    Mso.Formula.allV (Mso.Formula.imp (.vMem 0 0)
      (.exE (.exE (.and (.neg (.eEq 1 0))
        (.and (.eMem 1 1) (.and (.eMem 0 1)
          (.and (.inc 0 1) (.and (.inc 0 0)
            (Mso.Formula.allE (Mso.Formula.imp (.and (.eMem 0 1) (.inc 0 0))
              (Mso.Formula.or (.eEq 0 2) (.eEq 0 1)))))))))))),
    .exV (.exV (.exV (.exV (Mso.Formula.conj [
      .vMem 3 0, .vMem 2 0, .vMem 1 0, .vMem 0 0,
      .neg (.vEq 3 2), .neg (.vEq 3 1), .neg (.vEq 3 0),
      .neg (.vEq 2 1), .neg (.vEq 2 0), .neg (.vEq 1 0)])))),
    Mso.Formula.vConnectedInE 0 1,
    Mso.Formula.allV (Mso.Formula.imp (.vMem 0 1) (Mso.Formula.or (.vLab 3 0) (.vLab 4 0))),
    Mso.Formula.vSubset 0 1,
    Mso.Formula.allV (Mso.Formula.imp (.and (.vMem 0 1) (.neg (.vMem 0 0))) (.vLab 3 0)),
    Mso.Formula.allE (Mso.Formula.imp (.eMem 0 0)
      (.and (.eLab 0 0) (Mso.Formula.allV (Mso.Formula.imp (.inc 0 0) (.vMem 0 1))))),
    Mso.Formula.eDisjoint 0 1,
    Mso.Formula.allE (Mso.Formula.imp (.eLab 0 0)
      (Mso.Formula.imp (.exV (.and (.inc 0 0) (.and (.vMem 0 1) (.neg (.vMem 0 0))))) (.eMem 0 0))) ]

def permClause12Ant : Mso.Formula 7 4 0 0 3 2 :=
  Mso.Formula.conj [
    Mso.Formula.vSubset 0 1,
    Mso.Formula.vNonempty 0,
    .exV (.and (.vMem 0 1) (.neg (.vMem 0 0))),
    .exE (.exE (Mso.Formula.conj [
      .neg (.eEq 1 0),
      .eMem 1 1, .eMem 0 1,
      .exV (.and (.inc 0 1) (.vMem 0 0)),
      .exV (.and (.inc 0 1) (.and (.vMem 0 1) (.neg (.vMem 0 0)))),
      .exV (.and (.inc 0 0) (.vMem 0 0)),
      .exV (.and (.inc 0 0) (.and (.vMem 0 1) (.neg (.vMem 0 0)))),
      Mso.Formula.allE (Mso.Formula.imp
        (Mso.Formula.conj [
          .eMem 0 1,
          .exV (.and (.inc 0 0) (.vMem 0 0)),
          .exV (.and (.inc 0 0) (.and (.vMem 0 1) (.neg (.vMem 0 0))))])
        (Mso.Formula.or (.eEq 0 2) (.eEq 0 1)))])) ]

def permClause13 : Mso.Formula 7 4 0 0 2 2 :=
  .exVS (.exES (Mso.Formula.conj [
    Mso.Formula.allV (Mso.Formula.iff (.vMem 0 0)
      (Mso.Formula.or (.vLab 6 0)
        (.and (Mso.Formula.disj [.vLab 1 0, .vLab 2 0, .vLab 3 0, .vLab 4 0, .vLab 5 0])
          (.neg (.and (.vMem 0 2) (.neg (.vMem 0 1))))))),
    Mso.Formula.allE (Mso.Formula.iff (.eMem 0 0)
      (Mso.Formula.or
        (.and (Mso.Formula.disj [.eLab 0 0, .eLab 1 0, .eLab 2 0]) (.neg (.eMem 0 1)))
        (.and (.eLab 3 0) (.exV (.and (.vMem 0 1) (.inc 0 0)))))),
    Mso.Formula.noK5NoK33InE 0 0 ]))

def permPart1 : List ℕ :=
  [7, 4, 0, 0, 1, 2, 12] ++
  (permStaticClauses1to11.flatMap fun φ => 9 :: φ.encodeBody) ++
  [9, 8, 12, 8, 8, 9, 8, 8] ++ permClause12Ant.encodeBody ++ [8]

def permPart2 : List ℕ :=
  [12, 9] ++ (Mso.Formula.vSubset 0 3 : Mso.Formula 7 4 0 0 4 2).encodeBody ++
  [9, 8, 10, 8, 8, 9, 8, 8, 9, 5, 0, 1]

def permPart3 : List ℕ :=
  [8, 5, 0, 0, 9, 8, 10, 8, 8, 9, 8, 8, 9, 5, 0, 2, 9, 8, 5, 0, 1]

def permPart4 : List ℕ :=
  [8, 8, 5, 0, 0, 9, 8, 10, 8, 8, 9, 8, 8, 5, 0, 0, 8, 8, 10, 8, 8, 9, 8, 8, 9, 5, 0, 3, 9]

def permPart5 : List ℕ :=
  (Mso.Formula.vAdjInE 1 0 0 : Mso.Formula 7 4 2 0 4 2).encodeBody ++
  [8, 5, 0, 0, 8, 7, 9] ++ permClause13.encodeBody ++ [8, 7]

/-- Exact structural decomposition of `(permittedPairFormula d).encode` for all `d`. -/
theorem permittedPairFormula_encode_eq (d : ℕ) :
    (permittedPairFormula d).encode =
      permPart1 ++ List.replicate d 10 ++ permPart2 ++ vNotInBoundWords 1 d ++
      permPart3 ++ vNotInBoundWords 1 d ++ permPart4 ++ vNotInBoundWords 2 d ++ permPart5 := by
  let c12 : Mso.Formula 7 4 0 0 2 2 :=
    Mso.Formula.allVS (Mso.Formula.imp permClause12Ant
      (exVN d (.exVS (Mso.Formula.conj [
        Mso.Formula.vSubset 0 3,
        Mso.Formula.allV (Mso.Formula.imp (.and (.vMem 0 1) (vNotInBound 0 1 d (by wr_omega))) (.vMem 0 0)),
        Mso.Formula.allV (Mso.Formula.imp
          (.and (.vMem 0 2) (.and (.neg (.vMem 0 1)) (vNotInBound 0 1 d (by wr_omega))))
          (.neg (.vMem 0 0))),
        Mso.Formula.allV (Mso.Formula.imp (.vMem 0 0)
          (Mso.Formula.allV (Mso.Formula.imp
            (.and (.vMem 0 3) (.and (vNotInBound 0 2 d (by wr_omega)) (Mso.Formula.vAdjInE 1 0 0)))
            (.vMem 0 0))))]))))
  have hpf : permittedPairFormula d =
      .exVS (Mso.Formula.conj (permStaticClauses1to11 ++ [c12, permClause13])) := rfl
  rw [hpf, Mso.Formula.encode, Mso.Formula.encodeBody, encodeBody_conj, List.flatMap_append]
  have hsub_sh : (Mso.Formula.vSubset 0 3 : Mso.Formula 7 4 (0 + d) 0 4 2).encodeBody =
      (Mso.Formula.vSubset 0 3 : Mso.Formula 7 4 0 0 4 2).encodeBody := rfl
  have hadj_sh : (Mso.Formula.vAdjInE 1 0 0 : Mso.Formula 7 4 (0 + d + 2) 0 4 2).encodeBody =
      (Mso.Formula.vAdjInE 1 0 0 : Mso.Formula 7 4 2 0 4 2).encodeBody := rfl
  have hc12 : c12.encodeBody =
      [8, 12, 8, 8, 9, 8, 8] ++ permClause12Ant.encodeBody ++ [8] ++
      List.replicate d 10 ++ permPart2 ++ vNotInBoundWords 1 d ++
      permPart3 ++ vNotInBoundWords 1 d ++ permPart4 ++ vNotInBoundWords 2 d ++
      (Mso.Formula.vAdjInE 1 0 0 : Mso.Formula 7 4 2 0 4 2).encodeBody ++ [8, 5, 0, 0, 8, 7] := by
    dsimp only [c12]
    rw [Mso.Formula.allVS, Mso.Formula.imp, Mso.Formula.or]
    simp only [Mso.Formula.encodeBody]
    rw [encodeBody_exVN]
    simp only [Mso.Formula.encodeBody, encodeBody_conj, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [Mso.Formula.allV, Mso.Formula.allV, Mso.Formula.allV, Mso.Formula.allV,
        Mso.Formula.imp, Mso.Formula.imp, Mso.Formula.imp, Mso.Formula.imp,
        Mso.Formula.or, Mso.Formula.or, Mso.Formula.or, Mso.Formula.or]
    simp only [Mso.Formula.encodeBody]
    rw [hsub_sh, hadj_sh,
        encodeBody_vNotInBound (0 : Fin (0 + d + 1)) (by simp) 1 d (by wr_omega),
        encodeBody_vNotInBound (0 : Fin (0 + d + 1 + 1)) (by simp) 2 d (by wr_omega)]
    have h01 : ((0 : Fin (0 + d + 1)) : ℕ) = 0 := rfl
    have h02 : ((0 : Fin (0 + d + 1 + 1)) : ℕ) = 0 := rfl
    have hf0 : ((0 : Fin 4) : ℕ) = 0 := rfl
    have hf1 : ((1 : Fin 4) : ℕ) = 1 := rfl
    have hf2 : ((2 : Fin 4) : ℕ) = 2 := rfl
    have hf3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    rw [h01, h02, hf0, hf1, hf2, hf3]
    unfold permPart2 permPart3 permPart4
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  unfold permPart1 permPart5
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hc12,
    List.cons_append, List.nil_append, List.append_assoc]

end MinorDecomp

module

public import WordRAM.Sep.Assn
public import WordRAM.Sep.Layouts
public meta import WordRAM.Sep.TacticBase
public meta import Lean
import MinorDecomp.Wram.FastArithHook

/-!
# Contiguous `Assn.free` / `Assn.block` split-and-merge automation (`BlockLayout`)

Provides general `O(k)` contiguous-region lemmas and tactics for splitting `Assn.free` buffers into
named slices and merging mixed `Assn.block`/`Assn.free`/`Assn.list`/`↦` slices back into a single
`Assn.block`:

* `freeChain` / `freeChain_eq` and tactic `free_split_chain`: proves
  `Assn.free a S = Assn.free p₀ n₀ * Assn.free p₁ n₁ * … * Assn.free pₖ nₖ`
  using local adjacency conditions `p_{i+1} = p_i + n_i` (`O(k)` total arithmetic instead of `O(k²)`
  prefix-sum rewrites).
* `blockChain` / `blockChain_eq` and tactic `block_merge_chain`: proves
  `Assn.block p₀ n₀ * Assn.block p₁ n₁ * … * Assn.block pₖ nₖ = Assn.block a S`
  in one call with local adjacency conditions `p_{i+1} = p_i + n_i`.
* `pts_le_block`, `list_free_le_block`, `block_free_le_block`, `free_split_tank`: standard
  single-region coercion and tank-splitting helpers.
-/

@[expose] public section

namespace MinorDecomp.Wram

open WordRAM WordRAM.Sep

/-! ## Section 1: Single-region helpers -/

theorem pts_le_block (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  have h : (a ↦ v) = Assn.list a [v] := by simp [Assn.list]
  rw [h]
  exact Assn.list_le_block rfl

theorem list_free_le_block {a cap : ℕ} {xs : List ℕ} (h : xs.length ≤ cap) :
    Assn.list a xs * Assn.free (a + xs.length) (cap - xs.length) ≤ Assn.block a cap := by
  calc Assn.list a xs * Assn.free (a + xs.length) (cap - xs.length)
      ≤ Assn.block a xs.length * Assn.block (a + xs.length) (cap - xs.length) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.free_le_block _ _)
    _ = Assn.block a cap := by rw [← Assn.block_add, Nat.add_sub_cancel' h]

theorem block_free_le_block {a n cap : ℕ} (h : n ≤ cap) :
    Assn.block a n * Assn.free (a + n) (cap - n) ≤ Assn.block a cap := by
  calc Assn.block a n * Assn.free (a + n) (cap - n)
      ≤ Assn.block a n * Assn.block (a + n) (cap - n) :=
        Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block _ _)
    _ = Assn.block a cap := by rw [← Assn.block_add, Nat.add_sub_cancel' h]

theorem block_merge_of_eq {a b n m : ℕ} (h : b = a + n) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  rw [h, ← Assn.block_add]

theorem free_split_of_eq {a n m S : ℕ} (h : S = n + m) :
    Assn.free a S = Assn.free a n * Assn.free (a + n) m := by
  rw [h, Assn.free_add]; rfl

theorem tank_zero_eq_one (a : ℕ) : Assn.tank a 0 = 1 := by
  simp [Assn.tank, Assn.free]

/-! ## Section 2: `O(k)` contiguous chains for `Assn.free` and `Assn.block` -/

/-- Local adjacency predicate: each `(p, n)` in `rs` starts at the running end pointer `cur`. -/
def contigAdj : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | cur, (a, n) :: rest => a = cur ∧ contigAdj (a + n) rest

/-- Left-associated product `acc * Assn.free p₀ n₀ * … * Assn.free pₖ nₖ`. -/
def freeChain (acc : Assn) : List (ℕ × ℕ) → Assn
  | [] => acc
  | (a, n) :: rest => freeChain (acc * Assn.free a n) rest

/-- Left-associated product `acc * Assn.block p₀ n₀ * … * Assn.block pₖ nₖ`. -/
def blockChain (acc : Assn) : List (ℕ × ℕ) → Assn
  | [] => acc
  | (a, n) :: rest => blockChain (acc * Assn.block a n) rest

private theorem freeChain_aux (base n0 : ℕ) (rs : List (ℕ × ℕ))
    (hadj : contigAdj (base + n0) rs) :
    Assn.free base (n0 + (rs.map Prod.snd).sum) = freeChain (Assn.free base n0) rs := by
  induction rs generalizing n0 with
  | nil => simp [freeChain]
  | cons hd tl ih =>
    rcases hd with ⟨a, n⟩
    obtain ⟨rfl, hadj'⟩ := hadj
    simp only [List.map_cons, List.sum_cons, freeChain]
    rw [← Nat.add_assoc]
    have hstep := ih (n0 + n) (by rwa [← Nat.add_assoc])
    rw [hstep]
    congr 1
    exact Assn.free_add base n0 n

/-- Split `Assn.free base S` into a left-associated product of contiguous `Assn.free` regions using
local adjacency `p_{i+1} = p_i + n_i`. -/
theorem freeChain_eq {base p0 n0 S : ℕ} {rs : List (ℕ × ℕ)}
    (hp0 : p0 = base)
    (hadj : contigAdj (p0 + n0) rs)
    (hsum : n0 + (rs.map Prod.snd).sum = S) :
    Assn.free base S = freeChain (Assn.free p0 n0) rs := by
  subst hp0 hsum
  exact freeChain_aux p0 n0 rs hadj

private theorem blockChain_aux (base n0 : ℕ) (rs : List (ℕ × ℕ))
    (hadj : contigAdj (base + n0) rs) :
    blockChain (Assn.block base n0) rs = Assn.block base (n0 + (rs.map Prod.snd).sum) := by
  induction rs generalizing n0 with
  | nil => simp [blockChain]
  | cons hd tl ih =>
    rcases hd with ⟨a, n⟩
    obtain ⟨rfl, hadj'⟩ := hadj
    simp only [List.map_cons, List.sum_cons, blockChain]
    rw [← Assn.block_add, ← Nat.add_assoc]
    exact ih (n0 + n) (by rwa [← Nat.add_assoc])

/-- Merge a left-associated product of contiguous `Assn.block` regions into `Assn.block base S`
using local adjacency `p_{i+1} = p_i + n_i`. -/
theorem blockChain_eq {base p0 n0 S : ℕ} {rs : List (ℕ × ℕ)}
    (hp0 : p0 = base)
    (hadj : contigAdj (p0 + n0) rs)
    (hsum : n0 + (rs.map Prod.snd).sum = S) :
    blockChain (Assn.block p0 n0) rs = Assn.block base S := by
  subst hp0 hsum
  exact blockChain_aux p0 n0 rs hadj

end MinorDecomp.Wram

/-! ## Section 3: Tactics `free_split_chain` and `block_merge_chain` -/

public meta section

namespace MinorDecomp.Wram.Meta

open Lean Elab Tactic Meta

/-- Decompose a left-associated `*` chain of `op p n` atoms into `[(p₀, n₀), ..., (pₖ, nₖ)]`. -/
partial def collectAtomChain (opName : Name) (e : Expr) : MetaM (Option (Array (Expr × Expr))) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``HMul.hMul 6 then
    let some lhs ← collectAtomChain opName (e.getArg! 4) | return none
    let rhs := e.getArg! 5
    if rhs.isAppOfArity opName 2 then
      return some (lhs.push (rhs.getArg! 0, rhs.getArg! 1))
    else
      return none
  else if e.isAppOfArity opName 2 then
    return some #[(e.getArg! 0, e.getArg! 1)]
  else
    return none

def mkNatPairList (items : Array (Expr × Expr)) : Expr :=
  let natTy := mkConst ``Nat
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) natTy natTy
  let nilE := mkApp (mkConst ``List.nil [0]) pairTy
  items.foldr (init := nilE) fun (p, n) acc =>
    let pair := mkApp4 (mkConst ``Prod.mk [0, 0]) natTy natTy p n
    mkApp3 (mkConst ``List.cons [0]) pairTy pair acc

/-- Close a goal `Assn.free base S = Assn.free p₀ n₀ * … * Assn.free pₖ nₖ` via `freeChain_eq`,
reducing adjacency and total-size side goals to `rfl` or `omega`. -/
elab "free_split_chain" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let some (_, lhs, rhs) := target.eq?
      | throwError "free_split_chain: expected an equality goal, got {target}"
    unless lhs.isAppOfArity `WordRAM.Assn.free 2 do
      throwError "free_split_chain: LHS must be `Assn.free base S`, got {lhs}"
    let base := lhs.getArg! 0
    let S := lhs.getArg! 1
    let some atoms ← collectAtomChain `WordRAM.Assn.free rhs
      | throwError "free_split_chain: RHS must be a left-associated product of `Assn.free` atoms"
    if atoms.isEmpty then throwError "free_split_chain: empty chain"
    let (p0, n0) := atoms[0]!
    let restArr := atoms.extract 1 atoms.size
    let rest := mkNatPairList restArr
    let hp0MVar ← mkFreshExprSyntheticOpaqueMVar (← mkEq p0 base)
    -- Build `contigAdj (p0 + n0) rest` proof directly via `And.intro` / `True.intro`
    let mut adjMVars : Array MVarId := #[]
    let mut adjPairs : Array (Expr × Expr) := #[]
    let mut cur ← mkAppM ``HAdd.hAdd #[p0, n0]
    for (pi, ni) in restArr do
      adjPairs := adjPairs.push (pi, cur)
      cur ← mkAppM ``HAdd.hAdd #[pi, ni]
    let mut hadjProof : Expr := mkConst ``True.intro
    let mut hadjProp : Expr := mkConst ``True
    for idx in [:adjPairs.size] do
      let (pi, expected) := adjPairs[adjPairs.size - 1 - idx]!
      let eqTy ← mkEq pi expected
      let m ← mkFreshExprSyntheticOpaqueMVar eqTy
      adjMVars := adjMVars.push m.mvarId!
      hadjProof := mkApp4 (mkConst ``And.intro) eqTy hadjProp m hadjProof
      hadjProp := mkApp2 (mkConst ``And) eqTy hadjProp
    -- Build sum expression `n0 + (n1 + ... + (nk + 0))` (defeq to `n0 + (rest.map Prod.snd).sum`)
    let mut sumRhs : Expr := mkNatLit 0
    for idx in [:restArr.size] do
      let (_, ni) := restArr[restArr.size - 1 - idx]!
      sumRhs ← mkAppM ``HAdd.hAdd #[ni, sumRhs]
    let sumExpr ← mkAppM ``HAdd.hAdd #[n0, sumRhs]
    let hsumMVar ← mkFreshExprSyntheticOpaqueMVar (← mkEq sumExpr S)
    let proof := mkAppN (mkConst ``MinorDecomp.Wram.freeChain_eq)
      #[base, p0, n0, S, rest, hp0MVar, hadjProof, hsumMVar]
    goal.assign proof
    replaceMainGoal ([hp0MVar.mvarId!] ++ adjMVars.toList.reverse ++ [hsumMVar.mvarId!])
    evalTactic (← `(tactic| all_goals first | rfl | wr_omega))

/-- Close a goal `Assn.block p₀ n₀ * … * Assn.block pₖ nₖ = Assn.block base S` via `blockChain_eq`,
reducing adjacency and total-size side goals to `rfl` or `omega`. -/
elab "block_merge_chain" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let some (_, lhs, rhs) := target.eq?
      | throwError "block_merge_chain: expected an equality goal, got {target}"
    unless rhs.isAppOfArity `WordRAM.Assn.block 2 do
      throwError "block_merge_chain: RHS must be `Assn.block base S`, got {rhs}"
    let base := rhs.getArg! 0
    let S := rhs.getArg! 1
    let some atoms ← collectAtomChain `WordRAM.Assn.block lhs
      | throwError "block_merge_chain: LHS must be a left-associated product of `Assn.block` atoms"
    if atoms.isEmpty then throwError "block_merge_chain: empty chain"
    let (p0, n0) := atoms[0]!
    let restArr := atoms.extract 1 atoms.size
    let rest := mkNatPairList restArr
    let hp0MVar ← mkFreshExprSyntheticOpaqueMVar (← mkEq p0 base)
    let mut adjMVars : Array MVarId := #[]
    let mut adjPairs : Array (Expr × Expr) := #[]
    let mut cur ← mkAppM ``HAdd.hAdd #[p0, n0]
    for (pi, ni) in restArr do
      adjPairs := adjPairs.push (pi, cur)
      cur ← mkAppM ``HAdd.hAdd #[pi, ni]
    let mut hadjProof : Expr := mkConst ``True.intro
    let mut hadjProp : Expr := mkConst ``True
    for idx in [:adjPairs.size] do
      let (pi, expected) := adjPairs[adjPairs.size - 1 - idx]!
      let eqTy ← mkEq pi expected
      let m ← mkFreshExprSyntheticOpaqueMVar eqTy
      adjMVars := adjMVars.push m.mvarId!
      hadjProof := mkApp4 (mkConst ``And.intro) eqTy hadjProp m hadjProof
      hadjProp := mkApp2 (mkConst ``And) eqTy hadjProp
    let mut sumRhs : Expr := mkNatLit 0
    for idx in [:restArr.size] do
      let (_, ni) := restArr[restArr.size - 1 - idx]!
      sumRhs ← mkAppM ``HAdd.hAdd #[ni, sumRhs]
    let sumExpr ← mkAppM ``HAdd.hAdd #[n0, sumRhs]
    let hsumMVar ← mkFreshExprSyntheticOpaqueMVar (← mkEq sumExpr S)
    let proof := mkAppN (mkConst ``MinorDecomp.Wram.blockChain_eq)
      #[base, p0, n0, S, rest, hp0MVar, hadjProof, hsumMVar]
    goal.assign proof
    replaceMainGoal ([hp0MVar.mvarId!] ++ adjMVars.toList.reverse ++ [hsumMVar.mvarId!])
    evalTactic (← `(tactic| all_goals first | rfl | wr_omega))

end MinorDecomp.Wram.Meta

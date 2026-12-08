module

public import MinorDecomp.Mso.RpnMacros
import MinorDecomp.Wram.FastArithHook

/-!
# Pure data structures and invariants for the runtime MSO₂-to-RPN compiler (`RpnCompileBase`)

Defines `BirthEnv`, `ParserValid`, `StackBufs`, `ParseState`, `compNext`, `compNext_ok`, and
list/RPN helper lemmas shared across `RpnCompileAtom`, `RpnCompileSteps`, and `RpnCompile`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp.Mso

/-! ## 1. Birth-depth environments (`BirthEnv`) -/

/-- Four bottom-up birth-depth stacks plus current tree variable count `m`, representing a
`VarMap` in `O(1)` per push, pop, and de Bruijn lookup. -/
structure BirthEnv where
  m : ℕ
  vB : List ℕ
  eB : List ℕ
  vsB : List ℕ
  esB : List ℕ

namespace BirthEnv

/-- Initial birth-depth environment corresponding to `VarMap.init nV nE`. -/
def init (nV nE : ℕ) : BirthEnv where
  m := nV + nE
  vB := []
  eB := []
  vsB := (List.range nV).map (nE + ·)
  esB := List.range nE

def pushV (env : BirthEnv) : BirthEnv :=
  { env with m := env.m + 1, vB := env.vB ++ [env.m] }

def pushE (env : BirthEnv) : BirthEnv :=
  { env with m := env.m + 1, eB := env.eB ++ [env.m] }

def pushVS (env : BirthEnv) : BirthEnv :=
  { env with m := env.m + 1, vsB := env.vsB ++ [env.m] }

def pushES (env : BirthEnv) : BirthEnv :=
  { env with m := env.m + 1, esB := env.esB ++ [env.m] }

/-- `env.Matches μ` states that `env` represents `μ : VarMap nv ne nV nE env.m`. -/
structure Matches (env : BirthEnv) {nv ne nV nE : ℕ} (μ : VarMap nv ne nV nE env.m) : Prop where
  v_len : env.vB.length = nv
  e_len : env.eB.length = ne
  vs_len : env.vsB.length = nV
  es_len : env.esB.length = nE
  v_lt : ∀ i (hi : i < nv), env.vB[nv - 1 - i]'(by wr_omega) < env.m
  e_lt : ∀ i (hi : i < ne), env.eB[ne - 1 - i]'(by wr_omega) < env.m
  vs_lt : ∀ i (hi : i < nV), env.vsB[nV - 1 - i]'(by wr_omega) < env.m
  es_lt : ∀ i (hi : i < nE), env.esB[nE - 1 - i]'(by wr_omega) < env.m
  v_eq : ∀ (x : Fin nv), env.m - 1 - env.vB[nv - 1 - x.1]'(by wr_omega) = (μ.v x).1
  e_eq : ∀ (x : Fin ne), env.m - 1 - env.eB[ne - 1 - x.1]'(by wr_omega) = (μ.e x).1
  vs_eq : ∀ (x : Fin nV), env.m - 1 - env.vsB[nV - 1 - x.1]'(by wr_omega) = (μ.V x).1
  es_eq : ∀ (x : Fin nE), env.m - 1 - env.esB[nE - 1 - x.1]'(by wr_omega) = (μ.E x).1

/-- Total number of entries across the four stacks equals `m`. -/
def Balanced (env : BirthEnv) : Prop :=
  env.vB.length + env.eB.length + env.vsB.length + env.esB.length = env.m

theorem init_balanced (nV nE : ℕ) : (BirthEnv.init nV nE).Balanced := by
  simp [Balanced, init]

theorem pushV_balanced {env : BirthEnv} (h : env.Balanced) : env.pushV.Balanced := by
  simp [Balanced, pushV] at h ⊢; wr_omega

theorem pushE_balanced {env : BirthEnv} (h : env.Balanced) : env.pushE.Balanced := by
  simp [Balanced, pushE] at h ⊢; wr_omega

theorem pushVS_balanced {env : BirthEnv} (h : env.Balanced) : env.pushVS.Balanced := by
  simp [Balanced, pushVS] at h ⊢; wr_omega

theorem pushES_balanced {env : BirthEnv} (h : env.Balanced) : env.pushES.Balanced := by
  simp [Balanced, pushES] at h ⊢; wr_omega

private theorem getElem_append_single_lt {xs : List ℕ} {val n i : ℕ}
    (hlen : xs.length = n) (hi : i < n) :
    (xs ++ [val])[n + 1 - 1 - (i + 1)]'(by rw [List.length_append, List.length_singleton, hlen]; wr_omega) =
      xs[n - 1 - i]'(by wr_omega) := by
  have hlt : n - 1 - i < xs.length := by wr_omega
  have hlt2 : n - 1 - i < (xs ++ [val]).length := by rw [List.length_append, List.length_singleton, hlen]; wr_omega
  calc (xs ++ [val])[n + 1 - 1 - (i + 1)]'(by rw [List.length_append, List.length_singleton, hlen]; wr_omega)
      = (xs ++ [val])[n - 1 - i]'hlt2 := by congr 1; wr_omega
    _ = xs[n - 1 - i]'hlt := List.getElem_append_left hlt

theorem init_matches (nV nE : ℕ) : (BirthEnv.init nV nE).Matches (VarMap.init nV nE) where
  v_len := rfl
  e_len := rfl
  vs_len := by simp [init]
  es_len := by simp [init]
  v_lt := fun _ hi => by wr_omega
  e_lt := fun _ hi => by wr_omega
  vs_lt := fun i hi => by simp [init]; wr_omega
  es_lt := fun i hi => by simp [init]; wr_omega
  v_eq := fun x => Fin.elim0 x
  e_eq := fun x => Fin.elim0 x
  vs_eq := fun x => by simp [init, VarMap.init]; wr_omega
  es_eq := fun x => by simp [init, VarMap.init]; wr_omega

theorem pushV_matches {env : BirthEnv} {nv ne nV nE : ℕ} {μ : VarMap nv ne nV nE env.m}
    (h : env.Matches μ) : env.pushV.Matches μ.pushV where
  v_len := by simp [pushV, h.v_len]
  e_len := h.e_len
  vs_len := h.vs_len
  es_len := h.es_len
  v_lt := fun i hi => by
    cases i with
    | zero =>
      simp only [pushV, Nat.sub_zero, Nat.add_sub_cancel]
      have hidx : nv = env.vB.length := h.v_len.symm
      simp [hidx]
    | succ i =>
      have hi' : i < nv := by wr_omega
      simp only [pushV, getElem_append_single_lt h.v_len hi']
      exact lt_trans (h.v_lt i hi') (Nat.lt_succ_self _)
  e_lt := fun i hi => lt_trans (h.e_lt i hi) (Nat.lt_succ_self _)
  vs_lt := fun i hi => lt_trans (h.vs_lt i hi) (Nat.lt_succ_self _)
  es_lt := fun i hi => lt_trans (h.es_lt i hi) (Nat.lt_succ_self _)
  v_eq := fun x => by
    refine Fin.cases ?_ ?_ x
    · simp only [pushV, VarMap.pushV, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Fin.cons_zero]
      have hidx : nv = env.vB.length := h.v_len.symm
      simp [hidx]
    · intro x'
      have hb := h.v_lt x'.1 x'.2
      have heq := h.v_eq x'
      simp only [pushV, VarMap.pushV, Fin.val_succ, getElem_append_single_lt h.v_len x'.2,
        Fin.cons_succ, Function.comp_apply]
      wr_omega
  e_eq := fun x => by
    have hb := h.e_lt x.1 x.2; have heq := h.e_eq x
    simp only [pushV, VarMap.pushV, Function.comp_apply, Fin.val_succ]; wr_omega
  vs_eq := fun x => by
    have hb := h.vs_lt x.1 x.2; have heq := h.vs_eq x
    simp only [pushV, VarMap.pushV, Function.comp_apply, Fin.val_succ]; wr_omega
  es_eq := fun x => by
    have hb := h.es_lt x.1 x.2; have heq := h.es_eq x
    simp only [pushV, VarMap.pushV, Function.comp_apply, Fin.val_succ]; wr_omega

theorem pushE_matches {env : BirthEnv} {nv ne nV nE : ℕ} {μ : VarMap nv ne nV nE env.m}
    (h : env.Matches μ) : env.pushE.Matches μ.pushE where
  v_len := h.v_len
  e_len := by simp [pushE, h.e_len]
  vs_len := h.vs_len
  es_len := h.es_len
  v_lt := fun i hi => lt_trans (h.v_lt i hi) (Nat.lt_succ_self _)
  e_lt := fun i hi => by
    cases i with
    | zero =>
      simp only [pushE, Nat.sub_zero, Nat.add_sub_cancel]
      have hidx : ne = env.eB.length := h.e_len.symm
      simp [hidx]
    | succ i =>
      have hi' : i < ne := by wr_omega
      simp only [pushE, getElem_append_single_lt h.e_len hi']
      exact lt_trans (h.e_lt i hi') (Nat.lt_succ_self _)
  vs_lt := fun i hi => lt_trans (h.vs_lt i hi) (Nat.lt_succ_self _)
  es_lt := fun i hi => lt_trans (h.es_lt i hi) (Nat.lt_succ_self _)
  v_eq := fun x => by
    have hb := h.v_lt x.1 x.2; have heq := h.v_eq x
    simp only [pushE, VarMap.pushE, Function.comp_apply, Fin.val_succ]; wr_omega
  e_eq := fun x => by
    refine Fin.cases ?_ ?_ x
    · simp only [pushE, VarMap.pushE, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Fin.cons_zero]
      have hidx : ne = env.eB.length := h.e_len.symm
      simp [hidx]
    · intro x'
      have hb := h.e_lt x'.1 x'.2
      have heq := h.e_eq x'
      simp only [pushE, VarMap.pushE, Fin.val_succ, getElem_append_single_lt h.e_len x'.2,
        Fin.cons_succ, Function.comp_apply]
      wr_omega
  vs_eq := fun x => by
    have hb := h.vs_lt x.1 x.2; have heq := h.vs_eq x
    simp only [pushE, VarMap.pushE, Function.comp_apply, Fin.val_succ]; wr_omega
  es_eq := fun x => by
    have hb := h.es_lt x.1 x.2; have heq := h.es_eq x
    simp only [pushE, VarMap.pushE, Function.comp_apply, Fin.val_succ]; wr_omega

theorem pushVS_matches {env : BirthEnv} {nv ne nV nE : ℕ} {μ : VarMap nv ne nV nE env.m}
    (h : env.Matches μ) : env.pushVS.Matches μ.pushVS where
  v_len := h.v_len
  e_len := h.e_len
  vs_len := by simp [pushVS, h.vs_len]
  es_len := h.es_len
  v_lt := fun i hi => lt_trans (h.v_lt i hi) (Nat.lt_succ_self _)
  e_lt := fun i hi => lt_trans (h.e_lt i hi) (Nat.lt_succ_self _)
  vs_lt := fun i hi => by
    cases i with
    | zero =>
      simp only [pushVS, Nat.sub_zero, Nat.add_sub_cancel]
      have hidx : nV = env.vsB.length := h.vs_len.symm
      simp [hidx]
    | succ i =>
      have hi' : i < nV := by wr_omega
      simp only [pushVS, getElem_append_single_lt h.vs_len hi']
      exact lt_trans (h.vs_lt i hi') (Nat.lt_succ_self _)
  es_lt := fun i hi => lt_trans (h.es_lt i hi) (Nat.lt_succ_self _)
  v_eq := fun x => by
    have hb := h.v_lt x.1 x.2; have heq := h.v_eq x
    simp only [pushVS, VarMap.pushVS, Function.comp_apply, Fin.val_succ]; wr_omega
  e_eq := fun x => by
    have hb := h.e_lt x.1 x.2; have heq := h.e_eq x
    simp only [pushVS, VarMap.pushVS, Function.comp_apply, Fin.val_succ]; wr_omega
  vs_eq := fun x => by
    refine Fin.cases ?_ ?_ x
    · simp only [pushVS, VarMap.pushVS, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Fin.cons_zero]
      have hidx : nV = env.vsB.length := h.vs_len.symm
      simp [hidx]
    · intro x'
      have hb := h.vs_lt x'.1 x'.2
      have heq := h.vs_eq x'
      simp only [pushVS, VarMap.pushVS, Fin.val_succ, getElem_append_single_lt h.vs_len x'.2,
        Fin.cons_succ, Function.comp_apply]
      wr_omega
  es_eq := fun x => by
    have hb := h.es_lt x.1 x.2; have heq := h.es_eq x
    simp only [pushVS, VarMap.pushVS, Function.comp_apply, Fin.val_succ]; wr_omega

theorem pushES_matches {env : BirthEnv} {nv ne nV nE : ℕ} {μ : VarMap nv ne nV nE env.m}
    (h : env.Matches μ) : env.pushES.Matches μ.pushES where
  v_len := h.v_len
  e_len := h.e_len
  vs_len := h.vs_len
  es_len := by simp [pushES, h.es_len]
  v_lt := fun i hi => lt_trans (h.v_lt i hi) (Nat.lt_succ_self _)
  e_lt := fun i hi => lt_trans (h.e_lt i hi) (Nat.lt_succ_self _)
  vs_lt := fun i hi => lt_trans (h.vs_lt i hi) (Nat.lt_succ_self _)
  es_lt := fun i hi => by
    cases i with
    | zero =>
      simp only [pushES, Nat.sub_zero, Nat.add_sub_cancel]
      have hidx : nE = env.esB.length := h.es_len.symm
      simp [hidx]
    | succ i =>
      have hi' : i < nE := by wr_omega
      simp only [pushES, getElem_append_single_lt h.es_len hi']
      exact lt_trans (h.es_lt i hi') (Nat.lt_succ_self _)
  v_eq := fun x => by
    have hb := h.v_lt x.1 x.2; have heq := h.v_eq x
    simp only [pushES, VarMap.pushES, Function.comp_apply, Fin.val_succ]; wr_omega
  e_eq := fun x => by
    have hb := h.e_lt x.1 x.2; have heq := h.e_eq x
    simp only [pushES, VarMap.pushES, Function.comp_apply, Fin.val_succ]; wr_omega
  vs_eq := fun x => by
    have hb := h.vs_lt x.1 x.2; have heq := h.vs_eq x
    simp only [pushES, VarMap.pushES, Function.comp_apply, Fin.val_succ]; wr_omega
  es_eq := fun x => by
    refine Fin.cases ?_ ?_ x
    · simp only [pushES, VarMap.pushES, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Fin.cons_zero]
      have hidx : nE = env.esB.length := h.es_len.symm
      simp [hidx]
    · intro x'
      have hb := h.es_lt x'.1 x'.2
      have heq := h.es_eq x'
      simp only [pushES, VarMap.pushES, Fin.val_succ, getElem_append_single_lt h.es_len x'.2,
        Fin.cons_succ, Function.comp_apply]
      wr_omega

end BirthEnv

/-! ## 2. Inductive work-stack continuation invariant (`ParserValid`) -/

theorem formula_size_le_encodeBody {lv le nv ne nV nE : ℕ} (φ : Formula lv le nv ne nV nE) :
    φ.size ≤ φ.encodeBody.length := by
  induction φ with
  | vEq _ _ | eEq _ _ | inc _ _ | vLab _ _ | eLab _ _ | vMem _ _ | eMem _ _ | bot =>
    simp [Formula.size, Formula.encodeBody]
  | neg φ ih | exV φ ih | exE φ ih | exVS φ ih | exES φ ih =>
    simp [Formula.size, Formula.encodeBody]; wr_omega
  | and φ ψ ihφ ihψ =>
    simp [Formula.size, Formula.encodeBody]; wr_omega

theorem formula_size_pos {lv le nv ne nV nE : ℕ} (φ : Formula lv le nv ne nV nE) :
    1 ≤ φ.size := by
  cases φ <;> simp [Formula.size]

/-- Continuation invariant for the iterative formula-to-RPN compiler. -/
inductive ParserValid (k lv le : ℕ) :
    BirthEnv → List ℕ → List ℕ → List RpnInstr → ℕ → Prop where
  | nil (env : BirthEnv) (hbal : env.Balanced) :
      ParserValid k lv le env [] [] [] 0
  | parse {nv ne nV nE : ℕ} {env : BirthEnv} {μ : VarMap nv ne nV nE env.m}
      (hμ : env.Matches μ) (φ : Formula lv le nv ne nV nE)
      {tags : List ℕ} {remEnc : List ℕ} {remRpn : List RpnInstr} {steps : ℕ}
      (hrest : ParserValid k lv le env tags remEnc remRpn steps) :
      ParserValid k lv le env (tags ++ [0]) (φ.encodeBody ++ remEnc)
        (rpnOfFormula k μ φ ++ remRpn) (steps + 2 * φ.size)
  | emitNeg {env : BirthEnv} {tags : List ℕ} {remEnc : List ℕ} {remRpn : List RpnInstr}
      {steps : ℕ}
      (hrest : ParserValid k lv le env tags remEnc remRpn steps) :
      ParserValid k lv le env (tags ++ [1]) remEnc ([RpnInstr.neg] ++ remRpn) (steps + 1)
  | emitAnd {env : BirthEnv} {tags : List ℕ} {remEnc : List ℕ} {remRpn : List RpnInstr}
      {steps : ℕ}
      (hrest : ParserValid k lv le env tags remEnc remRpn steps) :
      ParserValid k lv le env (tags ++ [2]) remEnc ([RpnInstr.and] ++ remRpn) (steps + 1)
  | popV {env : BirthEnv} {tags : List ℕ} {remEnc : List ℕ} {remRpn : List RpnInstr}
      {steps : ℕ}
      (hrest : ParserValid k lv le env tags remEnc remRpn steps) :
      ParserValid k lv le env.pushV (tags ++ [3]) remEnc
        ([RpnInstr.and, RpnInstr.and, RpnInstr.project] ++ remRpn) (steps + 1)
  | popE {env : BirthEnv} {tags : List ℕ} {remEnc : List ℕ} {remRpn : List RpnInstr}
      {steps : ℕ}
      (hrest : ParserValid k lv le env tags remEnc remRpn steps) :
      ParserValid k lv le env.pushE (tags ++ [4]) remEnc
        ([RpnInstr.and, RpnInstr.and, RpnInstr.project] ++ remRpn) (steps + 1)
  | popVS {env : BirthEnv} {tags : List ℕ} {remEnc : List ℕ} {remRpn : List RpnInstr}
      {steps : ℕ}
      (hrest : ParserValid k lv le env tags remEnc remRpn steps) :
      ParserValid k lv le env.pushVS (tags ++ [5]) remEnc
        ([RpnInstr.and, RpnInstr.project] ++ remRpn) (steps + 1)
  | popES {env : BirthEnv} {tags : List ℕ} {remEnc : List ℕ} {remRpn : List RpnInstr}
      {steps : ℕ}
      (hrest : ParserValid k lv le env tags remEnc remRpn steps) :
      ParserValid k lv le env.pushES (tags ++ [6]) remEnc
        ([RpnInstr.and, RpnInstr.project] ++ remRpn) (steps + 1)

theorem ParserValid.balanced {k lv le : ℕ} {env : BirthEnv} {tags remEnc : List ℕ}
    {remRpn : List RpnInstr} {steps : ℕ}
    (h : ParserValid k lv le env tags remEnc remRpn steps) : env.Balanced := by
  induction h with
  | nil _ hb => exact hb
  | parse _ _ _ ih | emitNeg _ ih | emitAnd _ ih => exact ih
  | popV _ ih => exact BirthEnv.pushV_balanced ih
  | popE _ ih => exact BirthEnv.pushE_balanced ih
  | popVS _ ih => exact BirthEnv.pushVS_balanced ih
  | popES _ ih => exact BirthEnv.pushES_balanced ih

theorem ParserValid.nil_iff {k lv le : ℕ} {env : BirthEnv} {remEnc : List ℕ}
    {remRpn : List RpnInstr} {steps : ℕ}
    (h : ParserValid k lv le env [] remEnc remRpn steps) :
    remEnc = [] ∧ remRpn = [] ∧ steps = 0 := by
  generalize htags : ([] : List ℕ) = t at h
  cases h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | parse _ _ _ | emitNeg _ | emitAnd _ | popV _ | popE _ | popVS _ | popES _ =>
    simp at htags

/-! ## 3. Backing-array stack helpers (`StackBufs`) -/

/-- Backing buffers for the five parser stacks (`task, v, e, vs, es`), each of length `cap`. -/
structure StackBufs where
  tBuf : List ℕ
  vBuf : List ℕ
  eBuf : List ℕ
  vsBuf : List ℕ
  esBuf : List ℕ

/-- Each buffer has length `cap` and its prefix matches the logical stack contents. -/
structure StackBufs.Ok (b : StackBufs) (cap : ℕ) (tags : List ℕ) (env : BirthEnv) : Prop where
  t_len : b.tBuf.length = cap
  v_len : b.vBuf.length = cap
  e_len : b.eBuf.length = cap
  vs_len : b.vsBuf.length = cap
  es_len : b.esBuf.length = cap
  t_take : b.tBuf.take tags.length = tags
  v_take : b.vBuf.take env.vB.length = env.vB
  e_take : b.eBuf.take env.eB.length = env.eB
  vs_take : b.vsBuf.take env.vsB.length = env.vsB
  es_take : b.esBuf.take env.esB.length = env.esB

/-- Five backing arrays laid out contiguously at `stkBase .. stkBase + 5 * cap`. -/
def stackBufsAssn (stkBase cap : ℕ) (b : StackBufs) : Assn :=
  Assn.list stkBase b.tBuf *
  Assn.list (stkBase + cap) b.vBuf *
  Assn.list (stkBase + 2 * cap) b.eBuf *
  Assn.list (stkBase + 3 * cap) b.vsBuf *
  Assn.list (stkBase + 4 * cap) b.esBuf

/-- The 8-word parser state block `[pos, outPos, sp, m, vSp, eSp, vsSp, esSp]`. -/
def stateBlock (pos outPos : ℕ) (tags : List ℕ) (env : BirthEnv) : List ℕ :=
  [pos, outPos, tags.length, env.m, env.vB.length, env.eB.length, env.vsB.length, env.esB.length]

theorem list_take_set_push {buf xs : List ℕ} {val : ℕ}
    (htake : buf.take xs.length = xs) (hlt : xs.length < buf.length) :
    (buf.set xs.length val).take (xs.length + 1) = xs ++ [val] := by
  refine List.ext_getElem (by simp; wr_omega) fun j hj1 hj2 => ?_
  simp only [List.getElem_take, List.getElem_set]
  split_ifs with hji
  · subst hji; simp
  · have hjlt : j < xs.length := by simp at hj2; wr_omega
    rw [List.getElem_append_left hjlt]
    have hprev := congrArg (fun l => l[j]?) htake
    simp only [List.getElem?_take_of_lt hjlt, List.getElem?_eq_getElem (by wr_omega : j < buf.length),
      List.getElem?_eq_getElem hjlt, Option.some.injEq] at hprev
    exact hprev

theorem list_getElem_of_take_eq {buf xs : List ℕ} {i : ℕ}
    (htake : buf.take xs.length = xs) (hi : i < xs.length) (hbi : i < buf.length) :
    buf[i]'hbi = xs[i]'hi := by
  have hget := congrArg (fun l => l[i]?) htake
  simp only [List.getElem?_take_of_lt hi, List.getElem?_eq_getElem hbi,
    List.getElem?_eq_getElem hi, Option.some.injEq] at hget
  exact hget

theorem list_take_of_take_append {buf xs : List ℕ} {top : ℕ}
    (htake : buf.take (xs.length + 1) = xs ++ [top]) :
    (∀ hlt : xs.length < buf.length, buf[xs.length]'hlt = top) ∧ buf.take xs.length = xs := by
  have h1 : ∀ hlt : xs.length < buf.length, buf[xs.length]'hlt = top := fun hlt => by
    have htake' : buf.take (xs ++ [top]).length = xs ++ [top] := by simpa using htake
    simpa using list_getElem_of_take_eq htake' (by simp) hlt
  have h2 : buf.take xs.length = xs := by
    have := congrArg (List.take xs.length) htake
    rw [List.take_take, Nat.min_eq_left (by wr_omega), List.take_left] at this
    exact this
  exact ⟨h1, h2⟩

theorem list_getElem_of_drop_eq_cons {l rest : List ℕ} {pos x : ℕ}
    (h : l.drop pos = x :: rest) :
    ∃ hlt : pos < l.length, l[pos]'hlt = x := by
  have hne : l.drop pos ≠ [] := by rw [h]; simp
  have hlt : pos < l.length := by
    by_contra hge
    exact hne (List.drop_eq_nil_of_le (by wr_omega))
  have hget : l[pos]'hlt = x := by
    have h0 := congrArg (fun a => a[0]?) h
    simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero,
      List.getElem?_eq_getElem hlt, Option.some.injEq] at h0
    exact h0
  exact ⟨hlt, hget⟩

theorem list_drop_eq_cons3 {l rest : List ℕ} {pos t a b : ℕ}
    (h : l.drop pos = t :: a :: b :: rest) :
    (∃ h0 : pos < l.length, l[pos]'h0 = t) ∧
    (∃ h1 : pos + 1 < l.length, l[pos + 1]'h1 = a) ∧
    (∃ h2 : pos + 2 < l.length, l[pos + 2]'h2 = b) := by
  have h1 : l.drop (pos + 1) = a :: b :: rest := by rw [← List.drop_drop, h]; rfl
  have h2 : l.drop (pos + 2) = b :: rest := by
    rw [show pos + 2 = (pos + 1) + 1 by wr_omega, ← List.drop_drop, h1]; rfl
  exact ⟨list_getElem_of_drop_eq_cons h, list_getElem_of_drop_eq_cons h1, list_getElem_of_drop_eq_cons h2⟩

theorem list_drop_add_of_drop {l a b : List ℕ} {pos : ℕ}
    (h : l.drop pos = a ++ b) : l.drop (pos + a.length) = b := by
  rw [← List.drop_drop, h, List.drop_left]

theorem append_rpn_one (rpnAddr outPos : ℕ) (pref : List RpnInstr) (ins : RpnInstr)
    (hout : outPos = 4 * pref.length) :
    Assn.list rpnAddr (rpnToWords pref) *
    Assn.list (rpnAddr + outPos) (rpnToWords [ins]) ≤
      Assn.list rpnAddr (rpnToWords (pref ++ [ins])) * Assn.gc := by
  rw [rpnToWords_append, Assn.list_append, length_rpnToWords, ← hout]
  exact Assn.le_mul_gc _

theorem append_rpn_two (rpnAddr outPos : ℕ) (pref : List RpnInstr) (i1 i2 : RpnInstr)
    (hout : outPos = 4 * pref.length) :
    Assn.list rpnAddr (rpnToWords pref) *
    Assn.list (rpnAddr + outPos) (rpnToWords [i1]) *
    Assn.list (rpnAddr + (outPos + 4)) (rpnToWords [i2]) ≤
      Assn.list rpnAddr (rpnToWords (pref ++ [i1, i2])) * Assn.gc := by
  have h1 : Assn.list rpnAddr (rpnToWords pref) * Assn.list (rpnAddr + outPos) (rpnToWords [i1]) =
      Assn.list rpnAddr (rpnToWords (pref ++ [i1])) := by
    rw [rpnToWords_append, Assn.list_append, length_rpnToWords, ← hout]
  have h2 : Assn.list rpnAddr (rpnToWords (pref ++ [i1])) * Assn.list (rpnAddr + (outPos + 4)) (rpnToWords [i2]) =
      Assn.list rpnAddr (rpnToWords ((pref ++ [i1]) ++ [i2])) := by
    conv_rhs => rw [rpnToWords_append, Assn.list_append, length_rpnToWords]
    congr 2; simp [hout]; wr_omega
  rw [h1, h2, List.append_assoc]
  exact Assn.le_mul_gc _

theorem append_rpn_three (rpnAddr outPos : ℕ) (pref : List RpnInstr) (i1 i2 i3 : RpnInstr)
    (hout : outPos = 4 * pref.length) :
    Assn.list rpnAddr (rpnToWords pref) *
    Assn.list (rpnAddr + outPos) (rpnToWords [i1]) *
    Assn.list (rpnAddr + (outPos + 4)) (rpnToWords [i2]) *
    Assn.list (rpnAddr + (outPos + 8)) (rpnToWords [i3]) ≤
      Assn.list rpnAddr (rpnToWords (pref ++ [i1, i2, i3])) * Assn.gc := by
  have h1 : Assn.list rpnAddr (rpnToWords pref) * Assn.list (rpnAddr + outPos) (rpnToWords [i1]) =
      Assn.list rpnAddr (rpnToWords (pref ++ [i1])) := by
    rw [rpnToWords_append, Assn.list_append, length_rpnToWords, ← hout]
  have h2 : Assn.list rpnAddr (rpnToWords (pref ++ [i1])) * Assn.list (rpnAddr + (outPos + 4)) (rpnToWords [i2]) =
      Assn.list rpnAddr (rpnToWords ((pref ++ [i1]) ++ [i2])) := by
    conv_rhs => rw [rpnToWords_append, Assn.list_append, length_rpnToWords]
    congr 2; simp [hout]; wr_omega
  have h3 : Assn.list rpnAddr (rpnToWords ((pref ++ [i1]) ++ [i2])) *
      Assn.list (rpnAddr + (outPos + 8)) (rpnToWords [i3]) =
      Assn.list rpnAddr (rpnToWords (((pref ++ [i1]) ++ [i2]) ++ [i3])) := by
    conv_rhs => rw [rpnToWords_append, Assn.list_append, length_rpnToWords]
    congr 2; simp [hout]; wr_omega
  rw [h1, h2, h3, List.append_assoc, List.append_assoc]
  exact Assn.le_mul_gc _

/-! ## 4. Shared parser state (`ParseState`) and compound transition (`compNext`) -/

/-- Full state of the iterative formula body compiler at an intermediate step. -/
structure ParseState (k lv le w : ℕ) where
  code : List ℕ
  phiAddr : ℕ
  stkBase : ℕ
  cap : ℕ
  rpnAddr : ℕ
  stAddr : ℕ
  maxRpn : ℕ
  maxM : ℕ
  totalRpn : List RpnInstr
  pos : ℕ
  outPos : ℕ
  pref : List RpnInstr
  tags : List ℕ
  env : BirthEnv
  bufs : StackBufs
  remEnc : List ℕ
  remRpn : List RpnInstr
  steps : ℕ

/-- Validity side-conditions on a `ParseState`. -/
def ParseState.Ok {k lv le w : ℕ} (s : ParseState k lv le w) : Prop :=
  ParserValid k lv le s.env s.tags s.remEnc s.remRpn s.steps ∧
  s.bufs.Ok s.cap s.tags s.env ∧
  s.code.drop s.pos = s.remEnc ∧
  s.pos ≤ s.code.length ∧
  s.outPos = 4 * s.pref.length ∧
  s.pref ++ s.remRpn = s.totalRpn ∧
  s.outPos + 4 * s.remRpn.length ≤ s.maxRpn ∧
  s.tags.length + 2 * s.steps ≤ s.cap ∧
  s.env.m + s.steps ≤ s.maxM ∧
  s.maxM + 6 < 2 ^ w ∧
  s.maxM ≤ s.cap ∧
  k + 1 < 2 ^ w ∧
  s.phiAddr + s.code.length < 2 ^ w ∧
  s.stkBase + 5 * s.cap < 2 ^ w ∧
  s.rpnAddr + s.maxRpn < 2 ^ w ∧
  s.stAddr + 8 < 2 ^ w ∧
  100 < 2 ^ w

/-- Memory ownership of a `ParseState`. -/
def ParseState.assn {k lv le w : ℕ} (s : ParseState k lv le w) : Assn :=
  Assn.list s.phiAddr s.code *
  stackBufsAssn s.stkBase s.cap s.bufs *
  Assn.list s.rpnAddr (rpnToWords s.pref) *
  Assn.free (s.rpnAddr + s.outPos) (s.maxRpn - s.outPos) *
  Assn.list s.stAddr (stateBlock s.pos s.outPos s.tags s.env)

private theorem buf_push2 {buf xs : List ℕ} {v1 v2 : ℕ}
    (ht : buf.take xs.length = xs) (hcap : xs.length + 2 ≤ buf.length) :
    ((buf.set xs.length v1).set (xs.length + 1) v2).take (xs.length + 2) = xs ++ [v1, v2] := by
  have h1 := list_take_set_push ht (val := v1) (by wr_omega)
  have h2 := list_take_set_push (buf := buf.set xs.length v1) (xs := xs ++ [v1]) (val := v2)
    (by simpa using h1) (by simp; wr_omega)
  simpa [List.append_assoc] using h2

private theorem buf_push3 {buf xs : List ℕ} {v1 v2 v3 : ℕ}
    (ht : buf.take xs.length = xs) (hcap : xs.length + 3 ≤ buf.length) :
    (((buf.set xs.length v1).set (xs.length + 1) v2).set (xs.length + 2) v3).take (xs.length + 3) =
      xs ++ [v1, v2, v3] := by
  have h12 := buf_push2 ht (v1 := v1) (v2 := v2) (by wr_omega)
  have h3 := list_take_set_push (buf := (buf.set xs.length v1).set (xs.length + 1) v2)
    (xs := xs ++ [v1, v2]) (val := v3) (by simpa using h12) (by simp; wr_omega)
  simpa [List.append_assoc] using h3

/-- Pure transition output of `parseComp` on a compound formula `φ`. -/
structure CompNext where
  pref : List RpnInstr
  outPos : ℕ
  tags : List ℕ
  env : BirthEnv
  bufs : StackBufs
  remEnc : List ℕ
  remRpn : List RpnInstr
  steps : ℕ

/-- Deterministic next state computed by `parseComp` for a compound formula `φ`. -/
def compNext {lv le nv ne nV nE : ℕ} (k : ℕ) {env : BirthEnv} (μ : VarMap nv ne nV nE env.m)
    (φ : Formula lv le nv ne nV nE) (bufs : StackBufs) (tags : List ℕ) (pref : List RpnInstr)
    (remEnc : List ℕ) (remRpn : List RpnInstr) (outPos steps1 : ℕ) : CompNext :=
  match φ with
  | .neg ψ =>
    ⟨pref, outPos, tags ++ [1, 0], env,
      { bufs with tBuf := (bufs.tBuf.set tags.length 1).set (tags.length + 1) 0 },
      ψ.encodeBody ++ remEnc, rpnOfFormula k μ ψ ++ ([RpnInstr.neg] ++ remRpn),
      steps1 + 1 + 2 * ψ.size⟩
  | .and ψ₁ ψ₂ =>
    ⟨pref, outPos, tags ++ [2, 0, 0], env,
      { bufs with tBuf := ((bufs.tBuf.set tags.length 2).set (tags.length + 1) 0).set (tags.length + 2) 0 },
      ψ₁.encodeBody ++ (ψ₂.encodeBody ++ remEnc),
      rpnOfFormula k μ ψ₁ ++ (rpnOfFormula k μ ψ₂ ++ ([RpnInstr.and] ++ remRpn)),
      steps1 + 1 + 2 * ψ₂.size + 2 * ψ₁.size⟩
  | .exV ψ =>
    ⟨pref ++ [RpnInstr.isSingleton (env.m + 1) 0, RpnInstr.labPred 3 (env.m + 1) 0 0], outPos + 8,
      tags ++ [3, 0], env.pushV,
      { bufs with
        tBuf := (bufs.tBuf.set tags.length 3).set (tags.length + 1) 0,
        vBuf := bufs.vBuf.set env.vB.length env.m },
      ψ.encodeBody ++ remEnc,
      rpnOfFormula k μ.pushV ψ ++ ([RpnInstr.and, RpnInstr.and, RpnInstr.project] ++ remRpn),
      steps1 + 1 + 2 * ψ.size⟩
  | .exE ψ =>
    ⟨pref ++ [RpnInstr.isSingleton (env.m + 1) 0, RpnInstr.labPred 4 (env.m + 1) 0 0], outPos + 8,
      tags ++ [4, 0], env.pushE,
      { bufs with
        tBuf := (bufs.tBuf.set tags.length 4).set (tags.length + 1) 0,
        eBuf := bufs.eBuf.set env.eB.length env.m },
      ψ.encodeBody ++ remEnc,
      rpnOfFormula k μ.pushE ψ ++ ([RpnInstr.and, RpnInstr.and, RpnInstr.project] ++ remRpn),
      steps1 + 1 + 2 * ψ.size⟩
  | .exVS ψ =>
    ⟨pref ++ [RpnInstr.labPred 3 (env.m + 1) 0 0], outPos + 4,
      tags ++ [5, 0], env.pushVS,
      { bufs with
        tBuf := (bufs.tBuf.set tags.length 5).set (tags.length + 1) 0,
        vsBuf := bufs.vsBuf.set env.vsB.length env.m },
      ψ.encodeBody ++ remEnc,
      rpnOfFormula k μ.pushVS ψ ++ ([RpnInstr.and, RpnInstr.project] ++ remRpn),
      steps1 + 1 + 2 * ψ.size⟩
  | .exES ψ =>
    ⟨pref ++ [RpnInstr.labPred 4 (env.m + 1) 0 0], outPos + 4,
      tags ++ [6, 0], env.pushES,
      { bufs with
        tBuf := (bufs.tBuf.set tags.length 6).set (tags.length + 1) 0,
        esBuf := bufs.esBuf.set env.esB.length env.m },
      ψ.encodeBody ++ remEnc,
      rpnOfFormula k μ.pushES ψ ++ ([RpnInstr.and, RpnInstr.project] ++ remRpn),
      steps1 + 1 + 2 * ψ.size⟩
  | _ => ⟨pref, outPos, tags, env, bufs, remEnc, remRpn, steps1⟩

/-- Pure invariant preservation and measure drop for `compNext`. -/
theorem compNext_ok {k lv le nv ne nV nE w : ℕ} {env : BirthEnv} {μ : VarMap nv ne nV nE env.m}
    {φ : Formula lv le nv ne nV nE} {bufs : StackBufs} {code tags : List ℕ}
    {pref remRpn totalRpn : List RpnInstr} {remEnc : List ℕ}
    {phiAddr stkBase cap rpnAddr stAddr maxRpn maxM pos outPos steps1 : ℕ}
    (hμ : env.Matches μ) (hbufs : bufs.Ok cap tags env) (hsz : 1 < φ.size)
    (hrest : ParserValid k lv le env tags remEnc remRpn steps1)
    (hdrop : code.drop pos = φ.encodeBody ++ remEnc) (_hpos : pos ≤ code.length)
    (hout : outPos = 4 * pref.length)
    (htot : pref ++ (rpnOfFormula k μ φ ++ remRpn) = totalRpn)
    (hrem : outPos + 4 * (rpnOfFormula k μ φ ++ remRpn).length ≤ maxRpn)
    (hcap : tags.length + 1 + 2 * (steps1 + 2 * φ.size) ≤ cap)
    (hm_step : env.m + (steps1 + 2 * φ.size) ≤ maxM)
    (hm6 : maxM + 6 < 2 ^ w) (hmcap : maxM ≤ cap) (hk1 : k + 1 < 2 ^ w)
    (hphi : phiAddr + code.length < 2 ^ w) (hstk : stkBase + 5 * cap < 2 ^ w)
    (hrpn : rpnAddr + maxRpn < 2 ^ w) (hst : stAddr + 8 < 2 ^ w) (hw100 : 100 < 2 ^ w) :
    let nxt := compNext k μ φ bufs tags pref remEnc remRpn outPos steps1
    let s' : ParseState k lv le w :=
      ⟨code, phiAddr, stkBase, cap, rpnAddr, stAddr, maxRpn, maxM, totalRpn,
        pos + 1, nxt.outPos, nxt.pref, nxt.tags, nxt.env, nxt.bufs, nxt.remEnc, nxt.remRpn, nxt.steps⟩
    s'.Ok ∧ nxt.steps < steps1 + 2 * φ.size := by
  dsimp only [ParseState.Ok]
  have hbal := hrest.balanced; unfold BirthEnv.Balanced at hbal
  have htl := hbufs.t_len; have hvl := hbufs.v_len; have hel := hbufs.e_len
  have hvsl := hbufs.vs_len; have hesl := hbufs.es_len
  cases φ with
  | vEq _ _ | eEq _ _ | inc _ _ | vLab _ _ | eLab _ _ | vMem _ _ | eMem _ _ | bot =>
    simp [Formula.size] at hsz
  | neg ψ =>
    simp only [Formula.encodeBody, List.cons_append, rpnOfFormula, Formula.size] at hdrop htot hrem hcap hm_step ⊢
    obtain ⟨hpos_lt, _⟩ := list_getElem_of_drop_eq_cons hdrop
    have hdrop' : code.drop (pos + 1) = ψ.encodeBody ++ remEnc := by simp [← List.drop_drop, hdrop]
    have hψ_pos := formula_size_pos ψ
    have hv' : ParserValid k lv le env ((tags ++ [1]) ++ [0]) (ψ.encodeBody ++ remEnc)
        (rpnOfFormula k μ ψ ++ ([RpnInstr.neg] ++ remRpn)) ((steps1 + 1) + 2 * ψ.size) :=
      ParserValid.parse hμ ψ (ParserValid.emitNeg hrest)
    rw [List.append_assoc] at hv'
    refine ⟨⟨hv', ⟨by simp [compNext, htl], hvl, hel, hvsl, hesl,
        by simpa [compNext, List.length_append] using buf_push2 hbufs.t_take (v1 := 1) (v2 := 0) (by wr_omega),
        hbufs.v_take, hbufs.e_take, hbufs.vs_take, hbufs.es_take⟩,
      hdrop', by wr_omega, hout, by simpa [compNext, List.append_assoc] using htot,
      by simpa [compNext, List.length_append] using hrem,
      by simp [compNext]; wr_omega, by simp [compNext]; wr_omega,
      hm6, hmcap, hk1, hphi, hstk, hrpn, hst, hw100⟩, by simp [compNext]; wr_omega⟩
  | and ψ₁ ψ₂ =>
    simp only [Formula.encodeBody, List.cons_append, rpnOfFormula, Formula.size] at hdrop htot hrem hcap hm_step ⊢
    obtain ⟨hpos_lt, _⟩ := list_getElem_of_drop_eq_cons hdrop
    have hdrop' : code.drop (pos + 1) = ψ₁.encodeBody ++ (ψ₂.encodeBody ++ remEnc) := by
      simp [← List.drop_drop, hdrop, List.append_assoc]
    have h1_pos := formula_size_pos ψ₁; have h2_pos := formula_size_pos ψ₂
    have hv' : ParserValid k lv le env (((tags ++ [2]) ++ [0]) ++ [0])
        (ψ₁.encodeBody ++ (ψ₂.encodeBody ++ remEnc))
        (rpnOfFormula k μ ψ₁ ++ (rpnOfFormula k μ ψ₂ ++ ([RpnInstr.and] ++ remRpn)))
        (((steps1 + 1) + 2 * ψ₂.size) + 2 * ψ₁.size) :=
      ParserValid.parse hμ ψ₁ (ParserValid.parse hμ ψ₂ (ParserValid.emitAnd hrest))
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hv'
    refine ⟨⟨hv', ⟨by simp [compNext, htl], hvl, hel, hvsl, hesl,
        by simpa [compNext, List.length_append] using buf_push3 hbufs.t_take (v1 := 2) (v2 := 0) (v3 := 0) (by wr_omega),
        hbufs.v_take, hbufs.e_take, hbufs.vs_take, hbufs.es_take⟩,
      hdrop', by wr_omega, hout, by simpa [compNext, List.append_assoc] using htot,
      by simpa [compNext, List.length_append] using hrem,
      by simp [compNext]; wr_omega, by simp [compNext]; wr_omega,
      hm6, hmcap, hk1, hphi, hstk, hrpn, hst, hw100⟩, by simp [compNext]; wr_omega⟩
  | exV ψ =>
    simp only [Formula.encodeBody, List.cons_append, rpnOfFormula, Formula.size] at hdrop htot hrem hcap hm_step ⊢
    obtain ⟨hpos_lt, _⟩ := list_getElem_of_drop_eq_cons hdrop
    have hdrop' : code.drop (pos + 1) = ψ.encodeBody ++ remEnc := by simp [← List.drop_drop, hdrop]
    have hψ_pos := formula_size_pos ψ
    have hv' : ParserValid k lv le env.pushV ((tags ++ [3]) ++ [0]) (ψ.encodeBody ++ remEnc)
        (rpnOfFormula k μ.pushV ψ ++ ([RpnInstr.and, RpnInstr.and, RpnInstr.project] ++ remRpn))
        ((steps1 + 1) + 2 * ψ.size) :=
      ParserValid.parse (BirthEnv.pushV_matches hμ) ψ (ParserValid.popV hrest)
    rw [List.append_assoc] at hv'
    refine ⟨⟨hv', ⟨by simp [compNext, htl], by simp [compNext, hvl], hel, hvsl, hesl,
        by simpa [compNext, List.length_append] using buf_push2 hbufs.t_take (v1 := 3) (v2 := 0) (by wr_omega),
        by simpa [compNext, BirthEnv.pushV, List.length_append] using list_take_set_push hbufs.v_take (val := env.m) (by wr_omega),
        hbufs.e_take, hbufs.vs_take, hbufs.es_take⟩,
      hdrop', by wr_omega, by simp [compNext]; wr_omega, by simpa [compNext, List.append_assoc] using htot,
      by simp only [compNext, List.length_append, List.length_cons, List.length_nil] at hrem ⊢; wr_omega,
      by simp [compNext]; wr_omega, by simp [compNext, BirthEnv.pushV]; wr_omega,
      hm6, hmcap, hk1, hphi, hstk, hrpn, hst, hw100⟩, by simp [compNext]; wr_omega⟩
  | exE ψ =>
    simp only [Formula.encodeBody, List.cons_append, rpnOfFormula, Formula.size] at hdrop htot hrem hcap hm_step ⊢
    obtain ⟨hpos_lt, _⟩ := list_getElem_of_drop_eq_cons hdrop
    have hdrop' : code.drop (pos + 1) = ψ.encodeBody ++ remEnc := by simp [← List.drop_drop, hdrop]
    have hψ_pos := formula_size_pos ψ
    have hv' : ParserValid k lv le env.pushE ((tags ++ [4]) ++ [0]) (ψ.encodeBody ++ remEnc)
        (rpnOfFormula k μ.pushE ψ ++ ([RpnInstr.and, RpnInstr.and, RpnInstr.project] ++ remRpn))
        ((steps1 + 1) + 2 * ψ.size) :=
      ParserValid.parse (BirthEnv.pushE_matches hμ) ψ (ParserValid.popE hrest)
    rw [List.append_assoc] at hv'
    refine ⟨⟨hv', ⟨by simp [compNext, htl], hvl, by simp [compNext, hel], hvsl, hesl,
        by simpa [compNext, List.length_append] using buf_push2 hbufs.t_take (v1 := 4) (v2 := 0) (by wr_omega),
        hbufs.v_take,
        by simpa [compNext, BirthEnv.pushE, List.length_append] using list_take_set_push hbufs.e_take (val := env.m) (by wr_omega),
        hbufs.vs_take, hbufs.es_take⟩,
      hdrop', by wr_omega, by simp [compNext]; wr_omega, by simpa [compNext, List.append_assoc] using htot,
      by simp only [compNext, List.length_append, List.length_cons, List.length_nil] at hrem ⊢; wr_omega,
      by simp [compNext]; wr_omega, by simp [compNext, BirthEnv.pushE]; wr_omega,
      hm6, hmcap, hk1, hphi, hstk, hrpn, hst, hw100⟩, by simp [compNext]; wr_omega⟩
  | exVS ψ =>
    simp only [Formula.encodeBody, List.cons_append, rpnOfFormula, Formula.size] at hdrop htot hrem hcap hm_step ⊢
    obtain ⟨hpos_lt, _⟩ := list_getElem_of_drop_eq_cons hdrop
    have hdrop' : code.drop (pos + 1) = ψ.encodeBody ++ remEnc := by simp [← List.drop_drop, hdrop]
    have hψ_pos := formula_size_pos ψ
    have hv' : ParserValid k lv le env.pushVS ((tags ++ [5]) ++ [0]) (ψ.encodeBody ++ remEnc)
        (rpnOfFormula k μ.pushVS ψ ++ ([RpnInstr.and, RpnInstr.project] ++ remRpn))
        ((steps1 + 1) + 2 * ψ.size) :=
      ParserValid.parse (BirthEnv.pushVS_matches hμ) ψ (ParserValid.popVS hrest)
    rw [List.append_assoc] at hv'
    refine ⟨⟨hv', ⟨by simp [compNext, htl], hvl, hel, by simp [compNext, hvsl], hesl,
        by simpa [compNext, List.length_append] using buf_push2 hbufs.t_take (v1 := 5) (v2 := 0) (by wr_omega),
        hbufs.v_take, hbufs.e_take,
        by simpa [compNext, BirthEnv.pushVS, List.length_append] using list_take_set_push hbufs.vs_take (val := env.m) (by wr_omega),
        hbufs.es_take⟩,
      hdrop', by wr_omega, by simp [compNext]; wr_omega, by simpa [compNext, List.append_assoc] using htot,
      by simp only [compNext, List.length_append, List.length_cons, List.length_nil] at hrem ⊢; wr_omega,
      by simp [compNext]; wr_omega, by simp [compNext, BirthEnv.pushVS]; wr_omega,
      hm6, hmcap, hk1, hphi, hstk, hrpn, hst, hw100⟩, by simp [compNext]; wr_omega⟩
  | exES ψ =>
    simp only [Formula.encodeBody, List.cons_append, rpnOfFormula, Formula.size] at hdrop htot hrem hcap hm_step ⊢
    obtain ⟨hpos_lt, _⟩ := list_getElem_of_drop_eq_cons hdrop
    have hdrop' : code.drop (pos + 1) = ψ.encodeBody ++ remEnc := by simp [← List.drop_drop, hdrop]
    have hψ_pos := formula_size_pos ψ
    have hv' : ParserValid k lv le env.pushES ((tags ++ [6]) ++ [0]) (ψ.encodeBody ++ remEnc)
        (rpnOfFormula k μ.pushES ψ ++ ([RpnInstr.and, RpnInstr.project] ++ remRpn))
        ((steps1 + 1) + 2 * ψ.size) :=
      ParserValid.parse (BirthEnv.pushES_matches hμ) ψ (ParserValid.popES hrest)
    rw [List.append_assoc] at hv'
    refine ⟨⟨hv', ⟨by simp [compNext, htl], hvl, hel, hvsl, by simp [compNext, hesl],
        by simpa [compNext, List.length_append] using buf_push2 hbufs.t_take (v1 := 6) (v2 := 0) (by wr_omega),
        hbufs.v_take, hbufs.e_take, hbufs.vs_take,
        by simpa [compNext, BirthEnv.pushES, List.length_append] using list_take_set_push hbufs.es_take (val := env.m) (by wr_omega)⟩,
      hdrop', by wr_omega, by simp [compNext]; wr_omega, by simpa [compNext, List.append_assoc] using htot,
      by simp only [compNext, List.length_append, List.length_cons, List.length_nil] at hrem ⊢; wr_omega,
      by simp [compNext]; wr_omega, by simp [compNext, BirthEnv.pushES]; wr_omega,
      hm6, hmcap, hk1, hphi, hstk, hrpn, hst, hw100⟩, by simp [compNext]; wr_omega⟩

end MinorDecomp.Mso

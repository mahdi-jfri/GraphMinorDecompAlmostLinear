module

public import WordRAM.Coins
public import WordRAM.Derec.Compile
public import WordRAM.Space
public import MinorDecomp.Wram.DepthRules
import WordRAM.Derec.Simulate
import MinorDecomp.Wram.FastArithHook

/-!
# Determinism of the derecursion compiler

`compileHost_sim` exposes the simulation bound for the concrete compiled host program
`Derec.compileHost Q`, using the phase lemmas of `WordRAM/Derec/Simulate.lean` and the
step-by-step simulation of `WordRAM/Derec/SimExec.lean`.

`compileHost_isDeterministic` shows that `Derec.compileHost Q` preserves determinism: a `rand`
statement appears in the compiled host only where `Q` has a `rand`. Combined with the fact that a
deterministic program never reads its random bits (`runsToD_of_isDeterministic`,
`runsTo_of_isDeterministic`), this yields versions of the derecursion compiler for deterministic
programs (`derec_runsToD_det` and `derec_wordSize_det`).
-/

@[expose] public section

open WordRAM

namespace MinorDecomp.Wram

/-! ### Simulation for the concrete compiled host program -/

open WordRAM.Derec in
/-- `Derec.compileHost Q` simulates any bounded-depth run of `Q` at one more bit of word size,
with the same output and linear overhead. -/
theorem compileHost_sim (Q : Program) :
    ∃ A B C F W : ℕ, ∀ w, W ≤ w →
      ∀ x : List ℕ, (∀ v ∈ x, v < 2 ^ w) → ∀ D : ℕ, F * D ≤ 2 ^ w →
        ∀ (ω : ℕ → Bool) (y : List ℕ) (k : ℕ),
          RunsToD w Q D x (subBits (w + 1) w 1 ω) y k →
            ∃ cost, RunsTo (w + 1) (Derec.compileHost Q) x ω y cost ∧
              cost ≤ A * k + B * (x.length + y.length) + C := by
  refine ⟨simStepConst Q, 15, 6 * progRegBound Q + 50, frameSize (progRegBound Q),
    (compileProg Q).length + frameSize (progRegBound Q) + 3, ?_⟩
  intro w hw x hx D hD ω y k ⟨fuel, hrunD⟩
  -- Unpack `runD` into the execution of procedure 0
  simp only [runD] at hrunD
  cases fuel with
  | zero => simp [execD] at hrunD
  | succ fuel =>
    simp only [execD] at hrunD
    cases D with
    | zero => simp at hrunD
    | succ d₀ =>
      cases hargs : evalArgs w { mem := initMem x, regs := fun _ => 0, pos := 0 } [.const x.length] with
      | none => simp [hargs] at hrunD
      | some vs =>
        cases hproc0 : Q.procs[0]? with
        | none => simp [hargs, hproc0] at hrunD
        | some body0 =>
          simp only [hargs, hproc0] at hrunD
          cases hbody0 : execD w Q (subBits (w + 1) w 1 ω) d₀ fuel body0
              { mem := initMem x, regs := fun i => vs.getD i 0, pos := 0 } with
          | none => simp only [hbody0] at hrunD; cases hrunD
          | some res0 =>
            rcases res0 with ⟨o₀, stQ', c₀⟩
            simp only [hbody0, Option.some.injEq, Prod.mk.injEq] at hrunD
            rcases hrunD with ⟨ry, rk⟩
            -- Extract `x.length < 2 ^ w` and `vs = [x.length]`
            have hxn : x.length < 2 ^ w ∧ vs = [x.length] := by
              simp only [evalArgs, Expr.eval] at hargs
              split_ifs at hargs with hlt
              · simp only [Option.some.injEq] at hargs
                exact ⟨hlt, hargs.symm⟩
            rcases hxn with ⟨hxlen, rfl⟩
            -- Word-size facts from `W ≤ w`
            have hpowW : (compileProg Q).length + frameSize (progRegBound Q) + 3 < 2 ^ w :=
              lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) hw)
            have hw2 : 2 < 2 ^ (w + 1) := by rw [pow_succ]; omega
            have hF_lt : 2 * frameSize (progRegBound Q) < 2 ^ (w + 1) := by rw [pow_succ]; omega
            have hM_lt : (compileProg Q).length < 2 ^ (w + 1) := by rw [pow_succ]; omega
            set C : SimCtx := ⟨Q, w, d₀ + 1, ω, hw2, hF_lt, hM_lt, hD⟩
            have hinitMem_lt : ∀ a, initMem x a < 2 ^ w := fun a => getD_lt_two_pow hx a
            have hinitReg_lt : ∀ r, ([x.length].getD r 0) < 2 ^ w :=
              getD_lt_two_pow (by simpa using hxlen)
            have ⟨hmQ', hrQ', ho₀_lt⟩ := execD_lt_two_pow hbody0 hinitMem_lt hinitReg_lt
            have hyLen : y.length = o₀.value := by
              rw [← ry]
              cases o₀ <;> simp [Outcome.value]
            have hy_eq : y = (List.range o₀.value).map stQ'.mem := by
              rw [← ry]
              cases o₀ <;> simp [Outcome.value]
            have hk_eq : k = c₀ + 2 := by
              rw [← rk]; simp [argsSize]; omega
            -- Phase 1: moveInput
            obtain ⟨st1, hmvIn, hlen1, hpos1, heven1⟩ :=
              runs_moveInput (H := compileHost Q) (ω := ω) hw2 hxlen
            -- Phase 2: initFrame0
            have hentry0_le : procEntry Q.procs 0 + stmtLen body0 ≤ (compileProg Q).length :=
              procEntry_add_stmtLen_le Q hproc0
            have hentry0_lt : procEntry Q.procs 0 < 2 ^ (w + 1) := by
              have := one_le_stmtLen body0; omega
            obtain ⟨st2, c2, hinitF, hc2, hpos2, hsp2, hpc2, heven2, hlbl2, hoff2, hregs2⟩ :=
              runs_initFrame0 (H := compileHost Q) (ω := ω) (one_le_progRegBound Q) hF_lt
                hentry0_lt hlen1
            -- Phase 3: mainLoop via sim_execD
            have hcode0 := codeAt_compileProg Q hproc0
            have hinv2 : SimInv C 0 0 0
                { mem := initMem x, regs := fun i => [x.length].getD i 0, pos := 0 } st2 :=
              ⟨hinitMem_lt, hinitReg_lt, fun a => (heven2 a).trans (heven1 a),
                by simpa [SimCtx.F] using hregs2, by simpa [SimCtx.F] using hsp2,
                by simpa [SimCtx.F] using hlbl2, by simpa [SimCtx.F] using hoff2,
                ⟨0, by simp, by rw [hpos2, hpos1]; simp⟩⟩
            obtain ⟨st3, c3, hsr3, hc3, heven3, hpos3, hrest3⟩ :=
              sim_execD C hbody0 (depth := 0) (retLbl := 0) (retOff := 0)
                (start := procEntry Q.procs 0) (next := procEntry Q.procs 0 + stmtLen body0)
                (show 0 + d₀ < d₀ + 1 by omega) hcode0.left
                (by have := one_le_procEntry Q.procs 0; omega)
                hentry0_le (stmtRegBound_le_progRegBound hproc0) rfl hinv2 hpc2
            -- Finish Phase 3: either already halted (returned) or run trailing `ret 0` (normal)
            have hphase3 : ∃ st4 c4, Runs (w + 1) (compileHost Q) ω (mainLoop Q) st2 .normal st4 c4 ∧
                c4 ≤ simStepConst Q * k + 2 ∧
                st4.regs regVal = o₀.value ∧
                (∀ a, st4.mem (2 * a) = stQ'.mem a) := by
              have hCQ : C.Q = Q := rfl
              rw [hCQ] at hc3
              have hAk : simStepConst Q * k = simStepConst Q * c₀ + 2 * simStepConst Q := by
                rw [hk_eq]; ring
              cases o₀ with
              | returned v =>
                rcases hrest3 with ⟨hpc3, hval3⟩
                refine ⟨st3, c3 + 2, hsr3.to_loop hpc3, by omega, hval3, heven3⟩
              | normal =>
                rcases hrest3 with ⟨hpc3, hsp3, hregs3, hlbl3, hoff3, _⟩
                have hinv3 : SimInv C 0 0 0 stQ' st3 :=
                  ⟨hmQ', hrQ', heven3, hregs3, hsp3, hlbl3, hoff3, hpos3⟩
                have hcodeRet : C.code[procEntry Q.procs 0 + stmtLen body0 - 1]? =
                    some (.ret (.const 0)) := by
                  have hr := hcode0.right
                  simp only [compileStmt_length] at hr
                  exact hr.get
                obtain ⟨st4, cRet, hsrRet, hcRet, heven4, _, hpc4, hval4⟩ :=
                  stepRun_ret_const_zero C (depth := 0) (retLbl := 0) (retOff := 0)
                    (show 0 < d₀ + 1 by omega)
                    (by have := one_le_procEntry Q.procs 0; omega) hentry0_le hcodeRet rfl hinv3 hpc3
                refine ⟨st4, c3 + cRet + 2, (hsr3.trans hsrRet).to_loop hpc4, ?_, hval4, heven4⟩
                have hA : 4 * C.code.length + 35 ≤ simStepConst Q := by
                  rw [C.simStepConst_eq]; omega
                omega
            obtain ⟨st4, c4, hloop, hc4, hval4, heven4⟩ := hphase3
            -- Phase 4: moveOutput
            obtain ⟨st5, hmvOut, hmem5⟩ :=
              runs_moveOutput (H := compileHost Q) (ω := ω) hw2 ho₀_lt hval4 heven4
            -- Combine all 4 phases into `hostBody Q`
            have h34 : Runs (w + 1) (compileHost Q) ω (.seq (mainLoop Q) moveOutput)
                st2 (.returned o₀.value) st5 (c4 + (15 * o₀.value + 10) + 1) := by
              rw [runs_seq_iff]; exact Or.inr ⟨st4, c4, 15 * o₀.value + 10, hloop, hmvOut, rfl⟩
            have h24 : Runs (w + 1) (compileHost Q) ω
                (.seq (initFrame0 (progRegBound Q) (procEntry Q.procs 0))
                  (.seq (mainLoop Q) moveOutput))
                st1 (.returned o₀.value) st5 (c2 + (c4 + (15 * o₀.value + 10) + 1) + 1) := by
              rw [runs_seq_iff]; exact Or.inr ⟨st2, c2, _, hinitF, h34, rfl⟩
            have hbodyH : Runs (w + 1) (compileHost Q) ω (hostBody Q)
                { mem := initMem x, regs := fun i => [x.length].getD i 0, pos := 0 }
                (.returned o₀.value) st5
                ((13 * x.length + 5) + (c2 + (c4 + (15 * o₀.value + 10) + 1) + 1) + 1) := by
              simp only [hostBody]
              rw [runs_seq_iff]
              exact Or.inr ⟨st1, 13 * x.length + 5, _, hmvIn, h24, rfl⟩
            -- Wrap in top-level `.call 0 0 [.const x.length]` for `RunsTo`
            set cTotal := 1 + ((13 * x.length + 5) + (c2 + (c4 + (15 * o₀.value + 10) + 1) + 1) + 1) + 1
            have hcallH : Runs (w + 1) (compileHost Q) ω (.call 0 0 [.const x.length])
                { mem := initMem x, regs := fun _ => 0, pos := 0 }
                .normal { st5 with regs := Function.update (fun _ => 0) 0 o₀.value } cTotal := by
              rw [runs_call_iff]
              refine ⟨[x.length], hostBody Q, .returned o₀.value, st5, _, ?_, rfl, hbodyH,
                rfl, rfl, by simp [cTotal, argsSize]⟩
              simp [evalArgs, Expr.eval, show x.length < 2 ^ (w + 1) by rw [pow_succ]; omega]
            rcases hcallH with ⟨fH, hfH⟩
            refine ⟨cTotal, ⟨fH, ?_⟩, by omega⟩
            simp only [run, hfH, Function.update_self, Option.some.injEq, Prod.mk.injEq, and_true]
            rw [hy_eq]
            exact List.map_congr_left fun j hj => hmem5 j (List.mem_range.mp hj)

/-! ### Determinism of the compiled host program -/

/-- A flattened instruction `instr` is not `Derec.Instr.rand`. -/
private def instrNoRand : Derec.Instr → Prop
  | .rand _ _ => False
  | _ => True

private theorem noRand_emitArgs (R : ℕ) (args : List Expr) (i : ℕ) :
    (Derec.emitArgs R args i).NoRand := by
  induction args generalizing i with
  | nil => simp [Derec.emitArgs, Stmt.NoRand]
  | cons a as ih => simp [Derec.emitArgs, Stmt.NoRand, ih]

private theorem noRand_emitZeroRegs (i n : ℕ) :
    (Derec.emitZeroRegs i n).NoRand := by
  induction n generalizing i with
  | zero => simp [Derec.emitZeroRegs, Stmt.NoRand]
  | succ n ih => simp [Derec.emitZeroRegs, Stmt.NoRand, ih]

private theorem noRand_emitInstr (R : ℕ) (entry : ℕ → ℕ) {instr : Derec.Instr}
    (h : instrNoRand instr) : (Derec.emitInstr R entry instr).NoRand := by
  cases instr with
  | rand _ _ => exact False.elim h
  | _ => simp [Derec.emitInstr, Stmt.NoRand, noRand_emitArgs, noRand_emitZeroRegs]

private theorem noRand_dispatchFrom (R : ℕ) (entry : ℕ → ℕ) (l : ℕ) {instrs : List Derec.Instr}
    (h : ∀ instr ∈ instrs, instrNoRand instr) : (Derec.dispatchFrom R entry l instrs).NoRand := by
  induction instrs generalizing l with
  | nil => simp [Derec.dispatchFrom, Stmt.NoRand]
  | cons instr rest ih =>
    simp only [Derec.dispatchFrom, Stmt.NoRand]
    exact ⟨noRand_emitInstr R entry (h instr (by simp)),
      ih (l + 1) fun x hx => h x (by simp [hx])⟩

private theorem compileStmt_noRand (start next : ℕ) {s : Stmt} (hs : s.NoRand) :
    ∀ instr ∈ Derec.compileStmt start next s, instrNoRand instr := by
  induction s generalizing start next with
  | nop => simp [Derec.compileStmt, instrNoRand]
  | assign _ _ => simp [Derec.compileStmt, instrNoRand]
  | store _ _ => simp [Derec.compileStmt, instrNoRand]
  | rand _ => exact False.elim hs
  | call _ _ _ => simp [Derec.compileStmt, instrNoRand]
  | ret _ => simp [Derec.compileStmt, instrNoRand]
  | seq s t ihs iht =>
    intro instr hinstr
    simp only [Derec.compileStmt, List.mem_append] at hinstr
    rcases hinstr with h | h
    · exact ihs _ _ hs.1 _ h
    · exact iht _ _ hs.2 _ h
  | cond e s t ihs iht =>
    intro instr hinstr
    simp only [Derec.compileStmt, List.mem_append, List.mem_singleton] at hinstr
    rcases hinstr with (rfl | h) | h
    · trivial
    · exact ihs _ _ hs.1 _ h
    · exact iht _ _ hs.2 _ h
  | loop e b ihb =>
    intro instr hinstr
    simp only [Derec.compileStmt, List.mem_append, List.mem_singleton] at hinstr
    rcases hinstr with rfl | h
    · trivial
    · exact ihb _ _ hs _ h

private theorem compileProcsAux_noRand (start : ℕ) {procs : List Stmt}
    (h : ∀ s ∈ procs, s.NoRand) :
    ∀ instr ∈ Derec.compileProcsAux start procs, instrNoRand instr := by
  induction procs generalizing start with
  | nil => simp [Derec.compileProcsAux]
  | cons body rest ih =>
    intro instr hinstr
    simp only [Derec.compileProcsAux, List.mem_append, List.mem_singleton] at hinstr
    rcases hinstr with (hbody | rfl) | hrest
    · exact compileStmt_noRand _ _ (h body (by simp)) _ hbody
    · trivial
    · exact ih _ (fun s hs => h s (by simp [hs])) _ hrest

private theorem compileProg_noRand {Q : Program} (hQ : Q.IsDeterministic) :
    ∀ instr ∈ Derec.compileProg Q, instrNoRand instr :=
  compileProcsAux_noRand 1 hQ

/-- The compiled host program preserves determinism: if `Q` contains no `rand` statements, then
neither does `Derec.compileHost Q`. -/
theorem compileHost_isDeterministic {Q : Program} (hQ : Q.IsDeterministic) :
    (Derec.compileHost Q).IsDeterministic := by
  intro s hs
  simp only [Derec.compileHost, List.mem_singleton] at hs
  subst hs
  simp [Derec.hostBody, Derec.moveInput, Derec.initFrame0, Derec.mainLoop, Derec.moveOutput,
    Stmt.NoRand, noRand_emitZeroRegs,
    noRand_dispatchFrom _ _ _ (compileProg_noRand hQ)]

/-! ### Deterministic runs ignore the random bits -/

/-- Executing a `rand`-free statement in a deterministic program never advances `st.pos`. -/
theorem execD_pos_eq_of_noRand {w : ℕ} {p : Program} (hp : p.IsDeterministic)
    {ω : ℕ → Bool} {d fuel : ℕ} {s : Stmt} (hs : s.NoRand) {st : State}
    {o : Outcome} {st' : State} {c : ℕ}
    (h : execD w p ω d fuel s st = some (o, st', c)) :
    st'.pos = st.pos := by
  induction fuel generalizing d s st o st' c with
  | zero => simp [execD] at h
  | succ fuel ih =>
    cases s with
    | nop =>
      simp only [execD, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, _⟩
      rfl
    | assign reg e =>
      simp only [execD] at h
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, _⟩
        rfl
    | store a e =>
      simp only [execD] at h
      cases ha : a.eval w st <;> cases he : e.eval w st <;> simp [ha, he] at h
      rcases h with ⟨_, rfl, _⟩
      rfl
    | rand reg => exact False.elim hs
    | seq s₁ s₂ =>
      simp only [execD] at h
      cases hs₁ : execD w p ω d fuel s₁ st with
      | none => simp [hs₁] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, c₁⟩
        have hpos₁ : st₁.pos = st.pos := ih hs.1 hs₁
        cases o₁ with
        | returned v =>
          simp only [hs₁, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, _⟩
          exact hpos₁
        | normal =>
          simp only [hs₁] at h
          cases hs₂ : execD w p ω d fuel s₂ st₁ with
          | none => simp [hs₂] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, c₂⟩
            simp only [hs₂, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl, _⟩
            exact (ih hs.2 hs₂).trans hpos₁
    | cond e s₁ s₂ =>
      simp only [execD] at h
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        have hbr_nr : (if v = 0 then s₂ else s₁).NoRand := by
          split_ifs
          · exact hs.2
          · exact hs.1
        cases hbr : execD w p ω d fuel (if v = 0 then s₂ else s₁) st with
        | none => simp [hbr] at h
        | some res =>
          rcases res with ⟨o₁, st₁, c₁⟩
          simp only [hbr, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, _⟩
          exact ih hbr_nr hbr
    | loop e body =>
      simp only [execD] at h
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        split_ifs at h with hv
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, _⟩
          rfl
        · cases hbody : execD w p ω d fuel body st with
          | none => simp [hbody] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, c₁⟩
            have hpos₁ : st₁.pos = st.pos := ih (s := body) hs hbody
            cases o₁ with
            | returned u =>
              simp only [hbody, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl, _⟩
              exact hpos₁
            | normal =>
              simp only [hbody] at h
              cases hloop : execD w p ω d fuel (.loop e body) st₁ with
              | none => simp [hloop] at h
              | some res₂ =>
                rcases res₂ with ⟨o₂, st₂, c₂⟩
                simp only [hloop, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨_, rfl, _⟩
                exact (ih hs hloop).trans hpos₁
    | call reg fn args =>
      simp only [execD] at h
      cases d with
      | zero => simp at h
      | succ d =>
        cases hargs : evalArgs w st args <;> cases hproc : p.procs[fn]? <;>
          simp only [hargs, hproc] at h
        · simp at h
        · simp at h
        · simp at h
        · rename_i vs body
          cases hbody : execD w p ω d fuel body { st with regs := fun i => vs.getD i 0 } with
          | none => simp only [hbody] at h; cases h
          | some res =>
            rcases res with ⟨o₁, st₁, c₁⟩
            simp only [hbody, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl, _⟩
            simpa using ih (hp body (List.mem_of_getElem? hproc)) hbody
    | ret e =>
      simp only [execD] at h
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, _⟩
        rfl

/-- A deterministic program does not read its random bits (bounded call depth). -/
theorem runsToD_of_isDeterministic {w : ℕ} {p : Program} {D : ℕ} {input : List ℕ} {ω : ℕ → Bool}
    {out : List ℕ} {cost : ℕ} (hp : p.IsDeterministic)
    (h : RunsToD w p D input ω out cost) (ω' : ℕ → Bool) : RunsToD w p D input ω' out cost := by
  obtain ⟨fuel, hfuel⟩ := h
  refine ⟨fuel, ?_⟩
  unfold runD at hfuel ⊢
  cases hx : execD w p ω D fuel (.call 0 0 [.const input.length])
      { mem := initMem input, regs := fun _ => 0, pos := 0 } with
  | none => simp [hx] at hfuel
  | some res =>
    rcases res with ⟨o, st', c⟩
    have hpos : st'.pos = 0 := execD_pos_eq_of_noRand hp (by simp [Stmt.NoRand]) hx
    have hx' : execD w p ω' D fuel (.call 0 0 [.const input.length])
        { mem := initMem input, regs := fun _ => 0, pos := 0 } = some (o, st', c) :=
      execD_congr_bits hx fun i hi₁ hi₂ => by omega
    rw [hx']
    simpa [hx] using hfuel

/-- A deterministic program does not read its random bits. -/
theorem runsTo_of_isDeterministic {w : ℕ} {p : Program} {input : List ℕ} {ω : ℕ → Bool}
    {out : List ℕ} {cost : ℕ} (hp : p.IsDeterministic)
    (h : RunsTo w p input ω out cost) (ω' : ℕ → Bool) : RunsTo w p input ω' out cost := by
  exact (runsToD_of_isDeterministic hp (runsToD_of_runsTo h) ω').runsTo

/-! ### The compiler for deterministic programs -/

/-- **The compiler for deterministic programs.** For every deterministic program `Q` there are a
deterministic program `H` without recursion and constants `A`, `B`, `C`, `F` and `W` such that
whenever `Q` at word size `w ≥ W` halts on an input `x` of words with output `y` after `k` steps
and with never more than `D` frames, where `F * D ≤ 2 ^ w`, then `H` at word size `w + 1` halts on
`x` with the same output after at most `A * k + B * (len x + len y) + C` steps. -/
theorem derec_runsToD_det (Q : Program) (hQ : Q.IsDeterministic) :
    ∃ H : Program, H.IsNonRecursive ∧ H.IsDeterministic ∧ ∃ A B C F W : ℕ, ∀ w, W ≤ w →
      ∀ x : List ℕ, (∀ v ∈ x, v < 2 ^ w) → ∀ D : ℕ, F * D ≤ 2 ^ w →
        ∀ (ω : ℕ → Bool) (y : List ℕ) (k : ℕ),
          RunsToD w Q D x ω y k →
            ∃ cost, RunsTo (w + 1) H x ω y cost ∧
              cost ≤ A * k + B * (x.length + y.length) + C := by
  obtain ⟨A, B, C, F, W, hsim⟩ := compileHost_sim Q
  refine ⟨Derec.compileHost Q, Derec.compileHost_isNonRecursive Q,
    compileHost_isDeterministic hQ, A, B, C, F, W, fun w hw x hx D hD ω y k hrun => ?_⟩
  exact hsim w hw x hx D hD ω y k (runsToD_of_isDeterministic hQ hrun (subBits (w + 1) w 1 ω))

/-- **The compiler for deterministic programs, at word size `wordSize c`.** For every deterministic
program `Q` there are a deterministic program `H` without recursion and constants `A`, `B`, `C`,
`F` and `c₀` such that for every `c ≥ c₀`, whenever `Q` at word size `wordSize c x - 1` halts on an
input `x` of `(wordSize c x - 1)`-bit words with output `y` after `k` steps and with never more
than `D` frames, where `F * D ≤ 2 ^ (wordSize c x - 1)`, then `H` at word size `wordSize c x` halts
on `x` with the same output after at most `A * k + B * (len x + len y) + C` steps. -/
theorem derec_wordSize_det (Q : Program) (hQ : Q.IsDeterministic) :
    ∃ H : Program, H.IsNonRecursive ∧ H.IsDeterministic ∧ ∃ A B C F c₀ : ℕ,
      ∀ c, c₀ ≤ c → ∀ x : List ℕ, (∀ v ∈ x, v < 2 ^ (wordSize c x - 1)) →
        ∀ D, F * D ≤ 2 ^ (wordSize c x - 1) → ∀ (ω : ℕ → Bool) (y : List ℕ) (k : ℕ),
          RunsToD (wordSize c x - 1) Q D x ω y k →
            ∃ cost, RunsTo (wordSize c x) H x ω y cost ∧
              cost ≤ A * k + B * (x.length + y.length) + C := by
  obtain ⟨H, hNR, hDet, A, B, C, F, W, hsim⟩ := derec_runsToD_det Q hQ
  refine ⟨H, hNR, hDet, A, B, C, F, W + 1, fun c hc x hx D hD ω y k hrun => ?_⟩
  have hle : c ≤ wordSize c x :=
    Nat.le_mul_of_pos_right c (Nat.succ_pos _)
  have hW : W ≤ wordSize c x - 1 := by omega
  have hsucc : wordSize c x - 1 + 1 = wordSize c x := by omega
  rw [← hsucc]
  exact hsim (wordSize c x - 1) hW x hx D hD ω y k hrun

end MinorDecomp.Wram

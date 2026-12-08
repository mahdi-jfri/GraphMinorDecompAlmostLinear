module

public import WordRAM.Derec.Depth
public import WordRAM.Logic
public import WordRAM.Module
public import WordRAM.Space
import MinorDecomp.Wram.FastArithHook

/-!
# Compositional bounds on the call stack depth

`WordRAM/Derec/Depth.lean` defines `execD` and `RunsToD`, which measure the maximum number of
frames on the call stack during a run, and bounds the depth of a whole program without recursion.
`WordRAM/Derec/Guard.lean` does the same for a whole program with guarded recursion.

When different parts of a program bound their call stack for different reasons — for example one
part runs in few steps and another has no recursion — a whole-program condition does not apply.
This file gives general rules to bound the depth piece by piece:

* `execD_of_exec`, `runsToD_of_runsTo`: a run of `k` steps never nests more than `k` frames.
* `DepthOk`: every halting run of statement `s` from state `st` stays within `d` nested calls,
  with compositional rules for monotonicity, cost, call-free statements, sequencing, conditionals,
  loops, calls, and whole-program entry (`runsToD_of_depthOk`).
* `CallsForward`, `CallsForward.depthOk`: calls into a list of named procedures in placed modules
  that only call later names in the list stay within `N.length` frames.
* `wram_calls_forward`: a tactic that proves `CallsForward` for concrete linked modules.
-/

@[expose] public section

open WordRAM

namespace MinorDecomp.Wram

/-! ### Depth is at most the number of steps -/

/-- A halting run of cost `k` never nests more than `k` calls. -/
theorem execD_of_exec {w : ℕ} {p : Program} {ω : ℕ → Bool} {fuel : ℕ} {s : Stmt} {st : State}
    {o : Outcome} {st' : State} {k d : ℕ}
    (h : exec w p ω fuel s st = some (o, st', k)) (hk : k ≤ d) :
    execD w p ω d fuel s st = some (o, st', k) := by
  induction fuel generalizing d s st o st' k with
  | zero => simp [exec] at h
  | succ fuel ih =>
    cases s with
    | nop => simpa [exec, execD] using h
    | assign reg e =>
      simp only [exec, execD] at h ⊢
      cases he : e.eval w st <;> simp [he] at h ⊢; exact h
    | store a e =>
      simp only [exec, execD] at h ⊢
      cases ha : a.eval w st <;> cases he : e.eval w st <;> simp [ha, he] at h ⊢; exact h
    | rand reg => simpa [exec, execD] using h
    | seq s₁ s₂ =>
      simp only [exec, execD] at h ⊢
      cases hs₁ : exec w p ω fuel s₁ st with
      | none => simp [hs₁] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, c₁⟩
        cases o₁ with
        | returned v =>
          simp only [hs₁, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          rw [ih hs₁ (d := d) (by omega)]
        | normal =>
          simp only [hs₁] at h
          cases hs₂ : exec w p ω fuel s₂ st₁ with
          | none => simp [hs₂] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, c₂⟩
            simp only [hs₂, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            rw [ih hs₁ (d := d) (by omega)]
            dsimp only
            rw [ih hs₂ (d := d) (by omega)]
    | cond e s₁ s₂ =>
      simp only [exec, execD] at h ⊢
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h ⊢
        cases hbr : exec w p ω fuel (if v = 0 then s₂ else s₁) st with
        | none => simp [hbr] at h
        | some res =>
          rcases res with ⟨o₁, st₁, c₁⟩
          simp only [hbr, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          rw [ih hbr (d := d) (by omega)]
    | loop e body =>
      simp only [exec, execD] at h ⊢
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h ⊢
        by_cases hv : v = 0
        · simpa [hv] using h
        · simp only [hv, ↓reduceIte] at h ⊢
          cases hbody : exec w p ω fuel body st with
          | none => simp [hbody] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, c₁⟩
            cases o₁ with
            | returned u =>
              simp only [hbody, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              rw [ih hbody (d := d) (by omega)]
            | normal =>
              simp only [hbody] at h
              cases hloop : exec w p ω fuel (.loop e body) st₁ with
              | none => simp [hloop] at h
              | some res₂ =>
                rcases res₂ with ⟨o₂, st₂, c₂⟩
                simp only [hloop, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                rw [ih hbody (d := d) (by omega)]
                dsimp only
                rw [ih hloop (d := d) (by omega)]
    | call reg fn args =>
      simp only [exec, execD] at h ⊢
      cases hargs : evalArgs w st args with
      | none => simp [hargs] at h
      | some vs =>
        cases hproc : p.procs[fn]? with
        | none => simp [hargs, hproc] at h
        | some body =>
          simp only [hargs, hproc] at h
          cases hbody : exec w p ω fuel body { st with regs := fun i => vs.getD i 0 } with
          | none => simp only [hbody] at h; cases h
          | some res =>
            rcases res with ⟨o₁, st₁, c₁⟩
            simp only [hbody, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
            dsimp only
            rw [ih hbody (d := d') (by omega)]
            rfl
    | ret e =>
      simp only [exec, execD] at h ⊢
      cases he : e.eval w st <;> simp [he] at h ⊢; exact h

/-- A run of cost `cost` never has more than `cost` frames on the call stack. -/
theorem runsToD_of_runsTo {w : ℕ} {p : Program} {input : List ℕ} {ω : ℕ → Bool} {out : List ℕ}
    {cost : ℕ} (h : RunsTo w p input ω out cost) : RunsToD w p cost input ω out cost := by
  obtain ⟨fuel, hfuel⟩ := h
  refine ⟨fuel, ?_⟩
  unfold run at hfuel
  unfold runD
  cases hx : exec w p ω fuel (.call 0 0 [.const input.length])
      { mem := initMem input, regs := fun _ => 0, pos := 0 } with
  | none => simp [hx] at hfuel
  | some res =>
    rcases res with ⟨o, st, c⟩
    simp only [hx, Option.some.injEq, Prod.mk.injEq] at hfuel
    rcases hfuel with ⟨rfl, rfl⟩
    rw [execD_of_exec hx le_rfl]

/-! ### `DepthOk` and its compositional rules -/

/-- Every run of `s` from `st` that ends also ends when at most `d` calls may be nested. -/
def DepthOk (w : ℕ) (p : Program) (ω : ℕ → Bool) (d : ℕ) (s : Stmt) (st : State) : Prop :=
  ∀ fuel r, exec w p ω fuel s st = some r → execD w p ω d fuel s st = some r

/-- A larger depth budget preserves `DepthOk`. -/
theorem DepthOk.mono {w : ℕ} {p : Program} {ω : ℕ → Bool} {d d' : ℕ} {s : Stmt} {st : State}
    (hd : d ≤ d') (h : DepthOk w p ω d s st) : DepthOk w p ω d' s st :=
  fun fuel r hr => execD_depth_mono hd (h fuel r hr)

/-- If every halting run of `s` from `st` costs at most `d`, it nests at most `d` calls. -/
theorem DepthOk.of_cost {w : ℕ} {p : Program} {ω : ℕ → Bool} {d : ℕ} {s : Stmt} {st : State}
    (h : ∀ fuel o st' k, exec w p ω fuel s st = some (o, st', k) → k ≤ d) :
    DepthOk w p ω d s st := by
  rintro fuel ⟨o, st', k⟩ hr
  exact execD_of_exec hr (h fuel o st' k hr)

/-- A known run of `s` from `st` of cost `k ≤ d` gives `DepthOk` with budget `d`, since every run
from `st` has the same cost (`Runs.det`). -/
theorem DepthOk.of_runs {w : ℕ} {p : Program} {ω : ℕ → Bool} {d : ℕ} {s : Stmt} {st : State}
    {o : Outcome} {st' : State} {k : ℕ}
    (hrun : Runs w p ω s st o st' k) (hk : k ≤ d) : DepthOk w p ω d s st :=
  DepthOk.of_cost fun fuel o' st'' k' hr => by
    have ⟨_, _, hkeq⟩ := hrun.det ⟨fuel, hr⟩
    omega

/-- Sequencing rule for `DepthOk`. -/
theorem DepthOk.seq {w : ℕ} {p : Program} {ω : ℕ → Bool} {d : ℕ} {s t : Stmt} {st : State}
    (hs : DepthOk w p ω d s st)
    (ht : ∀ st' c, Runs w p ω s st .normal st' c → DepthOk w p ω d t st') :
    DepthOk w p ω d (.seq s t) st := by
  intro fuel r hr
  cases fuel with
  | zero => simp [exec] at hr
  | succ fuel =>
    simp only [exec, execD] at hr ⊢
    cases hs₁ : exec w p ω fuel s st with
    | none => simp [hs₁] at hr
    | some res₁ =>
      rw [hs fuel res₁ hs₁]
      rcases res₁ with ⟨o₁, st₁, c₁⟩
      cases o₁ with
      | returned v => simpa [hs₁] using hr
      | normal =>
        simp only [hs₁] at hr ⊢
        cases hs₂ : exec w p ω fuel t st₁ with
        | none => simp [hs₂] at hr
        | some res₂ =>
          rw [ht st₁ c₁ ⟨fuel, hs₁⟩ fuel res₂ hs₂]
          simpa [hs₂] using hr

/-- Conditional rule for `DepthOk`. -/
theorem DepthOk.cond {w : ℕ} {p : Program} {ω : ℕ → Bool} {d : ℕ} {e : Expr} {s t : Stmt}
    {st : State}
    (h : ∀ v, e.eval w st = some v → DepthOk w p ω d (if v = 0 then t else s) st) :
    DepthOk w p ω d (.cond e s t) st := by
  intro fuel r hr
  cases fuel with
  | zero => simp [exec] at hr
  | succ fuel =>
    simp only [exec, execD] at hr ⊢
    cases he : e.eval w st with
    | none => simp [he] at hr
    | some v =>
      simp only [he] at hr ⊢
      cases hbr : exec w p ω fuel (if v = 0 then t else s) st with
      | none => simp [hbr] at hr
      | some res =>
        rw [h v he fuel res hbr]
        simpa [hbr] using hr

/-- Loop rule for `DepthOk`: if the body satisfies `DepthOk` from every state, so does the loop. -/
theorem DepthOk.loop {w : ℕ} {p : Program} {ω : ℕ → Bool} {d : ℕ} {e : Expr} {body : Stmt}
    {st : State} (h : ∀ st', DepthOk w p ω d body st') :
    DepthOk w p ω d (.loop e body) st := by
  intro fuel
  induction fuel generalizing st with
  | zero => intro r hr; simp [exec] at hr
  | succ fuel ih =>
    intro r hr
    simp only [exec, execD] at hr ⊢
    cases he : e.eval w st with
    | none => simp [he] at hr
    | some v =>
      simp only [he] at hr ⊢
      by_cases hv : v = 0
      · simpa [hv] using hr
      · simp only [hv, ↓reduceIte] at hr ⊢
        cases hbody : exec w p ω fuel body st with
        | none => simp [hbody] at hr
        | some res₁ =>
          rw [h st fuel res₁ hbody]
          rcases res₁ with ⟨o₁, st₁, c₁⟩
          cases o₁ with
          | returned u => simpa [hbody] using hr
          | normal =>
            simp only [hbody] at hr ⊢
            cases hloop : exec w p ω fuel (.loop e body) st₁ with
            | none => simp [hloop] at hr
            | some res₂ =>
              rw [ih res₂ hloop]
              simpa [hloop] using hr

/-- Call rule for `DepthOk`: a call uses one frame on top of its callee's depth budget. -/
theorem DepthOk.call {w : ℕ} {p : Program} {ω : ℕ → Bool} {d r f : ℕ} {args : List Expr}
    {st : State}
    (h : ∀ vs body, evalArgs w st args = some vs → p.procs[f]? = some body →
      DepthOk w p ω d body { st with regs := fun i => vs.getD i 0 }) :
    DepthOk w p ω (d + 1) (.call r f args) st := by
  intro fuel res hr
  cases fuel with
  | zero => simp [exec] at hr
  | succ fuel =>
    simp only [exec, execD] at hr ⊢
    cases hargs : evalArgs w st args with
    | none => simp [hargs] at hr
    | some vs =>
      cases hproc : p.procs[f]? with
      | none => simp [hargs, hproc] at hr
      | some body =>
        simp only [hargs, hproc] at hr ⊢
        cases hbody : exec w p ω fuel body { st with regs := fun i => vs.getD i 0 } with
        | none => simp only [hbody] at hr; cases hr
        | some res₁ =>
          rcases res₁ with ⟨o₁, st₁, c₁⟩
          rw [h vs body hargs hproc fuel (o₁, st₁, c₁) hbody]
          simp only [hbody] at hr ⊢
          exact hr

/-- A statement with no calls satisfies `DepthOk` for every budget `d`. -/
theorem DepthOk.of_noCalls {w : ℕ} {p : Program} {ω : ℕ → Bool} {d : ℕ} {s : Stmt} {st : State}
    (h : ∀ f, ¬ s.Calls f) : DepthOk w p ω d s st := by
  induction s generalizing st with
  | nop =>
    intro fuel r hr
    cases fuel with
    | zero => simp [exec] at hr
    | succ fuel => simpa [exec, execD] using hr
  | assign reg e =>
    intro fuel r hr
    cases fuel with
    | zero => simp [exec] at hr
    | succ fuel =>
      simp only [exec, execD] at hr ⊢
      cases he : e.eval w st <;> simp [he] at hr ⊢; exact hr
  | store a e =>
    intro fuel r hr
    cases fuel with
    | zero => simp [exec] at hr
    | succ fuel =>
      simp only [exec, execD] at hr ⊢
      cases ha : a.eval w st <;> cases he : e.eval w st <;> simp [ha, he] at hr ⊢; exact hr
  | rand reg =>
    intro fuel r hr
    cases fuel with
    | zero => simp [exec] at hr
    | succ fuel => simpa [exec, execD] using hr
  | seq s₁ s₂ ih₁ ih₂ =>
    exact DepthOk.seq (ih₁ fun f hf => h f (Or.inl hf))
      (fun _ _ _ => ih₂ fun f hf => h f (Or.inr hf))
  | cond e s₁ s₂ ih₁ ih₂ =>
    refine DepthOk.cond fun v _ => ?_
    split_ifs
    · exact ih₂ fun f hf => h f (Or.inr hf)
    · exact ih₁ fun f hf => h f (Or.inl hf)
  | loop e body ih =>
    exact DepthOk.loop fun _ => ih h
  | call r f args => exact False.elim (h f rfl)
  | ret e =>
    intro fuel r hr
    cases fuel with
    | zero => simp [exec] at hr
    | succ fuel =>
      simp only [exec, execD] at hr ⊢
      cases he : e.eval w st <;> simp [he] at hr ⊢; exact hr

/-- From `DepthOk` on the body of procedure `0` at the entry state to `RunsToD` for the whole
program (with one extra frame for procedure `0`). -/
theorem runsToD_of_depthOk {w : ℕ} {p : Program} {D : ℕ} {input : List ℕ} {ω : ℕ → Bool}
    {out : List ℕ} {cost : ℕ} {body : Stmt}
    (hp : p.procs[0]? = some body)
    (hd : DepthOk w p ω D body (startState [input.length] (initMem input) 0))
    (h : RunsTo w p input ω out cost) :
    RunsToD w p (D + 1) input ω out cost := by
  have hcall : DepthOk w p ω (D + 1) (.call 0 0 [.const input.length])
      { mem := initMem input, regs := fun _ => 0, pos := 0 } := by
    refine DepthOk.call fun vs body' hargs hproc => ?_
    simp only [evalArgs, Expr.eval] at hargs
    split_ifs at hargs with hlt
    simp only [Option.some.injEq] at hargs
    subst hargs
    rw [hp, Option.some.injEq] at hproc
    subst hproc
    exact hd
  obtain ⟨fuel, hfuel⟩ := h
  refine ⟨fuel, ?_⟩
  unfold run at hfuel
  unfold runD
  cases hx : exec w p ω fuel (.call 0 0 [.const input.length])
      { mem := initMem input, regs := fun _ => 0, pos := 0 } with
  | none => simp [hx] at hfuel
  | some res =>
    rw [hcall fuel res hx]
    simpa [hx] using hfuel

/-! ### Procedures whose calls never form a cycle -/

/-- If every call occurring in `s` satisfies `DepthOk` at budget `d` from every state, then `s`
itself satisfies `DepthOk` at budget `d`. -/
theorem DepthOk.of_calls {w : ℕ} {p : Program} {ω : ℕ → Bool} {d : ℕ} {s : Stmt} {st : State}
    (h : ∀ f, s.Calls f → ∀ r args st', DepthOk w p ω d (.call r f args) st') :
    DepthOk w p ω d s st := by
  induction s generalizing st with
  | nop | assign _ _ | store _ _ | rand _ | ret _ =>
    exact DepthOk.of_noCalls fun _ hf => hf
  | seq s₁ s₂ ih₁ ih₂ =>
    exact DepthOk.seq (ih₁ fun f hf => h f (Or.inl hf))
      (fun _ _ _ => ih₂ fun f hf => h f (Or.inr hf))
  | cond e s₁ s₂ ih₁ ih₂ =>
    refine DepthOk.cond fun v _ => ?_
    split_ifs
    · exact ih₂ fun f hf => h f (Or.inr hf)
    · exact ih₁ fun f hf => h f (Or.inl hf)
  | loop e body ih =>
    exact DepthOk.loop fun _ => ih h
  | call r f args =>
    exact h f rfl r args st

/-- In the modules `ms`, each procedure named in the list `N` calls only procedures named later in
`N`. For every `n ∈ N` some module of `ms` has a procedure `(n, b)`, and for every placement `idx`,
every call in `b idx` goes to `idx n'` for some `n'` after `n` in `N`. -/
def CallsForward {ι : Type} [DecidableEq ι] (ms : List (Module ι)) (N : List ι) : Prop :=
  ∀ n ∈ N, ∃ m ∈ ms, ∃ b, (n, b) ∈ m.procs ∧
    ∀ (idx : ι → ℕ) j, (b idx).Calls j → ∃ n' ∈ N, N.idxOf n < N.idxOf n' ∧ j = idx n'

/-- Stronger form of `CallsForward.depthOk`: a call to `idx n` for `n ∈ N` nests at most
`N.length - N.idxOf n` frames. -/
theorem CallsForward.depthOk_sub {ι : Type} [DecidableEq ι] {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {ms : List (Module ι)} {N : List ι} {idx : ι → ℕ}
    (h : CallsForward ms N) (hpl : ∀ m ∈ ms, m.Placed p idx) :
    ∀ n ∈ N, ∀ r args st, DepthOk w p ω (N.length - N.idxOf n) (.call r (idx n) args) st := by
  suffices haux : ∀ k, ∀ n ∈ N, N.length - N.idxOf n ≤ k →
      ∀ r args st, DepthOk w p ω k (.call r (idx n) args) st by
    intro n hn r args st
    exact haux (N.length - N.idxOf n) n hn le_rfl r args st
  intro k
  induction k with
  | zero =>
    intro n hn hle
    have hlt : N.idxOf n < N.length := List.idxOf_lt_length_iff.mpr hn
    omega
  | succ k ih =>
    intro n hn hle r args st
    refine DepthOk.call fun vs body _ hproc => ?_
    obtain ⟨m, hm, b, hmem, hcalls⟩ := h n hn
    have hplaced : p.procs[idx n]? = some (b idx) := hpl m hm n b hmem
    rw [hplaced, Option.some.injEq] at hproc
    subst hproc
    refine DepthOk.of_calls fun j hj r' args' st' => ?_
    obtain ⟨n', hn', hlt, rfl⟩ := hcalls idx j hj
    exact ih n' hn' (by omega) r' args' st'

/-- A call to any procedure named in `N`, when `CallsForward ms N` and every module of `ms` is
placed in `p` at `idx`, never nests more than `N.length` frames. -/
theorem CallsForward.depthOk {ι : Type} [DecidableEq ι] {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {ms : List (Module ι)} {N : List ι} {idx : ι → ℕ}
    (h : CallsForward ms N) (hpl : ∀ m ∈ ms, m.Placed p idx) :
    ∀ n ∈ N, ∀ r args st, DepthOk w p ω N.length (.call r (idx n) args) st :=
  fun n hn r args st => (h.depthOk_sub hpl n hn r args st).mono (Nat.sub_le _ _)

/-! ### Proving `CallsForward` for concrete modules -/

/-- `forUp` makes the same calls as its body. -/
@[simp] theorem calls_forUp (f r : ℕ) (hi : Expr) (body : Stmt) :
    (forUp r hi body).Calls f ↔ body.Calls f := by
  simp [forUp, Stmt.Calls]

/-- `forRange` makes the same calls as its body. -/
@[simp] theorem calls_forRange (f r : ℕ) (lo hi : Expr) (body : Stmt) :
    (forRange r lo hi body).Calls f ↔ body.Calls f := by
  simp [forRange, Stmt.Calls]

/-- Find the first body named `n` in a list of named bodies. -/
def lookupProc {ι : Type} [DecidableEq ι] (n : ι) : List (ι × Body ι) → Option (Body ι)
  | [] => none
  | (n', b) :: rest => if n' = n then some b else lookupProc n rest

theorem mem_of_lookupProc {ι : Type} [DecidableEq ι] {n : ι} {b : Body ι}
    {l : List (ι × Body ι)} (h : lookupProc n l = some b) : (n, b) ∈ l := by
  induction l with
  | nil => simp [lookupProc] at h
  | cons hd tl ih =>
    rcases hd with ⟨n', b'⟩
    simp only [lookupProc] at h
    split_ifs at h with heq
    · simp only [Option.some.injEq] at h
      subst heq; subst h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- Single-name check used by `callsForward_of_lookup`: look up `n` in `linkProcs ms` and check
that every call of its body goes to a later name in `N`. -/
def LookupCallsForward {ι : Type} [DecidableEq ι] (ms : List (Module ι)) (N : List ι) (n : ι) :
    Prop :=
  match lookupProc n (linkProcs ms) with
  | none => False
  | some b =>
    ∀ (idx : ι → ℕ) j, (b idx).Calls j →
      ∃ n' ∈ N, N.idxOf n < N.idxOf n' ∧ j = idx n'

/-- Prove `CallsForward ms N` by looking up each `n ∈ N` in `linkProcs ms` and checking its
body's calls. -/
theorem callsForward_of_lookup {ι : Type} [DecidableEq ι] {ms : List (Module ι)} {N : List ι}
    (h : ∀ n ∈ N, LookupCallsForward ms N n) :
    CallsForward ms N := by
  intro n hn
  have hn' := h n hn
  unfold LookupCallsForward at hn'
  cases hlook : lookupProc n (linkProcs ms) with
  | none => simp [hlook] at hn'
  | some b =>
    simp only [hlook] at hn'
    obtain ⟨m, hm, hmem⟩ := List.mem_flatMap.mp (mem_of_lookupProc hlook)
    exact ⟨m, hm, b, hmem, hn'⟩

/-- Witness a forward call from `idx n' = j`, checking membership and list order by `decide`. -/
theorem exists_callsForward_of_eq {ι : Type} [DecidableEq ι] {N : List ι} {n n' : ι}
    {idx : ι → ℕ} {j : ℕ} (hj : idx n' = j)
    (hmem : n' ∈ N := by decide) (hlt : N.idxOf n < N.idxOf n' := by decide) :
    ∃ n'' ∈ N, N.idxOf n < N.idxOf n'' ∧ j = idx n'' :=
  ⟨n', hmem, hlt, hj.symm⟩

/-- The list of procedure indices called anywhere in `s`. -/
def stmtCallees : Stmt → List ℕ
  | .call _ g _ => [g]
  | .seq s t => stmtCallees s ++ stmtCallees t
  | .cond _ s t => stmtCallees s ++ stmtCallees t
  | .loop _ body => stmtCallees body
  | _ => []

/-- `s.Calls f` holds if and only if `f` appears in `stmtCallees s`. -/
theorem calls_iff_mem_stmtCallees (s : Stmt) (f : ℕ) : s.Calls f ↔ f ∈ stmtCallees s := by
  induction s with
  | call _ g _ => simp [Stmt.Calls, stmtCallees, eq_comm]
  | seq s t ihs iht => simp [Stmt.Calls, stmtCallees, ihs, iht]
  | cond _ s t ihs iht => simp [Stmt.Calls, stmtCallees, ihs, iht]
  | loop _ body ih => simp [Stmt.Calls, stmtCallees, ih]
  | _ => simp [Stmt.Calls, stmtCallees]

/-- Prove the forward-call property of a single body `(n, b)` by giving its list `cs` of callee
names: `∀ idx, stmtCallees (b idx) = cs.map idx` typically holds by `fun _ => rfl`, and the order
check closes by `decide`. -/
theorem callsForward_body_of_callees {ι : Type} [DecidableEq ι] {N : List ι} {n : ι}
    {b : Body ι} {cs : List ι}
    (hcal : ∀ idx, stmtCallees (b idx) = cs.map idx)
    (hord : (cs.all fun n' => decide (n' ∈ N ∧ N.idxOf n < N.idxOf n')) = true) :
    ∀ (idx : ι → ℕ) j, (b idx).Calls j → ∃ n' ∈ N, N.idxOf n < N.idxOf n' ∧ j = idx n' := by
  intro idx j hj
  rw [calls_iff_mem_stmtCallees, hcal idx, List.mem_map] at hj
  obtain ⟨n', hn'cs, rfl⟩ := hj
  have h' := List.all_eq_true.mp hord n' hn'cs
  simp only [decide_eq_true_eq] at h'
  exact ⟨n', h'.1, h'.2, rfl⟩

/-- Prove `CallsForward ms N` for concrete modules and procedure bodies. Pass the procedure
definitions used by the modules in `[...]`; `forRange`, `forUp`, and `Stmt.Calls` are simplified
automatically, and the order in `N` is checked by `decide`. -/
syntax "wram_calls_forward" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| wram_calls_forward) =>
    `(tactic| wram_calls_forward [])
  | `(tactic| wram_calls_forward [$[$xs],*]) =>
    `(tactic| (
      apply callsForward_of_lookup
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        imp_false, not_false_eq_true, implies_true, and_true]
      try (repeat' apply And.intro)
      all_goals (
        intro _idx _j _hj
        simp only [Stmt.Calls, calls_forUp, calls_forRange, false_or, or_false, or_self,
          $[$xs],*] at _hj
        repeat (first
          | exact False.elim _hj
          | exact exists_callsForward_of_eq _hj
          | rcases _hj with _hj | _hj))))

end MinorDecomp.Wram

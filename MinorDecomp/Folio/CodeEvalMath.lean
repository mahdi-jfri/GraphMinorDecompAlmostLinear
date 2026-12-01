module

public import MinorDecomp.Folio.Contract
public import Mathlib.Computability.PartrecCode
public import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fuel-and-value-bounded evaluator for `Nat.Partrec.Code`

Defines a total fuel-and-value-bounded evaluator `beval (fuel cap : ℕ) (c : Nat.Partrec.Code) (n : ℕ)`
returning `(Option ℕ × ℕ)` (value and remaining fuel), and proves:
- `beval_fuel_le` (fuel never increases),
- `beval_val_lt` (returned value `< cap`),
- `beval_mono` (exact fuel conservation under larger `fuel` and `cap`),
- `beval_sound` (every returned value belongs to `c.eval n`),
- `beval_complete` (every value in `c.eval n` is returned for all sufficiently large `fuel, cap`),
- `computable_beval` (for every fixed `c`, `beval` is `Computable` in `(fuel, cap, n)`).
-/

@[expose] public section

namespace MinorDecomp

open Nat.Partrec (Code)

/-! ## Section 1: Pure fuel-and-value-bounded evaluator `beval` -/

/-- Bounded `isqrt` helper: consumes `Nat.sqrt n + 1` fuel if available and returns
`(some (Nat.sqrt n), fuel - (Nat.sqrt n + 1))`, otherwise `(none, 0)`. -/
def bsqrt (fuel n : ℕ) : Option ℕ × ℕ :=
  if Nat.sqrt n < fuel then (some (Nat.sqrt n), fuel - (Nat.sqrt n + 1))
  else (none, 0)

theorem bsqrt_fuel_le (fuel n : ℕ) : (bsqrt fuel n).2 ≤ fuel := by
  unfold bsqrt; split_ifs <;> omega

theorem bsqrt_mono {fuel fuel' n s r : ℕ} (h : bsqrt fuel n = (some s, r)) (hle : fuel ≤ fuel') :
    bsqrt fuel' n = (some s, r + (fuel' - fuel)) := by
  unfold bsqrt at h ⊢
  split_ifs at h with h1
  · simp only [Prod.mk.injEq, Option.some.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have h2 : Nat.sqrt n < fuel' := by omega
    simp only [h2, ↓reduceIte, Prod.mk.injEq, Option.some.injEq, true_and]
    omega
  · exact absurd (congrArg Prod.fst h) (by simp)

/-- Structurally recursive loop for `prec cf cg` executing up to `s` iterations with remaining fuel `f`. -/
def bevalPrecLoop (evalG : ℕ → ℕ → ℕ → Option ℕ × ℕ) (cap a m : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Option ℕ × ℕ
  | 0, f, y, acc => if y < m then (none, 0) else (some acc, f)
  | s + 1, f, y, acc =>
    if y < m then
      match f with
      | 0 => (none, 0)
      | f' + 1 =>
        let p1 := Nat.pair y acc
        if p1 < cap then
          let p2 := Nat.pair a p1
          if p2 < cap then
            match evalG f' cap p2 with
            | (some acc', f'') => bevalPrecLoop evalG cap a m s f'' (y + 1) acc'
            | (none, _) => (none, 0)
          else (none, 0)
        else (none, 0)
    else (some acc, f)

/-- Structurally recursive loop for `rfind' cf` executing up to `s` iterations with remaining fuel `f`. -/
def bevalRfindLoop (evalF : ℕ → ℕ → ℕ → Option ℕ × ℕ) (cap a : ℕ) :
    ℕ → ℕ → ℕ → Option ℕ × ℕ
  | 0, _, _ => (none, 0)
  | s + 1, f, m =>
    match f with
    | 0 => (none, 0)
    | f' + 1 =>
      if m < cap then
        let p := Nat.pair a m
        if p < cap then
          match evalF f' cap p with
          | (some x, f'') =>
            if x = 0 then (some m, f'')
            else bevalRfindLoop evalF cap a s f'' (m + 1)
          | (none, _) => (none, 0)
        else (none, 0)
      else (none, 0)

/-- Fuel-and-value-bounded evaluator for `c : Nat.Partrec.Code`.
Always returns `(none, 0)` on failure, or `(some y, r)` with `y < cap` and `r < fuel`. -/
def beval : ℕ → ℕ → Code → ℕ → Option ℕ × ℕ
  | 0, _, _, _ => (none, 0)
  | f + 1, cap, c, n =>
    if n < cap then
      match c with
      | .zero => (some 0, f)
      | .succ => if n + 1 < cap then (some (n + 1), f) else (none, 0)
      | .left =>
        match bsqrt f n with
        | (some _, f1) => (some n.unpair.1, f1)
        | (none, _) => (none, 0)
      | .right =>
        match bsqrt f n with
        | (some _, f1) => (some n.unpair.2, f1)
        | (none, _) => (none, 0)
      | .pair cf cg =>
        match beval f cap cf n with
        | (some x, f1) =>
          match beval f1 cap cg n with
          | (some y, f2) =>
            let z := Nat.pair x y
            if z < cap then (some z, f2) else (none, 0)
          | (none, _) => (none, 0)
        | (none, _) => (none, 0)
      | .comp cf cg =>
        match beval f cap cg n with
        | (some x, f1) => beval f1 cap cf x
        | (none, _) => (none, 0)
      | .prec cf cg =>
        match bsqrt f n with
        | (some _, f1) =>
          let a := n.unpair.1
          let m := n.unpair.2
          match beval f1 cap cf a with
          | (some acc0, f2) =>
            bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap a m f2 f2 0 acc0
          | (none, _) => (none, 0)
        | (none, _) => (none, 0)
      | .rfind' cf =>
        match bsqrt f n with
        | (some _, f1) =>
          let a := n.unpair.1
          let m := n.unpair.2
          bevalRfindLoop (fun fk cp v => beval fk cp cf v) cap a f1 f1 m
        | (none, _) => (none, 0)
    else (none, 0)

/-! ## Section 2: Fuel bound, step independence, value bound, and monotonicity -/

theorem bevalPrecLoop_fuel_le (evalG : ℕ → ℕ → ℕ → Option ℕ × ℕ)
    (hG : ∀ fk cp v, (evalG fk cp v).2 ≤ fk) (cap a m s f y acc : ℕ) :
    (bevalPrecLoop evalG cap a m s f y acc).2 ≤ f := by
  induction s generalizing f y acc with
  | zero => unfold bevalPrecLoop; split_ifs <;> omega
  | succ s ih =>
    unfold bevalPrecLoop; split_ifs
    · cases f with
      | zero => simp
      | succ f' =>
        dsimp only; split_ifs
        · cases h : evalG f' cap (Nat.pair a (Nat.pair y acc)) with
          | mk o f'' =>
            have hf'' : f'' ≤ f' := by have := hG f' cap (Nat.pair a (Nat.pair y acc)); rw [h] at this; exact this
            cases o with
            | none => simp
            | some acc' => exact le_trans (ih f'' (y + 1) acc') (by omega)
        · simp
        · simp
    · omega

theorem bevalRfindLoop_fuel_le (evalF : ℕ → ℕ → ℕ → Option ℕ × ℕ)
    (hF : ∀ fk cp v, (evalF fk cp v).2 ≤ fk) (cap a s f m : ℕ) :
    (bevalRfindLoop evalF cap a s f m).2 ≤ f := by
  induction s generalizing f m with
  | zero => simp [bevalRfindLoop]
  | succ s ih =>
    unfold bevalRfindLoop
    cases f with
    | zero => simp
    | succ f' =>
      dsimp only; split_ifs
      · cases h : evalF f' cap (Nat.pair a m) with
        | mk o f'' =>
          have hf'' : f'' ≤ f' := by have := hF f' cap (Nat.pair a m); rw [h] at this; exact this
          cases o with
          | none => simp
          | some x =>
            dsimp only; split_ifs
            · omega
            · exact le_trans (ih f'' (m + 1)) (by omega)
      · simp
      · simp

theorem bevalPrecLoop_steps_indep (evalG : ℕ → ℕ → ℕ → Option ℕ × ℕ)
    (hG : ∀ fk cp v, (evalG fk cp v).2 ≤ fk) (cap a m : ℕ) :
    ∀ s₁ s₂ f y acc, f ≤ s₁ → f ≤ s₂ →
      bevalPrecLoop evalG cap a m s₁ f y acc = bevalPrecLoop evalG cap a m s₂ f y acc := by
  intro s₁; induction s₁ with
  | zero =>
    intro s₂ f y acc h1 _
    have hf0 : f = 0 := by omega
    subst hf0
    cases s₂ with
    | zero => rfl
    | succ s₂ => unfold bevalPrecLoop; split_ifs <;> rfl
  | succ s₁ ih =>
    intro s₂ f y acc h1 h2
    cases s₂ with
    | zero =>
      have hf0 : f = 0 := by omega
      subst hf0
      unfold bevalPrecLoop; split_ifs <;> rfl
    | succ s₂ =>
      unfold bevalPrecLoop; split_ifs with hlt
      · cases f with
        | zero => rfl
        | succ f' =>
          dsimp only; split_ifs
          · cases h : evalG f' cap (Nat.pair a (Nat.pair y acc)) with
            | mk o f'' =>
              have hf'' : f'' ≤ f' := by have := hG f' cap (Nat.pair a (Nat.pair y acc)); rw [h] at this; exact this
              cases o with
              | none => rfl
              | some acc' => exact ih s₂ f'' (y + 1) acc' (by omega) (by omega)
          · rfl
          · rfl
      · rfl

theorem bevalRfindLoop_steps_indep (evalF : ℕ → ℕ → ℕ → Option ℕ × ℕ)
    (hF : ∀ fk cp v, (evalF fk cp v).2 ≤ fk) (cap a : ℕ) :
    ∀ s₁ s₂ f m, f ≤ s₁ → f ≤ s₂ →
      bevalRfindLoop evalF cap a s₁ f m = bevalRfindLoop evalF cap a s₂ f m := by
  intro s₁; induction s₁ with
  | zero =>
    intro s₂ f m h1 _
    have hf0 : f = 0 := by omega
    subst hf0
    cases s₂ <;> simp [bevalRfindLoop]
  | succ s₁ ih =>
    intro s₂ f m h1 h2
    cases s₂ with
    | zero =>
      have hf0 : f = 0 := by omega
      subst hf0
      simp [bevalRfindLoop]
    | succ s₂ =>
      unfold bevalRfindLoop
      cases f with
      | zero => rfl
      | succ f' =>
        dsimp only; split_ifs
        · cases h : evalF f' cap (Nat.pair a m) with
          | mk o f'' =>
            have hf'' : f'' ≤ f' := by have := hF f' cap (Nat.pair a m); rw [h] at this; exact this
            cases o with
            | none => rfl
            | some x =>
              dsimp only; split_ifs
              · rfl
              · exact ih s₂ f'' (m + 1) (by omega) (by omega)
        · rfl
        · rfl

theorem beval_fuel_le (c : Code) : ∀ fuel cap n, (beval fuel cap c n).2 ≤ fuel := by
  induction c with
  | zero => intro fuel cap n; cases fuel with | zero => simp [beval] | succ f => simp only [beval]; split_ifs <;> simp
  | succ => intro fuel cap n; cases fuel with | zero => simp [beval] | succ f => simp only [beval]; split_ifs <;> simp
  | left =>
    intro fuel cap n; cases fuel with
    | zero => simp [beval]
    | succ f =>
      simp only [beval]; split_ifs
      · cases h : bsqrt f n with
        | mk o f1 => have := bsqrt_fuel_le f n; rw [h] at this; cases o <;> simp <;> omega
      · simp
  | right =>
    intro fuel cap n; cases fuel with
    | zero => simp [beval]
    | succ f =>
      simp only [beval]; split_ifs
      · cases h : bsqrt f n with
        | mk o f1 => have := bsqrt_fuel_le f n; rw [h] at this; cases o <;> simp <;> omega
      · simp
  | pair cf cg ihf ihg =>
    intro fuel cap n; cases fuel with
    | zero => simp [beval]
    | succ f =>
      simp only [beval]; split_ifs
      · cases hf : beval f cap cf n with
        | mk ox f1 =>
          have h1 := ihf f cap n; rw [hf] at h1
          cases ox with
          | none => simp
          | some x =>
            dsimp only
            cases hg : beval f1 cap cg n with
            | mk oy f2 =>
              have h2 := ihg f1 cap n; rw [hg] at h2
              cases oy with
              | none => simp
              | some y => dsimp only; split_ifs <;> simp <;> omega
      · simp
  | comp cf cg ihf ihg =>
    intro fuel cap n; cases fuel with
    | zero => simp [beval]
    | succ f =>
      simp only [beval]; split_ifs
      · cases hg : beval f cap cg n with
        | mk ox f1 =>
          have h1 := ihg f cap n; rw [hg] at h1
          cases ox with
          | none => simp
          | some x => exact le_trans (ihf f1 cap x) (by omega)
      · simp
  | prec cf cg ihf ihg =>
    intro fuel cap n; cases fuel with
    | zero => simp [beval]
    | succ f =>
      simp only [beval]; split_ifs
      · cases hs : bsqrt f n with
        | mk os f1 =>
          have h1 := bsqrt_fuel_le f n; rw [hs] at h1
          cases os with
          | none => simp
          | some s =>
            dsimp only
            cases hf : beval f1 cap cf n.unpair.1 with
            | mk oa f2 =>
              have h2 := ihf f1 cap n.unpair.1; rw [hf] at h2
              cases oa with
              | none => simp
              | some acc0 =>
                exact le_trans (bevalPrecLoop_fuel_le _ ihg cap n.unpair.1 n.unpair.2 f2 f2 0 acc0) (by omega)
      · simp
  | rfind' cf ihf =>
    intro fuel cap n; cases fuel with
    | zero => simp [beval]
    | succ f =>
      simp only [beval]; split_ifs
      · cases hs : bsqrt f n with
        | mk os f1 =>
          have h1 := bsqrt_fuel_le f n; rw [hs] at h1
          cases os with
          | none => simp
          | some s =>
            exact le_trans (bevalRfindLoop_fuel_le _ ihf cap n.unpair.1 f1 f1 n.unpair.2) (by omega)
      · simp

theorem beval_val_lt (c : Code) :
    ∀ fuel cap n y, (beval fuel cap c n).1 = some y → y < cap := by
  induction c with
  | zero =>
    intro fuel cap n y h; cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      by_cases hn : n < cap
      · simp only [beval, hn, ↓reduceIte, Option.some.injEq] at h; omega
      · simp [beval, hn] at h
  | succ =>
    intro fuel cap n y h; cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      by_cases hn : n < cap
      · by_cases h1 : n + 1 < cap
        · simp only [beval, hn, h1, ↓reduceIte, Option.some.injEq] at h; omega
        · simp [beval, hn, h1] at h
      · simp [beval, hn] at h
  | left =>
    intro fuel cap n y h; cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      by_cases hn : n < cap
      · simp only [beval, hn, ↓reduceIte] at h
        cases hs : bsqrt f n with
        | mk o f1 => rw [hs] at h; cases o <;> simp at h; subst h; exact lt_of_le_of_lt (Nat.unpair_left_le n) hn
      · simp [beval, hn] at h
  | right =>
    intro fuel cap n y h; cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      by_cases hn : n < cap
      · simp only [beval, hn, ↓reduceIte] at h
        cases hs : bsqrt f n with
        | mk o f1 => rw [hs] at h; cases o <;> simp at h; subst h; exact lt_of_le_of_lt (Nat.unpair_right_le n) hn
      · simp [beval, hn] at h
  | pair cf cg _ _ =>
    intro fuel cap n y h; cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      by_cases hn : n < cap
      · simp only [beval, hn, ↓reduceIte] at h
        cases hf : beval f cap cf n with
        | mk ox f1 =>
          rw [hf] at h; cases ox with
          | none => simp at h
          | some x =>
            dsimp only at h
            cases hg : beval f1 cap cg n with
            | mk oy f2 =>
              rw [hg] at h; cases oy with
              | none => simp at h
              | some y' =>
                dsimp only at h
                by_cases hz : Nat.pair x y' < cap
                · simp only [hz, ↓reduceIte, Option.some.injEq] at h; omega
                · simp [hz] at h
      · simp [beval, hn] at h
  | comp cf cg ihf _ =>
    intro fuel cap n y h; cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      by_cases hn : n < cap
      · simp only [beval, hn, ↓reduceIte] at h
        cases hg : beval f cap cg n with
        | mk ox f1 => rw [hg] at h; cases ox with | none => simp at h | some x => exact ihf f1 cap x y h
      · simp [beval, hn] at h
  | prec cf cg ihf ihg =>
    intro fuel cap n y h; cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      by_cases hn : n < cap
      · simp only [beval, hn, ↓reduceIte] at h
        cases hs : bsqrt f n with
        | mk os f1 =>
          rw [hs] at h; cases os with
          | none => simp at h
          | some s =>
            dsimp only at h
            cases hf : beval f1 cap cf n.unpair.1 with
            | mk oa f2 =>
              rw [hf] at h; cases oa with
              | none => simp at h
              | some acc0 =>
                have hacc0 : acc0 < cap := ihf f1 cap n.unpair.1 acc0 (by rw [hf])
                have hloop : ∀ s fk yi acci, acci < cap →
                    (bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap n.unpair.1 n.unpair.2 s fk yi acci).1 = some y →
                    y < cap := by
                  intro s; induction s with
                  | zero =>
                    intro fk yi acci hlt hl
                    unfold bevalPrecLoop at hl
                    by_cases h1 : yi < n.unpair.2
                    · simp [h1] at hl
                    · simp only [h1, ↓reduceIte, Option.some.injEq] at hl; omega
                  | succ s ih =>
                    intro fk yi acci hlt hl
                    unfold bevalPrecLoop at hl
                    by_cases h1 : yi < n.unpair.2
                    · simp only [h1, ↓reduceIte] at hl
                      cases fk with
                      | zero => simp at hl
                      | succ fk' =>
                        dsimp only at hl
                        by_cases h2 : Nat.pair yi acci < cap
                        · by_cases h3 : Nat.pair n.unpair.1 (Nat.pair yi acci) < cap
                          · simp only [h2, h3, ↓reduceIte] at hl
                            cases hg : beval fk' cap cg (Nat.pair n.unpair.1 (Nat.pair yi acci)) with
                            | mk oa' f' =>
                              rw [hg] at hl; cases oa' with
                              | none => simp at hl
                              | some acc' => exact ih f' (yi + 1) acc' (ihg fk' cap _ acc' (by rw [hg])) hl
                          · simp [h2, h3] at hl
                        · simp [h2] at hl
                    · simp only [h1, ↓reduceIte, Option.some.injEq] at hl; omega
                exact hloop f2 f2 0 acc0 hacc0 h
      · simp [beval, hn] at h
  | rfind' cf _ =>
    intro fuel cap n y h; cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      by_cases hn : n < cap
      · simp only [beval, hn, ↓reduceIte] at h
        cases hs : bsqrt f n with
        | mk os f1 =>
          rw [hs] at h; cases os with
          | none => simp at h
          | some s =>
            dsimp only at h
            have hloop : ∀ s fk mi,
                (bevalRfindLoop (fun fk cp v => beval fk cp cf v) cap n.unpair.1 s fk mi).1 = some y →
                y < cap := by
              intro s; induction s with
              | zero => intro _ _ hl; simp [bevalRfindLoop] at hl
              | succ s ih =>
                intro fk mi hl
                unfold bevalRfindLoop at hl
                cases fk with
                | zero => simp at hl
                | succ fk' =>
                  dsimp only at hl
                  by_cases hm : mi < cap
                  · by_cases hp : Nat.pair n.unpair.1 mi < cap
                    · simp only [hm, hp, ↓reduceIte] at hl
                      cases hf : beval fk' cap cf (Nat.pair n.unpair.1 mi) with
                      | mk ox f' =>
                        rw [hf] at hl; cases ox with
                        | none => simp at hl
                        | some x =>
                          dsimp only at hl
                          by_cases hx : x = 0
                          · simp only [hx, ↓reduceIte, Option.some.injEq] at hl; omega
                          · simp only [hx, ↓reduceIte] at hl; exact ih f' (mi + 1) hl
                    · simp [hm, hp] at hl
                  · simp [hm] at hl
            exact hloop f1 f1 n.unpair.2 h
      · simp [beval, hn] at h

theorem bevalPrecLoop_mono {cg : Code}
    (ihg : ∀ {f f' c c' v y r : ℕ}, beval f c cg v = (some y, r) → f ≤ f' → c ≤ c' →
      beval f' c' cg v = (some y, r + (f' - f)))
    {cap cap' a m s f f' y acc res r : ℕ}
    (hs : f ≤ s) (hf : f ≤ f') (hc : cap ≤ cap')
    (hl : bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap a m s f y acc = (some res, r)) :
    bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap' a m f' f' y acc = (some res, r + (f' - f)) := by
  induction s generalizing f f' y acc with
  | zero =>
    have hf0 : f = 0 := by omega
    subst hf0
    unfold bevalPrecLoop at hl; split_ifs at hl with hlt
    · exact absurd (congrArg Prod.fst hl) (by simp)
    · simp only [Prod.mk.injEq, Option.some.injEq] at hl
      rcases hl with ⟨rfl, rfl⟩
      cases f' <;> unfold bevalPrecLoop <;> simp [hlt]
  | succ s ih =>
    unfold bevalPrecLoop at hl; split_ifs at hl with hlt
    · cases f with
      | zero => exact absurd (congrArg Prod.fst hl) (by simp)
      | succ fk =>
        cases f' with
        | zero => omega
        | succ fk' =>
          dsimp only at hl; split_ifs at hl with hp1 hp2
          · cases hg : beval fk cap cg (Nat.pair a (Nat.pair y acc)) with
            | mk oa' f_n =>
              rw [hg] at hl; cases oa' with
              | none => exact absurd (congrArg Prod.fst hl) (by simp)
              | some acc' =>
                have hf_n : f_n ≤ fk := by
                  have := beval_fuel_le cg fk cap (Nat.pair a (Nat.pair y acc)); rw [hg] at this; exact this
                have hg' := ihg hg (by omega : fk ≤ fk') hc
                have hrec := ih (by omega : f_n ≤ s) (by omega : f_n ≤ f_n + (fk' - fk)) hl
                have hstep := bevalPrecLoop_steps_indep (fun fk cp v => beval fk cp cg v)
                  (beval_fuel_le cg) cap' a m fk' (f_n + (fk' - fk)) (f_n + (fk' - fk)) (y + 1) acc'
                  (by omega) le_rfl
                unfold bevalPrecLoop
                simp only [hlt, show Nat.pair y acc < cap' by omega,
                  show Nat.pair a (Nat.pair y acc) < cap' by omega, ↓reduceIte, hg', hstep, hrec,
                  Prod.mk.injEq, true_and]
                omega
          · exact absurd (congrArg Prod.fst hl) (by simp)
          · exact absurd (congrArg Prod.fst hl) (by simp)
    · simp only [Prod.mk.injEq, Option.some.injEq] at hl
      rcases hl with ⟨rfl, rfl⟩
      cases f' <;> unfold bevalPrecLoop <;> simp [hlt] <;> omega

theorem bevalRfindLoop_mono {cf : Code}
    (ihf : ∀ {f f' c c' v y r : ℕ}, beval f c cf v = (some y, r) → f ≤ f' → c ≤ c' →
      beval f' c' cf v = (some y, r + (f' - f)))
    {cap cap' a s f f' m res r : ℕ}
    (hs : f ≤ s) (hf : f ≤ f') (hc : cap ≤ cap')
    (hl : bevalRfindLoop (fun fk cp v => beval fk cp cf v) cap a s f m = (some res, r)) :
    bevalRfindLoop (fun fk cp v => beval fk cp cf v) cap' a f' f' m = (some res, r + (f' - f)) := by
  induction s generalizing f f' m with
  | zero => exact absurd (congrArg Prod.fst hl) (by simp [bevalRfindLoop])
  | succ s ih =>
    unfold bevalRfindLoop at hl
    cases f with
    | zero => exact absurd (congrArg Prod.fst hl) (by simp)
    | succ fk =>
      cases f' with
      | zero => omega
      | succ fk' =>
        dsimp only at hl; split_ifs at hl with hm hp
        · cases h1 : beval fk cap cf (Nat.pair a m) with
          | mk ox f_n =>
            rw [h1] at hl; cases ox with
            | none => exact absurd (congrArg Prod.fst hl) (by simp)
            | some x =>
              have hf_n : f_n ≤ fk := by
                have := beval_fuel_le cf fk cap (Nat.pair a m); rw [h1] at this; exact this
              have h1' := ihf h1 (by omega : fk ≤ fk') hc
              dsimp only at hl; split_ifs at hl with hx
              · simp only [Prod.mk.injEq, Option.some.injEq] at hl
                rcases hl with ⟨rfl, rfl⟩
                unfold bevalRfindLoop
                simp only [show m < cap' by omega, show Nat.pair a m < cap' by omega, ↓reduceIte,
                  h1', hx, Prod.mk.injEq, true_and]
                omega
              · have hrec := ih (by omega : f_n ≤ s) (by omega : f_n ≤ f_n + (fk' - fk)) hl
                have hstep := bevalRfindLoop_steps_indep (fun fk cp v => beval fk cp cf v)
                  (beval_fuel_le cf) cap' a fk' (f_n + (fk' - fk)) (f_n + (fk' - fk)) (m + 1)
                  (by omega) le_rfl
                unfold bevalRfindLoop
                simp only [show m < cap' by omega, show Nat.pair a m < cap' by omega, ↓reduceIte,
                  h1', hx, hstep, hrec, Prod.mk.injEq, true_and]
                omega
        · exact absurd (congrArg Prod.fst hl) (by simp)
        · exact absurd (congrArg Prod.fst hl) (by simp)

theorem beval_mono (c : Code) :
    ∀ {fuel fuel' cap cap' n y r : ℕ},
      beval fuel cap c n = (some y, r) → fuel ≤ fuel' → cap ≤ cap' →
      beval fuel' cap' c n = (some y, r + (fuel' - fuel)) := by
  induction c with
  | zero =>
    intro fuel fuel' cap cap' n y r h hf hc
    cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      cases fuel' with
      | zero => omega
      | succ f' =>
        simp only [beval] at h ⊢; split_ifs at h with hn
        · simp only [Prod.mk.injEq, Option.some.injEq] at h; rcases h with ⟨rfl, rfl⟩
          simp only [show n < cap' by omega, ↓reduceIte, Prod.mk.injEq, true_and]; omega
        · exact absurd (congrArg Prod.fst h) (by simp)
  | succ =>
    intro fuel fuel' cap cap' n y r h hf hc
    cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      cases fuel' with
      | zero => omega
      | succ f' =>
        simp only [beval] at h ⊢; split_ifs at h with hn hn1
        · simp only [Prod.mk.injEq, Option.some.injEq] at h; rcases h with ⟨rfl, rfl⟩
          simp only [show n < cap' by omega, show n + 1 < cap' by omega, ↓reduceIte,
            Prod.mk.injEq, true_and]; omega
        · exact absurd (congrArg Prod.fst h) (by simp)
        · exact absurd (congrArg Prod.fst h) (by simp)
  | left =>
    intro fuel fuel' cap cap' n y r h hf hc
    cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      cases fuel' with
      | zero => omega
      | succ f' =>
        simp only [beval] at h ⊢; split_ifs at h with hn
        · cases hs : bsqrt f n with
          | mk o f1 =>
            rw [hs] at h; cases o with
            | none => exact absurd (congrArg Prod.fst h) (by simp)
            | some s =>
              simp only [Prod.mk.injEq, Option.some.injEq] at h; rcases h with ⟨rfl, rfl⟩
              have hs' := bsqrt_mono hs (by omega : f ≤ f')
              simp only [show n < cap' by omega, ↓reduceIte, hs', Prod.mk.injEq, true_and]; omega
        · exact absurd (congrArg Prod.fst h) (by simp)
  | right =>
    intro fuel fuel' cap cap' n y r h hf hc
    cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      cases fuel' with
      | zero => omega
      | succ f' =>
        simp only [beval] at h ⊢; split_ifs at h with hn
        · cases hs : bsqrt f n with
          | mk o f1 =>
            rw [hs] at h; cases o with
            | none => exact absurd (congrArg Prod.fst h) (by simp)
            | some s =>
              simp only [Prod.mk.injEq, Option.some.injEq] at h; rcases h with ⟨rfl, rfl⟩
              have hs' := bsqrt_mono hs (by omega : f ≤ f')
              simp only [show n < cap' by omega, ↓reduceIte, hs', Prod.mk.injEq, true_and]; omega
        · exact absurd (congrArg Prod.fst h) (by simp)
  | pair cf cg ihf ihg =>
    intro fuel fuel' cap cap' n y r h hf hc
    cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      cases fuel' with
      | zero => omega
      | succ f' =>
        simp only [beval] at h ⊢; split_ifs at h with hn
        · cases h1 : beval f cap cf n with
          | mk ox f1 =>
            rw [h1] at h; cases ox with
            | none => exact absurd (congrArg Prod.fst h) (by simp)
            | some x =>
              dsimp only at h
              cases h2 : beval f1 cap cg n with
              | mk oy f2 =>
                rw [h2] at h; cases oy with
                | none => exact absurd (congrArg Prod.fst h) (by simp)
                | some y' =>
                  dsimp only at h; split_ifs at h with hz
                  · simp only [Prod.mk.injEq, Option.some.injEq] at h; rcases h with ⟨rfl, rfl⟩
                    have h1' := ihf h1 (by omega : f ≤ f') hc
                    have h2' := ihg h2 (by omega : f1 ≤ f1 + (f' - f)) hc
                    have heq : f1 + (f' - f) - f1 = f' - f := by omega
                    rw [heq] at h2'
                    simp only [show n < cap' by omega, ↓reduceIte, h1', h2',
                      show Nat.pair x y' < cap' by omega, Prod.mk.injEq, true_and]; omega
                  · exact absurd (congrArg Prod.fst h) (by simp)
        · exact absurd (congrArg Prod.fst h) (by simp)
  | comp cf cg ihf ihg =>
    intro fuel fuel' cap cap' n y r h hf hc
    cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      cases fuel' with
      | zero => omega
      | succ f' =>
        simp only [beval] at h ⊢; split_ifs at h with hn
        · cases h1 : beval f cap cg n with
          | mk ox f1 =>
            rw [h1] at h; cases ox with
            | none => exact absurd (congrArg Prod.fst h) (by simp)
            | some x =>
              have h1' := ihg h1 (by omega : f ≤ f') hc
              have h2' := ihf h (by omega : f1 ≤ f1 + (f' - f)) hc
              have heq : f1 + (f' - f) - f1 = f' - f := by omega
              rw [heq] at h2'
              simp only [show n < cap' by omega, ↓reduceIte, h1', h2', Prod.mk.injEq, true_and]; omega
        · exact absurd (congrArg Prod.fst h) (by simp)
  | prec cf cg ihf ihg =>
    intro fuel fuel' cap cap' n y r h hf hc
    cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      cases fuel' with
      | zero => omega
      | succ f' =>
        simp only [beval] at h ⊢; split_ifs at h with hn
        · cases hs : bsqrt f n with
          | mk os f1 =>
            rw [hs] at h; cases os with
            | none => exact absurd (congrArg Prod.fst h) (by simp)
            | some s =>
              dsimp only at h
              cases h1 : beval f1 cap cf n.unpair.1 with
              | mk oa f2 =>
                rw [h1] at h; cases oa with
                | none => exact absurd (congrArg Prod.fst h) (by simp)
                | some acc0 =>
                  have hs' := bsqrt_mono hs (by omega : f ≤ f')
                  have h1' := ihf h1 (by omega : f1 ≤ f1 + (f' - f)) hc
                  have heq : f1 + (f' - f) - f1 = f' - f := by omega
                  rw [heq] at h1'
                  have hl' := bevalPrecLoop_mono (fun h' => ihg h') le_rfl (by omega : f2 ≤ f2 + (f' - f)) hc h
                  have heq2 : f2 + (f' - f) - f2 = f' - f := by omega
                  rw [heq2] at hl'
                  simp only [show n < cap' by omega, ↓reduceIte, hs', h1', hl',
                    Prod.mk.injEq, true_and]; omega
        · exact absurd (congrArg Prod.fst h) (by simp)
  | rfind' cf ihf =>
    intro fuel fuel' cap cap' n y r h hf hc
    cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      cases fuel' with
      | zero => omega
      | succ f' =>
        simp only [beval] at h ⊢; split_ifs at h with hn
        · cases hs : bsqrt f n with
          | mk os f1 =>
            rw [hs] at h; cases os with
            | none => exact absurd (congrArg Prod.fst h) (by simp)
            | some s =>
              dsimp only at h
              have hs' := bsqrt_mono hs (by omega : f ≤ f')
              have hl' := bevalRfindLoop_mono (fun h' => ihf h') le_rfl (by omega : f1 ≤ f1 + (f' - f)) hc h
              have heq2 : f1 + (f' - f) - f1 = f' - f := by omega
              rw [heq2] at hl'
              simp only [show n < cap' by omega, ↓reduceIte, hs', hl',
                Prod.mk.injEq, true_and]; omega
        · exact absurd (congrArg Prod.fst h) (by simp)

/-! ## Section 3: Soundness and completeness of `beval` -/

theorem beval_sound (c : Code) :
    ∀ fuel cap n y, (beval fuel cap c n).1 = some y → y ∈ c.eval n := by
  induction c with
  | zero =>
    intro fuel cap n y h; cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      by_cases hn : n < cap
      · simp only [beval, hn, ↓reduceIte, Option.some.injEq] at h; subst h
        simp only [Code.eval]; exact Part.mem_some 0
      · simp [beval, hn] at h
  | succ =>
    intro fuel cap n y h; cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      by_cases hn : n < cap
      · by_cases h1 : n + 1 < cap
        · simp only [beval, hn, h1, ↓reduceIte, Option.some.injEq] at h; subst h
          simp only [Code.eval]; exact Part.mem_some (n + 1)
        · simp [beval, hn, h1] at h
      · simp [beval, hn] at h
  | left =>
    intro fuel cap n y h; cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      by_cases hn : n < cap
      · simp only [beval, hn, ↓reduceIte] at h
        cases hs : bsqrt f n with
        | mk o f1 => rw [hs] at h; cases o <;> simp at h; subst h; simp only [Code.eval]; exact Part.mem_some _
      · simp [beval, hn] at h
  | right =>
    intro fuel cap n y h; cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      by_cases hn : n < cap
      · simp only [beval, hn, ↓reduceIte] at h
        cases hs : bsqrt f n with
        | mk o f1 => rw [hs] at h; cases o <;> simp at h; subst h; simp only [Code.eval]; exact Part.mem_some _
      · simp [beval, hn] at h
  | pair cf cg ihf ihg =>
    intro fuel cap n y h; cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      by_cases hn : n < cap
      · simp only [beval, hn, ↓reduceIte] at h
        cases hf : beval f cap cf n with
        | mk ox f1 =>
          rw [hf] at h; cases ox with
          | none => simp at h
          | some x =>
            dsimp only at h
            cases hg : beval f1 cap cg n with
            | mk oy f2 =>
              rw [hg] at h; cases oy with
              | none => simp at h
              | some y' =>
                dsimp only at h
                by_cases hz : Nat.pair x y' < cap
                · simp only [hz, ↓reduceIte, Option.some.injEq] at h; subst h
                  change Nat.pair x y' ∈ Part.bind (Part.map Nat.pair (cf.eval n)) (fun f => Part.map f (cg.eval n))
                  rw [Part.mem_bind_iff]
                  refine ⟨Nat.pair x, ?_, ?_⟩
                  · rw [Part.mem_map_iff]; exact ⟨x, ihf f cap n x (by rw [hf]), rfl⟩
                  · rw [Part.mem_map_iff]; exact ⟨y', ihg f1 cap n y' (by rw [hg]), rfl⟩
                · simp [hz] at h
      · simp [beval, hn] at h
  | comp cf cg ihf ihg =>
    intro fuel cap n y h; cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      by_cases hn : n < cap
      · simp only [beval, hn, ↓reduceIte] at h
        cases hg : beval f cap cg n with
        | mk ox f1 =>
          rw [hg] at h; cases ox with
          | none => simp at h
          | some x =>
            rw [Code.eval]; dsimp only
            rw [show y ∈ (cg.eval n >>= cf.eval) ↔ ∃ a ∈ cg.eval n, y ∈ cf.eval a from Part.mem_bind_iff]
            exact ⟨x, ihg f cap n x (by rw [hg]), ihf f1 cap x y h⟩
      · simp [beval, hn] at h
  | prec cf cg ihf ihg =>
    intro fuel cap n y h; cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      by_cases hn : n < cap
      · simp only [beval, hn, ↓reduceIte] at h
        cases hs : bsqrt f n with
        | mk os f1 =>
          rw [hs] at h; cases os with
          | none => simp at h
          | some s =>
            dsimp only at h
            cases hf : beval f1 cap cf n.unpair.1 with
            | mk oa f2 =>
              rw [hf] at h; cases oa with
              | none => simp at h
              | some acc0 =>
                have h0 : acc0 ∈ (Code.prec cf cg).eval (Nat.pair n.unpair.1 0) := by
                  rw [Code.eval_prec_zero]; exact ihf f1 cap n.unpair.1 acc0 (by rw [hf])
                have hloop : ∀ s fk yi acci, yi ≤ n.unpair.2 →
                    acci ∈ (Code.prec cf cg).eval (Nat.pair n.unpair.1 yi) →
                    (bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap n.unpair.1 n.unpair.2 s fk yi acci).1 = some y →
                    y ∈ (Code.prec cf cg).eval (Nat.pair n.unpair.1 n.unpair.2) := by
                  intro s; induction s with
                  | zero =>
                    intro fk yi acci hle hacc hl
                    unfold bevalPrecLoop at hl
                    by_cases hlt : yi < n.unpair.2
                    · simp [hlt] at hl
                    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hl
                      have hyi : yi = n.unpair.2 := by omega
                      rwa [← hl, ← hyi]
                  | succ s ih =>
                    intro fk yi acci hle hacc hl
                    unfold bevalPrecLoop at hl
                    by_cases hlt : yi < n.unpair.2
                    · simp only [hlt, ↓reduceIte] at hl
                      cases fk with
                      | zero => simp at hl
                      | succ fk' =>
                        dsimp only at hl
                        by_cases hp1 : Nat.pair yi acci < cap
                        · by_cases hp2 : Nat.pair n.unpair.1 (Nat.pair yi acci) < cap
                          · simp only [hp1, hp2, ↓reduceIte] at hl
                            cases hg : beval fk' cap cg (Nat.pair n.unpair.1 (Nat.pair yi acci)) with
                            | mk oa' f' =>
                              rw [hg] at hl; cases oa' with
                              | none => simp at hl
                              | some acc' =>
                                have hstep : acc' ∈ (Code.prec cf cg).eval (Nat.pair n.unpair.1 (yi + 1)) := by
                                  rw [Code.eval_prec_succ]
                                  change acc' ∈ Part.bind ((Code.prec cf cg).eval (Nat.pair n.unpair.1 yi))
                                    (fun ih => cg.eval (Nat.pair n.unpair.1 (Nat.pair yi ih)))
                                  rw [Part.mem_bind_iff]
                                  exact ⟨acci, hacc, ihg fk' cap _ acc' (by rw [hg])⟩
                                exact ih f' (yi + 1) acc' (by omega) hstep hl
                          · simp [hp1, hp2] at hl
                        · simp [hp1] at hl
                    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hl
                      have hyi : yi = n.unpair.2 := by omega
                      rwa [← hl, ← hyi]
                have hfin := hloop f2 f2 0 acc0 (Nat.zero_le _) h0 h
                rwa [Nat.pair_unpair] at hfin
      · simp [beval, hn] at h
  | rfind' cf ihf =>
    intro fuel cap n y h; cases fuel with
    | zero => simp [beval] at h
    | succ f =>
      by_cases hn : n < cap
      · simp only [beval, hn, ↓reduceIte] at h
        cases hs : bsqrt f n with
        | mk os f1 =>
          rw [hs] at h; cases os with
          | none => simp at h
          | some s =>
            dsimp only at h
            have hloop : ∀ s fk mi,
                (bevalRfindLoop (fun fk cp v => beval fk cp cf v) cap n.unpair.1 s fk mi).1 = some y →
                mi ≤ y ∧ (0 ∈ cf.eval (Nat.pair n.unpair.1 y)) ∧
                  ∀ k, mi ≤ k → k < y → ∃ x, x ∈ cf.eval (Nat.pair n.unpair.1 k) ∧ x ≠ 0 := by
              intro s; induction s with
              | zero => intro _ _ hl; simp [bevalRfindLoop] at hl
              | succ s ih =>
                intro fk mi hl
                unfold bevalRfindLoop at hl
                cases fk with
                | zero => simp at hl
                | succ fk' =>
                  dsimp only at hl
                  by_cases hm : mi < cap
                  · by_cases hp : Nat.pair n.unpair.1 mi < cap
                    · simp only [hm, hp, ↓reduceIte] at hl
                      cases h1 : beval fk' cap cf (Nat.pair n.unpair.1 mi) with
                      | mk ox f' =>
                        rw [h1] at hl; cases ox with
                        | none => simp at hl
                        | some x =>
                          dsimp only at hl
                          by_cases hx : x = 0
                          · simp only [hx, ↓reduceIte, Option.some.injEq] at hl; subst hl hx
                            exact ⟨le_rfl, ihf fk' cap _ 0 (by rw [h1]), fun k hk1 hk2 => by omega⟩
                          · simp only [hx, ↓reduceIte] at hl
                            obtain ⟨hle, h0, hall⟩ := ih f' (mi + 1) hl
                            refine ⟨by omega, h0, fun k hk1 hk2 => ?_⟩
                            by_cases hkm : k = mi
                            · subst hkm; exact ⟨x, ihf fk' cap _ x (by rw [h1]), hx⟩
                            · exact hall k (by omega) hk2
                    · simp [hm, hp] at hl
                  · simp [hm] at hl
            obtain ⟨hle, h0, hall⟩ := hloop f1 f1 n.unpair.2 h
            rw [← Nat.pair_unpair n, Code.eval, Nat.unpaired, Nat.unpair_pair]
            rw [Part.mem_map_iff]
            refine ⟨y - n.unpair.2, ?_, by omega⟩
            rw [show y - n.unpair.2 ∈ Nat.rfind (fun k => (fun m => decide (m = 0)) <$> cf.eval (Nat.pair n.unpair.1 (k + n.unpair.2))) ↔
                (true ∈ ((fun m => decide (m = 0)) <$> cf.eval (Nat.pair n.unpair.1 (y - n.unpair.2 + n.unpair.2)))) ∧
                ∀ j < y - n.unpair.2, false ∈ ((fun m => decide (m = 0)) <$> cf.eval (Nat.pair n.unpair.1 (j + n.unpair.2))) from
              Nat.mem_rfind]
            refine ⟨?_, ?_⟩
            · rw [show true ∈ ((fun m => decide (m = 0)) <$> cf.eval (Nat.pair n.unpair.1 (y - n.unpair.2 + n.unpair.2))) ↔
                  ∃ x ∈ cf.eval (Nat.pair n.unpair.1 (y - n.unpair.2 + n.unpair.2)), decide (x = 0) = true from
                Part.mem_map_iff _]
              exact ⟨0, by rwa [show y - n.unpair.2 + n.unpair.2 = y by omega], by simp⟩
            · intro j hj
              obtain ⟨x, hx, hxne⟩ := hall (j + n.unpair.2) (by omega) (by omega)
              rw [show false ∈ ((fun m => decide (m = 0)) <$> cf.eval (Nat.pair n.unpair.1 (j + n.unpair.2))) ↔
                  ∃ x ∈ cf.eval (Nat.pair n.unpair.1 (j + n.unpair.2)), decide (x = 0) = false from
                Part.mem_map_iff _]
              exact ⟨x, hx, by simp [hxne]⟩
      · simp [beval, hn] at h

private lemma bevalPrecLoop_append {cg : Code} {cap a m f2 acc_m acc' r2 : ℕ}
    (hp1 : Nat.pair m acc_m < cap) (hp2 : Nat.pair a (Nat.pair m acc_m) < cap)
    (hg : beval f2 cap cg (Nat.pair a (Nat.pair m acc_m)) = (some acc', r2)) :
    ∀ s f1 y acc r1, y ≤ m → f1 ≤ s →
      bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap a m s f1 y acc = (some acc_m, r1) →
      bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap a (m + 1) (f1 + f2 + 1) (f1 + f2 + 1) y acc =
        (some acc', r1 + r2) := by
  intro s; induction s with
  | zero =>
    intro f1 y acc r1 hle hf0 hl
    have hf0' : f1 = 0 := by omega
    subst hf0'
    unfold bevalPrecLoop at hl; split_ifs at hl with hlt
    · exact absurd (congrArg Prod.fst hl) (by simp)
    · simp only [Prod.mk.injEq, Option.some.injEq] at hl; rcases hl with ⟨rfl, rfl⟩
      have hym : y = m := by omega
      subst hym
      have hg' : beval (0 + f2) cap cg (Nat.pair a (Nat.pair y acc)) = (some acc', r2) := by simpa using hg
      have h0 : bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap a (y + 1) (0 + f2 + 1) (0 + f2 + 1) y acc =
          bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap a (y + 1) (0 + f2) r2 (y + 1) acc' := by
        conv_lhs => unfold bevalPrecLoop
        dsimp only
        simp only [show y < y + 1 by omega, hp1, hp2, ↓reduceIte, hg']
      rw [h0]
      cases hzf : 0 + f2 with
      | zero => unfold bevalPrecLoop; simp
      | succ k => unfold bevalPrecLoop; simp
  | succ s ih =>
    intro f1 y acc r1 hle hfs hl
    by_cases hym : y = m
    · subst hym
      unfold bevalPrecLoop at hl
      simp only [lt_irrefl, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at hl
      rcases hl with ⟨rfl, rfl⟩
      have hg' := beval_mono cg hg (by omega : f2 ≤ f1 + f2) le_rfl
      have hr2_eq : r2 + (f1 + f2 - f2) = f1 + r2 := by omega
      rw [hr2_eq] at hg'
      have h0 : bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap a (y + 1) (f1 + f2 + 1) (f1 + f2 + 1) y acc =
          bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap a (y + 1) (f1 + f2) (f1 + r2) (y + 1) acc' := by
        conv_lhs => unfold bevalPrecLoop
        dsimp only
        simp only [show y < y + 1 by omega, hp1, hp2, ↓reduceIte, hg']
      rw [h0]
      cases f1 + f2 <;> unfold bevalPrecLoop <;> simp
    · have hylt : y < m := by omega
      unfold bevalPrecLoop at hl
      simp only [hylt, ↓reduceIte] at hl
      cases f1 with
      | zero => exact absurd (congrArg Prod.fst hl) (by simp)
      | succ fk =>
        dsimp only at hl; split_ifs at hl with hq1 hq2
        · cases hstep : beval fk cap cg (Nat.pair a (Nat.pair y acc)) with
          | mk oa' f_n =>
            rw [hstep] at hl; cases oa' with
            | none => exact absurd (congrArg Prod.fst hl) (by simp)
            | some acc1 =>
              have hfn : f_n ≤ fk := by
                have := beval_fuel_le cg fk cap (Nat.pair a (Nat.pair y acc)); rw [hstep] at this; exact this
              have hstep' := beval_mono cg hstep (by omega : fk ≤ fk + f2 + 1) le_rfl
              have hfn_eq : f_n + (fk + f2 + 1 - fk) = f_n + f2 + 1 := by omega
              rw [hfn_eq] at hstep'
              have hrec := ih f_n (y + 1) acc1 r1 (by omega) (by omega) hl
              have hind := bevalPrecLoop_steps_indep (fun fk cp v => beval fk cp cg v) (beval_fuel_le cg)
                cap a (m + 1) (fk + f2 + 1) (f_n + f2 + 1) (f_n + f2 + 1) (y + 1) acc1
                (by omega) le_rfl
              have hgoal : bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap a (m + 1)
                  (fk + 1 + f2 + 1) (fk + 1 + f2 + 1) y acc =
                  bevalPrecLoop (fun fk cp v => beval fk cp cg v) cap a (m + 1)
                  (fk + f2 + 1) (f_n + f2 + 1) (y + 1) acc1 := by
                have hadd : fk + 1 + f2 + 1 = (fk + f2 + 1) + 1 := by omega
                rw [hadd]
                conv_lhs => unfold bevalPrecLoop
                dsimp only
                simp only [show y < m + 1 by omega, hq1, hq2, ↓reduceIte, hstep']
              rw [hgoal, hind, hrec]
        · exact absurd (congrArg Prod.fst hl) (by simp)
        · exact absurd (congrArg Prod.fst hl) (by simp)

theorem beval_complete (c : Code) :
    ∀ {n y : ℕ}, y ∈ c.eval n → ∃ F : ℕ, ∀ fuel ≥ F, ∀ cap ≥ F, (beval fuel cap c n).1 = some y := by
  suffices h : ∀ c n y, y ∈ c.eval n → ∃ F : ℕ, (beval F F c n).1 = some y by
    intro n y hy
    obtain ⟨F, hF⟩ := h c n y hy
    refine ⟨F, fun fuel hf cap hc => ?_⟩
    cases h1 : beval F F c n with
    | mk o r => rw [h1] at hF; dsimp only at hF; subst hF; rw [beval_mono c h1 hf hc]
  intro c; induction c with
  | zero =>
    intro n y hy
    have hy0 : y = 0 := by
      change y ∈ Part.some 0 at hy; rw [Part.mem_some_iff] at hy; exact hy
    subst hy0
    exact ⟨n + 2, by simp only [beval]; simp [show n < n + 2 by omega]⟩
  | succ =>
    intro n y hy
    have hys : y = n + 1 := by
      change y ∈ Part.some (n + 1) at hy; rw [Part.mem_some_iff] at hy; exact hy
    subst hys
    exact ⟨n + 2, by simp only [beval]; simp [show n < n + 2 by omega, show n + 1 < n + 2 by omega]⟩
  | left =>
    intro n y hy
    have hyl : y = n.unpair.1 := by
      change y ∈ Part.some n.unpair.1 at hy; rw [Part.mem_some_iff] at hy; exact hy
    subst hyl
    exact ⟨n + 3, by simp only [beval, bsqrt]; simp [show n < n + 3 by omega,
      show Nat.sqrt n < n + 2 by have := Nat.sqrt_le_self n; omega]⟩
  | right =>
    intro n y hy
    have hyr : y = n.unpair.2 := by
      change y ∈ Part.some n.unpair.2 at hy; rw [Part.mem_some_iff] at hy; exact hy
    subst hyr
    exact ⟨n + 3, by simp only [beval, bsqrt]; simp [show n < n + 3 by omega,
      show Nat.sqrt n < n + 2 by have := Nat.sqrt_le_self n; omega]⟩
  | pair cf cg ihf ihg =>
    intro n y hy
    change y ∈ Part.bind (Part.map Nat.pair (cf.eval n)) (fun f => Part.map f (cg.eval n)) at hy
    rw [Part.mem_bind_iff] at hy
    obtain ⟨f0, hf0, hy'⟩ := hy
    rw [Part.mem_map_iff] at hf0 hy'
    obtain ⟨x, hx, rfl⟩ := hf0
    obtain ⟨y', hy', rfl⟩ := hy'
    obtain ⟨F1, hF1⟩ := ihf n x hx
    obtain ⟨F2, hF2⟩ := ihg n y' hy'
    set F := max (F1 + F2 + 2) (max (n + 2) (Nat.pair x y' + 2))
    refine ⟨F + 1, ?_⟩
    cases h1 : beval F1 F1 cf n with
    | mk ox r1 =>
      rw [h1] at hF1; dsimp only at hF1; subst hF1
      have h1' := beval_mono cf h1 (by omega : F1 ≤ F) (by omega : F1 ≤ F + 1)
      cases h2 : beval F2 F2 cg n with
      | mk oy r2 =>
        rw [h2] at hF2; dsimp only at hF2; subst hF2
        have h2' := beval_mono cg h2 (by omega : F2 ≤ r1 + (F - F1)) (by omega : F2 ≤ F + 1)
        simp only [beval]
        simp [show n < F + 1 by omega, h1', h2', show Nat.pair x y' < F + 1 by omega]
  | comp cf cg ihf ihg =>
    intro n y hy
    rw [show y ∈ (Code.comp cf cg).eval n ↔ ∃ x ∈ cg.eval n, y ∈ cf.eval x from Part.mem_bind_iff] at hy
    rcases hy with ⟨x, hx, hy⟩
    obtain ⟨F1, hF1⟩ := ihg n x hx
    obtain ⟨F2, hF2⟩ := ihf x y hy
    set F := max (F1 + F2 + 2) (n + 2)
    refine ⟨F + 1, ?_⟩
    cases h1 : beval F1 F1 cg n with
    | mk ox r1 =>
      rw [h1] at hF1; dsimp only at hF1; subst hF1
      have h1' := beval_mono cg h1 (by omega : F1 ≤ F) (by omega : F1 ≤ F + 1)
      cases h2 : beval F2 F2 cf x with
      | mk oy r2 =>
        rw [h2] at hF2; dsimp only at hF2; subst hF2
        have h2' := beval_mono cf h2 (by omega : F2 ≤ r1 + (F - F1)) (by omega : F2 ≤ F + 1)
        simp only [beval]
        simp [show n < F + 1 by omega, h1', h2']
  | prec cf cg ihf ihg =>
    intro n y hy
    have hprec : ∀ (a m z : ℕ), z ∈ (Code.prec cf cg).eval (Nat.pair a m) →
        ∃ (F : ℕ) (acc0 : ℕ), (beval F F cf a).1 = some acc0 ∧
          (bevalPrecLoop (fun fk cp v => beval fk cp cg v) F a m F F 0 acc0).1 = some z := by
      intro a m; induction m with
      | zero =>
        intro z hz
        rw [Code.eval_prec_zero] at hz
        obtain ⟨F, hF⟩ := ihf a z hz
        refine ⟨F, z, hF, ?_⟩
        cases F <;> unfold bevalPrecLoop <;> simp
      | succ m ihm =>
        intro z hz
        rw [Code.eval_prec_succ] at hz
        change z ∈ Part.bind ((Code.prec cf cg).eval (Nat.pair a m))
          (fun ih => cg.eval (Nat.pair a (Nat.pair m ih))) at hz
        rw [Part.mem_bind_iff] at hz
        rcases hz with ⟨prev, hprev, hstep⟩
        obtain ⟨F1, acc0, hacc0, hloop⟩ := ihm prev hprev
        obtain ⟨F2, hF2⟩ := ihg (Nat.pair a (Nat.pair m prev)) z hstep
        set C := max (max F1 F2) (max (Nat.pair m prev + 1) (Nat.pair a (Nat.pair m prev) + 1))
        set F := C + C + 1
        refine ⟨F, acc0, ?_, ?_⟩
        · cases h0 : beval F1 F1 cf a with
          | mk oa r0 =>
            rw [h0] at hacc0; dsimp only at hacc0; subst hacc0
            rw [beval_mono cf h0 (by omega : F1 ≤ F) (by omega : F1 ≤ F)]
        · cases hl1 : bevalPrecLoop (fun fk cp v => beval fk cp cg v) F1 a m F1 F1 0 acc0 with
          | mk o1 r1 =>
            rw [hl1] at hloop; dsimp only at hloop; subst hloop
            have hl1' := bevalPrecLoop_mono (fun h' => beval_mono cg h') le_rfl (by omega : F1 ≤ C) (by omega : F1 ≤ F) hl1
            cases hg2 : beval F2 F2 cg (Nat.pair a (Nat.pair m prev)) with
            | mk o2 r2 =>
              rw [hg2] at hF2; dsimp only at hF2; subst hF2
              have hg2' := beval_mono cg hg2 (by omega : F2 ≤ C) (by omega : F2 ≤ F)
              have happ := bevalPrecLoop_append (by omega : Nat.pair m prev < F)
                (by omega : Nat.pair a (Nat.pair m prev) < F) hg2' C C 0 acc0 _ (Nat.zero_le m) le_rfl hl1'
              rw [happ]
    rw [← Nat.pair_unpair n] at hy
    obtain ⟨F0, acc0, hacc0, hloop⟩ := hprec n.unpair.1 n.unpair.2 y hy
    set F := max (F0 + F0 + n + 4) (n + 4)
    refine ⟨F + 1, ?_⟩
    have hsq : Nat.sqrt n < F := by have := Nat.sqrt_le_self n; omega
    have hrem : F0 ≤ F - (Nat.sqrt n + 1) := by have := Nat.sqrt_le_self n; omega
    cases h1 : beval F0 F0 cf n.unpair.1 with
    | mk oa r1 =>
      rw [h1] at hacc0; dsimp only at hacc0; subst hacc0
      have h1' := beval_mono cf h1 hrem (by omega : F0 ≤ F + 1)
      cases hl : bevalPrecLoop (fun fk cp v => beval fk cp cg v) F0 n.unpair.1 n.unpair.2 F0 F0 0 acc0 with
      | mk oy r2 =>
        rw [hl] at hloop; dsimp only at hloop; subst hloop
        have hrem2 : F0 ≤ r1 + (F - (Nat.sqrt n + 1) - F0) := by have := Nat.sqrt_le_self n; omega
        have hl' := bevalPrecLoop_mono (fun h' => beval_mono cg h') le_rfl hrem2 (by omega : F0 ≤ F + 1) hl
        simp only [beval, bsqrt]
        simp only [show n < F + 1 by omega, hsq, ↓reduceIte, h1', hl']
  | rfind' cf ihf =>
    intro n y hy
    rw [← Nat.pair_unpair n, Code.eval, Nat.unpaired, Nat.unpair_pair] at hy
    rw [Part.mem_map_iff] at hy
    rcases hy with ⟨k, hk, rfl⟩
    rw [show k ∈ Nat.rfind (fun k => (fun m => decide (m = 0)) <$> cf.eval (Nat.pair n.unpair.1 (k + n.unpair.2))) ↔
        (true ∈ ((fun m => decide (m = 0)) <$> cf.eval (Nat.pair n.unpair.1 (k + n.unpair.2)))) ∧
        ∀ j < k, false ∈ ((fun m => decide (m = 0)) <$> cf.eval (Nat.pair n.unpair.1 (j + n.unpair.2))) from
      Nat.mem_rfind] at hk
    rcases hk with ⟨h0, hall⟩
    have hrloop : ∀ (k0 m0 : ℕ),
        (0 ∈ cf.eval (Nat.pair n.unpair.1 (m0 + k0))) →
        (∀ j < k0, ∃ x, x ∈ cf.eval (Nat.pair n.unpair.1 (m0 + j)) ∧ x ≠ 0) →
        ∃ F : ℕ, (bevalRfindLoop (fun fk cp v => beval fk cp cf v) F n.unpair.1 F F m0).1 = some (m0 + k0) := by
      intro k0; induction k0 with
      | zero =>
        intro m0 hm0 _
        obtain ⟨F0, hF0⟩ := ihf (Nat.pair n.unpair.1 m0) 0 (by simpa using hm0)
        set F := max F0 (max (m0 + 1) (Nat.pair n.unpair.1 m0 + 1))
        refine ⟨F + 1, ?_⟩
        cases h1 : beval F0 F0 cf (Nat.pair n.unpair.1 m0) with
        | mk ox r1 =>
          rw [h1] at hF0; dsimp only at hF0; subst hF0
          have h1' := beval_mono cf h1 (by omega : F0 ≤ F) (by omega : F0 ≤ F + 1)
          unfold bevalRfindLoop
          simp [show m0 < F + 1 by omega, show Nat.pair n.unpair.1 m0 < F + 1 by omega, h1']
      | succ k0 ihk =>
        intro m0 hm0 hall0
        obtain ⟨x, hx, hxne⟩ := hall0 0 (Nat.zero_lt_succ k0)
        obtain ⟨F1, hF1⟩ := ihf (Nat.pair n.unpair.1 m0) x (by simpa using hx)
        obtain ⟨F2, hF2⟩ := ihk (m0 + 1) (by simpa [show m0 + 1 + k0 = m0 + (k0 + 1) by omega] using hm0)
          (fun j hj => by simpa [show m0 + 1 + j = m0 + (j + 1) by omega] using hall0 (j + 1) (by omega))
        set F := max (F1 + F2 + 2) (max (m0 + 2) (Nat.pair n.unpair.1 m0 + 2))
        refine ⟨F + 1, ?_⟩
        cases h1 : beval F1 F1 cf (Nat.pair n.unpair.1 m0) with
        | mk ox r1 =>
          rw [h1] at hF1; dsimp only at hF1; subst hF1
          have h1' := beval_mono cf h1 (by omega : F1 ≤ F) (by omega : F1 ≤ F + 1)
          cases h2 : bevalRfindLoop (fun fk cp v => beval fk cp cf v) F2 n.unpair.1 F2 F2 (m0 + 1) with
          | mk oy r2 =>
            rw [h2] at hF2; dsimp only at hF2; subst hF2
            have h2' := bevalRfindLoop_mono (fun h' => beval_mono cf h') le_rfl
              (by omega : F2 ≤ r1 + (F - F1)) (by omega : F2 ≤ F + 1) h2
            have hstep := bevalRfindLoop_steps_indep (fun fk cp v => beval fk cp cf v)
              (beval_fuel_le cf) (F + 1) n.unpair.1 F (r1 + (F - F1)) (r1 + (F - F1)) (m0 + 1)
              (by have := beval_fuel_le cf F1 F1 (Nat.pair n.unpair.1 m0); rw [h1] at this; omega) le_rfl
            unfold bevalRfindLoop
            simp only [show m0 < F + 1 by omega, show Nat.pair n.unpair.1 m0 < F + 1 by omega,
              ↓reduceIte, h1', hxne, hstep, h2', show m0 + 1 + k0 = m0 + (k0 + 1) by omega]
    have h0' : 0 ∈ cf.eval (Nat.pair n.unpair.1 (n.unpair.2 + k)) := by
      rw [show true ∈ ((fun m => decide (m = 0)) <$> cf.eval (Nat.pair n.unpair.1 (k + n.unpair.2))) ↔
          ∃ x ∈ cf.eval (Nat.pair n.unpair.1 (k + n.unpair.2)), decide (x = 0) = true from
        Part.mem_map_iff _] at h0
      rcases h0 with ⟨x, hx, hx0⟩
      have hx_eq : x = 0 := by simpa using hx0
      subst hx_eq; rwa [Nat.add_comm]
    have hall' : ∀ j < k, ∃ x, x ∈ cf.eval (Nat.pair n.unpair.1 (n.unpair.2 + j)) ∧ x ≠ 0 := by
      intro j hj
      have hj' := hall j hj
      rw [show false ∈ ((fun m => decide (m = 0)) <$> cf.eval (Nat.pair n.unpair.1 (j + n.unpair.2))) ↔
          ∃ x ∈ cf.eval (Nat.pair n.unpair.1 (j + n.unpair.2)), decide (x = 0) = false from
        Part.mem_map_iff _] at hj'
      rcases hj' with ⟨x, hx, hxf⟩
      refine ⟨x, by rwa [Nat.add_comm], ?_⟩
      intro hx0; subst hx0; simp at hxf
    obtain ⟨F0, hF0⟩ := hrloop k n.unpair.2 h0' hall'
    set F := max (F0 + n + 4) (n + 4)
    refine ⟨F + 1, ?_⟩
    have hsq : Nat.sqrt n < F := by have := Nat.sqrt_le_self n; omega
    have hrem : F0 ≤ F - (Nat.sqrt n + 1) := by have := Nat.sqrt_le_self n; omega
    cases hl : bevalRfindLoop (fun fk cp v => beval fk cp cf v) F0 n.unpair.1 F0 F0 n.unpair.2 with
    | mk oy r1 =>
      rw [hl] at hF0; dsimp only at hF0; subst hF0
      have hl' := bevalRfindLoop_mono (fun h' => beval_mono cf h') le_rfl hrem (by omega : F0 ≤ F + 1) hl
      simp only [beval, bsqrt, show n < F + 1 by omega, hsq, ↓reduceIte, hl']
      exact congrArg some (by omega)

/-! ## Section 4: Computability of `beval` for any fixed `c : Code` -/

/-- Encode `Option ℕ × ℕ` as `ℕ × ℕ` (`0` for `none`, `y + 1` for `some y`) so `Computable` proofs
stay elementary over `ℕ`. -/
def encodeOptFuel (r : Option ℕ × ℕ) : ℕ × ℕ :=
  match r.1 with
  | none => (0, 0)
  | some y => (y + 1, r.2)

theorem encodeOptFuel_eq_fst (r : Option ℕ × ℕ) :
    (encodeOptFuel r).1 = match r.1 with | none => 0 | some y => y + 1 := by
  cases r with | mk o f => cases o <;> rfl

theorem compLt {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => decide (f x < g x)) :=
  (Primrec₂.to_comp Primrec.nat_lt.decide).comp hf hg

theorem compLe {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => decide (f x ≤ g x)) :=
  (Primrec₂.to_comp Primrec.nat_le.decide).comp hf hg

theorem compEq {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => decide (f x = g x)) :=
  (Primrec₂.to_comp Primrec.eq.decide).comp hf hg

theorem compAnd {α : Type*} [Primcodable α] {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Computable (fun x => decide (p x))) (hq : Computable (fun x => decide (q x))) :
    Computable (fun x => decide (p x ∧ q x)) :=
  (Primrec.and.to_comp.comp hp hq).of_eq fun x => by simp

theorem compOr {α : Type*} [Primcodable α] {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Computable (fun x => decide (p x))) (hq : Computable (fun x => decide (q x))) :
    Computable (fun x => decide (p x ∨ q x)) :=
  (Primrec.or.to_comp.comp hp hq).of_eq fun x => by simp

theorem compNot {α : Type*} [Primcodable α] {p : α → Prop} [DecidablePred p]
    (hp : Computable (fun x => decide (p x))) :
    Computable (fun x => decide (¬ p x)) :=
  (Primrec.not.to_comp.comp hp).of_eq fun x => by simp

theorem compIte {α β : Type*} [Primcodable α] [Primcodable β] {p : α → Prop} [DecidablePred p]
    {f g : α → β} (hp : Computable (fun x => decide (p x))) (hf : Computable f) (hg : Computable g) :
    Computable (fun x => if p x then f x else g x) :=
  (Computable.cond hp hf hg).of_eq fun x => by by_cases h : p x <;> simp [h]

private theorem compAdd {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x + g x) :=
  (Primrec₂.to_comp Primrec.nat_add).comp hf hg

private theorem compSub {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x - g x) :=
  (Primrec₂.to_comp Primrec.nat_sub).comp hf hg

private theorem compMul {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x * g x) :=
  (Primrec₂.to_comp Primrec.nat_mul).comp hf hg

private theorem computable_nat_sqrt : Computable Nat.sqrt :=
  Primrec.nat_sqrt.to_comp

private theorem computable_nat_pair : Computable₂ Nat.pair :=
  (compIte (compLt Computable.fst Computable.snd)
    (compAdd (compMul Computable.snd Computable.snd) Computable.fst)
    (compAdd (compAdd (compMul Computable.fst Computable.fst) Computable.fst) Computable.snd)).of_eq
    fun ⟨a, b⟩ => by unfold Nat.pair; rfl

private theorem computable_nat_unpair : Computable Nat.unpair :=
  Computable.unpair

private theorem computable_bsqrt : Computable₂ (fun fuel n => encodeOptFuel (bsqrt fuel n)) := by
  have hcond := compLt (computable_nat_sqrt.comp Computable.snd) Computable.fst
  have hthen : Computable (fun p : ℕ × ℕ => (Nat.sqrt p.2 + 1, p.1 - (Nat.sqrt p.2 + 1))) :=
    Computable.pair
      (compAdd (computable_nat_sqrt.comp Computable.snd) (Computable.const 1))
      (compSub Computable.fst (compAdd (computable_nat_sqrt.comp Computable.snd) (Computable.const 1)))
  exact (compIte hcond hthen (Computable.const (0, 0))).of_eq fun ⟨fuel, n⟩ => by
    by_cases h : Nat.sqrt n < fuel <;> simp [bsqrt, encodeOptFuel, h]

private theorem computable_beval_pair
    (evalF evalG : ℕ → ℕ → ℕ → Option ℕ × ℕ)
    (ihf : Computable (fun q : (ℕ × ℕ) × ℕ => encodeOptFuel (evalF q.1.1 q.1.2 q.2)))
    (ihg : Computable (fun q : (ℕ × ℕ) × ℕ => encodeOptFuel (evalG q.1.1 q.1.2 q.2))) :
    Computable (fun q : (ℕ × ℕ) × ℕ =>
      encodeOptFuel (match q.1.1 with
        | 0 => (none, 0)
        | f + 1 =>
          if q.2 < q.1.2 then
            match evalF f q.1.2 q.2 with
            | (none, _) => (none, 0)
            | (some x, f1) =>
              match evalG f1 q.1.2 q.2 with
              | (none, _) => (none, 0)
              | (some y, f2) => if Nat.pair x y < q.1.2 then (some (Nat.pair x y), f2) else (none, 0)
          else (none, 0))) := by
  have hr1 := ihf.comp (Computable.pair
    (Computable.pair (compSub (Computable.fst.comp Computable.fst) (Computable.const 1))
      (Computable.snd.comp Computable.fst))
    Computable.snd)
  have hr2 := ihg.comp (Computable.pair
    (Computable.pair (Computable.snd.comp hr1) (Computable.snd.comp Computable.fst))
    Computable.snd)
  have hz := computable_nat_pair.comp
    (compSub (Computable.fst.comp hr1) (Computable.const 1))
    (compSub (Computable.fst.comp hr2) (Computable.const 1))
  have hcond := compAnd
    (compAnd
      (compAnd (compLt (Computable.const 0) (Computable.fst.comp Computable.fst))
        (compLt Computable.snd (Computable.snd.comp Computable.fst)))
      (compLt (Computable.const 0) (Computable.fst.comp hr1)))
    (compAnd (compLt (Computable.const 0) (Computable.fst.comp hr2))
      (compLt hz (Computable.snd.comp Computable.fst)))
  have hthen := Computable.pair (compAdd hz (Computable.const 1)) (Computable.snd.comp hr2)
  exact (compIte hcond hthen (Computable.const (0, 0))).of_eq fun ⟨⟨fuel, cap⟩, n⟩ => by
    cases fuel with
    | zero => simp [encodeOptFuel]
    | succ f =>
      by_cases hn : n < cap
      · cases h1 : evalF f cap n with
        | mk ox f1 =>
          cases ox with
          | none => simp [hn, h1, encodeOptFuel]
          | some x =>
            cases h2 : evalG f1 cap n with
            | mk oy f2 =>
              cases oy with
              | none => simp [hn, h1, h2, encodeOptFuel]
              | some y =>
                by_cases hz' : Nat.pair x y < cap <;> simp [hn, h1, h2, hz', encodeOptFuel]
      · simp [hn, encodeOptFuel]

private theorem computable_beval_comp
    (evalF evalG : ℕ → ℕ → ℕ → Option ℕ × ℕ)
    (ihf : Computable (fun q : (ℕ × ℕ) × ℕ => encodeOptFuel (evalF q.1.1 q.1.2 q.2)))
    (ihg : Computable (fun q : (ℕ × ℕ) × ℕ => encodeOptFuel (evalG q.1.1 q.1.2 q.2))) :
    Computable (fun q : (ℕ × ℕ) × ℕ =>
      encodeOptFuel (match q.1.1 with
        | 0 => (none, 0)
        | f + 1 =>
          if q.2 < q.1.2 then
            match evalG f q.1.2 q.2 with
            | (none, _) => (none, 0)
            | (some x, f1) => evalF f1 q.1.2 x
          else (none, 0))) := by
  have hr1 := ihg.comp (Computable.pair
    (Computable.pair (compSub (Computable.fst.comp Computable.fst) (Computable.const 1))
      (Computable.snd.comp Computable.fst))
    Computable.snd)
  have hr2 := ihf.comp (Computable.pair
    (Computable.pair (Computable.snd.comp hr1) (Computable.snd.comp Computable.fst))
    (compSub (Computable.fst.comp hr1) (Computable.const 1)))
  have hcond := compAnd
    (compAnd (compLt (Computable.const 0) (Computable.fst.comp Computable.fst))
      (compLt Computable.snd (Computable.snd.comp Computable.fst)))
    (compLt (Computable.const 0) (Computable.fst.comp hr1))
  exact (compIte hcond hr2 (Computable.const (0, 0))).of_eq fun ⟨⟨fuel, cap⟩, n⟩ => by
    cases fuel with
    | zero => simp [encodeOptFuel]
    | succ f =>
      by_cases hn : n < cap
      · cases h1 : evalG f cap n with
        | mk ox f1 => cases ox <;> simp [hn, h1, encodeOptFuel]
      · simp [hn, encodeOptFuel]

private def precStepFn (evalG : ℕ → ℕ → ℕ → Option ℕ × ℕ) :
    (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ :=
  fun ⟨⟨cap, a, m⟩, ⟨st, f, y, acc⟩⟩ =>
    if st = 1 then
      if y < m then
        if 0 < f then
          let p1 := Nat.pair y acc
          let p2 := Nat.pair a p1
          if p1 < cap ∧ p2 < cap then
            let res := encodeOptFuel (evalG (f - 1) cap p2)
            if 0 < res.1 then (1, res.2, y + 1, res.1 - 1) else (0, 0, 0, 0)
          else (0, 0, 0, 0)
        else (0, 0, 0, 0)
      else (2, f, y, acc)
    else (st, f, y, acc)

private def rfindStepFn (evalF : ℕ → ℕ → ℕ → Option ℕ × ℕ) :
    (ℕ × ℕ) × (ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ :=
  fun ⟨⟨cap, a⟩, ⟨st, f, m⟩⟩ =>
    if st = 1 then
      if 0 < f ∧ (m < cap ∧ Nat.pair a m < cap) then
        let res := encodeOptFuel (evalF (f - 1) cap (Nat.pair a m))
        if 0 < res.1 then
          if res.1 = 1 then (2, res.2, m) else (1, res.2, m + 1)
        else (0, 0, 0)
      else (0, 0, 0)
    else (st, f, m)

private theorem computable_iter_param {α β : Type*} [Primcodable α] [Primcodable β]
    {step : α × β → β} (hstep : Computable step) :
    Computable (fun q : α × (ℕ × β) =>
      Nat.rec (motive := fun _ => β) q.2.2 (fun _ cur => step (q.1, cur)) q.2.1) := by
  have hfn : Computable₂ (fun (q : α × (ℕ × β)) (p : ℕ × β) => step (q.1, p.2)) :=
    hstep.comp (Computable.pair (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.snd))
  have hrec := Computable.nat_rec
    (Computable.fst.comp Computable.snd)
    (Computable.snd.comp Computable.snd)
    hfn
  exact hrec.of_eq fun ⟨a, ⟨s, b0⟩⟩ => by
    induction s with
    | zero => rfl
    | succ s ih => exact congrArg (fun cur => step (a, cur)) ih

private def precRunFn (evalG : ℕ → ℕ → ℕ → Option ℕ × ℕ)
    (q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : ℕ × ℕ × ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × ℕ)
    (1, q.2.2.1, 0, q.2.2.2) (fun _ cur => precStepFn evalG (q.1, cur)) q.2.1

private def precDecodeFn (evalG : ℕ → ℕ → ℕ → Option ℕ × ℕ)
    (q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : ℕ × ℕ :=
  let r := precRunFn evalG q
  if r.1 = 2 ∨ (r.1 = 1 ∧ ¬ r.2.2.1 < q.1.2.2) then (r.2.2.2 + 1, r.2.1) else (0, 0)

private theorem computable_precStepFn (evalG : ℕ → ℕ → ℕ → Option ℕ × ℕ)
    (ihg : Computable (fun q : (ℕ × ℕ) × ℕ => encodeOptFuel (evalG q.1.1 q.1.2 q.2))) :
    Computable (precStepFn evalG) := by
  let capF : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) → ℕ := fun q => q.1.1
  let aF : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) → ℕ := fun q => q.1.2.1
  let mF : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) → ℕ := fun q => q.1.2.2
  let stF : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) → ℕ := fun q => q.2.1
  let fF : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) → ℕ := fun q => q.2.2.1
  let yF : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) → ℕ := fun q => q.2.2.2.1
  let accF : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) → ℕ := fun q => q.2.2.2.2
  have hcap : Computable capF := Computable.fst.comp Computable.fst
  have ha : Computable aF := Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hm : Computable mF := Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hst : Computable stF := Computable.fst.comp Computable.snd
  have hf : Computable fF := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hy : Computable yF := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hacc : Computable accF := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hp1 : Computable (fun q => Nat.pair (yF q) (accF q)) := computable_nat_pair.comp hy hacc
  have hp2 : Computable (fun q => Nat.pair (aF q) (Nat.pair (yF q) (accF q))) := computable_nat_pair.comp ha hp1
  have hres := ihg.comp (Computable.pair (Computable.pair (compSub hf (Computable.const 1)) hcap) hp2)
  have hinner := compIte (compLt (Computable.const 0) (Computable.fst.comp hres))
    (Computable.pair (Computable.const 1)
      (Computable.pair (Computable.snd.comp hres)
        (Computable.pair (compAdd hy (Computable.const 1))
          (compSub (Computable.fst.comp hres) (Computable.const 1)))))
    (Computable.const (0, 0, 0, 0))
  have hbranch2 := compIte
    (compAnd (compLt (Computable.const 0) hf) (compAnd (compLt hp1 hcap) (compLt hp2 hcap)))
    hinner (Computable.const (0, 0, 0, 0))
  have hbranch1 := compIte (compLt hy hm) hbranch2
    (Computable.pair (Computable.const 2) (Computable.pair hf (Computable.pair hy hacc)))
  have hall := compIte (compEq hst (Computable.const 1)) hbranch1 Computable.snd
  exact hall.of_eq fun ⟨⟨cap, a, m⟩, ⟨st, f, y, acc⟩⟩ => by
    dsimp only [precStepFn, capF, aF, mF, stF, fF, yF, accF]
    by_cases h1 : st = 1
    · simp only [h1, ↓reduceIte]
      by_cases h2 : y < m
      · simp only [h2, ↓reduceIte]
        by_cases h3 : 0 < f
        · simp only [h3, ↓reduceIte]
          by_cases h4 : Nat.pair y acc < cap ∧ Nat.pair a (Nat.pair y acc) < cap <;> simp [h4]
        · simp [h3]
      · simp [h2]
    · simp [h1]

private theorem computable_precRunFn (evalG : ℕ → ℕ → ℕ → Option ℕ × ℕ)
    (ihg : Computable (fun q : (ℕ × ℕ) × ℕ => encodeOptFuel (evalG q.1.1 q.1.2 q.2))) :
    Computable (precRunFn evalG) :=
  ((computable_iter_param (computable_precStepFn evalG ihg)).comp (Computable.pair Computable.fst
    (Computable.pair (Computable.fst.comp Computable.snd)
      (Computable.pair (Computable.const 1)
        (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.snd))
          (Computable.pair (Computable.const 0)
            (Computable.snd.comp (Computable.snd.comp Computable.snd)))))))).of_eq
    fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl

private theorem computable_precDecodeFn (evalG : ℕ → ℕ → ℕ → Option ℕ × ℕ)
    (ihg : Computable (fun q : (ℕ × ℕ) × ℕ => encodeOptFuel (evalG q.1.1 q.1.2 q.2))) :
    Computable (precDecodeFn evalG) := by
  have hrun_comp : Computable (precRunFn evalG) := computable_precRunFn evalG ihg
  have hdec := compIte
    (compOr (compEq (Computable.fst.comp hrun_comp) (Computable.const 2))
      (compAnd (compEq (Computable.fst.comp hrun_comp) (Computable.const 1))
        (compNot (compLt (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hrun_comp)))
          (Computable.snd.comp (Computable.snd.comp Computable.fst))))))
    (Computable.pair
      (compAdd (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hrun_comp)))
        (Computable.const 1))
      (Computable.fst.comp (Computable.snd.comp hrun_comp)))
    (Computable.const (0, 0))
  exact hdec.of_eq fun q => rfl

private theorem precDecodeFn_eq (evalG : ℕ → ℕ → ℕ → Option ℕ × ℕ) (cap a m s f acc : ℕ) :
    precDecodeFn evalG ((cap, a, m), (s, f, acc)) =
      encodeOptFuel (bevalPrecLoop evalG cap a m s f 0 acc) := by
  have hloop_eq : ∀ s f y acc,
      (let r := Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × ℕ)
          (1, f, y, acc) (fun _ cur => precStepFn evalG ((cap, a, m), cur)) s
       if r.1 = 2 ∨ (r.1 = 1 ∧ ¬ r.2.2.1 < m) then (r.2.2.2 + 1, r.2.1) else (0, 0)) =
      encodeOptFuel (bevalPrecLoop evalG cap a m s f y acc) := by
    intro s
    have hiter_step : ∀ (s0 : ℕ) (init : ℕ × ℕ × ℕ × ℕ),
        Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × ℕ) init (fun _ cur => precStepFn evalG ((cap, a, m), cur)) (s0 + 1) =
        Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × ℕ) (precStepFn evalG ((cap, a, m), init)) (fun _ cur => precStepFn evalG ((cap, a, m), cur)) s0 := by
      intro s0; induction s0 with
      | zero => intro init; rfl
      | succ s0 ih => intro init; exact congrArg (fun cur => precStepFn evalG ((cap, a, m), cur)) (ih init)
    have hfix0 : ∀ s0, Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × ℕ) (0, 0, 0, 0) (fun _ cur => precStepFn evalG ((cap, a, m), cur)) s0 = (0, 0, 0, 0) := by
      intro s0; induction s0 with
      | zero => rfl
      | succ s0 ih =>
        change precStepFn evalG ((cap, a, m), Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × ℕ) (0, 0, 0, 0) (fun _ cur => precStepFn evalG ((cap, a, m), cur)) s0) = (0, 0, 0, 0)
        rw [ih]; simp [precStepFn]
    have hfix2 : ∀ s0 f0 y0 acc0,
        Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × ℕ) (2, f0, y0, acc0) (fun _ cur => precStepFn evalG ((cap, a, m), cur)) s0 = (2, f0, y0, acc0) := by
      intro s0 f0 y0 acc0; induction s0 with
      | zero => rfl
      | succ s0 ih =>
        change precStepFn evalG ((cap, a, m), Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × ℕ) (2, f0, y0, acc0) (fun _ cur => precStepFn evalG ((cap, a, m), cur)) s0) = (2, f0, y0, acc0)
        rw [ih]; simp [precStepFn]
    induction s with
    | zero => intro f y acc; unfold bevalPrecLoop; by_cases hlt : y < m <;> simp [hlt, encodeOptFuel]
    | succ s ih =>
      intro f y acc; rw [hiter_step]; unfold bevalPrecLoop
      by_cases hlt : y < m
      · simp only [hlt, ↓reduceIte]
        cases f with
        | zero =>
          have hst : precStepFn evalG ((cap, a, m), (1, 0, y, acc)) = (0, 0, 0, 0) := by
            simp [precStepFn, hlt]
          rw [hst, hfix0]; simp [encodeOptFuel]
        | succ f' =>
          dsimp only
          by_cases hp1 : Nat.pair y acc < cap
          · by_cases hp2 : Nat.pair a (Nat.pair y acc) < cap
            · cases hg : evalG f' cap (Nat.pair a (Nat.pair y acc)) with
              | mk oa' f'' =>
                cases oa' with
                | none =>
                  have hst : precStepFn evalG ((cap, a, m), (1, f' + 1, y, acc)) = (0, 0, 0, 0) := by
                    simp [precStepFn, hlt, hp1, hp2, hg, encodeOptFuel]
                  rw [hst, hfix0]; simp [hp1, hp2, encodeOptFuel]
                | some acc' =>
                  have hst : precStepFn evalG ((cap, a, m), (1, f' + 1, y, acc)) = (1, f'', y + 1, acc') := by
                    simp [precStepFn, hlt, hp1, hp2, hg, encodeOptFuel]
                  rw [hst]; simp only [hp1, hp2, ↓reduceIte]; exact ih f'' (y + 1) acc'
            · have hst : precStepFn evalG ((cap, a, m), (1, f' + 1, y, acc)) = (0, 0, 0, 0) := by
                simp [precStepFn, hlt, hp1, hp2]
              rw [hst, hfix0]; simp [hp1, hp2, encodeOptFuel]
          · have hst : precStepFn evalG ((cap, a, m), (1, f' + 1, y, acc)) = (0, 0, 0, 0) := by
              simp [precStepFn, hlt, hp1]
            rw [hst, hfix0]; simp [hp1, encodeOptFuel]
      · have hst : precStepFn evalG ((cap, a, m), (1, f, y, acc)) = (2, f, y, acc) := by
          simp [precStepFn, hlt]
        rw [hst, hfix2]; simp [hlt, encodeOptFuel]
  exact hloop_eq s f 0 acc

private theorem computable_beval_prec
    (evalF evalG : ℕ → ℕ → ℕ → Option ℕ × ℕ)
    (ihf : Computable (fun q : (ℕ × ℕ) × ℕ => encodeOptFuel (evalF q.1.1 q.1.2 q.2)))
    (ihg : Computable (fun q : (ℕ × ℕ) × ℕ => encodeOptFuel (evalG q.1.1 q.1.2 q.2))) :
    Computable (fun q : (ℕ × ℕ) × ℕ =>
      encodeOptFuel (match q.1.1 with
        | 0 => (none, 0)
        | f + 1 =>
          if q.2 < q.1.2 then
            match bsqrt f q.2 with
            | (none, _) => (none, 0)
            | (some _, f1) =>
              match evalF f1 q.1.2 q.2.unpair.1 with
              | (none, _) => (none, 0)
              | (some acc0, f2) =>
                bevalPrecLoop evalG q.1.2 q.2.unpair.1 q.2.unpair.2 f2 f2 0 acc0
          else (none, 0))) := by
  have hbs : Computable (fun q : (ℕ × ℕ) × ℕ => encodeOptFuel (bsqrt (q.1.1 - 1) q.2)) :=
    computable_bsqrt.comp
      (compSub (Computable.fst.comp Computable.fst) (Computable.const 1))
      Computable.snd
  have hbase := ihf.comp (Computable.pair
    (Computable.pair (Computable.snd.comp hbs) (Computable.snd.comp Computable.fst))
    (Computable.fst.comp (computable_nat_unpair.comp Computable.snd)))
  have hdecode := (computable_precDecodeFn evalG ihg).comp (Computable.pair
    (Computable.pair (Computable.snd.comp Computable.fst) (computable_nat_unpair.comp Computable.snd))
    (Computable.pair (Computable.snd.comp hbase)
      (Computable.pair (Computable.snd.comp hbase)
        (compSub (Computable.fst.comp hbase) (Computable.const 1)))))
  have hcond := compAnd
    (compAnd
      (compAnd (compLt (Computable.const 0) (Computable.fst.comp Computable.fst))
        (compLt Computable.snd (Computable.snd.comp Computable.fst)))
      (compLt (Computable.const 0) (Computable.fst.comp hbs)))
    (compLt (Computable.const 0) (Computable.fst.comp hbase))
  exact (compIte hcond hdecode (Computable.const (0, 0))).of_eq fun ⟨⟨fuel, cap⟩, n⟩ => by
    cases fuel with
    | zero => simp [encodeOptFuel]
    | succ f =>
      simp only [Nat.zero_lt_succ, true_and, Nat.add_sub_cancel]
      by_cases hn : n < cap
      · cases hs : bsqrt f n with
        | mk os f1 =>
          cases os with
          | none => simp [hn, hs, encodeOptFuel]
          | some s =>
            cases hf0 : evalF f1 cap n.unpair.1 with
            | mk oa f2 =>
              cases oa with
              | none => simp [hn, hs, hf0, encodeOptFuel]
              | some acc0 =>
                simp only [hn, hs, hf0, encodeOptFuel, Nat.zero_lt_succ, Nat.add_sub_cancel,
                  true_and, ↓reduceIte]
                exact precDecodeFn_eq evalG cap n.unpair.1 n.unpair.2 f2 f2 acc0
      · simp [hn, encodeOptFuel]

private def rfindRunFn (evalF : ℕ → ℕ → ℕ → Option ℕ × ℕ)
    (q : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) : ℕ × ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ × ℕ)
    (1, q.2.2.1, q.2.2.2) (fun _ cur => rfindStepFn evalF (q.1, cur)) q.2.1

private def rfindDecodeFn (evalF : ℕ → ℕ → ℕ → Option ℕ × ℕ)
    (q : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) : ℕ × ℕ :=
  let r := rfindRunFn evalF q
  if r.1 = 2 then (r.2.2 + 1, r.2.1) else (0, 0)

private theorem computable_rfindStepFn (evalF : ℕ → ℕ → ℕ → Option ℕ × ℕ)
    (ihf : Computable (fun q : (ℕ × ℕ) × ℕ => encodeOptFuel (evalF q.1.1 q.1.2 q.2))) :
    Computable (rfindStepFn evalF) := by
  let capF : (ℕ × ℕ) × (ℕ × ℕ × ℕ) → ℕ := fun q => q.1.1
  let aF : (ℕ × ℕ) × (ℕ × ℕ × ℕ) → ℕ := fun q => q.1.2
  let stF : (ℕ × ℕ) × (ℕ × ℕ × ℕ) → ℕ := fun q => q.2.1
  let fF : (ℕ × ℕ) × (ℕ × ℕ × ℕ) → ℕ := fun q => q.2.2.1
  let mF : (ℕ × ℕ) × (ℕ × ℕ × ℕ) → ℕ := fun q => q.2.2.2
  have hcap : Computable capF := Computable.fst.comp Computable.fst
  have ha : Computable aF := Computable.snd.comp Computable.fst
  have hst : Computable stF := Computable.fst.comp Computable.snd
  have hf : Computable fF := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hm : Computable mF := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hp : Computable (fun q => Nat.pair (aF q) (mF q)) := computable_nat_pair.comp ha hm
  have hres := ihf.comp (Computable.pair (Computable.pair (compSub hf (Computable.const 1)) hcap) hp)
  have hfound := compIte (compEq (Computable.fst.comp hres) (Computable.const 1))
    (Computable.pair (Computable.const 2) (Computable.pair (Computable.snd.comp hres) hm))
    (Computable.pair (Computable.const 1)
      (Computable.pair (Computable.snd.comp hres) (compAdd hm (Computable.const 1))))
  have hok := compIte (compLt (Computable.const 0) (Computable.fst.comp hres))
    hfound (Computable.const (0, 0, 0))
  have hbody := compIte
    (compAnd (compLt (Computable.const 0) hf) (compAnd (compLt hm hcap) (compLt hp hcap)))
    hok (Computable.const (0, 0, 0))
  have hall := compIte (compEq hst (Computable.const 1)) hbody Computable.snd
  exact hall.of_eq fun ⟨⟨cap, a⟩, ⟨st, f, m⟩⟩ => rfl

private theorem computable_rfindRunFn (evalF : ℕ → ℕ → ℕ → Option ℕ × ℕ)
    (ihf : Computable (fun q : (ℕ × ℕ) × ℕ => encodeOptFuel (evalF q.1.1 q.1.2 q.2))) :
    Computable (rfindRunFn evalF) :=
  ((computable_iter_param (computable_rfindStepFn evalF ihf)).comp (Computable.pair Computable.fst
    (Computable.pair (Computable.fst.comp Computable.snd)
      (Computable.pair (Computable.const 1) (Computable.snd.comp Computable.snd))))).of_eq
    fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ => rfl

private theorem computable_rfindDecodeFn (evalF : ℕ → ℕ → ℕ → Option ℕ × ℕ)
    (ihf : Computable (fun q : (ℕ × ℕ) × ℕ => encodeOptFuel (evalF q.1.1 q.1.2 q.2))) :
    Computable (rfindDecodeFn evalF) := by
  have hrun_comp : Computable (rfindRunFn evalF) := computable_rfindRunFn evalF ihf
  have hdec := compIte (compEq (Computable.fst.comp hrun_comp) (Computable.const 2))
    (Computable.pair
      (compAdd (Computable.snd.comp (Computable.snd.comp hrun_comp)) (Computable.const 1))
      (Computable.fst.comp (Computable.snd.comp hrun_comp)))
    (Computable.const (0, 0))
  exact hdec.of_eq fun q => rfl

private theorem rfindDecodeFn_eq (evalF : ℕ → ℕ → ℕ → Option ℕ × ℕ) (cap a s f m : ℕ) :
    rfindDecodeFn evalF ((cap, a), (s, f, m)) =
      encodeOptFuel (bevalRfindLoop evalF cap a s f m) := by
  have hiter_step : ∀ (s0 : ℕ) (init : ℕ × ℕ × ℕ),
      Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) init (fun _ cur => rfindStepFn evalF ((cap, a), cur)) (s0 + 1) =
      Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (rfindStepFn evalF ((cap, a), init)) (fun _ cur => rfindStepFn evalF ((cap, a), cur)) s0 := by
    intro s0; induction s0 with
    | zero => intro init; rfl
    | succ s0 ih => intro init; exact congrArg (fun cur => rfindStepFn evalF ((cap, a), cur)) (ih init)
  have hfix0 : ∀ s0, Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (0, 0, 0) (fun _ cur => rfindStepFn evalF ((cap, a), cur)) s0 = (0, 0, 0) := by
    intro s0; induction s0 with
    | zero => rfl
    | succ s0 ih =>
      change rfindStepFn evalF ((cap, a), Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (0, 0, 0) (fun _ cur => rfindStepFn evalF ((cap, a), cur)) s0) = (0, 0, 0)
      rw [ih]; simp [rfindStepFn]
  have hfix2 : ∀ s0 f0 m0, Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (2, f0, m0) (fun _ cur => rfindStepFn evalF ((cap, a), cur)) s0 = (2, f0, m0) := by
    intro s0 f0 m0; induction s0 with
    | zero => rfl
    | succ s0 ih =>
      change rfindStepFn evalF ((cap, a), Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (2, f0, m0) (fun _ cur => rfindStepFn evalF ((cap, a), cur)) s0) = (2, f0, m0)
      rw [ih]; simp [rfindStepFn]
  unfold rfindDecodeFn rfindRunFn
  induction s generalizing f m with
  | zero => simp [bevalRfindLoop, encodeOptFuel]
  | succ s ih =>
    rw [hiter_step]; unfold bevalRfindLoop
    cases f with
    | zero =>
      have hst : rfindStepFn evalF ((cap, a), (1, 0, m)) = (0, 0, 0) := by simp [rfindStepFn]
      rw [hst, hfix0]; simp [encodeOptFuel]
    | succ f' =>
      dsimp only
      by_cases hm : m < cap
      · by_cases hp : Nat.pair a m < cap
        · cases hf0 : evalF f' cap (Nat.pair a m) with
          | mk ox f'' =>
            cases ox with
            | none =>
              have hst : rfindStepFn evalF ((cap, a), (1, f' + 1, m)) = (0, 0, 0) := by
                simp [rfindStepFn, hm, hp, hf0, encodeOptFuel]
              rw [hst, hfix0]; simp [hm, hp, encodeOptFuel]
            | some x =>
              by_cases hx : x = 0
              · subst hx
                have hst : rfindStepFn evalF ((cap, a), (1, f' + 1, m)) = (2, f'', m) := by
                  simp [rfindStepFn, hm, hp, hf0, encodeOptFuel]
                rw [hst, hfix2]; simp [hm, hp, encodeOptFuel]
              · have hst : rfindStepFn evalF ((cap, a), (1, f' + 1, m)) = (1, f'', m + 1) := by
                  simp [rfindStepFn, hm, hp, hf0, hx, encodeOptFuel]
                rw [hst]; simp only [hm, hp, hx, ↓reduceIte]; exact ih f'' (m + 1)
        · have hst : rfindStepFn evalF ((cap, a), (1, f' + 1, m)) = (0, 0, 0) := by simp [rfindStepFn, hm, hp]
          rw [hst, hfix0]; simp [hm, hp, encodeOptFuel]
      · have hst : rfindStepFn evalF ((cap, a), (1, f' + 1, m)) = (0, 0, 0) := by simp [rfindStepFn, hm]
        rw [hst, hfix0]; simp [hm, encodeOptFuel]

private theorem computable_beval_rfind
    (evalF : ℕ → ℕ → ℕ → Option ℕ × ℕ)
    (ihf : Computable (fun q : (ℕ × ℕ) × ℕ => encodeOptFuel (evalF q.1.1 q.1.2 q.2))) :
    Computable (fun q : (ℕ × ℕ) × ℕ =>
      encodeOptFuel (match q.1.1 with
        | 0 => (none, 0)
        | f + 1 =>
          if q.2 < q.1.2 then
            match bsqrt f q.2 with
            | (none, _) => (none, 0)
            | (some _, f1) =>
              bevalRfindLoop evalF q.1.2 q.2.unpair.1 f1 f1 q.2.unpair.2
          else (none, 0))) := by
  have hbs : Computable (fun q : (ℕ × ℕ) × ℕ => encodeOptFuel (bsqrt (q.1.1 - 1) q.2)) :=
    computable_bsqrt.comp
      (compSub (Computable.fst.comp Computable.fst) (Computable.const 1))
      Computable.snd
  have hdecode := (computable_rfindDecodeFn evalF ihf).comp (Computable.pair
    (Computable.pair (Computable.snd.comp Computable.fst)
      (Computable.fst.comp (computable_nat_unpair.comp Computable.snd)))
    (Computable.pair (Computable.snd.comp hbs)
      (Computable.pair (Computable.snd.comp hbs)
        (Computable.snd.comp (computable_nat_unpair.comp Computable.snd)))))
  have hcond := compAnd
    (compAnd (compLt (Computable.const 0) (Computable.fst.comp Computable.fst))
      (compLt Computable.snd (Computable.snd.comp Computable.fst)))
    (compLt (Computable.const 0) (Computable.fst.comp hbs))
  exact (compIte hcond hdecode (Computable.const (0, 0))).of_eq fun ⟨⟨fuel, cap⟩, n⟩ => by
    cases fuel with
    | zero => simp [encodeOptFuel]
    | succ f =>
      simp only [Nat.zero_lt_succ, true_and, Nat.add_sub_cancel]
      by_cases hn : n < cap
      · cases hs : bsqrt f n with
        | mk os f1 =>
          cases os with
          | none => simp [hn, hs, encodeOptFuel]
          | some s =>
            simp only [hn, hs, encodeOptFuel, Nat.zero_lt_succ, true_and, ↓reduceIte]
            exact rfindDecodeFn_eq evalF cap n.unpair.1 f1 f1 n.unpair.2
      · simp [hn, encodeOptFuel]

/-- For every fixed `c : Code`, `fun ((fuel, cap), n) => encodeOptFuel (beval fuel cap c n)` is
`Computable`. -/
theorem computable_encodeOptFuel_beval (c : Code) :
    Computable (fun q : (ℕ × ℕ) × ℕ => encodeOptFuel (beval q.1.1 q.1.2 c q.2)) := by
  induction c with
  | zero =>
    have hcond := compAnd (compLt (Computable.const 0) (Computable.fst.comp Computable.fst))
      (compLt Computable.snd (Computable.snd.comp Computable.fst))
    have hthen : Computable (fun q : (ℕ × ℕ) × ℕ => (1, q.1.1 - 1)) :=
      Computable.pair (Computable.const 1)
        (compSub (Computable.fst.comp Computable.fst) (Computable.const 1))
    exact (compIte hcond hthen (Computable.const (0, 0))).of_eq fun ⟨⟨fuel, cap⟩, n⟩ => by
      cases fuel with
      | zero => simp [beval, encodeOptFuel]
      | succ f => by_cases hn : n < cap <;> simp [beval, encodeOptFuel, hn]
  | succ =>
    have hcond := compAnd (compLt (Computable.const 0) (Computable.fst.comp Computable.fst))
      (compLt (compAdd Computable.snd (Computable.const 1)) (Computable.snd.comp Computable.fst))
    have hthen : Computable (fun q : (ℕ × ℕ) × ℕ => (q.2 + 2, q.1.1 - 1)) :=
      Computable.pair
        (compAdd Computable.snd (Computable.const 2))
        (compSub (Computable.fst.comp Computable.fst) (Computable.const 1))
    exact (compIte hcond hthen (Computable.const (0, 0))).of_eq fun ⟨⟨fuel, cap⟩, n⟩ => by
      cases fuel with
      | zero => simp [beval, encodeOptFuel]
      | succ f =>
        by_cases h1 : n + 1 < cap
        · simp [beval, encodeOptFuel, h1, show n < cap by omega]
        · by_cases h2 : n < cap <;> simp [beval, encodeOptFuel, h1, h2]
  | left =>
    have hbs : Computable (fun q : (ℕ × ℕ) × ℕ => encodeOptFuel (bsqrt (q.1.1 - 1) q.2)) :=
      computable_bsqrt.comp
        (compSub (Computable.fst.comp Computable.fst) (Computable.const 1))
        Computable.snd
    have hcond := compAnd
      (compAnd (compLt (Computable.const 0) (Computable.fst.comp Computable.fst))
        (compLt Computable.snd (Computable.snd.comp Computable.fst)))
      (compLt (Computable.const 0) (Computable.fst.comp hbs))
    have hthen := Computable.pair
      (compAdd (Computable.fst.comp (computable_nat_unpair.comp Computable.snd))
        (Computable.const 1))
      (Computable.snd.comp hbs)
    exact (compIte hcond hthen (Computable.const (0, 0))).of_eq fun ⟨⟨fuel, cap⟩, n⟩ => by
      cases fuel with
      | zero => simp [beval, encodeOptFuel]
      | succ f =>
        by_cases hn : n < cap
        · cases hs : bsqrt f n with | mk o f1 => cases o <;> simp [beval, hn, hs, encodeOptFuel]
        · simp [beval, hn, encodeOptFuel]
  | right =>
    have hbs : Computable (fun q : (ℕ × ℕ) × ℕ => encodeOptFuel (bsqrt (q.1.1 - 1) q.2)) :=
      computable_bsqrt.comp
        (compSub (Computable.fst.comp Computable.fst) (Computable.const 1))
        Computable.snd
    have hcond := compAnd
      (compAnd (compLt (Computable.const 0) (Computable.fst.comp Computable.fst))
        (compLt Computable.snd (Computable.snd.comp Computable.fst)))
      (compLt (Computable.const 0) (Computable.fst.comp hbs))
    have hthen := Computable.pair
      (compAdd (Computable.snd.comp (computable_nat_unpair.comp Computable.snd))
        (Computable.const 1))
      (Computable.snd.comp hbs)
    exact (compIte hcond hthen (Computable.const (0, 0))).of_eq fun ⟨⟨fuel, cap⟩, n⟩ => by
      cases fuel with
      | zero => simp [beval, encodeOptFuel]
      | succ f =>
        by_cases hn : n < cap
        · cases hs : bsqrt f n with | mk o f1 => cases o <;> simp [beval, hn, hs, encodeOptFuel]
        · simp [beval, hn, encodeOptFuel]
  | pair cf cg ihf ihg =>
    exact (computable_beval_pair (fun f c v => beval f c cf v) (fun f c v => beval f c cg v) ihf ihg).of_eq
      fun ⟨⟨fuel, cap⟩, n⟩ => by
        cases fuel with
        | zero => rfl
        | succ f =>
          dsimp only [beval]
          by_cases hn : n < cap
          · simp only [hn, ↓reduceIte]
            cases h1 : beval f cap cf n with
            | mk o1 f1 =>
              cases o1 with
              | none => simp [h1]
              | some x =>
                cases h2 : beval f1 cap cg n with
                | mk o2 f2 => cases o2 <;> simp [h1, h2]
          · simp [hn]
  | comp cf cg ihf ihg =>
    exact (computable_beval_comp (fun f c v => beval f c cf v) (fun f c v => beval f c cg v) ihf ihg).of_eq
      fun ⟨⟨fuel, cap⟩, n⟩ => by
        cases fuel with
        | zero => rfl
        | succ f =>
          dsimp only [beval]
          by_cases hn : n < cap
          · simp only [hn, ↓reduceIte]
            cases h1 : beval f cap cg n with | mk o1 f1 => cases o1 <;> simp [h1]
          · simp [hn]
  | prec cf cg ihf ihg =>
    exact (computable_beval_prec (fun f c v => beval f c cf v) (fun f c v => beval f c cg v) ihf ihg).of_eq
      fun ⟨⟨fuel, cap⟩, n⟩ => by
        cases fuel with
        | zero => rfl
        | succ f =>
          dsimp only [beval]
          by_cases hn : n < cap
          · simp only [hn, ↓reduceIte]
            cases h1 : bsqrt f n with
            | mk os f1 =>
              cases os with
              | none => simp [h1]
              | some s =>
                cases h2 : beval f1 cap cf n.unpair.1 with
                | mk oa f2 => cases oa <;> simp [h1, h2]
          · simp [hn]
  | rfind' cf ihf =>
    exact (computable_beval_rfind (fun f c v => beval f c cf v) ihf).of_eq
      fun ⟨⟨fuel, cap⟩, n⟩ => by
        cases fuel with
        | zero => rfl
        | succ f =>
          dsimp only [beval]
          by_cases hn : n < cap
          · simp only [hn, ↓reduceIte]
            cases h1 : bsqrt f n with | mk os f1 => cases os <;> simp [h1]
          · simp [hn]

theorem beval_none_fuel_zero (c : Code) :
    ∀ fuel cap n, (beval fuel cap c n).1 = none → (beval fuel cap c n).2 = 0 := by
  have hprec0 : ∀ (evalG : ℕ → ℕ → ℕ → Option ℕ × ℕ) cap a m s f y acc,
      (bevalPrecLoop evalG cap a m s f y acc).1 = none →
      (bevalPrecLoop evalG cap a m s f y acc).2 = 0 := by
    intro evalG cap a m s; induction s with
    | zero =>
      intro f y acc h; unfold bevalPrecLoop at h ⊢
      by_cases hlt : y < m
      · simp [hlt]
      · simp [hlt] at h
    | succ s ih =>
      intro f y acc h; unfold bevalPrecLoop at h ⊢
      by_cases hlt : y < m
      · simp only [hlt, ↓reduceIte] at h ⊢
        cases f with
        | zero => rfl
        | succ f' =>
          dsimp only at h ⊢
          by_cases hp1 : Nat.pair y acc < cap
          · by_cases hp2 : Nat.pair a (Nat.pair y acc) < cap
            · simp only [hp1, hp2, ↓reduceIte] at h ⊢
              cases hg : evalG f' cap (Nat.pair a (Nat.pair y acc)) with
              | mk o f'' =>
                rw [hg] at h; cases o with
                | none => rfl
                | some acc' => exact ih f'' (y + 1) acc' h
            · simp [hp1, hp2]
          · simp [hp1]
      · simp [hlt] at h
  have hrfind0 : ∀ (evalF : ℕ → ℕ → ℕ → Option ℕ × ℕ) cap a s f m,
      (bevalRfindLoop evalF cap a s f m).1 = none →
      (bevalRfindLoop evalF cap a s f m).2 = 0 := by
    intro evalF cap a s; induction s with
    | zero => intro _ _ _; rfl
    | succ s ih =>
      intro f m h; unfold bevalRfindLoop at h ⊢
      cases f with
      | zero => rfl
      | succ f' =>
        dsimp only at h ⊢
        by_cases hm : m < cap
        · by_cases hp : Nat.pair a m < cap
          · simp only [hm, hp, ↓reduceIte] at h ⊢
            cases hf : evalF f' cap (Nat.pair a m) with
            | mk o f'' =>
              rw [hf] at h; cases o with
              | none => rfl
              | some x =>
                dsimp only at h ⊢
                by_cases hx : x = 0
                · simp [hx] at h
                · simp only [hx, ↓reduceIte] at h ⊢; exact ih f'' (m + 1) h
          · simp [hm, hp]
        · simp [hm]
  induction c with
  | zero =>
    intro fuel cap n h; cases fuel with
    | zero => rfl
    | succ f => by_cases hn : n < cap <;> simp [beval, hn] at h ⊢
  | succ =>
    intro fuel cap n h; cases fuel with
    | zero => rfl
    | succ f =>
      by_cases hn : n < cap
      · by_cases h1 : n + 1 < cap <;> simp [beval, hn, h1] at h ⊢
      · simp [beval, hn]
  | left =>
    intro fuel cap n h; cases fuel with
    | zero => rfl
    | succ f =>
      by_cases hn : n < cap
      · simp only [beval, hn, ↓reduceIte] at h ⊢
        cases hs : bsqrt f n with | mk o f1 => rw [hs] at h; cases o <;> simp_all
      · simp [beval, hn]
  | right =>
    intro fuel cap n h; cases fuel with
    | zero => rfl
    | succ f =>
      by_cases hn : n < cap
      · simp only [beval, hn, ↓reduceIte] at h ⊢
        cases hs : bsqrt f n with | mk o f1 => rw [hs] at h; cases o <;> simp_all
      · simp [beval, hn]
  | pair cf cg _ _ =>
    intro fuel cap n h; cases fuel with
    | zero => rfl
    | succ f =>
      by_cases hn : n < cap
      · simp only [beval, hn, ↓reduceIte] at h ⊢
        cases h1 : beval f cap cf n with
        | mk ox f1 =>
          rw [h1] at h; cases ox with
          | none => rfl
          | some x =>
            dsimp only at h ⊢
            cases h2 : beval f1 cap cg n with
            | mk oy f2 =>
              rw [h2] at h; cases oy with
              | none => rfl
              | some y =>
                dsimp only at h ⊢
                by_cases hz : Nat.pair x y < cap <;> simp [hz] at h ⊢
      · simp [beval, hn]
  | comp cf cg ihf _ =>
    intro fuel cap n h; cases fuel with
    | zero => rfl
    | succ f =>
      by_cases hn : n < cap
      · simp only [beval, hn, ↓reduceIte] at h ⊢
        cases h1 : beval f cap cg n with
        | mk ox f1 =>
          rw [h1] at h; cases ox with
          | none => rfl
          | some x => exact ihf f1 cap x h
      · simp [beval, hn]
  | prec cf cg _ _ =>
    intro fuel cap n h; cases fuel with
    | zero => rfl
    | succ f =>
      by_cases hn : n < cap
      · simp only [beval, hn, ↓reduceIte] at h ⊢
        cases hs : bsqrt f n with
        | mk os f1 =>
          rw [hs] at h; cases os with
          | none => rfl
          | some s =>
            dsimp only at h ⊢
            cases hf : beval f1 cap cf n.unpair.1 with
            | mk oa f2 =>
              rw [hf] at h; cases oa with
              | none => rfl
              | some acc0 => exact hprec0 _ cap n.unpair.1 n.unpair.2 f2 f2 0 acc0 h
      · simp [beval, hn]
  | rfind' cf _ =>
    intro fuel cap n h; cases fuel with
    | zero => rfl
    | succ f =>
      by_cases hn : n < cap
      · simp only [beval, hn, ↓reduceIte] at h ⊢
        cases hs : bsqrt f n with
        | mk os f1 =>
          rw [hs] at h; cases os with
          | none => rfl
          | some s => exact hrfind0 _ cap n.unpair.1 f1 f1 n.unpair.2 h
      · simp [beval, hn]

end MinorDecomp

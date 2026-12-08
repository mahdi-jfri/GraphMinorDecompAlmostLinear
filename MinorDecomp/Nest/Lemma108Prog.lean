module

public import MinorDecomp.Nest.Lemma102Contract
public import MinorDecomp.Nest.Lemma108Prep
public import MinorDecomp.Surface.Lemma101Contracts
public import MinorDecomp.Crooked.AugAlgo
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The first entries of the program of Lemma 10.8

The program of Lemma 10.8 (`DiskSplitContract`) has five entries. This file writes the two that
need no part of the proof of Lemma 10.8.

* `l108M`: the entry of `m`. It calls the entry of the constant `D` of Lemma 10.7
  (`bandConstSpec`) and computes `m(p, B) = 512 (max (D p) p + (2B - 1)^2 + B)` (`lemma108M`),
  in time and memory `lemma108Tm D T_D (p, B)` (`l108M_meets`).
* `l108State`: the format of the states. A state is the standard encoding
  `encodeBankedCylinder cyl` of its banked cylinder, and nothing else.
* `l108Init`: the entry that sets up the root state. The root input is already the standard
  encoding of the root cylinder (`bankedRootRep`), so the entry copies it, in time and memory
  `lemma108Tinit (p, B) s = 50 s + 100` (`l108Init_meets`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## The entry of `m` -/

/-- The time and memory of the entry of `m`: `m(p, B)` (so that `m(p, B)` fits in a word), the
time of the entry of `D`, and a constant. -/
def lemma108Tm (D T_D : ℕ → ℕ) (pb : ℕ × ℕ) : ℕ :=
  lemma108M D pb.1 pb.2 + T_D pb.1 + 100

/-- The time of the entry of `m` is computable when `D` and the time of its entry are. -/
theorem lemma108Tm_computable {D T_D : ℕ → ℕ} (hD : Computable D) (hT : Computable T_D) :
    Computable (lemma108Tm D T_D) := by
  have h1 : Computable (fun pb : ℕ × ℕ => lemma108M D pb.1 pb.2) :=
    (lemma108M_computable hD).comp Computable.fst Computable.snd
  have h2 : Computable (fun pb : ℕ × ℕ => T_D pb.1) := hT.comp Computable.fst
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp h1 h2) (Computable.const 100)

/-- Compute `m(p, B)`: call the entry of `D` on the block at `hp`, which writes `D p` at `hp`,
and overwrite it with `512 (max (D p) p + (2B - 1)^2 + B)`. Here `d + (p - d)` is `max d p`. -/
wram_def l108M (dP : ℕ) (p, B, hp) {
  v := dP(p, hp)
  d := mem[hp]
  a := d + (p - d)
  b := 2 * B - 1
  mv := 512 * (a + b * b + B)
  mem[hp] := mv
  return v
}

/-- **The entry of `m`** meets `mEntrySpec` for `m = lemma108M D`, when the entry of `D` meets
`bandConstSpec`. -/
theorem l108M_meets {w : ℕ} {prog : Program} {f dP : ℕ} {D T_D : ℕ → ℕ}
    (hproc : prog.procs[f]? = some (l108M dP))
    (hD : Meets w prog dP (bandConstSpec w D T_D)) :
    Meets w prog f (mEntrySpec w (lemma108M D) (lemma108Tm D T_D)) := by
  sep_enter ⟨p, B, rem⟩ with hp5 hB2 hfit
  have hTm : lemma108Tm D T_D (p, B) = lemma108M D p B + T_D p + 100 := rfl
  have hM : lemma108M D p B = 512 * (max (D p) p + (2 * B - 1) * (2 * B - 1) + B) := rfl
  have hDle : D p ≤ lemma108M D p B := by rw [hM]; have := le_max_left (D p) p; wr_omega
  sep_apply (show Assn.free hp (lemma108Tm D T_D (p, B) + rem) =
      Assn.free hp (T_D p + (rem + (lemma108M D p B + 100))) by congr 1; wr_omega)
  have hDw : D p < 2 ^ w := by wr_omega
  sep_step from (p, rem + (lemma108M D p B + 100)) with hv1 hv2
  sep_step
  sep_step
  sep_step
  sep_step
  obtain rfl : mv = lemma108M D p B := by
    rw [hmv, ha, hb, hM, show D p + (p - D p) = max (D p) p by wr_omega]
  sep_step
  rw [Assn.free_add']
  sep_step

/-! ## The format of the states and the entry that sets up the root state -/

/-- The format of the states of the program of Lemma 10.8: the standard encoding of the banked
cylinder. -/
def l108State : StateFormat where
  rep := fun _ _ _ _ cyl stEnc => stEnc = encodeBankedCylinder cyl
  std := fun _ _ _ _ _ => rfl

/-- The time and memory of the entry that sets up the root state: linear in the size. -/
def lemma108Tinit (_pb : ℕ × ℕ) (s : ℕ) : ℕ :=
  50 * s + 100

/-- The time of the entry that sets up the root state is linear. -/
theorem lemma108Tinit_linear : LinearCost lemma108Tinit :=
  ⟨fun _ => 100, Computable.const 100, fun _ s => by show 50 * s + 100 ≤ 100 * (s + 1); wr_omega⟩

/-- Set up the root state: write the pointer `hp + 2` and the length of the input at `hp` and
`hp + 1`, and copy the input to `hp + 2`. -/
wram_def l108Init (copyP : ℕ) (p, B, t0, inPtr, len, hp) {
  st := hp + 2
  mem[hp] := st
  mem[hp + 1] := len
  e := copyP(inPtr, st, len)
  return e
}

/-- **The entry that sets up the root state** meets `initEntrySpec` for the root format
`bankedRootRep` and the state format `l108State`, when `copyP` is `copyAugWords`. -/
theorem l108Init_meets {w : ℕ} {prog : Program} {f copyP : ℕ} {m : ℕ → ℕ → ℕ}
    (hproc : prog.procs[f]? = some (l108Init copyP))
    (hcopy : Meets w prog copyP
      ((copyAugWordsSpec w).withCost fun x _ => copyAugWordsCost x.1.length)) :
    Meets w prog f (initEntrySpec w m lemma108Tinit (bankedRootRep m) l108State.rep) := by
  sep_enter ⟨p, B, S, cyl₀, inEnc, rem⟩ with hp5 hB2 hS hroot hinfit hfit
  -- root input already satisfies the state format
  have hstRep : l108State.rep p B (m p B ^ (3 * B - 2)) S cyl₀ inEnc := hroot
  have hT : lemma108Tinit (p, B) (S.size + inEnc.length) = 50 * (S.size + inEnc.length) + 100 :=
    rfl
  wr_set R := 50 * (S.size + inEnc.length) + 100 - 2 - inEnc.length with hR
  sep_apply (show Assn.free hp (lemma108Tinit (p, B) (S.size + inEnc.length) + rem) =
      (hp ↦ 0) * ((hp + 1 ↦ 0) * (Assn.free (hp + 2) (inEnc.length + 0) *
        Assn.free (hp + 2 + (inEnc.length + 0)) (rem + R))) by
    rw [hT, show 50 * (S.size + inEnc.length) + 100 + rem =
      (inEnc.length + 0 + (rem + R)) + 1 + 1 by wr_omega, Assn.free_succ, Assn.free_succ,
      Assn.free_add'])
  sep_step
  sep_step
  sep_step
  sep_apply (show Assn.free (hp + 2) (inEnc.length + 0) =
      Assn.tank (hp + 2) (inEnc.length + 0) * $ (-((inEnc.length + 0 : ℕ) : ℤ)) by
    rw [Assn.tank, mul_assoc, Assn.credits_mul_credits_neg, mul_one])
  sep_step from (inEnc, 0) with he
  subst he
  sep_apply (show Assn.tank (hp + 2 + inEnc.length) 0 = 1 by simp [Assn.tank])
  rw [Nat.add_zero, Assn.free_add']
  sep_step
  simp only [Nat.sub_self, Assn.block_zero, one_mul]
  calc _ ≤ Assn.gc * Assn.gc := Assn.mul_le_mul_of_le
        (Assn.credits_le_gc (by rw [hT]; unfold copyAugWordsCost; push_cast; wr_omega))
        (le_trans (Assn.free_le_block _ _) (Assn.noDebt_block _ _))
    _ = Assn.gc := Assn.gc_mul_gc

end

end MinorDecomp

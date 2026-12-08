module

public import MinorDecomp.Drivers.BandConst
public import MinorDecomp.Drivers.Contracts
public import MinorDecomp.Folio.PartrecEntries
public import MinorDecomp.Wall.Lemma131
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The entry of the height of Lemma 13.1

`Lemma131Contract` asks for an entry that computes the height `Q(p, σ) = wallStateHeight p σ` of
Lemma 13.1 ("compute a height `Q(p, σ)`") in a computable time `T_Q (p, σ)`
(`wallHeightSpec`). The height is a computable function, but a very fast growing one, so the
program does not compute it by a formula. It uses the evaluator of computable functions of
`exists_bandConst_of_computable` (`Drivers/BandConst.lean`), which computes `D x` for a fixed
computable `D : ℕ → ℕ` in a computable time `T_D x`.

The evaluator takes one number. So the procedure `l131HeightProc` first pairs `p` and `σ` into
`Nat.pair p σ` (`wramPair`), then evaluates `l131HeightOfPair`, which unpairs its input and returns
the height. Its time is `T_D (Nat.pair p σ)`, plus `Nat.pair p σ + 100` for the pairing and the
calls. The extra `Nat.pair p σ` in the time also shows that `Nat.pair p σ` is a word.

The main result is `l131Height_algo`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- The height of Lemma 13.1 as a function of the pair `Nat.pair p σ`. -/
def l131HeightOfPair (n : ℕ) : ℕ :=
  wallStateHeight n.unpair.1 n.unpair.2

theorem l131HeightOfPair_computable : Computable l131HeightOfPair :=
  wallStateHeight_computable.comp Computable.unpair

/-- Pair `p` and `σ`, then evaluate `l131HeightOfPair` at `hp`. -/
wram_def l131HeightProc (pairP constP : ℕ) (p, σ, hp) {
  n := pairP(p, σ)
  v := constP(n, hp)
  return v
}

/-- The time and memory of `l131HeightProc`, from the time and memory `T_D` of the evaluator. -/
def l131HeightCost (T_D : ℕ → ℕ) (x : ℕ × ℕ) : ℕ :=
  T_D (Nat.pair x.1 x.2) + Nat.pair x.1 x.2 + 100

end

private lemma c1h_free2 (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma c1h_free_split (a k n r : ℕ) :
    Assn.free a (k + n + 100 + r) = Assn.free a (k + r) * Assn.free (a + (k + r)) (n + 100) := by
  rw [show k + n + 100 + r = (k + r) + (n + 100) by wr_omega, c1h_free2]

/-- `l131HeightProc` meets `wallHeightSpec`, given the pairing and the evaluator of
`l131HeightOfPair`. -/
public theorem l131HeightProc_meets {w : ℕ} {p : Program} {f pairP constP : ℕ} {T_D : ℕ → ℕ}
    (hproc : p.procs[f]? = some (l131HeightProc pairP constP))
    (hPair : Meets w p pairP (wramPairSpec w))
    (hConst : Meets w p constP (bandConstSpec w l131HeightOfPair T_D)) :
    Meets w p f (wallHeightSpec w (l131HeightCost T_D)) := by
  sep_enter ⟨q, σ, rem⟩ with h5 h10 hQ hfit
  dsimp only [l131HeightCost] at hfit ⊢
  have hn5 : 5 ≤ Nat.pair q σ := le_trans h5 (Nat.left_le_pair q σ)
  have hD : l131HeightOfPair (Nat.pair q σ) = wallStateHeight q σ := by
    simp [l131HeightOfPair, Nat.unpair_pair]
  sep_apply (c1h_free_split hp (T_D (Nat.pair q σ)) (Nat.pair q σ) rem)
  sep_step from (q, σ)
  sep_step from (Nat.pair q σ, rem)
  sep_step
  dsimp only [l131HeightCost]
  wr_omega

/-- The time `l131HeightCost T_D` is computable when `T_D` is. -/
theorem l131HeightCost_computable {T_D : ℕ → ℕ} (hT : Computable T_D) :
    Computable (l131HeightCost T_D) := by
  have hpair : Computable fun x : ℕ × ℕ => Nat.pair x.1 x.2 :=
    Primrec₂.natPair.to_comp.comp Computable.fst Computable.snd
  show Computable fun x : ℕ × ℕ => T_D (Nat.pair x.1 x.2) + Nat.pair x.1 x.2 + 100
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp (hT.comp hpair) hpair)
    (Computable.const 100)

/-- **The entry of the height of Lemma 13.1.** There are a computable time `T_Q` and one
deterministic module whose entry meets `wallHeightSpec w T_Q` at every word size `w`. The module
is the evaluator of `l131HeightOfPair` (`exists_bandConst_of_computable`, names `"c1q." ++ _`),
`wramPair` and `l131HeightProc`. -/
public theorem l131Height_algo :
    ∃ (T_Q : ℕ × ℕ → ℕ), Computable T_Q ∧ ∃ (m : Module String) (entry : String),
      m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx entry) (wallHeightSpec w T_Q) := by
  obtain ⟨T_D, hT_D, mC, eC, hNoRand, hNodup, -, hMeets⟩ :=
    exists_bandConst_of_computable l131HeightOfPair_computable
  let mC' := renameModule (fun s => "c1q." ++ s) mC
  let mTop : Module String := ⟨[("c1h.pair", fun _ => wramPair),
    ("c1h.height", fun idx => l131HeightProc (idx "c1h.pair") (idx ("c1q." ++ eC)))]⟩
  let mH : Module String := ⟨mTop.procs ++ mC'.procs⟩
  have hTopNoRand : mTop.NoRand := Module.noRand_of_check fun _ => rfl
  have hInj : Function.Injective (fun s : String => "c1q." ++ s) :=
    fun a b h => by simpa using h
  refine ⟨l131HeightCost T_D, l131HeightCost_computable hT_D, mH, "c1h.height", ?_, ?_,
    by simp [mH, mTop, Module.names], ?_⟩
  · intro q hq idx
    simp only [mH, List.mem_append] at hq
    rcases hq with hq | hq
    · exact hTopNoRand q hq idx
    · exact renameModule_noRand _ hNoRand q hq idx
  · have hnames : mH.names = ["c1h.pair", "c1h.height"] ++ mC'.names := by
      simp [mH, mTop, Module.names]
    rw [hnames, List.nodup_append]
    refine ⟨by decide, renameModule_names_nodup hInj hNodup, ?_⟩
    intro a ha b hb hab
    rw [renameModule_names, List.mem_map] at hb
    obtain ⟨s, -, rfl⟩ := hb
    have h4 := congrArg (fun s : String => s.toList.take 4) hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp [String.toList_append] at h4
  · intro w p idx hpl
    have hpC : mC'.Placed p idx := fun n b hq => hpl n b (by simp [mH, hq])
    exact l131HeightProc_meets
      (hpl.get (n := "c1h.height")
        (b := fun idx => l131HeightProc (idx "c1h.pair") (idx ("c1q." ++ eC))) (by simp [mH, mTop]))
      (wramPair_meets (hpl.get (n := "c1h.pair") (b := fun _ => wramPair) (by simp [mH, mTop])))
      (hMeets w p _ (placed_of_renameModule hpC))

end MinorDecomp.Wall

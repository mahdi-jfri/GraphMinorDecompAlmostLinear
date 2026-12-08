/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGluePiece
public import MinorDecomp.Nest.BandAlgoLetterCrossDet
public import MinorDecomp.Nest.BandAlgoPasteProcs
import MinorDecomp.Nest.BandAlgoGlueMap
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Shared Stage (e) Peel & Wrapper Helpers (`BandAlgoLetterRunHostPeel`)

Collects the pure, separation-logic, and `Meets`-adaptation helpers shared across both the handle
and crosscap Stage (e) host procedures (`*RunHostPeelNear`, `*RunHostPeelFar`, `*RunHostDoPeel*`,
`*RunHostDoEmit*`):

- `letterRunHost_meets_adapt`: generic `Meets` adaptation lemma.
- `letterRunHost_free_split_le`, `letterRunHost_free_le_block`, `letterRunHost_block_merge`,
  `letterRunHost_pair_block`, `letterRunHost_pad_le_block`, `letterRunHost_peel_pack_block`:
  buffer splitting and block folding for peel slices.
- `letterRunHost_peel_F_le`, `letterRunHost_peel_kept_len`, `letterRunHost_flags_len`,
  `letterRunHost_peel_enc_len`: size/length facts for `lcPeelDet`.
- `letterRunHost_peel_tabs_to_tab`, `letterRunHost_peel3F_split`, `letterRunHost_peel3F_fold`,
  `letterRunHost_peel4F_split`, `letterRunHost_peel4F_fold`: shared pre/post buffer rewrites for
  all four near/far host peel procedures.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

public section

/-- Adapt a `Meets` proof across specification/ghost-input change. -/
theorem letterRunHost_meets_adapt {α β : Type} {w : ℕ} {p : Program} {fn : ℕ}
    {S : Spec α} {S' : Spec β} (hS : Meets w p fn S)
    (H : ∀ y args h c, S'.pre y args h c →
      ∃ x, S.pre x args h c ∧ ∀ v, S.post x args v ≤ S'.post y args v) :
    Meets w p fn S' := by
  obtain ⟨body, hproc, ht⟩ := hS
  refine ⟨body, hproc, fun y args st ω h hf c hp hd hin hok hw => ?_⟩
  obtain ⟨hρ, hp⟩ := Assn.pure_mul_apply.mp hp
  obtain ⟨x, hx, hpost⟩ := H y args h c hp
  obtain ⟨o, st', k, h', c', hrun, hq, rest⟩ :=
    ht x args st ω h hf c (Assn.pure_mul_apply.mpr ⟨hρ, hx⟩) hd hin hok hw
  exact ⟨o, st', k, h', c', hrun, Assn.mul_le_mul_of_le (hpost _) le_rfl _ _ hq, rest⟩

theorem letterRunHost_getElem_eq_getD {l : List ℕ} {i v : ℕ} (hi : i < l.length)
    (h : l.getD i 0 = v) : l[i]'hi = v := by
  rwa [List.getD_eq_getElem _ _ hi] at h

theorem letterRunHost_free_split_le (p a b : ℕ) (h : a ≤ b) :
    Assn.free p b = Assn.free p a * Assn.free (p + a) (b - a) := by
  conv_lhs => rw [show b = a + (b - a) by wr_omega]
  exact Assn.free_add p a (b - a)

theorem letterRunHost_free_le_block (p n : ℕ) : Assn.free p n ≤ Assn.block p n :=
  Assn.list_le_block (a := p) (l := List.replicate n 0) List.length_replicate

theorem letterRunHost_block_merge (p a b : ℕ) {q : ℕ} (hq : q = p + a) :
    Assn.block p a * Assn.block q b = Assn.block p (a + b) := by
  subst hq; exact (Assn.block_add p a b).symm

theorem letterRunHost_pair_block {a n F : ℕ} (hle : n ≤ F) :
    Assn.block a n * Assn.block (a + n) (F - n) = Assn.block a F := by
  rw [← Assn.block_add]; congr 1; wr_omega

theorem letterRunHost_pad_le_block {a : ℕ} {l : List ℕ} {cap : ℕ} (h : l.length ≤ cap) :
    Assn.list a l * Assn.list (a + l.length) (List.replicate (cap - l.length) 0) ≤
    Assn.block a cap := by
  rw [← Assn.list_append]
  exact Assn.list_le_block (by rw [List.length_append, List.length_replicate]; wr_omega)

theorem letterRunHost_free_to_tank (p F : ℕ) :
    Assn.free p (F + F) = Assn.tank p (F + F + 0) * $ (-((F + F : ℕ) : ℤ)) := by
  rw [Nat.add_zero, Assn.tank, mul_assoc, Assn.credits_mul_credits_neg, mul_one]

theorem letterRunHost_tank_zero (p : ℕ) : Assn.tank p 0 = 1 := by
  simp [Assn.tank, Assn.free]

theorem letterRunHost_enc_tail_le_block {p F fF encL : ℕ} (hEnc : encL = 1 + 4 * fF) :
    Assn.free (p + (1 + 4 * fF)) (1 + 4 * F - (1 + 4 * fF)) ≤
    Assn.block (p + encL) (1 + 4 * F - encL) := by
  rw [hEnc]; exact letterRunHost_free_le_block _ _

theorem letterRunHost_peel_F_le (M : NodeMap) (C : List (Fin M.F)) (f : Fin M.F) :
    (lcPeelDet M C f).1.F ≤ M.F := by
  unfold lcPeelDet; dsimp only [concretePeelMap, keptFlagsBySide]
  calc ((List.finRange M.F).filter _).length ≤ (List.finRange M.F).length :=
        List.length_filter_le _ _
    _ = M.F := List.length_finRange

theorem letterRunHost_peel_kept_len (M : NodeMap) (C : List (Fin M.F)) (f : Fin M.F) :
    ((keptFlagsBySide M.toMap (lcPeelDet M C f).2.1).map Fin.val).length =
      (lcPeelDet M C f).1.F := by
  simp [lcPeelDet, concretePeelMap]

theorem letterRunHost_flags_len (M : NodeMap) (Φ : List ℕ) (hΦ : ∀ z ∈ Φ, z < M.F) :
    (lcFlagsFin M Φ).length = Φ.length := by
  induction Φ with
  | nil => simp [lcFlagsFin]
  | cons a tl _ =>
    simp [lcFlagsFin, hΦ a (by simp)]
    exact fun z hz => hΦ z (by simp [hz])

theorem letterRunHost_peel_enc_len (M : NodeMap) : M.encode.length = 1 + 4 * M.F := by
  simp [NodeMap.encode, Map.encode]; wr_omega

theorem letterRunHost_peel_tabs_to_tab (p0 p1 p2 pL : ℕ) (M : NodeMap) :
    Assn.list p0 (mapT0Table M.toMap) * Assn.list p1 (mapT1Table M.toMap) *
    Assn.list p2 (mapT2Table M.toMap) * Assn.list pL (nodeMapLabEnc M) =
    Assn.list p0 (tab M.F M.t0N) * Assn.list p1 (tab M.F M.t1N) *
    Assn.list p2 (tab M.F M.t2N) * Assn.list pL (tab M.F M.labN) := by
  rw [mapT0Table_eq_tab, mapT1Table_eq_tab, mapT2Table_eq_tab]; rfl

theorem letterRunHost_peel3F_split (p F : ℕ) :
    Assn.free p (3 * F) = Assn.free p F * Assn.free (p + F) F * Assn.free (p + F + F) F := by
  rw [show 3 * F = F + F + F by wr_omega, Assn.free_add', Assn.free_add', ← Nat.add_assoc]

theorem letterRunHost_peel4F_split (p F : ℕ) :
    Assn.free p (4 * F) =
      Assn.free p F * Assn.free (p + F) F * Assn.free (p + F + F) F *
      Assn.free (p + F + F + F) F := by
  rw [show 4 * F = F + F + F + F by wr_omega, Assn.free_add', Assn.free_add', Assn.free_add',
    ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]

theorem letterRunHost_peel3F_fold {p : ℕ} (M : NodeMap) (C : List (Fin M.F)) (f : Fin M.F) :
    let pl := lcPeelDet M C f
    Assn.list p (cycleMarkArray M.toMap C) *
    Assn.list (p + M.F) ((keptFlagsBySide M.toMap pl.2.1).map Fin.val) *
    Assn.free (p + M.F + pl.1.F) (M.F - pl.1.F) *
    Assn.list (p + M.F + M.F) (tab pl.1.F pl.1.t2N) *
    Assn.free (p + M.F + M.F + pl.1.F) (M.F - pl.1.F) ≤
    Assn.block p (3 * M.F) := by
  intro pl
  have hle := letterRunHost_peel_F_le M C f
  calc _ ≤ Assn.block p M.F *
        (Assn.block (p + M.F) pl.1.F * Assn.block (p + M.F + pl.1.F) (M.F - pl.1.F)) *
        (Assn.block (p + M.F + M.F) pl.1.F * Assn.block (p + M.F + M.F + pl.1.F) (M.F - pl.1.F)) := by
        simp only [← mul_assoc]
        gcongr
        · exact Assn.list_le_block (by simp [cycleMarkArray])
        · exact Assn.list_le_block (letterRunHost_peel_kept_len M C f)
        · exact letterRunHost_free_le_block _ _
        · exact Assn.list_le_block (surf_length_tab _ _)
        · exact letterRunHost_free_le_block _ _
    _ = Assn.block p (3 * M.F) := by
        rw [letterRunHost_pair_block hle, letterRunHost_pair_block hle,
          letterRunHost_block_merge p M.F M.F rfl,
          letterRunHost_block_merge p (M.F + M.F) M.F (by wr_omega)]
        congr 1; wr_omega

theorem letterRunHost_peel4F_fold {p : ℕ} (M : NodeMap) (C : List (Fin M.F)) (f : Fin M.F) :
    let pl := lcPeelDet M C f
    Assn.list p (cycleMarkArray M.toMap C) *
    Assn.list (p + M.F) ((keptFlagsBySide M.toMap pl.2.1).map Fin.val) *
    Assn.free (p + M.F + pl.1.F) (M.F - pl.1.F) *
    Assn.list (p + M.F + M.F) (tab pl.1.F pl.1.t2N) *
    Assn.free (p + M.F + M.F + pl.1.F) (M.F - pl.1.F) *
    Assn.list (p + M.F + M.F + M.F) (tab pl.1.F pl.1.labN) *
    Assn.free (p + M.F + M.F + M.F + pl.1.F) (M.F - pl.1.F) ≤
    Assn.block p (4 * M.F) := by
  intro pl
  have hle := letterRunHost_peel_F_le M C f
  calc _ ≤ Assn.block p (3 * M.F) *
        (Assn.block (p + M.F + M.F + M.F) pl.1.F *
          Assn.block (p + M.F + M.F + M.F + pl.1.F) (M.F - pl.1.F)) := by
        rw [mul_assoc _ (Assn.list (p + M.F + M.F + M.F) _)]
        gcongr
        · exact letterRunHost_peel3F_fold (p := p) M C f
        · exact Assn.list_le_block (surf_length_tab _ _)
        · exact letterRunHost_free_le_block _ _
    _ = Assn.block p (4 * M.F) := by
        rw [letterRunHost_pair_block hle,
          letterRunHost_block_merge p (3 * M.F) M.F (by wr_omega)]
        congr 1; wr_omega

/-- Pack the 5 output lists of a far-peel slice together with their trailing blocks and scratch
(`scrMul * S`) into `Assn.block p ((10 + scrMul) * S)`. -/
theorem letterRunHost_peel_pack_block (p S F fF encL scrMul : ℕ) (l1 l2 l3 l4 l5 : List ℕ)
    (h1 : l1.length = F) (h2 : l2.length = F) (h3 : l3.length = fF) (h4 : l4.length = fF)
    (h5 : l5.length = encL) (hFS : F ≤ S) (hfF : fF ≤ F) (hEnc : encL ≤ 5 * S) :
    Assn.list p l1 * Assn.list (p + 2 * S) l2 * Assn.list (p + 3 * S) l3 *
    Assn.list (p + 4 * S) l4 * Assn.list (p + 5 * S) l5 *
    (Assn.block (p + F) (2 * S - F) * Assn.block (p + 2 * S + F) (S - F) *
     Assn.block (p + 3 * S + fF) (S - fF) * Assn.block (p + 4 * S + fF) (S - fF) *
     Assn.block (p + 5 * S + encL) (5 * S - encL) * Assn.block (p + 10 * S) (scrMul * S)) ≤
    Assn.block p ((10 + scrMul) * S) := by
  calc _ ≤ (Assn.block p F * Assn.block (p + F) (2 * S - F)) *
        (Assn.block (p + 2 * S) F * Assn.block (p + 2 * S + F) (S - F)) *
        (Assn.block (p + 3 * S) fF * Assn.block (p + 3 * S + fF) (S - fF)) *
        (Assn.block (p + 4 * S) fF * Assn.block (p + 4 * S + fF) (S - fF)) *
        (Assn.block (p + 5 * S) encL * Assn.block (p + 5 * S + encL) (5 * S - encL)) *
        Assn.block (p + 10 * S) (scrMul * S) := by
        have h : ∀ (a1 b1 c1 d1 e1 a2 b2 c2 d2 e2 f : Assn),
            a1 * b1 * c1 * d1 * e1 * (a2 * b2 * c2 * d2 * e2 * f) =
            (a1 * a2) * (b1 * b2) * (c1 * c2) * (d1 * d2) * (e1 * e2) * f :=
          fun _ _ _ _ _ _ _ _ _ _ _ => by ac_rfl
        rw [h]
        gcongr
        · exact Assn.list_le_block h1
        · exact Assn.list_le_block h2
        · exact Assn.list_le_block h3
        · exact Assn.list_le_block h4
        · exact Assn.list_le_block h5
    _ = Assn.block p ((10 + scrMul) * S) := by
        rw [letterRunHost_block_merge p F (2 * S - F) rfl, show F + (2 * S - F) = 2 * S by wr_omega,
          letterRunHost_block_merge (p + 2 * S) F (S - F) rfl, show F + (S - F) = S by wr_omega,
          letterRunHost_block_merge (p + 3 * S) fF (S - fF) rfl, show fF + (S - fF) = S by wr_omega,
          letterRunHost_block_merge (p + 4 * S) fF (S - fF) rfl, show fF + (S - fF) = S by wr_omega,
          letterRunHost_block_merge (p + 5 * S) encL (5 * S - encL) rfl,
          show encL + (5 * S - encL) = 5 * S by wr_omega,
          letterRunHost_block_merge p (2 * S) S rfl,
          letterRunHost_block_merge p (2 * S + S) S (by wr_omega),
          letterRunHost_block_merge p (2 * S + S + S) S (by wr_omega),
          letterRunHost_block_merge p (2 * S + S + S + S) (5 * S) (by wr_omega),
          letterRunHost_block_merge p (2 * S + S + S + S + 5 * S) (scrMul * S) (by wr_omega)]
        congr 1; rw [Nat.add_mul]; wr_omega

end

end MinorDecomp

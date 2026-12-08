module

public import MinorDecomp.Drivers.PlanarAnswer
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Decompose on a planar-target miss

At the forcing width the width test must give bags. The decomposition
encoding then needs only those bags, their tree, and one empty drawing
tag per bag.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Compose the width test and answer writer, replacing the width-test header
with the pointer and length of the tagged answer. -/
wram_def decomposePlanar (widthP writeP : ℕ) (k, a, len, h) {
  out := widthP(k, a, len, h)
  td := mem[h]
  words := mem[h + 1]
  answerLen := writeP(td, words, out)
  mem[h] := out
  mem[h + 1] := answerLen
  return out + answerLen
}

/-- Space reserved for the tagged answer after the width routine. -/
def decomposePlanarOutputSpace (C : ℕ → ℕ) (k N : ℕ) : ℕ :=
  (2 * C k + 2) * (N + 1)

/-- Specification of the successful-width branch in the proof of Theorem 2.1. -/
def decomposePlanarSpec (w : ℕ) (C : ℕ → ℕ) : Spec (Graph × Graph × ℕ) where
  pre := fun (H, G, r) args => ⨆ (a : ℕ) (h : ℕ),
    let k := planarForcingBound H.n
    let budget := C k * (G.size + 1) + decomposePlanarOutputSpace C k G.size
    ⌜args = [k, a, G.encode.length, h] ∧ H.IsSimple ∧ H.EmbedsIn 2 True ∧
      ¬ H.HasMinor G ∧ G.IsSimple ∧ 2 < 2 ^ w ∧ k < 2 ^ w ∧
      a + G.encode.length < 2 ^ w ∧ h + budget + r < 2 ^ w⌝ *
    Assn.list a G.encode * Assn.free h (budget + r)
  post := fun (H, G, r) args v =>
    ⨆ (a : ℕ) (h : ℕ) (out : ℕ) (words : List ℕ),
    let k := planarForcingBound H.n
    let cap := decomposePlanarOutputSpace C k G.size
    ⌜args = [k, a, G.encode.length, h] ∧ h + 2 ≤ out ∧ v = out + words.length ∧
      v ≤ h + C k * (G.size + 1) + cap ∧ words.length ≤ cap ∧
      IsDecompositionAnswer H G (widthTestBound k) words⌝ *
    Assn.list a G.encode * (h ↦ out) * (h + 1 ↦ words.length) *
    Assn.block (h + 2) (out - (h + 2)) * Assn.list out words *
    Assn.free v (cap - words.length + r)

private theorem planarWidthBlock {h td used : ℕ} (xs : List ℕ)
    (hlo : h + 2 ≤ td) (hhi : td + xs.length ≤ used) :
    Assn.block (h + 2) (td - (h + 2)) * Assn.list td xs *
      Assn.block (td + xs.length) (used - (td + xs.length)) ≤
      Assn.block (h + 2) (used - (h + 2)) := by
  refine (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block rfl)) le_rfl).trans_eq ?_
  have ht : xs.length + (used - (td + xs.length)) = used - td := by wr_omega
  rw [mul_assoc, ← Assn.block_add, ht]
  have he := Assn.block_add (h + 2) (td - (h + 2)) (used - td)
  rw [Nat.add_sub_of_le hlo, show td - (h + 2) + (used - td) = used - (h + 2) by wr_omega] at he
  exact he.symm

private theorem planarAnswerBuffer (out : ℕ) (D : TreeDecomp) (tail : ℕ) :
    Assn.free out (D.encode.length + D.k + 2 + tail) =
    (out ↦ 0) * Assn.list (out + 1) (List.replicate D.encode.length 0) *
    (out + 1 + D.encode.length ↦ 0) *
    Assn.list (out + 1 + D.encode.length + 1) (List.replicate D.k 0) *
    Assn.free (out + (D.encode.length + D.k + 2)) tail := by
  rw [Assn.free_add' out]
  have h₁ : D.encode.length + D.k + 2 = 1 + (D.encode.length + (1 + D.k)) := by wr_omega
  rw [h₁, Assn.free_add', Assn.free_add' (out + 1),
    Assn.free_add' (out + 1 + D.encode.length)]
  simp only [show ∀ x, Assn.free x 1 = (x ↦ 0) by intro; simp [Assn.free_succ], mul_assoc]
  congr 2

/-- On a planar-target miss the linked width and output routines take time
linear in the represented graph size with a coefficient set by the width. -/
theorem decomposePlanar_meets {w : ℕ} {p : Program} {f widthP writeP : ℕ} {C : ℕ → ℕ}
    (hp : p.procs[f]? = some (decomposePlanar widthP writeP))
    (hwid : Meets w p widthP (widthTestSpec w C))
    (hwrite : Meets w p writeP ((writePlanarAnswerSpec w).withCost
      fun D _ => 17 * D.encode.length + 60)) :
    Meets w p f ((decomposePlanarSpec w C).withCost fun (H, G, _) _ =>
      (18 * C (planarForcingBound H.n) + 160) * (G.size + 1)) := by
  sep_enter ⟨H, G, r⟩ with hH hplan hmiss hG hw hk ha hspace
  let k := planarForcingBound H.n
  let cap := decomposePlanarOutputSpace C k G.size
  let budget := C k * (G.size + 1)
  have hspace' : h + (budget + cap) + r < 2 ^ w := hspace
  have hsplit : budget + cap + r = budget + (cap + r) := Nat.add_assoc ..
  rw [hsplit]
  sep_step from (k, G, cap + r) with hlo hhi hused hres
  obtain ⟨D, hD, htree, hbags⟩ := widthTest_planar_hit hH hplan hG.1 hmiss hres
  subst res
  simp only [widthTestWords] at hhi ⊢
  have hDlen : D.encode.length ≤ budget := by wr_omega
  have hlo' : h + 2 < 2 ^ w := by wr_omega
  have hLen : (1 :: (boundedBagAnswer D).encode).length = D.encode.length + D.k + 2 := by
    rw [boundedBagAnswer_words]
    simp
    wr_omega
  have hbuffer : D.encode.length + D.k + 2 ≤ cap := by
    have hh := boundedBagAnswer_length_le D G.size (C k) hDlen
    rw [hLen] at hh
    exact hh
  have hrem : cap + r = (D.encode.length + D.k + 2) +
      (cap - (D.encode.length + D.k + 2) + r) := by wr_omega
  rw [hrem]
  sep_apply planarAnswerBuffer out D (cap - (D.encode.length + D.k + 2) + r)
  sep_step
  sep_step
  sep_step from D
  sep_step
  sep_step
  sep_apply planarWidthBlock D.encode hlo hhi
  have hGood := boundedBagAnswer_correct htree hbags hmiss
  change answerLen = (1 :: (boundedBagAnswer D).encode).length at hanswerLen
  rw [hLen] at hanswerLen
  subst answerLen
  have hLen' : (boundedBagAnswer D).encode.length + 1 = D.encode.length + D.k + 2 := hLen
  rw [← hLen']
  have hwriteSize : (boundedBagAnswer D).encode.length + 1 ≤ cap := hLen'.symm ▸ hbuffer
  have hend : out + ((boundedBagAnswer D).encode.length + 1) ≤ h + budget + cap := by wr_omega
  have hcredits : (17 * D.encode.length + (budget + 100) : ℕ) ≤
      (18 * C (planarForcingBound H.n) + 160) * (G.size + 1) := by
    change _ ≤ (18 * C k + 160) * (G.size + 1)
    rw [Nat.add_mul, Nat.mul_assoc]
    change _ ≤ 18 * budget + 160 * (G.size + 1)
    wr_omega
  sep_run

end MinorDecomp

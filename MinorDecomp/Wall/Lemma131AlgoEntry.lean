module

public import MinorDecomp.Wall.Lemma131AlgoMain
public import MinorDecomp.Surface.Contract
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The entry of the program of Lemma 13.1 gives back its work area

The procedure `c1eMain` of the program of Lemma 13.1 (`lem:wall-state`, Section 13) of M.
Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026) throws its work area away: its spec `c1eMainSpec` ends with `Assn.gc`. The spec
`lemma131Spec` asks for the cells between the header at `hp` and the output back, as a block. This
file takes them back (`surf_meets_reclaim`).

The cells between `hp + 2` and the output lie in the free memory of the pre, so the pre owns them.
No part of the post owns them: the graph and wall words lie apart from the free memory in the pre,
and the header, the output and the free memory after the output lie at other places. The block
after the output is empty, since the output ends at the returned value. The main result is
`c1eEntry_meets`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep GraphMinor

@[expose] public section

/-- The witnesses of the post of `c1eMainSpec`: the places of the graph words, the wall words and
the free memory, and the place and words of the output. -/
structure C1eOut where
  /-- The place of the graph words. -/
  g : ℕ
  /-- The place of the wall words. -/
  wp : ℕ
  /-- The place of the free memory, where the header goes. -/
  h : ℕ
  /-- The place of the output. -/
  y : ℕ
  /-- The output words. -/
  out : List ℕ

/-- The post of `c1eMainSpec` for one witness `z`, without its garbage. -/
def c1ePostQ (c : ℕ × ℕ → ℕ) (idx : Lemma131Idx) (args : List ℕ) (v : ℕ) (z : C1eOut) : Assn :=
  ⌜args = [idx.p, idx.σ, z.g, idx.G.encode.length, z.wp, idx.wallEnc.length, z.h] ∧
      z.h + 2 ≤ z.y ∧ z.y + z.out.length = v ∧ v ≤ z.h + lemma131Cost c idx ∧
      IsLemma131Answer idx.G idx.p idx.σ idx.W z.out⌝ *
    (Assn.list z.g idx.G.encode * Assn.list z.wp idx.wallEnc * Assn.list z.h [z.y, z.out.length] *
      Assn.list z.y z.out * Assn.free v idx.rem)

/-- The cells that `c1eMainSpec` leaves out of its post: between the header and the output, and
between the output and the end `v`. -/
def c1eGap (z : C1eOut) (v : ℕ) : Set ℕ :=
  Set.Ico (z.h + 2) z.y ∪ Set.Ico (z.y + z.out.length) v

end

private theorem c1e_union_ne_none_left {h₁ h₂ : Heap} {a : ℕ} (h : h₁ a ≠ none) :
    (h₁.union h₂) a ≠ none := by
  rw [Heap.union_apply]
  cases h₁a : h₁ a with
  | none => exact absurd h₁a h
  | some v => simp

private theorem c1e_union_ne_none_right {h₁ h₂ : Heap} {a : ℕ} (h : h₂ a ≠ none) :
    (h₁.union h₂) a ≠ none := by
  rw [Heap.union_apply]
  cases h₁a : h₁ a with
  | none => simpa using h
  | some v => simp

/-- **`c1eMain` gives back the cells around its output**: its post owns the cells of `c1eGap`
again. -/
public theorem c1e_reclaim {w : ℕ} {c : ℕ × ℕ → ℕ} {p : Program} {f : ℕ}
    (hS : Meets w p f (c1eMainSpec w c)) :
    Meets w p f ⟨(c1eMainSpec w c).pre, fun x args v =>
      ⨆ z, c1ePostQ c x args v z * ⨆ m, Assn.cells (c1eGap z v) m⟩ := by
  refine surf_meets_reclaim hS (fun x args v => ?_) (fun x args h cr hpre v z h' c' hq => ?_)
  · dsimp only [c1eMainSpec]
    refine iSup_le fun g => iSup_le fun wp => iSup_le fun hh => iSup_le fun y =>
      iSup_le fun out => ?_
    refine Assn.mul_le_mul_of_le (Assn.le_iSup_of (⟨g, wp, hh, y, out⟩ : C1eOut)
      (le_of_eq ?_)) le_rfl
    simp only [c1ePostQ, mul_assoc]
  · dsimp only [c1eMainSpec, MinorDecomp.lemma131Spec] at hpre
    simp only [Assn.iSup_apply] at hpre
    obtain ⟨g0, wp0, h0, hX⟩ := hpre
    obtain ⟨h1, hB, c1, cB, -, rfl, -, hX1, -⟩ := hX
    obtain ⟨h2, hfr, c2, cfr, hd2, rfl, -, hX2, hfrL⟩ := hX1
    obtain ⟨h3, hWl, c3, cW, -, rfl, -, hX3, hWL⟩ := hX2
    obtain ⟨h4, hG, c4, cG, -, rfl, -, ⟨hφ, -, -⟩, hGL⟩ := hX3
    simp only [c1ePostQ] at hq
    obtain ⟨hψ, hrest⟩ := Assn.pure_mul_apply.mp hq
    have e := hφ.1.symm.trans hψ.1
    simp only [List.cons.injEq, and_true, true_and] at e
    obtain ⟨eg, ewp, eh⟩ := e
    obtain ⟨-, hy, hyv, hvC, -⟩ := hψ
    have ofr := owns_list h0 (List.replicate (lemma131Cost c x + x.rem) 0) hfr cfr hfrL
    have oG := owns_list g0 x.G.encode hG cG hGL
    have oW := owns_list wp0 x.wallEnc hWl cW hWL
    simp only [List.length_replicate] at ofr
    -- the gap lies in the free memory of the pre
    have hsub : c1eGap z v ⊆ Set.Ico h0 (h0 + (lemma131Cost c x + x.rem)) := by
      intro b hb
      simp only [c1eGap, Set.mem_union, Set.mem_Ico] at hb
      simp only [Set.mem_Ico]
      wr_omega
    have dG : Disjoint (c1eGap z v) (Set.Ico z.g (z.g + x.G.encode.length)) := by
      rw [← eg]
      refine Set.disjoint_left.mpr fun b hb hb' => ?_
      rcases hd2 b with hn | hn
      · exact c1e_union_ne_none_left (c1e_union_ne_none_right (oG b hb')) hn
      · exact ofr b (hsub hb) hn
    have dW : Disjoint (c1eGap z v) (Set.Ico z.wp (z.wp + x.wallEnc.length)) := by
      rw [← ewp]
      refine Set.disjoint_left.mpr fun b hb hb' => ?_
      rcases hd2 b with hn | hn
      · exact c1e_union_ne_none_right (oW b hb') hn
      · exact ofr b (hsub hb) hn
    have dH : Disjoint (c1eGap z v) (Set.Ico z.h (z.h + [z.y, z.out.length].length)) := by
      refine Set.disjoint_left.mpr fun b hb hb' => ?_
      simp only [c1eGap, Set.mem_union, Set.mem_Ico, List.length_cons, List.length_nil] at hb hb'
      wr_omega
    have dO : Disjoint (c1eGap z v) (Set.Ico z.y (z.y + z.out.length)) := by
      refine Set.disjoint_left.mpr fun b hb hb' => ?_
      simp only [c1eGap, Set.mem_union, Set.mem_Ico] at hb hb'
      wr_omega
    have dF : Disjoint (c1eGap z v) (Set.Ico v (v + (List.replicate x.rem 0).length)) := by
      refine Set.disjoint_left.mpr fun b hb hb' => ?_
      simp only [c1eGap, Set.mem_union, Set.mem_Ico] at hb hb'
      wr_omega
    have av := Avoids.mul (Avoids.mul (Avoids.mul (Avoids.mul (avoids_list _ _ dG)
      (avoids_list _ _ dW)) (avoids_list _ _ dH)) (avoids_list _ _ dO))
      (avoids_list v (List.replicate x.rem 0) dF)
    intro b hb
    exact ⟨c1e_union_ne_none_left (c1e_union_ne_none_right (ofr b (hsub hb))),
      av h' c' hrest b hb⟩

/-- The post of `c1eMainSpec` for one witness, with the cells around the output, gives the post
of `lemma131Spec`. -/
public theorem c1e_post_le {w : ℕ} {c : ℕ × ℕ → ℕ} {idx : Lemma131Idx} {args : List ℕ} {v : ℕ}
    (z : C1eOut) :
    c1ePostQ c idx args v z * (⨆ m, Assn.cells (c1eGap z v) m) ≤
      (MinorDecomp.lemma131Spec w c).post idx args v * Assn.gc := by
  dsimp only [c1ePostQ, MinorDecomp.lemma131Spec, c1eGap]
  refine le_trans (le_of_eq (mul_assoc _ _ _)) ?_
  rw [Assn.pure_mul_le]
  rintro ⟨hargs, hy, hyv, hvC, hans⟩
  refine le_trans (Assn.mul_le_mul_of_le le_rfl (surf_cells_two_blocks (by wr_omega))) ?_
  simp only [Assn.list_cons]
  sep_exists z.g, z.wp, z.h, z.y, z.out

/-- **The entry of the program of Lemma 13.1**: where `c1eMain` meets `c1eMainSpec`, it meets
`lemma131Spec`. The cells around the output come back by `c1e_reclaim`. -/
public theorem c1eEntry_meets {w : ℕ} {c : ℕ × ℕ → ℕ} {p : Program} {f : ℕ}
    (hS : Meets w p f (c1eMainSpec w c)) : Meets w p f (MinorDecomp.lemma131Spec w c) :=
  (c1e_reclaim hS).weaken fun y _ _ _ _ _ hpre =>
    ⟨y, hpre, fun _ => iSup_le fun z => c1e_post_le z⟩

end MinorDecomp.Wall

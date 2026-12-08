module

public import MinorDecomp.Surface.CylEncode
public import MinorDecomp.Surface.LetterAlgo
import WordRAM.Sep.Layout
import MinorDecomp.Wram.FastArithHook

/-!
# Combinatorics of cylinder radial path reindexing (a step of `splitEntry`)

Supports the Word-RAM procedure `l108CylRays` (a step of `splitEntry` for Lemma 10.8), which from
`encodeCylinder T hR arcChoice hN P` and a list of radial path indices `f : Fin K' → Fin K` writes
`encodeCylinder T hR arcChoice hN (P ∘ f)`.

This file decomposes `cylParts` into five blocks (the count triple `[s, K, cells]`, the fixed head
parts `1 .. 8 + 2s`, the radial path vertex parts, the radial path edge parts, and the fixed tail
parts of masks and chords), proves the corresponding `partStarts` shift and concatenation
identities, bounds the output length under injectivity of `f`, and provides separation-logic
split/join lemmas for the destination memory block.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

@[expose] public section

/-! ## Prefix-sum part starts -/

/-- The start offsets of the parts of `ls` (without the trailing end sentinel), starting at `b`. -/
def l108CylStartsInit (b : ℕ) (ls : List (List ℕ)) : List ℕ :=
  List.ofFn fun i : Fin ls.length => b + ((ls.take i.1).map List.length).sum

theorem l108CylStartsInit_length (b : ℕ) (ls : List (List ℕ)) :
    (l108CylStartsInit b ls).length = ls.length := by
  simp [l108CylStartsInit]

theorem l108CylStartsInit_getElem (b : ℕ) (ls : List (List ℕ)) {i : ℕ} (hi : i < ls.length) :
    (l108CylStartsInit b ls)[i]'(by rw [l108CylStartsInit_length]; exact hi) =
      b + ((ls.take i).map List.length).sum := by
  simp [l108CylStartsInit]

/-- `partStarts b ls` is `l108CylStartsInit b ls` followed by the end offset
`b + ls.flatten.length`. -/
theorem l108Cyl_partStarts_eq (b : ℕ) (ls : List (List ℕ)) :
    partStarts b ls = l108CylStartsInit b ls ++ [b + ls.flatten.length] := by
  apply List.ext_getElem
  · simp [partStarts_length, l108CylStartsInit_length]
  · intro i h1 h2
    rw [partStarts_length] at h1
    rw [← List.getD_eq_getElem _ 0 (by rw [partStarts_length]; exact h1),
      partStarts_getD b ls (by wr_omega)]
    by_cases hi : i < ls.length
    · rw [List.getElem_append_left (by rw [l108CylStartsInit_length]; exact hi),
        l108CylStartsInit_getElem b ls hi]
    · have heq : i = ls.length := by wr_omega
      subst heq
      rw [List.getElem_append_right (by rw [l108CylStartsInit_length])]
      simp [l108CylStartsInit_length, List.length_flatten]

/-- Concatenation law for `l108CylStartsInit`. -/
theorem l108CylStartsInit_append (b : ℕ) (l₁ l₂ : List (List ℕ)) :
    l108CylStartsInit b (l₁ ++ l₂) =
      l108CylStartsInit b l₁ ++ l108CylStartsInit (b + l₁.flatten.length) l₂ := by
  apply List.ext_getElem
  · simp [l108CylStartsInit_length]
  · intro i h1 h2
    rw [l108CylStartsInit_length, List.length_append] at h1
    rw [l108CylStartsInit_getElem b (l₁ ++ l₂) (by rw [List.length_append]; exact h1)]
    by_cases hi : i < l₁.length
    · rw [List.getElem_append_left (by rw [l108CylStartsInit_length]; exact hi),
        l108CylStartsInit_getElem b l₁ hi, List.take_append_of_le_length (le_of_lt hi)]
    · rw [List.getElem_append_right (by rw [l108CylStartsInit_length]; wr_omega),
        l108CylStartsInit_getElem (b + l₁.flatten.length) l₂
          (by rw [l108CylStartsInit_length]; wr_omega),
        List.take_append, List.take_of_length_le (by wr_omega), List.map_append, List.sum_append,
        l108CylStartsInit_length, List.length_flatten]
      wr_omega

/-- Shifting a slice of `partStart ls` reproduces `l108CylStartsInit` of that slice. -/
theorem l108CylStartsInit_of_slice (ls : List (List ℕ)) {i cnt : ℕ} (h : i + cnt ≤ ls.length)
    (cur : ℕ) :
    List.ofFn (fun j : Fin cnt => cur + (partStart ls (i + j.1) - partStart ls i)) =
      l108CylStartsInit cur ((ls.drop i).take cnt) := by
  have hlen : ((ls.drop i).take cnt).length = cnt := by simp; wr_omega
  apply List.ext_getElem
  · simp [l108CylStartsInit_length, hlen]
  · intro j h1 h2
    have hj : j < cnt := by simpa using h1
    rw [List.getElem_ofFn, l108CylStartsInit_getElem cur _ (by wr_omega)]
    have htake : ls.take (i + j) = ls.take i ++ ((ls.drop i).take cnt).take j := by
      rw [List.take_take, Nat.min_eq_left (le_of_lt hj), ← List.take_add]
    unfold partStart
    rw [htake, List.map_append, List.sum_append]
    wr_omega

/-! ## Five-block decomposition of `cylParts` -/

section CylBlocks

variable {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
  (arcChoice : Fin R.cells.length → Bool) {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C)

/-- The fixed head parts `1 .. 8 + 2s` of a cylinder (graph, society vertices, rendition, map,
flags, shrunk faces, arc choices, cycle vertices, cycle edges), independent of the radial paths. -/
def l108CylHeadParts : List (List ℕ) :=
  [S.graph.encode, S.sites, R.encode, T.map.encode, [T.outerFlag.1, T.centerFlag.1],
      List.ofFn (fun i => (T.shrunkFace (fun _ => false) i).1),
      List.ofFn (fun i => (T.shrunkFace (fun _ => true) i).1),
      List.ofFn (fun i => (arcChoice i).toNat)] ++
    List.ofFn (fun i => (C i).verts) ++ List.ofFn (fun i => (C i).edges)

/-- The fixed tail parts of a cylinder (inner-graph masks and cell chord words), independent of
the radial paths. -/
noncomputable def l108CylTailParts : List (List ℕ) :=
  List.ofFn (fun i => T.innerMask arcChoice
    (T.fullTrace hR (hN.grounded i) (hN.avoids_center i))) ++
  List.ofFn T.chordWords

theorem l108CylHeadParts_length :
    (l108CylHeadParts T arcChoice (C := C)).length = 8 + 2 * s := by
  simp [l108CylHeadParts]; wr_omega

theorem l108CylTailParts_length :
    (l108CylTailParts T hR arcChoice hN).length = s + R.cells.length := by
  simp [l108CylTailParts]

/-- `cylParts` splits into five contiguous blocks: `[s, K, cells]`, `l108CylHeadParts`, radial path
vertices, radial path edges, and `l108CylTailParts`. -/
theorem l108Cyl_parts_eq {K : ℕ} (P : Fin K → Path) :
    cylParts T hR arcChoice hN P =
      [[s, K, R.cells.length]] ++ l108CylHeadParts T arcChoice (C := C) ++
        List.ofFn (fun k => (P k).verts) ++ List.ofFn (fun k => (P k).edges) ++
        l108CylTailParts T hR arcChoice hN := by
  simp only [cylParts, l108CylHeadParts, l108CylTailParts, List.cons_append, List.nil_append,
    List.append_assoc]

/-- The head slice of `cylParts` is `l108CylHeadParts`. -/
theorem l108Cyl_drop_head {K : ℕ} (P : Fin K → Path) :
    ((cylParts T hR arcChoice hN P).drop 1).take (8 + 2 * s) =
      l108CylHeadParts T arcChoice (C := C) := by
  rw [l108Cyl_parts_eq, List.append_assoc, List.append_assoc, List.append_assoc]
  have h1 : ([[s, K, R.cells.length]] : List (List ℕ)).length = 1 := rfl
  rw [← h1, List.drop_left, List.take_left' (l108CylHeadParts_length T arcChoice (C := C))]

/-- The tail slice of `cylParts` is `l108CylTailParts`. -/
theorem l108Cyl_drop_tail {K : ℕ} (P : Fin K → Path) :
    ((cylParts T hR arcChoice hN P).drop (9 + 2 * s + 2 * K)).take (s + R.cells.length) =
      l108CylTailParts T hR arcChoice hN := by
  rw [l108Cyl_parts_eq]
  have hp : ([[s, K, R.cells.length]] ++ l108CylHeadParts T arcChoice (C := C) ++
      List.ofFn (fun k => (P k).verts) ++ List.ofFn (fun k => (P k).edges)).length =
      9 + 2 * s + 2 * K := by
    simp [l108CylHeadParts_length]; wr_omega
  rw [← hp, List.drop_left, List.take_of_length_le (by rw [l108CylTailParts_length])]

/-- Flattened word length of `encodeCylinder` broken into the five blocks. -/
theorem l108Cyl_enc_eq {K : ℕ} (P : Fin K → Path) :
    let N := 9 + 3 * s + 2 * K + R.cells.length
    let A := l108CylHeadParts T arcChoice (C := C)
    let RV := List.ofFn (fun k => (P k).verts)
    let RE := List.ofFn (fun k => (P k).edges)
    let B := l108CylTailParts T hR arcChoice hN
    let b0 := N + 2
    let bA := b0 + 3
    let bRV := bA + A.flatten.length
    let bRE := bRV + RV.flatten.length
    let bB := bRE + RE.flatten.length
    let bEnd := bB + B.flatten.length
    encodeCylinder T hR arcChoice hN P =
      [N, b0] ++ l108CylStartsInit bA A ++ l108CylStartsInit bRV RV ++
        l108CylStartsInit bRE RE ++ l108CylStartsInit bB B ++ [bEnd] ++
        [s, K, R.cells.length] ++ A.flatten ++ RV.flatten ++ RE.flatten ++ B.flatten := by
  intro N A RV RE B b0 bA bRV bRE bB bEnd
  let ls := cylParts T hR arcChoice hN P
  have hlen : ls.length = N := cylParts_length T hR arcChoice hN P
  have hls : ls = [[s, K, R.cells.length]] ++ A ++ RV ++ RE ++ B := l108Cyl_parts_eq T hR arcChoice hN P
  have hflat : ls.flatten =
      [s, K, R.cells.length] ++ A.flatten ++ RV.flatten ++ RE.flatten ++ B.flatten := by
    rw [hls]; simp only [List.flatten_append, List.flatten_singleton]
  have hps : partStarts b0 ls =
      [b0] ++ l108CylStartsInit bA A ++ l108CylStartsInit bRV RV ++
        l108CylStartsInit bRE RE ++ l108CylStartsInit bB B ++ [bEnd] := by
    rw [l108Cyl_partStarts_eq, hls]
    simp only [l108CylStartsInit_append, List.flatten_append, List.flatten_singleton,
      List.length_append, List.length_cons, List.length_nil]
    have hinit1 : l108CylStartsInit b0 [[s, K, R.cells.length]] = [b0] := by
      simp [l108CylStartsInit]
    rw [hinit1]
    have h3 : 0 + 1 + 1 + 1 = 3 := rfl
    simp only [bA, bRV, bRE, bB, bEnd, List.append_assoc, h3]
    simp only [Nat.add_assoc]
  unfold encodeCylinder encParts
  change ls.length :: partStarts (ls.length + 2) ls ++ ls.flatten = _
  rw [hlen, show N + 2 = b0 from rfl, hps, hflat]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

/-! ## Injectivity length bound -/

/-- Sum of `g (f j)` over `Fin K'` is at most sum of `g k` over `Fin K` when `f` is injective. -/
private theorem sum_ofFn_comp_le {K K' : ℕ} (g : Fin K → ℕ) {f : Fin K' → Fin K}
    (hf : Function.Injective f) :
    (List.ofFn (fun j => g (f j))).sum ≤ (List.ofFn g).sum := by
  have h1 : (List.ofFn (fun j => g (f j))).sum = ∑ j : Fin K', g (f j) := by
    rw [List.sum_ofFn]
  have h2 : (List.ofFn g).sum = ∑ k : Fin K, g k := by
    rw [List.sum_ofFn]
  rw [h1, h2]
  exact Finset.sum_le_sum_of_ne_zero (s := Finset.univ.image f) (t := Finset.univ)
    (fun x hx _ => Finset.mem_univ x) |> le_trans (by
      rw [Finset.sum_image (fun a _ b _ h => hf h)])

/-- When `f : Fin K' → Fin K` is injective, `K' ≤ K`. -/
theorem l108Cyl_k'_le_of_inj {K K' : ℕ} {f : Fin K' → Fin K} (hf : Function.Injective f) :
    K' ≤ K := by
  have h := Fintype.card_le_of_injective f hf
  simpa using h

/-- When `f : Fin K' → Fin K` is injective, reindexing the radial paths of a cylinder does not
increase its encoded length. -/
theorem l108Cyl_encode_length_le_of_inj {K K' : ℕ} (P : Fin K → Path) {f : Fin K' → Fin K}
    (hf : Function.Injective f) :
    (encodeCylinder T hR arcChoice hN (P ∘ f)).length ≤
      (encodeCylinder T hR arcChoice hN P).length := by
  have hk : K' ≤ K := l108Cyl_k'_le_of_inj hf
  have hv : (List.ofFn (fun j => (P (f j)).verts)).flatten.length ≤
      (List.ofFn (fun k => (P k).verts)).flatten.length := by
    simpa only [List.length_flatten, List.map_ofFn, Function.comp_def] using
      sum_ofFn_comp_le (fun k => (P k).verts.length) hf
  have he : (List.ofFn (fun j => (P (f j)).edges)).flatten.length ≤
      (List.ofFn (fun k => (P k).edges)).flatten.length := by
    simpa only [List.length_flatten, List.map_ofFn, Function.comp_def] using
      sum_ofFn_comp_le (fun k => (P k).edges.length) hf
  have hL1 := congrArg List.length (l108Cyl_enc_eq T hR arcChoice hN (P ∘ f))
  have hL2 := congrArg List.length (l108Cyl_enc_eq T hR arcChoice hN P)
  simp only [List.length_append, List.length_cons, List.length_nil, l108CylStartsInit_length,
    l108CylHeadParts_length, l108CylTailParts_length, List.length_ofFn, Function.comp_apply] at hL1 hL2
  wr_omega

end CylBlocks

/-! ## Memory splitting and rejoining lemmas for `l108CylRaysW` -/

/-- Split a free buffer of length `L_out` at `dst` into the 12 contiguous slots of
`encodeCylinder T hR arcChoice hN (P ∘ f)`. -/
theorem l108Cyl_free_split (dst N m1 k' m2 lenA lenRV lenRE lenB : ℕ)
    (hN : N = 1 + m1 + k' + k' + m2) :
    let b0 := N + 2
    let bA := b0 + 3
    let bRV := bA + lenA
    let bRE := bRV + lenRV
    let bB := bRE + lenRE
    let bEnd := bB + lenB
    Assn.free dst bEnd =
      (dst ↦ 0) * (dst + 1 ↦ 0) *
      Assn.free (dst + 2) m1 *
      Assn.free (dst + 2 + m1) k' *
      Assn.free (dst + 2 + m1 + k') k' *
      Assn.free (dst + 2 + m1 + k' + k') m2 *
      (dst + 1 + N ↦ 0) *
      ((dst + b0 ↦ 0) * (dst + b0 + 1 ↦ 0) * (dst + b0 + 2 ↦ 0)) *
      Assn.free (dst + bA) lenA *
      Assn.free (dst + bRV) lenRV *
      Assn.free (dst + bRE) lenRE *
      Assn.free (dst + bB) lenB := by
  intro b0 bA bRV bRE bB bEnd
  have e1 : ∀ a, Assn.free a 1 = (a ↦ 0) := fun a => by simp [Assn.free]
  have hsum : bEnd = 1 + 1 + m1 + k' + k' + m2 + 1 + 1 + 1 + 1 + lenA + lenRV + lenRE + lenB := by
    dsimp only [bEnd, bB, bRE, bRV, bA, b0]; wr_omega
  rw [hsum]
  simp only [Assn.free_add', e1]
  have h1 : dst + (1 + 1) = dst + 2 := by wr_omega
  have h2 : dst + (1 + 1 + m1) = dst + 2 + m1 := by wr_omega
  have h3 : dst + (1 + 1 + m1 + k') = dst + 2 + m1 + k' := by wr_omega
  have h4 : dst + (1 + 1 + m1 + k' + k') = dst + 2 + m1 + k' + k' := by wr_omega
  have h5 : dst + (1 + 1 + m1 + k' + k' + m2) = dst + 1 + N := by wr_omega
  have h6 : dst + (1 + 1 + m1 + k' + k' + m2 + 1) = dst + b0 := by dsimp only [b0]; wr_omega
  have h7 : dst + (1 + 1 + m1 + k' + k' + m2 + 1 + 1) = dst + b0 + 1 := by dsimp only [b0]; wr_omega
  have h8 : dst + (1 + 1 + m1 + k' + k' + m2 + 1 + 1 + 1) = dst + b0 + 2 := by dsimp only [b0]; wr_omega
  have h9 : dst + (1 + 1 + m1 + k' + k' + m2 + 1 + 1 + 1 + 1) = dst + bA := by dsimp only [bA, b0]; wr_omega
  have h10 : dst + (1 + 1 + m1 + k' + k' + m2 + 1 + 1 + 1 + 1 + lenA) = dst + bRV := by
    dsimp only [bRV, bA, b0]; wr_omega
  have h11 : dst + (1 + 1 + m1 + k' + k' + m2 + 1 + 1 + 1 + 1 + lenA + lenRV) = dst + bRE := by
    dsimp only [bRE, bRV, bA, b0]; wr_omega
  have h12 : dst + (1 + 1 + m1 + k' + k' + m2 + 1 + 1 + 1 + 1 + lenA + lenRV + lenRE) = dst + bB := by
    dsimp only [bB, bRE, bRV, bA, b0]; wr_omega
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  ac_rfl

/-- Join the 12 written slots back into one `Assn.list dst` of the encoded cylinder. -/
theorem l108Cyl_list_join (dst N b0 bEnd s k' nc : ℕ)
    (sA sRV sRE sB wA wRV wRE wB : List ℕ)
    (hN : N = 1 + sA.length + sRV.length + sRE.length + sB.length)
    (hb0 : b0 = N + 2) :
    (dst ↦ N) * (dst + 1 ↦ b0) *
      Assn.list (dst + 2) sA *
      Assn.list (dst + 2 + sA.length) sRV *
      Assn.list (dst + 2 + sA.length + sRV.length) sRE *
      Assn.list (dst + 2 + sA.length + sRV.length + sRE.length) sB *
      (dst + 1 + N ↦ bEnd) *
      ((dst + b0 ↦ s) * (dst + b0 + 1 ↦ k') * (dst + b0 + 2 ↦ nc)) *
      Assn.list (dst + (b0 + 3)) wA *
      Assn.list (dst + (b0 + 3 + wA.length)) wRV *
      Assn.list (dst + (b0 + 3 + wA.length + wRV.length)) wRE *
      Assn.list (dst + (b0 + 3 + wA.length + wRV.length + wRE.length)) wB =
    Assn.list dst
      ([N, b0] ++ sA ++ sRV ++ sRE ++ sB ++ [bEnd] ++ [s, k', nc] ++ wA ++ wRV ++ wRE ++ wB) := by
  simp only [Assn.list_append, Assn.list_cons, Assn.list_nil, List.length_append,
    List.length_cons, List.length_nil, mul_one, Nat.zero_add]
  have e1 : dst + (1 + 1) = dst + 2 := by wr_omega
  have e2 : dst + (1 + 1 + sA.length) = dst + 2 + sA.length := by wr_omega
  have e3 : dst + (1 + 1 + sA.length + sRV.length) = dst + 2 + sA.length + sRV.length := by wr_omega
  have e4 : dst + (1 + 1 + sA.length + sRV.length + sRE.length) =
      dst + 2 + sA.length + sRV.length + sRE.length := by wr_omega
  have e5 : dst + (1 + 1 + sA.length + sRV.length + sRE.length + sB.length) = dst + 1 + N := by
    wr_omega
  have e6 : dst + (1 + 1 + sA.length + sRV.length + sRE.length + sB.length + 1) = dst + b0 := by
    wr_omega
  have e8 : dst + b0 + 1 + 1 = dst + b0 + 2 := by wr_omega
  have e9 : dst + (1 + 1 + sA.length + sRV.length + sRE.length + sB.length + 1 + (1 + 1 + 1)) =
      dst + (b0 + 3) := by wr_omega
  have e10 : dst + (1 + 1 + sA.length + sRV.length + sRE.length + sB.length + 1 + (1 + 1 + 1) +
      wA.length) = dst + (b0 + 3 + wA.length) := by wr_omega
  have e11 : dst + (1 + 1 + sA.length + sRV.length + sRE.length + sB.length + 1 + (1 + 1 + 1) +
      wA.length + wRV.length) = dst + (b0 + 3 + wA.length + wRV.length) := by wr_omega
  have e12 : dst + (1 + 1 + sA.length + sRV.length + sRE.length + sB.length + 1 + (1 + 1 + 1) +
      wA.length + wRV.length + wRE.length) =
      dst + (b0 + 3 + wA.length + wRV.length + wRE.length) := by wr_omega
  rw [e1, e2, e3, e4, e5, e6, e8, e9, e10, e11, e12]
  ac_rfl

end

end MinorDecomp

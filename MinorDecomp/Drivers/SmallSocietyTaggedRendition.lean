module

public import MinorDecomp.Drivers.SmallSocietyRenditionResources
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Checking a tagged rendition in the candidate buffer

The verified cursors give the array addresses. Check their contents in
place and reuse the allocated scratch block on return.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

def taggedRenditionOK (S : Society) (out : List ℕ) (d : ℕ) : Prop :=
  ∃ R : Rendition, R.IsRendition S ∧ R.IsCylindrical ∧ R.DepthAtMost S d ∧ out = 1 :: R.encode

def taggedRenditionCost (S : Society) (n d : ℕ) : ℕ :=
  300 * n + renditionArraysBudget S n d + 650

wram_def checkedTaggedRendition (layout arrays : ℕ) (ea, m, cap, sites, ns, b, n, bound, h) {
  tail := layout(b, n)
  if tail == 0 { return 0 }
  F := mem[b + 1]
  a := b + 2
  b1 := a + F
  c := b1 + F
  lab := c + F
  outer := mem[b + tail]
  k := mem[b + tail + 1]
  cells := b + tail + 2
  center := mem[b + (n - 1)]
  sh := h + (n + 1 + 3 * n + (n + n))
  fh := sh + ns
  cw := fh + (n + 1)
  good := arrays(ea, m, cap, sites, ns, a, b1, c, lab, F, outer, cells, n - (tail + 3), k,
    center, bound, h, cw, sh, fh)
  return good
}

def checkedTaggedRenditionSpec (w : ℕ) : Spec (Society × List ℕ × ℕ) where
  pre := fun (S, out, d) args => ⨆ (ea : ℕ) (sites : ℕ) (b : ℕ) (h : ℕ),
    ⌜args = [ea, S.graph.m, S.graph.n, sites, S.sites.length, b, out.length, d, h] ∧
      ea + S.graph.m + S.graph.m < 2 ^ w ∧ sites + S.sites.length < 2 ^ w ∧
      b + out.length < 2 ^ w ∧ h + taggedRenditionSpace S out.length < 2 ^ w ∧
      S.graph.n < 2 ^ w ∧ d + 1 < 2 ^ w ∧ S.IsValid⌝ *
    Assn.list ea (edgeCells S.graph.edges) * Assn.list sites S.sites * Assn.list b out *
    Assn.block h (taggedRenditionSpace S out.length) * $ (taggedRenditionCost S out.length d : ℤ)
  post := fun (S, out, d) args r => ⨆ (ea : ℕ) (sites : ℕ) (b : ℕ) (h : ℕ),
    ⌜args = [ea, S.graph.m, S.graph.n, sites, S.sites.length, b, out.length, d, h] ∧ r ≤ 1 ∧
      (r = 1 ↔ taggedRenditionOK S out d)⌝ *
    Assn.list ea (edgeCells S.graph.edges) * Assn.list sites S.sites * Assn.list b out *
    Assn.block h (taggedRenditionSpace S out.length)

private theorem renditionWordLength (x : RenditionWords) (hx : x.WellSized) :
    x.encode.length = (2 + 4 * x.flags) + (x.cells.flatMap Cell.encode).length + 3 := by
  obtain ⟨h0, h1, h2, hl⟩ := hx
  simp only [RenditionWords.encode, List.length_append, List.length_cons, List.length_nil, h0, h1, h2, hl]
  wr_omega

private theorem renditionWordLayout (b r : ℕ) (x : RenditionWords) (hx : x.WellSized)
    (hr : r = 2 + 4 * x.flags) :
    Assn.list b x.encode =
      (b ↦ 1) * ((b + 1) ↦ x.flags) *
      Assn.list (b + 2) x.t0 * Assn.list (b + 2 + x.flags) x.t1 *
      Assn.list (b + 2 + x.flags + x.flags) x.t2 *
      Assn.list (b + 2 + x.flags + x.flags + x.flags) x.labels *
      ((b + r) ↦ x.outer) * ((b + r + 1) ↦ x.cells.length) *
      Assn.list (b + r + 2) (x.cells.flatMap Cell.encode) *
      ((b + (x.encode.length - 1)) ↦ x.center) := by
  obtain ⟨h0, h1, h2, hl⟩ := hx
  have hLen := renditionWordLength x ⟨h0, h1, h2, hl⟩
  simp only [RenditionWords.encode, List.append_assoc, Assn.list_append, Assn.list_cons,
    List.length_cons, List.length_nil, h0, h1, h2, hl, Assn.list_nil, mul_one]
  have hFlags : b + (0 + 1 + 1) + x.flags + x.flags + x.flags + x.flags = b + r := by wr_omega
  have hPos : b + (x.encode.length - 1) = b + r + 2 + (x.cells.flatMap Cell.encode).length := by wr_omega
  simp only [RenditionWords.encode, List.append_assoc] at hPos
  rw [hFlags, hPos]
  simp only [Nat.zero_add, show (1 + 1 : ℕ) = 2 from rfl]
  ac_rfl

private theorem renditionBlockLayout (h n : ℕ) (S : Society) :
    Assn.block h (taggedRenditionSpace S n) =
      Assn.block h (mapCheckSpace n) *
      Assn.block (h + (n + 1 + 3 * n + (n + n))) S.sites.length *
      Assn.block (h + (n + 1 + 3 * n + (n + n)) + S.sites.length) (n + 1) *
      Assn.block (h + (n + 1 + 3 * n + (n + n)) + S.sites.length + (n + 1)) (n + cellDepthSpace S.graph) *
      Assn.block (h + (n + 1 + 3 * n + (n + n)) + S.sites.length + (n + 1) + (n + cellDepthSpace S.graph)) 3 := by
  rw [taggedRenditionSpace, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add]
  simp only [mapCheckSpace, Nat.add_assoc]

private theorem split_block_prefix (h n k : ℕ) (hk : k ≤ n) :
    Assn.block h n = Assn.block h k * Assn.block (h + k) (n - k) := by
  conv_lhs => rw [← Nat.add_sub_of_le hk]
  exact Assn.block_add _ _ _

set_option maxHeartbeats 450000 in
/-- The encoded rendition checker preserves both readable inputs and its scratch block. -/
theorem checkedTaggedRendition_meets {w : ℕ} {p : Program} {f layout arrays : ℕ}
    (hp : p.procs[f]? = some (checkedTaggedRendition layout arrays))
    (hLayout : Meets w p layout (checkedRenditionLayoutSpec w))
    (hArrays : Meets w p arrays (checkedRenditionArraysSpec w)) :
    Meets w p f (checkedTaggedRenditionSpec w) := by
  sep_enter ⟨S, out, d⟩ with he hs hb hh hcap hd hS
  let n := out.length
  let sh := h + (n + 1 + 3 * n + (n + n))
  let fh := sh + S.sites.length
  let cw := fh + (n + 1)
  have hScratch : cw + (n + cellDepthSpace S.graph) + 3 < 2 ^ w := by
    simpa only [cw, fh, sh, n, taggedRenditionSpace, mapCheckSpace, Nat.add_assoc] using hh
  have hN : n + n + 1 < 2 ^ w := by
    dsimp only [cw, fh, sh, mapCheckSpace] at hScratch
    wr_omega
  have hw : 4 < 2 ^ w := by
    dsimp only [cw, fh, sh, mapCheckSpace] at hScratch
    wr_omega
  simp only [taggedRenditionCost]
  sep_step from out
  have hGoodLayout : ∀ j, (tail = j ∧ tail ≠ 0) ↔ checkedRenditionLayoutOffset out j := by assumption
  sep_step
  · have hBad : (0 : ℕ) = 1 ↔ taggedRenditionOK S out d := by
      refine ⟨fun he' => by wr_omega, fun ⟨R, _, _, _, hR⟩ => ?_⟩
      let x := RenditionWords.ofRendition R
      have hLayout' : checkedRenditionLayoutOffset out (2 + 4 * x.flags) :=
        checkedRenditionLayoutOffset_iff_words.mpr ⟨x, RenditionWords.wellSized_ofRendition R,
          rfl, hR.trans (RenditionWords.encode_ofRendition R).symm⟩
      exact (((hGoodLayout _).mpr hLayout').2 hcond).elim
    simp only [Nat.cast_add]
    sep_run
  · obtain ⟨x, hx, hR, hOut⟩ :=
      checkedRenditionLayoutOffset_iff_words.mp ((hGoodLayout tail).mp ⟨rfl, hcond⟩)
    let l := (x.cells.flatMap Cell.encode).length
    have hlen : n = tail + l + 3 := by
      change out.length = _
      rw [hOut, renditionWordLength x hx, ← hR]
    have hf : x.flags ≤ n := by wr_omega
    have hl : l ≤ n := by wr_omega
    have hk : x.cells.length ≤ n := (cells_length_le_words x.cells).trans hl
    have hxlen : x.encode.length = n := by simp only [n, hOut]
    have hCost : (renditionArraysCost S x d : ℤ) ≤ renditionArraysBudget S n d := by
      exact_mod_cast renditionArraysCost_le S x n d hx hxlen.le
    have hAddr := renditionWordLayout b tail x hx hR
    rw [hxlen] at hAddr
    have hMapFit : h + mapCheckSpace x.flags + 3 < 2 ^ w := by
      dsimp only [cw, fh, sh, mapCheckSpace] at hScratch
      unfold mapCheckSpace
      wr_omega
    have hRawMap : h + mapCheckSpace n < 2 ^ w := by
      unfold mapCheckSpace
      dsimp only [cw, fh, sh] at hScratch
      wr_omega
    have hFaceFit : fh + 1 + x.cells.length < 2 ^ w := by
      dsimp only [cw] at hScratch
      wr_omega
    have hCellFit : cw + l + cellDepthSpace S.graph < 2 ^ w := by wr_omega
    have hSiteFit : sh + S.sites.length < 2 ^ w := by
      dsimp only [cw, fh] at hScratch
      wr_omega
    have hWordLen : n - (tail + 3) = l := by wr_omega
    have hCellLen : l + l + 1 < 2 ^ w := by wr_omega
    have hOwn : Assn.list b out = Assn.list b x.encode := congrArg (Assn.list _) hOut
    have hmLen : mapCheckSpace x.flags ≤ mapCheckSpace n := by unfold mapCheckSpace; wr_omega
    have hMapPart := split_block_prefix h (mapCheckSpace n) (mapCheckSpace x.flags) hmLen
    have hFacePart := split_block_prefix fh (n + 1) (1 + x.cells.length) (by wr_omega)
    have hCellPart := split_block_prefix cw (n + cellDepthSpace S.graph)
      (l + cellDepthSpace S.graph) (by wr_omega)
    sep_step
    sep_apply hOwn
    sep_apply hAddr
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    subst sh_1
    subst fh_1
    subst cw_1
    have hBlock := renditionBlockLayout h n S
    dsimp only [sh, fh, cw, n, l] at hBlock hFacePart hCellPart
    sep_apply hBlock
    sep_apply hMapPart
    sep_apply hFacePart
    sep_apply hCellPart
    sep_step from (S, x, d)
    have hArray : good = 1 ↔ renditionWordsAnswer S x d := by assumption
    have hAccept : good = 1 ↔ taggedRenditionOK S out d := by
      rw [hArray]
      constructor
      · rintro ⟨R, hR, hvalid, hcyl, hdepth⟩
        exact ⟨R, hvalid, hcyl, hdepth, hOut.trans ((congrArg RenditionWords.encode hR).symm.trans
          (RenditionWords.encode_ofRendition R))⟩
      · rintro ⟨R, hvalid, hcyl, hdepth, hR⟩
        have hx' : (RenditionWords.ofRendition R).encode = x.encode :=
          (RenditionWords.encode_ofRendition R).trans (hR.symm.trans hOut)
        exact ⟨R, RenditionWords.eq_of_encode (RenditionWords.wellSized_ofRendition R) hx hx',
          hvalid, hcyl, hdepth⟩
    sep_apply hCellPart.symm
    sep_apply hFacePart.symm
    sep_apply hMapPart.symm
    sep_apply hBlock.symm
    sep_apply hAddr.symm
    sep_apply hOwn.symm
    simp only [Nat.cast_add]
    sep_run
    exact (by
      have hc : (renditionArraysCost S x d : ℤ) ≤ renditionArraysBudget S out.length d := hCost
      norm_num only [Nat.cast_ofNat]
      wr_linarith only [hc])

end MinorDecomp

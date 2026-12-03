module

public import MinorDecomp.Drivers.SmallSocietyRenditionWords
public import MinorDecomp.Drivers.SmallSocietyMapWorkspace
public import MinorDecomp.Drivers.SmallSocietyDecodedRendition
import WordRAM.Sep.Tactic

/-!
# Checking the arrays of a tagged rendition

The flag count determines the map check. On a valid map, the remaining
checks use the resulting map and the parsed cell records.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

def renditionWordsAnswer (S : Society) (x : RenditionWords) (d : ℕ) : Prop :=
  ∃ R : Rendition, RenditionWords.ofRendition R = x ∧ R.IsRendition S ∧
    R.IsCylindrical ∧ R.DepthAtMost S d

/-- Only the flag count, the cell records and the society affect this credit bound. -/
def renditionArraysCost (S : Society) (x : RenditionWords) (d : ℕ) : ℕ :=
  mapCheckBudget x.flags +
    decodedRenditionCost S ⟨⟨⟨x.flags, id, id, id⟩, fun _ => none⟩, x.outer, x.cells, x.center⟩ d + 150

wram_def checkedRenditionArrays (mapOK decoded : ℕ)
    (ea, m, cap, sites, ns, a, b, c, lab, F, outer, cells, n, k, center, bound, mh, h, sh, fh) {
  okay := mapOK(a, b, c, lab, F, cap, mh)
  if okay == 0 { return 0 }
  good := decoded(ea, m, cap, sites, ns, a, b, lab, F, outer, cells, n, k, center, bound, h, sh, fh)
  return good
}

def checkedRenditionArraysSpec (w : ℕ) : Spec (Society × RenditionWords × ℕ) where
  pre := fun (S, x, d) args =>
    ⨆ (ea : ℕ) (sites : ℕ) (a : ℕ) (b : ℕ) (c : ℕ) (lab : ℕ) (cells : ℕ)
    (mh : ℕ) (h : ℕ) (sh : ℕ) (fh : ℕ),
    let words := x.cells.flatMap Cell.encode
    ⌜args = [ea, S.graph.m, S.graph.n, sites, S.sites.length, a, b, c, lab, x.flags, x.outer, cells, words.length,
        x.cells.length, x.center, d, mh, h, sh, fh] ∧
      ea + S.graph.m + S.graph.m < 2 ^ w ∧ sites + S.sites.length < 2 ^ w ∧
      a + x.flags < 2 ^ w ∧ b + x.flags < 2 ^ w ∧ c + x.flags < 2 ^ w ∧ lab + x.flags < 2 ^ w ∧
      cells + words.length < 2 ^ w ∧ fh + 1 + x.cells.length < 2 ^ w ∧
      h + words.length + cellDepthSpace S.graph < 2 ^ w ∧ sh + S.sites.length < 2 ^ w ∧
      mh + mapCheckSpace x.flags + 3 < 2 ^ w ∧ S.graph.n < 2 ^ w ∧ d + 1 < 2 ^ w ∧
      words.length + words.length + 1 < 2 ^ w ∧ 3 < 2 ^ w ∧ S.IsValid ∧ x.WellSized⌝ *
    Assn.list ea (edgeCells S.graph.edges) * Assn.list sites S.sites *
    Assn.list a x.t0 * Assn.list b x.t1 * Assn.list c x.t2 * Assn.list lab x.labels * Assn.list cells words *
    Assn.block mh (mapCheckSpace x.flags) * Assn.block h (words.length + cellDepthSpace S.graph) *
    Assn.block sh S.sites.length * Assn.block fh (1 + x.cells.length) * $ (renditionArraysCost S x d : ℤ)
  post := fun (S, x, d) args r =>
    ⨆ (ea : ℕ) (sites : ℕ) (a : ℕ) (b : ℕ) (c : ℕ) (lab : ℕ) (cells : ℕ)
    (mh : ℕ) (h : ℕ) (sh : ℕ) (fh : ℕ),
    let words := x.cells.flatMap Cell.encode
    ⌜args = [ea, S.graph.m, S.graph.n, sites, S.sites.length, a, b, c, lab, x.flags, x.outer, cells, words.length,
        x.cells.length, x.center, d, mh, h, sh, fh] ∧ r ≤ 1 ∧ (r = 1 ↔ renditionWordsAnswer S x d)⌝ *
    Assn.list ea (edgeCells S.graph.edges) * Assn.list sites S.sites *
    Assn.list a x.t0 * Assn.list b x.t1 * Assn.list c x.t2 * Assn.list lab x.labels * Assn.list cells words *
    Assn.block mh (mapCheckSpace x.flags) * Assn.block h (words.length + cellDepthSpace S.graph) *
    Assn.block sh S.sites.length * Assn.block fh (1 + x.cells.length)

private theorem renditionWords_map_valid {S : Society} {x : RenditionWords} {d : ℕ}
    (h : renditionWordsAnswer S x d) : rawRenditionMapValid x.flags S.graph.n x.t0 x.t1 x.t2 x.labels := by
  obtain ⟨R, rfl, hR, _⟩ := h
  exact ⟨R.map, rfl, rfl, rfl, rfl, rfl, hR.1, hR.2.1, hR.2.2.1⟩

private theorem renditionWords_answer_iff {S : Society} {x : RenditionWords} {R : Rendition} {d : ℕ}
    (h : RenditionWords.ofRendition R = x) :
    (R.IsRendition S ∧ R.IsCylindrical ∧ R.DepthAtMost S d) ↔ renditionWordsAnswer S x d := by
  constructor
  · exact fun hR => ⟨R, h, hR⟩
  · rintro ⟨U, hU, hvalid⟩
    have hu := congrArg RenditionWords.encode (hU.trans h.symm)
    rw [RenditionWords.encode_ofRendition, RenditionWords.encode_ofRendition] at hu
    have he := rendition_encode_injective (List.cons.inj hu).2
    exact he ▸ hvalid

/-- The raw-array checker accepts precisely the valid interpretation of the parsed words. -/
theorem checkedRenditionArrays_meets {w : ℕ} {p : Program} {f mapOK decoded : ℕ}
    (hp : p.procs[f]? = some (checkedRenditionArrays mapOK decoded))
    (hMap : Meets w p mapOK (checkedMapInBlockSpec w))
    (hDecoded : Meets w p decoded (checkedDecodedRenditionSpec w)) :
    Meets w p f (checkedRenditionArraysSpec w) := by
  sep_enter ⟨S, x, d⟩
  have hs : x.WellSized := by assumption
  obtain ⟨h0, h1, h2, hl⟩ := hs
  simp only [renditionArraysCost]
  sep_step from (x.flags, S.graph.n, x.t0, x.t1, x.t2, x.labels)
  have hMapOK : okay = 1 ↔ rawRenditionMapValid x.flags S.graph.n x.t0 x.t1 x.t2 x.labels := by assumption
  have hbit : okay ≤ 1 := by assumption
  sep_step
  · have hbad : (0 : ℕ) = 1 ↔ renditionWordsAnswer S x d := by
      refine ⟨fun h => by wr_omega, fun h => ?_⟩
      have := hMapOK.mpr (renditionWords_map_valid h)
      wr_omega
    simp only [Nat.cast_add]
    sep_run
  · obtain ⟨M, hF, ht0, ht1, ht2, hLab, hM, hEuler, hLabels⟩ := hMapOK.mp (by wr_omega)
    let R : Rendition := ⟨M, x.outer, x.cells, x.center⟩
    have hRF : R.map.F = x.flags := hF
    have hRFsym : x.flags = R.map.F := hRF.symm
    have haFit : a + R.map.F < 2 ^ w := by rw [hRF]; assumption
    have hbFit : b + R.map.F < 2 ^ w := by rw [hRF]; assumption
    have hlFit : lab + R.map.F < 2 ^ w := by rw [hRF]; assumption
    have hx : RenditionWords.ofRendition R = x := by
      cases x
      simpa [R, RenditionWords.ofRendition] using And.intro hF (And.intro ht0 (And.intro ht1 (And.intro ht2 hLab)))
    have hMoney : decodedRenditionCost S R d =
        decodedRenditionCost S ⟨⟨⟨x.flags, id, id, id⟩, fun _ => none⟩, x.outer, x.cells, x.center⟩ d := by
      unfold decodedRenditionCost outerFaceCost renditionCellsAndFacesCost
        renditionOwnerCost packedCellBudget packedCellCost renditionCellCost
      simp only [R]
      rw [hF]
    sep_step
    sep_apply congrArg (Assn.list a) ht0.symm
    sep_apply congrArg (Assn.list b) ht1.symm
    sep_apply congrArg (Assn.list lab) hLab.symm
    sep_step from (S, R, d)
    have hgood : good = 1 ↔ R.IsRendition S ∧ R.IsCylindrical ∧ R.DepthAtMost S d := by assumption
    have hAnswer : good = 1 ↔ renditionWordsAnswer S x d := hgood.trans (renditionWords_answer_iff hx)
    sep_apply congrArg (Assn.list a) ht0
    sep_apply congrArg (Assn.list b) ht1
    sep_apply congrArg (Assn.list lab) hLab
    rw [hMoney]
    simp only [Nat.cast_add]
    sep_run

end MinorDecomp

module

public import MinorDecomp.Drivers.SmallSocietyDecodeMap
public import MinorDecomp.Drivers.SmallSocietyRenditionLayout
public import MinorDecomp.Drivers.SmallSocietyDecodedRendition
import WordRAM.Sep.Tactic
import Mathlib.Tactic.GCongr
import MinorDecomp.Wram.FastArithHook

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

def mapCheckSpace (n : ℕ) : ℕ := n + 1 + 3 * n + (n + n)

def mapCheckBudget (n : ℕ) : ℕ :=
  renditionMapCheckCost n + 210 * n + 330 + (n + n) + 14 * mapCheckSpace n + 190

wram_def checkedMapInBlock (fill checkMap : ℕ) (a, b, c, lab, n, cap, h) {
  span := n + 1 + 3 * n + (n + n)
  cleared := fill(h, span, 0)
  adj := h + (n + 1)
  bfs := adj + 3 * n
  good := checkMap(a, b, c, lab, n, cap, h, adj, bfs)
  return good
}

def checkedMapInBlockSpec (w : ℕ) :
    Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (n, cap, as, bs, cs, ds) args => ⨆ (a : ℕ) (b : ℕ) (c : ℕ) (lab : ℕ) (h : ℕ),
    ⌜args = [a, b, c, lab, n, cap, h] ∧
      as.length = n ∧ bs.length = n ∧ cs.length = n ∧ ds.length = n ∧
      a + n < 2 ^ w ∧ b + n < 2 ^ w ∧ c + n < 2 ^ w ∧ lab + n < 2 ^ w ∧
      h + mapCheckSpace n + 3 < 2 ^ w⌝ *
    Assn.list a as * Assn.list b bs * Assn.list c cs * Assn.list lab ds *
    Assn.block h (mapCheckSpace n) * $ (mapCheckBudget n : ℤ)
  post := fun (n, cap, as, bs, cs, ds) args r =>
    ⨆ (a : ℕ) (b : ℕ) (c : ℕ) (lab : ℕ) (h : ℕ),
    ⌜args = [a, b, c, lab, n, cap, h] ∧ r ≤ 1 ∧
      (r = 1 ↔ rawRenditionMapValid n cap as bs cs ds)⌝ *
    Assn.list a as * Assn.list b bs * Assn.list c cs * Assn.list lab ds * Assn.block h (mapCheckSpace n)

private theorem mapWorkspace_zeros (h n : ℕ) :
    Assn.list h (List.replicate (mapCheckSpace n) 0) =
      Assn.list h (List.replicate (n + 1) 0) *
      Assn.list (h + (n + 1)) (List.replicate (3 * n) 0) *
      Assn.free (h + (n + 1) + 3 * n) (n + n) := by
  conv_lhs => rw [mapCheckSpace, List.replicate_add, Assn.list_append, List.length_replicate,
    List.replicate_add (n + 1) (3 * n), Assn.list_append, List.length_replicate]
  simp only [Assn.free, Nat.add_assoc]

private theorem mapWorkspace_join (h n : ℕ) :
    Assn.block h (n + 1) * Assn.block (h + (n + 1)) (3 * n) *
      Assn.block (h + (n + 1) + 3 * n) n * Assn.block (h + (n + 1) + 3 * n + n) n =
      Assn.block h (mapCheckSpace n) := by
  rw [mapCheckSpace, Assn.block_add h (n + 1 + 3 * n), Assn.block_add h (n + 1),
    Assn.block_add (h + (n + 1 + 3 * n)) n, ← Nat.add_assoc h (n + 1) (3 * n)]
  ac_rfl

/-- Clearing the scratch leaves exactly the zeroed arrays required by the raw map check. -/
theorem checkedMapInBlock_meets {w : ℕ} {p : Program} {f fill checkMap : ℕ}
    (hp : p.procs[f]? = some (checkedMapInBlock fill checkMap))
    (hFill : p.procs[fill]? = some WordRAM.Std.fill)
    (hMap : Meets w p checkMap (checkedRawRenditionMapSpec w)) :
    Meets w p f (checkedMapInBlockSpec w) := by
  have hClear := fill_meets (w := w) hFill
  simp only [checkedRawRenditionMapSpec, Assn.tank, Nat.add_zero] at hMap
  sep_enter ⟨n, cap, as, bs, cs, ds⟩ with hal hbl hcl hdl ha hb hc hl hh
  have hh' := hh
  unfold mapCheckSpace at hh'
  have hw : 1 < 2 ^ w := by wr_omega
  simp only [mapCheckBudget]
  sep_step
  sep_apply (show Assn.block h (mapCheckSpace n) = ⨆ zs : List ℕ,
    ⌜zs.length = mapCheckSpace n⌝ * Assn.list h zs from rfl)
  have hz : zs.length = mapCheckSpace n := by assumption
  have hsz : span = zs.length := hspan.trans hz.symm
  sep_step from (zs, 0)
  sep_apply congrArg (fun len => Assn.list h (List.replicate len 0)) hz
  sep_apply mapWorkspace_zeros h n
  sep_step
  sep_step
  sep_step from (n, cap, as, bs, cs, ds)
  sep_apply mapWorkspace_join h n
  simp only [hz, Nat.cast_add]
  sep_run

/-- The layout data of a rendition candidate (Section 4 encoding). -/
structure RenditionWords where
  flags : ℕ
  t0 : List ℕ
  t1 : List ℕ
  t2 : List ℕ
  labels : List ℕ
  outer : ℕ
  cells : List Cell
  center : ℕ

/-- Each flag has one entry in each of the four arrays. -/
def RenditionWords.WellSized (x : RenditionWords) : Prop :=
  x.t0.length = x.flags ∧ x.t1.length = x.flags ∧
    x.t2.length = x.flags ∧ x.labels.length = x.flags

/-- Encode the layout data, regardless of whether the words describe a valid map. -/
def RenditionWords.encode (x : RenditionWords) : List ℕ :=
  [1, x.flags] ++ x.t0 ++ x.t1 ++ x.t2 ++ x.labels ++ [x.outer, x.cells.length] ++
    x.cells.flatMap Cell.encode ++ [x.center]

/-- Read the four arrays and the cell records from an encoded rendition. -/
def RenditionWords.ofRendition (R : Rendition) : RenditionWords :=
  ⟨R.map.F, List.ofFn (fun i => (R.map.t0 i).val), List.ofFn (fun i => (R.map.t1 i).val),
    List.ofFn (fun i => (R.map.t2 i).val), List.ofFn (fun i => labCode (R.map.lab i)),
    R.outer, R.cells, R.center⟩

theorem RenditionWords.wellSized_ofRendition (R : Rendition) : (ofRendition R).WellSized := by
  simp [WellSized, ofRendition]

theorem RenditionWords.encode_ofRendition (R : Rendition) : (ofRendition R).encode = 1 :: R.encode := by
  simp [ofRendition, RenditionWords.encode, Rendition.encode, NodeMap.encode, Map.encode, List.append_assoc]

private theorem four_arrays {n : ℕ} {raw : List ℕ} (h : raw.length = 4 * n) :
    ∃ a b c l : List ℕ, a.length = n ∧ b.length = n ∧ c.length = n ∧ l.length = n ∧
      raw = a ++ b ++ c ++ l := by
  let b := raw.drop n
  let c := b.drop n
  let l := c.drop n
  have hb : b.length = 3 * n := by simp [b, h]; wr_omega
  have hc : c.length = 2 * n := by simp [c, hb]; wr_omega
  have hl : l.length = n := by simp [l, hc]; wr_omega
  refine ⟨raw.take n, b.take n, c.take n, l, ?_, ?_, ?_, hl, ?_⟩
  · rw [List.length_take, h, Nat.min_eq_left (by wr_omega)]
  · rw [List.length_take, hb, Nat.min_eq_left (by wr_omega)]
  · rw [List.length_take, hc, Nat.min_eq_left (by wr_omega)]
  · simp [List.append_assoc, l, List.take_append_drop, c, b]

/-- The bounded cursors recognize exactly complete rendition word strings. -/
theorem checkedRenditionLayoutOffset_iff_words {out : List ℕ} {r : ℕ} :
    checkedRenditionLayoutOffset out r ↔
      ∃ x : RenditionWords, x.WellSized ∧ r = 2 + 4 * x.flags ∧ out = x.encode := by
  rw [checkedRenditionLayoutOffset_iff]
  constructor
  · rintro ⟨F, raw, hlen, hr, hpre, outer, center, cs, hTail⟩
    obtain ⟨a, b, c, l, ha, hb, hc, hl, rfl⟩ := four_arrays hlen
    refine ⟨⟨F, a, b, c, l, outer, cs, center⟩, ⟨ha, hb, hc, hl⟩, hr.trans (congrArg (2 + ·) hlen), ?_⟩
    conv_lhs => rw [← List.take_append_drop r out, hpre, hTail]
    simp [RenditionWords.encode, List.append_assoc]
  · rintro ⟨⟨F, a, b, c, l, outer, cs, center⟩, ⟨ha, hb, hc, hl⟩, hr, rfl⟩
    let raw := a ++ b ++ c ++ l
    have hraw : raw.length = 4 * F := by simp only [raw, List.length_append, ha, hb, hc, hl]; wr_omega
    let suffix := outer :: cs.length :: cs.flatMap Cell.encode ++ [center]
    have henc : (RenditionWords.encode ⟨F, a, b, c, l, outer, cs, center⟩) = (1 :: F :: raw) ++ suffix := by
      simp [RenditionWords.encode, raw, suffix, List.append_assoc]
    have hprefix : (1 :: F :: raw).length = r := by
      change r = 2 + 4 * F at hr
      simp only [List.length_cons, hraw]
      wr_omega
    refine ⟨F, raw, hraw, hr.trans (congrArg (2 + ·) hraw.symm), ?_, outer, center, ?_⟩
    · rw [henc, ← hprefix]
      simp
    · rw [henc, ← hprefix, List.drop_left]
      exact ⟨cs, rfl⟩

private theorem encList_cancel {a b x y : List ℕ} (h : encList a ++ x = encList b ++ y) :
    a = b ∧ x = y := by
  simp only [encList, List.cons_append, List.cons.injEq] at h
  exact List.append_inj h.2 h.1

private theorem cell_cancel {A B : Cell} {a b : List ℕ} (h : A.encode ++ a = B.encode ++ b) :
    A = B ∧ a = b := by
  simp only [Cell.encode, List.append_assoc] at h
  obtain ⟨hp, h'⟩ := encList_cancel h
  obtain ⟨hv, h'⟩ := encList_cancel h'
  obtain ⟨he, h'⟩ := encList_cancel h'
  obtain ⟨hf, hr⟩ := List.cons.inj h'
  refine ⟨?_, hr⟩
  cases A
  cases B
  congr

private theorem cellList_cancel (cs us : List Cell) {a b : List ℕ} (hn : cs.length = us.length)
    (h : cs.flatMap Cell.encode ++ a = us.flatMap Cell.encode ++ b) : cs = us ∧ a = b := by
  induction cs generalizing us with
  | nil =>
    have hnil : us = [] := List.length_eq_zero_iff.mp hn.symm
    subst us
    simpa using h
  | cons c cs ih =>
    cases us with
    | nil => simp at hn
    | cons u us =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨hu, ht⟩ := cell_cancel (A := c) (B := u) h
      obtain ⟨hs, ht⟩ := ih us (by simpa using hn) ht
      exact ⟨congrArg₂ List.cons hu hs, ht⟩

/-- The same tagged encoding cannot describe two different layouts. -/
theorem RenditionWords.eq_of_encode {x y : RenditionWords}
    (hx : x.WellSized) (hy : y.WellSized) (he : x.encode = y.encode) : x = y := by
  rcases hx with ⟨hx0, hx1, hx2, hxl⟩
  rcases hy with ⟨hy0, hy1, hy2, hyl⟩
  simp only [RenditionWords.encode, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
    true_and] at he
  obtain ⟨hf, h⟩ := he
  obtain ⟨h0, h⟩ := List.append_inj h (hx0.trans (hf.trans hy0.symm))
  obtain ⟨h1, h⟩ := List.append_inj h (hx1.trans (hf.trans hy1.symm))
  obtain ⟨h2, h⟩ := List.append_inj h (hx2.trans (hf.trans hy2.symm))
  obtain ⟨hl, h⟩ := List.append_inj h (hxl.trans (hf.trans hyl.symm))
  obtain ⟨ho, h⟩ := List.cons.inj h
  obtain ⟨hn, h⟩ := List.cons.inj h
  obtain ⟨hcs, hc⟩ := cellList_cancel _ _ hn h
  have hc := (List.cons.inj hc).1
  cases x
  cases y
  congr

/-- The map, outer face, cell records and center are uniquely determined by the encoding. -/
theorem rendition_encode_injective : Function.Injective Rendition.encode := by
  intro R U h
  have hWords := RenditionWords.eq_of_encode (RenditionWords.wellSized_ofRendition R)
    (RenditionWords.wellSized_ofRendition U) (by
      rw [RenditionWords.encode_ofRendition, RenditionWords.encode_ofRendition, h])
  have hmap : R.map = U.map :=
    nodeMap_eq_of_tables R.map U.map (congrArg RenditionWords.flags hWords)
      (congrArg RenditionWords.t0 hWords) (congrArg RenditionWords.t1 hWords)
      (congrArg RenditionWords.t2 hWords) (congrArg RenditionWords.labels hWords)
  have ho := congrArg RenditionWords.outer hWords
  have hc := congrArg RenditionWords.cells hWords
  have hctr := congrArg RenditionWords.center hWords
  cases R
  cases U
  congr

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

private theorem renditionArraysCost_mono (S : Society) (x y : RenditionWords) (d : ℕ)
    (hf : x.flags ≤ y.flags) (hk : x.cells.length ≤ y.cells.length)
    (hl : (x.cells.flatMap Cell.encode).length ≤ (y.cells.flatMap Cell.encode).length) :
    renditionArraysCost S x d ≤ renditionArraysCost S y d := by
  simp only [renditionArraysCost, mapCheckBudget, mapCheckSpace, renditionMapCheckCost,
    decodedRenditionCost, outerFaceCost, renditionOwnerCost, renditionCellsAndFacesCost,
    packedCellBudget, packedCellCost, renditionCellCost, cellDepthCost, cellCheckSociety,
    depthTestCost, DepthTestData.limit, scanDepthRoundCost, decodedCrookedBudget,
    pathListRoundCost, segmentPairCost, List.length_replicate]
  gcongr

/-- Use the word bound for each independent size in the array checker. -/
def renditionArraysBudget (S : Society) (n d : ℕ) : ℕ :=
  renditionArraysCost S ⟨n, [], [], [], [], 0, List.replicate n ⟨[], [], [], 0⟩, 0⟩ d

private theorem emptyCells_wordLength (n : ℕ) :
    ((List.replicate n (⟨[], [], [], 0⟩ : Cell)).flatMap Cell.encode).length = 4 * n := by
  simp [List.length_flatMap, Cell.encode, encList]
  wr_omega

/-- Reserving room for longer candidates only increases the credit budget. -/
theorem renditionArraysBudget_mono (S : Society) {n m d : ℕ} (h : n ≤ m) :
    renditionArraysBudget S n d ≤ renditionArraysBudget S m d := by
  unfold renditionArraysBudget
  apply renditionArraysCost_mono
  · exact h
  · simpa using h
  · simp only [emptyCells_wordLength]
    exact Nat.mul_le_mul_left 4 h

/-- All three sizes in the checker fit under the bound from the complete encoding. -/
theorem renditionArraysCost_le (S : Society) (x : RenditionWords) (n d : ℕ)
    (hx : x.WellSized) (h : x.encode.length ≤ n) :
    renditionArraysCost S x d ≤ renditionArraysBudget S n d := by
  let c : Cell := ⟨[], [], [], 0⟩
  let y : RenditionWords := ⟨n, [], [], [], [], 0, List.replicate n c, 0⟩
  have hl : (x.cells.flatMap Cell.encode).length ≤ n := by
    simp only [RenditionWords.encode, List.length_append] at h
    wr_omega
  have hk : x.cells.length ≤ n := (cells_length_le_words x.cells).trans hl
  have hF : x.flags ≤ n := by
    have hx0 := hx.1
    simp only [RenditionWords.encode, List.length_append, hx0] at h
    wr_omega
  have hY : (y.cells.flatMap Cell.encode).length = 4 * n := emptyCells_wordLength n
  apply renditionArraysCost_mono S x y d hF (by simpa [y] using hk)
  rw [hY]
  wr_omega

/-- Bound the reusable map block, society vertex-code array, face array, and cell workspace. -/
def taggedRenditionSpace (S : Society) (n : ℕ) : ℕ :=
  mapCheckSpace n + S.sites.length + (n + 1) + (n + cellDepthSpace S.graph) + 3

end MinorDecomp

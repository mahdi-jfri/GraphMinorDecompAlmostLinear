module

public import MinorDecomp.Drivers.SmallSocietyRenditionLayout
public import MinorDecomp.Drivers.SmallSocietyDecodeMap

/-!
# Interpreting a tagged rendition word string

A successful layout scan determines the array boundaries. After the
map check the arrays determine at most one rendition.
-/

@[expose] public section

namespace MinorDecomp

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

end MinorDecomp

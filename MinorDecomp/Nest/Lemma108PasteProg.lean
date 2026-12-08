module

public import MinorDecomp.Nest.Lemma108PasteNode
public import MinorDecomp.Nest.Lemma108PasteCell
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Two procedures of the entry `pasteEntry` of the program of Lemma 10.8

* `l108PZ`: write the deleted vertices of the parent, those of the split and then the images of
  those of the two children, read through the lists of the embeddings (`pcMapCopy`).
* `l108Conv`: copy the words of a surface rendition whose first cell is on the outer face as the
  words of its disk rendition (`SurfaceRendition.toDisk`): the map, the face of the first cell,
  the number of the other cells, the other cells, and `0`.
* `l108_encParts6`, `l108_region_block`: the six parts of the glue, and the area of one paste as a
  block.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## The six parts of the glue -/

/-- The words of six parts: the header, then the parts. -/
theorem l108_encParts6 (a b c d e f : List ℕ) :
    encParts [a, b, c, d, e, f] =
      [6, 8, 8 + a.length, 8 + a.length + b.length, 8 + a.length + b.length + c.length,
        8 + a.length + b.length + c.length + d.length,
        8 + a.length + b.length + c.length + d.length + e.length,
        8 + a.length + b.length + c.length + d.length + e.length + f.length] ++
      (a ++ (b ++ (c ++ (d ++ (e ++ f))))) := by
  simp [encParts, partStarts]

/-! ## Areas as blocks -/

/-- A list right after something that is a block makes a longer block. -/
theorem l108_list_after {P : Assn} {a n b : ℕ} {l : List ℕ} (hP : P ≤ Assn.block a n)
    (hb : b = a + n) : P * Assn.list b l ≤ Assn.block a (n + l.length) :=
  le_trans (Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block rfl)) (surf_block_after hP hb)

/-- The area of one call of the paste: the header, a block, the output and a block. -/
theorem l108_region_block {h oP v x y : ℕ} {out : List ℕ} (h1 : h + 2 ≤ oP)
    (h2 : oP + out.length ≤ v) :
    (h ↦ x) * (h + 1 ↦ y) * Assn.block (h + 2) (oP - (h + 2)) * Assn.list oP out *
      Assn.block (oP + out.length) (v - (oP + out.length)) ≤ Assn.block h (v - h) := by
  have e : (h ↦ x) * (h + 1 ↦ y) = Assn.list h [x, y] := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one]
  rw [e, show v - h = 2 + (oP - (h + 2)) + out.length + (v - (oP + out.length)) by wr_omega]
  exact surf_block_after (l108_list_after (surf_block_after (Assn.list_le_block rfl) rfl)
    (by wr_omega)) (by wr_omega)

/-! ## The deleted vertices of the parent -/

/-- Write `Zl`, then the `k₁` words after `o1P` read through the table at `t1P`, then the `k₂`
words after `o2P` read through the table at `t2P`, where `k₁` and `k₂` are the words at `o1P`
and `o2P`. Return the number of words written. -/
wram_def l108PZ (copyP mapP : ℕ) (zlP, zl, o1P, t1P, t1l, o2P, t2P, t2l, zA) {
  c0 := copyP(zlP, 0, zA, 0, zl)
  k1 := mem[o1P]
  c1 := mapP(o1P + 1, k1, t1P, t1l, zA, zl)
  k2 := mem[o2P]
  c2 := mapP(o2P + 1, k2, t2P, t2l, zA, zl + k1)
  return zl + k1 + k2
}

/-- `l108PZ` writes `Zl ++ Z₁.map T₁ ++ Z₂.map T₂`, where `Zᵢ` is the list at the start of the
answer `encList Zᵢ ++ Bᵢ` of child `i`. -/
def l108PZSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (Zl, Z₁, B₁, T₁, Z₂, B₂, T₂) args =>
    ⨆ (zlP : ℕ) (o1P : ℕ) (t1P : ℕ) (o2P : ℕ) (t2P : ℕ) (zA : ℕ),
    ⌜args = [zlP, Zl.length, o1P, t1P, T₁.length, o2P, t2P, T₂.length, zA] ∧ 1 < 2 ^ w ∧
      o1P + (encList Z₁ ++ B₁).length < 2 ^ w ∧ o2P + (encList Z₂ ++ B₂).length < 2 ^ w ∧
      zA + (Zl.length + Z₁.length + Z₂.length) < 2 ^ w⌝ *
    Assn.list zlP Zl * Assn.list o1P (encList Z₁ ++ B₁) * Assn.list t1P T₁ *
    Assn.list o2P (encList Z₂ ++ B₂) * Assn.list t2P T₂ *
    Assn.free zA (Zl.length + Z₁.length + Z₂.length)
  post := fun (Zl, Z₁, B₁, T₁, Z₂, B₂, T₂) args v =>
    ⨆ (zlP : ℕ) (o1P : ℕ) (t1P : ℕ) (o2P : ℕ) (t2P : ℕ) (zA : ℕ),
    ⌜args = [zlP, Zl.length, o1P, t1P, T₁.length, o2P, t2P, T₂.length, zA] ∧
      v = Zl.length + Z₁.length + Z₂.length⌝ *
    Assn.list zlP Zl * Assn.list o1P (encList Z₁ ++ B₁) * Assn.list t1P T₁ *
    Assn.list o2P (encList Z₂ ++ B₂) * Assn.list t2P T₂ *
    Assn.list zA (Zl ++ Z₁.map (T₁.getD · 0) ++ Z₂.map (T₂.getD · 0))

private theorem l108_drop_one_take (Z B : List ℕ) :
    ((encList Z ++ B).drop 1).take Z.length = Z := by
  simp [encList]

/-- `l108PZ` meets `l108PZSpec` in time `21 |Zl| + 40 (|Z₁| + |Z₂|) + 100`. -/
theorem l108PZ_meets {w : ℕ} {p : Program} {f copyP mapP : ℕ}
    (hproc : p.procs[f]? = some (l108PZ copyP mapP))
    (hcopy : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15))
    (hmap : Meets w p mapP ((pcMapCopySpec w).withCost fun x _ => 40 * x.2.2.1 + 20)) :
    Meets w p f ((l108PZSpec w).withCost fun x _ =>
      21 * x.1.length + 40 * (x.2.1.length + x.2.2.2.2.1.length) + 100) := by
  sep_enter ⟨Zl, Z₁, B₁, T₁, Z₂, B₂, T₂⟩ with hw ho1 ho2 hzA
  have hl1 : 0 < (encList Z₁ ++ B₁).length := by simp [encList]
  have hl2 : 0 < (encList Z₂ ++ B₂).length := by simp [encList]
  sep_apply (show Assn.free zA (Zl.length + Z₁.length + Z₂.length) =
      Assn.list zA (List.replicate (Zl.length + Z₁.length + Z₂.length) 0) from rfl)
  sep_step from (Zl, List.replicate (Zl.length + Z₁.length + Z₂.length) 0, 0, 0, Zl.length)
  rw [List.take_zero, List.nil_append, List.drop_zero, List.take_length, Nat.zero_add,
    List.drop_replicate, show Zl.length + Z₁.length + Z₂.length - Zl.length =
      Z₁.length + Z₂.length by wr_omega]
  sep_step
  obtain rfl : k1 = Z₁.length := by rw [hk1]; simp [encList]
  sep_step from (encList Z₁ ++ B₁, 1, Z₁.length, T₁, Zl, Z₁.length + Z₂.length)
  rw [l108_drop_one_take, show Z₁.length + Z₂.length - Z₁.length = Z₂.length by wr_omega]
  sep_step
  obtain rfl : k2 = Z₂.length := by rw [hk2]; simp [encList]
  sep_step from (encList Z₂ ++ B₂, 1, Z₂.length, T₂, Zl ++ Z₁.map (T₁.getD · 0), Z₂.length)
  rw [l108_drop_one_take, Nat.sub_self, List.replicate_zero, List.append_nil]
  sep_step
  all_goals first | wr_omega | (simp [encList]; wr_omega)

/-! ## The disk rendition of the result -/

/-- The free area of `l108Conv`: the map, two words, the cells, and the last word. -/
theorem l108_conv_split (d a r : ℕ) : Assn.free d (a + 3 + r) =
    Assn.free d a * (d + a ↦ 0) * (d + a + 1 ↦ 0) * Assn.free (d + a + 2) r *
      (d + a + 2 + r ↦ 0) := by
  have e : ∀ x, Assn.free x 1 = (x ↦ 0) := fun x => by simp [Assn.free]
  rw [show a + 3 + r = a + 1 + 1 + r + 1 by wr_omega, Assn.free_add', Assn.free_add',
    Assn.free_add', Assn.free_add', e, e, e, show d + (a + 1 + 1 + r) = d + a + 2 + r by wr_omega,
    show d + (a + 1 + 1) = d + a + 2 by wr_omega, show d + (a + 1) = d + a + 1 by wr_omega]

/-- The words of `l108Conv` make the words of the disk rendition. -/
theorem l108_conv_join (d : ℕ) (E RW : List ℕ) (x y a : ℕ) (ha : a = E.length) :
    Assn.list d E * (d + a ↦ x) * (d + a + 1 ↦ y) * Assn.list (d + a + 2) RW *
      (d + a + 2 + RW.length ↦ 0) = Assn.list d (E ++ x :: y :: (RW ++ [0])) := by
  subst ha
  simp only [Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one,
    show d + E.length + 1 + 1 = d + E.length + 2 by wr_omega, mul_assoc]

/-- The words of the surface rendition with the map `M`, the cell on the outer face `f` with the
society vertices `Ω`, and the cells `rest`. -/
def l108SurfW (M : NodeMap) (Ω : List ℕ) (f : ℕ) (rest : List Cell) : List ℕ :=
  (⟨M, l108OuterCell Ω f :: rest⟩ : SurfaceRendition).words

/-- The words of its disk rendition. -/
def l108DiskW (M : NodeMap) (f : ℕ) (rest : List Cell) : List ℕ :=
  (⟨M, f, rest, 0⟩ : Rendition).encode

theorem l108SurfW_eq (M : NodeMap) (Ω : List ℕ) (f : ℕ) (rest : List Cell) :
    l108SurfW M Ω f rest = M.encode ++ ((rest.length + 1) :: Ω.length :: Ω ++
      (Ω.length :: Ω ++ (0 :: f :: rest.flatMap Cell.encode))) := by
  simp [l108SurfW, SurfaceRendition.words, l108OuterCell, Cell.encode, encList]

theorem l108DiskW_eq (M : NodeMap) (f : ℕ) (rest : List Cell) :
    l108DiskW M f rest = M.encode ++ (f :: rest.length :: (rest.flatMap Cell.encode ++ [0])) := by
  simp [l108DiskW, Rendition.encode]

/-- Copy the words of a surface rendition whose first cell is on the outer face, at `rP`, as the
words of its disk rendition, to `dst`. Return the number of words written. -/
wram_def l108Conv (copyP : ℕ) (rP, rl, dst) {
  fF := mem[rP]
  mL := 4 * fF + 1
  nc := mem[rP + mL]
  ks := mem[rP + mL + 1]
  fo := mem[rP + mL + 2 * ks + 4]
  c := copyP(rP, 0, dst, 0, mL)
  mem[dst + mL] := fo
  mem[dst + mL + 1] := nc - 1
  rs := mL + 2 * ks + 5
  c := copyP(rP, rs, dst + mL + 2, 0, rl - rs)
  return mL + 3 + (rl - rs)
}

/-- `l108Conv` writes the words of the disk rendition. The last word of the free area, the
distinguished cell `0`, is not written: it is already `0`. -/
def l108ConvSpec (w : ℕ) : Spec (NodeMap × List ℕ × ℕ × List Cell) where
  pre := fun (M, Ω, f, rest) args => ⨆ (rP : ℕ) (dst : ℕ),
    ⌜args = [rP, (l108SurfW M Ω f rest).length, dst] ∧ 1 < 2 ^ w ∧
      rP + (l108SurfW M Ω f rest).length < 2 ^ w ∧
      dst + (l108DiskW M f rest).length < 2 ^ w⌝ *
    Assn.list rP (l108SurfW M Ω f rest) * Assn.free dst (l108DiskW M f rest).length
  post := fun (M, Ω, f, rest) args v => ⨆ (rP : ℕ) (dst : ℕ),
    ⌜args = [rP, (l108SurfW M Ω f rest).length, dst] ∧ v = (l108DiskW M f rest).length⌝ *
    Assn.list rP (l108SurfW M Ω f rest) * Assn.list dst (l108DiskW M f rest)

set_option maxHeartbeats 1000000 in
/-- `l108Conv` meets `l108ConvSpec` in time `21` times the length of the input, plus `100`. -/
theorem l108Conv_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hproc : p.procs[f]? = some (l108Conv copyP))
    (hcopy : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((l108ConvSpec w).withCost fun x _ =>
      21 * (l108SurfW x.1 x.2.1 x.2.2.1 x.2.2.2).length + 100) := by
  sep_enter ⟨M, Ω, f0, rest⟩ with hw hrP hdst
  have hML := surf_encode_length M
  wr_set W := l108SurfW M Ω f0 rest with hW
  wr_set RW := rest.flatMap Cell.encode with hRW
  have hWe := l108SurfW_eq M Ω f0 rest
  rw [← hW, ← hRW] at hWe
  have hDe := l108DiskW_eq M f0 rest
  rw [← hRW] at hDe
  have hWl : W.length = 4 * M.F + 1 + 2 * Ω.length + 5 + RW.length := by
    rw [hWe]; simp; wr_omega
  have hDl : (l108DiskW M f0 rest).length = 4 * M.F + 1 + 3 + RW.length := by
    rw [hDe]; simp; wr_omega
  have hF : W.getD 0 0 = M.F := by
    rw [hWe, List.getD_append _ _ _ _ (by wr_omega)]
    simp [NodeMap.encode, Map.encode]
  have hnc : W.getD (4 * M.F + 1) 0 = rest.length + 1 := by
    rw [hWe, List.getD_append_right _ _ _ _ (by wr_omega), show 4 * M.F + 1 - M.encode.length = 0
      by wr_omega]
    rfl
  have hks : W.getD (4 * M.F + 1 + 1) 0 = Ω.length := by
    rw [hWe, List.getD_append_right _ _ _ _ (by wr_omega), show 4 * M.F + 1 + 1 - M.encode.length = 1
      by wr_omega]
    rfl
  wr_set P := M.encode ++ [rest.length + 1, Ω.length] ++ Ω ++ [Ω.length] ++ Ω ++ [0, f0] with hP
  have hWP : W = P ++ RW := by rw [hWe, hP]; simp
  have hPl : P.length = 4 * M.F + 1 + 2 * Ω.length + 5 := by rw [hP]; simp; wr_omega
  have hfo : W.getD (4 * M.F + 1 + 2 * Ω.length + 4) 0 = f0 := by
    rw [hWP, List.getD_append _ _ _ _ (by wr_omega), hP,
      List.getD_append_right _ _ _ _ (by simp; wr_omega),
      show 4 * M.F + 1 + 2 * Ω.length + 4 -
        (M.encode ++ [rest.length + 1, Ω.length] ++ Ω ++ [Ω.length] ++ Ω).length = 1 by
        simp; wr_omega]
    rfl
  have hhead : (W.drop 0).take (4 * M.F + 1) = M.encode := by
    rw [List.drop_zero, hWe]
    exact List.take_left' (by wr_omega)
  have htail : (W.drop (4 * M.F + 1 + 2 * Ω.length + 5)).take
      (W.length - (4 * M.F + 1 + 2 * Ω.length + 5)) = RW := by
    rw [← hPl, hWP, List.drop_left, List.length_append, Nat.add_sub_cancel_left, List.take_length]
  rw [hDl, show 4 * M.F + 1 + 3 + RW.length = 4 * M.F + 1 + 3 + RW.length from rfl,
    l108_conv_split]
  have e0 : W[0]'(by wr_omega) = M.F := surf_getElem_of_getD hF rfl (by wr_omega)
  have e1 : W[4 * M.F + 1]'(by wr_omega) = rest.length + 1 := surf_getElem_of_getD hnc rfl (by wr_omega)
  have e2 : W[4 * M.F + 1 + 1]'(by wr_omega) = Ω.length := surf_getElem_of_getD hks rfl (by wr_omega)
  have e3 : W[4 * M.F + 1 + 2 * Ω.length + 4]'(by wr_omega) = f0 :=
    surf_getElem_of_getD hfo rfl (by wr_omega)
  sep_step
  simp only [e0]
  sep_step
  subst hmL
  sep_step
  obtain rfl : nc = rest.length + 1 := hnc_1.trans e1
  sep_step
  obtain rfl : ks = Ω.length := hks_1.trans e2
  sep_step
  obtain rfl : fo = f0 := hfo_1.trans (surf_getElem_of_getD hfo (by wr_omega) (by wr_omega))
  sep_apply (show Assn.free dst (4 * M.F + 1) =
      Assn.list dst (List.replicate (4 * M.F + 1) 0) from rfl)
  sep_step from (W, List.replicate (4 * M.F + 1) 0, 0, 0, 4 * M.F + 1)
  rw [List.take_zero, List.nil_append, hhead, Nat.zero_add, List.drop_replicate, Nat.sub_self,
    List.replicate_zero, List.append_nil]
  sep_step
  sep_step
  sep_step
  sep_apply (show Assn.free (dst + (4 * M.F + 1) + 2) RW.length =
      Assn.list (dst + (4 * M.F + 1) + 2) (List.replicate RW.length 0) from rfl)
  sep_step from (W, List.replicate RW.length 0, 4 * M.F + 1 + 2 * Ω.length + 5, 0,
    W.length - (4 * M.F + 1 + 2 * Ω.length + 5))
  subst hrs
  rw [htail, List.take_zero, List.nil_append, Nat.zero_add,
    show W.length - (4 * M.F + 1 + 2 * Ω.length + 5) = RW.length by wr_omega, List.drop_replicate,
    Nat.sub_self, List.replicate_zero, List.append_nil]
  sep_apply (l108_conv_join dst M.encode RW fo rest.length (4 * M.F + 1) (by wr_omega))
  rw [← hDe]
  sep_step

end

end MinorDecomp

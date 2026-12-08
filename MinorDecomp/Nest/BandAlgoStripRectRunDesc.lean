/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunSizes
public import MinorDecomp.Nest.BandAlgoStripRectRunHelp
import MinorDecomp.Nest.BandAlgoStripRectRunMapFacts
import WordRAM.Sep.Tactic
import WordRAM.Sep.Bridge
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The descriptor of the rectangle of a strip: `bandStripRectDesc`

The last step of `bandStripRect` writes the `38` words of the descriptor of `x.rect`
(`LhRunRectPtrs.desc`) at the heap pointer `hp`: sixteen numbers, then the places of the tables.
The tables lie in slots of `S` words from `b = hp + 38`, at the places `bandStripRectPtrs`.

Most numbers are values of the steps before, passed as arguments, or words of their slots: the
corners and the boundary places (slot `23`), the numbers of nodes of the two traced paths
(slot `51`), the outer flag of the rectangle (slot `80`), and the last offsets of the cells
(slots `84`, `86`, `88`). The lengths of `inX` and `inY` are the gaps between the boundary places of
the two paths (`desc_eq`).

The program writes the descriptor in seven pieces of six words (`bandStripRectDescPiecesSpec`).
The pieces are joined after the proof of the program, by weakening its spec: joining them inside
that proof made its proof term too deep for the kernel.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- **The places of the tables of `x.rect`**, in the slots of `S` words from `b`, with the
descriptor at `hp`. -/
def bandStripRectPtrs (hp b S : ℕ) : LhRunRectPtrs :=
  ⟨hp, b, b + S, b + 2 * S, b + 3 * S, b + 72 * S, b + 73 * S, b + 74 * S, b + 79 * S,
    b + 81 * S, b + 82 * S, b + 83 * S, b + 84 * S, b + 85 * S, b + 86 * S, b + 87 * S,
    b + 88 * S, b + 89 * S, b + 90 * S, b + 4 * S, b + 91 * S, b + 5 * S, b + 92 * S⟩

end

public section

namespace BandStripRectInput

variable {x : BandStripRectInput}

/-- **The descriptor of `x.rect`**, word by word, in the main case. -/
theorem desc_eq (h : BandStripFacts x) (g : x.Guards) (hp b S : ℕ) :
    (bandStripRectPtrs hp b S).desc x.rect =
      [x.rect.Zl.length, x.sp.Q_orig.encode.length, (MrectG g).F, fRectG g,
        (rectCellsG g).length, x.rect.x1, x.rect.xR, x.rect.yR, x.rect.y1,
        x.iR - x.i1 - 1, (trRG g).2.length - 2, x.j1 - x.jR - 1, (trLG g).2.length - 2,
        ((rectCellsG g).map Cell.ports).flatten.length,
        ((rectCellsG g).map Cell.verts).flatten.length,
        ((rectCellsG g).map Cell.edges).flatten.length,
        b, b + S, b + 2 * S, b + 3 * S, b + 72 * S, b + 73 * S, b + 74 * S, b + 79 * S,
        b + 81 * S, b + 82 * S, b + 83 * S, b + 84 * S, b + 85 * S, b + 86 * S, b + 87 * S,
        b + 88 * S, b + 89 * S, b + 90 * S, b + 4 * S, b + 91 * S, b + 5 * S, b + 92 * S] := by
  obtain ⟨hM, hf, hc, -, -, hR, hL⟩ := x.rect_main g
  obtain ⟨-, hiX, -, hjY⟩ := banks_of h
  have hX : x.rect.inX.length = x.iR - x.i1 - 1 := by
    rw [rect_inX, List.length_map, List.length_take, List.length_drop]; wr_omega
  have hY : x.rect.inY.length = x.j1 - x.jR - 1 := by
    rw [rect_inY, List.length_map, List.length_take, List.length_drop]; wr_omega
  simp only [LhRunRectPtrs.desc, bandStripRectPtrs, hM, hf, hc, hR, hL, hX, hY,
    rails_S_encode_length h, List.length_map, List.length_dropLast, List.length_tail, Nat.sub_sub,
    Nat.reduceAdd]

end BandStripRectInput

/-- The last offset of the lists of a list, read by place. -/
theorem bandRect_csrListOffs_map_getElem {α : Type*} (O : List α) (f : α → List ℕ)
    (h : O.length < (csrListOffs (O.map f)).length) :
    (csrListOffs (O.map f))[O.length] = (O.map f).flatten.length := by
  have e := bandRect_csrListOffs_getD_length (O.map f)
  rw [List.length_map, List.getD_eq_getElem _ _ h] at e
  exact e

/-- Six free words, then six, and so on: the `38` words of a descriptor. -/
private theorem desc_free_chunks (p : ℕ) :
    Assn.free p 38 =
      Assn.list p [0, 0, 0, 0, 0, 0] * Assn.list (p + 6) [0, 0, 0, 0, 0, 0] *
      Assn.list (p + 12) [0, 0, 0, 0, 0, 0] * Assn.list (p + 18) [0, 0, 0, 0, 0, 0] *
      Assn.list (p + 24) [0, 0, 0, 0, 0, 0] * Assn.list (p + 30) [0, 0, 0, 0, 0, 0] *
      Assn.list (p + 36) [0, 0] := by
  rw [show Assn.free p 38 = Assn.list p (List.replicate 38 0) from rfl]
  rw [show List.replicate 38 0 = [0, 0, 0, 0, 0, 0] ++ ([0, 0, 0, 0, 0, 0] ++
    ([0, 0, 0, 0, 0, 0] ++ ([0, 0, 0, 0, 0, 0] ++ ([0, 0, 0, 0, 0, 0] ++
      ([0, 0, 0, 0, 0, 0] ++ [0, 0]))))) from rfl]
  simp only [Assn.list_append, List.length_cons, List.length_nil, Nat.reduceAdd, add_assoc,
    mul_assoc]

/-- The chunks of six words of a descriptor, joined. -/
private theorem desc_join_chunks (p : ℕ) (a b c d e f r : List ℕ) (ha : a.length = 6)
    (hb : b.length = 6) (hc : c.length = 6) (hd : d.length = 6) (he : e.length = 6)
    (hf : f.length = 6) :
    Assn.list p a * Assn.list (p + 6) b * Assn.list (p + 12) c * Assn.list (p + 18) d *
      Assn.list (p + 24) e * Assn.list (p + 30) f * Assn.list (p + 36) r =
      Assn.list p (a ++ b ++ c ++ d ++ e ++ f ++ r) := by
  simp only [Assn.list_append, List.length_append, ha, hb, hc, hd, he, hf, Nat.reduceAdd,
    mul_assoc]

/-- The chunks of six words of a descriptor, joined, word by word. -/
private theorem desc_join (p : ℕ) {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
    v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 : ℕ} :
    Assn.list p [v0, v1, v2, v3, v4, v5] * Assn.list (p + 6) [v6, v7, v8, v9, v10, v11] *
      Assn.list (p + 12) [v12, v13, v14, v15, v16, v17] *
      Assn.list (p + 18) [v18, v19, v20, v21, v22, v23] *
      Assn.list (p + 24) [v24, v25, v26, v27, v28, v29] *
      Assn.list (p + 30) [v30, v31, v32, v33, v34, v35] * Assn.list (p + 36) [v36, v37] =
      Assn.list p [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17,
        v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35,
        v36, v37] :=
  desc_join_chunks p _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl

end

/-! ### The program -/

@[expose] public section

/-- Write the descriptor of the rectangle at `hp`, with its tables in the slots of `S` words from
`b`. -/
wram_def bandStripRectDesc (hp, b, S, nZ, q, FR, kc) {
  x1 := mem[b + 23 * S]
  xR := mem[b + 23 * S + 1]
  yR := mem[b + 23 * S + 2]
  y1 := mem[b + 23 * S + 3]
  i1 := mem[b + 23 * S + 4]
  iR := mem[b + 23 * S + 5]
  jR := mem[b + 23 * S + 6]
  j1 := mem[b + 23 * S + 7]
  nR := mem[b + 51 * S]
  nL := mem[b + 51 * S + 1]
  fR := mem[b + 80 * S]
  tp := mem[b + 84 * S + kc]
  tv := mem[b + 86 * S + kc]
  te := mem[b + 88 * S + kc]
  mem[hp] := nZ
  mem[hp + 1] := q
  mem[hp + 2] := FR
  mem[hp + 3] := fR
  mem[hp + 4] := kc
  mem[hp + 5] := x1
  mem[hp + 6] := xR
  mem[hp + 7] := yR
  mem[hp + 8] := y1
  mem[hp + 9] := iR - i1 - 1
  mem[hp + 10] := nR - 2
  mem[hp + 11] := j1 - jR - 1
  mem[hp + 12] := nL - 2
  mem[hp + 13] := tp
  mem[hp + 14] := tv
  mem[hp + 15] := te
  mem[hp + 16] := b
  mem[hp + 17] := b + S
  mem[hp + 18] := b + 2 * S
  mem[hp + 19] := b + 3 * S
  mem[hp + 20] := b + 72 * S
  mem[hp + 21] := b + 73 * S
  mem[hp + 22] := b + 74 * S
  mem[hp + 23] := b + 79 * S
  mem[hp + 24] := b + 81 * S
  mem[hp + 25] := b + 82 * S
  mem[hp + 26] := b + 83 * S
  mem[hp + 27] := b + 84 * S
  mem[hp + 28] := b + 85 * S
  mem[hp + 29] := b + 86 * S
  mem[hp + 30] := b + 87 * S
  mem[hp + 31] := b + 88 * S
  mem[hp + 32] := b + 89 * S
  mem[hp + 33] := b + 90 * S
  mem[hp + 34] := b + 4 * S
  mem[hp + 35] := b + 91 * S
  mem[hp + 36] := b + 5 * S
  mem[hp + 37] := b + 92 * S
  return hp
}

/-- The cost of `bandStripRectDesc`: a constant. -/
def bandStripRectDescCost : ℕ := 600

/-- **The spec of `bandStripRectDesc`.** The pre owns the slots that the descriptor reads, and
`38` free words at `hp`. The post writes the descriptor of `x.rect` there. -/
def bandStripRectDescSpec (w : ℕ) : Spec BandStripRectInput where
  pre := fun x args =>
    let S := 8 * x.unit
    ⨆ (hp : ℕ) (b : ℕ) (g : x.Guards),
      let O := BandStripRectInput.rectCellsG g
      ⌜args = [hp, b, S, x.rect.Zl.length, x.sp.Q_orig.encode.length,
          (BandStripRectInput.MrectG g).F, O.length] ∧ BandStripFacts x ∧
        hp + 38 ≤ b ∧ b + 93 * S < 2 ^ w⌝ *
      Assn.list (b + 23 * S) [x.rect.x1, x.rect.xR, x.rect.yR, x.rect.y1, x.i1, x.iR, x.jR, x.j1] *
      Assn.list (b + 51 * S) [(BandStripRectInput.trRG g).2.length,
        (BandStripRectInput.trLG g).2.length, (x.MtrG g.hOut).F] *
      Assn.list (b + 80 * S) [BandStripRectInput.fRectG g] *
      Assn.list (b + 84 * S) (csrListOffs (O.map Cell.ports)) *
      Assn.list (b + 86 * S) (csrListOffs (O.map Cell.verts)) *
      Assn.list (b + 88 * S) (csrListOffs (O.map Cell.edges)) *
      Assn.free hp 38
  post := fun x args ret =>
    let S := 8 * x.unit
    ⨆ (hp : ℕ) (b : ℕ) (g : x.Guards),
      let O := BandStripRectInput.rectCellsG g
      ⌜args = [hp, b, S, x.rect.Zl.length, x.sp.Q_orig.encode.length,
          (BandStripRectInput.MrectG g).F, O.length] ∧ ret = hp⌝ *
      Assn.list (b + 23 * S) [x.rect.x1, x.rect.xR, x.rect.yR, x.rect.y1, x.i1, x.iR, x.jR, x.j1] *
      Assn.list (b + 51 * S) [(BandStripRectInput.trRG g).2.length,
        (BandStripRectInput.trLG g).2.length, (x.MtrG g.hOut).F] *
      Assn.list (b + 80 * S) [BandStripRectInput.fRectG g] *
      Assn.list (b + 84 * S) (csrListOffs (O.map Cell.ports)) *
      Assn.list (b + 86 * S) (csrListOffs (O.map Cell.verts)) *
      Assn.list (b + 88 * S) (csrListOffs (O.map Cell.edges)) *
      Assn.list hp ((bandStripRectPtrs hp b (8 * x.unit)).desc x.rect)

/-- The spec of `bandStripRectDesc` with the descriptor in its seven pieces of six words, as the
program writes it, and the facts of the strip kept. -/
def bandStripRectDescPiecesSpec (w : ℕ) : Spec BandStripRectInput where
  pre := fun x args =>
    let S := 8 * x.unit
    ⨆ (hp : ℕ) (b : ℕ) (g : x.Guards),
      let O := BandStripRectInput.rectCellsG g
      ⌜args = [hp, b, S, x.rect.Zl.length, x.sp.Q_orig.encode.length,
          (BandStripRectInput.MrectG g).F, O.length] ∧ BandStripFacts x ∧
        hp + 38 ≤ b ∧ b + 93 * S < 2 ^ w⌝ *
      Assn.list (b + 23 * S) [x.rect.x1, x.rect.xR, x.rect.yR, x.rect.y1, x.i1, x.iR, x.jR, x.j1] *
      Assn.list (b + 51 * S) [(BandStripRectInput.trRG g).2.length,
        (BandStripRectInput.trLG g).2.length, (x.MtrG g.hOut).F] *
      Assn.list (b + 80 * S) [BandStripRectInput.fRectG g] *
      Assn.list (b + 84 * S) (csrListOffs (O.map Cell.ports)) *
      Assn.list (b + 86 * S) (csrListOffs (O.map Cell.verts)) *
      Assn.list (b + 88 * S) (csrListOffs (O.map Cell.edges)) *
      Assn.free hp 38
  post := fun x args ret =>
    let S := 8 * x.unit
    ⨆ (hp : ℕ) (b : ℕ) (g : x.Guards),
      let O := BandStripRectInput.rectCellsG g
      ⌜args = [hp, b, S, x.rect.Zl.length, x.sp.Q_orig.encode.length,
          (BandStripRectInput.MrectG g).F, O.length] ∧ ret = hp ∧ BandStripFacts x⌝ *
      Assn.list (b + 23 * S) [x.rect.x1, x.rect.xR, x.rect.yR, x.rect.y1, x.i1, x.iR, x.jR, x.j1] *
      Assn.list (b + 51 * S) [(BandStripRectInput.trRG g).2.length,
        (BandStripRectInput.trLG g).2.length, (x.MtrG g.hOut).F] *
      Assn.list (b + 80 * S) [BandStripRectInput.fRectG g] *
      Assn.list (b + 84 * S) (csrListOffs (O.map Cell.ports)) *
      Assn.list (b + 86 * S) (csrListOffs (O.map Cell.verts)) *
      Assn.list (b + 88 * S) (csrListOffs (O.map Cell.edges)) *
      Assn.list hp [x.rect.Zl.length, x.sp.Q_orig.encode.length,
        (BandStripRectInput.MrectG g).F, BandStripRectInput.fRectG g, O.length, x.rect.x1] *
      Assn.list (hp + 6) [x.rect.xR, x.rect.yR, x.rect.y1, x.iR - x.i1 - 1,
        (BandStripRectInput.trRG g).2.length - 2, x.j1 - x.jR - 1] *
      Assn.list (hp + 12) [(BandStripRectInput.trLG g).2.length - 2,
        (O.map Cell.ports).flatten.length, (O.map Cell.verts).flatten.length,
        (O.map Cell.edges).flatten.length, b, b + S] *
      Assn.list (hp + 18) [b + 2 * S, b + 3 * S, b + 72 * S, b + 73 * S, b + 74 * S, b + 79 * S] *
      Assn.list (hp + 24) [b + 81 * S, b + 82 * S, b + 83 * S, b + 84 * S, b + 85 * S, b + 86 * S] *
      Assn.list (hp + 30) [b + 87 * S, b + 88 * S, b + 89 * S, b + 90 * S, b + 4 * S, b + 91 * S] *
      Assn.list (hp + 36) [b + 5 * S, b + 92 * S]

end

/-! ### The proof -/

-- The proof below never unfolds the tables of the strip. Lean would try to unfold them when it
-- compares two facts that differ, which is slow, so they are irreducible here.
attribute [local irreducible] BandStripRectInput.Sst BandStripRectInput.MtrG
  BandStripRectInput.MrimH BandStripRectInput.csTrH BandStripRectInput.cs1G BandStripRectInput.trRG
  BandStripRectInput.trLG BandStripRectInput.i1 BandStripRectInput.iR BandStripRectInput.jR
  BandStripRectInput.j1 BandStripRectInput.unit BandStripRectInput.MrectG
  BandStripRectInput.fRectG BandStripRectInput.rectCellsG letterStripRectDet

open BandStripRectInput in
set_option maxHeartbeats 4000000 in
theorem bandStripRectDesc_meets_pieces {w : ℕ} {p : Program} {fn : ℕ}
    (hproc : p.procs[fn]? = some bandStripRectDesc) :
    Meets w p fn ((bandStripRectDescPiecesSpec w).withCost fun _ _ => bandStripRectDescCost) := by
  sep_enter x with g h hb hw
  dsimp only [bandStripRectDescCost] at *
  wr_set S := 8 * x.unit with hS
  have hS1 : 0 < S := by rw [hS, unit_eq]; positivity
  have h93 : 93 < 2 ^ w := by wr_omega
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
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hx1 hxR hyR hy1 hi1
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hiR hjR hj1 hnR hnL hfR
  subst hx1 hxR hyR hy1 hi1 hiR hjR hj1 hnR hnL hfR
  have hcp : (rectCellsG g).length < (csrListOffs ((rectCellsG g).map Cell.ports)).length := by
    rw [bandRect_csrListOffs_length, List.length_map]; wr_omega
  have hcv : (rectCellsG g).length < (csrListOffs ((rectCellsG g).map Cell.verts)).length := by
    rw [bandRect_csrListOffs_length, List.length_map]; wr_omega
  have hce : (rectCellsG g).length < (csrListOffs ((rectCellsG g).map Cell.edges)).length := by
    rw [bandRect_csrListOffs_length, List.length_map]; wr_omega
  sep_step
  sep_step
  sep_step
  rw [bandRect_csrListOffs_map_getElem] at htp htv hte
  subst htp htv hte
  sep_apply (desc_free_chunks hp)
  iterate 38 sep_step
  simp only [List.set_cons_zero, List.set_cons_succ]
  sep_step

/-- **`bandStripRectDesc` meets its spec**: the seven pieces of the descriptor that the program
writes are the descriptor of `x.rect` (`desc_join`, `desc_eq`). -/
public theorem bandStripRectDesc_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hproc : p.procs[fn]? = some bandStripRectDesc) :
    Meets w p fn ((bandStripRectDescSpec w).withCost fun _ _ => bandStripRectDescCost) := by
  refine Meets.weaken (bandStripRectDesc_meets_pieces hproc)
    fun x args _ _ _ _ hpre => ⟨x, hpre, fun v => ?_⟩
  refine le_trans ?_ (Assn.le_mul_gc _)
  dsimp only [Spec.withCost, bandStripRectDescPiecesSpec, bandStripRectDescSpec]
  refine iSup_le fun hp => iSup_le fun b => iSup_le fun g => ?_
  refine le_iSup_of_le hp (le_iSup_of_le b (le_iSup_of_le g ?_))
  simp only [mul_assoc]
  rw [Assn.pure_mul_le]
  rintro ⟨hargs, hret, h⟩
  refine Assn.le_pure_mul ⟨hargs, hret⟩ (le_of_eq ?_)
  rw [BandStripRectInput.desc_eq h g, ← desc_join]
  simp only [mul_assoc]

end MinorDecomp

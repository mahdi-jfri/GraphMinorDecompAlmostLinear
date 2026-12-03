/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereSpecs
import WordRAM.Sep.Tactic

/-!
# Stage (d), Part 3b-iii: The Last Step of `lhRunSphereCells` (`lhRunSphCellsFinish`)

After the eight pieces, the cell tables of the sphere hold the kept cells, and each of the three
offset arrays still misses its last entry. `lhRunSphCellsFinish` writes these three entries, builds
the table from edges to cells with `lcEdgeCellTab`, and copies the four counts to `pOut`.

`lhRunSphCellsFinish_meets` proves the published spec `lhRunSphCellsFinishSpec` with the cost
`lhRunSphCellsFinCost` (`BandAlgoLetterHandleRunSphereSpecs.lean`). The lemma
`lhRunSphFin_close` turns the tables at the end into the kept tables and the padding of the post.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-- The list at `hp + 12` is the word list of the table pointers. -/
private lemma lhRunSphFin_fold_words (p : ℕ) (q : LhRunSphQPtrs) :
    Assn.list p [q.qFace, q.qNp, q.qFA, q.qFB, q.qCh, q.qPF, q.qPO, q.qVF, q.qVO, q.qEF, q.qEO] =
      Assn.list p q.words := rfl

/-- The list of the four counts. -/
private lemma lhRunSphFin_fold_cur (p : ℕ) (O : List (Cell × ℕ × ℕ × List ℕ)) :
    Assn.list p [O.length, (O.map fun r => r.1.ports).flatten.length,
      (O.map fun r => r.1.verts).flatten.length, (O.map fun r => r.1.edges).flatten.length] =
      Assn.list p (lhRunSphCurWords O) := rfl

/-- Writing the total at index `n = |yss|` of a padded offset array gives `csrListOffs yss`,
followed by zeros. -/
private lemma lhRunSphFin_sentinel (p capN n : ℕ) (yss : List (List ℕ)) (hn : yss.length = n)
    (hle : n ≤ capN) :
    Assn.list p ((lcOffsPref yss ++ List.replicate (capN + 1 - yss.length) 0).set n
      yss.flatten.length) =
      Assn.list p (csrListOffs yss) * Assn.list (p + (n + 1)) (List.replicate (capN - n) 0) := by
  subst hn
  rw [lhRun_pad_set_sentinel yss hle, Assn.list_append]
  congr 2
  rw [csrListOffs_eq_lcOffsPref, List.length_append, lcOffsPref_length, List.length_singleton]

/-- A padded list is the list followed by a block. -/
private lemma lhRunSphFin_pad (p cap n : ℕ) (xs : List ℕ) (h : xs.length = n) :
    Assn.list p (xs ++ List.replicate (cap - n) 0) ≤
      Assn.list p xs * Assn.block (p + n) (cap - n) := by
  rw [Assn.list_append, h]
  gcongr
  exact Assn.list_le_block List.length_replicate

/-- The three blocks from `hp` on form the block of `23` cells. -/
private lemma lhRunSphFin_head' (hp : ℕ) :
    Assn.block hp 8 * Assn.block (hp + 8) 4 * Assn.block (hp + 12) 11 = Assn.block hp 23 := by
  rw [lhRunSph_block_add_eq rfl, lhRunSph_block_add_eq (by wr_omega)]

/-- At the end of `lhRunSphCellsFinish`, the cells from `hp` on are the kept tables and the
padding of the post. -/
private lemma lhRunSphFin_close (O : List (Cell × ℕ × ℕ × List ℕ))
    (mG hp capN capP capV capE : ℕ) (pSrcs : List ℕ) {q : LhRunSphQPtrs}
    (hq : q = lhRunSphCellsQPtrs hp capN capP capV capE) (hp8 : pSrcs.length = 8) :
    Assn.list hp pSrcs * Assn.list (hp + 8) (lhRunSphCurWords O) * Assn.list (hp + 12) q.words *
    Assn.list q.qFace (O.map (fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.face) ++
      List.replicate (capN - O.length) 0) *
    Assn.list q.qNp (O.map (fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.ports.length) ++
      List.replicate (capN - O.length) 0) *
    Assn.list q.qFA (O.map (fun (r : Cell × ℕ × ℕ × List ℕ) => r.2.1) ++
      List.replicate (capN - O.length) 0) *
    Assn.list q.qFB (O.map (fun (r : Cell × ℕ × ℕ × List ℕ) => r.2.2.1) ++
      List.replicate (capN - O.length) 0) *
    Assn.list q.qCh ((O.map (fun (r : Cell × ℕ × ℕ × List ℕ) => r.2.2.2)).flatten ++
      List.replicate (10 * capN -
        (O.map (fun (r : Cell × ℕ × ℕ × List ℕ) => r.2.2.2)).flatten.length) 0) *
    Assn.list q.qPF ((O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.ports).flatten ++
      List.replicate (capP -
        (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.ports).flatten.length) 0) *
    Assn.list q.qPO (csrListOffs (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.ports)) *
    Assn.list (q.qPO + (O.length + 1)) (List.replicate (capN - O.length) 0) *
    Assn.list q.qVF ((O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.verts).flatten ++
      List.replicate (capV -
        (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.verts).flatten.length) 0) *
    Assn.list q.qVO (csrListOffs (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.verts)) *
    Assn.list (q.qVO + (O.length + 1)) (List.replicate (capN - O.length) 0) *
    Assn.list q.qEF ((O.map Prod.fst).map Cell.edges).flatten *
    Assn.free (q.qEF + (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges).flatten.length)
      (capE - (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges).flatten.length) *
    Assn.list q.qEO (csrListOffs ((O.map Prod.fst).map Cell.edges)) *
    Assn.list (q.qEO + (O.length + 1)) (List.replicate (capN - O.length) 0) *
    Assn.list (q.qEO + capN + 1) (lcEdgeCellTabDet (O.map Prod.fst) mG) ≤
    lhRunSphCellsKeepAssn O mG hp capN capP capV capE *
      lhRunSphCellsPadAssn O hp capN capP capV capE * Assn.gc := by
  have hEs : (O.map Prod.fst).map Cell.edges =
      O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges := by
    rw [List.map_map]; rfl
  have hEptr : q.qEO + capN + 1 = lhRunSphCellsEdgePtr hp capN capP capV capE := by
    subst hq; simp only [lhRunSphCellsQPtrs, lhRunSphCellsEdgePtr]; wr_omega
  have hfst : (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1) = O.map Prod.fst := rfl
  rw [hEs, hEptr]
  unfold lhRunSphCellsKeepAssn lhRunSphCellsPadAssn
  dsimp only
  simp only [List.map_map, Function.comp_def, hfst]
  rw [← hq]
  sep_apply Assn.list_le_block (a := hp) (n := 8) hp8
  sep_apply Assn.list_le_block (a := hp + 8) (n := 4) (l := lhRunSphCurWords O) rfl
  sep_apply Assn.list_le_block (a := hp + 12) (n := 11) (l := q.words) rfl
  sep_apply lhRunSphFin_head' hp
  sep_apply lhRunSphFin_pad q.qFace capN O.length
    (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.face) (by simp)
  sep_apply lhRunSphFin_pad q.qNp capN O.length
    (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.ports.length) (by simp)
  sep_apply lhRunSphFin_pad q.qFA capN O.length
    (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.2.1) (by simp)
  sep_apply lhRunSphFin_pad q.qFB capN O.length
    (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.2.2.1) (by simp)
  sep_apply lhRunSphFin_pad q.qCh (10 * capN) _
    (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.2.2.2).flatten rfl
  sep_apply lhRunSphFin_pad q.qPF capP _
    (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.ports).flatten rfl
  sep_apply lhRunSphFin_pad q.qVF capV _
    (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.verts).flatten rfl
  sep_apply Assn.list_le_block (a := q.qPO + (O.length + 1)) (n := capN - O.length)
    List.length_replicate
  sep_apply Assn.list_le_block (a := q.qVO + (O.length + 1)) (n := capN - O.length)
    List.length_replicate
  sep_apply Assn.list_le_block (a := q.qEO + (O.length + 1)) (n := capN - O.length)
    List.length_replicate
  sep_apply Assn.free_le_block
    (q.qEF + (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges).flatten.length)
    (capE - (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges).flatten.length)
  sep_entail

set_option maxHeartbeats 1000000 in
/-- Verification of `lhRunSphCellsFinish` against its published spec and cost. -/
public theorem lhRunSphCellsFinish_meets {w : ℕ} {p : Program} {fn edgeCellP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphCellsFinish edgeCellP))
    (hEC : Meets w p edgeCellP ((lcEdgeCellTabSpec w).withCost fun x _ =>
      lcEdgeCellTabCost (x.1.map Cell.edges).flatten.length x.1.length)) :
    Meets w p fn ((lhRunSphCellsFinishSpec w).withCost fun x _ => lhRunSphCellsFinCost x.O) := by
  sep_enter x with hp8 hN hP hV hE hch hfit hpOut hw1
  rcases x with ⟨O, capN, capP, capV, capE, mG, pSrcs⟩
  dsimp only at *
  have hqPO : (lhRunSphCellsQPtrs hp capN capP capV capE).qPO = hp + 23 + 14 * capN + capP := rfl
  have hqVO : (lhRunSphCellsQPtrs hp capN capP capV capE).qVO =
      hp + 24 + 15 * capN + capP + capV := rfl
  have hqEF : (lhRunSphCellsQPtrs hp capN capP capV capE).qEF =
      hp + 25 + 16 * capN + capP + capV := rfl
  have hqEO : (lhRunSphCellsQPtrs hp capN capP capV capE).qEO =
      hp + 25 + 16 * capN + capP + capV + capE := rfl
  dsimp only [lhRunSphCellsSpace] at hfit
  dsimp only [LhRunSphQPtrs.words, lhRunSphCurWords, lhRunSphOutAssn]
  iterate 8 sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at *
  subst_vars
  have hLP : (lcOffsPref (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.ports) ++
      List.replicate (capN + 1 -
        (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.ports).length) 0).length = capN + 1 := by
    simp [lcOffsPref_length]; wr_omega
  have hLV : (lcOffsPref (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.verts) ++
      List.replicate (capN + 1 -
        (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.verts).length) 0).length = capN + 1 := by
    simp [lcOffsPref_length]; wr_omega
  have hLE : (lcOffsPref (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges) ++
      List.replicate (capN + 1 -
        (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges).length) 0).length = capN + 1 := by
    simp [lcOffsPref_length]; wr_omega
  sep_step
  sep_step
  sep_step
  sep_apply lhRunSphFin_sentinel (lhRunSphCellsQPtrs hp capN capP capV capE).qPO capN O.length
    (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.ports) (by simp) hN
  sep_apply lhRunSphFin_sentinel (lhRunSphCellsQPtrs hp capN capP capV capE).qVO capN O.length
    (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.verts) (by simp) hN
  sep_apply lhRunSphFin_sentinel (lhRunSphCellsQPtrs hp capN capP capV capE).qEO capN O.length
    (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges) (by simp) hN
  sep_apply lhRunSph_list_pad_split (lhRunSphCellsQPtrs hp capN capP capV capE).qEF
    (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges).flatten capE
  have hEs : (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges) =
      (O.map Prod.fst).map Cell.edges := by
    rw [List.map_map]; rfl
  sep_apply (show Assn.list (lhRunSphCellsQPtrs hp capN capP capV capE).qEF
      (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges).flatten =
      Assn.list (lhRunSphCellsQPtrs hp capN capP capV capE).qEF
        ((O.map Prod.fst).map Cell.edges).flatten by rw [hEs])
  sep_apply (show Assn.list (lhRunSphCellsQPtrs hp capN capP capV capE).qEO
      (csrListOffs (O.map fun (r : Cell × ℕ × ℕ × List ℕ) => r.1.edges)) =
      Assn.list (lhRunSphCellsQPtrs hp capN capP capV capE).qEO
        (csrListOffs ((O.map Prod.fst).map Cell.edges)) by rw [hEs])
  have hcl : (O.map Prod.fst).length = O.length := List.length_map _
  sep_step from ((O.map Prod.fst), mG)
  sep_apply (show Assn.free pOut 4 = Assn.list pOut (List.replicate 4 0) by rfl)
  iterate 4 sep_step
  rw [show ∀ a b c d : ℕ, ((((List.replicate 4 0).set 0 a).set 1 b).set 2 c).set 3 d =
    [a, b, c, d] from fun _ _ _ _ => rfl]
  sep_apply lhRunSphFin_fold_cur pOut O
  sep_apply lhRunSphFin_fold_cur (hp + 8) O
  sep_apply lhRunSphFin_fold_words (hp + 12) (lhRunSphCellsQPtrs hp capN capP capV capE)
  sep_apply lhRunSphFin_close O mG hp capN capP capV capE pSrcs rfl hp8
  sep_step
  · dsimp only [lhRunSphCellsFinCost]
    simp only [List.length_map]
    wr_omega
  · dsimp only [lhRunSphCellsSpace]
    wr_omega
  · rw [show (lhRunSphCellsQPtrs hp capN capP capV capE).qEO + capN + 1 + mG - hp =
        lhRunSphCellsSpace capN capP capV capE mG by dsimp only [lhRunSphCellsSpace]; wr_omega]
    rw [List.map_map] at hP hV hE
    exact lhRunSphCells_keep_pad_le O mG hp capN capP capV capE hch hN hP hV hE

end MinorDecomp

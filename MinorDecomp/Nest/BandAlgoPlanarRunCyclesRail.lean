/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesFetch
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereArcs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Copying One Path out of the Path Words (`lpRunCyclesRail`)

Stage (b) writes the paths as the words of a transaction (`Transaction.encode`). Stage (d) needs
path `k` as two lists. `lpRunCyclesRail` reads the start of path `k` from the table of starts
(`lhRunTxOffsList`, written once by `lhRunTxOffs`), reads the two lengths there, and copies the
vertices and the edges (two calls of `layerCopyOff`). It returns the number of edges.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

@[expose] public section

/-- Copy path `k` of the transaction words at `pTx` to `pV` and `pE`; `pOffs` holds the starts of
the paths. Return the number of edges of the path. -/
wram_def lpRunCyclesRail (copyP : ℕ) (pTx, pOffs, k, pV, pE) {
  off := mem[pOffs + k]
  lv := mem[pTx + off]
  le := mem[pTx + off + 1 + lv]
  r0 := copyP(pTx, off + 1, pV, 0, lv)
  r1 := copyP(pTx, off + 2 + lv, pE, 0, le)
  return le
}

/-- Spec of `lpRunCyclesRail`: the input is the list of paths and the number `k`. -/
def lpRunCyclesRailSpec (w : ℕ) : Spec (List Path × ℕ) where
  pre := fun (Ps, k) args =>
    ⨆ (pTx : ℕ) (pOffs : ℕ) (pV : ℕ) (pE : ℕ),
      ⌜args = [pTx, pOffs, k, pV, pE] ∧ k < Ps.length ∧
        pTx + (Transaction.mk Ps).encode.length < 2 ^ w ∧ pOffs + Ps.length < 2 ^ w ∧
        pV + (Ps.getD k ⟨[], []⟩).verts.length < 2 ^ w ∧
        pE + (Ps.getD k ⟨[], []⟩).edges.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pTx (Transaction.mk Ps).encode * Assn.list pOffs (lhRunTxOffsList Ps) *
      Assn.free pV (Ps.getD k ⟨[], []⟩).verts.length *
      Assn.free pE (Ps.getD k ⟨[], []⟩).edges.length
  post := fun (Ps, k) args ret =>
    ⨆ (pTx : ℕ) (pOffs : ℕ) (pV : ℕ) (pE : ℕ),
      ⌜args = [pTx, pOffs, k, pV, pE] ∧ ret = (Ps.getD k ⟨[], []⟩).edges.length⌝ *
      Assn.list pTx (Transaction.mk Ps).encode * Assn.list pOffs (lhRunTxOffsList Ps) *
      Assn.list pV (Ps.getD k ⟨[], []⟩).verts * Assn.list pE (Ps.getD k ⟨[], []⟩).edges

/-- Time of `lpRunCyclesRail`. -/
def lpRunCyclesRailCost (P : Path) : ℕ := 45 * (P.verts.length + P.edges.length) + 90

end

/-- The words of a transaction around path `k`: the words before it (`lhRunTxOff Ps k` of them),
then the words of the path, then the rest. -/
private theorem lpRail_tx_split (Ps : List Path) (k : ℕ) (hk : k < Ps.length) :
    ∃ A B : List ℕ, A.length = lhRunTxOff Ps k ∧
      (Transaction.mk Ps).encode =
        A ++ (((Ps[k]'hk).verts.length :: (Ps[k]'hk).verts) ++
          ((Ps[k]'hk).edges.length :: (Ps[k]'hk).edges)) ++ B := by
  refine ⟨Ps.length :: (Ps.take k).flatMap Path.encode, (Ps.drop (k + 1)).flatMap Path.encode,
    by simp [lhRunTxOff]; wr_omega, ?_⟩
  have hPs : Ps = Ps.take k ++ Ps[k]'hk :: Ps.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k Ps]
    rw [List.drop_eq_getElem_cons hk]
  conv_lhs => unfold Transaction.encode; rw [hPs]
  simp only [List.flatMap_append, List.flatMap_cons, List.cons_append, List.append_assoc,
    Path.encode, encList]
  rw [← hPs]

private theorem lpRail_drop_take (Ps : List Path) (k : ℕ) (hk : k < Ps.length) :
    ((Transaction.mk Ps).encode.drop (lhRunTxOff Ps k + 1)).take (Ps[k]'hk).verts.length =
        (Ps[k]'hk).verts ∧
    ((Transaction.mk Ps).encode.drop (lhRunTxOff Ps k + 2 + (Ps[k]'hk).verts.length)).take
        (Ps[k]'hk).edges.length = (Ps[k]'hk).edges ∧
    lhRunTxOff Ps k + 2 + (Ps[k]'hk).verts.length + (Ps[k]'hk).edges.length ≤
      (Transaction.mk Ps).encode.length := by
  obtain ⟨A, B, hA, h⟩ := lpRail_tx_split Ps k hk
  rw [h, ← hA]
  refine ⟨?_, ?_, by simp; wr_omega⟩
  · rw [show A ++ ((Ps[k]'hk).verts.length :: (Ps[k]'hk).verts ++
        (Ps[k]'hk).edges.length :: (Ps[k]'hk).edges) ++ B =
        (A ++ [(Ps[k]'hk).verts.length]) ++ ((Ps[k]'hk).verts ++
          ((Ps[k]'hk).edges.length :: (Ps[k]'hk).edges ++ B)) by simp,
      List.drop_left' (by simp), List.take_left' rfl]
  · rw [show A ++ ((Ps[k]'hk).verts.length :: (Ps[k]'hk).verts ++
        (Ps[k]'hk).edges.length :: (Ps[k]'hk).edges) ++ B =
        (A ++ (Ps[k]'hk).verts.length :: (Ps[k]'hk).verts ++ [(Ps[k]'hk).edges.length]) ++
          ((Ps[k]'hk).edges ++ B) by simp,
      List.drop_left' (by simp; wr_omega), List.take_left' rfl]

public theorem lpRunCyclesRail_meets {w : ℕ} {p : Program} {fn copyP : ℕ}
    (hp : p.procs[fn]? = some (lpRunCyclesRail copyP))
    (hcp : Meets w p copyP ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20)) :
    Meets w p fn ((lpRunCyclesRailSpec w).withCost fun x _ =>
      lpRunCyclesRailCost (x.1.getD x.2 ⟨[], []⟩)) := by
  sep_enter ⟨Ps, k⟩ with hk hpT hpO hpV hpE hw1
  dsimp only [lpRunCyclesRailCost] at *
  rw [List.getD_eq_getElem _ _ hk] at *
  obtain ⟨hdv, hde, hlen⟩ := lpRail_drop_take Ps k hk
  have hgl := lhRunTxOff_getElem_lens Ps k hk
  have hoffL : (lhRunTxOffsList Ps).length = Ps.length := by simp [lhRunTxOffsList]
  have hoffG : (lhRunTxOffsList Ps)[k]'(by wr_omega) = lhRunTxOff Ps k := by
    simp [lhRunTxOffsList]
  sep_apply (show Assn.free pV (Ps[k]'hk).verts.length =
    Assn.list pV (List.replicate (Ps[k]'hk).verts.length 0) by simp [Assn.free])
  sep_apply (show Assn.free pE (Ps[k]'hk).edges.length =
    Assn.list pE (List.replicate (Ps[k]'hk).edges.length 0) by simp [Assn.free])
  sep_step
  rw [hoffG] at hoff; subst hoff
  sep_step
  rw [hgl.2.1] at hlv; subst hlv
  sep_step
  have hle2 : le = (Ps[k]'hk).edges.length := by
    rw [hle]
    simp only [show lhRunTxOff Ps k + (Ps[k]'hk).verts.length + 1 =
      lhRunTxOff Ps k + 1 + (Ps[k]'hk).verts.length by wr_omega]
    exact hgl.2.2.2
  subst hle2
  sep_step from ((Transaction.mk Ps).encode, lhRunTxOff Ps k + 1, (Ps[k]'hk).verts.length,
    List.replicate (Ps[k]'hk).verts.length 0, 0)
  sep_step from ((Transaction.mk Ps).encode, lhRunTxOff Ps k + 2 + (Ps[k]'hk).verts.length,
    (Ps[k]'hk).edges.length, List.replicate (Ps[k]'hk).edges.length 0, 0)
  rw [hdv, hde]
  simp only [List.take_zero, List.nil_append, zero_add]
  sep_run

end MinorDecomp

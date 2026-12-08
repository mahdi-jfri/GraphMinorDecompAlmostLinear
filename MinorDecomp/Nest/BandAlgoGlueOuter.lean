/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueCrop
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: the outer cells of the restriction

The restricted graph keeps the cells whose shrunk face lies outside the restriction cycle. Each kept
cell gets the number of its face in the outer map (`cropOuterCellsDet`). The outer map keeps the
flags in order, so this number is the place of the face among the kept flags. `"bandCrop"` writes
this place for every kept flag (the table `oldToNewTable`, by `oldToNewTable_getD_eq`), so a kept
cell reads its new face from that table (`lcOtn_eq`).

`lcFilterOuterCells` reads the cell arrays of all the cells, in the form that `lcReadCells`
writes, and writes the cell arrays of the outer cells. It copies the three lists of each kept
cell with `lcCopyCsrItem`, which copies one list of a flat list with offsets to the end of
another.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

public section

/-! ## Offsets of flat lists -/

/-- The offsets of the lists of `yss` in their flat list, without the total at the end. -/
def lcOffsPref (yss : List (List ℕ)) : List ℕ :=
  (List.range yss.length).map fun k => (yss.take k).flatten.length

theorem lcOffsPref_length (yss : List (List ℕ)) : (lcOffsPref yss).length = yss.length := by
  simp [lcOffsPref]

theorem lcOffsPref_append (yss : List (List ℕ)) (x : List ℕ) :
    lcOffsPref (yss ++ [x]) = lcOffsPref yss ++ [yss.flatten.length] := by
  unfold lcOffsPref
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro k hk
    rw [List.take_append_of_le_length (by simp at hk; wr_omega)]
  · simp

/-- The offsets with the total are `csrListOffs`. -/
theorem csrListOffs_eq_lcOffsPref (yss : List (List ℕ)) :
    csrListOffs yss = lcOffsPref yss ++ [yss.flatten.length] := by
  apply List.ext_getElem (by simp [csrListOffs, lcOffsPref])
  intro i h1 h2
  simp only [csrListOffs, List.getElem_ofFn]
  by_cases hi : i < yss.length
  · rw [List.getElem_append_left (by simp [lcOffsPref]; exact hi)]
    simp [lcOffsPref]
  · have hi' : i = yss.length := by simp [csrListOffs] at h1; wr_omega
    subst hi'
    rw [List.getElem_append_right (by simp [lcOffsPref])]
    simp [lcOffsPref]

/-- One more list at the end of a flat list followed by zeros. -/
theorem glue_pad_flat_step {A B : List (List ℕ)} {X : List ℕ} (cap : ℕ) (hB : B = A ++ [X]) :
    (A ++ [X]).flatten ++ List.replicate (cap - A.flatten.length - X.length) 0 =
      B.flatten ++ List.replicate (cap - B.flatten.length) 0 := by
  subst hB; simp [Nat.sub_sub]

/-- One more offset at the end of the offsets followed by zeros. -/
theorem glue_pad_offs_step {A B : List (List ℕ)} {X : List ℕ} (m : ℕ) (hB : B = A ++ [X]) :
    lcOffsPref (A ++ [X]) ++ List.replicate (m - A.length - 1) 0 =
      lcOffsPref B ++ List.replicate (m - B.length) 0 := by
  subst hB; simp [Nat.sub_sub]

/-- One more word at the end of a list followed by zeros. -/
theorem glue_pad_word_step {α : Type} {A B : List α} {c : α} (f : α → ℕ) {x : ℕ} (m : ℕ)
    (hB : B = A ++ [c]) (hx : x = f c) :
    (A.map f ++ [x]) ++ List.replicate (m - A.length - 1) 0 =
      B.map f ++ List.replicate (m - B.length) 0 := by
  subst hB hx; simp [Nat.sub_sub]

end

/-! ## `lcCopyCsrItem`: one list to the end of a flat list -/

@[expose] public section

/-- Copy list `i` of the flat list at `pF` with offsets at `pO` to position `t` of the flat list
at `qF`, and write `t` as offset `k` at `qO`. Return the length of the list. -/
wram_def lcCopyCsrItem (copyOff : ℕ) (pF, pO, i, qF, qO, k, t) {
  lo := mem[pO + i]
  hi := mem[pO + i + 1]
  mem[qO + k] := t
  x := copyOff(pF, lo, qF, t, hi - lo)
  return hi - lo
}

/-- Input of `lcCopyCsrItem`: the source lists `xss` (their flat list followed by `R`), the
index `i`, the lists `yss` already copied, and the room `mF`, `mO` after them. -/
structure CsrItemInput where
  xss : List (List ℕ)
  R : List ℕ
  i : ℕ
  yss : List (List ℕ)
  mF : ℕ
  mO : ℕ

/-- The post owns the flat list and the offsets of `yss ++ [xss[i]]`. -/
def lcCopyCsrItemSpec (w : ℕ) : Spec CsrItemInput where
  pre := fun x args =>
    ⨆ (pF : ℕ) (pO : ℕ) (qF : ℕ) (qO : ℕ),
      ⌜args = [pF, pO, x.i, qF, qO, x.yss.length, x.yss.flatten.length] ∧
        x.i < x.xss.length ∧ (x.xss.getD x.i []).length ≤ x.mF ∧ 0 < x.mO ∧
        pF + (x.xss.flatten ++ x.R).length < 2 ^ w ∧ pO + x.xss.length + 1 < 2 ^ w ∧
        qF + x.yss.flatten.length + x.mF < 2 ^ w ∧ qO + x.yss.length + x.mO < 2 ^ w ∧
        1 < 2 ^ w⌝ *
      Assn.list pF (x.xss.flatten ++ x.R) * Assn.list pO (csrListOffs x.xss) *
      Assn.list qF (x.yss.flatten ++ List.replicate x.mF 0) *
      Assn.list qO (lcOffsPref x.yss ++ List.replicate x.mO 0)
  post := fun x args ret =>
    ⨆ (pF : ℕ) (pO : ℕ) (qF : ℕ) (qO : ℕ),
      ⌜args = [pF, pO, x.i, qF, qO, x.yss.length, x.yss.flatten.length] ∧
        ret = (x.xss.getD x.i []).length⌝ *
      Assn.list pF (x.xss.flatten ++ x.R) * Assn.list pO (csrListOffs x.xss) *
      Assn.list qF ((x.yss ++ [x.xss.getD x.i []]).flatten ++
        List.replicate (x.mF - (x.xss.getD x.i []).length) 0) *
      Assn.list qO (lcOffsPref (x.yss ++ [x.xss.getD x.i []]) ++ List.replicate (x.mO - 1) 0)

end

public theorem lcCopyCsrItem_meets {w : ℕ} {p : Program} {fn copyOff : ℕ}
    (hp : p.procs[fn]? = some (lcCopyCsrItem copyOff))
    (hcp : Meets w p copyOff ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20)) :
    Meets w p fn ((lcCopyCsrItemSpec w).withCost fun x _ =>
      45 * (x.xss.getD x.i []).length + 60) := by
  sep_enter x with hix hmF hmO hpF hpO hqF hqO hw
  rcases x with ⟨xss, R, i, yss, mF, mO⟩
  dsimp only at *
  wr_set X := xss.getD i [] with hX
  have hXi : X = xss[i] := List.getD_eq_getElem _ _ hix
  have hsl := glue_flatten_slice xss hix R
  rw [← hXi] at hsl
  have hsucc := glueFlat_take_succ xss hix
  rw [← hXi] at hsucc
  have hsuccL : (xss.take (i + 1)).flatten.length = (xss.take i).flatten.length + X.length := by
    rw [hsucc, List.length_append]
  have hle := glueFlat_take_length_le xss (i + 1)
  have hoffs : ∀ j (hj : j < (csrListOffs xss).length), (csrListOffs xss)[j] =
      (xss.take j).flatten.length := by
    intro j hj; simp only [csrListOffs, List.getElem_ofFn]
  have hoL : (csrListOffs xss).length = xss.length + 1 := by simp [csrListOffs]
  sep_step
  have hlo' : lo = (xss.take i).flatten.length := hlo.trans (hoffs i (by wr_omega))
  subst hlo'
  sep_step
  have hhi' : hi = (xss.take i).flatten.length + X.length :=
    (hhi.trans (hoffs (i + 1) (by wr_omega))).trans hsuccL
  subst hhi'
  have hOPL := lcOffsPref_length yss
  sep_step
  rw [glue_set_after (lcOffsPref yss) yss.flatten.length hmO (lcOffsPref_length yss).symm,
    ← lcOffsPref_append yss X]
  sep_step from (xss.flatten ++ R, (xss.take i).flatten.length, X.length,
    yss.flatten ++ List.replicate mF 0, yss.flatten.length)
  rw [hsl.1, glue_copy_after_of yss.flatten X rfl rfl,
    show yss.flatten ++ X = (yss ++ [X]).flatten by simp]
  sep_run

/-! ## `lcFilterOuterCells`: the cell arrays of the outer cells -/

public section

/-- The outer cell made from cell `i`: the cell with the place of its shrunk face among the kept
flags as its face, if its shrunk face is on `side`. -/
@[expose] def lcOuterCell (cells : List Cell) (shrunk : List ℕ) (M : Map) (side : List ℕ) (i : ℕ) :
    Option Cell :=
  if side.getD (shrunk.getD i 0) 0 == 1 then
    some ⟨(cells.getD i emptyCell).ports, (cells.getD i emptyCell).verts,
      (cells.getD i emptyCell).edges,
      ((keptFlagsBySide M side).map Fin.val).idxOf (shrunk.getD i 0)⟩
  else none

/-- The outer cells made from the first `k` cells. -/
@[expose] def lcOuterPref (cells : List Cell) (shrunk : List ℕ) (M : Map) (side : List ℕ) (k : ℕ) :
    List Cell :=
  (List.range k).filterMap (lcOuterCell cells shrunk M side)

theorem lcOuterPref_full (cells : List Cell) (shrunk : List ℕ) (M : Map) (side : List ℕ) :
    lcOuterPref cells shrunk M side cells.length = cropOuterCellsDet cells shrunk M side := rfl

theorem lcOuterPref_succ (cells : List Cell) (shrunk : List ℕ) (M : Map) (side : List ℕ)
    (k : ℕ) : lcOuterPref cells shrunk M side (k + 1) =
      lcOuterPref cells shrunk M side k ++ (lcOuterCell cells shrunk M side k).toList := by
  simp only [lcOuterPref, List.range_succ, List.filterMap_append]
  cases h : lcOuterCell cells shrunk M side k <;> simp [h]

theorem lcOuterCell_lists {cells : List Cell} {shrunk : List ℕ} {M : Map} {side : List ℕ}
    {k : ℕ} {c : Cell} (h : lcOuterCell cells shrunk M side k = some c) :
    c.ports = (cells.getD k emptyCell).ports ∧ c.verts = (cells.getD k emptyCell).verts ∧
      c.edges = (cells.getD k emptyCell).edges := by
  unfold lcOuterCell at h
  split_ifs at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

theorem lcOuterPref_length_le (cells : List Cell) (shrunk : List ℕ) (M : Map) (side : List ℕ)
    (k : ℕ) : (lcOuterPref cells shrunk M side k).length ≤ k := by
  induction k with
  | zero => simp [lcOuterPref]
  | succ k ih =>
    rw [lcOuterPref_succ]
    cases lcOuterCell cells shrunk M side k <;> simp <;> wr_omega

/-- The outer cells have no more items than the cells they come from. -/
theorem lcOuterPref_flat_le (cells : List Cell) (shrunk : List ℕ) (M : Map) (side : List ℕ)
    (f : Cell → List ℕ)
    (hf : ∀ k c, lcOuterCell cells shrunk M side k = some c → f c = f (cells.getD k emptyCell))
    (k : ℕ) (hk : k ≤ cells.length) :
    ((lcOuterPref cells shrunk M side k).map f).flatten.length ≤
      ((cells.map f).take k).flatten.length := by
  induction k with
  | zero => simp [lcOuterPref]
  | succ k ih =>
    have ih := ih (by wr_omega)
    have hk' : k < cells.length := by wr_omega
    have hsucc : ((cells.map f).take (k + 1)).flatten.length =
        ((cells.map f).take k).flatten.length + (f cells[k]).length := by
      rw [glueFlat_take_succ (cells.map f) (by simpa using hk'), List.length_append,
        List.getElem_map]
    rw [lcOuterPref_succ, hsucc]
    cases hc : lcOuterCell cells shrunk M side k with
    | none => simp only [Option.toList_none, List.append_nil]; wr_omega
    | some c =>
      have hfc := hf k c hc
      rw [List.getD_eq_getElem _ _ hk'] at hfc
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, hfc]
      wr_omega

private theorem idxOf_map_val {n : ℕ} (l : List (Fin n)) (a : Fin n) :
    (l.map Fin.val).idxOf a.1 = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases h : b = a
    · subst h; simp
    · have h' : b.1 ≠ a.1 := fun e => h (Fin.ext e)
      simp [h, h', ih]

/-- **The new face of a kept cell**: the table `oldToNewTable` gives the place of a kept flag
among the kept flags. -/
theorem lcOtn_eq (M : Map) (side : List ℕ) {sf : ℕ} (hsf : sf < M.F) (h : side.getD sf 0 = 1) :
    (oldToNewTable M side).getD sf 0 = ((keptFlagsBySide M side).map Fin.val).idxOf sf := by
  have h' : side[sf]?.getD 0 = 1 := by simpa using h
  have hmem : (⟨sf, hsf⟩ : Fin M.F) ∈ keptFlagsBySide M side := by
    simp [keptFlagsBySide, h']
  rw [oldToNewTable_getD_eq M side _ hmem]
  exact (idxOf_map_val _ ⟨sf, hsf⟩).symm

end

@[expose] public section

/-- Write the cell arrays of the cells whose shrunk face (at `pShr`) is on the side (at `pSide`):
the new faces (read from the table at `pOtn`), the numbers of terminals, and the three flat lists
with their offsets. Return the number of these cells. -/
wram_def lcFilterOuterCells (copyCsr : ℕ)
    (nc, pShr, pSide, pOtn, pPF, pPO, pVF, pVO, pEF, pEO, qFace, qNp, qPF, qPO, qVF, qVO, qEF,
      qEO) {
  kc := 0
  tp := 0
  tv := 0
  te := 0
  for i in 0 .. nc {
    sf := mem[pShr + i]
    sd := mem[pSide + sf]
    if sd == 1 {
      f := mem[pOtn + sf]
      mem[qFace + kc] := f
      np := copyCsr(pPF, pPO, i, qPF, qPO, kc, tp)
      mem[qNp + kc] := np
      tp := tp + np
      nv := copyCsr(pVF, pVO, i, qVF, qVO, kc, tv)
      tv := tv + nv
      ne := copyCsr(pEF, pEO, i, qEF, qEO, kc, te)
      te := te + ne
      kc := kc + 1
    }
  }
  mem[qPO + kc] := tp
  mem[qVO + kc] := tv
  mem[qEO + kc] := te
  return kc
}

/-- Input of `lcFilterOuterCells`: the cells with their shrunk faces, the map and the side, and
the room `cap` of each flat list. -/
structure FilterOuterInput where
  cells : List Cell
  shrunk : List ℕ
  M : Map
  side : List ℕ
  cap : ℕ

/-- The pre owns the cell arrays of the cells in the form of `lcReadCells`. The post owns the
cell arrays of `cropOuterCellsDet`, each followed by zeros. -/
def lcFilterOuterCellsSpec (w : ℕ) : Spec FilterOuterInput where
  pre := fun x args =>
    let nc := x.cells.length
    let ps := x.cells.map Cell.ports
    let vs := x.cells.map Cell.verts
    let es := x.cells.map Cell.edges
    ⨆ (pShr : ℕ) (pSide : ℕ) (pOtn : ℕ) (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ)
      (pEO : ℕ) (qFace : ℕ) (qNp : ℕ) (qPF : ℕ) (qPO : ℕ) (qVF : ℕ) (qVO : ℕ) (qEF : ℕ)
      (qEO : ℕ),
      ⌜args = [nc, pShr, pSide, pOtn, pPF, pPO, pVF, pVO, pEF, pEO, qFace, qNp, qPF, qPO, qVF,
          qVO, qEF, qEO] ∧
        x.shrunk.length = nc ∧ (∀ u ∈ x.shrunk, u < x.M.F) ∧ x.side.length = x.M.F ∧
        ps.flatten.length ≤ x.cap ∧ vs.flatten.length ≤ x.cap ∧ es.flatten.length ≤ x.cap ∧
        pShr + nc < 2 ^ w ∧ pSide + x.M.F < 2 ^ w ∧ pOtn + x.M.F < 2 ^ w ∧
        pPF + x.cap < 2 ^ w ∧ pVF + x.cap < 2 ^ w ∧ pEF + x.cap < 2 ^ w ∧
        pPO + nc + 1 < 2 ^ w ∧ pVO + nc + 1 < 2 ^ w ∧ pEO + nc + 1 < 2 ^ w ∧
        qFace + nc < 2 ^ w ∧ qNp + nc < 2 ^ w ∧
        qPF + x.cap < 2 ^ w ∧ qVF + x.cap < 2 ^ w ∧ qEF + x.cap < 2 ^ w ∧
        qPO + nc + 1 < 2 ^ w ∧ qVO + nc + 1 < 2 ^ w ∧ qEO + nc + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pShr x.shrunk * Assn.list pSide x.side *
      Assn.list pOtn (oldToNewTable x.M x.side) *
      Assn.list pPF (ps.flatten ++ List.replicate (x.cap - ps.flatten.length) 0) *
      Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ List.replicate (x.cap - vs.flatten.length) 0) *
      Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ List.replicate (x.cap - es.flatten.length) 0) *
      Assn.list pEO (csrListOffs es) *
      Assn.free qFace nc * Assn.free qNp nc * Assn.free qPF x.cap * Assn.free qPO (nc + 1) *
      Assn.free qVF x.cap * Assn.free qVO (nc + 1) * Assn.free qEF x.cap * Assn.free qEO (nc + 1)
  post := fun x args ret =>
    let nc := x.cells.length
    let ps := x.cells.map Cell.ports
    let vs := x.cells.map Cell.verts
    let es := x.cells.map Cell.edges
    let O := cropOuterCellsDet x.cells x.shrunk x.M x.side
    let ops := O.map Cell.ports
    let ovs := O.map Cell.verts
    let oes := O.map Cell.edges
    ⨆ (pShr : ℕ) (pSide : ℕ) (pOtn : ℕ) (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ)
      (pEO : ℕ) (qFace : ℕ) (qNp : ℕ) (qPF : ℕ) (qPO : ℕ) (qVF : ℕ) (qVO : ℕ) (qEF : ℕ)
      (qEO : ℕ),
      ⌜args = [nc, pShr, pSide, pOtn, pPF, pPO, pVF, pVO, pEF, pEO, qFace, qNp, qPF, qPO, qVF,
          qVO, qEF, qEO] ∧ ret = O.length⌝ *
      Assn.list pShr x.shrunk * Assn.list pSide x.side *
      Assn.list pOtn (oldToNewTable x.M x.side) *
      Assn.list pPF (ps.flatten ++ List.replicate (x.cap - ps.flatten.length) 0) *
      Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ List.replicate (x.cap - vs.flatten.length) 0) *
      Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ List.replicate (x.cap - es.flatten.length) 0) *
      Assn.list pEO (csrListOffs es) *
      Assn.list qFace (O.map Cell.face ++ List.replicate (nc - O.length) 0) *
      Assn.list qNp (O.map (fun c => c.ports.length) ++ List.replicate (nc - O.length) 0) *
      Assn.list qPF (ops.flatten ++ List.replicate (x.cap - ops.flatten.length) 0) *
      Assn.list qPO (csrListOffs ops ++ List.replicate (nc - O.length) 0) *
      Assn.list qVF (ovs.flatten ++ List.replicate (x.cap - ovs.flatten.length) 0) *
      Assn.list qVO (csrListOffs ovs ++ List.replicate (nc - O.length) 0) *
      Assn.list qEF (oes.flatten ++ List.replicate (x.cap - oes.flatten.length) 0) *
      Assn.list qEO (csrListOffs oes ++ List.replicate (nc - O.length) 0)

/-- Cost of `lcFilterOuterCells`: `O(|cells| + |items of the cells|)`. -/
def lcFilterOuterCellsCost (x : FilterOuterInput) : ℕ :=
  300 * x.cells.length + 50 * ((x.cells.map Cell.ports).flatten.length +
    (x.cells.map Cell.verts).flatten.length + (x.cells.map Cell.edges).flatten.length) + 60

end

set_option maxHeartbeats 4000000 in
public theorem lcFilterOuterCells_meets {w : ℕ} {p : Program} {fn copyCsr : ℕ}
    (hp : p.procs[fn]? = some (lcFilterOuterCells copyCsr))
    (hcc : Meets w p copyCsr ((lcCopyCsrItemSpec w).withCost fun x _ =>
      45 * (x.xss.getD x.i []).length + 60)) :
    Meets w p fn ((lcFilterOuterCellsSpec w).withCost fun x _ => lcFilterOuterCellsCost x) := by
  sep_enter x with hshL hshF hsdL hcP hcV hcE hpS hpSd hpOt hpPF hpVF hpEF hpPO hpVO hpEO hqFa
    hqNp hqPF hqVF hqEF hqPO hqVO hqEO hw
  rcases x with ⟨cells, shrunk, M, side, cap⟩
  dsimp only at *
  dsimp only [lcFilterOuterCellsCost]
  wr_set nc := cells.length with hnc
  wr_set ps := cells.map Cell.ports with hps
  wr_set vs := cells.map Cell.verts with hvs
  wr_set es := cells.map Cell.edges with hes
  have hotL : (oldToNewTable M side).length = M.F := oldToNewPrefix_length M side M.F
  have hO0 : lcOuterPref cells shrunk M side 0 = [] := rfl
  sep_apply (show Assn.free qFace nc = Assn.list qFace
      ((lcOuterPref cells shrunk M side 0).map Cell.face ++
        List.replicate (nc - (lcOuterPref cells shrunk M side 0).length) 0) by rw [hO0]; rfl)
  sep_apply (show Assn.free qNp nc = Assn.list qNp
      ((lcOuterPref cells shrunk M side 0).map (fun c => c.ports.length) ++
        List.replicate (nc - (lcOuterPref cells shrunk M side 0).length) 0) by rw [hO0]; rfl)
  sep_apply (show Assn.free qPF cap = Assn.list qPF
      (((lcOuterPref cells shrunk M side 0).map Cell.ports).flatten ++ List.replicate
        (cap - ((lcOuterPref cells shrunk M side 0).map Cell.ports).flatten.length) 0) by
    rw [hO0]; rfl)
  sep_apply (show Assn.free qVF cap = Assn.list qVF
      (((lcOuterPref cells shrunk M side 0).map Cell.verts).flatten ++ List.replicate
        (cap - ((lcOuterPref cells shrunk M side 0).map Cell.verts).flatten.length) 0) by
    rw [hO0]; rfl)
  sep_apply (show Assn.free qEF cap = Assn.list qEF
      (((lcOuterPref cells shrunk M side 0).map Cell.edges).flatten ++ List.replicate
        (cap - ((lcOuterPref cells shrunk M side 0).map Cell.edges).flatten.length) 0) by
    rw [hO0]; rfl)
  sep_apply (show Assn.free qPO (nc + 1) = Assn.list qPO
      (lcOffsPref ((lcOuterPref cells shrunk M side 0).map Cell.ports) ++ List.replicate
        (nc + 1 - ((lcOuterPref cells shrunk M side 0).map Cell.ports).length) 0) by
    rw [hO0]; rfl)
  sep_apply (show Assn.free qVO (nc + 1) = Assn.list qVO
      (lcOffsPref ((lcOuterPref cells shrunk M side 0).map Cell.verts) ++ List.replicate
        (nc + 1 - ((lcOuterPref cells shrunk M side 0).map Cell.verts).length) 0) by
    rw [hO0]; rfl)
  sep_apply (show Assn.free qEO (nc + 1) = Assn.list qEO
      (lcOffsPref ((lcOuterPref cells shrunk M side 0).map Cell.edges) ++ List.replicate
        (nc + 1 - ((lcOuterPref cells shrunk M side 0).map Cell.edges).length) 0) by
    rw [hO0]; rfl)
  sep_step
  sep_step
  sep_step
  sep_step
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let O := lcOuterPref cells shrunk M side i
    ⟨[nc, pShr, pSide, pOtn, pPF, pPO, pVF, pVO, pEF, pEO, qFace, qNp, qPF, qPO, qVF, qVO, qEF,
      qEO, O.length, (O.map Cell.ports).flatten.length, (O.map Cell.verts).flatten.length,
      (O.map Cell.edges).flatten.length, i,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
     i ≤ nc, 270 * (nc - i) + 50 * (ps.flatten.length + vs.flatten.length + es.flatten.length -
       ((ps.take i).flatten.length + (vs.take i).flatten.length + (es.take i).flatten.length)) + 20,
     [Assn.list pShr shrunk, Assn.list pSide side, Assn.list pOtn (oldToNewTable M side),
      Assn.list pPF (ps.flatten ++ List.replicate (cap - ps.flatten.length) 0),
      Assn.list pPO (csrListOffs ps),
      Assn.list pVF (vs.flatten ++ List.replicate (cap - vs.flatten.length) 0),
      Assn.list pVO (csrListOffs vs),
      Assn.list pEF (es.flatten ++ List.replicate (cap - es.flatten.length) 0),
      Assn.list pEO (csrListOffs es),
      Assn.list qFace (O.map Cell.face ++ List.replicate (nc - O.length) 0),
      Assn.list qNp (O.map (fun c => c.ports.length) ++ List.replicate (nc - O.length) 0),
      Assn.list qPF ((O.map Cell.ports).flatten ++
        List.replicate (cap - (O.map Cell.ports).flatten.length) 0),
      Assn.list qPO (lcOffsPref (O.map Cell.ports) ++
        List.replicate (nc + 1 - (O.map Cell.ports).length) 0),
      Assn.list qVF ((O.map Cell.verts).flatten ++
        List.replicate (cap - (O.map Cell.verts).flatten.length) 0),
      Assn.list qVO (lcOffsPref (O.map Cell.verts) ++
        List.replicate (nc + 1 - (O.map Cell.verts).length) 0),
      Assn.list qEF ((O.map Cell.edges).flatten ++
        List.replicate (cap - (O.map Cell.edges).flatten.length) 0),
      Assn.list qEO (lcOffsPref (O.map Cell.edges) ++
        List.replicate (nc + 1 - (O.map Cell.edges).length) 0)]⟩)
    with ⟨sf0, sd0, f0, np0, nv0, ne0⟩
  · have hi : i < cells.length := by wr_omega
    wr_set O := lcOuterPref cells shrunk M side i with hOdef
    have hsfF : shrunk[i]'(by wr_omega) < M.F := hshF _ (List.getElem_mem _)
    have hOL : O.length ≤ i := lcOuterPref_length_le cells shrunk M side i
    have hOp : (O.map Cell.ports).flatten.length ≤ (ps.take i).flatten.length :=
      lcOuterPref_flat_le cells shrunk M side Cell.ports
        (fun _ _ h => (lcOuterCell_lists h).1) i hinv
    have hOv : (O.map Cell.verts).flatten.length ≤ (vs.take i).flatten.length :=
      lcOuterPref_flat_le cells shrunk M side Cell.verts
        (fun _ _ h => (lcOuterCell_lists h).2.1) i hinv
    have hOe : (O.map Cell.edges).flatten.length ≤ (es.take i).flatten.length :=
      lcOuterPref_flat_le cells shrunk M side Cell.edges
        (fun _ _ h => (lcOuterCell_lists h).2.2) i hinv
    have hpS : ((ps.take (i + 1)).flatten).length =
        (ps.take i).flatten.length + cells[i].ports.length := by
      rw [glueFlat_take_succ ps (by simp [ps]; wr_omega), List.length_append]; simp [ps]
    have hvS : ((vs.take (i + 1)).flatten).length =
        (vs.take i).flatten.length + cells[i].verts.length := by
      rw [glueFlat_take_succ vs (by simp [vs]; wr_omega), List.length_append]; simp [vs]
    have heS : ((es.take (i + 1)).flatten).length =
        (es.take i).flatten.length + cells[i].edges.length := by
      rw [glueFlat_take_succ es (by simp [es]; wr_omega), List.length_append]; simp [es]
    have hpL := glueFlat_take_length_le ps (i + 1)
    have hvL := glueFlat_take_length_le vs (i + 1)
    have heL := glueFlat_take_length_le es (i + 1)
    have hgs : shrunk.getD i 0 = shrunk[i]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    have hgc : cells.getD i emptyCell = cells[i] := List.getD_eq_getElem _ _ hi
    have hpi : ps.getD i [] = cells[i].ports := by
      rw [List.getD_eq_getElem _ _ (by simp [ps]; wr_omega)]; simp [ps]
    have hvi : vs.getD i [] = cells[i].verts := by
      rw [List.getD_eq_getElem _ _ (by simp [vs]; wr_omega)]; simp [vs]
    have hei : es.getD i [] = cells[i].edges := by
      rw [List.getD_eq_getElem _ _ (by simp [es]; wr_omega)]; simp [es]
    have hpS' : ((ps.take (i + 1)).flatten).length =
        (ps.take i).flatten.length + (ps.getD i []).length := by rw [hpi]; exact hpS
    have hvS' : ((vs.take (i + 1)).flatten).length =
        (vs.take i).flatten.length + (vs.getD i []).length := by rw [hvi]; exact hvS
    have heS' : ((es.take (i + 1)).flatten).length =
        (es.take i).flatten.length + (es.getD i []).length := by rw [hei]; exact heS
    sep_step
    sep_step
    sep_step
    · have hside1 : side.getD (shrunk.getD i 0) 0 = 1 := by
        rw [hgs, List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
      wr_set c' : Cell := ⟨cells[i].ports, cells[i].verts, cells[i].edges,
        ((keptFlagsBySide M side).map Fin.val).idxOf shrunk[i]⟩ with hc'
      have hsome : lcOuterCell cells shrunk M side i = some c' := by
        unfold lcOuterCell; rw [hside1]; simp only [hgc, hgs]; rfl
      have hO1 : lcOuterPref cells shrunk M side (i + 1) = O ++ [c'] := by
        rw [lcOuterPref_succ, hsome]; rfl
      have hBp : (lcOuterPref cells shrunk M side (i + 1)).map Cell.ports =
          O.map Cell.ports ++ [ps.getD i []] := by rw [hO1, hpi]; simp [c']
      have hBv : (lcOuterPref cells shrunk M side (i + 1)).map Cell.verts =
          O.map Cell.verts ++ [vs.getD i []] := by rw [hO1, hvi]; simp [c']
      have hBe : (lcOuterPref cells shrunk M side (i + 1)).map Cell.edges =
          O.map Cell.edges ++ [es.getD i []] := by rw [hO1, hei]; simp [c']
      have hOL1 : (lcOuterPref cells shrunk M side (i + 1)).length = O.length + 1 := by
        rw [hO1]; simp
      have hTp : ((lcOuterPref cells shrunk M side (i + 1)).map Cell.ports).flatten.length =
          (O.map Cell.ports).flatten.length + (ps.getD i []).length := by rw [hBp]; simp
      have hTv : ((lcOuterPref cells shrunk M side (i + 1)).map Cell.verts).flatten.length =
          (O.map Cell.verts).flatten.length + (vs.getD i []).length := by rw [hBv]; simp
      have hTe : ((lcOuterPref cells shrunk M side (i + 1)).map Cell.edges).flatten.length =
          (O.map Cell.edges).flatten.length + (es.getD i []).length := by rw [hBe]; simp
      have hpk : (ps.getD i []).length ≤ cap - (O.map Cell.ports).flatten.length := by
        rw [hpi]; wr_omega
      have hvk : (vs.getD i []).length ≤ cap - (O.map Cell.verts).flatten.length := by
        rw [hvi]; wr_omega
      have hek : (es.getD i []).length ≤ cap - (O.map Cell.edges).flatten.length := by
        rw [hei]; wr_omega
      have hpsL : ps.length = nc := by simp [ps, nc]
      have hvsL : vs.length = nc := by simp [vs, nc]
      have hesL : es.length = nc := by simp [es, nc]
      sep_step
      have hf' : f = ((keptFlagsBySide M side).map Fin.val).idxOf shrunk[i] := by
        rw [hf, ← lcOtn_eq M side hsfF (by rw [← hgs]; exact hside1),
          List.getD_eq_getElem _ _ (by wr_omega)]
      sep_step
      rw [glue_set_after (m := nc - O.length) (o := O.length) (O.map Cell.face) _ (by wr_omega)
        (by simp)]
      sep_step from (⟨ps, List.replicate (cap - ps.flatten.length) 0, i, O.map Cell.ports,
        cap - (O.map Cell.ports).flatten.length, nc + 1 - (O.map Cell.ports).length⟩ :
        CsrItemInput)
      rw [glue_pad_flat_step cap hBp, glue_pad_offs_step (nc + 1) hBp]
      have hnp' : np = c'.ports.length := by rw [hnp, hpi]
      sep_step
      rw [glue_set_after (m := nc - O.length) (o := O.length) (O.map fun c => c.ports.length) _
        (by wr_omega) (by simp)]
      sep_step
      sep_step from (⟨vs, List.replicate (cap - vs.flatten.length) 0, i, O.map Cell.verts,
        cap - (O.map Cell.verts).flatten.length, nc + 1 - (O.map Cell.verts).length⟩ :
        CsrItemInput)
      rw [glue_pad_flat_step cap hBv, glue_pad_offs_step (nc + 1) hBv]
      sep_step
      sep_step from (⟨es, List.replicate (cap - es.flatten.length) 0, i, O.map Cell.edges,
        cap - (O.map Cell.edges).flatten.length, nc + 1 - (O.map Cell.edges).length⟩ :
        CsrItemInput)
      rw [glue_pad_flat_step cap hBe, glue_pad_offs_step (nc + 1) hBe,
        glue_pad_word_step Cell.face nc hO1 hf',
        glue_pad_word_step (fun c => c.ports.length) nc hO1 hnp']
      subst hne
      sep_step
      sep_step
    · have hne : (side.getD (shrunk.getD i 0) 0 == 1) = false := by
        rw [hgs, List.getD_eq_getElem _ _ (by wr_omega), ← hsd]; simpa using hcond
      have hnone : lcOuterCell cells shrunk M side i = none := by
        unfold lcOuterCell; rw [hne]; rfl
      have hstay : lcOuterPref cells shrunk M side (i + 1) = O := by
        rw [lcOuterPref_succ, hnone, Option.toList_none, List.append_nil]
      rw [← hstay]
      sep_step
  · wr_set O := lcOuterPref cells shrunk M side nc with hOdef
    have hOL : O.length ≤ nc := lcOuterPref_length_le cells shrunk M side nc
    have e1 : nc + 1 - (O.map Cell.ports).length - 1 = nc - O.length := by
      simp only [List.length_map]; wr_omega
    have e2 : nc + 1 - (O.map Cell.verts).length - 1 = nc - O.length := by
      simp only [List.length_map]; wr_omega
    have e3 : nc + 1 - (O.map Cell.edges).length - 1 = nc - O.length := by
      simp only [List.length_map]; wr_omega
    have hl1 := lcOffsPref_length (O.map Cell.ports)
    have hl2 := lcOffsPref_length (O.map Cell.verts)
    have hl3 := lcOffsPref_length (O.map Cell.edges)
    simp only [List.length_map] at hl1 hl2 hl3
    sep_step
    rw [glue_set_after (m := nc + 1 - (O.map Cell.ports).length) (o := O.length)
      (lcOffsPref (O.map Cell.ports)) _ (by simp; wr_omega) (by simp [lcOffsPref_length]),
      ← csrListOffs_eq_lcOffsPref, e1]
    sep_step
    rw [glue_set_after (m := nc + 1 - (O.map Cell.verts).length) (o := O.length)
      (lcOffsPref (O.map Cell.verts)) _ (by simp; wr_omega) (by simp [lcOffsPref_length]),
      ← csrListOffs_eq_lcOffsPref, e2]
    sep_step
    rw [glue_set_after (m := nc + 1 - (O.map Cell.edges).length) (o := O.length)
      (lcOffsPref (O.map Cell.edges)) _ (by simp; wr_omega) (by simp [lcOffsPref_length]),
      ← csrListOffs_eq_lcOffsPref, e3]
    have hfull : O = cropOuterCellsDet cells shrunk M side := lcOuterPref_full cells shrunk M side
    have ht1 := glueFlat_take_length_le ps nc
    have ht2 := glueFlat_take_length_le vs nc
    have ht3 := glueFlat_take_length_le es nc
    rw [hfull]
    sep_run

end MinorDecomp

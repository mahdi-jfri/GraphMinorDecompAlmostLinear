/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunTopFacts
public import MinorDecomp.Nest.BandAlgoStripRectRunFilter
public import MinorDecomp.Nest.BandAlgoStripRectRunUnit
public import MinorDecomp.Nest.BandAlgoStripRectRunMap
import WordRAM.Sep.Tactic
import WordRAM.Sep.Bridge
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The rectangle of a strip: `bandStripRect`

`bandStripRect` computes the rectangle `x.rect` of a strip and writes its tables
(`lhRunRectTabs`), with the descriptor at the heap pointer `hp`. It first computes the unit of its
slots (`bandStripRectUnit`) and the sizes of the strip society, then runs its phases in slots of
`S = 8 · unit` words from `b = hp + 38`:

1. the decoding of the strip (`bandStripRectDecode`, slots `0` to `24`);
2. the map of the drawing, with its boundary cycle and its refinement (`bandStripRectMap`, slots
   `25` to `42`);
3. the traced map and the two traced paths (`bandStripRectRails`, slots `44` to `51`);
4. the cut of the rectangle out of the boundary cycle map (`bandStripRectCut`, slots `52` to `80`);
5. the cells of the rectangle (`bandStripRectFilter`, slots `81` to `92`);
6. the descriptor (`bandStripRectDesc`).

The slots fit in the space `2000 · size`, since the unit is at most the size plus `14`
(`unit_le`) and the size is at least `12` (`size_ge`). The cost fits in `500000 · size` for the
same reason (`BandStripRectInput.rect_cost_le`).

The proof of the program gives the tables one by one (`bandStripRectPiecesSpec`). They are put
together into `bandStripPartTabs` and `lhRunRectTabs` after that proof, by weakening its spec
(`bandStripRect_meets`), so that the long proof of the program does not also join the tables.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

public section

/-- The tables that `bandStripRect` reads, one by one. -/
theorem bandRect_partTabs_eq (x : BandStripRectInput)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℕ) :
    bandStripPartTabs x ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ =
      Assn.list a0 x.Sg.graph.encode * Assn.list a1 x.keptV * Assn.list a2 x.keptE *
      Assn.list a3 x.P_crop.encode * Assn.list a4 x.M_Z * Assn.list a5 x.sp.Q_orig.encode *
      Assn.list a6 x.sp.XQ * Assn.list a7 x.YQd * Assn.list a8 x.sp.M_V *
      Assn.list a9 x.sp.M_E * Assn.list a10 x.sp.R_st.encode := rfl

/-- **The slots of `bandStripRect`**: the descriptor, then the slots of each phase, then the
rest. -/
theorem bandRect_top_slots (hp S r : ℕ) :
    Assn.free hp (38 + 93 * S + r) =
      Assn.free hp 38 * Assn.free (hp + 38) (25 * S) * Assn.free (hp + 38 + 25 * S) (18 * S) *
      Assn.free (hp + 38 + 43 * S) S * Assn.free (hp + 38 + 44 * S) (8 * S) *
      Assn.free (hp + 38 + 52 * S) (29 * S) * Assn.free (hp + 38 + 81 * S) (12 * S) *
      Assn.free (hp + 38 + 93 * S) r := by
  rw [bandRect_free_join hp (hp + 38) 38 (25 * S) rfl,
    bandRect_free_join hp (hp + 38 + 25 * S) (38 + 25 * S) (18 * S) (by ring),
    bandRect_free_join hp (hp + 38 + 43 * S) (38 + 25 * S + 18 * S) S (by ring),
    bandRect_free_join hp (hp + 38 + 44 * S) (38 + 25 * S + 18 * S + S) (8 * S) (by ring),
    bandRect_free_join hp (hp + 38 + 52 * S) (38 + 25 * S + 18 * S + S + 8 * S) (29 * S)
      (by ring),
    bandRect_free_join hp (hp + 38 + 81 * S) (38 + 25 * S + 18 * S + S + 8 * S + 29 * S)
      (12 * S) (by ring),
    bandRect_free_join hp (hp + 38 + 93 * S)
      (38 + 25 * S + 18 * S + S + 8 * S + 29 * S + 12 * S) r (by ring)]
  congr 1
  ring

namespace BandStripRectInput

variable {x : BandStripRectInput}

/-- **The cost of `bandStripRect` fits in `500000 · size`.** Each phase costs at most a constant
times the unit, the decoding also costs a term of the size (`decode_cost_le`), and the unit is at
most the size plus `14` (`unit_le`), where the size is at least `12` (`size_ge`). -/
theorem rect_cost_le (h : BandStripFacts x) :
    bandStripRectUnitCost x + bandStripRectDecodeCost x + bandStripRectMapCost x +
      bandStripRectRailsCost x + bandStripRectCutCost x + bandStripRectFilterCost x +
      bandStripRectDescCost + 50 * x.sp.Q_orig.paths.length + 40 * x.Sg.graph.n +
      40 * x.Sg.graph.edges.length + 1000 ≤ 500000 * bandStripRectSize x := by
  have hd := decode_cost_le h
  have hU := unit_eq (x := x)
  have hule := unit_le h
  have hB12 := size_ge h
  have hP : x.sp.Q_orig.paths.length + 1 ≤ x.sp.Q_orig.encode.length := by
    have := paths_length_le_encode x.sp.Q_orig.paths
    simp only [Transaction.encode, List.length_cons]
    wr_omega
  have hm : x.Sg.graph.edges.length = x.Sg.graph.m := rfl
  simp only [bandStripRectUnitCost, bandStripRectMapCost, bandStripRectRailsCost,
    bandStripRectCutCost, bandStripRectFilterCost, bandStripRectDescCost]
  wr_omega

end BandStripRectInput

/-- **A label table of `S` words** of a map with at most `S` flags: the labels of its flags, then
the rest. -/
theorem bandRect_tab_split (p S : ℕ) (M : NodeMap) (hM : M.F ≤ S) :
    Assn.list p (tab S M.labN) = Assn.list p (nodeMapLabEnc M) *
      Assn.list (p + M.F) ((List.range (S - M.F)).map fun i => M.labN (M.F + i)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [Nat.add_sub_cancel_left, tab, List.range_add, List.map_append, Assn.list_append,
    List.length_map, List.length_range, List.map_map]
  rfl

end

/-! ### The program -/

@[expose] public section

/-- **The rectangle of a strip.** Compute the unit, the sizes of the strip society, and run the
phases in slots of `8 · unit` words from `hp + 38`; write the descriptor at `hp`. -/
wram_def bandStripRect (txLen unitP count decode map rails cut filter desc : ℕ)
    (pSgG, pKeptV, pKeptE, pPcrop, pMZ, pQOrig, pXQ, nX, pYQd, nY, pMV, pME, pR, nn, nG, mG,
      hp) {
  nP := mem[pQOrig]
  q := txLen(pQOrig, nP)
  u := unitP(pSgG, pR, q, nX, nY, nn, nG, mG)
  S := 8 * u
  b := hp + 38
  sn := mem[pSgG]
  sm := mem[pSgG + 1]
  rF := mem[pR]
  nSt := count(pMV, sn)
  mSt := count(pME, sm)
  nZ := decode(pMZ, sn, pMV, pME, sm, pKeptV, pKeptE, nG, pQOrig, 8 * nn, pXQ, nX, pYQd, nY,
    pPcrop, b, S)
  r := map(pR, nX + nY, nSt, mSt, b, S)
  r := rails(nn, b, S)
  FR := cut(nX + nY, nX, nSt, rF, b, S)
  kc := filter(nG, mG, FR, b, S)
  r := desc(hp, b, S, nZ, q, FR, kc)
  return hp
}

/-- The spec of `bandStripRect` with the tables one by one: the tables that it reads
(`bandRect_partTabs_eq`) and the tables of `x.rect` (`BandStripRectInput.tabs_eq`), with the facts
that `BandStripRectInput.rect_fits` needs. -/
def bandStripRectPiecesSpec (w : ℕ) : Spec BandStripRectInput where
  pre := fun x args =>
    ⨆ (pSgG : ℕ) (pKeptV : ℕ) (pKeptE : ℕ) (pPcrop : ℕ) (pMZ : ℕ) (pQOrig : ℕ) (pXQ : ℕ)
      (pYQd : ℕ) (pMV : ℕ) (pME : ℕ) (pR : ℕ) (hp : ℕ),
      let pt : BandStripPartPtrs := ⟨pSgG, pKeptV, pKeptE, pPcrop, pMZ, pQOrig, pXQ, pYQd, pMV,
        pME, pR⟩
      ⌜args = [pSgG, pKeptV, pKeptE, pPcrop, pMZ, pQOrig, pXQ, x.sp.XQ.length, pYQd,
          x.YQd.length, pMV, pME, pR, x.n, x.G.n, x.G.m, hp] ∧
        BandStripFacts x ∧ pt.Fits x w ∧ hp + bandStripRectSpace x < 2 ^ w⌝ *
      bandStripPartTabs x pt * Assn.free hp (bandStripRectSpace x)
  post := fun x args ret =>
    let S := 8 * x.unit
    ⨆ (pSgG : ℕ) (pKeptV : ℕ) (pKeptE : ℕ) (pPcrop : ℕ) (pMZ : ℕ) (pQOrig : ℕ) (pXQ : ℕ)
      (pYQd : ℕ) (pMV : ℕ) (pME : ℕ) (pR : ℕ) (hp : ℕ) (g : x.Guards),
      let b := hp + 38
      let O := BandStripRectInput.rectCellsG g
      ⌜args = [pSgG, pKeptV, pKeptE, pPcrop, pMZ, pQOrig, pXQ, x.sp.XQ.length, pYQd,
          x.YQd.length, pMV, pME, pR, x.n, x.G.n, x.G.m, hp] ∧ ret = hp ∧ BandStripFacts x ∧
        (BandStripRectInput.MrectG g).F ≤ S ∧ b + 93 * S < 2 ^ w⌝ *
      Assn.list pSgG x.Sg.graph.encode * Assn.list pKeptV x.keptV * Assn.list pKeptE x.keptE *
      Assn.list pPcrop x.P_crop.encode * Assn.list pMZ x.M_Z * Assn.list pQOrig x.sp.Q_orig.encode *
      Assn.list pXQ x.sp.XQ * Assn.list pYQd x.YQd * Assn.list pMV x.sp.M_V *
      Assn.list pME x.sp.M_E * Assn.list pR x.sp.R_st.encode *
      Assn.list hp ((bandStripRectPtrs hp b S).desc x.rect) *
      Assn.list b x.rect.Zl * Assn.list (b + S) (markListMask x.G.n x.rect.Zl) *
      Assn.list (b + 2 * S) x.rect.selAll *
      Assn.list (b + 3 * S) (Transaction.mk x.rect.rails_S).encode *
      Assn.list (b + 72 * S) (mapT0Table (BandStripRectInput.MrectG g).toMap) *
      Assn.list (b + 73 * S) (mapT1Table (BandStripRectInput.MrectG g).toMap) *
      Assn.list (b + 74 * S) (mapT2Table (BandStripRectInput.MrectG g).toMap) *
      Assn.list (b + 79 * S) (nodeMapLabEnc (BandStripRectInput.MrectG g)) *
      Assn.list (b + 81 * S) (O.map Cell.face) *
      Assn.list (b + 82 * S) (O.map fun c => c.ports.length) *
      Assn.list (b + 83 * S) (O.map Cell.ports).flatten *
      Assn.list (b + 84 * S) (csrListOffs (O.map Cell.ports)) *
      Assn.list (b + 85 * S) (O.map Cell.verts).flatten *
      Assn.list (b + 86 * S) (csrListOffs (O.map Cell.verts)) *
      Assn.list (b + 87 * S) (O.map Cell.edges).flatten *
      Assn.list (b + 88 * S) (csrListOffs (O.map Cell.edges)) *
      Assn.list (b + 89 * S)
        (markListMask x.G.n (lcNodeList (BandStripRectInput.MrectG g) ++ O.flatMap Cell.verts)) *
      Assn.list (b + 90 * S) (markListMask x.G.m (O.flatMap Cell.edges)) *
      Assn.list (b + 4 * S) x.rect.inX *
      Assn.list (b + 91 * S) ((BandStripRectInput.trRG g).2.tail.dropLast.map x.embVf) *
      Assn.list (b + 5 * S) x.rect.inY *
      Assn.list (b + 92 * S) ((BandStripRectInput.trLG g).2.tail.dropLast.map x.embVf)

end

/-! ### The proof -/

-- The proof below never unfolds the tables of the strip. Lean would try to unfold them when it
-- compares two facts that differ, which is slow, so they are irreducible here.
attribute [local irreducible] BandStripRectInput.Sst BandStripRectInput.MtrG
  BandStripRectInput.MrimH BandStripRectInput.csTrH BandStripRectInput.cs1G BandStripRectInput.trRG
  BandStripRectInput.trLG BandStripRectInput.i1 BandStripRectInput.iR BandStripRectInput.jR
  BandStripRectInput.j1 BandStripRectInput.unit BandStripRectInput.origV BandStripRectInput.cellsTrG
  BandStripRectInput.sideG BandStripRectInput.keptG BandStripRectInput.CG BandStripRectInput.ΓG
  BandStripRectInput.otnG BandStripRectInput.MrectG BandStripRectInput.fSideG
  BandStripRectInput.rRimG BandStripRectInput.pullR BandStripRectInput.pullL
  BandStripRectInput.railsG BandStripRectInput.rail1 BandStripRectInput.railR
  BandStripRectInput.faceAsG BandStripRectInput.rectCellsG BandStripRectInput.origE
  BandStripRectInput.fRectG letterStripRectDet

open BandStripRectInput in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem bandStripRect_meets_pieces {w : ℕ} {p : Program}
    {fn txLen unitP count decode map rails cut filter desc : ℕ}
    (hproc : p.procs[fn]? =
      some (bandStripRect txLen unitP count decode map rails cut filter desc))
    (hTx : Meets w p txLen ((bandRectTxLenSpec w).withCost fun x _ => 50 * x.2 + 20))
    (hU : Meets w p unitP ((bandStripRectUnitSpec w).withCost fun x _ =>
      bandStripRectUnitCost x))
    (hC : Meets w p count ((bandRectCountNzSpec w).withCost fun x _ => 40 * x.2 + 20))
    (hD : Meets w p decode ((bandStripRectDecodeSpec w).withCost fun x _ =>
      bandStripRectDecodeCost x))
    (hM : Meets w p map ((bandStripRectMapSpec w).withCost fun x _ => bandStripRectMapCost x))
    (hR : Meets w p rails ((bandStripRectRailsSpec w).withCost fun x _ =>
      bandStripRectRailsCost x))
    (hK : Meets w p cut ((bandStripRectCutSpec w).withCost fun x _ => bandStripRectCutCost x))
    (hF : Meets w p filter ((bandStripRectFilterSpec w).withCost fun x _ =>
      bandStripRectFilterCost x))
    (hE : Meets w p desc ((bandStripRectDescSpec w).withCost fun _ _ => bandStripRectDescCost)) :
    Meets w p fn ((bandStripRectPiecesSpec w).withCost fun x _ => bandStripRectCost x) := by
  sep_enter x with h hfit hsp
  dsimp only [bandStripRectCost, bandStripRectSpace] at *
  have hU0 := unit_eq (x := x)
  have hule := unit_le h
  have hB12 := size_ge h
  have hRw := R_words (x := x)
  have hRl := bandRect_rend_encode_length x.sp.R_st
  obtain ⟨hfS, hfkV, hfkE, hfPc, hfMZ, hfQ, hfX, hfY, hfMV, hfME, hfR⟩ := hfit
  sep_apply (bandRect_partTabs_eq x pSgG pKeptV pKeptE pPcrop pMZ pQOrig pXQ pYQd pMV pME pR)
  -- The words of the paths `Q_orig`.
  have hQ0 : 0 < x.sp.Q_orig.encode.length := by simp [Transaction.encode]
  sep_step
  simp only [Transaction.encode, List.getElem_cons_zero] at hnP
  subst hnP
  sep_step from (x.sp.Q_orig.paths, x.sp.Q_orig.paths.length)
  rw [← bandRect_tx_encode_length] at hq
  subst hq
  have hG1 : 1 < x.Sg.graph.encode.length := by simp [Graph.encode, encPairs]
  -- The unit.
  sep_step from x
  sep_step
  subst hS
  sep_step
  -- The sizes of `Sg` and of the strip society.
  sep_step
  sep_step
  simp only [Graph.encode, encPairs, List.getElem_cons_succ, List.getElem_cons_zero] at hsn hsm
  subst hsn hsm
  -- The flags of the map of the drawing.
  have h0 : 0 < x.sp.R_st.encode.length := by wr_omega
  sep_step
  rw [bandRect_rend_get_zero _ h0] at hrF
  subst hrF
  have hMV := h.hMV_len
  have hME := h.hME_len
  have hm : x.Sg.graph.edges.length = x.Sg.graph.m := rfl
  sep_step from (x.sp.M_V, x.Sg.graph.n)
  rw [← Sst_n] at hnSt
  subst hnSt
  sep_step from (x.sp.M_E, x.Sg.graph.edges.length)
  rw [hm, ← Sst_m] at hmSt
  subst hmSt
  -- The slots.
  have hspace : 38 + 93 * (8 * x.unit) ≤ 2000 * bandStripRectSize x := by wr_omega
  sep_apply (bandRect_free_congr hp hp (2000 * bandStripRectSize x)
    (38 + 93 * (8 * x.unit) + (2000 * bandStripRectSize x - 38 - 93 * (8 * x.unit))) rfl
    (by wr_omega))
  sep_apply (bandRect_top_slots hp (8 * x.unit)
    (2000 * bandStripRectSize x - 38 - 93 * (8 * x.unit)))
  -- The phases.
  have hsl : x.sp.XQ.length + x.YQd.length = x.Sst.sites.length := (Sst_sites_length (x := x)).symm
  have hb93 : hp + 38 + 93 * (8 * x.unit) < 2 ^ w := by wr_omega
  have hb81 : hp + 38 + 81 * (8 * x.unit) < 2 ^ w := by wr_omega
  have hb52 : hp + 38 + 52 * (8 * x.unit) < 2 ^ w := by wr_omega
  have hqe : (Transaction.mk x.sp.Q_orig.paths).encode.length = x.sp.Q_orig.encode.length := rfl
  sep_step from x
  subst hnZ
  sep_step from x
  sep_step from x
  sep_step from x
  sep_step from x
  sep_step from x
  have hcost := rect_cost_le h
  sep_apply (bandRect_tab_split (hp + 38 + 79 * (8 * x.unit)) (8 * x.unit) (MrectG g)
    (by assumption))
  sep_step

/-- **`bandStripRect` meets its spec**: the tables one by one that the proof of the program gives
are the tables that it reads (`bandRect_partTabs_eq`) and the tables of `x.rect` at the places
`bandStripRectPtrs` (`BandStripRectInput.tabs_eq`), which fit (`BandStripRectInput.rect_fits`). -/
public theorem bandStripRect_meets {w : ℕ} {p : Program}
    {fn txLen unitP count decode map rails cut filter desc : ℕ}
    (hproc : p.procs[fn]? =
      some (bandStripRect txLen unitP count decode map rails cut filter desc))
    (hTx : Meets w p txLen ((bandRectTxLenSpec w).withCost fun x _ => 50 * x.2 + 20))
    (hU : Meets w p unitP ((bandStripRectUnitSpec w).withCost fun x _ =>
      bandStripRectUnitCost x))
    (hC : Meets w p count ((bandRectCountNzSpec w).withCost fun x _ => 40 * x.2 + 20))
    (hD : Meets w p decode ((bandStripRectDecodeSpec w).withCost fun x _ =>
      bandStripRectDecodeCost x))
    (hM : Meets w p map ((bandStripRectMapSpec w).withCost fun x _ => bandStripRectMapCost x))
    (hR : Meets w p rails ((bandStripRectRailsSpec w).withCost fun x _ =>
      bandStripRectRailsCost x))
    (hK : Meets w p cut ((bandStripRectCutSpec w).withCost fun x _ => bandStripRectCutCost x))
    (hF : Meets w p filter ((bandStripRectFilterSpec w).withCost fun x _ =>
      bandStripRectFilterCost x))
    (hE : Meets w p desc ((bandStripRectDescSpec w).withCost fun _ _ => bandStripRectDescCost)) :
    Meets w p fn ((bandStripRectSpec w).withCost fun x _ => bandStripRectCost x) := by
  refine Meets.weaken (bandStripRect_meets_pieces hproc hTx hU hC hD hM hR hK hF hE)
    fun x args _ _ _ _ hpre => ⟨x, hpre, fun v => ?_⟩
  refine le_trans ?_ (Assn.le_mul_gc _)
  dsimp only [Spec.withCost, bandStripRectPiecesSpec, bandStripRectSpec]
  refine iSup_le fun pSgG => iSup_le fun pKeptV => iSup_le fun pKeptE => iSup_le fun pPcrop =>
    iSup_le fun pMZ => iSup_le fun pQOrig => iSup_le fun pXQ => iSup_le fun pYQd =>
    iSup_le fun pMV => iSup_le fun pME => iSup_le fun pR => iSup_le fun hp =>
    iSup_le fun g => ?_
  refine le_iSup_of_le pSgG (le_iSup_of_le pKeptV (le_iSup_of_le pKeptE (le_iSup_of_le pPcrop
    (le_iSup_of_le pMZ (le_iSup_of_le pQOrig (le_iSup_of_le pXQ (le_iSup_of_le pYQd
    (le_iSup_of_le pMV (le_iSup_of_le pME (le_iSup_of_le pR (le_iSup_of_le hp
    (le_iSup_of_le (bandStripRectPtrs hp (hp + 38) (8 * x.unit)) ?_))))))))))))
  simp only [mul_assoc]
  rw [Assn.pure_mul_le]
  rintro ⟨hargs, hret, h, hMS, hw⟩
  refine Assn.le_pure_mul ⟨hargs, hret, rfl, BandStripRectInput.rect_fits h g hMS (by wr_omega) hw⟩
    (le_of_eq ?_)
  rw [bandRect_partTabs_eq, BandStripRectInput.tabs_eq g]
  simp only [mul_assoc]

end MinorDecomp

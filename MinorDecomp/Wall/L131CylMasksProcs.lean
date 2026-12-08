module

public import MinorDecomp.Wall.L131CylMasksMath
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Helper Procedures for the Cycle-Mask Program of Lemma 13.1 (`l131RingStarts`, `l131MaskRowP`)

Implements and verifies the two inner helper procedures of piece c-3 of the cylinder-words program
of **Lemma 13.1** (`lem:wall-state`, Section 13) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

- `l131RingStarts (pC, σ, dst)`: single pass over `encodeCycles Cs` writing `l131RingStart Cs i` at
  `dst + i` for every `i < σ` and returning `(encodeCycles Cs).length`, in time
  `20 * ((encodeCycles Cs).length + 1)`.
- `l131MaskRowP (pTab, side, m, center, out)`: writes the `m`-word `0/1` inner-edge mask row
  `l131MaskRow R m side` at `out` using the 12-word descriptor at `pTab` (`l131CylTablesSpec`), in
  time `80 * (m + 1)`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Cycle Start Offsets: `l131RingStarts` -/

@[expose] public section

/-- Single pass over `encodeCycles Cs` at `pC`: writes `l131RingStart Cs i` at `dst + i` for each
`i < σ` and returns `(encodeCycles Cs).length`. -/
wram_def l131RingStarts (pC, σ, dst) {
  pos := 1
  for i in 0 .. σ {
    mem[dst + i] := pos
    vLen := mem[pC + pos]
    pos := pos + vLen + 1
    eLen := mem[pC + pos]
    pos := pos + eLen + 1
  }
  return pos
}

/-- Time bound for `l131RingStarts`: `20 * (encLen + 1)`. -/
def l131RingStartsCost (encLen : ℕ) : ℕ := 20 * (encLen + 1)

/-- Specification of `l131RingStarts`: writes `l131RingStart Cs i` at `dst + i` (`i < Cs.length`)
and returns `(encodeCycles Cs).length`. -/
def l131RingStartsSpec (w : ℕ) : Spec (List Cycle) where
  pre := fun Cs args =>
    ⨆ (pC : ℕ) (dst : ℕ),
      ⌜args = [pC, Cs.length, dst] ∧
        pC + (encodeCycles Cs).length < 2 ^ w ∧
        dst + Cs.length < 2 ^ w⌝ *
      Assn.list pC (encodeCycles Cs) * Assn.free dst Cs.length
  post := fun Cs args ret =>
    ⨆ (pC : ℕ) (dst : ℕ),
      ⌜args = [pC, Cs.length, dst] ∧ ret = (encodeCycles Cs).length⌝ *
      Assn.list pC (encodeCycles Cs) *
      Assn.list dst ((List.range Cs.length).map (l131RingStart Cs))

/-! ## 2. Inner-Edge Mask Row: `l131MaskRowP` -/

/-- Write the `m`-word inner-edge mask row `l131MaskRow R m side` at `out`, reading `pPO`, `pFace`,
`pBase`, `pEC` from the 12-word descriptor at `pTab`. -/
wram_def l131MaskRowP (pTab, side, m, center, out) {
  pPO := mem[pTab + 6]
  pFace := mem[pTab + 8]
  pBase := mem[pTab + 9]
  pEC := mem[pTab + 10]
  for e in 0 .. m {
    ci := mem[pEC + e]
    if ci == center {
      sf := mem[pFace + ci]
    } else {
      p0 := mem[pPO + ci]
      p1 := mem[pPO + (ci + 1)]
      np := p1 - p0
      if np == 2 {
        sf := mem[pBase + ci]
      } else {
        if np == 3 {
          sf := mem[pBase + ci] + 2
        } else {
          sf := mem[pFace + ci]
        }
      }
    }
    v := mem[side + sf]
    if v == 1 {
      mem[out + e] := 1
    } else {
      mem[out + e] := 0
    }
  }
  return 0
}

/-- Input bundle for `l131MaskRowP`. -/
structure L131MaskRowInput where
  S : Society
  R : Rendition
  hR : R.IsRendition S
  hCyl : R.IsCylindrical
  side : List ℕ
  hside_len : side.length = (l131PinMap R).F
  (pTab pT0 pT1 pT2 pLab pLabC pPO pPD pFace pBase pEC pIsN pSide pOut : ℕ)

/-- Time bound for `l131MaskRowP`: `80 * (m + 1)`. -/
def l131MaskRowCost (m : ℕ) : ℕ := 80 * (m + 1)

/-- Specification of `l131MaskRowP`: writes `l131MaskRow x.R x.S.graph.m x.side` at `x.pOut`,
keeping the 12-word descriptor at `x.pTab`, the read tables (`pPO`, `pFace`, `pBase`, `pEC`), and
`x.side` unchanged. -/
def l131MaskRowSpec (w : ℕ) : Spec L131MaskRowInput where
  pre := fun x args =>
    let M' := l131PinMap x.R
    let nC := x.R.cells.length
    let m := x.S.graph.m
    let fP := fun k => (x.R.cells.getD k emptyCell).ports
    ⌜args = [x.pTab, x.pSide, m, x.R.center, x.pOut] ∧
      x.pTab + 12 < 2 ^ w ∧
      x.pPO + nC + 1 < 2 ^ w ∧
      x.pFace + nC < 2 ^ w ∧
      x.pBase + nC < 2 ^ w ∧
      x.pEC + m < 2 ^ w ∧
      x.pSide + M'.F < 2 ^ w ∧
      x.pOut + m < 2 ^ w⌝ *
    Assn.list x.pTab [x.pT0, x.pT1, x.pT2, x.pLab, x.pLabC, M'.F,
      x.pPO, x.pPD, x.pFace, x.pBase, x.pEC, x.pIsN] *
    Assn.list x.pPO (offsets nC fP) *
    Assn.list x.pFace (x.R.cells.map Cell.face) *
    Assn.list x.pBase ((List.range nC).map (l131PinBase x.R)) *
    Assn.list x.pEC (edgeToCellPrefix x.R.cells m nC) *
    Assn.list x.pSide x.side *
    Assn.free x.pOut m
  post := fun x args ret =>
    let M' := l131PinMap x.R
    let nC := x.R.cells.length
    let m := x.S.graph.m
    let fP := fun k => (x.R.cells.getD k emptyCell).ports
    ⌜args = [x.pTab, x.pSide, m, x.R.center, x.pOut] ∧ ret = 0⌝ *
    Assn.list x.pTab [x.pT0, x.pT1, x.pT2, x.pLab, x.pLabC, M'.F,
      x.pPO, x.pPD, x.pFace, x.pBase, x.pEC, x.pIsN] *
    Assn.list x.pPO (offsets nC fP) *
    Assn.list x.pFace (x.R.cells.map Cell.face) *
    Assn.list x.pBase ((List.range nC).map (l131PinBase x.R)) *
    Assn.list x.pEC (edgeToCellPrefix x.R.cells m nC) *
    Assn.list x.pSide x.side *
    Assn.list x.pOut (l131MaskRow x.R m x.side)

end

/-! ## 3. Separation-Logic Proofs -/

private lemma free_split_cm (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma l131MaskRow_set_pref (R : Rendition) (m : ℕ) (side : List ℕ) {e : ℕ} (he : e < m) (v : ℕ)
    (hv : v = if side.getD (l131PinShrunk R false ((edgeToCellPrefix R.cells m R.cells.length).getD e 0)) 0 = 1
              then 1 else 0) :
    (l131MaskRowPref R m side e ++ List.replicate (m - e) 0).set e v =
      l131MaskRowPref R m side (e + 1) ++ List.replicate (m - (e + 1)) 0 := by
  rw [List.set_append, ite_eq_right (by rw [l131MaskRowPref_length]; wr_omega), l131MaskRowPref_length,
    Nat.sub_self, show m - e = (m - (e + 1)) + 1 by wr_omega, List.replicate_succ, List.set_cons_zero,
    l131MaskRowPref_succ, ← hv, List.append_assoc, List.singleton_append]

/-- `l131RingStarts` meets `l131RingStartsSpec` in time `20 * ((encodeCycles Cs).length + 1)`. -/
public theorem l131RingStarts_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131RingStarts) :
    Meets w p f ((l131RingStartsSpec w).withCost fun Cs _ => l131RingStartsCost (encodeCycles Cs).length) := by
  sep_enter Cs with hpC hdst
  have hge := encodeCycles_length_ge Cs
  dsimp only [l131RingStartsCost]
  sep_step
  have hinit : Assn.free dst Cs.length =
      Assn.list dst ((List.range 0).map (l131RingStart Cs)) * Assn.free (dst + 0) (Cs.length - 0) := by
    simp
  sep_apply hinit
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[pC, Cs.length, dst, l131RingStart Cs i, i, st.1, st.2],
     i ≤ Cs.length,
     31 * (Cs.length - i) + 12,
     [Assn.list pC (encodeCycles Cs),
      Assn.list dst ((List.range i).map (l131RingStart Cs)),
      Assn.free (dst + i) (Cs.length - i)]⟩) with st
  · have hi : i < Cs.length := by wr_omega
    have hst_next := l131RingStart_succ Cs hi
    have hst_le : l131RingStart Cs (i + 1) ≤ (encodeCycles Cs).length := by
      rw [← l131RingStart_end]; exact l131RingStart_mono Cs (by wr_omega)
    have hst_lt : l131RingStart Cs i < (encodeCycles Cs).length := by wr_omega
    have hv_lt : l131RingStart Cs i + 1 + (Cs[i]'hi).verts.length < (encodeCycles Cs).length := by wr_omega
    have hv_eq : (encodeCycles Cs)[l131RingStart Cs i]'hst_lt = (Cs[i]'hi).verts.length := by
      rw [← List.getD_eq_getElem _ _ hst_lt]; exact encodeCycles_getD_vLen Cs hi
    have he_eq : (encodeCycles Cs)[l131RingStart Cs i + 1 + (Cs[i]'hi).verts.length]'hv_lt =
        (Cs[i]'hi).edges.length := by
      rw [← List.getD_eq_getElem _ _ hv_lt]; exact encodeCycles_getD_eLen Cs hi
    have hfree_step : Assn.free (dst + i) (Cs.length - i) =
        (dst + i ↦ 0) * Assn.free (dst + i + 1) (Cs.length - (i + 1)) := by
      rw [show Cs.length - i = 1 + (Cs.length - (i + 1)) by wr_omega, free_split_cm]
      simp [Assn.free]
    sep_apply hfree_step
    sep_step
    have hmerge : Assn.list dst ((List.range i).map (l131RingStart Cs)) * (dst + i ↦ l131RingStart Cs i) *
        Assn.free (dst + i + 1) (Cs.length - (i + 1)) =
        Assn.list dst ((List.range (i + 1)).map (l131RingStart Cs)) *
        Assn.free (dst + (i + 1)) (Cs.length - (i + 1)) := by
      rw [List.range_succ, List.map_append, List.map_singleton, Assn.list_append,
        Assn.list_cons, Assn.list_nil, mul_one, List.length_map, List.length_range, Nat.add_assoc]
    sep_apply hmerge
    sep_step
    rw [hv_eq] at hvLen; subst vLen
    have hpos1 : l131RingStart Cs i + (Cs[i]'hi).verts.length < 2 ^ w := by wr_omega
    have hpos2 : l131RingStart Cs i + (Cs[i]'hi).verts.length + 1 < 2 ^ w := by wr_omega
    sep_step; subst pos
    have hcomm1 : l131RingStart Cs i + (Cs[i]'hi).verts.length + 1 =
        l131RingStart Cs i + 1 + (Cs[i]'hi).verts.length := by wr_omega
    rw [hcomm1]
    sep_step
    rw [he_eq] at heLen; subst eLen
    have hpos3 : l131RingStart Cs i + 1 + (Cs[i]'hi).verts.length + (Cs[i]'hi).edges.length < 2 ^ w := by wr_omega
    have hpos4 : l131RingStart Cs i + 1 + (Cs[i]'hi).verts.length + (Cs[i]'hi).edges.length + 1 =
        l131RingStart Cs (i + 1) := by wr_omega
    sep_step
  · rw [l131RingStart_end, Nat.sub_self]
    sep_apply (show Assn.free (dst + Cs.length) 0 = (1 : Assn) by simp)
    sep_step

/-- `l131MaskRowP` meets `l131MaskRowSpec` in time `80 * (m + 1)`. -/
public theorem l131MaskRowP_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131MaskRowP) :
    Meets w p f ((l131MaskRowSpec w).withCost fun x _ => l131MaskRowCost x.S.graph.m) := by
  sep_enter x with hpTab hpPO hpFace hpBase hpEC hpSide hpOut
  wr_set M' := l131PinMap x.R
  wr_set nC := x.R.cells.length
  wr_set m := x.S.graph.m
  wr_set fP : ℕ → List ℕ := fun k => (x.R.cells.getD k emptyCell).ports
  dsimp only [l131MaskRowCost]
  have hPO_len : (offsets nC fP).length = nC + 1 := by simp [offsets]
  have hFace_len : (x.R.cells.map Cell.face).length = nC := by simp [nC]
  have hBase_len : ((List.range nC).map (l131PinBase x.R)).length = nC := by simp [nC]
  have hEC_len : (edgeToCellPrefix x.R.cells m nC).length = m :=
    edgeToCellPrefix_length x.R.cells m nC
  have hSide_len : x.side.length = M'.F := x.hside_len
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpPO_1; subst pPO
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpFace_1; subst pFace
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpBase_1; subst pBase
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpEC_1; subst pEC
  have hinit : Assn.free x.pOut m =
      Assn.list x.pOut (l131MaskRowPref x.R m x.side 0 ++ List.replicate (m - 0) 0) := by
    simp [Assn.free, l131MaskRowPref]
  sep_apply hinit
  let F_tab : Assn :=
    Assn.list x.pTab [x.pT0, x.pT1, x.pT2, x.pLab, x.pLabC, M'.F,
      x.pPO, x.pPD, x.pFace, x.pBase, x.pEC, x.pIsN]
  sep_for (fun e (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[x.pTab, x.pSide, m, x.R.center, x.pOut, x.pPO, x.pFace, x.pBase, x.pEC,
      e, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
     e ≤ m,
     64 * (m - e) + 12,
     [F_tab,
      Assn.list x.pPO (offsets nC fP),
      Assn.list x.pFace (x.R.cells.map Cell.face),
      Assn.list x.pBase ((List.range nC).map (l131PinBase x.R)),
      Assn.list x.pEC (edgeToCellPrefix x.R.cells m nC),
      Assn.list x.pSide x.side,
      Assn.list x.pOut (l131MaskRowPref x.R m x.side e ++ List.replicate (m - e) 0)]⟩) with st
  · have he : e < m := by wr_omega
    have hout_len : (l131MaskRowPref x.R m x.side e ++ List.replicate (m - e) 0).length = m := by
      simp [l131MaskRowPref_length]; wr_omega
    obtain ⟨hci, _⟩ := l131EdgeToCell_spec x.hR he
    wr_set ci := (edgeToCellPrefix x.R.cells m nC).getD e 0
    have hci_lt : ci < nC := hci
    have hci_eq : (edgeToCellPrefix x.R.cells m nC)[e]'(by rw [hEC_len]; exact he) = ci :=
      (List.getD_eq_getElem _ _ (by rw [hEC_len]; exact he)).symm
    have hsf_lt : l131PinShrunk x.R false ci < M'.F := l131PinShrunk_lt_F x.hR x.hCyl hci_lt
    have hsf_tbl :
        (if ci = x.R.center then (x.R.cells.map Cell.face).getD ci 0
         else if (offsets nC fP).getD (ci + 1) 0 - (offsets nC fP).getD ci 0 = 2 then
           ((List.range nC).map (l131PinBase x.R)).getD ci 0
         else if (offsets nC fP).getD (ci + 1) 0 - (offsets nC fP).getD ci 0 = 3 then
           ((List.range nC).map (l131PinBase x.R)).getD ci 0 + 2
         else (x.R.cells.map Cell.face).getD ci 0) = l131PinShrunk x.R false ci :=
      l131PinShrunk_false_eq_tables x.R hci_lt
    have hface_eq : (x.R.cells.map Cell.face)[ci]'(by rw [hFace_len]; exact hci_lt) =
        (x.R.cells.map Cell.face).getD ci 0 :=
      (List.getD_eq_getElem _ _ (by rw [hFace_len]; exact hci_lt)).symm
    have hbase_eq : ((List.range nC).map (l131PinBase x.R))[ci]'(by rw [hBase_len]; exact hci_lt) =
        ((List.range nC).map (l131PinBase x.R)).getD ci 0 :=
      (List.getD_eq_getElem _ _ (by rw [hBase_len]; exact hci_lt)).symm
    have hp0_eq : (offsets nC fP)[ci]'(by rw [hPO_len]; wr_omega) = (offsets nC fP).getD ci 0 :=
      (List.getD_eq_getElem _ _ (by rw [hPO_len]; wr_omega)).symm
    have hp1_eq : (offsets nC fP)[ci + 1]'(by rw [hPO_len]; wr_omega) = (offsets nC fP).getD (ci + 1) 0 :=
      (List.getD_eq_getElem _ _ (by rw [hPO_len]; wr_omega)).symm
    have hp0_le_p1 : (offsets nC fP).getD ci 0 ≤ (offsets nC fP).getD (ci + 1) 0 := by
      rw [offsets_getD fP (by wr_omega : ci ≤ nC), offsets_getD fP (by wr_omega : ci + 1 ≤ nC), start_succ]
      wr_omega
    have hv_eq : x.side[l131PinShrunk x.R false ci]'(by rw [hSide_len]; exact hsf_lt) =
        x.side.getD (l131PinShrunk x.R false ci) 0 :=
      (List.getD_eq_getElem _ _ (by rw [hSide_len]; exact hsf_lt)).symm
    sep_step
    rw [hci_eq] at hci_1; subst ci_1
    -- Branch on `ci == x.R.center`
    sep_step
    · -- `ci = x.R.center`
      have hsf_eq : (x.R.cells.map Cell.face).getD ci 0 = l131PinShrunk x.R false ci := by
        simpa only [hcond, ↓reduceIte] using hsf_tbl
      sep_step; rw [hface_eq, hsf_eq] at hsf; subst sf
      sep_step; rw [hv_eq] at hv; subst v
      sep_step
      · have hset := l131MaskRow_set_pref x.R m x.side he 1 (ite_eq_left hcond_1).symm
        sep_step
      · have hset := l131MaskRow_set_pref x.R m x.side he 0 (ite_eq_right hcond_1).symm
        sep_step
    · -- `ci ≠ x.R.center`
      sep_step
      sep_step; rw [hp0_eq] at hp0; subst p0
      sep_step
      sep_step; rw [hp1_eq] at hp1; subst p1
      sep_step
      sep_step
      sep_step
      · -- `np = 2`
        have hsf_eq : ((List.range nC).map (l131PinBase x.R)).getD ci 0 = l131PinShrunk x.R false ci := by
          rw [ite_eq_right hcond] at hsf_tbl
          split_ifs at hsf_tbl <;> first | exact hsf_tbl | wr_omega
        sep_step; rw [hbase_eq, hsf_eq] at hsf; subst sf
        sep_step; rw [hv_eq] at hv; subst v
        sep_step
        · have hset := l131MaskRow_set_pref x.R m x.side he 1 (ite_eq_left hcond_2).symm
          sep_step
        · have hset := l131MaskRow_set_pref x.R m x.side he 0 (ite_eq_right hcond_2).symm
          sep_step
      · -- `np ≠ 2`
        sep_step
        · -- `np = 3`
          have hsf_eq : ((List.range nC).map (l131PinBase x.R)).getD ci 0 + 2 = l131PinShrunk x.R false ci := by
            rw [ite_eq_right hcond] at hsf_tbl
            split_ifs at hsf_tbl <;> first | exact hsf_tbl | wr_omega
          have hbase_lt2w : ((List.range nC).map (l131PinBase x.R)).getD ci 0 + 2 < 2 ^ w := by
            rw [hsf_eq]; wr_omega
          sep_step; rw [hbase_eq, hsf_eq] at hsf; subst sf
          sep_step; rw [hv_eq] at hv; subst v
          sep_step
          · have hset := l131MaskRow_set_pref x.R m x.side he 1 (ite_eq_left hcond_3).symm
            sep_step
          · have hset := l131MaskRow_set_pref x.R m x.side he 0 (ite_eq_right hcond_3).symm
            sep_step
        · -- `np ≠ 3`
          have hsf_eq : (x.R.cells.map Cell.face).getD ci 0 = l131PinShrunk x.R false ci := by
            rw [ite_eq_right hcond] at hsf_tbl
            split_ifs at hsf_tbl <;> first | exact hsf_tbl | wr_omega
          sep_step; rw [hface_eq, hsf_eq] at hsf; subst sf
          sep_step; rw [hv_eq] at hv; subst v
          sep_step
          · have hset := l131MaskRow_set_pref x.R m x.side he 1 (ite_eq_left hcond_3).symm
            sep_step
          · have hset := l131MaskRow_set_pref x.R m x.side he 0 (ite_eq_right hcond_3).symm
            sep_step
  · rw [l131MaskRowPref_full, Nat.sub_self, List.replicate_zero, List.append_nil]
    dsimp only [F_tab]
    sep_step

end MinorDecomp.Wall

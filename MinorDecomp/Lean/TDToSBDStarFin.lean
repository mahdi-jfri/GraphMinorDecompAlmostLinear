module

public import MinorDecomp.Lean.TDToSBDStarHG
import MinorDecomp.Wram.FastArithHook

/-!
# The star, assembled

`tdsStar` writes the whole star that starts the builder of Main Lemma 4.2 into an empty store:
the tree arrays by `tdsStarArr`, the arena and the adhesions by `tdsStarHGLoop`, and then the
header and the size of the center. It runs in `O(|V(G)| + |E(G)|)` steps.

* `starFin` is the store it leaves.
* `starFacts_starFin`: this store has every fact of `StarFacts`, so it is a valid stored
  superbranch decomposition of `H(G)` (by `StarFacts.validAdh`).
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The store that `tdsStar` leaves, from the empty store `S0`. -/
@[expose] def starFin (S0 : SBDState) (G : Graph) (hg : HGState) (aH aL aV aN : List ℕ) : SBDState :=
  { starArr S0 (G.n + G.m) G.n with
    nodeNext := G.n + G.m + 1
    teNext := G.n + G.m + 1
    adhNext := 1 + bdSum G (G.n + G.m)
    vNext := G.n
    nSize := S0.nSize.set 0 (G.n + G.m + bdSum G (G.n + G.m))
    teAdhHead := aH
    teAdhLen := aL
    aVert := aV
    aNext := aN
    hg := hg }

lemma getD_replicate_zero (n p : ℕ) : (List.replicate n 0).getD p 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : p < n
  · rw [List.getElem?_replicate_of_lt h]; rfl
  · rw [List.getElem?_eq_none (by simpa using h)]; rfl

lemma getD_set_eq {l : List ℕ} {i x : ℕ} (hi : i < l.length) : (l.set i x).getD i 0 = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]

private lemma getD_set_of_ne {l : List ℕ} {i j x : ℕ} (h : i ≠ j) : (l.set i x).getD j 0 = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne h, ← List.getD_eq_getElem?_getD]

/-- Reading a position of a pattern written on zeros. -/
private lemma getD_affList_zero_miss {k s o c d n p : ℕ} (h : ∀ i < n, s * i + o ≠ p) :
    (affList (List.replicate k 0) s o c d n).getD p 0 = 0 := by
  rw [getD_affList_miss h, getD_replicate_zero]

section

variable {capN capTE capA capV capE capI capVG : ℕ} {G : Graph} {hg : HGState}
  {aH aL aV aN : List ℕ}

/-- The empty store with these capacities. -/
local notation "E0" => emptySBDState capN capTE capA capV capE capI capVG

/-- The half-edges at the center, in order. -/
def centerList (N : ℕ) : List ℕ := (List.range N).map fun e => 2 * (e + 1)

private lemma length_centerList (N : ℕ) : (centerList N).length = N := by simp [centerList]

private lemma getElem_centerList {N i : ℕ} (hi : i < (centerList N).length) :
    (centerList N)[i] = 2 * (i + 1) := by simp [centerList]

/-- The doubly linked list of the half-edges at the center. -/
private lemma validDLL_center (hN1 : 1 ≤ G.n + G.m) (hcN : G.n + G.m + 1 ≤ capN)
    (hTE : G.n + G.m + 2 ≤ capTE) :
    ValidDLL ((starFin E0 G hg aH aL aV aN).nEdgeHead.getD 0 0)
      (starFin E0 G hg aH aL aV aN).hPrev (starFin E0 G hg aH aL aV aN).hNext
      (2 * (G.n + G.m + 1)) (centerList (G.n + G.m)) := by
  have hl := length_centerList (G.n + G.m)
  have hnx : (starFin E0 G hg aH aL aV aN).hNext =
      affList (List.replicate (2 * capTE) 0) 2 2 2 4 (G.n + G.m - 1) := rfl
  have hpr : (starFin E0 G hg aH aL aV aN).hPrev =
      affList (List.replicate (2 * capTE) 0) 2 4 2 2 (G.n + G.m - 1) := rfl
  have hhd : (starFin E0 G hg aH aL aV aN).nEdgeHead.getD 0 0 = 2 :=
    getD_set_eq (l := affList (List.replicate capN 0) 1 1 2 3 (G.n + G.m)) (by simp; wr_omega)
  rw [hnx, hpr, hhd]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact List.Nodup.map (fun a b (h : 2 * (a + 1) = 2 * (b + 1)) => by wr_omega) List.nodup_range
  · intro s hs
    simp only [centerList, List.mem_map, List.mem_range] at hs
    obtain ⟨e, he, rfl⟩ := hs
    wr_omega
  · rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega),
      Option.getD_some, getElem_centerList]
  · intro i hi
    rw [getElem_centerList, getElem_centerList]
    rw [getD_affList_hit (i := i) (by wr_omega) (by wr_omega) (by wr_omega) (by simp; wr_omega)]
    ring
  · intro hne
    rw [List.getLast_eq_getElem, getElem_centerList]
    exact getD_affList_zero_miss fun i hi => by wr_omega
  · intro hne
    rw [List.head_eq_getElem, getElem_centerList]
    exact getD_affList_zero_miss fun i hi => by wr_omega
  · intro i hi
    rw [getElem_centerList, getElem_centerList]
    rw [getD_affList_hit (i := i) (by wr_omega) (by wr_omega) (by wr_omega) (by simp; wr_omega)]
    ring

/-- The doubly linked list of the half-edge at a leaf. -/
private lemma validDLL_leaf (hcN : G.n + G.m + 1 ≤ capN) (hTE : G.n + G.m + 2 ≤ capTE) {e : ℕ}
    (he : e < G.n + G.m) :
    ValidDLL ((starFin E0 G hg aH aL aV aN).nEdgeHead.getD (e + 1) 0)
      (starFin E0 G hg aH aL aV aN).hPrev (starFin E0 G hg aH aL aV aN).hNext
      (2 * (G.n + G.m + 1)) [2 * (e + 1) + 1] := by
  have hnx : (starFin E0 G hg aH aL aV aN).hNext =
      affList (List.replicate (2 * capTE) 0) 2 2 2 4 (G.n + G.m - 1) := rfl
  have hpr : (starFin E0 G hg aH aL aV aN).hPrev =
      affList (List.replicate (2 * capTE) 0) 2 4 2 2 (G.n + G.m - 1) := rfl
  have hhd : (starFin E0 G hg aH aL aV aN).nEdgeHead.getD (e + 1) 0 = 2 * (e + 1) + 1 := by
    show ((affList (List.replicate capN 0) 1 1 2 3 (G.n + G.m)).set 0 2).getD (e + 1) 0 = _
    rw [getD_set_of_ne (by wr_omega), getD_affList_hit (i := e) (by wr_omega) he (by wr_omega) (by simp; wr_omega)]
    ring
  rw [hnx, hpr, hhd]
  refine ⟨⟨List.nodup_singleton _, fun s hs => ?_, rfl, fun i hi => ?_, fun _ => ?_⟩,
    fun _ => ?_, fun i hi => ?_⟩
  · rw [List.mem_singleton] at hs; wr_omega
  · simp at hi
  · exact getD_affList_zero_miss fun i hi => by simp only [List.getLast_singleton]; wr_omega
  · exact getD_affList_zero_miss fun i hi => by simp only [List.head_cons]; wr_omega
  · simp at hi

/-- **The star store is valid.** The store that `tdsStar` leaves has every fact of
`StarFacts`. -/
theorem starFacts_starFin (hG : G.IsSimple) (hN1 : 1 ≤ G.n + G.m)
    (hcN : G.n + G.m + 1 ≤ capN) (hTE : G.n + G.m + 2 ≤ capTE) (hcA : 2 * (G.n + G.m) + 1 ≤ capA)
    (hcV : G.n ≤ capV) (hcE : G.n + G.m ≤ capE) (hVG : G.n ≤ capVG)
    (hout : StarHGOut G (emptyHGState capV capE capI) hg aH aL aV aN (1 + bdSum G (G.n + G.m)))
    (hlH : aH.length = capTE) (hlL : aL.length = capTE) (hlV : aV.length = capA)
    (hlN : aN.length = capA) :
    StarFacts G (starFin E0 G hg aH aL aV aN) := by
  have hbs := bdSum_le G (G.n + G.m)
  have hcV' : hg.capV = capV := hout.capV
  have hcE' : hg.capE = capE := hout.capE
  have hsv : (starFin E0 G hg aH aL aV aN).StructValid := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlH, hlL, ?_, ?_, ?_, ?_, ?_, ?_, hlV, hlN, ?_, ?_, ?_,
      hcN, by simp [starFin], by simp [starFin, starArr, emptySBDState]; wr_omega, by simp [starFin], ?_, ?_,
      hout.valid, rfl⟩
    all_goals simp [starFin, starArr, emptySBDState, hcV', hcE']
    all_goals wr_omega
  have hcen := validDLL_center (hg := hg) (aH := aH) (aL := aL) (aV := aV) (aN := aN)
    (capA := capA) (capV := capV) (capE := capE) (capI := capI) (capVG := capVG) hN1 hcN hTE
  have hns : (starFin E0 G hg aH aL aV aN).nodeHalfEdges 0 = centerList (G.n + G.m) :=
    (slotWalk_eq_of_validSLL hcen.toValidSLL (by show _ ≤ 2 * capTE; wr_omega)).symm
  have hlf := fun {e} (he : e < G.n + G.m) => validDLL_leaf (hg := hg) (aH := aH) (aL := aL)
    (aV := aV) (aN := aN) (capA := capA) (capV := capV) (capE := capE) (capI := capI)
    (capVG := capVG) hcN hTE he
  have hnsL : ∀ e < G.n + G.m,
      (starFin E0 G hg aH aL aV aN).nodeHalfEdges (e + 1) = [2 * (e + 1) + 1] := fun e he =>
    (slotWalk_eq_of_validSLL (hlf he).toValidSLL (by show _ ≤ 2 * capTE; wr_omega)).symm
  refine ⟨hsv, rfl, rfl, rfl, rfl, ?nAct, ?nIL0, ?nIL, ?nLE, ?nD0, ?nD, ?nS0, ?nP0, ?nP, ?teA,
    ?hN0, ?hN1, ?hO0, ?hO1, ?hE0, ?hE1, ?dll0, ?mem0, ?dllL, ?memL, ?adh, hout.adhLen,
    hout.edges, hout.inc, ?hT, ?eH, ?vG, hVG⟩
  case nAct =>
    intro x hx
    show (affList (List.replicate capN 0) 1 0 0 1 (G.n + G.m + 1)).getD x 0 = _
    split_ifs with h
    · rw [getD_affList_hit (i := x) (by wr_omega) (by wr_omega) (by wr_omega) (by simp; wr_omega)]; wr_omega
    · exact getD_affList_zero_miss fun i hi => by wr_omega
  case nIL0 => exact getD_affList_zero_miss fun i hi => by wr_omega
  case nIL =>
    intro e he
    show (affList (List.replicate capN 0) 1 1 0 1 (G.n + G.m)).getD (e + 1) 0 = 1
    rw [getD_affList_hit (i := e) (by wr_omega) he (by wr_omega) (by simp; wr_omega)]; wr_omega
  case nLE =>
    intro e he
    show (affList (List.replicate capN 0) 1 1 1 0 (G.n + G.m)).getD (e + 1) 0 = e
    rw [getD_affList_hit (i := e) (by wr_omega) he (by wr_omega) (by simp; wr_omega)]; wr_omega
  case nD0 =>
    exact getD_set_eq (l := affList (List.replicate capN 0) 1 1 0 1 (G.n + G.m)) (by simp; wr_omega)
  case nD =>
    intro e he
    show ((affList (List.replicate capN 0) 1 1 0 1 (G.n + G.m)).set 0 (G.n + G.m)).getD (e + 1) 0
      = 1
    rw [getD_set_of_ne (by wr_omega), getD_affList_hit (i := e) (by wr_omega) he (by wr_omega)
      (by simp; wr_omega)]; wr_omega
  case nS0 =>
    exact getD_set_eq (l := List.replicate capN 0) (by simp; wr_omega)
  case nP0 => exact getD_affList_zero_miss fun i hi => by wr_omega
  case nP =>
    intro e he
    show (affList (List.replicate capN 0) 1 1 1 1 (G.n + G.m)).getD (e + 1) 0 = e + 1
    rw [getD_affList_hit (i := e) (by wr_omega) he (by wr_omega) (by simp; wr_omega)]; wr_omega
  case teA =>
    intro e he
    show (affList (List.replicate capTE 0) 1 1 0 1 (G.n + G.m)).getD (e + 1) 0 = 1
    rw [getD_affList_hit (i := e) (by wr_omega) he (by wr_omega) (by simp; wr_omega)]; wr_omega
  case hN0 =>
    intro e he
    exact getD_affList_zero_miss fun i hi => by wr_omega
  case hN1 =>
    intro e he
    show (affList (List.replicate (2 * capTE) 0) 2 3 1 1 (G.n + G.m)).getD (2 * (e + 1) + 1) 0
      = e + 1
    rw [getD_affList_hit (i := e) (by wr_omega) he (by wr_omega) (by simp; wr_omega)]; wr_omega
  case hO0 =>
    intro e he
    show (affList (affList (List.replicate (2 * capTE) 0) 2 2 2 3 (G.n + G.m)) 2 3 2 2
      (G.n + G.m)).getD (2 * (e + 1)) 0 = 2 * (e + 1) + 1
    rw [getD_affList_miss fun i hi => by wr_omega, getD_affList_hit (i := e) (by wr_omega) he (by wr_omega)
      (by simp; wr_omega)]; wr_omega
  case hO1 =>
    intro e he
    show (affList (affList (List.replicate (2 * capTE) 0) 2 2 2 3 (G.n + G.m)) 2 3 2 2
      (G.n + G.m)).getD (2 * (e + 1) + 1) 0 = 2 * (e + 1)
    rw [getD_affList_hit (i := e) (by wr_omega) he (by wr_omega) (by simp; wr_omega)]; wr_omega
  case hE0 =>
    intro e he
    show (affList (affList (List.replicate (2 * capTE) 0) 2 2 1 1 (G.n + G.m)) 2 3 1 1
      (G.n + G.m)).getD (2 * (e + 1)) 0 = e + 1
    rw [getD_affList_miss fun i hi => by wr_omega, getD_affList_hit (i := e) (by wr_omega) he (by wr_omega)
      (by simp; wr_omega)]; wr_omega
  case hE1 =>
    intro e he
    show (affList (affList (List.replicate (2 * capTE) 0) 2 2 1 1 (G.n + G.m)) 2 3 1 1
      (G.n + G.m)).getD (2 * (e + 1) + 1) 0 = e + 1
    rw [getD_affList_hit (i := e) (by wr_omega) he (by wr_omega) (by simp; wr_omega)]; wr_omega
  case dll0 => rw [hns]; exact hcen
  case mem0 =>
    intro h
    rw [hns]
    simp only [centerList, List.mem_map, List.mem_range]
    exact ⟨fun ⟨e, he, h'⟩ => ⟨e, he, h'.symm⟩, fun ⟨e, he, h'⟩ => ⟨e, he, h'.symm⟩⟩
  case dllL => intro e he; rw [hnsL e he]; exact hlf he
  case memL => exact hnsL
  case adh =>
    intro e he
    obtain ⟨sl, hsll, hmap⟩ := hout.adh e he
    have heq : (starFin E0 G hg aH aL aV aN).teAdhSlots (e + 1) = sl :=
      (slotWalk_eq_of_validSLL hsll (by show _ ≤ capA; wr_omega)).symm
    rw [heq]
    refine ⟨hsll, ?_, ?_, ?_, ?_⟩
    · show sl.length = aL.getD (e + 1) 0
      have h := congrArg List.length hmap
      simp only [List.length_map, List.length_reverse] at h
      rw [hout.adhLen e he]; exact h
    · show (sl.map fun a => aV.getD a 0).Nodup
      rw [hmap]; exact List.nodup_reverse.mpr (starBdList_nodup hG he)
    · show (sl.map fun a => aV.getD a 0).toFinset = _
      rw [hmap, List.toFinset_reverse]
    · intro a ha
      show aV.getD a 0 < capVG
      have hm : aV.getD a 0 ∈ (starBdList G e).reverse := hmap ▸ List.mem_map_of_mem ha
      have := starBdList_lt hG.1 he _ (List.mem_reverse.mp hm)
      wr_omega
  case hT =>
    intro e he
    show (affList (List.replicate (2 * capTE) 0) 2 2 1 0 (G.n + G.m)).getD (2 * (e + 1)) 0 = e
    rw [getD_affList_hit (i := e) (by wr_omega) he (by wr_omega) (by simp; wr_omega)]; wr_omega
  case eH =>
    intro e he
    show (affList (List.replicate capE 0) 1 0 2 2 (G.n + G.m)).getD e 0 = 2 * (e + 1)
    rw [getD_affList_hit (i := e) (by wr_omega) he (by wr_omega) (by simp; wr_omega)]; wr_omega
  case vG =>
    intro v hv
    show (affList (List.replicate capV 0) 1 0 1 0 G.n).getD v 0 = v
    rw [getD_affList_hit (i := v) (by wr_omega) hv (by wr_omega) (by simp; wr_omega)]; wr_omega

end

private lemma starArr_structValid {S : SBDState} (hS : S.StructValid) (N n : ℕ) :
    (starArr S N n).StructValid := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20,
    l21, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
  exact ⟨by simp [starArr, l1], by simp [starArr, l2], by simp [starArr, l3], by simp [starArr, l4],
    l5, by simp [starArr, l6], by simp [starArr, l7], by simp [starArr, l8], l9, l10,
    by simp [starArr, l11], by simp [starArr, l12], by simp [starArr, l13], by simp [starArr, l14],
    by simp [starArr, l15], by simp [starArr, l16], l17, l18, by simp [starArr, l19],
    by simp [starArr, l20], l21, h1, h2, h3, h4, h5, h6, h7, h8⟩

wram_def tdsStar (arrP loopP : ℕ) (descP, eP, n, nn, hasP, wP) {
  z := arrP(descP, nn, n)
  hdrP := mem[descP]
  hgDescP := mem[descP + 1]
  nSizeP := mem[descP + 6]
  ahP := mem[descP + 10]
  alP := mem[descP + 11]
  avP := mem[descP + 18]
  anP := mem[descP + 19]
  adh := loopP(hgDescP, ahP, alP, avP, anP, eP, n, nn, hasP, wP)
  mem[hdrP] := nn + 1
  mem[hdrP + 1] := nn + 1
  mem[hdrP + 2] := adh
  mem[hdrP + 3] := n
  mem[nSizeP] := nn + adh - 1
  return 0
}

/-- `tdsStar` makes no random choice. -/
theorem tdsStar_noRand (arrP loopP : ℕ) :
    (tdsStar arrP loopP).NoRand := by
  wram_no_rand

/-- Input of `tdsStar`: the graph, the layout, the capacities of the empty store, and a
two-word buffer. -/
structure StarIn where
  G : Graph
  L : SBDLayout
  capN : ℕ
  capTE : ℕ
  capA : ℕ
  capV : ℕ
  capE : ℕ
  capI : ℕ
  capVG : ℕ
  buf : List ℕ

/-- The empty store of `x`. -/
@[expose] def StarIn.S0 (x : StarIn) : SBDState :=
  emptySBDState x.capN x.capTE x.capA x.capV x.capE x.capI x.capVG

/-- **The star.** From the empty store, `tdsStar` builds the star store `starFin`, a valid
stored superbranch decomposition of `H(G)` with center `0` and leaf `e + 1` for hyperedge `e`. -/
@[expose] def tdsStarSpec (w : ℕ) : Spec StarIn where
  pre := fun x args => ⨆ (eP : ℕ) (hasP : ℕ) (wP : ℕ),
    ⌜args = [x.L.descP, eP, x.G.n, x.G.n + x.G.m, hasP, wP] ∧ x.G.IsSimple ∧
      1 ≤ x.G.n + x.G.m ∧ x.G.n + x.G.m + 1 ≤ x.capN ∧ x.G.n + x.G.m + 2 ≤ x.capTE ∧
      2 * (x.G.n + x.G.m) + 1 ≤ x.capA ∧ x.G.n ≤ x.capV ∧ x.G.n + x.G.m ≤ x.capE ∧
      1 + 2 * (x.G.n + x.G.m) ≤ x.capI ∧ x.G.n ≤ x.capVG ∧
      x.S0.StructValid ∧ x.L.AddrsOk x.S0 w ∧ x.buf.length = 2 ∧
      eP + 2 * x.G.m < 2 ^ w ∧ hasP + x.G.n < 2 ^ w ∧ wP + 2 < 2 ^ w ∧
      x.capE + x.capI + 3 < 2 ^ w ∧ 2 * (x.G.n + x.G.m) + 5 < 2 ^ w⌝ *
    sbdAssn x.L x.S0 * Assn.list eP (edgeWords x.G) * Assn.list hasP (hasEL x.G x.G.m) *
    Assn.list wP x.buf
  post := fun x args r => ⨆ (eP : ℕ) (hasP : ℕ) (wP : ℕ) (hg : HGState) (aH : List ℕ)
      (aL : List ℕ) (aV : List ℕ) (aN : List ℕ) (buf' : List ℕ),
    ⌜args = [x.L.descP, eP, x.G.n, x.G.n + x.G.m, hasP, wP] ∧ r = 0 ∧
      aH.length = x.capTE ∧ aL.length = x.capTE ∧ aV.length = x.capA ∧ aN.length = x.capA ∧
      StarHGOut x.G x.S0.hg hg aH aL aV aN (1 + bdSum x.G (x.G.n + x.G.m))⌝ *
    sbdAssn x.L (starFin x.S0 x.G hg aH aL aV aN) * Assn.list eP (edgeWords x.G) *
    Assn.list hasP (hasEL x.G x.G.m) * Assn.list wP buf'

theorem tdsStar_meets {w : ℕ} {p : Program} {f arrP loopP : ℕ}
    (hp : p.procs[f]? = some (tdsStar arrP loopP))
    (harr : Meets w p arrP ((tdsStarArrSpec w).withCost fun x _ =>
      500 * x.2.2.1 + 25 * x.2.2.2 + 600))
    (hloop : Meets w p loopP ((tdsStarHGLoopSpec w).withCost fun x _ =>
      1000 * (x.1.n + x.1.m) + 30)) :
    Meets w p f ((tdsStarSpec w).withCost fun x _ => 1600 * (x.G.n + x.G.m) + 700) := by
  sep_enter ⟨G, L, capN, capTE, capA, capV, capE, capI, capVG, buf⟩ with hGs hN1 hcN hcTE hcA
    hcV hcE hcI hcVG hsv hA hbuf heP hhasP hwP hw hw2
  wr_set S0 := emptySBDState capN capTE capA capV capE capI capVG with hS0
  -- capacities of the empty store `S0`
  have hS0N : G.n + G.m + 1 ≤ S0.capN := hcN
  have hS0TE : G.n + G.m + 2 ≤ S0.capTE := hcTE
  have hS0E : G.n + G.m ≤ S0.hg.capE := hcE
  have hS0V : G.n ≤ S0.hg.capV := hcV
  sep_step from (L, S0, G.n + G.m, G.n)
  have hsv1 := starArr_structValid hsv (G.n + G.m) G.n
  have hA1 : L.AddrsOk (starArr S0 (G.n + G.m) G.n) w :=
    hA.of_same_caps rfl rfl rfl rfl rfl rfl rfl
  sep_apply (sbdAssn_unfold L (starArr S0 (G.n + G.m) G.n))
  sep_apply (sbd_list_23_eq L)
  have hD23 := hA.descP
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (sbd_list_23_eq L).symm
  clear hD23
  sep_apply (sbdEdgeAssn_unfold L (starArr S0 (G.n + G.m) G.n))
  sep_apply (sbdAdhAssn_unfold L (starArr S0 (G.n + G.m) G.n))
  sep_apply (sbdArenaAssn_unfold L (starArr S0 (G.n + G.m) G.n))
  -- capacities of `starArr` match `S0`
  have hsaE : G.n + G.m ≤ (starArr S0 (G.n + G.m) G.n).hg.capE := hcE
  have hsaV : G.n ≤ (starArr S0 (G.n + G.m) G.n).hg.capV := hcV
  have hsaI : (starArr S0 (G.n + G.m) G.n).hg.incNext + 2 * (G.n + G.m) ≤
      (starArr S0 (G.n + G.m) G.n).hg.capI := hcI
  have hsaTE : G.n + G.m + 2 ≤ (starArr S0 (G.n + G.m) G.n).capTE := hcTE
  have hsaA : 2 * (G.n + G.m) + 1 ≤ (starArr S0 (G.n + G.m) G.n).capA := hcA
  have hsaW : (starArr S0 (G.n + G.m) G.n).hg.capE +
      (starArr S0 (G.n + G.m) G.n).hg.capI + 3 < 2 ^ w := hw
  sep_step from (G, L, starArr S0 (G.n + G.m) G.n, buf)
  subst hadh
  sep_apply (sbd_list_five_eq L.hdrP (starArr S0 (G.n + G.m) G.n).nodeNext
    (starArr S0 (G.n + G.m) G.n).teNext (starArr S0 (G.n + G.m) G.n).adhNext
    (starArr S0 (G.n + G.m) G.n).vNext (starArr S0 (G.n + G.m) G.n).root)
  have hhd := hA.hdrP
  sep_step; sep_step; sep_step; sep_step
  sep_apply (sbd_list_five_eq L.hdrP (G.n + G.m + 1) (G.n + G.m + 1) (1 + bdSum G (G.n + G.m))
    G.n (starArr S0 (G.n + G.m) G.n).root).symm
  sep_apply (sbdNodeAssn_unfold L (starArr S0 (G.n + G.m) G.n))
  have hlS : 0 < (starArr S0 (G.n + G.m) G.n).nSize.length := by
    simp [starArr, S0, emptySBDState]; wr_omega
  have hnS := hA.nSizeP
  have hbs := bdSum_le G (G.n + G.m)
  sep_step
  rw [show G.n + G.m + (1 + bdSum G (G.n + G.m)) - 1 = G.n + G.m + bdSum G (G.n + G.m) by wr_omega]
  sep_apply (sbdNodeAssn_unfold L (starFin S0 G hg' aH aL aV aN)).symm
  sep_apply (sbdEdgeAssn_unfold L (starFin S0 G hg' aH aL aV aN)).symm
  sep_apply (sbdAdhAssn_unfold L (starFin S0 G hg' aH aL aV aN)).symm
  sep_apply (sbdArenaAssn_unfold L (starFin S0 G hg' aH aL aV aN)).symm
  sep_apply (show Assn.list L.hdrP [G.n + G.m + 1, G.n + G.m + 1, 1 + bdSum G (G.n + G.m), G.n,
      (starArr S0 (G.n + G.m) G.n).root] =
    Assn.list L.hdrP [(starFin S0 G hg' aH aL aV aN).nodeNext,
      (starFin S0 G hg' aH aL aV aN).teNext, (starFin S0 G hg' aH aL aV aN).adhNext,
      (starFin S0 G hg' aH aL aV aN).vNext, (starFin S0 G hg' aH aL aV aN).root] from rfl)
  sep_apply (sbdAssn_unfold L (starFin S0 G hg' aH aL aV aN)).symm
  have hlH : aH.length = capTE := by rw [h_2]; simp [starArr, S0, emptySBDState]
  have hlL : aL.length = capTE := by rw [h_3]; simp [starArr, S0, emptySBDState]
  have hlV : aV.length = capA := by rw [h_4]; simp [starArr, S0, emptySBDState]
  have hlN : aN.length = capA := by rw [h_5]; simp [starArr, S0, emptySBDState]
  have hout : StarHGOut G S0.hg hg' aH aL aV aN (1 + bdSum G (G.n + G.m)) := h_6
  sep_step
  simp only [StarIn.S0, ← hS0]
  sep_entail

end MinorDecomp

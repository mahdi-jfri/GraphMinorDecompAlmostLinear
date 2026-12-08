module

public import MinorDecomp.Lean.TDToSBDStarArr
public import MinorDecomp.Lean.TDToSBDAtt
import MinorDecomp.Lean.HGraphOpsBase
import MinorDecomp.Wram.FastArithHook

/-!
# The adhesions and the arena of the star

In the star that starts the builder of Main Lemma 4.2, the adhesion of the leaf edge of
hyperedge `e` is `bd({e})`, the list `starBdList G e` of at most two vertices. The center's
torso has one arena edge per leaf, with these vertices, and the local vertex `v < |V(G)|` is the
vertex `v`.

* `tdsHasE` marks the vertices that lie on an edge of `G`, in `O(|V(G)| + |E(G)|)` steps.
* `tdsStarHGLoop` adds, for every hyperedge `e`, the arena edge `e` with vertex set `bd({e})`
  and the adhesion list of tree edge `e + 1`, in `O(|V(G)| + |E(G)|)` steps.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## The vertices that lie on an edge -/

/-- Vertex `v` lies on one of the first `j` edges of `G`. -/
@[expose] def OnEdge (G : Graph) (j v : ℕ) : Prop := ∃ p ∈ G.edges.take j, p.1 = v ∨ p.2 = v

instance (G : Graph) (j v : ℕ) : Decidable (OnEdge G j v) := by
  unfold OnEdge; infer_instance

/-- The marks after the first `j` edges: `1` at the vertices on these edges, else `0`. -/
@[expose] def hasEL (G : Graph) (j : ℕ) : List ℕ :=
  (List.range G.n).map fun v => if OnEdge G j v then 1 else 0

private lemma length_hasEL (G : Graph) (j : ℕ) : (hasEL G j).length = G.n := by simp [hasEL]

private lemma getD_hasEL {G : Graph} {j v : ℕ} (hv : v < G.n) :
    (hasEL G j).getD v 0 = if OnEdge G j v then 1 else 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [length_hasEL]; exact hv)]
  simp [hasEL]

private lemma hasEL_zero (G : Graph) : hasEL G 0 = List.replicate G.n 0 := by
  simp [hasEL, OnEdge, List.map_const']

private lemma hasEL_succ {G : Graph} {j : ℕ} (hj : j < G.m) :
    ((hasEL G j).set (G.edges.getD j (0, 0)).1 1).set (G.edges.getD j (0, 0)).2 1 =
      hasEL G (j + 1) := by
  have hmem : G.edges.getD j (0, 0) ∈ G.edges := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  have htake : G.edges.take (j + 1) = G.edges.take j ++ [G.edges.getD j (0, 0)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj, List.getD_eq_getElem _ _ hj]; rfl
  apply List.ext_getElem (by simp [length_hasEL])
  intro x h1 h2
  have hon : OnEdge G (j + 1) x ↔
      OnEdge G j x ∨ (G.edges.getD j (0, 0)).1 = x ∨ (G.edges.getD j (0, 0)).2 = x := by
    unfold OnEdge; rw [htake]; simp [or_and_right, exists_or]
  simp only [List.getElem_set, hasEL, List.getElem_map, List.getElem_range]
  generalize G.edges.getD j (0, 0) = q at hon ⊢
  by_cases ha : q.2 = x <;> by_cases hb : q.1 = x <;>
    by_cases hc : OnEdge G j x <;> simp [ha, hb, hc, hon]

wram_def tdsHasE (fillP : ℕ) (eP, m, n, hP) {
  z := fillP(hP, n, 0)
  for j in 0 .. m {
    u := mem[eP + j + j]
    mem[hP + u] := 1
    v := mem[eP + j + j + 1]
    mem[hP + v] := 1
  }
  return 0
}

/-- `tdsHasE` makes no random choice. -/
theorem tdsHasE_noRand (fillP : ℕ) :
    (tdsHasE fillP).NoRand := by
  wram_no_rand

/-- `tdsHasE` writes at `hP + v` whether vertex `v` lies on an edge of `G`. -/
@[expose] def tdsHasESpec (w : ℕ) : Spec (Graph × List ℕ) where
  pre := fun (G, hs) args => ⨆ (eP : ℕ) (hP : ℕ),
    ⌜args = [eP, G.m, G.n, hP] ∧ G.IsValid ∧ hs.length = G.n ∧ eP + 2 * G.m < 2 ^ w ∧
      hP + G.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list eP (edgeWords G) * Assn.list hP hs
  post := fun (G, _hs) args r => ⨆ (eP : ℕ) (hP : ℕ),
    ⌜args = [eP, G.m, G.n, hP] ∧ r = 0⌝ *
    Assn.list eP (edgeWords G) * Assn.list hP (hasEL G G.m)

theorem tdsHasE_meets {w : ℕ} {p : Program} {f fillP : ℕ}
    (hp : p.procs[f]? = some (tdsHasE fillP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((tdsHasESpec w).withCost fun x _ => 14 * x.1.n + 40 * x.1.m + 40) := by
  sep_enter ⟨G, hs⟩ with hG hlen heP hhP hw1
  have hlenE := length_edgeWords G
  sep_step from (hs, 0)
  rw [hlen, ← hasEL_zero G]
  sep_for (fun j (s : ℕ × ℕ) => ⟨[eP, G.m, G.n, hP, 0, j, s.1, s.2], j ≤ G.m,
    30 * (G.m - j) + 2, [Assn.list eP (edgeWords G), Assn.list hP (hasEL G j)]⟩) with s
  · obtain ⟨h1, h2⟩ := edgeWords_getD (G := G) (j := j) (by wr_omega)
    have hl1 : j + j < (edgeWords G).length := by wr_omega
    have hl2 : j + j + 1 < (edgeWords G).length := by wr_omega
    have hmem : G.edges.getD j (0, 0) ∈ G.edges := by
      rw [List.getD_eq_getElem _ _ (by unfold Graph.m at hhi; wr_omega)]
      exact List.getElem_mem _
    have hu := (hG _ hmem).1
    have hv := (hG _ hmem).2
    have hg1 : (edgeWords G)[j + j]'hl1 = (G.edges.getD j (0, 0)).1 := by
      rw [← h1, List.getD_eq_getElem _ _ hl1]
    have hg2 : (edgeWords G)[j + j + 1]'hl2 = (G.edges.getD j (0, 0)).2 := by
      rw [← h2, List.getD_eq_getElem _ _ hl2]
    have hlh := length_hasEL G j
    have hlh' : ((hasEL G j).set (G.edges.getD j (0, 0)).1 1).length = G.n := by
      rw [List.length_set, hlh]
    rw [← hasEL_succ (by wr_omega)]
    sep_run
  · sep_run

/-! ## The arena edges and the adhesion lists -/

/-- The number of words of the adhesions of the first `e` leaves. -/
@[expose] def bdSum (G : Graph) (e : ℕ) : ℕ := ∑ e' ∈ Finset.range e, (starBdList G e').length

lemma bdSum_le (G : Graph) (e : ℕ) : bdSum G e ≤ 2 * e := by
  unfold bdSum
  induction e with
  | zero => simp
  | succ e ih => rw [Finset.sum_range_succ]; have := starBdList_length_le G e; wr_omega

/-- The length that `tdsStarHGLoop` uses for hyperedge `e`. -/
@[expose] def starLen (G : Graph) (e : ℕ) : ℕ :=
  if e < G.n then (if OnEdge G G.m e then 1 else 0) else 2

private lemma onEdge_m_iff {G : Graph} {v : ℕ} : OnEdge G G.m v ↔ ∃ p ∈ G.edges, p.1 = v ∨ p.2 = v := by
  unfold OnEdge Graph.m; rw [List.take_length]

private lemma take_attWords (G : Graph) (e : ℕ) : (attWords G e).take (starLen G e) = starBdList G e := by
  unfold attWords starLen starBdList
  by_cases he : e < G.n
  · simp only [he, ↓reduceIte]
    by_cases h : ∃ p ∈ G.edges, p.1 = e ∨ p.2 = e
    · simp only [onEdge_m_iff, h, ↓reduceIte]; rfl
    · simp only [onEdge_m_iff, h, ↓reduceIte]; rfl
  · simp only [he, ↓reduceIte]; rfl

private lemma starLen_eq (G : Graph) (e : ℕ) : starLen G e = (starBdList G e).length := by
  rw [← take_attWords, List.length_take, length_attWords]
  unfold starLen; split_ifs <;> wr_omega

/-- What `tdsStarHGLoop` leaves: the arena of the center and the adhesion lists. -/
structure StarHGOut (G : Graph) (hg hg' : HGState) (aH aL aV aN : List ℕ) (cap : ℕ) : Prop where
  valid : hg'.Valid
  capV : hg'.capV = hg.capV
  capE : hg'.capE = hg.capE
  capI : hg'.capI = hg.capI
  edgeNext : hg'.edgeNext = G.n + G.m
  incNext : hg'.incNext = hg.incNext + bdSum G (G.n + G.m)
  totalInc : hg'.totalInc = bdSum G (G.n + G.m)
  numEdges : hg'.numEdges = G.n + G.m
  edges : hg'.toHGraph.edges = Finset.range (G.n + G.m)
  inc : ∀ e < G.n + G.m, hg'.toHGraph.inc e = (starBdList G e).toFinset
  adh : ∀ e < G.n + G.m, ∃ slots, ValidSLL (aH.getD (e + 1) 0) aN cap slots ∧
    slots.map (fun s => aV.getD s 0) = (starBdList G e).reverse
  adhLen : ∀ e < G.n + G.m, aL.getD (e + 1) 0 = (starBdList G e).length

/-- The vertices of hyperedge `e` and the length of its adhesion. -/
wram_def tdsWrite2L (eP, n, e, wP, hasP) {
  r := 2
  if e < n {
    mem[wP] := e
    mem[wP + 1] := e
    r := mem[hasP + e]
  } else {
    j := e - n
    x := mem[eP + j + j]
    mem[wP] := x
    y := mem[eP + j + j + 1]
    mem[wP + 1] := y
  }
  return r
}

/-- `tdsWrite2L` makes no random choice. -/
theorem tdsWrite2L_noRand : tdsWrite2L.NoRand := by
  wram_no_rand

/-- `tdsWrite2L` writes `attWords G e` into the buffer at `wP` and returns `starLen G e`. -/
@[expose] def tdsWrite2LSpec (w : ℕ) : Spec (Graph × ℕ × List ℕ) where
  pre := fun (G, e, buf) args => ⨆ (eP : ℕ) (wP : ℕ) (hasP : ℕ),
    ⌜args = [eP, G.n, e, wP, hasP] ∧ e < G.n + G.m ∧ buf.length = 2 ∧
      eP + 2 * G.m < 2 ^ w ∧ wP + 2 < 2 ^ w ∧ hasP + G.n < 2 ^ w ∧ G.n + G.m < 2 ^ w⌝ *
    Assn.list eP (edgeWords G) * Assn.list wP buf * Assn.list hasP (hasEL G G.m)
  post := fun (G, e, _buf) args r => ⨆ (eP : ℕ) (wP : ℕ) (hasP : ℕ),
    ⌜args = [eP, G.n, e, wP, hasP] ∧ r = starLen G e⌝ *
    Assn.list eP (edgeWords G) * Assn.list wP (attWords G e) * Assn.list hasP (hasEL G G.m)

theorem tdsWrite2L_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some tdsWrite2L) :
    Meets w p f ((tdsWrite2LSpec w).withCost fun _ _ => 60) := by
  sep_enter ⟨G, e, buf⟩ with he hbuf heP hwP hhP hN
  obtain ⟨b0, b1, rfl⟩ : ∃ b0 b1, buf = [b0, b1] := by
    match buf, hbuf with
    | [b0, b1], _ => exact ⟨b0, b1, rfl⟩
  have hlenE := length_edgeWords G
  have hlenH := length_hasEL G G.m
  sep_step
  sep_step
  · have hen : e < G.n := hcond
    have hh : (hasEL G G.m)[e]'(by wr_omega) = starLen G e := by
      rw [← List.getD_eq_getElem _ 0, getD_hasEL hen]; simp [starLen, hen]
    sep_run
    simp [attWords, hen]
  · have hen : ¬ e < G.n := Nat.not_lt.mpr hcond
    have hj : e - G.n < G.m := by wr_omega
    obtain ⟨h1, h2⟩ := edgeWords_getD hj
    have hl1 : e - G.n + (e - G.n) < (edgeWords G).length := by wr_omega
    have hl2 : e - G.n + (e - G.n) + 1 < (edgeWords G).length := by wr_omega
    have hg1 : (edgeWords G)[e - G.n + (e - G.n)]'hl1 = (G.edges.getD (e - G.n) (0, 0)).1 := by
      rw [← h1, List.getD_eq_getElem _ _ hl1]
    have hg2 : (edgeWords G)[e - G.n + (e - G.n) + 1]'hl2 = (G.edges.getD (e - G.n) (0, 0)).2 := by
      rw [← h2, List.getD_eq_getElem _ _ hl2]
    have hW : attWords G e = [(G.edges[e - G.n]?.getD (0, 0)).1, (G.edges[e - G.n]?.getD (0, 0)).2] := by
      simp [attWords, hen, List.getD_eq_getElem?_getD]
    have hL : starLen G e = 2 := by simp [starLen, hen]
    sep_run

wram_def tdsStarHGLoop (writeP addEdgeP addIncListP addAdhP : ℕ)
    (hgDescP, ahP, alP, avP, anP, eP, n, nn, hasP, wP) {
  adh := 1
  e := 0
  len := 0
  z := 0
  while e < nn {
    len := writeP(eP, n, e, wP, hasP)
    z := addEdgeP(hgDescP)
    z := addIncListP(hgDescP, e, wP, len)
    adh := addAdhP(ahP, alP, avP, anP, adh, e + 1, wP, len)
    e := e + 1
  }
  return adh
}

/-- `tdsStarHGLoop` makes no random choice. -/
theorem tdsStarHGLoop_noRand (writeP addEdgeP addIncListP addAdhP : ℕ) :
    (tdsStarHGLoop writeP addEdgeP addIncListP addAdhP).NoRand := by
  wram_no_rand

/-- `tdsStarHGLoop` adds the arena edge `e` with vertex set `bd({e})` and the adhesion list of
tree edge `e + 1`, for every hyperedge `e`. -/
@[expose] def tdsStarHGLoopSpec (w : ℕ) : Spec (Graph × SBDLayout × SBDState × List ℕ) where
  pre := fun (G, L, S, buf) args => ⨆ (eP : ℕ) (hasP : ℕ) (wP : ℕ),
    ⌜args = [L.hgL.descP, L.teAdhHeadP, L.teAdhLenP, L.aVertP, L.aNextP, eP, G.n, G.n + G.m,
        hasP, wP] ∧ G.IsSimple ∧ S.StructValid ∧ L.AddrsOk S w ∧
      S.hg.edgeNext = 0 ∧ S.hg.toHGraph.edges = ∅ ∧ S.hg.numEdges = 0 ∧ S.hg.totalInc = 0 ∧
      G.n + G.m ≤ S.hg.capE ∧ G.n ≤ S.hg.capV ∧ S.hg.incNext + 2 * (G.n + G.m) ≤ S.hg.capI ∧
      G.n + G.m + 2 ≤ S.capTE ∧ 2 * (G.n + G.m) + 1 ≤ S.capA ∧ buf.length = 2 ∧
      eP + 2 * G.m < 2 ^ w ∧ hasP + G.n < 2 ^ w ∧ wP + 2 < 2 ^ w ∧
      S.hg.capE + S.hg.capI + 3 < 2 ^ w⌝ *
    hgAssn L.hgL S.hg * Assn.list L.teAdhHeadP S.teAdhHead * Assn.list L.teAdhLenP S.teAdhLen *
    Assn.list L.aVertP S.aVert * Assn.list L.aNextP S.aNext * Assn.list eP (edgeWords G) *
    Assn.list hasP (hasEL G G.m) * Assn.list wP buf
  post := fun (G, L, S, _buf) args r => ⨆ (eP : ℕ) (hasP : ℕ) (wP : ℕ) (hg' : HGState)
      (aH : List ℕ) (aL : List ℕ) (aV : List ℕ) (aN : List ℕ) (buf' : List ℕ),
    ⌜args = [L.hgL.descP, L.teAdhHeadP, L.teAdhLenP, L.aVertP, L.aNextP, eP, G.n, G.n + G.m,
        hasP, wP] ∧ r = 1 + bdSum G (G.n + G.m) ∧
      aH.length = S.teAdhHead.length ∧ aL.length = S.teAdhLen.length ∧
      aV.length = S.aVert.length ∧ aN.length = S.aNext.length ∧
      StarHGOut G S.hg hg' aH aL aV aN r⌝ *
    hgAssn L.hgL hg' * Assn.list L.teAdhHeadP aH * Assn.list L.teAdhLenP aL *
    Assn.list L.aVertP aV * Assn.list L.aNextP aN * Assn.list eP (edgeWords G) *
    Assn.list hasP (hasEL G G.m) * Assn.list wP buf'

/-- Loop state of `tdsStarHGLoop`. -/
structure StarHGState where
  adh : ℕ
  e : ℕ
  len : ℕ
  z : ℕ
  hg : HGState
  aH : List ℕ
  aL : List ℕ
  aV : List ℕ
  aN : List ℕ
  buf : List ℕ

/-- Invariant of `tdsStarHGLoop` after `q.e` hyperedges. -/
structure StarHGInv (G : Graph) (S : SBDState) (q : StarHGState) : Prop where
  e_le : q.e ≤ G.n + G.m
  adh_eq : q.adh = 1 + bdSum G q.e
  valid : q.hg.Valid
  capV : q.hg.capV = S.hg.capV
  capE : q.hg.capE = S.hg.capE
  capI : q.hg.capI = S.hg.capI
  edgeNext : q.hg.edgeNext = q.e
  numEdges : q.hg.numEdges = q.e
  incNext : q.hg.incNext = S.hg.incNext + bdSum G q.e
  totalInc : q.hg.totalInc = bdSum G q.e
  edges : q.hg.toHGraph.edges = Finset.range q.e
  inc : ∀ e < q.e, q.hg.toHGraph.inc e = (starBdList G e).toFinset
  lenH : q.aH.length = S.teAdhHead.length
  lenL : q.aL.length = S.teAdhLen.length
  lenV : q.aV.length = S.aVert.length
  lenN : q.aN.length = S.aNext.length
  adh : ∀ e < q.e, ∃ slots, ValidSLL (q.aH.getD (e + 1) 0) q.aN q.adh slots ∧
    slots.map (fun s => q.aV.getD s 0) = (starBdList G e).reverse
  adhLen : ∀ e < q.e, q.aL.getD (e + 1) 0 = (starBdList G e).length
  lenB : q.buf.length = 2

private lemma bdSum_succ (G : Graph) (e : ℕ) : bdSum G (e + 1) = bdSum G e + starLen G e := by
  unfold bdSum; rw [Finset.sum_range_succ, starLen_eq]

/-- One step of the invariant, from the posts of the three calls. -/
private lemma starHGInv_step {G : Graph} {S : SBDState} {q : StarHGState} (hI : StarHGInv G S q)
    (he : q.e < G.n + G.m) (hlH : G.n + G.m + 1 < S.teAdhHead.length)
    (hlL : G.n + G.m + 1 < S.teAdhLen.length) {hg' : HGState} (hv' : hg'.Valid) (hcV : hg'.capV = q.hg.capV)
    (hcE : hg'.capE = q.hg.capE) (hcI : hg'.capI = q.hg.capI)
    (heN : hg'.edgeNext = q.hg.edgeNext + 1)
    (hiN : hg'.incNext = q.hg.incNext + starLen G q.e)
    (htI : hg'.totalInc = q.hg.totalInc + starLen G q.e)
    (hedges : hg'.toHGraph.edges = insert q.e q.hg.toHGraph.edges)
    (hinc_e : hg'.toHGraph.inc q.e = (starBdList G q.e).toFinset)
    (hinc_o : ∀ e' ≠ q.e, hg'.toHGraph.inc e' = q.hg.toHGraph.inc e')
    {aV' aN' slots : List ℕ} (hlV : aV'.length = q.aV.length) (hlN : aN'.length = q.aN.length)
    (hsll : ValidSLL (slots.headD 0) aN' (q.adh + starLen G q.e) slots)
    (hmap : slots.map (fun s => aV'.getD s 0) = (starBdList G q.e).reverse)
    (hold : ∀ s < q.adh, aV'.getD s 0 = q.aV.getD s 0 ∧ aN'.getD s 0 = q.aN.getD s 0)
    {z : ℕ} {buf' : List ℕ} (hlb : buf'.length = 2) :
    StarHGInv G S ⟨q.adh + starLen G q.e, q.e + 1, starLen G q.e, z, hg',
      q.aH.set (q.e + 1) (slots.headD 0), q.aL.set (q.e + 1) (starLen G q.e), aV', aN', buf'⟩ := by
  have hle := hI.e_le
  have hlH' := hI.lenH
  have hlL' := hI.lenL
  refine ⟨?e_le, ?adh_eq, hv', hcV.trans hI.capV, hcE.trans hI.capE, hcI.trans hI.capI,
    ?edgeNext, ?numEdges, ?incNext, ?totalInc, ?edges, ?inc, ?lenH, ?lenL,
    hlV.trans hI.lenV, hlN.trans hI.lenN, ?adh, ?adhLen, hlb⟩
  case e_le => show q.e + 1 ≤ _; wr_omega
  case adh_eq => show q.adh + starLen G q.e = 1 + bdSum G (q.e + 1); rw [hI.adh_eq, bdSum_succ]; wr_omega
  case edgeNext => show hg'.edgeNext = q.e + 1; rw [heN, hI.edgeNext]
  case numEdges =>
    show hg'.numEdges = q.e + 1
    rw [hv'.numEdges_eq, hedges, hI.edges, ← Finset.range_add_one, Finset.card_range]
  case incNext =>
    show hg'.incNext = S.hg.incNext + bdSum G (q.e + 1); rw [hiN, hI.incNext, bdSum_succ]; wr_omega
  case totalInc => show hg'.totalInc = bdSum G (q.e + 1); rw [htI, hI.totalInc, bdSum_succ]
  case edges =>
    show hg'.toHGraph.edges = Finset.range (q.e + 1); rw [hedges, hI.edges, Finset.range_add_one]
  case inc =>
    intro e' he'
    change e' < q.e + 1 at he'
    by_cases h : e' = q.e
    · subst h; exact hinc_e
    · rw [hinc_o e' h]; exact hI.inc e' (by wr_omega)
  case lenH => show (q.aH.set _ _).length = _; rw [List.length_set]; exact hI.lenH
  case lenL => show (q.aL.set _ _).length = _; rw [List.length_set]; exact hI.lenL
  case adh =>
    intro e' he'
    change e' < q.e + 1 at he'
    show ∃ slots', ValidSLL ((q.aH.set (q.e + 1) (slots.headD 0)).getD (e' + 1) 0) aN'
      (q.adh + starLen G q.e) slots' ∧ slots'.map (fun s => aV'.getD s 0) = (starBdList G e').reverse
    by_cases h : e' = q.e
    · subst h
      refine ⟨slots, ?_, hmap⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hI.lenH]; wr_omega),
        Option.getD_some]
      exact hsll
    · obtain ⟨sl, hs1, hs2⟩ := hI.adh e' (by wr_omega)
      have hlt : ∀ s ∈ sl, s < q.adh := fun s hs => (hs1.bounds s hs).2
      refine ⟨sl, ?_, ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by wr_omega),
          ← List.getD_eq_getElem?_getD]
        exact (hs1.congr_nxt fun s hs => (hold s (hlt s hs)).2).mono_cap (by wr_omega)
      · rw [← hs2]
        exact List.map_congr_left fun s hs => (hold s (hlt s hs)).1
  case adhLen =>
    intro e' he'
    change e' < q.e + 1 at he'
    show (q.aL.set (q.e + 1) (starLen G q.e)).getD (e' + 1) 0 = _
    by_cases h : e' = q.e
    · subst h
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hI.lenL]; wr_omega), Option.getD_some,
        starLen_eq]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by wr_omega),
        ← List.getD_eq_getElem?_getD]
      exact hI.adhLen e' (by wr_omega)

theorem tdsStarHGLoop_meets {w : ℕ} {p : Program} {f writeP addEdgeP addIncListP addAdhP : ℕ}
    (hp : p.procs[f]? = some (tdsStarHGLoop writeP addEdgeP addIncListP addAdhP))
    (hwrite : Meets w p writeP ((tdsWrite2LSpec w).withCost fun _ _ => 60))
    (haddE : Meets w p addEdgeP ((hgAddEdgeSpec w).withCost fun _ _ => 80))
    (haddI : Meets w p addIncListP ((hgAddIncListSpec w).withCost fun x _ => 240 * x.2.2.2.2 + 50))
    (haddA : Meets w p addAdhP ((sbdAddAdhListSpec w).withCost fun x _ =>
      50 * x.2.2.2.2.2.2.2 + 50)) :
    Meets w p f ((tdsStarHGLoopSpec w).withCost fun x _ => 1000 * (x.1.n + x.1.m) + 30) := by
  sep_enter ⟨G, L, S, buf⟩ with hGs hSV hA heN0 hed0 hnum0 htot0 hcE hcV hcI hcTE hcA hbuf
    heP hhasP hwP hw
  sep_step; sep_step; sep_step; sep_step
  sep_while (fun (q : StarHGState) =>
    (⟨[L.hgL.descP, L.teAdhHeadP, L.teAdhLenP, L.aVertP, L.aNextP, eP, G.n, G.n + G.m, hasP, wP,
        q.adh, q.e, q.len, q.z],
      StarHGInv G S q,
      1000 * (G.n + G.m - q.e) + 10,
      [hgAssn L.hgL q.hg, Assn.list L.teAdhHeadP q.aH, Assn.list L.teAdhLenP q.aL,
        Assn.list L.aVertP q.aV, Assn.list L.aNextP q.aN, Assn.list eP (edgeWords G),
        Assn.list hasP (hasEL G G.m), Assn.list wP q.buf]⟩ : SInv))
    (fun q => G.n + G.m - q.e)
    from ⟨1, 0, 0, 0, S.hg, S.teAdhHead, S.teAdhLen, S.aVert, S.aNext, buf⟩
    with ⟨qadh, qe, qlen, qz, qhg, qaH, qaL, qaV, qaN, qbuf⟩
  · have hlt : qe < G.n + G.m := hcond
    have hI : StarHGInv G S ⟨qadh, qe, qlen, qz, qhg, qaH, qaL, qaV, qaN, qbuf⟩ := hinv
    have hlb : qbuf.length = 2 := hI.lenB
    have hV : qhg.Valid := hI.valid
    have hqcV : qhg.capV = S.hg.capV := hI.capV
    have hqcE : qhg.capE = S.hg.capE := hI.capE
    have hqcI : qhg.capI = S.hg.capI := hI.capI
    have hqeN : qhg.edgeNext = qe := hI.edgeNext
    have hqnE : qhg.numEdges = qe := hI.numEdges
    have hqiN : qhg.incNext = S.hg.incNext + bdSum G qe := hI.incNext
    have hqtI : qhg.totalInc = bdSum G qe := hI.totalInc
    have hqed : qhg.toHGraph.edges = Finset.range qe := hI.edges
    have hqadh : qadh = 1 + bdSum G qe := hI.adh_eq
    have hqlH : qaH.length = S.teAdhHead.length := hI.lenH
    have hqlL : qaL.length = S.teAdhLen.length := hI.lenL
    have hqlV : qaV.length = S.aVert.length := hI.lenV
    have hqlN : qaN.length = S.aNext.length := hI.lenN
    have hbs := bdSum_le G (qe + 1)
    have hbs' := bdSum_succ G qe
    have hsl : starLen G qe ≤ 2 := by rw [starLen_eq]; exact starBdList_length_le G qe
    have lH := hSV.len_teAdhHead; have lL := hSV.len_teAdhLen
    have lV := hSV.len_aVert; have lN := hSV.len_aNext
    sep_step from (G, qe, qbuf)
    have a1 := hA.hgDescP; have a2 := hA.hgHdrP; have a3 := hA.hgEActiveP
    have a4 := hA.hgESizeP; have a5 := hA.hgEIncHeadP
    sep_step from (L.hgL, qhg)
    clear a3 a4 a5
    have hAV := h_1; have hAE := h_2; have hAI := h_3; have hAO := h_4
    clear h_1 h_2 h_3 h_4
    rw [hqeN] at hAE hAI hAO
    have hecV : qhg.addEdge.capV = S.hg.capV := hqcV
    have hecE : qhg.addEdge.capE = S.hg.capE := hqcE
    have hecI : qhg.addEdge.capI = S.hg.capI := hqcI
    have heiN : qhg.addEdge.incNext = S.hg.incNext + bdSum G qe := hqiN
    have hetI : qhg.addEdge.totalInc = bdSum G qe := hqtI
    have hemem : qe ∈ qhg.addEdge.toHGraph.edges := by rw [hAE]; exact Finset.mem_insert_self _ _
    have htk := take_attWords G qe
    have hnd : ((attWords G qe).take (starLen G qe)).Nodup := by rw [htk]; exact starBdList_nodup hGs hlt
    have hvlt : ∀ v ∈ (attWords G qe).take (starLen G qe), v < qhg.addEdge.capV := fun v hv => by
      rw [htk] at hv; have := starBdList_lt hGs.1 hlt v hv; wr_omega
    have hdeg : ∀ v < qhg.addEdge.capV, qhg.addEdge.vDeg.getD v 0 + 1 < 2 ^ w := fun v hv => by
      rw [hAV.vDeg_eq_card_incEdges hv]
      have h1 : (qhg.addEdge.toHGraph.incEdges v).card ≤ qhg.addEdge.toHGraph.edges.card :=
        Finset.card_filter_le _ _
      have h2 : qhg.addEdge.toHGraph.edges.card = qe + 1 := by
        rw [hAE, hqed, ← Finset.range_add_one, Finset.card_range]
      wr_omega
    have hlw := length_attWords G qe
    have b1 := hA.hgVDegP; have b2 := hA.hgVIncHeadP; have b3 := hA.hgESizeP
    have b4 := hA.hgEIncHeadP; have b5 := hA.hgIncVP; have b6 := hA.hgIncEP
    have b7 := hA.hgViPrevP; have b8 := hA.hgViNextP; have b9 := hA.hgEiNextP
    sep_step from (L.hgL, qhg.addEdge, qe, attWords G qe, starLen G qe)
    clear b1 b2 b3 b4 b5 b6 b7 b8 b9 a1 a2
    have hIV := h_1; have hIcV := h_2; have hIcE := h_3; have hIcI := h_4; have hIeN := h_5
    have hIiN := h_6; have hItI := h_7; have hIed := h_8; have hIinc := h_9; have hIo := h_10
    clear h_1 h_2 h_3 h_4 h_5 h_6 h_7 h_8 h_9 h_10
    rw [htk] at hIinc
    have c1 := hA.teAdhHeadP; have c2 := hA.teAdhLenP; have c3 := hA.aVertP; have c4 := hA.aNextP
    sep_step from (qaH, qaL, qaV, qaN, qadh, qe + 1, attWords G qe, starLen G qe)
    clear c1 c2 c3 c4
    subst hadh
    rw [htk] at h_6
    have hlH1 : G.n + G.m + 1 < S.teAdhHead.length := by wr_omega
    have hlL1 : G.n + G.m + 1 < S.teAdhLen.length := by wr_omega
    have hed' : S'.toHGraph.edges = insert qe qhg.toHGraph.edges := hIed.trans hAE
    have hio' : ∀ e' ≠ qe, S'.toHGraph.inc e' = qhg.toHGraph.inc e' :=
      fun e' he' => (hIo e' he').trans (hAO e' he')
    have hstep : StarHGInv G S ⟨qadh + starLen G qe, qe + 1, starLen G qe, 0, S',
        qaH.set (qe + 1) (slots.headD 0), qaL.set (qe + 1) (starLen G qe), aVert', aNext',
        attWords G qe⟩ :=
      starHGInv_step (q := ⟨qadh, qe, qlen, qz, qhg, qaH, qaL, qaV, qaN, qbuf⟩) (hg' := S')
        hI hlt hlH1 hlL1 hIV hIcV hIcE hIcI hIeN hIiN hItI hed' hIinc hio' h_1 h_2 h_3 h_6 h_7
        (length_attWords G qe)
    clear hinv hI h_1 h_2 h_3 h_4 h_5 h_6 h_7 hIV hIcV hIcE hIcI hIeN hIiN hItI hed' hIinc hio' hIo
      hAV hAE hAI hAO hIed hdeg hvlt hnd
    refine SE.assign (v := qe + 1) (n := 4) (c' := _)
      (EvalsTo.add (EvalsTo.reg_eq rfl) (EvalsTo.const (by wr_omega)) (by wr_omega))
      (by simp) rfl rfl rfl ?_
    simp only [List.prod_cons, List.prod_nil, mul_one]
    sep_exists ⟨qadh + starLen G qe, qe + 1, starLen G qe, 0, S',
      qaH.set (qe + 1) (slots.headD 0), qaL.set (qe + 1) (starLen G qe), aVert', aNext',
      attWords G qe⟩
  · have hI : StarHGInv G S ⟨qadh, qe, qlen, qz, qhg, qaH, qaL, qaV, qaN, qbuf⟩ := hinv
    have hqe : qe = G.n + G.m := by
      have h1 : qe ≤ G.n + G.m := hI.e_le; have h2 : G.n + G.m ≤ qe := hcond; wr_omega
    have hadh : qadh = 1 + bdSum G (G.n + G.m) := hqe ▸ hI.adh_eq
    have hout : StarHGOut G S.hg qhg qaH qaL qaV qaN qadh :=
      ⟨hI.valid, hI.capV, hI.capE, hI.capI, hqe ▸ hI.edgeNext, hqe ▸ hI.incNext,
        hqe ▸ hI.totalInc, hqe ▸ hI.numEdges, hqe ▸ hI.edges, fun e he => hI.inc e (hqe ▸ he),
        fun e he => hI.adh e (hqe ▸ he), fun e he => hI.adhLen e (hqe ▸ he)⟩
    have h1 : qaH.length = S.teAdhHead.length := hI.lenH
    have h2 : qaL.length = S.teAdhLen.length := hI.lenL
    have h3 : qaV.length = S.aVert.length := hI.lenV
    have h4 : qaN.length = S.aNext.length := hI.lenN
    clear hinv hI
    sep_run
  · exact ⟨Nat.zero_le _, by simp [bdSum], hSV.hg_valid, rfl, rfl, rfl, heN0, hnum0,
      by simp [bdSum], by simp [bdSum, htot0], by simp [hed0],
      fun e he => (Nat.not_lt_zero e he).elim, rfl, rfl, rfl, rfl,
      fun e he => (Nat.not_lt_zero e he).elim, fun e he => (Nat.not_lt_zero e he).elim, hbuf⟩

end MinorDecomp

module

public import MinorDecomp.Mso.WramColor
import MinorDecomp.Wram.FastArithHook

/-!
# Pure functional construction and correctness of the binary tree encoding

Continuing from `WramColor.lean` (which produces a `ColorState` with vertex births, `(k + 1)`-colors,
bag labels, and `.vert` attachment chains), this file defines the pure functional folds for:

1. **Edge attachment (`attachEdgesFold`)**: assigns each edge `e` to its deeper endpoint's birth bag
   `owner e` and prepends a `.edge` node to `tLeft[owner e]`.
2. **Children combs (`buildCombsFold`)**: links each non-root bag `t` into `tRight[parent t]`,
   creating `.glue` nodes whenever a bag has more than one child.
3. **Sentinel normalization (`fixSentinelList`)**: replaces `maxNodes` by `nT`.
4. **Binary-tree topological ordering (`emitTreeEdgesList`, `IsTopOrder`)**: shows that BFS from
   node `0` on the directed edges `(u, tLeft[u])`, `(u, tRight[u])` computes node depths
   `(AT.pos u).length`, so bucket-sorting by depth yields a parent-before-child ordering of `Fin nT`.

The main theorem `buildTreePure_spec` builds `B : BagEncoding L D lv le k` and
`AT : IsArrayTreeOf (treeAlphabetSize k lv le) nT ... B.tree` whose `.vert` and `.edge` array
indices map via `AT.pos` to `B.vertPos` and `B.edgePos`.
-/

@[expose] public section

open WordRAM WordRAM.Std

namespace MinorDecomp.Mso

/-! ## Helpers -/

private theorem getD_set_self' (xs : List ℕ) {i : ℕ} (hi : i < xs.length) (v d : ℕ) :
    (xs.set i v).getD i d = v := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_set_self]

private theorem getD_set_ne' (xs : List ℕ) {i j : ℕ} (hne : i ≠ j) (v d : ℕ) :
    (xs.set i v).getD j d = xs.getD j d := by
  by_cases hj : j < xs.length
  · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getD_eq_getElem _ _ hj,
      List.getElem_set_ne hne]
  · rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]

private theorem getD_replicate' {n i : ℕ} (hi : i < n) (a d : ℕ) :
    (List.replicate n a).getD i d = a := by
  rw [List.getD_eq_getElem _ _ (by simp [hi])]; simp

private theorem validPos_subtreeAt {α : Type*} (t : BTree α) (p q : Pos) :
    (t.subtreeAt p).ValidPos q ↔ t.ValidPos (p ++ q) := by
  simp [BTree.ValidPos, BTree.labelAt?_subtreeAt]

/-! ## Pure edge attachment (`attachEdgesFold`) -/

/-- State threaded through edge attachment. -/
structure EdgeAttachState where
  tLabel : List ℕ
  tLeft : List ℕ
  edgeNode : List ℕ
  nxt : ℕ

/-- One step of `attachEdges`: attach edge `e` (endpoints `u, v`, edge label `el`) to its owner bag. -/
def attachEdgesStep (kPlus1 le baseEdge : ℕ) (birth depth col : List ℕ)
    (st : EdgeAttachState) (e u v el : ℕ) : EdgeAttachState :=
  let bu := birth.getD u 0
  let bv := birth.getD v 0
  let du := depth.getD bu 0
  let dv := depth.getD bv 0
  let own := if du < dv then bv else bu
  let cu := col.getD u 0
  let cv := col.getD v 0
  let code := baseEdge + (cu * kPlus1 + cv) * le + el
  let oldL := st.tLeft.getD own 0
  { tLabel := st.tLabel.set st.nxt code
    tLeft := (st.tLeft.set st.nxt oldL).set own st.nxt
    edgeNode := st.edgeNode.set e st.nxt
    nxt := st.nxt + 1 }

/-- Pure functional execution of `attachEdges` over edges `0 .. count - 1`. -/
def attachEdgesFold (kPlus1 le baseEdge : ℕ) (edges : List (ℕ × ℕ)) (eLabel birth depth col : List ℕ)
    (st : EdgeAttachState) : ℕ → EdgeAttachState
  | 0 => st
  | i + 1 =>
    let prev := attachEdgesFold kPlus1 le baseEdge edges eLabel birth depth col st i
    let e := edges.getD i (0, 0)
    attachEdgesStep kPlus1 le baseEdge birth depth col prev i e.1 e.2 (eLabel.getD i 0)

theorem attachEdgesFold_lengths (kPlus1 le baseEdge : ℕ) (edges : List (ℕ × ℕ))
    (eLabel birth depth col : List ℕ) (st : EdgeAttachState) (i : ℕ) :
    let res := attachEdgesFold kPlus1 le baseEdge edges eLabel birth depth col st i
    res.tLabel.length = st.tLabel.length ∧
    res.tLeft.length = st.tLeft.length ∧
    res.edgeNode.length = st.edgeNode.length ∧
    res.nxt = st.nxt + i := by
  induction i with
  | zero => dsimp only [attachEdgesFold]; exact ⟨rfl, rfl, rfl, by wr_omega⟩
  | succ i ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    dsimp only [attachEdgesFold, attachEdgesStep]
    refine ⟨by simp [h1], by simp [h2], by simp [h3], by wr_omega⟩

/-- Owner bag index computed for edge `e` by `attachEdges`. -/
def edgeOwnerNat (birth depth : List ℕ) (e : ℕ × ℕ) : ℕ :=
  let bu := birth.getD e.1 0
  let bv := birth.getD e.2 0
  if depth.getD bu 0 < depth.getD bv 0 then bv else bu

/-- Invariant after attaching the first `i` edges (`0 ≤ i ≤ L.graph.m`). -/
structure EdgeAttachInv (L : LabelledGraph) (D : TreeDecomp) (lv le k maxNodes : ℕ)
    (birth depth col : List ℕ) (st0 : EdgeAttachState) (i : ℕ) (st : EdgeAttachState) : Prop where
  len_tLabel : st.tLabel.length = maxNodes
  len_tLeft : st.tLeft.length = maxNodes
  len_edgeNode : st.edgeNode.length = L.graph.m
  nxt_eq : st.nxt = st0.nxt + i
  tLabel_old : ∀ u < st0.nxt, st.tLabel.getD u 0 = st0.tLabel.getD u 0
  tLeft_vert : ∀ u, D.k ≤ u → u < st0.nxt → st.tLeft.getD u 0 = st0.tLeft.getD u 0
  edgeNode_eq : ∀ e : Fin L.graph.m, e.1 < i → st.edgeNode.getD e.1 0 = st0.nxt + e.1
  edgeLabel : ∀ (e : Fin L.graph.m) (hei : e.1 < i)
    (heL : e.1 < L.eLabel.length) (hle : L.eLabel[e.1]'heL < le)
    (hcu : col.getD (L.graph.edge e).1 0 < k + 1)
    (hcv : col.getD (L.graph.edge e).2 0 < k + 1),
    st.tLabel.getD (st0.nxt + e.1) 0 =
      (codeEdge (k := k) (lv := lv) (le := le)
        ⟨col.getD (L.graph.edge e).1 0, hcu⟩
        ⟨col.getD (L.graph.edge e).2 0, hcv⟩
        ⟨L.eLabel[e.1]'heL, hle⟩).1
  attachChains : ∀ t : Fin D.k, ∃ es : List (Fin L.graph.m),
    es.Nodup ∧
    (∀ e : Fin L.graph.m, e ∈ es ↔ e.1 < i ∧ edgeOwnerNat birth depth (L.graph.edge e) = t.1) ∧
    (∀ vs : List ℕ, (∀ u ∈ vs, D.k ≤ u ∧ u < st0.nxt) →
      IsLeftChain st0.tLeft maxNodes (st0.tLeft.getD t.1 0) vs →
      IsLeftChain st.tLeft maxNodes (st.tLeft.getD t.1 0) ((es.map fun e => st0.nxt + e.1) ++ vs))

theorem attachEdgesFold_inv {L : LabelledGraph} {D : TreeDecomp} {lv le k maxNodes : ℕ}
    {birth depth col : List ℕ} {st0 : EdgeAttachState}
    (hL : L.IsValid lv le)
    (hmax : st0.nxt + L.graph.m ≤ maxNodes)
    (hnxt_ge : D.k ≤ st0.nxt)
    (hlen_tl : st0.tLabel.length = maxNodes)
    (hlen_l : st0.tLeft.length = maxNodes)
    (hlen_en : st0.edgeNode.length = L.graph.m)
    (hbirth_lt : ∀ v < L.graph.n, birth.getD v 0 < D.k)
    (i : ℕ) (hi : i ≤ L.graph.m) :
    EdgeAttachInv L D lv le k maxNodes birth depth col st0 i
      (attachEdgesFold (k + 1) le (3 ^ (k + 1) + 1 + (k + 1) * lv)
        L.graph.edges L.eLabel birth depth col st0 i) := by
  induction i with
  | zero =>
    exact
      { len_tLabel := hlen_tl
        len_tLeft := hlen_l
        len_edgeNode := hlen_en
        nxt_eq := by simp [attachEdgesFold]
        tLabel_old := fun _ _ => rfl
        tLeft_vert := fun _ _ _ => rfl
        edgeNode_eq := fun _ h => by wr_omega
        edgeLabel := fun _ h => by wr_omega
        attachChains := fun t => ⟨[], List.nodup_nil, fun e => by simp, fun vs _ hch => hch⟩ }
  | succ i ih =>
    have hinv := ih (by wr_omega)
    wr_set prev := attachEdgesFold (k + 1) le (3 ^ (k + 1) + 1 + (k + 1) * lv)
      L.graph.edges L.eLabel birth depth col st0 i
    let ef : Fin L.graph.m := ⟨i, by wr_omega⟩
    have hi_e : i < L.graph.edges.length := by change i < L.graph.m; wr_omega
    have he_get : L.graph.edges.getD i (0, 0) = L.graph.edge ef := by
      rw [List.getD_eq_getElem _ _ hi_e]; rfl
    have hends := hL.1 _ (List.getElem_mem hi_e)
    have hbu_lt : birth.getD (L.graph.edge ef).1 0 < D.k := hbirth_lt _ hends.1
    have hbv_lt : birth.getD (L.graph.edge ef).2 0 < D.k := hbirth_lt _ hends.2
    wr_set own := edgeOwnerNat birth depth (L.graph.edge ef)
    have hown_lt : own < D.k := by
      simp only [own, edgeOwnerNat]
      split_ifs <;> assumption
    have hnxt_eq : prev.nxt = st0.nxt + i := hinv.nxt_eq
    have hnxt_lt : prev.nxt < maxNodes := by wr_omega
    have hown_lt_max : own < maxNodes := by wr_omega
    have hown_ne_nxt : own ≠ prev.nxt := by wr_omega
    dsimp only [attachEdgesFold]
    rw [he_get]
    change EdgeAttachInv L D lv le k maxNodes birth depth col st0 (i + 1)
      (attachEdgesStep (k + 1) le (3 ^ (k + 1) + 1 + (k + 1) * lv) birth depth col prev i
        (L.graph.edge ef).1 (L.graph.edge ef).2 (L.eLabel.getD i 0))
    unfold attachEdgesStep
    dsimp only
    have hown_def : (if depth.getD (birth.getD (L.graph.edge ef).1 0) 0 <
        depth.getD (birth.getD (L.graph.edge ef).2 0) 0
        then birth.getD (L.graph.edge ef).2 0 else birth.getD (L.graph.edge ef).1 0) = own := rfl
    rw [hown_def]
    refine
      { len_tLabel := by simp [hinv.len_tLabel]
        len_tLeft := by simp [hinv.len_tLeft]
        len_edgeNode := by simp [hinv.len_edgeNode]
        nxt_eq := by dsimp only; wr_omega
        tLabel_old := fun u hu => by
          rw [getD_set_ne' prev.tLabel (by wr_omega)]
          exact hinv.tLabel_old u hu
        tLeft_vert := fun u hu1 hu2 => by
          rw [getD_set_ne' _ (by wr_omega), getD_set_ne' _ (by wr_omega)]
          exact hinv.tLeft_vert u hu1 hu2
        edgeNode_eq := fun e he => by
          by_cases hei : e.1 = i
          · rw [hei, getD_set_self' prev.edgeNode (by rw [hinv.len_edgeNode]; wr_omega), hnxt_eq]
          · rw [getD_set_ne' prev.edgeNode (Ne.symm hei)]
            exact hinv.edgeNode_eq e (by wr_omega)
        edgeLabel := fun e hei heL hle hcu hcv => by
          simp only [codeEdge]
          by_cases heq : e.1 = i
          · have hef : e = ef := Fin.ext heq
            subst hef
            simp only [ef]
            rw [← hnxt_eq, getD_set_self' prev.tLabel (by rw [hinv.len_tLabel]; exact hnxt_lt),
              List.getD_eq_getElem _ _ heL]
          · rw [getD_set_ne' prev.tLabel (by wr_omega)]
            exact hinv.edgeLabel e (by wr_omega) heL hle hcu hcv
        attachChains := fun t => by
          obtain ⟨es, hnd, hmem, hch⟩ := hinv.attachChains t
          by_cases hto : own = t.1
          · have hef_not : ef ∉ es := fun h => by have := ((hmem ef).mp h).1; simp [ef] at this
            refine ⟨ef :: es, List.nodup_cons.mpr ⟨hef_not, hnd⟩, fun e => ?_, fun vs hvs hch0 => ?_⟩
            · simp only [List.mem_cons]
              constructor
              · rintro (rfl | he)
                · exact ⟨by simp [ef], hto⟩
                · have := (hmem e).mp he; exact ⟨by wr_omega, this.2⟩
              · rintro ⟨hlt, ho⟩
                by_cases heq : e = ef
                · exact Or.inl heq
                · right; exact (hmem e).mpr ⟨by have : e.1 ≠ i := fun h => heq (Fin.ext h); wr_omega, ho⟩
            · simp only [List.map_cons, List.cons_append, ef]
              rw [← hnxt_eq, hto]
              have hnot1 : prev.nxt ∉ (es.map fun e : Fin L.graph.m => st0.nxt + e.1) ++ vs := by
                simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and]
                refine ⟨fun e he heq => ?_, fun h => by have := (hvs prev.nxt h).2; wr_omega⟩
                have := ((hmem e).mp he).1; wr_omega
              have hnot2 : t.1 ∉ (es.map fun e : Fin L.graph.m => st0.nxt + e.1) ++ vs := by
                simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and]
                refine ⟨fun e _ heq => by wr_omega, fun h => by have := (hvs t.1 h).1; wr_omega⟩
              exact isLeftChain_prepend (hch vs hvs hch0)
                (by rw [hinv.len_tLeft]; exact hnxt_lt) hnot1
                (by rw [hinv.len_tLeft]; wr_omega) (by wr_omega) hnot2
          · refine ⟨es, hnd, fun e => ?_, fun vs hvs hch0 => ?_⟩
            · rw [hmem e]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨by wr_omega, h2⟩
              · rintro ⟨h1, h2⟩
                refine ⟨?_, h2⟩
                by_contra hge
                have heq : e = ef := Fin.ext (by simp [ef]; wr_omega)
                subst heq; exact hto h2
            · have hhead : ((prev.tLeft.set prev.nxt (prev.tLeft.getD own 0)).set own prev.nxt).getD t.1 0 =
                  prev.tLeft.getD t.1 0 := by
                rw [getD_set_ne' _ hto, getD_set_ne' _ (by wr_omega)]
              rw [hhead]
              refine isLeftChain_congr (hch vs hvs hch0) (by simp) fun u hu => ?_
              have hu_range : D.k ≤ u ∧ u < prev.nxt := by
                rcases List.mem_append.mp hu with h1 | h2
                · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
                  have := ((hmem e).mp he).1; wr_omega
                · have := hvs u h2; wr_omega
              rw [getD_set_ne' _ (by wr_omega), getD_set_ne' _ (by wr_omega)] }

/-! ## Pure children-comb construction (`buildCombsFold`) -/

/-- State threaded through `buildCombs`. -/
structure CombState where
  tLabel : List ℕ
  tLeft : List ℕ
  tRight : List ℕ
  nxt : ℕ

/-- One step of `buildCombs` for non-root bag `t` (`1 ≤ t < D.k`). -/
def buildCombsStep (glueCode maxNodes : ℕ) (par : List ℕ) (st : CombState) (t : ℕ) : CombState :=
  let p := par.getD t 0
  let cur := st.tRight.getD p 0
  if cur = maxNodes then
    { st with tRight := st.tRight.set p t }
  else
    { tLabel := st.tLabel.set st.nxt glueCode
      tLeft := st.tLeft.set st.nxt t
      tRight := (st.tRight.set st.nxt cur).set p st.nxt
      nxt := st.nxt + 1 }

/-- Pure functional execution of `buildCombs` for bags `1, …, i`. -/
def buildCombsFold (glueCode maxNodes : ℕ) (par : List ℕ) (st : CombState) : ℕ → CombState
  | 0 => st
  | i + 1 =>
    let prev := buildCombsFold glueCode maxNodes par st i
    buildCombsStep glueCode maxNodes par prev (i + 1)

theorem buildCombsFold_lengths (glueCode maxNodes : ℕ) (par : List ℕ) (st : CombState) (i : ℕ) :
    let res := buildCombsFold glueCode maxNodes par st i
    res.tLabel.length = st.tLabel.length ∧
    res.tLeft.length = st.tLeft.length ∧
    res.tRight.length = st.tRight.length ∧
    st.nxt ≤ res.nxt ∧ res.nxt ≤ st.nxt + i := by
  induction i with
  | zero => exact ⟨rfl, rfl, rfl, le_rfl, le_rfl⟩
  | succ i ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    dsimp only [buildCombsFold, buildCombsStep]
    split_ifs
    · refine ⟨h1, h2, by simp [h3], h4, by dsimp only; wr_omega⟩
    · refine ⟨by simp [h1], by simp [h2], by simp [h3], by dsimp only; wr_omega, by dsimp only; wr_omega⟩

/-- Deterministic child lists and glue-node lists produced by `buildCombs` after `i` steps. -/
def combLists (D : TreeDecomp) (R : TreeRooting D) (st0_nxt : ℕ) :
    ℕ → (Fin D.k → List (Fin D.k)) × (Fin D.k → List ℕ) × ℕ
  | 0 => (fun _ => [], fun _ => [], st0_nxt)
  | i + 1 =>
    let (cs, gs, nxt) := combLists D R st0_nxt i
    if hi : i + 1 < D.k then
      let tf : Fin D.k := ⟨i + 1, hi⟩
      let pf := R.parent tf
      if (cs pf).isEmpty then
        (fun q => if q = pf then [tf] else cs q, gs, nxt)
      else
        (fun q => if q = pf then tf :: cs q else cs q,
         fun q => if q = pf then nxt :: gs q else gs q,
         nxt + 1)
    else (cs, gs, nxt)

/-- Right-comb chain predicate: starting from `head`, the right-leaning comb of glue nodes `glues`
attaches the child bags `cs` in exact correspondence with `buildComb`. -/
def IsCombChain {kBags : ℕ} (tLabel tLeft tRight : List ℕ) (glueCode maxNodes : ℕ) :
    ℕ → List (Fin kBags) → List ℕ → Prop
  | head, [], glues => head = maxNodes ∧ glues = []
  | head, [c], glues => head = c.1 ∧ glues = []
  | head, c :: c₂ :: cs, glues =>
      ∃ g gs, glues = g :: gs ∧ head = g ∧
        g < tLabel.length ∧ g < tLeft.length ∧ g < tRight.length ∧
        tLabel.getD g 0 = glueCode ∧
        tLeft.getD g 0 = c.1 ∧
        IsCombChain tLabel tLeft tRight glueCode maxNodes (tRight.getD g 0) (c₂ :: cs) gs

theorem isCombChain_congr {kBags : ℕ} {tLabel tLabel' tLeft tLeft' tRight tRight' : List ℕ}
    {glueCode maxNodes head : ℕ} {cs : List (Fin kBags)} {gs : List ℕ}
    (hch : IsCombChain tLabel tLeft tRight glueCode maxNodes head cs gs)
    (hl1 : tLabel'.length = tLabel.length) (hl2 : tLeft'.length = tLeft.length)
    (hl3 : tRight'.length = tRight.length)
    (hg1 : ∀ g ∈ gs, tLabel'.getD g 0 = tLabel.getD g 0)
    (hg2 : ∀ g ∈ gs, tLeft'.getD g 0 = tLeft.getD g 0)
    (hg3 : ∀ g ∈ gs, tRight'.getD g 0 = tRight.getD g 0) :
    IsCombChain tLabel' tLeft' tRight' glueCode maxNodes head cs gs := by
  induction cs generalizing head gs with
  | nil => exact hch
  | cons c rest ih =>
    cases rest with
    | nil => exact hch
    | cons c₂ rest' =>
      obtain ⟨g, gs', rfl, hhead, h1, h2, h3, hlab, hlf, hrest⟩ := hch
      refine ⟨g, gs', rfl, hhead, by wr_omega, by wr_omega, by wr_omega,
        by rw [hg1 g (List.mem_cons_self ..)]; exact hlab,
        by rw [hg2 g (List.mem_cons_self ..)]; exact hlf, ?_⟩
      rw [hg3 g (List.mem_cons_self ..)]
      exact ih hrest
        (fun x hx => hg1 x (List.mem_cons_of_mem g hx))
        (fun x hx => hg2 x (List.mem_cons_of_mem g hx))
        (fun x hx => hg3 x (List.mem_cons_of_mem g hx))

theorem isCombChain_length {kBags : ℕ} {tLabel tLeft tRight : List ℕ}
    {glueCode maxNodes head : ℕ} {cs : List (Fin kBags)} {gs : List ℕ}
    (hch : IsCombChain tLabel tLeft tRight glueCode maxNodes head cs gs) :
    gs.length = cs.length - 1 := by
  induction cs generalizing head gs with
  | nil => obtain ⟨_, rfl⟩ := hch; rfl
  | cons c rest ih =>
    cases rest with
    | nil => obtain ⟨_, rfl⟩ := hch; rfl
    | cons c₂ rest' =>
      obtain ⟨g, gs', rfl, _, _, _, _, _, _, hrest⟩ := hch
      have := ih hrest
      simp at this ⊢; wr_omega

/-- Index-level characterization of `IsCombChain`: glue node `gs[j]` has label `glueCode`,
left child `cs[j]`, and right child either `gs[j + 1]` (if `j + 1 < gs.length`) or
`cs[cs.length - 1]` (if `j + 1 = gs.length`). -/
theorem isCombChain_getElem {kBags : ℕ} {tLabel tLeft tRight : List ℕ}
    {glueCode maxNodes head : ℕ} {cs : List (Fin kBags)} {gs : List ℕ}
    (hch : IsCombChain tLabel tLeft tRight glueCode maxNodes head cs gs)
    {j : ℕ} (hj : j < gs.length) :
    have hjc : j < cs.length := by have := isCombChain_length hch; wr_omega
    let g := gs[j]'hj
    g < tLabel.length ∧ g < tLeft.length ∧ g < tRight.length ∧
    tLabel.getD g 0 = glueCode ∧
    tLeft.getD g 0 = (cs[j]'hjc).1 ∧
    (∀ hj1 : j + 1 < gs.length, tRight.getD g 0 = gs[j + 1]'hj1) ∧
    (j + 1 = gs.length → tRight.getD g 0 = (cs[cs.length - 1]'(by wr_omega)).1) := by
  induction cs generalizing head gs j with
  | nil => obtain ⟨_, rfl⟩ := hch; simp at hj
  | cons c rest ih =>
    cases rest with
    | nil => obtain ⟨_, rfl⟩ := hch; simp at hj
    | cons c₂ rest' =>
      obtain ⟨g, gs', rfl, _, h1, h2, h3, hlab, hlf, hrest⟩ := hch
      cases j with
      | zero =>
        refine ⟨h1, h2, h3, hlab, hlf, ?_, ?_⟩
        · intro hj1
          cases rest' with
          | nil => obtain ⟨_, rfl⟩ := hrest; simp at hj1
          | cons c₃ rest'' =>
            obtain ⟨g₂, gs'', rfl, hg₂, _, _, _, _, _, _⟩ := hrest
            exact hg₂
        · intro hlast
          cases rest' with
          | nil => exact hrest.1
          | cons c₃ rest'' =>
            have hlen := isCombChain_length hrest
            simp only [List.length_cons] at hlast hlen
            wr_omega
      | succ j' =>
        have hj' : j' < gs'.length := by simp at hj; wr_omega
        have hrec := ih hrest hj'
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_, ?_⟩
        · intro hj1
          exact hrec.2.2.2.2.2.1 (by simp at hj1; wr_omega)
        · intro hlast
          have hlast' : j' + 1 = gs'.length := by simp at hlast; wr_omega
          have heq := hrec.2.2.2.2.2.2 hlast'
          simpa using heq

/-- Invariant after inserting bags `1, …, i` into their parents' combs (`0 ≤ i ≤ D.k - 1`). -/
structure CombInv (D : TreeDecomp) (glueCode maxNodes : ℕ) (R : TreeRooting D)
    (st0 : CombState) (i : ℕ) (st : CombState) : Prop where
  len_tLabel : st.tLabel.length = maxNodes
  len_tLeft : st.tLeft.length = maxNodes
  len_tRight : st.tRight.length = maxNodes
  nxt_eq : st.nxt = (combLists D R st0.nxt i).2.2
  nxt_ge : st0.nxt ≤ st.nxt
  nxt_le : st.nxt ≤ st0.nxt + i
  tLabel_old : ∀ u < st0.nxt, st.tLabel.getD u 0 = st0.tLabel.getD u 0
  tLeft_old : ∀ u < st0.nxt, st.tLeft.getD u 0 = st0.tLeft.getD u 0
  tRight_attach : ∀ u, D.k ≤ u → u < st0.nxt → st.tRight.getD u 0 = maxNodes
  cs_nodup : ∀ p : Fin D.k, ((combLists D R st0.nxt i).1 p).Nodup
  gs_nodup : ∀ p : Fin D.k, ((combLists D R st0.nxt i).2.1 p).Nodup
  cs_mem : ∀ p s : Fin D.k, s ∈ (combLists D R st0.nxt i).1 p ↔ 1 ≤ s.1 ∧ s.1 ≤ i ∧ R.parent s = p
  gs_range : ∀ p : Fin D.k, ∀ g ∈ (combLists D R st0.nxt i).2.1 p, st0.nxt ≤ g ∧ g < st.nxt
  gs_disjoint : ∀ p q : Fin D.k, ∀ g,
    g ∈ (combLists D R st0.nxt i).2.1 p → g ∈ (combLists D R st0.nxt i).2.1 q → p = q
  glues_cover : ∀ g, st0.nxt ≤ g → g < st.nxt → ∃ p : Fin D.k, g ∈ (combLists D R st0.nxt i).2.1 p
  comb_chain : ∀ p : Fin D.k,
    IsCombChain st.tLabel st.tLeft st.tRight glueCode maxNodes (st.tRight.getD p.1 0)
      ((combLists D R st0.nxt i).1 p) ((combLists D R st0.nxt i).2.1 p)

theorem buildCombsFold_inv {D : TreeDecomp} {glueCode maxNodes : ℕ}
    {R : TreeRooting D} {par : List ℕ} {st0 : CombState}
    (hmax : st0.nxt + (D.k - 1) < maxNodes)
    (hnxt_ge : D.k ≤ st0.nxt)
    (hlen_tl : st0.tLabel.length = maxNodes)
    (hlen_l : st0.tLeft.length = maxNodes)
    (hlen_r : st0.tRight.length = maxNodes)
    (hr_init : ∀ u < maxNodes, st0.tRight.getD u 0 = maxNodes)
    (hpar : ∀ s : Fin D.k, s.1 ≠ 0 → par.getD s.1 0 = (R.parent s).1)
    (i : ℕ) (hi : i ≤ D.k - 1) :
    CombInv D glueCode maxNodes R st0 i (buildCombsFold glueCode maxNodes par st0 i) := by
  induction i with
  | zero =>
    exact
      { len_tLabel := hlen_tl
        len_tLeft := hlen_l
        len_tRight := hlen_r
        nxt_eq := rfl
        nxt_ge := le_rfl
        nxt_le := le_rfl
        tLabel_old := fun _ _ => rfl
        tLeft_old := fun _ _ => rfl
        tRight_attach := fun u _ hu => hr_init u (by wr_omega)
        cs_nodup := fun _ => List.nodup_nil
        gs_nodup := fun _ => List.nodup_nil
        cs_mem := fun _ _ => by simp [combLists]; wr_omega
        gs_range := fun _ _ h => by cases h
        gs_disjoint := fun _ _ _ h => by cases h
        glues_cover := fun _ h1 h2 => by dsimp only [buildCombsFold] at h2; wr_omega
        comb_chain := fun p => ⟨hr_init p.1 (by wr_omega), rfl⟩ }
  | succ i ih =>
    have hinv := ih (by wr_omega)
    generalize hprev_eq : buildCombsFold glueCode maxNodes par st0 i = prev at hinv ⊢
    let cs := (combLists D R st0.nxt i).1
    let gs := (combLists D R st0.nxt i).2.1
    have hlt_k : i + 1 < D.k := by wr_omega
    let tf : Fin D.k := ⟨i + 1, hlt_k⟩
    let pf : Fin D.k := R.parent tf
    have hpar_t : par.getD (i + 1) 0 = pf.1 := hpar tf (by simp [tf])
    have hp_lt_max : pf.1 < maxNodes := by wr_omega
    have hnxt_lt : prev.nxt < maxNodes := by have := hinv.nxt_le; wr_omega
    have htf_not : tf ∉ cs pf := fun h => by have := (hinv.cs_mem pf tf).mp h; simp [tf] at this
    have hcl_step : combLists D R st0.nxt (i + 1) =
        if (cs pf).isEmpty then
          (fun q => if q = pf then [tf] else cs q, gs, prev.nxt)
        else
          (fun q => if q = pf then tf :: cs q else cs q,
           fun q => if q = pf then prev.nxt :: gs q else gs q,
           prev.nxt + 1) := by
      unfold combLists
      dsimp only
      rw [dif_pos hlt_k]
      change (if (cs pf).isEmpty then _ else _) = _
      rw [← hinv.nxt_eq]
    have hcur_iff : prev.tRight.getD pf.1 0 = maxNodes ↔ (cs pf).isEmpty = true := by
      have hch : IsCombChain prev.tLabel prev.tLeft prev.tRight glueCode maxNodes
          (prev.tRight.getD pf.1 0) (cs pf) (gs pf) := hinv.comb_chain pf
      cases hcs : cs pf with
      | nil => rw [hcs] at hch; simp only [List.isEmpty_nil, iff_true]; exact hch.1
      | cons c rest =>
        rw [hcs] at hch
        simp only [List.isEmpty_cons, Bool.false_eq_true, iff_false]
        cases rest with
        | nil => have hc1 : prev.tRight.getD pf.1 0 = c.1 := hch.1; have := c.2; wr_omega
        | cons c₂ rest' =>
          obtain ⟨g, gs', hge, hg, _, _, _, _, _, _⟩ := hch
          have hg_mem : g ∈ gs pf := by rw [hge]; exact List.mem_cons_self ..
          have := (hinv.gs_range pf g hg_mem).2
          wr_omega
    dsimp only [buildCombsFold, buildCombsStep]
    rw [hprev_eq, hpar_t]
    split_ifs with hcur
    · -- First child of `pf`
      have hemp : (cs pf).isEmpty = true := hcur_iff.mp hcur
      have hcs_nil : cs pf = [] := by
        cases h : cs pf with
        | nil => rfl
        | cons _ _ => simp [h] at hemp
      have hgs_nil : gs pf = [] := by
        have hch : IsCombChain prev.tLabel prev.tLeft prev.tRight glueCode maxNodes
            (prev.tRight.getD pf.1 0) (cs pf) (gs pf) := hinv.comb_chain pf
        rw [hcs_nil] at hch; exact hch.2
      rw [if_pos hemp] at hcl_step
      refine
        { len_tLabel := hinv.len_tLabel
          len_tLeft := hinv.len_tLeft
          len_tRight := by dsimp only; simp [hinv.len_tRight]
          nxt_eq := by rw [hcl_step]
          nxt_ge := hinv.nxt_ge
          nxt_le := by dsimp only; have := hinv.nxt_le; wr_omega
          tLabel_old := hinv.tLabel_old
          tLeft_old := hinv.tLeft_old
          tRight_attach := fun u hu1 hu2 => by
            dsimp only
            rw [getD_set_ne' prev.tRight (by wr_omega)]
            exact hinv.tRight_attach u hu1 hu2
          cs_nodup := fun q => by
            rw [hcl_step]; dsimp only
            split_ifs
            · exact List.nodup_singleton tf
            · exact hinv.cs_nodup q
          gs_nodup := fun q => by rw [hcl_step]; exact hinv.gs_nodup q
          cs_mem := fun q s => by
            rw [hcl_step]; dsimp only
            split_ifs with hqp
            · subst hqp
              simp only [List.mem_singleton]
              constructor
              · rintro rfl; exact ⟨by simp [tf], by simp [tf], rfl⟩
              · rintro ⟨h1, h2, h3⟩
                by_contra hne
                have hle : s.1 ≤ i := by have : s.1 ≠ i + 1 := fun h => hne (Fin.ext h); wr_omega
                have hmem : s ∈ cs pf := (hinv.cs_mem pf s).mpr ⟨h1, hle, h3⟩
                rw [hcs_nil] at hmem; cases hmem
            · rw [hinv.cs_mem q s]
              constructor
              · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by wr_omega, h3⟩
              · rintro ⟨h1, h2, h3⟩
                refine ⟨h1, ?_, h3⟩
                by_contra hgt
                have hst : s = tf := Fin.ext (by simp [tf]; wr_omega)
                subst hst; exact hqp h3.symm
          gs_range := fun q g hg => by rw [hcl_step] at hg; exact hinv.gs_range q g hg
          gs_disjoint := fun q₁ q₂ g h1 h2 => by
            rw [hcl_step] at h1 h2; exact hinv.gs_disjoint q₁ q₂ g h1 h2
          glues_cover := fun g h1 h2 => by
            rw [hcl_step]; exact hinv.glues_cover g h1 h2
          comb_chain := fun q => by
            rw [hcl_step]; dsimp only
            split_ifs with hqp
            · subst hqp
              rw [hgs_nil]
              exact ⟨getD_set_self' prev.tRight (by rw [hinv.len_tRight]; exact hp_lt_max) (i + 1) 0, rfl⟩
            · have hne : pf.1 ≠ q.1 := fun h => hqp (Fin.ext h.symm)
              rw [getD_set_ne' prev.tRight hne]
              refine isCombChain_congr (hinv.comb_chain q) rfl rfl (by simp)
                (fun _ _ => rfl) (fun _ _ => rfl) fun g hg => ?_
              have := (hinv.gs_range q g hg).1
              exact getD_set_ne' prev.tRight (by wr_omega) _ _ }
    · -- Second or later child of `pf`: create new glue node `prev.nxt`!
      have hne_emp : ¬ (cs pf).isEmpty = true := fun h => hcur (hcur_iff.mpr h)
      rw [if_neg hne_emp] at hcl_step
      have hcs_ne : cs pf ≠ [] := fun h => hne_emp (by simp [h])
      obtain ⟨c₂, rest, hcs_cons⟩ := List.exists_cons_of_ne_nil hcs_ne
      have hpf_ne_nxt : pf.1 ≠ prev.nxt := by have := hinv.nxt_ge; wr_omega
      refine
        { len_tLabel := by dsimp only; simp [hinv.len_tLabel]
          len_tLeft := by dsimp only; simp [hinv.len_tLeft]
          len_tRight := by dsimp only; simp [hinv.len_tRight]
          nxt_eq := by rw [hcl_step]
          nxt_ge := by dsimp only; have := hinv.nxt_ge; wr_omega
          nxt_le := by dsimp only; have := hinv.nxt_le; wr_omega
          tLabel_old := fun u hu => by
            dsimp only
            rw [getD_set_ne' prev.tLabel (by have := hinv.nxt_ge; wr_omega)]
            exact hinv.tLabel_old u hu
          tLeft_old := fun u hu => by
            dsimp only
            rw [getD_set_ne' prev.tLeft (by have := hinv.nxt_ge; wr_omega)]
            exact hinv.tLeft_old u hu
          tRight_attach := fun u hu1 hu2 => by
            dsimp only
            rw [getD_set_ne' _ (by wr_omega), getD_set_ne' _ (by have := hinv.nxt_ge; wr_omega)]
            exact hinv.tRight_attach u hu1 hu2
          cs_nodup := fun q => by
            rw [hcl_step]; dsimp only
            split_ifs with hqp
            · subst hqp; exact List.nodup_cons.mpr ⟨htf_not, hinv.cs_nodup pf⟩
            · exact hinv.cs_nodup q
          gs_nodup := fun q => by
            rw [hcl_step]; dsimp only
            split_ifs with hqp
            · subst hqp
              refine List.nodup_cons.mpr ⟨fun h => ?_, hinv.gs_nodup pf⟩
              have := (hinv.gs_range pf prev.nxt h).2; wr_omega
            · exact hinv.gs_nodup q
          cs_mem := fun q s => by
            rw [hcl_step]; dsimp only
            split_ifs with hqp
            · subst hqp
              change s ∈ tf :: cs pf ↔ _
              rw [List.mem_cons, hinv.cs_mem pf s]
              constructor
              · rintro (rfl | ⟨h1, h2, h3⟩)
                · exact ⟨by simp [tf], by simp [tf], rfl⟩
                · exact ⟨h1, by wr_omega, h3⟩
              · rintro ⟨h1, h2, h3⟩
                by_cases hst : s = tf
                · exact Or.inl hst
                · right; exact ⟨h1, by have : s.1 ≠ i + 1 := fun h => hst (Fin.ext h); wr_omega, h3⟩
            · rw [hinv.cs_mem q s]
              constructor
              · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by wr_omega, h3⟩
              · rintro ⟨h1, h2, h3⟩
                refine ⟨h1, ?_, h3⟩
                by_contra hgt
                have hst : s = tf := Fin.ext (by simp [tf]; wr_omega)
                subst hst; exact hqp h3.symm
          gs_range := fun q g hg => by
            rw [hcl_step] at hg; dsimp only at hg ⊢
            split_ifs at hg with hqp
            · rcases List.mem_cons.mp hg with rfl | hg'
              · exact ⟨hinv.nxt_ge, Nat.lt_succ_self _⟩
              · have := hinv.gs_range q g hg'; wr_omega
            · have := hinv.gs_range q g hg; wr_omega
          gs_disjoint := fun q₁ q₂ g h1 h2 => by
            rw [hcl_step] at h1 h2; dsimp only at h1 h2
            split_ifs at h1 h2 with hq1 hq2
            · exact hq1.trans hq2.symm
            · rcases List.mem_cons.mp h1 with rfl | h1'
              · have := (hinv.gs_range q₂ prev.nxt h2).2; wr_omega
              · exact hinv.gs_disjoint q₁ q₂ g h1' h2
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · have := (hinv.gs_range q₁ prev.nxt h1).2; wr_omega
              · exact hinv.gs_disjoint q₁ q₂ g h1 h2'
            · exact hinv.gs_disjoint q₁ q₂ g h1 h2
          glues_cover := fun g h1 h2 => by
            rw [hcl_step]; dsimp only at h2 ⊢
            by_cases hge : g = prev.nxt
            · subst hge; exact ⟨pf, by simp⟩
            · obtain ⟨q, hq⟩ := hinv.glues_cover g h1 (by wr_omega)
              refine ⟨q, ?_⟩
              split_ifs
              · exact List.mem_cons_of_mem _ hq
              · exact hq
          comb_chain := fun q => by
            rw [hcl_step]; dsimp only
            split_ifs with hqp
            · subst hqp
              rw [hcs_cons]
              have hget_p : ((prev.tRight.set prev.nxt (prev.tRight.getD pf.1 0)).set pf.1 prev.nxt).getD pf.1 0 = prev.nxt :=
                getD_set_self' _ (by rw [List.length_set, hinv.len_tRight]; exact hp_lt_max) _ _
              have hget_n : ((prev.tRight.set prev.nxt (prev.tRight.getD pf.1 0)).set pf.1 prev.nxt).getD prev.nxt 0 =
                  prev.tRight.getD pf.1 0 := by
                rw [getD_set_ne' _ hpf_ne_nxt, getD_set_self' _ (by rw [hinv.len_tRight]; exact hnxt_lt)]
              refine ⟨prev.nxt, gs pf, rfl, hget_p, by simp [hinv.len_tLabel, hnxt_lt],
                by simp [hinv.len_tLeft, hnxt_lt], by simp [hinv.len_tRight, hnxt_lt],
                getD_set_self' _ (by rw [hinv.len_tLabel]; exact hnxt_lt) _ _,
                getD_set_self' _ (by rw [hinv.len_tLeft]; exact hnxt_lt) _ _, ?_⟩
              rw [hget_n]
              have hch_pf : IsCombChain prev.tLabel prev.tLeft prev.tRight glueCode maxNodes
                  (prev.tRight.getD pf.1 0) (cs pf) (gs pf) := hinv.comb_chain pf
              rw [hcs_cons] at hch_pf
              refine isCombChain_congr hch_pf (by simp) (by simp) (by simp)
                (fun g hg => getD_set_ne' _ (by have := (hinv.gs_range pf g hg).2; wr_omega) _ _)
                (fun g hg => getD_set_ne' _ (by have := (hinv.gs_range pf g hg).2; wr_omega) _ _)
                (fun g hg => by
                  have hr := hinv.gs_range pf g hg
                  rw [getD_set_ne' _ (by wr_omega), getD_set_ne' _ (by wr_omega)])
            · have hne : pf.1 ≠ q.1 := fun h => hqp (Fin.ext h.symm)
              have hqn : prev.nxt ≠ q.1 := by have := hinv.nxt_ge; wr_omega
              rw [getD_set_ne' _ hne, getD_set_ne' _ hqn]
              refine isCombChain_congr (hinv.comb_chain q) (by simp) (by simp) (by simp)
                (fun g hg => getD_set_ne' _ (by have := (hinv.gs_range q g hg).2; wr_omega) _ _)
                (fun g hg => getD_set_ne' _ (by have := (hinv.gs_range q g hg).2; wr_omega) _ _)
                (fun g hg => by
                  have hr := hinv.gs_range q g hg
                  rw [getD_set_ne' _ (by wr_omega), getD_set_ne' _ (by wr_omega)]) }

/-! ## Sentinel normalization and the `BagEncoding` / `IsArrayTreeOf` bridge -/

/-- Replace sentinel `oldVal` by `newVal` in the first `nT` entries of `xs`. -/
def fixSentinelList (xs : List ℕ) (nT oldVal newVal : ℕ) : List ℕ :=
  (xs.take nT).map fun v => if v = oldVal then newVal else v

theorem length_fixSentinelList (xs : List ℕ) {nT : ℕ} (h : nT ≤ xs.length) (oldVal newVal : ℕ) :
    (fixSentinelList xs nT oldVal newVal).length = nT := by
  simp [fixSentinelList, Nat.min_eq_left h]

theorem getElem_fixSentinelList (xs : List ℕ) {nT oldVal newVal u : ℕ}
    (h : nT ≤ xs.length) (hu : u < nT) :
    (fixSentinelList xs nT oldVal newVal)[u]'(by rw [length_fixSentinelList xs h]; exact hu) =
      if xs.getD u 0 = oldVal then newVal else xs.getD u 0 := by
  simp only [fixSentinelList, List.getElem_map, List.getElem_take,
    List.getD_eq_getElem _ _ (by wr_omega : u < xs.length)]

/-- Helper: every `.glue` valid position of `B.buildBagTree (D.k - depth t) t` lies in the comb of
some descendant bag `q` of `t` at `B.bagPos q ++ true :: replicate j true` with `j < (B.children q).length - 1`. -/
private theorem glue_validPos_structure {L : LabelledGraph} {D : TreeDecomp} {lv le k : ℕ}
    (B : BagEncoding L D lv le k) {p : Pos}
    (hglue : B.tree.labelAt? p = some (codeGlue k lv le)) :
    ∃ (q : Fin D.k) (j : ℕ), j + 1 < (B.children q).length ∧
      p = B.bagPos q ++ true :: List.replicate j true := by
  have hcomb_glue : ∀ (cs : List (BTree (Fin (treeAlphabetSize k lv le)))) (q : Pos),
      (BagEncoding.buildComb k lv le cs).labelAt? q = some (codeGlue k lv le) →
      (∃ j, j + 1 < cs.length ∧ q = List.replicate j true) ∨
      ∃ (idx : ℕ) (hi : idx < cs.length) (r : Pos),
        q = BagEncoding.combStep cs.length idx ++ r ∧ (cs[idx]'hi).labelAt? r = some (codeGlue k lv le) := by
    intro cs
    induction cs with
    | nil => intro q h; cases q <;> simp [BagEncoding.buildComb, BTree.labelAt?] at h
    | cons c rest ih =>
      cases rest with
      | nil =>
        intro q h
        right; refine ⟨0, by simp, q, by simp [BagEncoding.combStep], h⟩
      | cons c₂ rest' =>
        intro q h
        cases q with
        | nil => left; exact ⟨0, by simp, rfl⟩
        | cons b q' =>
          cases b
          · right
            refine ⟨0, by simp, q', by simp [BagEncoding.combStep], h⟩
          · rcases ih q' h with ⟨j, hj, rfl⟩ | ⟨idx, hi, r, rfl, hr⟩
            · left; exact ⟨j + 1, by simp at hj ⊢; wr_omega, by simp [List.replicate_succ]⟩
            · right
              refine ⟨idx + 1, by simp at hi ⊢; wr_omega, r, ?_, hr⟩
              conv_rhs => unfold BagEncoding.combStep
              simp [show ¬ ((c :: c₂ :: rest').length ≤ 1) by simp]
  suffices ∀ fuel (t : Fin D.k) (hf : D.k - B.rooting.depth t = fuel) (p : Pos),
      (B.buildBagTree fuel t).labelAt? p = some (codeGlue k lv le) →
      ∃ (q : Fin D.k) (j : ℕ), j + 1 < (B.children q).length ∧
        B.bagPos t ++ p = B.bagPos q ++ true :: List.replicate j true by
    have h := this (D.k - B.rooting.depth B.rooting.root) B.rooting.root rfl p
      (by simpa [BagEncoding.tree, B.rooting.depth_root] using hglue)
    simpa [B.bagPos_root] using h
  intro fuel
  induction fuel with
  | zero => intro t hf; have := B.depth_lt_k t; wr_omega
  | succ fuel ih =>
    intro t hf p hp
    have hunf := B.buildBagTree_unfold t
    rw [hf] at hunf
    rw [hunf] at hp
    cases p with
    | nil =>
      simp only [BTree.labelAt?, Option.some.injEq] at hp
      have h1 := congrArg (isGlueCode k lv le) hp
      simp at h1
    | cons b p' =>
      cases b
      · -- Attachment chain has no glue nodes!
        simp only [BTree.labelAt?] at hp
        have hv : (B.attachChain (B.attach t)).ValidPos p' :=
          BTree.validPos_of_labelAt?_eq_some hp
        obtain ⟨i, hi, rfl⟩ := (B.attachChain_validPos_iff _ _).mp hv
        rw [B.attachChain_labelAt?_replicate _ hi] at hp
        simp only [Option.some.injEq] at hp
        have h1 := congrArg (isGlueCode k lv le) hp
        cases hitem : (B.attach t)[i]'hi <;> rw [hitem] at h1 <;> simp [BagEncoding.itemCode] at h1
      · rcases hcomb_glue _ p' hp with ⟨j, hj, rfl⟩ | ⟨idx, hi, r, rfl, hr⟩
        · simp only [List.length_map] at hj
          exact ⟨t, j, hj, rfl⟩
        · have hi' : idx < (B.children t).length := by simpa using hi
          wr_set s := (B.children t)[idx]'hi'
          have ⟨hsr, hps⟩ := (B.children_mem_iff t s).mp (List.getElem_mem hi')
          have hds := B.rooting.depth_parent s hsr
          rw [hps] at hds
          have hf_s : D.k - B.rooting.depth s = fuel := by wr_omega
          simp only [List.getElem_map] at hr
          rw [hf_s] at hr
          obtain ⟨q, j, hj, heq⟩ := ih s hf_s r hr
          have hstep := B.bagPos_step hsr
          rw [hps, BagEncoding.idxOf_getElem (B.children_nodup t) hi'] at hstep
          have hml : ((B.children t).map fun u => B.buildBagTree (D.k - B.rooting.depth u) u).length =
              (B.children t).length := List.length_map _
          refine ⟨q, j, hj, ?_⟩
          rw [← heq, hstep, hml]
          simp [List.append_assoc]

/-- Helper: in `IsLeftChain`, node at index `i` has `tLeft[us[i]] = us[i+1]` (or `maxNodes` if last). -/
private theorem isLeftChain_getElem {tLeft : List ℕ} {maxNodes head : ℕ} {us : List ℕ}
    (hch : IsLeftChain tLeft maxNodes head us) {i : ℕ} (hi : i < us.length) :
    (∀ hi1 : i + 1 < us.length, tLeft.getD (us[i]'hi) 0 = us[i + 1]'hi1) ∧
    (i + 1 = us.length → tLeft.getD (us[i]'hi) 0 = maxNodes) := by
  induction us generalizing head i with
  | nil => simp at hi
  | cons u rest ih =>
    obtain ⟨_, _, hrest⟩ := hch
    cases i with
    | zero =>
      cases rest with
      | nil => exact ⟨fun h => by simp at h, fun _ => hrest⟩
      | cons u₂ rest' =>
        exact ⟨fun _ => hrest.1, fun h => by simp at h⟩
    | succ i' =>
      have hi' : i' < rest.length := by simp at hi; wr_omega
      have hrec := ih hrest hi'
      exact ⟨fun h => hrec.1 (by simp at h; wr_omega), fun h => hrec.2 (by simp at h; wr_omega)⟩

/-- **Main pure correctness theorem for `BuildTree`**:
Combining `rootTree`, `colorAllBagsFold`, `attachEdgesFold`, `buildCombsFold`, and `fixSentinelList`
produces a valid `BagEncoding L D lv le k` and an `IsArrayTreeOf` matching `B.tree`, with vertex
and edge array nodes mapped to `B.vertPos` and `B.edgePos`. -/
theorem buildTreePure_spec {w lv le k : ℕ} {L : LabelledGraph} {D : TreeDecomp}
    {depthList parList ordList : List ℕ}
    (hL : L.IsValid lv le) (hD : D.IsTreeDecomposition L.graph) (hW : WidthAtMost D k)
    (hroot : IsRootTreeOutput L.graph D depthList parList ordList)
    (hmax_w : 2 * D.k + L.graph.n + L.graph.m < 2 ^ w)
    (htw : treeAlphabetSize k lv le < 2 ^ w) :
    let maxNodes := 2 * D.k + L.graph.n + L.graph.m
    let stC := colorAllBagsFold k lv D L.vLabel ordList (initColorState L.graph.n D.k maxNodes)
    let stE := attachEdgesFold (k + 1) le (3 ^ (k + 1) + 1 + (k + 1) * lv)
      L.graph.edges L.eLabel stC.birth depthList stC.col
      { tLabel := stC.tLabel, tLeft := stC.tLeft,
        edgeNode := List.replicate L.graph.m 0, nxt := stC.nxt } L.graph.m
    let stF := buildCombsFold (3 ^ (k + 1)) maxNodes parList
      { tLabel := stE.tLabel, tLeft := stE.tLeft,
        tRight := List.replicate maxNodes maxNodes, nxt := stE.nxt } (D.k - 1)
    let nT := stF.nxt
    let tLabelF := stF.tLabel.take nT
    let tLeftF := fixSentinelList stF.tLeft nT maxNodes nT
    let tRightF := fixSentinelList stF.tRight nT maxNodes nT
    0 < nT ∧ D.k + L.graph.n + L.graph.m ≤ nT ∧ nT < maxNodes ∧
    ∃ (B : BagEncoding L D lv le k)
      (AT : IsArrayTreeOf (treeAlphabetSize k lv le) nT tLabelF tLeftF tRightF B.tree),
      (∀ v : Fin L.graph.n, ∃ hv : stC.vertNode.getD v.1 0 < nT,
        AT.pos ⟨stC.vertNode.getD v.1 0, hv⟩ = B.vertPos v) ∧
      (∀ e : Fin L.graph.m, ∃ he : stE.edgeNode.getD e.1 0 < nT,
        AT.pos ⟨stE.edgeNode.getD e.1 0, he⟩ = B.edgePos e) := by
  intro maxNodes stC stE stF nT tLabelF tLeftF tRightF
  obtain ⟨hB, hpar_eq, hord_eq⟩ := hroot
  have hkpos : 0 < D.k := pos_k_of_isTreeDecomposition hD
  let R : TreeRooting D := treeRootingOfBfs hD hB
  have hdepth_lt : ∀ i < D.k, depthList.getD i 0 < D.k := fun i hi =>
    (bfsDist_eq_path_length hD hB ⟨i, hi⟩).1
  obtain ⟨hord_len, hord_nd, hord_lt, hord_mem, hord_mono_d⟩ :=
    order_of_depthPairs_spec hdepth_lt
  rw [← hord_eq] at hord_len hord_nd hord_lt hord_mem hord_mono_d
  have hord_mono : ∀ (i j : ℕ) (hi : i < ordList.length) (hj : j < ordList.length),
      i ≤ j → R.depth ⟨ordList[i]'hi, hord_lt _ (List.getElem_mem hi)⟩ ≤
        R.depth ⟨ordList[j]'hj, hord_lt _ (List.getElem_mem hj)⟩ := by
    intro i j hi hj hij
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have h := hord_mono_d i j hi hj hlt
      simpa [R, treeRootingOfBfs] using h
  have hinvC : ColorInv L D lv le k maxNodes R ordList D.k stC := by
    have h := colorAllBagsFold_take_inv hL hD hW (by wr_omega : D.k + L.graph.n ≤ maxNodes)
      hmax_w htw hord_len hord_nd hord_lt hord_mem hord_mono D.k le_rfl
    have htake : ordList.take D.k = ordList := by rw [← hord_len, List.take_length]
    rw [htake] at h; exact h
  obtain ⟨hall_vis, hnxtC⟩ := colorInv_final_all_visited hD hord_len hord_mem hinvC
  have hbirth_lt : ∀ v < L.graph.n, stC.birth.getD v 0 < D.k := fun v hv =>
    hinvC.birth_lt ⟨v, hv⟩ (hall_vis ⟨v, hv⟩)
  let stE0 : EdgeAttachState :=
    { tLabel := stC.tLabel, tLeft := stC.tLeft,
      edgeNode := List.replicate L.graph.m 0, nxt := stC.nxt }
  have hinvE : EdgeAttachInv L D lv le k maxNodes stC.birth depthList stC.col stE0 L.graph.m stE :=
    attachEdgesFold_inv hL (by simp [stE0, hnxtC, maxNodes]; wr_omega)
      (by simp [stE0, hnxtC]) hinvC.len_tLabel hinvC.len_tLeft List.length_replicate hbirth_lt
      L.graph.m le_rfl
  have hnxtE : stE.nxt = D.k + L.graph.n + L.graph.m := by
    rw [hinvE.nxt_eq]; simp [stE0, hnxtC]
  have hpar_R : ∀ s : Fin D.k, s.1 ≠ 0 → parList.getD s.1 0 = (R.parent s).1 := by
    intro s hs
    simp only [R, treeRootingOfBfs, hs, ↓reduceDIte, hpar_eq]
  let stF0 : CombState :=
    { tLabel := stE.tLabel, tLeft := stE.tLeft,
      tRight := List.replicate maxNodes maxNodes, nxt := stE.nxt }
  have hinvF : CombInv D (3 ^ (k + 1)) maxNodes R stF0 (D.k - 1) stF :=
    buildCombsFold_inv (by simp [stF0, hnxtE, maxNodes]; wr_omega) (by simp [stF0, hnxtE]; wr_omega)
      hinvE.len_tLabel hinvE.len_tLeft List.length_replicate
      (fun u hu => getD_replicate' hu maxNodes 0) hpar_R (D.k - 1) le_rfl
  have hnT_ge : D.k + L.graph.n + L.graph.m ≤ nT := by
    have := hinvF.nxt_ge; simp [stF0, hnxtE] at this; exact this
  have hnT_lt : nT < maxNodes := by
    have := hinvF.nxt_le; simp [stF0, hnxtE] at this; wr_omega
  have hnT_pos : 0 < nT := by wr_omega
  refine ⟨hnT_pos, hnT_ge, hnT_lt, ?_⟩
  -- Build `B : BagEncoding L D lv le k`!
  let birthF : Fin L.graph.n → Fin D.k := fun v => ⟨stC.birth.getD v.1 0, hinvC.birth_lt v (hall_vis v)⟩
  let colF : Fin L.graph.n → Fin (k + 1) := fun v => ⟨stC.col.getD v.1 0, hinvC.col_lt v (hall_vis v)⟩
  let ownerF : Fin L.graph.m → Fin D.k := fun e =>
    let hends := hL.1 _ (List.getElem_mem e.2)
    let u : Fin L.graph.n := ⟨(L.graph.edge e).1, hends.1⟩
    let w : Fin L.graph.n := ⟨(L.graph.edge e).2, hends.2⟩
    if R.depth (birthF u) < R.depth (birthF w) then birthF w else birthF u
  have howner_val : ∀ e : Fin L.graph.m, (ownerF e).1 = edgeOwnerNat stC.birth depthList (L.graph.edge e) := by
    intro e
    simp only [ownerF, edgeOwnerNat, birthF, R, treeRootingOfBfs]
    split_ifs <;> rfl
  -- Choose `vs_of t` and `es_of t` from `hinvC.vertChains` and `hinvE.attachChains`
  let vs_of : Fin D.k → List (Fin L.graph.n) := fun t => (hinvC.vertChains t).choose
  have hvs_spec : ∀ t : Fin D.k, (vs_of t).Nodup ∧
      (∀ v : Fin L.graph.n, v ∈ vs_of t ↔ birthF v = t) ∧
      IsLeftChain stC.tLeft maxNodes (stC.tLeft.getD t.1 0) ((vs_of t).map fun v => stC.vertNode.getD v.1 0) := by
    intro t
    obtain ⟨h1, h2, h3⟩ := (hinvC.vertChains t).choose_spec
    exact ⟨h1, fun v => by rw [h2 v, hall_vis v]; simp [birthF, Fin.ext_iff], h3⟩
  let es_of : Fin D.k → List (Fin L.graph.m) := fun t => (hinvE.attachChains t).choose
  have hes_spec : ∀ t : Fin D.k, (es_of t).Nodup ∧
      (∀ e : Fin L.graph.m, e ∈ es_of t ↔ ownerF e = t) ∧
      IsLeftChain stE.tLeft maxNodes (stE.tLeft.getD t.1 0)
        (((es_of t).map fun e => D.k + L.graph.n + e.1) ++ ((vs_of t).map fun v => stC.vertNode.getD v.1 0)) := by
    intro t
    obtain ⟨h1, h2, h3⟩ := (hinvE.attachChains t).choose_spec
    refine ⟨h1, fun e => ?_, ?_⟩
    · rw [h2 e]; simp [e.2, ← howner_val e, Fin.ext_iff]
    · have hvs_rng : ∀ u ∈ (vs_of t).map (fun v => stC.vertNode.getD v.1 0), D.k ≤ u ∧ u < stE0.nxt := by
        intro u hu
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
        exact hinvC.vertNode_range v (hall_vis v)
      have hch := h3 _ hvs_rng (hvs_spec t).2.2
      have hnxt0 : stE0.nxt = D.k + L.graph.n := hnxtC
      have hmap_eq : ((es_of t).map fun e => stE0.nxt + e.1) = ((es_of t).map fun e => D.k + L.graph.n + e.1) := by
        congr 1; funext e; rw [hnxt0]
      rwa [← hmap_eq]
  wr_set csF : Fin D.k → List (Fin D.k) := (combLists D R stF0.nxt (D.k - 1)).1
  wr_set gsF : Fin D.k → List ℕ := (combLists D R stF0.nxt (D.k - 1)).2.1
  let B : BagEncoding L D lv le k :=
    { validL := hL
      validD := hD
      rooting := R
      birth := birthF
      col := colF
      owner := ownerF
      birth_mem := fun v => hinvC.birth_mem v (hall_vis v)
      birth_anc := fun v t hv => hinvC.birth_anc v (hall_vis v) t hv
      col_inj := fun t u v hu hv hce => by
        obtain ⟨j, hjl, hje⟩ := List.getElem_of_mem (hord_mem t.1 t.2)
        have hu' : u.1 ∈ D.bag (ordList[j]'hjl) := by rwa [hje]
        have hv' : v.1 ∈ D.bag (ordList[j]'hjl) := by rwa [hje]
        exact hinvC.col_inj_seen j (by wr_omega) hjl u v hu' hv' (congrArg Fin.val hce)
      owner_mem := fun e => by
        have hends := hL.1 _ (List.getElem_mem e.2)
        have hshared : ∃ t : Fin D.k, (L.graph.edge e).1 ∈ D.bag t.1 ∧ (L.graph.edge e).2 ∈ D.bag t.1 := by
          obtain ⟨t, ht1, ht2⟩ := hD.2.2.2.2.2.2.1 (L.graph.edge e) (List.getElem_mem e.2)
          exact ⟨t, ht1, ht2⟩
        have h1 := R.owner_mem_bag hD birthF (fun v => hinvC.birth_mem v (hall_vis v))
          (fun v t hv => hinvC.birth_anc v (hall_vis v) t hv)
          ⟨(L.graph.edge e).1, hends.1⟩ ⟨(L.graph.edge e).2, hends.2⟩ hshared
        dsimp only [ownerF]
        dsimp only at h1
        split_ifs at h1 ⊢ with hle hlt
        · wr_omega
        · exact h1
        · exact h1
        · wr_omega
      attach := fun t => (es_of t).map AttachItem.edge ++ (vs_of t).map AttachItem.vert
      attach_nodup := fun t => by
        refine List.nodup_append.mpr ⟨(hes_spec t).1.map (fun _ _ h => AttachItem.edge.inj h),
          (hvs_spec t).1.map (fun _ _ h => AttachItem.vert.inj h), ?_⟩
        intro a ha b hb heq
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
        cases heq
      attach_vert_iff := fun t v => by
        simp only [List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, false_or,
          AttachItem.vert.injEq, exists_eq_right]
        exact (hvs_spec t).2.1 v
      attach_edge_iff := fun t e => by
        simp only [List.mem_append, List.mem_map, AttachItem.edge.injEq, exists_eq_right,
          reduceCtorEq, and_false, exists_false, or_false]
        exact (hes_spec t).2.1 e
      children := csF
      children_nodup := hinvF.cs_nodup
      children_mem_iff := fun t s => by
        rw [hinvF.cs_mem t s]
        constructor
        · rintro ⟨h1, _, h3⟩
          exact ⟨fun h => by have := congrArg Fin.val h; simp [TreeRooting.root] at this; wr_omega, h3⟩
        · rintro ⟨h1, h2⟩
          have hne0 : s.1 ≠ 0 := fun h => h1 (Fin.ext h)
          exact ⟨by wr_omega, by have := s.2; wr_omega, h2⟩ }
  -- Node index of each attachment item in `B.attach t`
  let itemNode : AttachItem L.graph → ℕ
    | .vert v => stC.vertNode.getD v.1 0
    | .edge e => D.k + L.graph.n + e.1
  have hattach_chain : ∀ t : Fin D.k,
      IsLeftChain stF.tLeft maxNodes (stF.tLeft.getD t.1 0) ((B.attach t).map itemNode) := by
    intro t
    have hmap : (B.attach t).map itemNode =
        ((es_of t).map fun e => D.k + L.graph.n + e.1) ++ ((vs_of t).map fun v => stC.vertNode.getD v.1 0) := by
      simp [B, itemNode, List.map_append, List.map_map, Function.comp_def]
    rw [hmap, hinvF.tLeft_old t.1 (by simp [stF0, hnxtE]; exact lt_of_lt_of_le t.2 (by wr_omega))]
    refine isLeftChain_congr (hes_spec t).2.2 (by rw [hinvF.len_tLeft, hinvE.len_tLeft]) fun u hu => ?_
    have hu_lt : u < stF0.nxt := by
      simp only [stF0, hnxtE]
      rcases List.mem_append.mp hu with h1 | h2
      · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h1; have := e.2; wr_omega
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h2; have := (hinvC.vertNode_range v (hall_vis v)).2; wr_omega
    exact hinvF.tLeft_old u hu_lt
  -- Bijection between `[D.k, D.k + n)` and `Fin n` via `stC.vertNode`
  have hvn_surj : ∀ u : ℕ, D.k ≤ u → u < D.k + L.graph.n →
      ∃ v : Fin L.graph.n, stC.vertNode.getD v.1 0 = u := by
    let f : Fin L.graph.n → Fin L.graph.n := fun v =>
      ⟨stC.vertNode.getD v.1 0 - D.k, by
        have := hinvC.vertNode_range v (hall_vis v); wr_omega⟩
    have hf_inj : Function.Injective f := fun v₁ v₂ heq => by
      have h1 := hinvC.vertNode_range v₁ (hall_vis v₁)
      have h2 := hinvC.vertNode_range v₂ (hall_vis v₂)
      have hv : stC.vertNode.getD v₁.1 0 = stC.vertNode.getD v₂.1 0 := by
        have := congrArg Fin.val heq; simp only [f] at this; wr_omega
      exact hinvC.vertNode_inj v₁ v₂ (hall_vis v₁) (hall_vis v₂) hv
    have hf_surj : Function.Surjective f := (Finite.injective_iff_surjective.mp hf_inj)
    intro u hu1 hu2
    obtain ⟨v, hv⟩ := hf_surj ⟨u - D.k, by wr_omega⟩
    have h1 := hinvC.vertNode_range v (hall_vis v)
    have hval := congrArg Fin.val hv
    simp only [f] at hval
    exact ⟨v, by wr_omega⟩
  -- Define `pos : Fin nT → Pos` across the 4 disjoint node classes!
  let pos : Fin nT → Pos := fun u =>
    if h1 : u.1 < D.k then B.bagPos ⟨u.1, h1⟩
    else if h2 : u.1 < D.k + L.graph.n then
      B.vertPos (hvn_surj u.1 (by wr_omega) h2).choose
    else if h3 : u.1 < D.k + L.graph.n + L.graph.m then
      B.edgePos ⟨u.1 - (D.k + L.graph.n), by wr_omega⟩
    else
      let hp := hinvF.glues_cover u.1 (by simp [stF0, hnxtE]; wr_omega) u.2
      let p := hp.choose
      B.bagPos p ++ true :: List.replicate (BagEncoding.idxOf u.1 (gsF p)) true
  -- Evaluate `pos` on each class cleanly
  have hpos_bag : ∀ t : Fin D.k, pos ⟨t.1, by wr_omega⟩ = B.bagPos t := fun t => by
    simp only [pos, t.2, ↓reduceDIte]
  have hpos_vert : ∀ v : Fin L.graph.n,
      have hv : stC.vertNode.getD v.1 0 < nT := by
        have := hinvC.vertNode_range v (hall_vis v); wr_omega
      pos ⟨stC.vertNode.getD v.1 0, hv⟩ = B.vertPos v := by
    intro v hv
    have hr := hinvC.vertNode_range v (hall_vis v)
    simp only [pos, show ¬ stC.vertNode.getD v.1 0 < D.k by wr_omega, ↓reduceDIte,
      show stC.vertNode.getD v.1 0 < D.k + L.graph.n by wr_omega]
    congr 1
    exact hinvC.vertNode_inj _ v (hall_vis _) (hall_vis v)
      (hvn_surj (stC.vertNode.getD v.1 0) hr.1 (by wr_omega)).choose_spec
  have hpos_edge : ∀ e : Fin L.graph.m,
      have he : D.k + L.graph.n + e.1 < nT := by have := e.2; wr_omega
      pos ⟨D.k + L.graph.n + e.1, he⟩ = B.edgePos e := by
    intro e he
    simp only [pos, show ¬ D.k + L.graph.n + e.1 < D.k by wr_omega, ↓reduceDIte,
      show ¬ D.k + L.graph.n + e.1 < D.k + L.graph.n by wr_omega,
      show D.k + L.graph.n + e.1 < D.k + L.graph.n + L.graph.m by have := e.2; wr_omega]
    congr 1; apply Fin.ext; dsimp only; wr_omega
  have hpos_glue : ∀ (p : Fin D.k) (j : ℕ) (hj : j < (gsF p).length),
      have hg_lt : (gsF p)[j]'hj < nT := (hinvF.gs_range p _ (List.getElem_mem hj)).2
      pos ⟨(gsF p)[j]'hj, hg_lt⟩ = B.bagPos p ++ true :: List.replicate j true := by
    intro p j hj hg_lt
    have hrng := hinvF.gs_range p ((gsF p)[j]'hj) (List.getElem_mem hj)
    simp only [stF0, hnxtE] at hrng
    simp only [pos, show ¬ (gsF p)[j]'hj < D.k by wr_omega, ↓reduceDIte,
      show ¬ (gsF p)[j]'hj < D.k + L.graph.n by wr_omega,
      show ¬ (gsF p)[j]'hj < D.k + L.graph.n + L.graph.m by wr_omega]
    have hp_eq : (hinvF.glues_cover ((gsF p)[j]'hj) (by simp [stF0, hnxtE]; wr_omega) hg_lt).choose = p :=
      hinvF.gs_disjoint _ p _
        (hinvF.glues_cover ((gsF p)[j]'hj) (by simp [stF0, hnxtE]; wr_omega) hg_lt).choose_spec
        (List.getElem_mem hj)
    rw [hp_eq, BagEncoding.idxOf_getElem (hinvF.gs_nodup p) hj]
  have hpos_bag' : ∀ {u : Fin nT} (t : Fin D.k), u.1 = t.1 → pos u = B.bagPos t := fun {u} t h => by
    have : u = ⟨t.1, by wr_omega⟩ := Fin.ext h; rw [this]; exact hpos_bag t
  have hpos_vert' : ∀ {u : Fin nT} (v : Fin L.graph.n), u.1 = stC.vertNode.getD v.1 0 → pos u = B.vertPos v :=
    fun {u} v h => by
      have hv : stC.vertNode.getD v.1 0 < nT := by rw [← h]; exact u.2
      have : u = ⟨stC.vertNode.getD v.1 0, hv⟩ := Fin.ext h; rw [this]; exact hpos_vert v
  have hpos_edge' : ∀ {u : Fin nT} (e : Fin L.graph.m), u.1 = D.k + L.graph.n + e.1 → pos u = B.edgePos e :=
    fun {u} e h => by
      have he : D.k + L.graph.n + e.1 < nT := by rw [← h]; exact u.2
      have : u = ⟨D.k + L.graph.n + e.1, he⟩ := Fin.ext h; rw [this]; exact hpos_edge e
  have hpos_glue' : ∀ {u : Fin nT} (p : Fin D.k) (j : ℕ) (hj : j < (gsF p).length),
      u.1 = (gsF p)[j]'hj → pos u = B.bagPos p ++ true :: List.replicate j true :=
    fun {u} p j hj h => by
      have hg : (gsF p)[j]'hj < nT := by rw [← h]; exact u.2
      have : u = ⟨(gsF p)[j]'hj, hg⟩ := Fin.ext h; rw [this]; exact hpos_glue p j hj
  -- Prove `label_eq` for all `u : Fin nT`
  have hlabel_eq : ∀ u : Fin nT, ∃ h : tLabelF[u.1]'(by simp [tLabelF, hinvF.len_tLabel]; wr_omega) < treeAlphabetSize k lv le,
      B.tree.labelAt? (pos u) = some ⟨tLabelF[u.1]'(by simp [tLabelF, hinvF.len_tLabel]; wr_omega), h⟩ := by
    intro u
    have hget_tl : tLabelF[u.1]'(by simp [tLabelF, hinvF.len_tLabel]; wr_omega) = stF.tLabel.getD u.1 0 := by
      simp only [tLabelF, List.getElem_take]
      exact (List.getD_eq_getElem stF.tLabel 0 (by rw [hinvF.len_tLabel]; wr_omega)).symm
    by_cases h1 : u.1 < D.k
    · let t : Fin D.k := ⟨u.1, h1⟩
      have hpu : pos u = B.bagPos t := hpos_bag' t rfl
      rw [hpu, B.labelAt?_bagPos t]
      obtain ⟨j, hjl, hje⟩ := List.getElem_of_mem (hord_mem t.1 t.2)
      have hlab_val : stF.tLabel.getD u.1 0 = (codeBag (k := k) (lv := lv) (le := le) (B.bagState t)).1 := by
        rw [hinvF.tLabel_old u.1 (by simp [stF0, hnxtE]; wr_omega),
          hinvE.tLabel_old u.1 (by simp [stE0, hnxtC]; wr_omega)]
        change stC.tLabel.getD t.1 0 = _
        rw [← hje, hinvC.bagLabel_seen j (by wr_omega) hjl]
        unfold BagEncoding.bagState
        simp only [codeBag, B, hje, colF, birthF]
        congr 1; funext c
        have h2 : (∃ v : Fin L.graph.n, v.1 ∈ D.bag t.1 ∧ stC.col.getD v.1 0 = c.1 ∧ stC.birth.getD v.1 0 = t.1) ↔
            (∃ v : Fin L.graph.n, v.1 ∈ D.bag t.1 ∧ (⟨stC.col.getD v.1 0, hinvC.col_lt v (hall_vis v)⟩ : Fin (k + 1)) = c ∧
            (⟨stC.birth.getD v.1 0, hinvC.birth_lt v (hall_vis v)⟩ : Fin D.k) = t) := by
          simp [Fin.ext_iff]
        have h1' : (∃ v : Fin L.graph.n, v.1 ∈ D.bag t.1 ∧ stC.col.getD v.1 0 = c.1) ↔
            (∃ v : Fin L.graph.n, v.1 ∈ D.bag t.1 ∧ (⟨stC.col.getD v.1 0, hinvC.col_lt v (hall_vis v)⟩ : Fin (k + 1)) = c) := by
          simp [Fin.ext_iff]
        simp only [h2, h1']
      refine ⟨by rw [hget_tl, hlab_val]; exact (codeBag _).2, ?_⟩
      congr 1; apply Fin.ext; exact (hget_tl.trans hlab_val).symm
    · by_cases h2 : u.1 < D.k + L.graph.n
      · let v : Fin L.graph.n := (hvn_surj u.1 (by wr_omega) h2).choose
        have hvu : stC.vertNode.getD v.1 0 = u.1 := (hvn_surj u.1 (by wr_omega) h2).choose_spec
        have hpu : pos u = B.vertPos v := hpos_vert' v hvu.symm
        rw [hpu, B.labelAt?_vertPos v]
        have hvl : v.1 < L.vLabel.length := by rw [hL.2.1]; exact v.2
        have hlv : L.vLabel[v.1]'hvl < lv := hL.2.2.2.1 _ (List.getElem_mem hvl)
        have hlab_val : stF.tLabel.getD u.1 0 = (B.itemCode (.vert v)).1 := by
          rw [hinvF.tLabel_old u.1 (by simp [stF0, hnxtE]; wr_omega),
            hinvE.tLabel_old u.1 (by simp [stE0, hnxtC]; wr_omega), ← hvu]
          exact hinvC.vertLabel v (hall_vis v) hvl hlv
        refine ⟨by rw [hget_tl, hlab_val]; exact (B.itemCode (.vert v)).2, ?_⟩
        congr 1; apply Fin.ext; exact (hget_tl.trans hlab_val).symm
      · by_cases h3 : u.1 < D.k + L.graph.n + L.graph.m
        · let e : Fin L.graph.m := ⟨u.1 - (D.k + L.graph.n), by wr_omega⟩
          have heu : D.k + L.graph.n + e.1 = u.1 := by simp [e]; wr_omega
          have hpu : pos u = B.edgePos e := hpos_edge' e heu.symm
          rw [hpu, B.labelAt?_edgePos e]
          have heL : e.1 < L.eLabel.length := by rw [hL.2.2.1]; exact e.2
          have hle_e : L.eLabel[e.1]'heL < le := hL.2.2.2.2 _ (List.getElem_mem heL)
          have hends := hL.1 _ (List.getElem_mem e.2)
          have hcu := hinvC.col_lt ⟨(L.graph.edge e).1, hends.1⟩ (hall_vis _)
          have hcv := hinvC.col_lt ⟨(L.graph.edge e).2, hends.2⟩ (hall_vis _)
          have hlab_val : stF.tLabel.getD u.1 0 = (B.itemCode (.edge e)).1 := by
            rw [hinvF.tLabel_old u.1 (by simp [stF0, hnxtE]; wr_omega), ← heu]
            have h := hinvE.edgeLabel e e.2 heL hle_e hcu hcv
            simpa [stE0, hnxtC, BagEncoding.itemCode, B, colF] using h
          refine ⟨by rw [hget_tl, hlab_val]; exact (B.itemCode (.edge e)).2, ?_⟩
          congr 1; apply Fin.ext; exact (hget_tl.trans hlab_val).symm
        · -- Glue node!
          have hp := hinvF.glues_cover u.1 (by simp [stF0, hnxtE]; wr_omega) u.2
          wr_set p := hp.choose
          have hmem : u.1 ∈ gsF p := hp.choose_spec
          have hidx_lt : BagEncoding.idxOf u.1 (gsF p) < (gsF p).length := BagEncoding.idxOf_lt hmem
          have hget_g : (gsF p)[BagEncoding.idxOf u.1 (gsF p)]'hidx_lt = u.1 := BagEncoding.getElem_idxOf hmem
          have hpu : pos u = B.bagPos p ++ true :: List.replicate (BagEncoding.idxOf u.1 (gsF p)) true :=
            hpos_glue' p (BagEncoding.idxOf u.1 (gsF p)) hidx_lt hget_g.symm
          have hch := hinvF.comb_chain p
          have hg_spec := isCombChain_getElem hch hidx_lt
          rw [hget_g] at hg_spec
          have hcl_len : (gsF p).length = (csF p).length - 1 := isCombChain_length hch
          have hlab_tree : B.tree.labelAt? (pos u) = some (codeGlue k lv le) := by
            rw [hpu, ← BTree.labelAt?_subtreeAt, B.subtreeAt_bagPos p, B.buildBagTree_unfold p]
            simp only [BTree.labelAt?]
            have hml : ((B.children p).map fun s => B.buildBagTree (D.k - B.rooting.depth s) s).length =
                (csF p).length := List.length_map _
            have hcs_eq := BagEncoding.combStep_eq_lt (len := (csF p).length)
              (idx := BagEncoding.idxOf u.1 (gsF p)) (by wr_omega)
            have hpre : List.replicate (BagEncoding.idxOf u.1 (gsF p)) true <+:
                BagEncoding.combStep ((B.children p).map fun s => B.buildBagTree (D.k - B.rooting.depth s) s).length
                  (BagEncoding.idxOf u.1 (gsF p)) := by
              rw [hml, hcs_eq]; exact List.prefix_append _ _
            have hlt_len : (List.replicate (BagEncoding.idxOf u.1 (gsF p)) true).length <
                (BagEncoding.combStep ((B.children p).map fun s => B.buildBagTree (D.k - B.rooting.depth s) s).length
                  (BagEncoding.idxOf u.1 (gsF p))).length := by
              rw [hml, hcs_eq]; simp
            exact BagEncoding.buildComb_path_glue k lv le _ (by rw [hml]; wr_omega) _ hlt_len hpre
          rw [hlab_tree]
          have hlab_val : stF.tLabel.getD u.1 0 = (codeGlue k lv le).1 := hg_spec.2.2.2.1
          refine ⟨by rw [hget_tl, hlab_val]; exact (codeGlue k lv le).2, ?_⟩
          congr 1; apply Fin.ext; exact (hget_tl.trans hlab_val).symm
  -- Prove `left_le`, `left_iff`, `left_pos` and `right_le`, `right_iff`, `right_pos`
  have hleft_all : ∀ u : Fin nT,
      let l := tLeftF[u.1]'(by rw [length_fixSentinelList _ (by rw [hinvF.len_tLeft]; wr_omega)]; exact u.2)
      l ≤ nT ∧
      (l < nT ↔ B.tree.ValidPos (pos u ++ [false])) ∧
      (∀ hl : l < nT, pos ⟨l, hl⟩ = pos u ++ [false]) := by
    intro u
    have hget_l : tLeftF[u.1]'(by rw [length_fixSentinelList _ (by rw [hinvF.len_tLeft]; wr_omega)]; exact u.2) =
        if stF.tLeft.getD u.1 0 = maxNodes then nT else stF.tLeft.getD u.1 0 :=
      getElem_fixSentinelList stF.tLeft (by rw [hinvF.len_tLeft]; wr_omega) u.2
    dsimp only; rw [hget_l]
    by_cases h1 : u.1 < D.k
    · let t : Fin D.k := ⟨u.1, h1⟩
      have hpu : pos u = B.bagPos t := hpos_bag' t rfl
      have hch := hattach_chain t
      rw [hpu]
      cases hat : B.attach t with
      | nil =>
        rw [hat, List.map_nil] at hch
        change stF.tLeft.getD t.1 0 = maxNodes at hch
        simp only [show u.1 = t.1 from rfl, hch, ↓reduceIte, le_refl, lt_self_iff_false, false_iff,
          IsEmpty.forall_iff, and_true, true_and]
        intro hv
        have := (validPos_subtreeAt B.tree (B.bagPos t) [false]).mpr hv
        rw [B.subtreeAt_bagPos t, B.buildBagTree_unfold t, hat] at this
        simp [BagEncoding.attachChain] at this
      | cons item rest =>
        rw [hat, List.map_cons] at hch
        obtain ⟨hhead, _, _⟩ := hch
        have hnode_lt : itemNode item < nT := by
          cases item with
          | vert v => have := hinvC.vertNode_range v (hall_vis v); dsimp only [itemNode]; wr_omega
          | edge e => have := e.2; dsimp only [itemNode]; wr_omega
        have hne_max : stF.tLeft.getD u.1 0 ≠ maxNodes := by
          change stF.tLeft.getD t.1 0 ≠ maxNodes; rw [hhead]; wr_omega
        rw [if_neg hne_max]
        have hhead' : stF.tLeft.getD u.1 0 = itemNode item := hhead
        rw [hhead']
        refine ⟨by wr_omega, ⟨fun _ => ?_, fun _ => hnode_lt⟩, fun _ => ?_⟩
        · rw [← validPos_subtreeAt, B.subtreeAt_bagPos t, B.buildBagTree_unfold t, hat]
          simp [BagEncoding.attachChain]
        · cases item with
          | vert v =>
            have hmem : AttachItem.vert v ∈ B.attach t := by rw [hat]; exact List.mem_cons_self ..
            have hbt : B.birth v = t := (B.attach_vert_iff t v).mp hmem
            have hidx0 : BagEncoding.idxOf (AttachItem.vert v) (B.attach t) = 0 := by
              rw [hat]; simp [BagEncoding.idxOf]
            simpa [itemNode, BagEncoding.vertPos, hbt, hidx0] using hpos_vert v
          | edge e =>
            have hmem : AttachItem.edge e ∈ B.attach t := by rw [hat]; exact List.mem_cons_self ..
            have hot : B.owner e = t := (B.attach_edge_iff t e).mp hmem
            have hidx0 : BagEncoding.idxOf (AttachItem.edge e) (B.attach t) = 0 := by
              rw [hat]; simp [BagEncoding.idxOf]
            simpa [itemNode, BagEncoding.edgePos, hot, hidx0] using hpos_edge e
    · by_cases h2 : u.1 < D.k + L.graph.n + L.graph.m
      · -- Attachment node (vert or edge)
        have hex_item : ∃ (t : Fin D.k) (item : AttachItem L.graph),
            item ∈ B.attach t ∧ itemNode item = u.1 ∧
            pos u = B.bagPos t ++ false :: List.replicate (BagEncoding.idxOf item (B.attach t)) false := by
          by_cases hv : u.1 < D.k + L.graph.n
          · let v := (hvn_surj u.1 (by wr_omega) hv).choose
            have hvu : stC.vertNode.getD v.1 0 = u.1 := (hvn_surj u.1 (by wr_omega) hv).choose_spec
            exact ⟨B.birth v, .vert v, (B.attach_vert_iff _ _).mpr rfl, hvu, hpos_vert' v hvu.symm⟩
          · let e : Fin L.graph.m := ⟨u.1 - (D.k + L.graph.n), by wr_omega⟩
            have heu : D.k + L.graph.n + e.1 = u.1 := by simp [e]; wr_omega
            exact ⟨B.owner e, .edge e, (B.attach_edge_iff _ _).mpr rfl, heu, hpos_edge' e heu.symm⟩
        obtain ⟨t, item, hmem, hnode_eq, hpu⟩ := hex_item
        wr_set idx := BagEncoding.idxOf item (B.attach t)
        have hidx_lt : idx < (B.attach t).length := BagEncoding.idxOf_lt hmem
        have hget_item : (B.attach t)[idx]'hidx_lt = item := BagEncoding.getElem_idxOf hmem
        have hch := hattach_chain t
        have hch_i := isLeftChain_getElem hch (i := idx) (by simp [hidx_lt])
        simp only [List.getElem_map, hget_item, hnode_eq] at hch_i
        by_cases hnext : idx + 1 < (B.attach t).length
        · have hnext_eq := hch_i.1 (by simp [hnext])
          wr_set item' := (B.attach t)[idx + 1]'hnext
          have hnode'_lt : itemNode item' < nT := by
            cases item' with
            | vert v => have := hinvC.vertNode_range v (hall_vis v); dsimp only [itemNode]; wr_omega
            | edge e => have := e.2; dsimp only [itemNode]; wr_omega
          rw [hnext_eq, if_neg (by wr_omega)]
          refine ⟨by wr_omega, ⟨fun _ => ?_, fun _ => hnode'_lt⟩, fun _ => ?_⟩
          · rw [hpu, List.append_assoc, ← validPos_subtreeAt, B.subtreeAt_bagPos t, B.buildBagTree_unfold t]
            simp only [List.cons_append, BTree.validPos_node_false, B.attachChain_validPos_iff]
            exact ⟨idx + 1, hnext, by simp [List.replicate_succ']⟩
          · have hidx' : BagEncoding.idxOf item' (B.attach t) = idx + 1 :=
              BagEncoding.idxOf_getElem (B.attach_nodup t) hnext
            have hmem' : item' ∈ B.attach t := List.getElem_mem hnext
            cases hitem' : (B.attach t)[idx + 1]'hnext with
            | vert v =>
              have hmem'' : AttachItem.vert v ∈ B.attach t := hitem' ▸ hmem'
              have hidx'' : BagEncoding.idxOf (AttachItem.vert v) (B.attach t) = idx + 1 := hitem' ▸ hidx'
              have hbt := (B.attach_vert_iff t v).mp hmem''
              rw [hpu, List.append_assoc]
              simpa [item', hitem', itemNode, BagEncoding.vertPos, hbt, hidx'', List.replicate_succ'] using hpos_vert v
            | edge e =>
              have hmem'' : AttachItem.edge e ∈ B.attach t := hitem' ▸ hmem'
              have hidx'' : BagEncoding.idxOf (AttachItem.edge e) (B.attach t) = idx + 1 := hitem' ▸ hidx'
              have hot := (B.attach_edge_iff t e).mp hmem''
              rw [hpu, List.append_assoc]
              simpa [item', hitem', itemNode, BagEncoding.edgePos, hot, hidx'', List.replicate_succ'] using hpos_edge e
        · have hlast_eq := hch_i.2 (by simp; wr_omega)
          rw [hlast_eq, if_pos rfl]
          refine ⟨le_rfl, ⟨fun h => by wr_omega, fun hv => ?_⟩, fun h => by wr_omega⟩
          rw [hpu, List.append_assoc, ← validPos_subtreeAt, B.subtreeAt_bagPos t, B.buildBagTree_unfold t] at hv
          simp only [List.cons_append, BTree.validPos_node_false, B.attachChain_validPos_iff] at hv
          obtain ⟨j, hj, heq⟩ := hv
          have := congrArg List.length heq; simp at this; wr_omega
      · -- Glue node!
        have hp := hinvF.glues_cover u.1 (by simp [stF0, hnxtE]; wr_omega) u.2
        wr_set p := hp.choose
        have hmem : u.1 ∈ gsF p := hp.choose_spec
        wr_set j := BagEncoding.idxOf u.1 (gsF p)
        have hj : j < (gsF p).length := BagEncoding.idxOf_lt hmem
        have hget_g : (gsF p)[j]'hj = u.1 := BagEncoding.getElem_idxOf hmem
        have hch := hinvF.comb_chain p
        have hg_spec := isCombChain_getElem hch hj
        have hcl_len : (gsF p).length = (csF p).length - 1 := isCombChain_length hch
        rw [hget_g] at hg_spec
        have hjc : j < (csF p).length := by wr_omega
        wr_set c := (csF p)[j]'hjc
        have hl_eq : stF.tLeft.getD u.1 0 = c.1 := hg_spec.2.2.2.2.1
        rw [hl_eq, if_neg (by have := c.2; wr_omega)]
        have hpu : pos u = B.bagPos p ++ true :: List.replicate j true := hpos_glue' p j hj hget_g.symm
        have hc_mem : c ∈ B.children p := List.getElem_mem hjc
        have ⟨hcr, hcp⟩ := (B.children_mem_iff p c).mp hc_mem
        have hstep_c : B.bagPos c = pos u ++ [false] := by
          rw [B.bagPos_step hcr, hcp, BagEncoding.idxOf_getElem (B.children_nodup p) hjc,
            BagEncoding.combStep_eq_lt (by wr_omega : j + 1 < (csF p).length), hpu]
          simp [List.append_assoc]
        refine ⟨by have := c.2; wr_omega, ⟨fun _ => ?_, fun _ => by have := c.2; wr_omega⟩, fun _ => ?_⟩
        · rw [← hstep_c]
          exact BTree.validPos_of_labelAt?_eq_some (B.labelAt?_bagPos c)
        · rw [← hstep_c]; exact hpos_bag c
  have hright_all : ∀ u : Fin nT,
      let r := tRightF[u.1]'(by rw [length_fixSentinelList _ (by rw [hinvF.len_tRight]; wr_omega)]; exact u.2)
      r ≤ nT ∧
      (r < nT ↔ B.tree.ValidPos (pos u ++ [true])) ∧
      (∀ hr : r < nT, pos ⟨r, hr⟩ = pos u ++ [true]) := by
    intro u
    have hget_r : tRightF[u.1]'(by rw [length_fixSentinelList _ (by rw [hinvF.len_tRight]; wr_omega)]; exact u.2) =
        if stF.tRight.getD u.1 0 = maxNodes then nT else stF.tRight.getD u.1 0 :=
      getElem_fixSentinelList stF.tRight (by rw [hinvF.len_tRight]; wr_omega) u.2
    dsimp only; rw [hget_r]
    by_cases h1 : u.1 < D.k
    · let t : Fin D.k := ⟨u.1, h1⟩
      have hpu : pos u = B.bagPos t := hpos_bag' t rfl
      have hch : IsCombChain stF.tLabel stF.tLeft stF.tRight (3 ^ (k + 1)) maxNodes
          (stF.tRight.getD t.1 0) (csF t) (gsF t) := hinvF.comb_chain t
      rw [hpu]
      cases hcs : csF t with
      | nil =>
        rw [hcs] at hch
        change stF.tRight.getD u.1 0 = maxNodes ∧ gsF t = [] at hch
        rw [hch.1, if_pos rfl]
        refine ⟨le_rfl, ⟨fun h => by wr_omega, fun hv => ?_⟩, fun h => by wr_omega⟩
        rw [← validPos_subtreeAt, B.subtreeAt_bagPos t, B.buildBagTree_unfold t] at hv
        change (BagEncoding.buildComb k lv le ((csF t).map _)).ValidPos [] at hv
        rw [hcs] at hv
        simp only [List.map_nil, BagEncoding.buildComb] at hv
        exact False.elim (BTree.validPos_empty [] hv)
      | cons c rest =>
        cases rest with
        | nil =>
          rw [hcs] at hch
          have hr_eq : stF.tRight.getD u.1 0 = c.1 := hch.1
          rw [hr_eq, if_neg (by have := c.2; wr_omega)]
          have hc_mem : c ∈ B.children t := by change c ∈ csF t; rw [hcs]; exact List.mem_cons_self ..
          have ⟨hcr, hct⟩ := (B.children_mem_iff t c).mp hc_mem
          have hstep_c : B.bagPos c = B.bagPos t ++ [true] := by
            rw [B.bagPos_step hcr, hct]
            change B.bagPos t ++ [true] ++ BagEncoding.combStep (csF t).length (BagEncoding.idxOf c (csF t)) = _
            rw [hcs]; simp [BagEncoding.combStep]
          refine ⟨by have := c.2; wr_omega, ⟨fun _ => ?_, fun _ => by have := c.2; wr_omega⟩, fun _ => ?_⟩
          · rw [← hstep_c]; exact BTree.validPos_of_labelAt?_eq_some (B.labelAt?_bagPos c)
          · rw [← hstep_c]; exact hpos_bag c
        | cons c₂ rest' =>
          rw [hcs] at hch
          obtain ⟨g, gs', hge, hhead, _, _, _, _, _, _⟩ := hch
          have hg_lt : g < nT := (hinvF.gs_range t g (by change g ∈ gsF t; rw [hge]; exact List.mem_cons_self ..)).2
          have hr_eq : stF.tRight.getD u.1 0 = g := hhead
          rw [hr_eq, if_neg (by wr_omega)]
          have hpos_g : pos ⟨g, hg_lt⟩ = B.bagPos t ++ [true] := by
            have h0 : 0 < (gsF t).length := by rw [hge]; simp
            have hge0 : (gsF t)[0]'h0 = g := by simp [hge]
            exact hpos_glue' t 0 h0 hge0.symm
          refine ⟨by wr_omega, ⟨fun _ => ?_, fun _ => hg_lt⟩, fun _ => hpos_g⟩
          rw [← hpos_g]
          obtain ⟨_, hlab⟩ := hlabel_eq ⟨g, hg_lt⟩
          exact BTree.validPos_of_labelAt?_eq_some hlab
    · by_cases h2 : u.1 < D.k + L.graph.n + L.graph.m
      · -- Attachment node: right child is always empty!
        have hr_max : stF.tRight.getD u.1 0 = maxNodes :=
          hinvF.tRight_attach u.1 (by wr_omega) (by simp [stF0, hnxtE]; wr_omega)
        rw [hr_max, if_pos rfl]
        refine ⟨le_rfl, ⟨fun h => by wr_omega, fun hv => ?_⟩, fun h => by wr_omega⟩
        by_cases h2' : u.1 < D.k + L.graph.n
        · let v := (hvn_surj u.1 (by wr_omega) h2').choose
          have hvu := (hvn_surj u.1 (by wr_omega) h2').choose_spec
          have hpu : pos u = B.vertPos v := hpos_vert' v hvu.symm
          rw [hpu, BagEncoding.vertPos, List.append_assoc, ← validPos_subtreeAt,
            B.subtreeAt_bagPos, B.buildBagTree_unfold] at hv
          simp only [List.cons_append, BTree.validPos_node_false, B.attachChain_validPos_iff] at hv
          obtain ⟨i, _, heq⟩ := hv
          have hmem_t : true ∈ List.replicate i false := by rw [← heq]; simp
          simp at hmem_t
        · let e : Fin L.graph.m := ⟨u.1 - (D.k + L.graph.n), by wr_omega⟩
          have heu : D.k + L.graph.n + e.1 = u.1 := by simp [e]; wr_omega
          have hpu : pos u = B.edgePos e := hpos_edge' e heu.symm
          rw [hpu, BagEncoding.edgePos, List.append_assoc, ← validPos_subtreeAt,
            B.subtreeAt_bagPos, B.buildBagTree_unfold] at hv
          simp only [List.cons_append, BTree.validPos_node_false, B.attachChain_validPos_iff] at hv
          obtain ⟨i, _, heq⟩ := hv
          have hmem_t : true ∈ List.replicate i false := by rw [← heq]; simp
          simp at hmem_t
      · -- Glue node!
        have hp := hinvF.glues_cover u.1 (by simp [stF0, hnxtE]; wr_omega) u.2
        wr_set p := hp.choose
        have hmem : u.1 ∈ gsF p := hp.choose_spec
        wr_set j := BagEncoding.idxOf u.1 (gsF p)
        have hj : j < (gsF p).length := BagEncoding.idxOf_lt hmem
        have hget_g : (gsF p)[j]'hj = u.1 := BagEncoding.getElem_idxOf hmem
        have hch := hinvF.comb_chain p
        have hg_spec := isCombChain_getElem hch hj
        have hcl_len : (gsF p).length = (csF p).length - 1 := isCombChain_length hch
        rw [hget_g] at hg_spec
        have hpu : pos u = B.bagPos p ++ true :: List.replicate j true := hpos_glue' p j hj hget_g.symm
        by_cases hj1 : j + 1 < (gsF p).length
        · have hr_eq : stF.tRight.getD u.1 0 = (gsF p)[j + 1]'hj1 := hg_spec.2.2.2.2.2.1 hj1
          have hg1_lt : (gsF p)[j + 1]'hj1 < nT := (hinvF.gs_range p _ (List.getElem_mem hj1)).2
          rw [hr_eq, if_neg (by wr_omega)]
          have hpos_g1 : pos ⟨(gsF p)[j + 1]'hj1, hg1_lt⟩ = pos u ++ [true] := by
            rw [hpos_glue p (j + 1) hj1, hpu, List.append_assoc, List.cons_append, List.replicate_succ']
          refine ⟨by wr_omega, ⟨fun _ => ?_, fun _ => hg1_lt⟩, fun _ => hpos_g1⟩
          rw [← hpos_g1]
          obtain ⟨_, hlab⟩ := hlabel_eq ⟨(gsF p)[j + 1]'hj1, hg1_lt⟩
          exact BTree.validPos_of_labelAt?_eq_some hlab
        · have hlast : j + 1 = (gsF p).length := by wr_omega
          have hcl_pos : 0 < (csF p).length := by wr_omega
          have hlast_idx : (csF p).length - 1 < (csF p).length := by wr_omega
          wr_set c := (csF p)[(csF p).length - 1]'hlast_idx
          have hr_eq : stF.tRight.getD u.1 0 = c.1 := hg_spec.2.2.2.2.2.2 hlast
          rw [hr_eq, if_neg (by have := c.2; wr_omega)]
          have hc_mem : c ∈ B.children p := List.getElem_mem hlast_idx
          have ⟨hcr, hcp⟩ := (B.children_mem_iff p c).mp hc_mem
          have hstep_c : B.bagPos c = pos u ++ [true] := by
            rw [B.bagPos_step hcr, hcp, BagEncoding.idxOf_getElem (B.children_nodup p) hlast_idx,
              BagEncoding.combStep_eq_last hcl_pos, hpu, List.append_assoc]
            have hrep : List.replicate ((csF p).length - 1) true = List.replicate j true ++ [true] := by
              rw [← List.replicate_succ']; congr 1; wr_omega
            rw [hrep]; simp [List.append_assoc]
          refine ⟨by have := c.2; wr_omega, ⟨fun _ => ?_, fun _ => by have := c.2; wr_omega⟩, fun _ => ?_⟩
          · rw [← hstep_c]; exact BTree.validPos_of_labelAt?_eq_some (B.labelAt?_bagPos c)
          · rw [← hstep_c]; exact hpos_bag c
  -- Prove `pos_inj` using label class disjointness + `bagPos_inj`/`vertPos_inj`/`edgePos_inj` + left child of glue!
  have hpos_inj : Function.Injective pos := by
    intro u₁ u₂ heq
    have hlab1 := (hlabel_eq u₁).2
    have hlab2 := (hlabel_eq u₂).2
    have hlab_eq : B.tree.labelAt? (pos u₁) = B.tree.labelAt? (pos u₂) := congrArg B.tree.labelAt? heq
    by_cases ha1 : u₁.1 < D.k <;> by_cases ha2 : u₂.1 < D.k
    · have hp1 : pos u₁ = B.bagPos ⟨u₁.1, ha1⟩ := hpos_bag' ⟨u₁.1, ha1⟩ rfl
      have hp2 : pos u₂ = B.bagPos ⟨u₂.1, ha2⟩ := hpos_bag' ⟨u₂.1, ha2⟩ rfl
      have hfin := B.bagPos_inj (hp1.symm.trans (heq.trans hp2))
      exact Fin.ext (congrArg (Fin.val : Fin D.k → ℕ) hfin)
    · exfalso
      have hp1 : pos u₁ = B.bagPos ⟨u₁.1, ha1⟩ := hpos_bag' ⟨u₁.1, ha1⟩ rfl
      rw [hp1, B.labelAt?_bagPos] at hlab_eq
      by_cases hb2 : u₂.1 < D.k + L.graph.n
      · let v := (hvn_surj u₂.1 (by wr_omega) hb2).choose
        have hvu := (hvn_surj u₂.1 (by wr_omega) hb2).choose_spec
        have hp2 : pos u₂ = B.vertPos v := hpos_vert' v hvu.symm
        rw [hp2, B.labelAt?_vertPos] at hlab_eq
        have := Option.some.inj hlab_eq
        have h := congrArg (isBagCode k lv le) this; simp [BagEncoding.itemCode] at h
      · by_cases hc2 : u₂.1 < D.k + L.graph.n + L.graph.m
        · let e : Fin L.graph.m := ⟨u₂.1 - (D.k + L.graph.n), by wr_omega⟩
          have hp2 : pos u₂ = B.edgePos e := hpos_edge' e (by simp [e]; wr_omega)
          rw [hp2, B.labelAt?_edgePos] at hlab_eq
          have := Option.some.inj hlab_eq
          have h := congrArg (isBagCode k lv le) this; simp [BagEncoding.itemCode] at h
        · have hp_g := hinvF.glues_cover u₂.1 (by simp [stF0, hnxtE]; wr_omega) u₂.2
          have hgl := isCombChain_getElem (hinvF.comb_chain hp_g.choose) (BagEncoding.idxOf_lt hp_g.choose_spec)
          rw [BagEncoding.getElem_idxOf hp_g.choose_spec] at hgl
          have hv2 : tLabelF[u₂.1]'(by simp [tLabelF, hinvF.len_tLabel]; wr_omega) = 3 ^ (k + 1) := by
            simp only [tLabelF, List.getElem_take]
            rw [← List.getD_eq_getElem stF.tLabel 0 (by rw [hinvF.len_tLabel]; wr_omega)]
            exact hgl.2.2.2.1
          rw [hlab2] at hlab_eq
          have hval := congrArg Fin.val (Option.some.inj hlab_eq)
          simp only [codeBag] at hval
          have := packTernary_lt (B.bagState ⟨u₁.1, ha1⟩); wr_omega
    · exfalso
      have hp2 : pos u₂ = B.bagPos ⟨u₂.1, ha2⟩ := hpos_bag' ⟨u₂.1, ha2⟩ rfl
      rw [hp2, B.labelAt?_bagPos] at hlab_eq
      by_cases hb1 : u₁.1 < D.k + L.graph.n
      · let v := (hvn_surj u₁.1 (by wr_omega) hb1).choose
        have hvu := (hvn_surj u₁.1 (by wr_omega) hb1).choose_spec
        have hp1 : pos u₁ = B.vertPos v := hpos_vert' v hvu.symm
        rw [hp1, B.labelAt?_vertPos] at hlab_eq
        have := Option.some.inj hlab_eq
        have h := congrArg (isBagCode k lv le) this; simp [BagEncoding.itemCode] at h
      · by_cases hc1 : u₁.1 < D.k + L.graph.n + L.graph.m
        · let e : Fin L.graph.m := ⟨u₁.1 - (D.k + L.graph.n), by wr_omega⟩
          have hp1 : pos u₁ = B.edgePos e := hpos_edge' e (by simp [e]; wr_omega)
          rw [hp1, B.labelAt?_edgePos] at hlab_eq
          have := Option.some.inj hlab_eq
          have h := congrArg (isBagCode k lv le) this; simp [BagEncoding.itemCode] at h
        · have hp_g := hinvF.glues_cover u₁.1 (by simp [stF0, hnxtE]; wr_omega) u₁.2
          have hgl := isCombChain_getElem (hinvF.comb_chain hp_g.choose) (BagEncoding.idxOf_lt hp_g.choose_spec)
          rw [BagEncoding.getElem_idxOf hp_g.choose_spec] at hgl
          have hv1 : tLabelF[u₁.1]'(by simp [tLabelF, hinvF.len_tLabel]; wr_omega) = 3 ^ (k + 1) := by
            simp only [tLabelF, List.getElem_take]
            rw [← List.getD_eq_getElem stF.tLabel 0 (by rw [hinvF.len_tLabel]; wr_omega)]
            exact hgl.2.2.2.1
          rw [hlab1] at hlab_eq
          have hval := congrArg Fin.val (Option.some.inj hlab_eq)
          simp only [codeBag] at hval
          have := packTernary_lt (B.bagState ⟨u₂.1, ha2⟩); wr_omega
    · by_cases hb1 : u₁.1 < D.k + L.graph.n <;> by_cases hb2 : u₂.1 < D.k + L.graph.n
      · let v₁ := (hvn_surj u₁.1 (by wr_omega) hb1).choose
        let v₂ := (hvn_surj u₂.1 (by wr_omega) hb2).choose
        have hv1 : stC.vertNode.getD v₁.1 0 = u₁.1 := (hvn_surj u₁.1 (by wr_omega) hb1).choose_spec
        have hv2 : stC.vertNode.getD v₂.1 0 = u₂.1 := (hvn_surj u₂.1 (by wr_omega) hb2).choose_spec
        have hp1 : pos u₁ = B.vertPos v₁ := hpos_vert' v₁ hv1.symm
        have hp2 : pos u₂ = B.vertPos v₂ := hpos_vert' v₂ hv2.symm
        have hveq : v₁ = v₂ := B.vertPos_inj (hp1.symm.trans (heq.trans hp2))
        exact Fin.ext (hv1.symm.trans (by rw [hveq]; exact hv2))
      · exfalso
        let v₁ := (hvn_surj u₁.1 (by wr_omega) hb1).choose
        have hv1 := (hvn_surj u₁.1 (by wr_omega) hb1).choose_spec
        have hp1 : pos u₁ = B.vertPos v₁ := hpos_vert' v₁ hv1.symm
        rw [hp1, B.labelAt?_vertPos] at hlab_eq
        by_cases hc2 : u₂.1 < D.k + L.graph.n + L.graph.m
        · let e : Fin L.graph.m := ⟨u₂.1 - (D.k + L.graph.n), by wr_omega⟩
          have hp2 : pos u₂ = B.edgePos e := hpos_edge' e (by simp [e]; wr_omega)
          rw [hp2, B.labelAt?_edgePos] at hlab_eq
          have := Option.some.inj hlab_eq
          have h := congrArg (isVertCode k lv le) this; simp [BagEncoding.itemCode] at h
        · have hp_g := hinvF.glues_cover u₂.1 (by simp [stF0, hnxtE]; wr_omega) u₂.2
          have hgl := isCombChain_getElem (hinvF.comb_chain hp_g.choose) (BagEncoding.idxOf_lt hp_g.choose_spec)
          rw [BagEncoding.getElem_idxOf hp_g.choose_spec] at hgl
          have hv2 : tLabelF[u₂.1]'(by simp [tLabelF, hinvF.len_tLabel]; wr_omega) = 3 ^ (k + 1) := by
            simp only [tLabelF, List.getElem_take]
            rw [← List.getD_eq_getElem stF.tLabel 0 (by rw [hinvF.len_tLabel]; wr_omega)]
            exact hgl.2.2.2.1
          rw [hlab2] at hlab_eq
          have hval := congrArg Fin.val (Option.some.inj hlab_eq)
          simp [BagEncoding.itemCode, codeVert] at hval; wr_omega
      · exfalso
        let v₂ := (hvn_surj u₂.1 (by wr_omega) hb2).choose
        have hv2 := (hvn_surj u₂.1 (by wr_omega) hb2).choose_spec
        have hp2 : pos u₂ = B.vertPos v₂ := hpos_vert' v₂ hv2.symm
        rw [hp2, B.labelAt?_vertPos] at hlab_eq
        by_cases hc1 : u₁.1 < D.k + L.graph.n + L.graph.m
        · let e : Fin L.graph.m := ⟨u₁.1 - (D.k + L.graph.n), by wr_omega⟩
          have hp1 : pos u₁ = B.edgePos e := hpos_edge' e (by simp [e]; wr_omega)
          rw [hp1, B.labelAt?_edgePos] at hlab_eq
          have := Option.some.inj hlab_eq
          have h := congrArg (isVertCode k lv le) this; simp [BagEncoding.itemCode] at h
        · have hp_g := hinvF.glues_cover u₁.1 (by simp [stF0, hnxtE]; wr_omega) u₁.2
          have hgl := isCombChain_getElem (hinvF.comb_chain hp_g.choose) (BagEncoding.idxOf_lt hp_g.choose_spec)
          rw [BagEncoding.getElem_idxOf hp_g.choose_spec] at hgl
          have hv1 : tLabelF[u₁.1]'(by simp [tLabelF, hinvF.len_tLabel]; wr_omega) = 3 ^ (k + 1) := by
            simp only [tLabelF, List.getElem_take]
            rw [← List.getD_eq_getElem stF.tLabel 0 (by rw [hinvF.len_tLabel]; wr_omega)]
            exact hgl.2.2.2.1
          rw [hlab1] at hlab_eq
          have hval := congrArg Fin.val (Option.some.inj hlab_eq)
          simp [BagEncoding.itemCode, codeVert] at hval; wr_omega
      · by_cases hc1 : u₁.1 < D.k + L.graph.n + L.graph.m <;> by_cases hc2 : u₂.1 < D.k + L.graph.n + L.graph.m
        · let e₁ : Fin L.graph.m := ⟨u₁.1 - (D.k + L.graph.n), by wr_omega⟩
          let e₂ : Fin L.graph.m := ⟨u₂.1 - (D.k + L.graph.n), by wr_omega⟩
          have hp1 : pos u₁ = B.edgePos e₁ := hpos_edge' e₁ (by simp [e₁]; wr_omega)
          have hp2 : pos u₂ = B.edgePos e₂ := hpos_edge' e₂ (by simp [e₂]; wr_omega)
          have he_eq := B.edgePos_inj (hp1.symm.trans (heq.trans hp2))
          have := congrArg Fin.val he_eq; simp [e₁, e₂] at this; exact Fin.ext (by wr_omega)
        · exfalso
          let e₁ : Fin L.graph.m := ⟨u₁.1 - (D.k + L.graph.n), by wr_omega⟩
          have hp1 : pos u₁ = B.edgePos e₁ := hpos_edge' e₁ (by simp [e₁]; wr_omega)
          rw [hp1, B.labelAt?_edgePos] at hlab_eq
          have hp_g := hinvF.glues_cover u₂.1 (by simp [stF0, hnxtE]; wr_omega) u₂.2
          have hgl := isCombChain_getElem (hinvF.comb_chain hp_g.choose) (BagEncoding.idxOf_lt hp_g.choose_spec)
          rw [BagEncoding.getElem_idxOf hp_g.choose_spec] at hgl
          have hv2 : tLabelF[u₂.1]'(by simp [tLabelF, hinvF.len_tLabel]; wr_omega) = 3 ^ (k + 1) := by
            simp only [tLabelF, List.getElem_take]
            rw [← List.getD_eq_getElem stF.tLabel 0 (by rw [hinvF.len_tLabel]; wr_omega)]
            exact hgl.2.2.2.1
          rw [hlab2] at hlab_eq
          have hval := congrArg Fin.val (Option.some.inj hlab_eq)
          simp [BagEncoding.itemCode, codeEdge] at hval; wr_omega
        · exfalso
          let e₂ : Fin L.graph.m := ⟨u₂.1 - (D.k + L.graph.n), by wr_omega⟩
          have hp2 : pos u₂ = B.edgePos e₂ := hpos_edge' e₂ (by simp [e₂]; wr_omega)
          rw [hp2, B.labelAt?_edgePos] at hlab_eq
          have hp_g := hinvF.glues_cover u₁.1 (by simp [stF0, hnxtE]; wr_omega) u₁.2
          have hgl := isCombChain_getElem (hinvF.comb_chain hp_g.choose) (BagEncoding.idxOf_lt hp_g.choose_spec)
          rw [BagEncoding.getElem_idxOf hp_g.choose_spec] at hgl
          have hv1 : tLabelF[u₁.1]'(by simp [tLabelF, hinvF.len_tLabel]; wr_omega) = 3 ^ (k + 1) := by
            simp only [tLabelF, List.getElem_take]
            rw [← List.getD_eq_getElem stF.tLabel 0 (by rw [hinvF.len_tLabel]; wr_omega)]
            exact hgl.2.2.2.1
          rw [hlab1] at hlab_eq
          have hval := congrArg Fin.val (Option.some.inj hlab_eq)
          simp [BagEncoding.itemCode, codeEdge] at hval; wr_omega
        · -- Both glue nodes! Compare their left children (which are distinct bag positions!).
          have hp1 := hinvF.glues_cover u₁.1 (by simp [stF0, hnxtE]; wr_omega) u₁.2
          have hp2 := hinvF.glues_cover u₂.1 (by simp [stF0, hnxtE]; wr_omega) u₂.2
          wr_set p₁ := hp1.choose; wr_set p₂ := hp2.choose
          have hmem1 : u₁.1 ∈ gsF p₁ := hp1.choose_spec
          have hmem2 : u₂.1 ∈ gsF p₂ := hp2.choose_spec
          wr_set j₁ := BagEncoding.idxOf u₁.1 (gsF p₁); wr_set j₂ := BagEncoding.idxOf u₂.1 (gsF p₂)
          have hj1 : j₁ < (gsF p₁).length := BagEncoding.idxOf_lt hmem1
          have hj2 : j₂ < (gsF p₂).length := BagEncoding.idxOf_lt hmem2
          have hlen1 : (gsF p₁).length = (csF p₁).length - 1 := isCombChain_length (hinvF.comb_chain p₁)
          have hlen2 : (gsF p₂).length = (csF p₂).length - 1 := isCombChain_length (hinvF.comb_chain p₂)
          have hj1c : j₁ < (csF p₁).length := by wr_omega
          have hj2c : j₂ < (csF p₂).length := by wr_omega
          wr_set c₁ := (csF p₁)[j₁]'hj1c; wr_set c₂ := (csF p₂)[j₂]'hj2c
          have hleft_g1 : pos u₁ ++ [false] = B.bagPos c₁ := by
            have hgl := isCombChain_getElem (hinvF.comb_chain p₁) hj1
            rw [BagEncoding.getElem_idxOf hmem1] at hgl
            have hl1 := (hleft_all u₁).2.2
            have hget_l1 : tLeftF[u₁.1]'(by rw [length_fixSentinelList _ (by rw [hinvF.len_tLeft]; wr_omega)]; exact u₁.2) = c₁.1 := by
              rw [getElem_fixSentinelList stF.tLeft (by rw [hinvF.len_tLeft]; wr_omega) u₁.2, hgl.2.2.2.2.1,
                if_neg (by have := c₁.2; wr_omega)]
            have hpos_l1 := hl1 (by rw [hget_l1]; have := c₁.2; wr_omega)
            rw [← hpos_l1]
            exact hpos_bag' c₁ hget_l1
          have hleft_g2 : pos u₂ ++ [false] = B.bagPos c₂ := by
            have hgl := isCombChain_getElem (hinvF.comb_chain p₂) hj2
            rw [BagEncoding.getElem_idxOf hmem2] at hgl
            have hl2 := (hleft_all u₂).2.2
            have hget_l2 : tLeftF[u₂.1]'(by rw [length_fixSentinelList _ (by rw [hinvF.len_tLeft]; wr_omega)]; exact u₂.2) = c₂.1 := by
              rw [getElem_fixSentinelList stF.tLeft (by rw [hinvF.len_tLeft]; wr_omega) u₂.2, hgl.2.2.2.2.1,
                if_neg (by have := c₂.2; wr_omega)]
            have hpos_l2 := hl2 (by rw [hget_l2]; have := c₂.2; wr_omega)
            rw [← hpos_l2]
            exact hpos_bag' c₂ hget_l2
          have hc_eq : c₁ = c₂ := B.bagPos_inj (hleft_g1.symm.trans (by rw [heq, hleft_g2]))
          have hp_eq : p₁ = p₂ := by
            have h1 := ((B.children_mem_iff p₁ c₁).mp (List.getElem_mem hj1c)).2
            have h2 := ((B.children_mem_iff p₂ c₂).mp (List.getElem_mem hj2c)).2
            rw [← h1, ← h2, hc_eq]
          have hj_eq : j₁ = j₂ := by
            have h1 := BagEncoding.idxOf_getElem (hinvF.cs_nodup p₁) hj1c
            have h2 := BagEncoding.idxOf_getElem (hinvF.cs_nodup p₂) hj2c
            change BagEncoding.idxOf c₁ (csF p₁) = j₁ at h1
            change BagEncoding.idxOf c₂ (csF p₂) = j₂ at h2
            rw [← h1, ← h2, hc_eq, hp_eq]
          have hg1 : (gsF p₁)[j₁]'hj1 = u₁.1 := BagEncoding.getElem_idxOf hmem1
          have hg2 : (gsF p₂)[j₂]'hj2 = u₂.1 := BagEncoding.getElem_idxOf hmem2
          have hu_eq : u₁.1 = u₂.1 := by
            have hd1 := List.getD_eq_getElem (gsF p₁) 0 hj1
            have hd2 := List.getD_eq_getElem (gsF p₂) 0 hj2
            rw [← hg1, ← hg2, ← hd1, ← hd2, hp_eq, hj_eq]
          exact Fin.ext hu_eq
  -- Prove `pos_surj`
  have hpos_surj : ∀ p, B.tree.ValidPos p → ∃ u : Fin nT, pos u = p := by
    intro p hp
    rcases B.tree_validPos_classify hp with ⟨t, rfl⟩ | hglue | ⟨t, i, hi, rfl⟩
    · exact ⟨⟨t.1, by wr_omega⟩, hpos_bag t⟩
    · obtain ⟨q, j, hj, rfl⟩ := glue_validPos_structure B hglue
      have hlen : (gsF q).length = (csF q).length - 1 := isCombChain_length (hinvF.comb_chain q)
      have hjg : j < (gsF q).length := by change j + 1 < (csF q).length at hj; wr_omega
      have hg_lt : (gsF q)[j]'hjg < nT := (hinvF.gs_range q _ (List.getElem_mem hjg)).2
      exact ⟨⟨(gsF q)[j]'hjg, hg_lt⟩, hpos_glue q j hjg⟩
    · have hidx := BagEncoding.idxOf_getElem (B.attach_nodup t) hi
      cases hitem : (B.attach t)[i]'hi with
      | vert v =>
        have hmem : AttachItem.vert v ∈ B.attach t := hitem ▸ List.getElem_mem hi
        have hbt : B.birth v = t := (B.attach_vert_iff t v).mp hmem
        have hv_lt : stC.vertNode.getD v.1 0 < nT := by
          have := hinvC.vertNode_range v (hall_vis v); wr_omega
        refine ⟨⟨stC.vertNode.getD v.1 0, hv_lt⟩, ?_⟩
        rw [hpos_vert v, BagEncoding.vertPos, hbt, ← hitem, hidx]
      | edge e =>
        have hmem : AttachItem.edge e ∈ B.attach t := hitem ▸ List.getElem_mem hi
        have hot : B.owner e = t := (B.attach_edge_iff t e).mp hmem
        have he_lt : D.k + L.graph.n + e.1 < nT := by have := e.2; wr_omega
        refine ⟨⟨D.k + L.graph.n + e.1, he_lt⟩, ?_⟩
        rw [hpos_edge e, BagEncoding.edgePos, hot, ← hitem, hidx]
  -- Assemble `AT : IsArrayTreeOf`!
  let AT : IsArrayTreeOf (treeAlphabetSize k lv le) nT tLabelF tLeftF tRightF B.tree :=
    { pos_N := hnT_pos
      len_label := by simp [tLabelF, hinvF.len_tLabel]; wr_omega
      len_left := length_fixSentinelList stF.tLeft (by rw [hinvF.len_tLeft]; wr_omega) maxNodes nT
      len_right := length_fixSentinelList stF.tRight (by rw [hinvF.len_tRight]; wr_omega) maxNodes nT
      pos := pos
      pos_root := by
        have := hpos_bag B.rooting.root
        simpa [TreeRooting.root, B.bagPos_root] using this
      pos_inj := hpos_inj
      pos_valid := fun u => BTree.validPos_of_labelAt?_eq_some (hlabel_eq u).2
      pos_surj := hpos_surj
      label_eq := hlabel_eq
      left_le := fun u => (hleft_all u).1
      right_le := fun u => (hright_all u).1
      left_iff := fun u => (hleft_all u).2.1
      left_pos := fun u hl => (hleft_all u).2.2 hl
      right_iff := fun u => (hright_all u).2.1
      right_pos := fun u hr => (hright_all u).2.2 hr }
  refine ⟨B, AT, ?_, ?_⟩
  · intro v
    have hv : stC.vertNode.getD v.1 0 < nT := by have := hinvC.vertNode_range v (hall_vis v); wr_omega
    exact ⟨hv, hpos_vert v⟩
  · intro e
    have he_eq : stE.edgeNode.getD e.1 0 = D.k + L.graph.n + e.1 := by
      have := hinvE.edgeNode_eq e e.2; simpa [stE0, hnxtC] using this
    have he : stE.edgeNode.getD e.1 0 < nT := by rw [he_eq]; have := e.2; wr_omega
    exact ⟨he, hpos_edge' e he_eq⟩

/-! ## Pure binary-tree edge emission and topological ordering (`IsTopOrder`) -/

/-- Parent-before-child permutation of `0 .. nT - 1` for a binary tree `(tLeft, tRight)`. -/
def IsTopOrder (nT : ℕ) (tLeft tRight tOrder : List ℕ) : Prop :=
  tOrder.length = nT ∧ tOrder.Nodup ∧ (∀ x ∈ tOrder, x < nT) ∧ (∀ u < nT, u ∈ tOrder) ∧
  ∀ (i j : ℕ) (hi : i < tOrder.length) (hj : j < tOrder.length),
    (tLeft.getD (tOrder[i]'hi) nT = tOrder[j]'hj ∨
     tRight.getD (tOrder[i]'hi) nT = tOrder[j]'hj) → i < j

/-- Directed parent→child edges emitted for node `u`. -/
def nodeChildEdges (nT : ℕ) (tLeft tRight : List ℕ) (u : ℕ) : List (ℕ × ℕ) :=
  (if tLeft.getD u nT < nT then [(u, tLeft.getD u nT)] else []) ++
  (if tRight.getD u nT < nT then [(u, tRight.getD u nT)] else [])

/-- Directed parent→child edges emitted for nodes `0 .. count - 1`. -/
def emitTreeEdgesList (nT : ℕ) (tLeft tRight : List ℕ) (count : ℕ) : List (ℕ × ℕ) :=
  (List.range count).flatMap (nodeChildEdges nT tLeft tRight)

theorem mem_emitTreeEdgesList {nT : ℕ} {tLeft tRight : List ℕ} {e : ℕ × ℕ} :
    e ∈ emitTreeEdgesList nT tLeft tRight nT ↔
      e.1 < nT ∧ e.2 < nT ∧ (tLeft.getD e.1 nT = e.2 ∨ tRight.getD e.1 nT = e.2) := by
  simp only [emitTreeEdgesList, List.mem_flatMap, List.mem_range, nodeChildEdges, List.mem_append]
  constructor
  · rintro ⟨u, hu, h1 | h2⟩
    · split_ifs at h1 with hl
      · simp only [List.mem_singleton] at h1; rw [h1]; exact ⟨hu, hl, Or.inl rfl⟩
      · cases h1
    · split_ifs at h2 with hr
      · simp only [List.mem_singleton] at h2; rw [h2]; exact ⟨hu, hr, Or.inr rfl⟩
      · cases h2
  · rintro ⟨h1, h2, hl | hr⟩
    · refine ⟨e.1, h1, Or.inl ?_⟩
      simp only [show tLeft.getD e.1 nT < nT by wr_omega, ↓reduceIte, List.mem_singleton]
      exact Prod.ext rfl hl.symm
    · refine ⟨e.1, h1, Or.inr ?_⟩
      simp only [show tRight.getD e.1 nT < nT by wr_omega, ↓reduceIte, List.mem_singleton]
      exact Prod.ext rfl hr.symm

private theorem mem_adjOf_iff (E : List (ℕ × ℕ)) (u v : ℕ) : v ∈ adjOf E u ↔ (u, v) ∈ E := by
  simp only [adjOf, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hm, rfl⟩, rfl⟩; exact hm
  · intro hm; exact ⟨(u, v), ⟨hm, rfl⟩, rfl⟩

/-- For any `IsArrayTreeOf`, `emitTreeEdgesList` has exactly `nT - 1` edges, and running BFS from
root `0` computes `(AT.pos u).length` for every node `u < nT`, so `targets nT (adjOf (depthPairs nT tDepth))`
satisfies `IsTopOrder nT tLeft tRight`. -/
theorem emitTreeEdges_and_bfs_spec {σ nT : ℕ} {tLabel tLeft tRight : List ℕ} {T : BTree (Fin σ)}
    (AT : IsArrayTreeOf σ nT tLabel tLeft tRight T) :
    let E := emitTreeEdgesList nT tLeft tRight nT
    E.length = nT - 1 ∧
    (∀ e ∈ E, e.1 < nT ∧ e.2 < nT) ∧
    ∀ (tDepth : List ℕ), BfsDist nT (adjOf E) 0 tDepth →
      (∀ u : Fin nT, tDepth.getD u.1 0 = (AT.pos u).length ∧ (AT.pos u).length < nT) ∧
      IsTopOrder nT tLeft tRight (targets nT (adjOf (depthPairs nT tDepth))) := by
  intro E
  have hE_lt : ∀ e ∈ E, e.1 < nT ∧ e.2 < nT := fun e he => by
    have := mem_emitTreeEdgesList.mp he; exact ⟨this.1, this.2.1⟩
  have hadj_iff : ∀ u v : ℕ, v ∈ adjOf E u ↔
      u < nT ∧ v < nT ∧ (tLeft.getD u nT = v ∨ tRight.getD u nT = v) := by
    intro u v
    rw [mem_adjOf_iff, mem_emitTreeEdgesList]
  -- Every edge `(u, v) ∈ E` satisfies `AT.pos v = AT.pos u ++ [false]` or `AT.pos u ++ [true]`!
  have hedge_pos : ∀ (u v : Fin nT), v.1 ∈ adjOf E u.1 →
      AT.pos v = AT.pos u ++ [false] ∨ AT.pos v = AT.pos u ++ [true] := by
    intro u v huv
    obtain ⟨_, _, hl | hr⟩ := (hadj_iff u.1 v.1).mp huv
    · rw [List.getD_eq_getElem _ _ (by rw [AT.len_left]; exact u.2)] at hl
      left
      have hlt : tLeft[u.1]'(AT.len_left ▸ u.2) < nT := by rw [hl]; exact v.2
      have hp := AT.left_pos u hlt
      convert hp using 2; exact Fin.ext hl.symm
    · rw [List.getD_eq_getElem _ _ (by rw [AT.len_right]; exact u.2)] at hr
      right
      have hlt : tRight[u.1]'(AT.len_right ▸ u.2) < nT := by rw [hr]; exact v.2
      have hp := AT.right_pos u hlt
      convert hp using 2; exact Fin.ext hr.symm
  -- Every `Std.Path (adjOf E) 0 u k` has `k = (AT.pos u).length`!
  have hpath_len : ∀ (u : Fin nT) (k : ℕ), WordRAM.Std.Path (adjOf E) 0 u.1 k → k = (AT.pos u).length := by
    intro u k hp
    suffices ∀ (v k : ℕ), WordRAM.Std.Path (adjOf E) 0 v k → ∀ (hv : v < nT), k = (AT.pos ⟨v, hv⟩).length from
      this u.1 k hp u.2
    intro v k hp
    induction hp with
    | refl => intro _; rw [AT.pos_root]; rfl
    | @step x y len hpx hxy ih =>
      intro hy
      have hx : x < nT := ((hadj_iff x y).mp hxy).1
      have hstep := hedge_pos ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have hih := ih hx
      rcases hstep with h | h <;> (have := congrArg List.length h; simp at this; wr_omega)
  -- Every node `u : Fin nT` has a `Std.Path (adjOf E) 0 u.1 (AT.pos u).length`!
  have hex_path : ∀ (u : Fin nT), WordRAM.Std.Path (adjOf E) 0 u.1 (AT.pos u).length := by
    suffices ∀ (q : Pos) (u : Fin nT), AT.pos u = q →
        WordRAM.Std.Path (adjOf E) 0 u.1 q.length from
      fun u => this (AT.pos u) u rfl
    intro q
    induction q using List.reverseRecOn with
    | nil =>
      intro u hu
      have hu0 : u = ⟨0, AT.pos_N⟩ := AT.pos_inj (hu.trans AT.pos_root.symm)
      subst hu0
      exact .refl
    | append_singleton q' b ih =>
      intro u hu
      have hvalid_u : T.ValidPos (q' ++ [b]) := hu ▸ AT.pos_valid u
      have hvalid_q' : T.ValidPos q' := by
        have : ∀ (t : BTree (Fin σ)) (p : Pos), t.ValidPos (p ++ [b]) → t.ValidPos p := by
          intro t; induction t with
          | empty => intro p h; exact absurd h (BTree.validPos_empty _)
          | node a l r ihl ihr =>
            intro p h
            cases p with
            | nil => exact BTree.validPos_node_nil a l r
            | cons c p =>
              cases c
              · exact (BTree.validPos_node_false ..).mpr (ihl p ((BTree.validPos_node_false ..).mp h))
              · exact (BTree.validPos_node_true ..).mpr (ihr p ((BTree.validPos_node_true ..).mp h))
        exact this T q' hvalid_u
      obtain ⟨w, hw⟩ := AT.pos_surj q' hvalid_q'
      have pw := ih w hw
      have hadj_wu : u.1 ∈ adjOf E w.1 := by
        rw [hadj_iff]
        refine ⟨w.2, u.2, ?_⟩
        cases b
        · left
          have hlt := (AT.left_iff w).mpr (by rw [hw]; exact hvalid_u)
          have hlp := AT.left_pos w hlt
          have heq : (⟨tLeft[w.1]'(AT.len_left ▸ w.2), hlt⟩ : Fin nT) = u :=
            AT.pos_inj (hlp.trans (by rw [hw, hu]))
          rw [List.getD_eq_getElem _ _ (by rw [AT.len_left]; exact w.2)]
          exact congrArg Fin.val heq
        · right
          have hlt := (AT.right_iff w).mpr (by rw [hw]; exact hvalid_u)
          have hrp := AT.right_pos w hlt
          have heq : (⟨tRight[w.1]'(AT.len_right ▸ w.2), hlt⟩ : Fin nT) = u :=
            AT.pos_inj (hrp.trans (by rw [hw, hu]))
          rw [List.getD_eq_getElem _ _ (by rw [AT.len_right]; exact w.2)]
          exact congrArg Fin.val heq
      simpa only [List.length_append, List.length_singleton] using WordRAM.Std.Path.step pw hadj_wu
  -- Every node `u : Fin nT` has `(AT.pos u).length < nT` (since all prefixes of `AT.pos u` are distinct valid positions!)
  have hpos_len_lt : ∀ u : Fin nT, (AT.pos u).length < nT := by
    intro u
    have hpref_valid : ∀ k : Fin ((AT.pos u).length + 1), T.ValidPos ((AT.pos u).take k.1) := by
      intro k
      have hvalid := AT.pos_valid u
      have hpref : (AT.pos u).take k.1 <+: AT.pos u := List.take_prefix k.1 (AT.pos u)
      obtain ⟨suf, hsuf⟩ := hpref
      rw [← hsuf] at hvalid
      have hdrop : ∀ (t : BTree (Fin σ)) (p s : Pos), t.ValidPos (p ++ s) → t.ValidPos p := by
        intro t; induction t with
        | empty => intro p s h; exact absurd h (BTree.validPos_empty _)
        | node a l r ihl ihr =>
          intro p s h
          cases p with
          | nil => exact BTree.validPos_node_nil a l r
          | cons c p =>
            cases c
            · exact (BTree.validPos_node_false ..).mpr (ihl p s ((BTree.validPos_node_false ..).mp h))
            · exact (BTree.validPos_node_true ..).mpr (ihr p s ((BTree.validPos_node_true ..).mp h))
      exact hdrop T _ _ hvalid
    let prefPos : Fin ((AT.pos u).length + 1) → Fin nT := fun k =>
      (AT.pos_surj _ (hpref_valid k)).choose
    have hinj : Function.Injective prefPos := by
      intro k₁ k₂ heq
      have hl1 : (AT.pos (prefPos k₁)).length = k₁.1 := by
        have hs : AT.pos (prefPos k₁) = (AT.pos u).take k₁.1 := (AT.pos_surj _ (hpref_valid k₁)).choose_spec
        rw [hs, List.length_take]; wr_omega
      have hl2 : (AT.pos (prefPos k₂)).length = k₂.1 := by
        have hs : AT.pos (prefPos k₂) = (AT.pos u).take k₂.1 := (AT.pos_surj _ (hpref_valid k₂)).choose_spec
        rw [hs, List.length_take]; wr_omega
      exact Fin.ext (by rw [← hl1, ← hl2, heq])
    have hcard := Fintype.card_le_of_injective prefPos hinj
    simp only [Fintype.card_fin] at hcard; wr_omega
  -- `E.length = nT - 1`: `E.map Prod.snd` is a permutation of `(List.range nT).tail` (every non-root node has a unique parent)!
  have hE_len : E.length = nT - 1 := by
    have hnodup_snd : (E.map Prod.snd).Nodup := by
      -- First prove `E.Nodup`
      have hE_nd : E.Nodup := by
        refine List.nodup_flatMap.mpr ⟨fun u hu => ?_, ?_⟩
        · unfold nodeChildEdges
          split_ifs with hl hr
          · simp only [List.singleton_append, List.nodup_cons, List.mem_singleton, List.nodup_nil,
              and_true, Prod.mk.injEq, true_and, List.not_mem_nil, not_false_eq_true]
            intro heq
            have hu_lt : u < nT := List.mem_range.mp hu
            have hl' : tLeft[u]'(AT.len_left ▸ hu_lt) < nT := by rwa [List.getD_eq_getElem _ _ (AT.len_left ▸ hu_lt)] at hl
            have hr' : tRight[u]'(AT.len_right ▸ hu_lt) < nT := by rwa [List.getD_eq_getElem _ _ (AT.len_right ▸ hu_lt)] at hr
            have h1 := AT.left_pos ⟨u, hu_lt⟩ hl'
            have h2 := AT.right_pos ⟨u, hu_lt⟩ hr'
            have heq' : (⟨tLeft[u]'(AT.len_left ▸ hu_lt), hl'⟩ : Fin nT) = ⟨tRight[u]'(AT.len_right ▸ hu_lt), hr'⟩ := by
              rw [List.getD_eq_getElem _ _ (AT.len_left ▸ hu_lt),
                List.getD_eq_getElem _ _ (AT.len_right ▸ hu_lt)] at heq
              exact Fin.ext heq
            rw [heq'] at h1
            have := h1.symm.trans h2
            simp at this
          · simp
          · simp
          · simp
        · exact List.nodup_range.imp fun {a b} hab x hxa hxb => by
            have h1 : x.1 = a := by
              simp only [nodeChildEdges, List.mem_append] at hxa
              rcases hxa with h | h <;> (split_ifs at h <;> simp at h; exact congrArg Prod.fst h)
            have h2 : x.1 = b := by
              simp only [nodeChildEdges, List.mem_append] at hxb
              rcases hxb with h | h <;> (split_ifs at h <;> simp at h; exact congrArg Prod.fst h)
            exact hab (h1.symm.trans h2)
      refine List.nodup_map_iff_inj_on hE_nd |>.mpr ?_
      intro e₁ he₁ e₂ he₂ hsnd
      have h1 := mem_emitTreeEdgesList.mp he₁
      have h2 := mem_emitTreeEdgesList.mp he₂
      have hp1 := hedge_pos ⟨e₁.1, h1.1⟩ ⟨e₁.2, h1.2.1⟩ ((hadj_iff _ _).mpr h1)
      have hp2 := hedge_pos ⟨e₂.1, h2.1⟩ ⟨e₂.2, h2.2.1⟩ ((hadj_iff _ _).mpr h2)
      have hpos_eq : AT.pos ⟨e₁.2, h1.2.1⟩ = AT.pos ⟨e₂.2, h2.2.1⟩ := congrArg AT.pos (Fin.ext hsnd)
      rw [hpos_eq] at hp1
      have hu_eq : (⟨e₁.1, h1.1⟩ : Fin nT) = ⟨e₂.1, h2.1⟩ := by
        rcases hp1 with h | h <;> rcases hp2 with h' | h' <;>
        · have := h.symm.trans h'
          have hinit := List.append_inj_left' this rfl
          exact AT.pos_inj hinit
      exact Prod.ext (congrArg Fin.val hu_eq) hsnd
    have hsnd_mem : ∀ v : ℕ, v ∈ E.map Prod.snd ↔ 1 ≤ v ∧ v < nT := by
      intro v
      simp only [List.mem_map, Prod.exists, exists_eq_right]
      constructor
      · rintro ⟨u, hu⟩
        have h := mem_emitTreeEdgesList.mp hu
        have hp := hedge_pos ⟨u, h.1⟩ ⟨v, h.2.1⟩ ((hadj_iff _ _).mpr h)
        have hne0 : v ≠ 0 := by
          intro hv0
          have hnil : AT.pos ⟨v, h.2.1⟩ = [] := by convert AT.pos_root
          rcases hp with h' | h' <;> (rw [hnil] at h'; simp at h')
        exact ⟨by wr_omega, h.2.1⟩
      · rintro ⟨h1, h2⟩
        have hne_nil : AT.pos ⟨v, h2⟩ ≠ [] := by
          intro hnil
          have := AT.pos_inj (hnil.trans AT.pos_root.symm)
          have := congrArg Fin.val this; simp at this; wr_omega
        let q' := (AT.pos ⟨v, h2⟩).dropLast
        let b := (AT.pos ⟨v, h2⟩).getLast hne_nil
        have hqb : AT.pos ⟨v, h2⟩ = q' ++ [b] := (List.dropLast_append_getLast hne_nil).symm
        have hvalid_q' : T.ValidPos q' := by
          have hvalid := AT.pos_valid ⟨v, h2⟩
          rw [hqb] at hvalid
          have hdrop : ∀ (t : BTree (Fin σ)) (p : Pos), t.ValidPos (p ++ [b]) → t.ValidPos p := by
            intro t; induction t with
            | empty => intro p h; exact absurd h (BTree.validPos_empty _)
            | node a l r ihl ihr =>
              intro p h
              cases p with
              | nil => exact BTree.validPos_node_nil a l r
              | cons c p =>
                cases c
                · exact (BTree.validPos_node_false ..).mpr (ihl p ((BTree.validPos_node_false ..).mp h))
                · exact (BTree.validPos_node_true ..).mpr (ihr p ((BTree.validPos_node_true ..).mp h))
          exact hdrop T q' hvalid
        obtain ⟨u, hu⟩ := AT.pos_surj q' hvalid_q'
        refine ⟨u.1, mem_emitTreeEdgesList.mpr ⟨u.2, h2, ?_⟩⟩
        cases hb : b
        · rw [hb] at hqb
          left
          have hlt := (AT.left_iff u).mpr (by rw [hu, ← hqb]; exact AT.pos_valid ⟨v, h2⟩)
          have hlp := AT.left_pos u hlt
          have heq : (⟨tLeft[u.1]'(AT.len_left ▸ u.2), hlt⟩ : Fin nT) = ⟨v, h2⟩ :=
            AT.pos_inj (hlp.trans (by rw [hu, ← hqb]))
          rw [List.getD_eq_getElem _ _ (AT.len_left ▸ u.2)]
          exact congrArg Fin.val heq
        · rw [hb] at hqb
          right
          have hlt := (AT.right_iff u).mpr (by rw [hu, ← hqb]; exact AT.pos_valid ⟨v, h2⟩)
          have hrp := AT.right_pos u hlt
          have heq : (⟨tRight[u.1]'(AT.len_right ▸ u.2), hlt⟩ : Fin nT) = ⟨v, h2⟩ :=
            AT.pos_inj (hrp.trans (by rw [hu, ← hqb]))
          rw [List.getD_eq_getElem _ _ (AT.len_right ▸ u.2)]
          exact congrArg Fin.val heq
    have hperm : (E.map Prod.snd).Perm ((List.range (nT - 1)).map (· + 1)) := by
      refine (List.perm_ext_iff_of_nodup hnodup_snd
        (List.nodup_range.map (fun _ _ h => by wr_omega))).mpr fun v => ?_
      rw [hsnd_mem]
      simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨v - 1, by wr_omega, by wr_omega⟩
      · rintro ⟨i, hi, rfl⟩; wr_omega
    have hlen := hperm.length_eq
    simp only [List.length_map, List.length_range] at hlen
    exact hlen
  refine ⟨hE_len, hE_lt, fun tDepth hB => ?_⟩
  have hdepth_eq : ∀ u : Fin nT, tDepth.getD u.1 0 = (AT.pos u).length ∧ (AT.pos u).length < nT := by
    intro u
    rcases hB.2 u.1 u.2 with ⟨_, hno⟩ | ⟨_, hpath, _⟩
    · exact absurd (hex_path u) (hno _)
    · exact ⟨hpath_len u _ hpath, hpos_len_lt u⟩
  refine ⟨hdepth_eq, ?_⟩
  -- Prove `IsTopOrder nT tLeft tRight (targets nT (adjOf (depthPairs nT tDepth)))` using `order_of_depthPairs_spec`!
  have hdt_lt : ∀ i < nT, tDepth.getD i 0 < nT := fun i hi => by
    have := hdepth_eq ⟨i, hi⟩; dsimp only at this; wr_omega
  obtain ⟨hlen_ord, hnodup_ord, hlt_ord, hmem_ord, hmono⟩ := order_of_depthPairs_spec hdt_lt
  refine ⟨hlen_ord, hnodup_ord, hlt_ord, hmem_ord, ?_⟩
  intro i j hi hj hchild
  wr_set u := (targets nT (adjOf (depthPairs nT tDepth)))[i]'hi
  wr_set c := (targets nT (adjOf (depthPairs nT tDepth)))[j]'hj
  have hu_lt : u < nT := hlt_ord u (List.getElem_mem hi)
  have hc_lt : c < nT := hlt_ord c (List.getElem_mem hj)
  have hadj_uc : c ∈ adjOf E u := (hadj_iff u c).mpr ⟨hu_lt, hc_lt, hchild⟩
  have hpos_uc := hedge_pos ⟨u, hu_lt⟩ ⟨c, hc_lt⟩ hadj_uc
  have hlen_lt : (AT.pos ⟨u, hu_lt⟩).length < (AT.pos ⟨c, hc_lt⟩).length := by
    rcases hpos_uc with h | h <;> (have := congrArg List.length h; simp at this; wr_omega)
  have hdu : tDepth.getD u 0 = (AT.pos ⟨u, hu_lt⟩).length := (hdepth_eq ⟨u, hu_lt⟩).1
  have hdc : tDepth.getD c 0 = (AT.pos ⟨c, hc_lt⟩).length := (hdepth_eq ⟨c, hc_lt⟩).1
  by_contra hge
  rcases Nat.eq_or_lt_of_le (show j ≤ i by wr_omega) with rfl | hji
  · have : (⟨u, hu_lt⟩ : Fin nT) = ⟨c, hc_lt⟩ := Fin.ext rfl
    rw [this] at hlen_lt; wr_omega
  · have hle := hmono j i hj hi hji
    change tDepth.getD c 0 ≤ tDepth.getD u 0 at hle
    wr_omega

end MinorDecomp.Mso

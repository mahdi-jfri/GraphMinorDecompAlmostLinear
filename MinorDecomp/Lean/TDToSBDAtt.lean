module

public import MinorDecomp.Lean.CliqTD
public import MinorDecomp.Lean.SBDMath
import MinorDecomp.Wram.FastArithHook

/-!
# The leaves of Main Lemma 4.2, by the query of Lemma 3.16

Korhonen's proof of Main Lemma 4.2 (arXiv:2411.02658v1) attaches, for each
hyperedge `e` of `H(G)`, a leaf to a node of `T` whose bag holds `V(e)`, using the data structure
of Lemma 3.16. The program numbers the hyperedges as `HGraph.ofGraphNat` does: `e < |V(G)|` is the
vertex `e`, and `|V(G)| + j` is edge number `j`.

* `edgeWords G` is the list of the ends of the edges of `G`, two words per edge, as in the tail of
  `Graph.encode`.
* `tdsWrite2` writes the vertices of hyperedge `e` into a two-word buffer (`attWords G e`).
* `tdsAtt` calls `cliqQuery` for every hyperedge and writes the answer into `att`, in
  `O(|V(G)| + |E(G)|)` steps. Afterwards `V(e) ⊆ bag(att[e])` for every hyperedge `e`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The ends of the edges of `G`, two words per edge. -/
@[expose] def edgeWords (G : Graph) : List ℕ :=
  G.edges.flatMap fun p => [p.1, p.2]

lemma length_edgeWords (G : Graph) : (edgeWords G).length = 2 * G.m := by
  unfold edgeWords Graph.m
  induction G.edges with
  | nil => simp
  | cons p rest ih => simp [List.flatMap_cons, ih]; wr_omega

private lemma edgeWords_getD_aux (l : List (ℕ × ℕ)) (j : ℕ) (hj : j < l.length) :
    (l.flatMap fun p => [p.1, p.2]).getD (j + j) 0 = (l.getD j (0, 0)).1 ∧
      (l.flatMap fun p => [p.1, p.2]).getD (j + j + 1) 0 = (l.getD j (0, 0)).2 := by
  induction l generalizing j with
  | nil => simp at hj
  | cons p rest ih =>
    cases j with
    | zero => simp
    | succ j =>
      have := ih j (by simp at hj; wr_omega)
      simp only [List.flatMap_cons, List.getD_cons_succ]
      rw [show j + 1 + (j + 1) = (j + j) + 2 by wr_omega, show j + j + 2 + 1 = (j + j + 1) + 2 by wr_omega]
      simp only [List.cons_append, List.getD_cons_succ, List.nil_append]
      exact this

lemma edgeWords_getD {G : Graph} {j : ℕ} (hj : j < G.m) :
    (edgeWords G).getD (j + j) 0 = (G.edges.getD j (0, 0)).1 ∧
      (edgeWords G).getD (j + j + 1) 0 = (G.edges.getD j (0, 0)).2 :=
  edgeWords_getD_aux G.edges j hj

/-- The two words that the program writes for hyperedge `e`: `[e, e]` for a vertex, and the two
ends for an edge. -/
@[expose] def attWords (G : Graph) (e : ℕ) : List ℕ :=
  if e < G.n then [e, e]
  else [(G.edges.getD (e - G.n) (0, 0)).1, (G.edges.getD (e - G.n) (0, 0)).2]

lemma length_attWords (G : Graph) (e : ℕ) : (attWords G e).length = 2 := by
  unfold attWords; split_ifs <;> rfl

/-- The vertices of `attWords G e` are the vertices of hyperedge `e`. -/
private lemma mem_attWords {G : Graph} {e v : ℕ} :
    v ∈ attWords G e ↔ v ∈ (HGraph.ofGraphNat G).inc e := by
  unfold attWords HGraph.ofGraphNat
  split_ifs with h <;> simp [h]

/-! ## Writing the vertices of one hyperedge -/

wram_def tdsWrite2 (eP, n, e, wP) {
  if e < n {
    mem[wP] := e
    mem[wP + 1] := e
  } else {
    j := e - n
    x := mem[eP + j + j]
    mem[wP] := x
    y := mem[eP + j + j + 1]
    mem[wP + 1] := y
  }
  return 0
}

/-- `tdsWrite2` makes no random choice. -/
theorem tdsWrite2_noRand : tdsWrite2.NoRand := by
  wram_no_rand

/-- `tdsWrite2` writes `attWords G e` into the two-word buffer at `wP`. -/
@[expose] def tdsWrite2Spec (w : ℕ) : Spec (Graph × ℕ × List ℕ) where
  pre := fun (G, e, buf) args => ⨆ (eP : ℕ) (wP : ℕ),
    ⌜args = [eP, G.n, e, wP] ∧ e < G.n + G.m ∧ buf.length = 2 ∧
      eP + 2 * G.m < 2 ^ w ∧ wP + 2 < 2 ^ w ∧ G.n + G.m < 2 ^ w⌝ *
    Assn.list eP (edgeWords G) * Assn.list wP buf
  post := fun (G, e, _buf) args r => ⨆ (eP : ℕ) (wP : ℕ),
    ⌜args = [eP, G.n, e, wP] ∧ r = 0⌝ *
    Assn.list eP (edgeWords G) * Assn.list wP (attWords G e)

theorem tdsWrite2_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some tdsWrite2) :
    Meets w p f ((tdsWrite2Spec w).withCost fun _ _ => 60) := by
  sep_enter ⟨G, e, buf⟩ with he hbuf heP hwP hN
  obtain ⟨b0, b1, rfl⟩ : ∃ b0 b1, buf = [b0, b1] := by
    match buf, hbuf with
    | [b0, b1], _ => exact ⟨b0, b1, rfl⟩
  have hlenE := length_edgeWords G
  sep_step
  · -- a vertex
    have hen : e < G.n := hcond
    sep_run
    simp [attWords, hen]
  · -- an edge
    have hen : ¬ e < G.n := Nat.not_lt.mpr hcond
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
    have hW' : attWords G e = [(edgeWords G)[e - G.n + (e - G.n)]'hl1,
        (edgeWords G)[e - G.n + (e - G.n) + 1]'hl2] := by
      rw [hW, hg1, hg2, List.getD_eq_getElem?_getD]
    sep_run

/-! ## The attachment nodes -/

wram_def tdsAtt (writeP queryP : ℕ) (topP, ordP, eP, n, nn, wP, attP) {
  e := 0
  while e < nn {
    z := writeP(eP, n, e, wP)
    r := queryP(topP, ordP, wP, 2)
    mem[attP + e] := r
    e := e + 1
  }
  return 0
}

/-- `tdsAtt` makes no random choice. -/
theorem tdsAtt_noRand (writeP queryP : ℕ) :
    (tdsAtt writeP queryP).NoRand := by
  wram_no_rand

/-- `att` holds, for every hyperedge `e`, a node of `T` whose bag holds `V(e)`. -/
@[expose] def AttOk (G : Graph) (D : TreeDecomp) (att : List ℕ) : Prop :=
  att.length = G.n + G.m ∧
    ∀ e < G.n + G.m, att.getD e 0 < D.k ∧ (HGraph.ofGraphNat G).inc e ⊆ D.bag (att.getD e 0)

/-- **The leaves of Main Lemma 4.2.** For every hyperedge `e` of `H(G)`, `tdsAtt` writes at
`attP + e` a node of `T` whose bag holds `V(e)`. -/
@[expose] def tdsAttSpec (w : ℕ) : Spec (Graph × TreeDecomp × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (G, D, ord, top, buf, att) args =>
    ⨆ (topP : ℕ) (ordP : ℕ) (eP : ℕ) (wP : ℕ) (attP : ℕ),
      ⌜args = [topP, ordP, eP, G.n, G.n + G.m, wP, attP] ∧ D.IsTreeDecomposition G ∧
        CliqData G D ord top ∧ G.IsValid ∧ buf.length = 2 ∧ att.length = G.n + G.m ∧
        eP + 2 * G.m < 2 ^ w ∧ wP + 2 < 2 ^ w ∧ attP + G.n + G.m < 2 ^ w ∧
        G.n + G.m + 1 < 2 ^ w⌝ *
      Assn.list topP top * Assn.list ordP ord * Assn.list eP (edgeWords G) *
      Assn.list wP buf * Assn.list attP att
  post := fun (G, D, ord, top, _buf, _att) args r =>
    ⨆ (topP : ℕ) (ordP : ℕ) (eP : ℕ) (wP : ℕ) (attP : ℕ) (buf' : List ℕ) (att' : List ℕ),
      ⌜args = [topP, ordP, eP, G.n, G.n + G.m, wP, attP] ∧ r = 0 ∧ buf'.length = 2 ∧
        AttOk G D att'⌝ *
      Assn.list topP top * Assn.list ordP ord * Assn.list eP (edgeWords G) *
      Assn.list wP buf' * Assn.list attP att'

/-- Loop state of `tdsAtt`. -/
structure AttLoopState where
  e : ℕ
  buf : List ℕ
  att : List ℕ
  z : ℕ
  r : ℕ

/-- Some bag holds the vertices of each hyperedge. -/
private lemma exists_bag_attWords {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G) {e : ℕ}
    (he : e < G.n + G.m) : ∃ t : Fin D.k, ∀ v ∈ attWords G e, v ∈ D.bag t := by
  unfold attWords
  split_ifs with hen
  · obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 e hen
    exact ⟨t, fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                             rcases hv with rfl | rfl <;> exact ht⟩
  · have hj : e - G.n < G.m := by wr_omega
    have hmem : G.edges.getD (e - G.n) (0, 0) ∈ G.edges := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    obtain ⟨t, h1, h2⟩ := hD.2.2.2.2.2.2.1 _ hmem
    exact ⟨t, fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                             rcases hv with rfl | rfl <;> assumption⟩

theorem tdsAtt_meets {w : ℕ} {p : Program} {f writeP queryP : ℕ}
    (hp : p.procs[f]? = some (tdsAtt writeP queryP))
    (hwrite : Meets w p writeP ((tdsWrite2Spec w).withCost fun _ _ => 60))
    (hquery : Meets w p queryP ((cliqQuerySpec w).withCost fun x _ => 30 * x.2.2.2.2.length + 25)) :
    Meets w p f ((tdsAttSpec w).withCost fun x _ => 200 * (x.1.n + x.1.m) + 20) := by
  sep_enter ⟨G, D, ord, top, buf, att⟩ with hD hC hG hbuf hatt heP hwP hattP hN
  sep_step
  -- Registers: [topP, ordP, eP, n, nn, wP, attP, e, z, r]
  sep_while (fun (q : AttLoopState) =>
    (⟨[topP, ordP, eP, G.n, G.n + G.m, wP, attP, q.e, q.z, q.r],
      q.e ≤ G.n + G.m ∧ q.buf.length = 2 ∧ q.att.length = G.n + G.m ∧
        ∀ e < q.e, q.att.getD e 0 < D.k ∧ (HGraph.ofGraphNat G).inc e ⊆ D.bag (q.att.getD e 0),
      200 * (G.n + G.m - q.e) + 10,
      [Assn.list topP top, Assn.list ordP ord, Assn.list eP (edgeWords G),
        Assn.list wP q.buf, Assn.list attP q.att]⟩ : SInv))
    (fun q => G.n + G.m - q.e)
    from ⟨0, buf, att, 0, 0⟩
    with ⟨qe, qbuf, qatt, qz, qr⟩
  · have hlt : qe < G.n + G.m := hcond
    obtain ⟨t, ht⟩ := exists_bag_attWords hD hlt
    have hWlt : ∀ v ∈ attWords G qe, v < G.n := fun v hv => hD.2.2.2.2.1 t v (ht v hv)
    have hlW := length_attWords G qe
    sep_step from (G, qe, qbuf)
    sep_step from (G, D, ord, top, attWords G qe)
    have hbag : (HGraph.ofGraphNat G).inc qe ⊆ D.bag r := fun v hv =>
      h_1 t ht v (mem_attWords.mpr hv)
    have hrk := h
    sep_step
    sep_step
    sep_exists ⟨qe + 1, attWords G qe, qatt.set qe r, 0, r⟩
    all_goals first
      | wr_omega
      | (intro e he
         by_cases hee : e = qe
         · subst hee
           rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by wr_omega), Option.getD_some]
           exact ⟨hrk, hbag⟩
         · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hee), ← List.getD_eq_getElem?_getD]
           exact hinv_3 e (by wr_omega))
  · have hqe : qe = G.n + G.m := by have : G.n + G.m ≤ qe := hcond; wr_omega
    subst hqe
    sep_run
    exact ⟨hinv_2, hinv_3⟩

end MinorDecomp

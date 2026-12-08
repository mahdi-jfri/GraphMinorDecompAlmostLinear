module

public import MinorDecomp.Lean.LocalChipPick
import WordRAM.Std.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# The first part of a call of the recursion of Korhonen's Lemma 7.3

A call of the recursion on the lists `I` and `X` first computes
`V(I)` and `bd(I)` (Lemma 3.10). Then it stops in one of these cases:
* `|V(I)| > s`: nothing to list;
* `|I| > T`, where `T ≥ p (s + 1)^r`: a multiplicity-`p`-violator inside the first `T + 1`
  hyperedges of `I` (`lcViol`);
* `|X| > kB`: nothing to list;
* `bd(I) ⊆ X`: the set `I` is listed when `X ⊆ bd(I)` (`lcEmit`).
Otherwise it finds `v ∈ bd(I) \ X` for the two recursive calls. The last two cases are the
program `lcPick`.

The program `lcLeaf` does this part. It returns `0` when the call is done with the output
`As`, `1` with a violator, and `2 + i` when `v` is at place `i` of the list of `bd(I)`. Its
cost is `lcLeafCost`: `O(edgeSetWork(I))` for `bd(I)` and `lcViolBound + O(s kB + T)`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

/-- The addresses of the arrays of the store fit in a word. -/
@[expose] def LcAddrs (w : ℕ) (L : HGLayout) (S : HGState) : Prop :=
  L.descP + 13 < 2 ^ w ∧ L.vDegP + S.capV < 2 ^ w ∧ L.vIncHeadP + S.capV < 2 ^ w ∧
    L.vMarkP + S.capV < 2 ^ w ∧ L.eIncHeadP + S.capE < 2 ^ w ∧ L.incVP + S.capI < 2 ^ w ∧
    L.incEP + S.capI < 2 ^ w ∧ L.viNextP + S.capI < 2 ^ w ∧ L.eiNextP + S.capI < 2 ^ w

lemma card_inc_le_of_rank {G : HGraph ℕ ℕ} {r : ℕ} (h : G.rank ≤ r) {e : ℕ} (he : e ∈ G.edges) :
    (G.inc e).card ≤ r :=
  (Finset.le_sup (f := fun x => (G.inc x).card) he).trans h

lemma sum_card_le_of_rank {G : HGraph ℕ ℕ} {C : List ℕ} {r : ℕ}
    (hC : ∀ e ∈ C, (G.inc e).card ≤ r) : (C.map fun e => (G.inc e).card).sum ≤ C.length * r := by
  induction C with
  | nil => simp
  | cons e C ih =>
    have h1 := hC e (List.mem_cons_self ..)
    have h2 := ih fun x hx => hC x (List.mem_cons_of_mem e hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    wr_omega

/-- The vertices of a set of hyperedges of the store are below `capV`. -/
lemma edgeVerts_lt_capV {S : HGState} (hV : S.Valid) {A : Finset ℕ}
    (hA : A ⊆ S.toHGraph.edges) {v : ℕ} (hv : v ∈ S.toHGraph.edgeVerts A) : v < S.capV := by
  obtain ⟨e, heA, hve⟩ := HGraph.mem_edgeVerts.mp hv
  have he := hA heA
  obtain ⟨sl, hsl, rfl⟩ := ((lsEdge_facts hV he).2.2.2 _).mp hve
  exact (lsEdge_facts hV he).2.2.1 sl hsl

/-- The input of `lcLeaf`: the store, the lists `I ++ irest` and `X ++ xrest`, the buffers of
the boundary and of the violator search, the output words `W ++ orest`, and the numbers. -/
structure LcLeafIn where
  L : HGLayout
  S : HGState
  I : List ℕ
  irest : List ℕ
  X : List ℕ
  xrest : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  cb : List ℕ
  mb : List ℕ
  W : List ℕ
  orest : List ℕ
  s : ℕ
  kB : ℕ
  r : ℕ
  p : ℕ
  T : ℕ

/-- The facts that `lcLeaf` needs. -/
structure LcLeafIn.Ok (w : ℕ) (x : LcLeafIn) : Prop where
  hV : x.S.Valid
  hI : x.I.Nodup
  hIE : ∀ e ∈ x.I, e ∈ x.S.toHGraph.edges
  hX : x.X.Nodup
  hrk : x.S.toHGraph.rank ≤ x.r
  hT : x.p * (x.s + 1) ^ x.r ≤ x.T
  hn : x.T + 1 ≤ x.I.length + x.irest.length
  hvO : x.r * (x.I.length + x.irest.length) ≤ x.vOut.length
  hbO : x.r * (x.I.length + x.irest.length) ≤ x.bdOut.length
  hcb : x.T + 1 ≤ x.cb.length
  hmb : x.mb.length = x.p + 1
  hout : lcBound x.S.toHGraph x.s x.kB x.I x.X * (x.T + 1) ≤ x.orest.length
  hwI : x.I.length + x.irest.length + 1 < 2 ^ w
  hws : x.s + 2 < 2 ^ w
  hwT : x.T + 2 < 2 ^ w
  hwO : x.W.length + x.orest.length + 2 < 2 ^ w
  hA : LcAddrs w x.L x.S

/-- The three ways `lcLeaf` ends. -/
@[expose] def LcLeafOut (x : LcLeafIn) (c : ℕ) (bdOut' mb' out' : List ℕ) (pos' : ℕ) : Prop :=
  (c = 0 ∧ ∃ As, LcOutOk x.S.toHGraph x.s x.kB x.T x.I x.X As ∧
      out' = x.W ++ lcEnc As ++ x.orest.drop (lcEnc As).length ∧
      pos' = x.W.length + (lcEnc As).length) ∨
    (c = 1 ∧ mb'.Nodup ∧ x.S.toHGraph.IsMultViolator x.p mb'.toFinset) ∨
    (2 ≤ c ∧ bdOut'.getD (c - 2) 0 ∈ x.S.toHGraph.bd x.I.toFinset ∧
      bdOut'.getD (c - 2) 0 ∉ x.X ∧ c - 2 < bdOut'.length ∧
      (x.S.toHGraph.edgeVerts x.I.toFinset).card ≤ x.s ∧ x.I.length ≤ x.T ∧
      x.X.length ≤ x.kB ∧ out' = x.W ++ x.orest ∧ pos' = x.W.length)

/-- The cost of `lcLeaf`. -/
@[expose] def lcLeafCost (G : HGraph ℕ ℕ) (I : List ℕ) (s kB r p T : ℕ) : ℕ :=
  220 * edgeSetWork G I + lcViolBound T s r p + lcPickCost s kB T + 200

lemma lam_le_card_edgeVerts (G : HGraph ℕ ℕ) (A : Finset ℕ) :
    G.lam A ≤ (G.edgeVerts A).card :=
  Finset.card_le_card (Finset.inter_subset_left.trans (G.edgeVerts_mono Finset.inter_subset_left))

private lemma LcPickOut.length_out {bdl X I W orest out' : List ℕ} {nb kB c pos' : ℕ}
    (h : LcPickOut bdl nb X I W orest kB c out' pos') (hI : I.length + 1 ≤ orest.length) :
    out'.length = (W ++ orest).length := by
  rcases h with ⟨_, _, ho, _⟩ | ⟨_, _, _, _, ho, _⟩ | ⟨_, _, _, _, ho, _⟩ |
      ⟨_, _, _, _, _, ho, _⟩ <;>
    subst ho <;> simp [lcEnc]; wr_omega

/-- The answer of `lcPick` gives the answer of `lcLeaf`. -/
private lemma lcLeafOut_of_pick {x : LcLeafIn} {c nb pos' : ℕ} {bdOut' mb' out' : List ℕ}
    (hbd : (bdOut'.take nb).toFinset = x.S.toHGraph.bd x.I.toFinset) (hnb : nb ≤ bdOut'.length)
    (hI : x.I.Nodup) (hIE : x.I.toFinset ⊆ x.S.toHGraph.edges) (hIT : x.I.length ≤ x.T)
    (hVs : (x.S.toHGraph.edgeVerts x.I.toFinset).card ≤ x.s) (hX : x.X.Nodup)
    (h : LcPickOut bdOut' nb x.X x.I x.W x.orest x.kB c out' pos') :
    LcLeafOut x c bdOut' mb' out' pos' := by
  rcases h with ⟨hc, hk, ho, hp⟩ | ⟨hc, hk, hb, hX', ho, hp⟩ | ⟨hc, hk, hb, hX', ho, hp⟩ |
      ⟨hc, hk, hi, hmem, hnot, ho, hp⟩
  · exact Or.inl ⟨hc, [], LcOutOk.of_card hX hk, by simp [ho, lcEnc], by simp [hp, lcEnc]⟩
  · rw [hbd] at hb hX'
    exact Or.inl ⟨hc, [x.I], LcOutOk.emit hI hIE hIT hVs hk hb hX', ho, hp⟩
  · rw [hbd] at hb hX'
    exact Or.inl ⟨hc, [], LcOutOk.noemit hb hX', by simp [ho, lcEnc], by simp [hp, lcEnc]⟩
  · refine Or.inr (Or.inr ⟨hc, ?_, hnot, by wr_omega, hVs, hIT, hk, ho, hp⟩)
    rw [← hbd]; exact List.mem_toFinset.mpr hmem

wram_def lcLeaf (bdP violP pickP : ℕ)
    (descP, iP, iLen, xP, xLen, vOutP, bdOutP, hdrP, cP, cntP, mP, outP, posP, s, kB, r, p, T) {
  nb := bdP(descP, iP, iLen, vOutP, bdOutP, hdrP)
  nv := mem[hdrP]
  if s < nv { return 0 }
  if T < iLen {
    t1 := T + 1
    x := violP(descP, iP, t1, vOutP, bdOutP, hdrP, cP, cntP, s, r, p, mP)
    return 1
  }
  c := pickP(bdOutP, nb, xP, xLen, iP, iLen, outP, posP, kB)
  return c
}

/-- **The first part of a call of Lemma 7.3.** -/
@[expose] def lcLeafSpec (w : ℕ) : Spec LcLeafIn where
  pre := fun x args => ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ)
      (cntP : ℕ) (mP : ℕ) (outP : ℕ) (posP : ℕ) (a0 : ℕ) (a1 : ℕ),
    ⌜args = [x.L.descP, iP, x.I.length, xP, x.X.length, vOutP, bdOutP, hdrP, cP, cntP, mP,
        outP, posP, x.s, x.kB, x.r, x.p, x.T] ∧ x.Ok w ∧
      iP + (x.I.length + x.irest.length) < 2 ^ w ∧ vOutP + x.vOut.length < 2 ^ w ∧
      bdOutP + x.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧ cntP + (x.s + 1 + 1) < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list iP (x.I ++ x.irest) * Assn.list xP (x.X ++ x.xrest) *
    Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list cP x.cb * Assn.list cntP (List.replicate (x.s + 1 + 1) 0) * Assn.list mP x.mb *
    Assn.list outP (x.W ++ x.orest) * (posP ↦ x.W.length)
  post := fun x args c => ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ)
      (cntP : ℕ) (mP : ℕ) (outP : ℕ) (posP : ℕ) (a0 : ℕ) (a1 : ℕ) (vOut' : List ℕ)
      (bdOut' : List ℕ) (cb' : List ℕ) (mb' : List ℕ) (out' : List ℕ) (pos' : ℕ),
    ⌜args = [x.L.descP, iP, x.I.length, xP, x.X.length, vOutP, bdOutP, hdrP, cP, cntP, mP,
        outP, posP, x.s, x.kB, x.r, x.p, x.T] ∧
      vOut'.length = x.vOut.length ∧ bdOut'.length = x.bdOut.length ∧
      cb'.length = x.cb.length ∧ mb'.length = x.mb.length ∧
      out'.length = (x.W ++ x.orest).length ∧ LcLeafOut x c bdOut' mb' out' pos'⌝ *
    hgAssn x.L x.S * Assn.list iP (x.I ++ x.irest) * Assn.list xP (x.X ++ x.xrest) *
    Assn.list vOutP vOut' * Assn.list bdOutP bdOut' * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list cP cb' * Assn.list cntP (List.replicate (x.s + 1 + 1) 0) * Assn.list mP mb' *
    Assn.list outP out' * (posP ↦ pos')

/-- **The first part of a call of Lemma 7.3, with the place of a violator.** For a set `R` of
hyperedges that contains `I`, a violator that `lcLeaf` finds lies in `R`: it lies in `I`. For
`R` the set of all hyperedges this is `lcLeafSpec` (`lcLeafSpecOn_univ`). -/
@[expose] def lcLeafSpecOn (w : ℕ) (R : Set ℕ) : Spec LcLeafIn where
  pre := fun x args => ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ)
      (cntP : ℕ) (mP : ℕ) (outP : ℕ) (posP : ℕ) (a0 : ℕ) (a1 : ℕ),
    ⌜args = [x.L.descP, iP, x.I.length, xP, x.X.length, vOutP, bdOutP, hdrP, cP, cntP, mP,
        outP, posP, x.s, x.kB, x.r, x.p, x.T] ∧ x.Ok w ∧ (∀ e ∈ x.I, e ∈ R) ∧
      iP + (x.I.length + x.irest.length) < 2 ^ w ∧ vOutP + x.vOut.length < 2 ^ w ∧
      bdOutP + x.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧ cntP + (x.s + 1 + 1) < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list iP (x.I ++ x.irest) * Assn.list xP (x.X ++ x.xrest) *
    Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list cP x.cb * Assn.list cntP (List.replicate (x.s + 1 + 1) 0) * Assn.list mP x.mb *
    Assn.list outP (x.W ++ x.orest) * (posP ↦ x.W.length)
  post := fun x args c => ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ)
      (cntP : ℕ) (mP : ℕ) (outP : ℕ) (posP : ℕ) (a0 : ℕ) (a1 : ℕ) (vOut' : List ℕ)
      (bdOut' : List ℕ) (cb' : List ℕ) (mb' : List ℕ) (out' : List ℕ) (pos' : ℕ),
    ⌜args = [x.L.descP, iP, x.I.length, xP, x.X.length, vOutP, bdOutP, hdrP, cP, cntP, mP,
        outP, posP, x.s, x.kB, x.r, x.p, x.T] ∧
      vOut'.length = x.vOut.length ∧ bdOut'.length = x.bdOut.length ∧
      cb'.length = x.cb.length ∧ mb'.length = x.mb.length ∧
      out'.length = (x.W ++ x.orest).length ∧ LcLeafOut x c bdOut' mb' out' pos' ∧
      (c = 1 → ∀ e ∈ mb', e ∈ R)⌝ *
    hgAssn x.L x.S * Assn.list iP (x.I ++ x.irest) * Assn.list xP (x.X ++ x.xrest) *
    Assn.list vOutP vOut' * Assn.list bdOutP bdOut' * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list cP cb' * Assn.list cntP (List.replicate (x.s + 1 + 1) 0) * Assn.list mP mb' *
    Assn.list outP out' * (posP ↦ pos')

lemma lcLeafSpecOn_univ (w : ℕ) : lcLeafSpecOn w Set.univ = lcLeafSpec w := by
  simp only [lcLeafSpecOn, lcLeafSpec, Set.mem_univ, implies_true, true_and, and_true]

set_option maxHeartbeats 1000000 in
theorem lcLeaf_meetsOn {w : ℕ} {p : Program} {f bdP violP pickP : ℕ} (R : Set ℕ)
    (hp : p.procs[f]? = some (lcLeaf bdP violP pickP))
    (hbd : Meets w p bdP ((hgComputeBdSpec w).withCost fun x _ =>
      220 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 150))
    (hviol : Meets w p violP ((lcViolSpec w).withCost fun x _ =>
      lcViolCost x.2.1.toHGraph x.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.2.2))
    (hpick : Meets w p pickP ((lcPickSpec w).withCost fun x _ =>
      lcPickCost x.2.1 x.2.2.2.2.2.2.2.2 x.2.2.2.2.1.length)) :
    Meets w p f ((lcLeafSpecOn w R).withCost fun x _ =>
      lcLeafCost x.S.toHGraph x.I x.s x.kB x.r x.p x.T) := by
  sep_enter ⟨L, S, I, irest, X, xrest, vOut, bdOut, cb, mb, W, orest, s, kB, r, p, T⟩
    with hOk hIR hiP hvOutP hbdOutP hhdrP hcntP
  obtain ⟨hV, hI, hIE, hX, hrk, hT, hn, hvO, hbO, hcb, hmb, hout, hwI, hws, hwT, hwO, hA⟩ := hOk
  obtain ⟨hdesc, hvD, hvH, hvM, heH, hiV, hiE, hviN, heiN⟩ := hA
  simp only at *
  have hrank : ∀ e ∈ I, (S.toHGraph.inc e).card ≤ r := fun e he =>
    card_inc_le_of_rank hrk (hIE e he)
  have hsumI : (I.map fun e => (S.toHGraph.inc e).card).sum ≤ r * (I.length + irest.length) :=
    (sum_card_le_of_rank hrank).trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by wr_omega))
  have hsv : (I.map fun e => (S.toHGraph.inc e).card).sum ≤ vOut.length := hsumI.trans hvO
  have hsb : (I.map fun e => (S.toHGraph.inc e).card).sum ≤ bdOut.length := hsumI.trans hbO
  sep_apply (Assn.list_append iP I irest)
  sep_step from (L, S, I, vOut, bdOut)
  sep_step
  have hvl : vLen = (S.toHGraph.edgeVerts I.toFinset).card := by assumption
  have hbdset : (bdOut'.take nb).toFinset = S.toHGraph.bd I.toFinset := by rwa [hnb]
  have hnbl : nb ≤ bdOut'.length := by
    have : S.toHGraph.lam I.toFinset ≤ bdOut.length := by assumption
    wr_omega
  have hvO' : vOut'.length = vOut.length := by assumption
  have hbO' : bdOut'.length = bdOut.length := by assumption
  have hIs : I.toFinset ⊆ S.toHGraph.edges := fun e he => hIE e (List.mem_toFinset.mp he)
  sep_step
  · sep_apply (Assn.list_append iP I irest).symm
    sep_run
    · unfold lcLeafCost; wr_omega
    · have hsV : s < (S.toHGraph.edgeVerts I.toFinset).card := by wr_omega
      exact Or.inl ⟨rfl, [], LcOutOk.of_verts hsV, by simp [lcEnc], by simp [lcEnc]⟩
  · have hVs : (S.toHGraph.edgeVerts I.toFinset).card ≤ s := by wr_omega
    sep_step
    sep_step
    · -- `|I| > T`: a violator inside the first `T + 1` hyperedges of `I`.
      sep_step
      sep_step
      have hQl : (I.take (T + 1)).length = T + 1 := by simp; wr_omega
      have hQsub : (I.take (T + 1)).Sublist I := List.take_sublist _ _
      have hQnd : (I.take (T + 1)).Nodup := hQsub.nodup hI
      have hQE : ∀ e ∈ I.take (T + 1), e ∈ S.toHGraph.edges := fun e he => hIE e (hQsub.subset he)
      have hQr : ∀ e ∈ I.take (T + 1), (S.toHGraph.inc e).card ≤ r := fun e he =>
        hrank e (hQsub.subset he)
      have hQbig : p * (s + 1) ^ r < (I.take (T + 1)).length := by wr_omega
      have hQsum : ((I.take (T + 1)).map fun e => (S.toHGraph.inc e).card).sum ≤
          r * (I.length + irest.length) := by
        refine (sum_card_le_of_rank hQr).trans ?_
        rw [hQl, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by wr_omega)
      have hQV : (S.toHGraph.edgeVerts (I.take (T + 1)).toFinset).card ≤ s :=
        (Finset.card_le_card (S.toHGraph.edgeVerts_mono fun x hx =>
          List.mem_toFinset.mpr (hQsub.subset (List.mem_toFinset.mp hx)))).trans hVs
      sep_apply list_split iP (xs := I) (h := T + 1) (by wr_omega)
      rw [← hQl]
      sep_step
      sep_step from (L, S, I.take (T + 1), vOut', bdOut', cb, mb, s, r, p)
      have hout' : LcViolOut S.toHGraph (I.take (T + 1)) s p x mb' := by assumption
      rcases hout' with ⟨_, hbig⟩ | ⟨hx1, hM⟩
      · wr_omega
      sep_apply list_join iP (xs := I.take (T + 1)) (ys := I.drop (T + 1)) rfl
      rw [List.take_append_drop]
      sep_apply (Assn.list_append iP I irest).symm
      sep_run
      have := lcViolCost_le (s := s) (p := p) hQr hQl
      · unfold lcLeafCost; wr_omega
      · intro _ e he
        exact hIR e (hQsub.subset (hM.2.1 e he))
    · -- `|I| ≤ T`
      have hIT : I.length ≤ T := by wr_omega
      have hb1 : 1 ≤ lcBound S.toHGraph s kB I X := one_le_chipTreeMaxNodes _ _
      have hor : I.length + 1 ≤ orest.length :=
        le_trans (by wr_omega) (le_trans (Nat.le_mul_of_pos_left (T + 1) hb1) hout)
      have hlamV := lam_le_card_edgeVerts S.toHGraph I.toFinset
      have hc1 : lcPickCost nb kB I.length ≤ lcPickCost s kB T := by
        unfold lcPickCost
        have h1 : nb * (30 * kB + 80) ≤ s * (30 * kB + 80) := Nat.mul_le_mul_right _ (by wr_omega)
        have h2 : kB * (30 * nb + 80) ≤ kB * (30 * s + 80) := Nat.mul_le_mul_left _ (by wr_omega)
        wr_omega
      sep_step
      sep_apply (Assn.list_append iP I irest).symm
      sep_step from (bdOut', nb, X, xrest, I, irest, W, orest, kB)
      have hpo : LcPickOut bdOut' nb X I W orest kB c out' pos' := by assumption
      sep_run
      all_goals first
        | (unfold lcLeafCost; wr_omega)
        | exact hpo.length_out hor
        | exact lcLeafOut_of_pick (x := ⟨L, S, I, irest, X, xrest, vOut, bdOut, cb, mb, W, orest,
            s, kB, r, p, T⟩) hbdset hnbl hI hIs hIT hVs hX hpo
        | (intro hc1; exfalso; rcases hpo with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ <;> wr_omega)

theorem lcLeaf_meets {w : ℕ} {p : Program} {f bdP violP pickP : ℕ}
    (hp : p.procs[f]? = some (lcLeaf bdP violP pickP))
    (hbd : Meets w p bdP ((hgComputeBdSpec w).withCost fun x _ =>
      220 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 150))
    (hviol : Meets w p violP ((lcViolSpec w).withCost fun x _ =>
      lcViolCost x.2.1.toHGraph x.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.2.2))
    (hpick : Meets w p pickP ((lcPickSpec w).withCost fun x _ =>
      lcPickCost x.2.1 x.2.2.2.2.2.2.2.2 x.2.2.2.2.1.length)) :
    Meets w p f ((lcLeafSpec w).withCost fun x _ =>
      lcLeafCost x.S.toHGraph x.I x.s x.kB x.r x.p x.T) := by
  rw [← lcLeafSpecOn_univ]; exact lcLeaf_meetsOn _ hp hbd hviol hpick

end MinorDecomp

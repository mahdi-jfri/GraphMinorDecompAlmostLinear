module

public import MinorDecomp.Lean.LocalChipRecFacts
import MinorDecomp.Wram.FastArithHook

/-!
# The second recursive call of Korhonen's Lemma 7.3

After the call on `I` and `X ∪ {v}`, the call on `I` and `X` of the recursion of Lemma 7.3 makes
the call on `I ∪ inc(v)` and `X`. The program `lcTail` does this
part: it runs `lcSecond`, and then the recursion `lcRec` on `I ∪ inc(v)` and `X`. Its output is
the list of the sets with `LcCond` for `I ∪ inc(v)` and `X`, with at most
`chipTreeMaxNodes (s - lcInner I) (kB + 1 - |X|)` entries, or a violator.

The program `lcTail` calls `lcRec`, and `lcRec` calls `lcTail`. So `lcTail_meetsOn` assumes that
`lcRec` meets its specification on the calls of measure below `N` (`LcRecBelowOn`), and its own
specification `lcTailSpecOn w R N` asks that the measure of `I` and `X` be at most `N`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

/-- The input of `lcTail`: the input of `lcRec` and the vertex `v`. -/
structure LcTailIn where
  L : HGLayout
  S : HGState
  v : ℕ
  I : List ℕ
  irest : List ℕ
  X : List ℕ
  xrest : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  cb : List ℕ
  mb : List ℕ
  qb : List ℕ
  W : List ℕ
  orest : List ℕ
  s : ℕ
  kB : ℕ
  r : ℕ
  p : ℕ
  T : ℕ

/-- The facts that `lcTail` needs. -/
structure LcTailIn.Ok (w : ℕ) (x : LcTailIn) : Prop where
  hV : x.S.Valid
  hI : x.I.Nodup
  hIE : ∀ e ∈ x.I, e ∈ x.S.toHGraph.edges
  hX : x.X.Nodup
  hrk : x.S.toHGraph.rank ≤ x.r
  hT : x.p * (x.s + 1) ^ x.r ≤ x.T
  hn : 2 * x.T + 1 ≤ x.I.length + x.irest.length
  hxn : x.kB + 1 ≤ x.X.length + x.xrest.length
  hvO : x.r * (x.I.length + x.irest.length) ≤ x.vOut.length
  hbO : x.r * (x.I.length + x.irest.length) ≤ x.bdOut.length
  hcb : x.T + 1 ≤ x.cb.length
  hmb : x.mb.length = x.p + 1
  hqb : x.qb.length = x.T + 1
  hout : chipTreeMaxNodes (x.s - lcInner x.S.toHGraph x.I) (x.kB + 1 - x.X.length) * (x.T + 1) ≤
    x.orest.length
  hwI : x.I.length + x.irest.length + 2 < 2 ^ w
  hwk : x.kB + 2 < 2 ^ w
  hws : x.s + 2 < 2 ^ w
  hwT : x.T + 2 < 2 ^ w
  hwO : x.W.length + x.orest.length + 2 < 2 ^ w
  hA : LcAddrs w x.L x.S
  hv : x.v ∈ x.S.toHGraph.bd x.I.toFinset
  hVs : (x.S.toHGraph.edgeVerts x.I.toFinset).card ≤ x.s
  hIT : x.I.length ≤ x.T
  hXk : x.X.length ≤ x.kB

/-- The two ways `lcTail` ends: with the output `As₂` of the second call, or with a
violator. -/
@[expose] def LcTailOut (G : HGraph ℕ ℕ) (s kB T p : ℕ) (I X : List ℕ) (v : ℕ) (W orest : List ℕ)
    (c : ℕ) (mb' out' : List ℕ) (pos' : ℕ) : Prop :=
  (c = 0 ∧ ∃ As₂, (∀ A ∈ As₂, LcSound G s kB T I X A) ∧
      (∀ A, LcCond G s kB (I.toFinset ∪ G.incEdges v) X.toFinset A →
        ∃ B ∈ As₂, B.toFinset = A) ∧
      As₂.length ≤ chipTreeMaxNodes (s - lcInner G I) (kB + 1 - X.length) ∧
      out' = W ++ lcEnc As₂ ++ orest.drop (lcEnc As₂).length ∧
      pos' = W.length + (lcEnc As₂).length) ∨
    (c = 1 ∧ mb'.Nodup ∧ G.IsMultViolator p mb'.toFinset)

wram_def lcTail (secondP recP : ℕ)
    (descP, v, iP, iLen, xP, xLen, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, outP, posP, s,
      kB, r, p, T) {
  c2 := secondP(descP, v, iP, iLen, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, s, r, p, T)
  if c2 < 2 { return c2 }
  len := c2 - 2
  c3 := recP(descP, iP, len, xP, xLen, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, outP, posP,
    s, kB, r, p, T)
  return c3
}

/-- **The second recursive call, with the place of a violator**, for the calls of measure at most
`N`. For a closed set `R` of hyperedges that contains `I`, a violator that `lcTail` finds lies in
`R`. -/
@[expose] def lcTailSpecOn (w : ℕ) (R : Set ℕ) (N : ℕ) : Spec LcTailIn where
  pre := fun x args => ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ)
      (cntP : ℕ) (mP : ℕ) (qP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ) (a0 : ℕ) (a1 : ℕ),
    ⌜args = [x.L.descP, x.v, iP, x.I.length, xP, x.X.length, vOutP, bdOutP, hdrP, cP, cntP, mP,
        qP, emP, outP, posP, x.s, x.kB, x.r, x.p, x.T] ∧ x.Ok w ∧
      (∀ e ∈ x.I, e ∈ R) ∧ x.S.toHGraph.IsClosedSet R ∧
      (x.s + 1 - lcInner x.S.toHGraph x.I) + (x.kB + 1 - x.X.length) ≤ N ∧
      iP + (x.I.length + x.irest.length) < 2 ^ w ∧ xP + (x.X.length + x.xrest.length) < 2 ^ w ∧
      vOutP + x.vOut.length < 2 ^ w ∧ bdOutP + x.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧
      cntP + (x.s + 1 + 1) < 2 ^ w ∧ qP + (x.T + 1) < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list emP (List.replicate x.S.capE 0) *
    Assn.list iP (x.I ++ x.irest) * Assn.list xP (x.X ++ x.xrest) *
    Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list cP x.cb * Assn.list cntP (List.replicate (x.s + 1 + 1) 0) * Assn.list mP x.mb *
    Assn.list qP x.qb * Assn.list outP (x.W ++ x.orest) * (posP ↦ x.W.length)
  post := fun x args c => ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ)
      (cntP : ℕ) (mP : ℕ) (qP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ) (a0 : ℕ) (a1 : ℕ)
      (irest' : List ℕ) (xrest' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ) (cb' : List ℕ)
      (mb' : List ℕ) (qb' : List ℕ) (out' : List ℕ) (pos' : ℕ),
    ⌜args = [x.L.descP, x.v, iP, x.I.length, xP, x.X.length, vOutP, bdOutP, hdrP, cP, cntP, mP,
        qP, emP, outP, posP, x.s, x.kB, x.r, x.p, x.T] ∧
      irest'.length = x.irest.length ∧ xrest'.length = x.xrest.length ∧
      vOut'.length = x.vOut.length ∧ bdOut'.length = x.bdOut.length ∧
      cb'.length = x.cb.length ∧ mb'.length = x.mb.length ∧ qb'.length = x.qb.length ∧
      out'.length = (x.W ++ x.orest).length ∧
      LcTailOut x.S.toHGraph x.s x.kB x.T x.p x.I x.X x.v x.W x.orest c mb' out' pos' ∧
      (c = 1 → ∀ e ∈ mb', e ∈ R)⌝ *
    hgAssn x.L x.S * Assn.list emP (List.replicate x.S.capE 0) *
    Assn.list iP (x.I ++ irest') * Assn.list xP (x.X ++ xrest') *
    Assn.list vOutP vOut' * Assn.list bdOutP bdOut' * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list cP cb' * Assn.list cntP (List.replicate (x.s + 1 + 1) 0) * Assn.list mP mb' *
    Assn.list qP qb' * Assn.list outP out' * (posP ↦ pos')

set_option maxHeartbeats 3000000 in
theorem lcTail_meetsOn {w : ℕ} {p : Program} {g secondP recP N : ℕ} (R : Set ℕ)
    (hp : p.procs[g]? = some (lcTail secondP recP))
    (hsecond : Meets w p secondP ((lcSecondSpecOn w R).withCost fun x _ =>
      lcSecondCost x.T x.s x.r x.p))
    (hrec : LcRecBelowOn w R p recP N) :
    Meets w p g ((lcTailSpecOn w R N).withCost fun x _ =>
      lcSecondCost x.T x.s x.r x.p + lcChild₂Bound x.S.toHGraph x.I x.X x.s x.kB x.r x.p x.T +
        100) := by
  unfold LcRecBelowOn at hrec
  sep_enter ⟨L, S, v, I, irest, X, xrest, vOut, bdOut, cb, mb, qb, W, orest, s, kB, r, p, T⟩
    with hOk hIR hRc hmeas hiP hxP hvOutP hbdOutP hhdrP hcntP hqP
  obtain ⟨hV, hI, hIE, hX, hrk, hT, hn, hxn, hvO, hbO, hcb, hmb, hqb, hout, hwI, hwk, hws, hwT,
    hwO, hA, hvb, hVs, hIT, hXk⟩ := hOk
  simp only at *
  have hIs : I.toFinset ⊆ S.toHGraph.edges := fun e he => hIE e (List.mem_toFinset.mp he)
  have hvcap : v < S.capV :=
    edgeVerts_lt_capV hV hIs (S.toHGraph.bd_subset_edgeVerts hIs hvb)
  have hinS : lcInner S.toHGraph I ≤ s := le_trans (lcInner_le _ _) hVs
  have hrT : r * (T + 1) ≤ r * (I.length + irest.length) := Nat.mul_le_mul_left _ (by wr_omega)
  have hsOk : (LcSecondIn.mk L S v I irest vOut bdOut cb mb qb s r p T).Ok w :=
    ⟨hV, hvcap, hIE, hrk, hT, hIT, by dsimp only; wr_omega, by dsimp only; wr_omega,
      by dsimp only; wr_omega, hcb, hmb, hqb, hwI, hws, hwT, hA⟩
  have hvR : ∀ e ∈ S.toHGraph.incEdges v, e ∈ R := by
    intro e he
    obtain ⟨⟨f, hfI, hfG, hvf⟩, -⟩ := mem_bd.mp hvb
    obtain ⟨heG, hve⟩ := Finset.mem_filter.mp he
    exact hRc.mem_of_inc hfG heG (hIR f (List.mem_toFinset.mp hfI)) hvf hve
  sep_step from (LcSecondIn.mk L S v I irest vOut bdOut cb mb qb s r p T)
  have hso : LcSecondOut (LcSecondIn.mk L S v I irest vOut bdOut cb mb qb s r p T) c2 mb'
      iarr' := by assumption
  have hsoR : c2 = 1 → ∀ e ∈ mb', e ∈ R := by assumption
  simp only [LcSecondOut] at hso
  sep_step
  · rcases hso with ⟨hc, hia, Q, hQ, hbig⟩ | ⟨hc, hia, hM, hMv⟩ | ⟨hc, -⟩
    · subst hia
      sep_run
      exact Or.inl ⟨hc, [], by simp, LcOutOk.skip₂ hQ hbig, by simp, by simp [lcEnc],
        by simp [lcEnc]⟩
    · subst hia
      sep_run
    · wr_omega
  · rcases hso with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, hl2, hia⟩
    · wr_omega
    · wr_omega
    subst hia hc
    sep_step
    sep_step
    obtain rfl : len = (I ++ lcNew S v I).length := by wr_omega
    obtain ⟨N₂, hN₂⟩ : ∃ N₂, N₂ = lcNew S v I := ⟨_, rfl⟩
    rw [← hN₂] at hl2 ⊢
    have htot : (I ++ N₂).length + (irest.drop N₂.length).length = I.length + irest.length := by
      simp only [List.length_append, List.length_drop] at hl2 ⊢; wr_omega
    have hlt : lcInner S.toHGraph I < lcInner S.toHGraph (I ++ N₂) := by
      unfold lcInner; rw [hN₂, toFinset_lcNew hV hvcap I]; exact card_inner_lt hIs hvb
    have hIE2 : ∀ e ∈ I ++ N₂, e ∈ S.toHGraph.edges := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hIE e he
      · rw [hN₂, lcNew, List.mem_filter] at he
        exact (Finset.mem_filter.mp (hV.vEdges_mem hvcap he.1)).1
    have hIR2 : ∀ e ∈ I ++ N₂, e ∈ R := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hIR e he
      · rw [hN₂, lcNew, List.mem_filter] at he
        exact hvR e (hV.vEdges_mem hvcap he.1)
    have hB2 : lcBound S.toHGraph s kB (I ++ N₂) X ≤
        chipTreeMaxNodes (s - lcInner S.toHGraph I) (kB + 1 - X.length) :=
      chipTreeMaxNodes_mono (by wr_omega) le_rfl
    have hc2Ok : (LcRecIn.mk L S (I ++ N₂) (irest.drop N₂.length) X xrest vOut' bdOut' cb' mb'
        qb' W orest s kB r p T).Ok w := by
      refine ⟨hV, hN₂ ▸ nodup_lcNew hV hvcap hI, hIE2, hX, hrk, hT, ?_, hxn, ?_, ?_, ?_, ?_, ?_,
        (Nat.mul_le_mul_right _ hB2).trans hout, ?_, hwk, hws, hwT, hwO, hA⟩ <;> dsimp only <;>
        (try rw [htot]) <;> wr_omega
    sep_step from (LcRecIn.mk L S (I ++ N₂) (irest.drop N₂.length) X xrest vOut' bdOut' cb' mb'
        qb' W orest s kB r p T)
    rotate_left
    · unfold lcMeasure; dsimp only; wr_omega
    have h14 : LcRecOut S.toHGraph s kB T p (I ++ N₂) X W orest c3 mb'_1 out' pos' := by
      assumption
    have h14R : c3 = 1 → ∀ e ∈ mb'_1, e ∈ R := by assumption
    have hrank2 : ∀ e ∈ I ++ N₂, (S.toHGraph.inc e).card ≤ r := fun e he =>
      card_inc_le_of_rank hrk (hIE2 e he)
    have hcost := lcRecCost_child₂ (I := I) (X := X) (s := s) (kB := kB) (p := p) hrank2 hl2 hlt
    have hI2 : (I ++ N₂).toFinset = I.toFinset ∪ S.toHGraph.incEdges v := by
      rw [hN₂]; exact toFinset_lcNew hV hvcap I
    sep_apply (show Assn.list iP (I ++ N₂ ++ irest') = Assn.list iP (I ++ (N₂ ++ irest')) by simp)
    sep_run
    · rcases h14 with ⟨hc, As₂, hAs₂, ho, hpo⟩ | ⟨hc, hM, hMv⟩
      · have h := LcOutOk.child₂ hAs₂ hI2 hlt
        exact Or.inl ⟨hc, As₂, h.1, h.2.1, h.2.2, ho, hpo⟩
      · exact Or.inr ⟨hc, hM, hMv⟩

end MinorDecomp

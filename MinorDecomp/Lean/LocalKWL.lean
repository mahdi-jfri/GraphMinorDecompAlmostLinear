module

public import MinorDecomp.Lean.LocalKWLCost
import MinorDecomp.Wram.FastArithHook

/-!
# Korhonen's Lemma 7.4 as a program

Lemma 7.4 takes an `(s, k)`-unbreakable hypergraph `G`, a set
`A ⊆ E(G)` and a number `p`. In `|A| p s^{O(k + rank(G))} 2^{O(λ(A))}` steps it returns a
multiplicity-`p`-violator, or it concludes that `Ā` is `k`-well-linked, or it returns a set
`B₁ ⊆ Ā` such that, for `B₂ = Ā \ B₁`, `|V(B₁)| < s`, `λ(B₁) < λ(A)`, `λ(B₂) < λ(A)`,
`λ(B₁) < k` or `λ(B₂) < k`, and both `co(B₁)` and `co(B₂)` are linked into `A` (`KwSplit`).

The program `kwMain` follows the proof. It computes `bd(A)` (`hgComputeBd`), marks `A`, sets
`T = p s^r` (`lcPow`) and runs `kwLoop` over all `3^{λ(A)}` guesses of the sets `X ⊆ Z ⊆ bd(A)`
(see `LocalKWLGuess.lean` for one guess). The best value starts at `2 λ(A)`, which is more than
the value `λ(B₁) + λ(B₂) + 1` of every candidate (`kwSum_lt`). So if it is unchanged, no guess
found a candidate, and `Ā` is `k`-well-linked (`kw_wl_on`). Otherwise the best candidate has the
least sum over all witnesses, and so both complements are linked into `A` (`kw_split_on`).

The rank bound `r ≥ rank(G)` is an input, and so are all work arrays. The cost is at most a
constant times `kwMainBound` (`kwMain_meets`), which is `|A| p s^{O(k + r)} 2^{O(λ(A))}` for
`s ≥ 2` (`LocalKWLCost.lean`). The program does not call Lemmas 7.1 and 7.2, since Korhonen's
proof of Lemma 7.4 calls only Lemma 7.3.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

variable {G : HGraph ℕ ℕ}

/-! ## The three ends -/

/-- The third end of Lemma 7.4: `B` is the set `B₁` and `Ā \ B` is `B₂`. -/
@[expose] def KwSplit (G : HGraph ℕ ℕ) (s k : ℕ) (A B : Finset ℕ) : Prop :=
  B ⊆ G.compl A ∧ (G.edgeVerts B).card < s ∧
    G.lam B < G.lam A ∧ G.lam (G.compl A \ B) < G.lam A ∧
    (G.lam B < k ∨ G.lam (G.compl A \ B) < k) ∧
    G.IsLinkedInto (G.compl B) A ∧ G.IsLinkedInto (G.compl (G.compl A \ B)) A

/-- The three ends of Lemma 7.4 for the return value `c`: `1` with a violator in `mb`, `0`
when `Ā` is `k`-well-linked, and `c ≥ 2` with `B₁` the first `c - 2` entries of `best`. -/
@[expose] def KwMainOut (G : HGraph ℕ ℕ) (s k p : ℕ) (A : List ℕ) (c : ℕ) (mb best : List ℕ) : Prop :=
  (c = 1 ∧ mb.Nodup ∧ G.IsMultViolator p mb.toFinset) ∨
    (c = 0 ∧ G.IsKWellLinked k (G.compl A.toFinset)) ∨
    (2 ≤ c ∧ c - 2 ≤ best.length ∧ (best.take (c - 2)).Nodup ∧
      KwSplit G s k A.toFinset (best.take (c - 2)).toFinset)

private lemma not_kwl_of_witness {k : ℕ} {A C₁ C₂ : Finset ℕ} (h : G.IsSymNonKWLWitness k A C₁ C₂) :
    ¬ G.IsKWellLinked k A := by
  intro hk
  obtain ⟨hu, hd, h1, h2, h3⟩ := h
  rcases hk C₁ C₂ hu hd with h | h | ⟨h4, h5⟩ <;> wr_omega

/-- If the loop ends with `0`, then every witness has sum at least `bv - 1`, and some witness
exists only if `bv < 2 λ(A)`. Both follow from a key of the witness (`exists_kwKey_on`). -/
private lemma kw_key_bound {s k : ℕ} {A bdl : List ℕ} {bv : ℕ} {R : Set ℕ}
    (hA : A.toFinset ⊆ G.edges) (hR : G.IsClosedSet R) (hAR : A.toFinset ⊆ G.edgesIn R)
    (hun : G.IsUnbreakableOn R s k) (hbdl : bdl.toFinset = G.bd A.toFinset)
    (hall : ∀ E : List ℕ, E.length = bdl.length → (∀ x ∈ E, x < 3) → KwAll G s k A bdl E bv)
    {C₁ C₂ : Finset ℕ} (hW : G.IsSymNonKWLWitness k (G.compl A.toFinset) C₁ C₂) :
    bv ≤ G.lam C₁ + G.lam C₂ + 1 ∧ bv < 2 * G.lam A.toFinset := by
  obtain ⟨D, B, hDl, hD3, hkey⟩ := exists_kwKey_on hA hR hAR hun (not_kwl_of_witness hW) hbdl
  have h1 := hall D hDl hD3 B hkey
  have h2 := hkey.min C₁ C₂ hW
  have h3 := kwSum_lt hkey.cand
  constructor <;> wr_omega

/-- **The second end**, for `G` unbreakable on a closed set `R` that contains `A`. If the best
value is still `2 λ(A)`, then `Ā` is `k`-well-linked. -/
lemma kw_wl_on {s k : ℕ} {A bdl : List ℕ} {R : Set ℕ} (hA : A.toFinset ⊆ G.edges)
    (hR : G.IsClosedSet R) (hAR : A.toFinset ⊆ G.edgesIn R) (hun : G.IsUnbreakableOn R s k)
    (hbdl : bdl.toFinset = G.bd A.toFinset)
    (hall : ∀ E : List ℕ, E.length = bdl.length → (∀ x ∈ E, x < 3) →
      KwAll G s k A bdl E (2 * G.lam A.toFinset)) :
    G.IsKWellLinked k (G.compl A.toFinset) := by
  by_contra hnot
  obtain ⟨D, B, hDl, hD3, hkey⟩ := exists_kwKey_on hA hR hAR hun hnot hbdl
  have h1 := hall D hDl hD3 B hkey
  have h3 := kwSum_lt hkey.cand
  wr_omega

/-- **The third end**, for `G` unbreakable on a closed set `R` that contains `A`. If the best
value is below `2 λ(A)`, then the best set is `B₁`. -/
lemma kw_split_on {s k : ℕ} {A bdl best : List ℕ} {bv bl : ℕ} {R : Set ℕ}
    (hA : A.toFinset ⊆ G.edges) (hR : G.IsClosedSet R) (hAR : A.toFinset ⊆ G.edgesIn R)
    (hun : G.IsUnbreakableOn R s k) (hbdl : bdl.toFinset = G.bd A.toFinset)
    (hall : ∀ E : List ℕ, E.length = bdl.length → (∀ x ∈ E, x < 3) → KwAll G s k A bdl E bv)
    (hbest : KwBest G s k A bv bl best) (hlt : bv < 2 * G.lam A.toFinset) :
    bl ≤ best.length ∧ (best.take bl).Nodup ∧ KwSplit G s k A.toFinset (best.take bl).toFinset := by
  obtain ⟨hbl, hnd, hC, hbv⟩ := hbest hlt
  refine ⟨hbl, hnd, ?_⟩
  have hmin : ∀ C₁ C₂ : Finset ℕ, G.IsSymNonKWLWitness k (G.compl A.toFinset) C₁ C₂ →
      kwSum G A.toFinset (best.take bl).toFinset ≤ G.lam C₁ + G.lam C₂ := fun C₁ C₂ hW => by
    have := (kw_key_bound hA hR hAR hun hbdl hall hW).1
    wr_omega
  obtain ⟨hl1, hl2⟩ := kwCand_linked hA hC hmin
  obtain ⟨⟨hu, -, h1, h2, h3⟩, h4⟩ := hC
  rw [lam_compl] at h1 h2
  exact ⟨by rw [← hu]; exact Finset.subset_union_left, h4, h1, h2, h3, hl1, hl2⟩

/-! ## The program -/

/-- The input of `kwMain`: the store, `A` in the array of `aP` followed by `arest`, and the work
arrays. -/
structure KwMainIn where
  L : HGLayout
  S : HGState
  A : List ℕ
  arest : List ℕ
  bdA : List ℕ
  dbuf : List ℕ
  xbuf : List ℕ
  zbuf : List ℕ
  ibuf : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  cb : List ℕ
  mb : List ℕ
  qb : List ℕ
  out : List ℕ
  best : List ℕ
  s : ℕ
  k : ℕ
  r : ℕ
  p : ℕ

/-- The bound `T = p s^r` on the number of hyperedges of the sets of the search. -/
@[expose] abbrev KwMainIn.T (x : KwMainIn) : ℕ := x.p * x.s ^ x.r

/-- The facts that `kwMain` needs: the hypotheses of Lemma 7.4, a rank bound `r`, arrays that
are long enough, and numbers that fit in a word. -/
structure KwMainIn.Ok (w : ℕ) (x : KwMainIn) : Prop where
  hV : x.S.Valid
  hAn : x.A.Nodup
  hAE : ∀ e ∈ x.A, e ∈ x.S.toHGraph.edges
  hrk : x.S.toHGraph.rank ≤ x.r
  hs : 1 ≤ x.s
  hk : 1 ≤ x.k
  hun : x.S.toHGraph.IsUnbreakable x.s x.k
  hbA : x.A.length * x.r ≤ x.bdA.length
  hdb : x.A.length * x.r ≤ x.dbuf.length
  hxb : x.A.length * x.r ≤ x.xbuf.length
  hzb : x.A.length * x.r + x.k ≤ x.zbuf.length
  hib : x.A.length + 2 * x.T + 1 ≤ x.ibuf.length
  hTa : x.T ≤ x.arest.length
  hTb : x.T ≤ x.best.length
  hvO : x.r * x.ibuf.length ≤ x.vOut.length
  hbO : x.r * x.ibuf.length ≤ x.bdOut.length
  hcb : x.T + 1 ≤ x.cb.length
  hmb : x.mb.length = x.p + 1
  hqb : x.qb.length = x.T + 1
  hout : chipTreeMaxNodes x.s x.k * (x.T + 1) ≤ x.out.length
  hwD : x.A.length * x.r + x.k + 4 < 2 ^ w
  hwI : x.ibuf.length + 2 < 2 ^ w
  hwA : x.A.length + x.arest.length + 2 < 2 ^ w
  hws : x.s + 2 < 2 ^ w
  hwO : x.out.length + 2 < 2 ^ w
  hwv : x.vOut.length + 1 < 2 ^ w
  hwb : 2 * x.bdOut.length + 2 < 2 ^ w
  hwB : x.best.length + 2 < 2 ^ w
  hA : LcAddrs w x.L x.S

/-- The facts that `kwMain` needs for a closed set `R` of hyperedges: those of `KwMainIn.Ok`, with
`A ⊆ R` and unbreakability on `R` in place of unbreakability of the whole hypergraph. For `R` the
set of all hyperedges these are the facts of `KwMainIn.Ok` (`KwMainIn.okOn_univ`). -/
structure KwMainIn.OkOn (w : ℕ) (R : Set ℕ) (x : KwMainIn) : Prop where
  hV : x.S.Valid
  hAn : x.A.Nodup
  hAE : ∀ e ∈ x.A, e ∈ x.S.toHGraph.edges
  hrk : x.S.toHGraph.rank ≤ x.r
  hs : 1 ≤ x.s
  hk : 1 ≤ x.k
  hR : x.S.toHGraph.IsClosedSet R
  hAR : ∀ e ∈ x.A, e ∈ R
  hun : x.S.toHGraph.IsUnbreakableOn R x.s x.k
  hbA : x.A.length * x.r ≤ x.bdA.length
  hdb : x.A.length * x.r ≤ x.dbuf.length
  hxb : x.A.length * x.r ≤ x.xbuf.length
  hzb : x.A.length * x.r + x.k ≤ x.zbuf.length
  hib : x.A.length + 2 * x.T + 1 ≤ x.ibuf.length
  hTa : x.T ≤ x.arest.length
  hTb : x.T ≤ x.best.length
  hvO : x.r * x.ibuf.length ≤ x.vOut.length
  hbO : x.r * x.ibuf.length ≤ x.bdOut.length
  hcb : x.T + 1 ≤ x.cb.length
  hmb : x.mb.length = x.p + 1
  hqb : x.qb.length = x.T + 1
  hout : chipTreeMaxNodes x.s x.k * (x.T + 1) ≤ x.out.length
  hwD : x.A.length * x.r + x.k + 4 < 2 ^ w
  hwI : x.ibuf.length + 2 < 2 ^ w
  hwA : x.A.length + x.arest.length + 2 < 2 ^ w
  hws : x.s + 2 < 2 ^ w
  hwO : x.out.length + 2 < 2 ^ w
  hwv : x.vOut.length + 1 < 2 ^ w
  hwb : 2 * x.bdOut.length + 2 < 2 ^ w
  hwB : x.best.length + 2 < 2 ^ w
  hA : LcAddrs w x.L x.S

lemma KwMainIn.okOn_univ {w : ℕ} {x : KwMainIn} : x.OkOn w Set.univ ↔ x.Ok w :=
  ⟨fun h => ⟨h.hV, h.hAn, h.hAE, h.hrk, h.hs, h.hk, isUnbreakableOn_univ_iff.mp h.hun, h.hbA, h.hdb, h.hxb, h.hzb, h.hib, h.hTa, h.hTb, h.hvO, h.hbO, h.hcb, h.hmb, h.hqb, h.hout, h.hwD, h.hwI, h.hwA, h.hws, h.hwO, h.hwv, h.hwb, h.hwB, h.hA⟩,
    fun h => ⟨h.hV, h.hAn, h.hAE, h.hrk, h.hs, h.hk, HGraph.isClosedSet_univ _, fun _ _ => Set.mem_univ _, h.hun.unbreakableOn_univ, h.hbA, h.hdb, h.hxb, h.hzb, h.hib, h.hTa, h.hTb, h.hvO, h.hbO, h.hcb, h.hmb, h.hqb, h.hout, h.hwD, h.hwI, h.hwA, h.hws, h.hwO, h.hwv, h.hwb, h.hwB, h.hA⟩⟩

wram_def kwMain (bdP markP powP loopP : ℕ)
    (descP, aP, aLen, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP, hdrP, cP, cntP, mP, qP,
      outP, posP, bestP, resP, s, k, r, p) {
  beta := bdP(descP, aP, aLen, vOutP, bdAP, hdrP)
  x := markP(emAP, aP, aLen, 1)
  T := powP(p, s, r)
  t2 := beta + beta
  mem[resP] := t2
  s1 := s - 1
  c := loopP(descP, bdAP, dP, beta, xsP, zP, emAP, iP, aP, aLen, emP, vOutP, bdOutP, hdrP, cP,
    cntP, mP, qP, outP, posP, bestP, resP, s1, k, r, p, T, beta)
  y := markP(emAP, aP, aLen, 0)
  if c == 1 { return 1 }
  bv := mem[resP]
  if bv == t2 { return 0 }
  bl := mem[resP + 1]
  c2 := bl + 2
  return c2
}

/-- **Korhonen's Lemma 7.4.** The return value `c` and the arrays of `mb` and `best` give one of
the three ends (`KwMainOut`). -/
@[expose] def kwMainSpec (w : ℕ) : Spec KwMainIn where
  pre := fun x args => ⨆ (aP : ℕ) (bdAP : ℕ) (dP : ℕ) (xsP : ℕ) (zP : ℕ) (emAP : ℕ) (iP : ℕ)
      (emP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ) (qP : ℕ)
      (outP : ℕ) (posP : ℕ) (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ) (b0 : ℕ) (b1 : ℕ),
    ⌜args = [x.L.descP, aP, x.A.length, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP, hdrP,
        cP, cntP, mP, qP, outP, posP, bestP, resP, x.s, x.k, x.r, x.p] ∧ x.Ok w ∧
      aP + (x.A.length + x.arest.length) < 2 ^ w ∧ bdAP + x.bdA.length < 2 ^ w ∧
      xsP + x.xbuf.length < 2 ^ w ∧ zP + x.zbuf.length < 2 ^ w ∧ iP + x.ibuf.length < 2 ^ w ∧
      vOutP + x.vOut.length < 2 ^ w ∧ bdOutP + x.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧
      cntP + (x.s + 1) < 2 ^ w ∧ qP + (x.T + 1) < 2 ^ w ∧ outP + x.out.length < 2 ^ w ∧
      bestP + x.best.length < 2 ^ w ∧ resP + 2 < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list aP (x.A ++ x.arest) * Assn.list bdAP x.bdA *
    Assn.list dP x.dbuf * Assn.list xsP x.xbuf * Assn.list zP x.zbuf *
    Assn.list emAP (List.replicate x.S.capE 0) * Assn.list iP x.ibuf *
    Assn.list emP (List.replicate x.S.capE 0) * Assn.list vOutP x.vOut *
    Assn.list bdOutP x.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP x.cb *
    Assn.list cntP (List.replicate (x.s + 1) 0) * Assn.list mP x.mb * Assn.list qP x.qb *
    Assn.list outP x.out * (posP ↦ z) * Assn.list bestP x.best * (resP ↦ b0) * (resP + 1 ↦ b1)
  post := fun x args c => ⨆ (aP : ℕ) (bdAP : ℕ) (dP : ℕ) (xsP : ℕ) (zP : ℕ) (emAP : ℕ)
      (iP : ℕ) (emP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ)
      (qP : ℕ) (outP : ℕ) (posP : ℕ) (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ) (b0 : ℕ)
      (b1 : ℕ) (arest' : List ℕ) (bdA' : List ℕ) (dbuf' : List ℕ) (xbuf' : List ℕ)
      (zbuf' : List ℕ) (ibuf' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ) (cb' : List ℕ)
      (mb' : List ℕ) (qb' : List ℕ) (out' : List ℕ) (best' : List ℕ),
    ⌜args = [x.L.descP, aP, x.A.length, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP, hdrP,
        cP, cntP, mP, qP, outP, posP, bestP, resP, x.s, x.k, x.r, x.p] ∧
      arest'.length = x.arest.length ∧ bdA'.length = x.bdA.length ∧
      dbuf'.length = x.dbuf.length ∧ xbuf'.length = x.xbuf.length ∧
      zbuf'.length = x.zbuf.length ∧ ibuf'.length = x.ibuf.length ∧
      vOut'.length = x.vOut.length ∧ bdOut'.length = x.bdOut.length ∧
      cb'.length = x.cb.length ∧ mb'.length = x.mb.length ∧ qb'.length = x.qb.length ∧
      out'.length = x.out.length ∧ best'.length = x.best.length ∧
      KwMainOut x.S.toHGraph x.s x.k x.p x.A c mb' best'⌝ *
    hgAssn x.L x.S * Assn.list aP (x.A ++ arest') * Assn.list bdAP bdA' *
    Assn.list dP dbuf' * Assn.list xsP xbuf' * Assn.list zP zbuf' *
    Assn.list emAP (List.replicate x.S.capE 0) * Assn.list iP ibuf' *
    Assn.list emP (List.replicate x.S.capE 0) * Assn.list vOutP vOut' *
    Assn.list bdOutP bdOut' * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP cb' *
    Assn.list cntP (List.replicate (x.s + 1) 0) * Assn.list mP mb' * Assn.list qP qb' *
    Assn.list outP out' * (posP ↦ z) * Assn.list bestP best' * (resP ↦ b0) * (resP + 1 ↦ b1)

/-- **Korhonen's Lemma 7.4 for a closed set.** Let `R` be a closed set of hyperedges that contains
`A`, such that the hyperedges in `R` form an `(s, k)`-unbreakable hypergraph. The return value
`c` and the arrays of `mb` and `best` give one of the three ends (`KwMainOut`), and a violator
lies in `R`. For `R` the set of all hyperedges this is `kwMainSpec` (`kwMainSpecOn_univ`). -/
@[expose] def kwMainSpecOn (w : ℕ) (R : Set ℕ) : Spec KwMainIn where
  pre := fun x args => ⨆ (aP : ℕ) (bdAP : ℕ) (dP : ℕ) (xsP : ℕ) (zP : ℕ) (emAP : ℕ) (iP : ℕ)
      (emP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ) (qP : ℕ)
      (outP : ℕ) (posP : ℕ) (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ) (b0 : ℕ) (b1 : ℕ),
    ⌜args = [x.L.descP, aP, x.A.length, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP, hdrP,
        cP, cntP, mP, qP, outP, posP, bestP, resP, x.s, x.k, x.r, x.p] ∧ x.OkOn w R ∧
      aP + (x.A.length + x.arest.length) < 2 ^ w ∧ bdAP + x.bdA.length < 2 ^ w ∧
      xsP + x.xbuf.length < 2 ^ w ∧ zP + x.zbuf.length < 2 ^ w ∧ iP + x.ibuf.length < 2 ^ w ∧
      vOutP + x.vOut.length < 2 ^ w ∧ bdOutP + x.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧
      cntP + (x.s + 1) < 2 ^ w ∧ qP + (x.T + 1) < 2 ^ w ∧ outP + x.out.length < 2 ^ w ∧
      bestP + x.best.length < 2 ^ w ∧ resP + 2 < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list aP (x.A ++ x.arest) * Assn.list bdAP x.bdA *
    Assn.list dP x.dbuf * Assn.list xsP x.xbuf * Assn.list zP x.zbuf *
    Assn.list emAP (List.replicate x.S.capE 0) * Assn.list iP x.ibuf *
    Assn.list emP (List.replicate x.S.capE 0) * Assn.list vOutP x.vOut *
    Assn.list bdOutP x.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP x.cb *
    Assn.list cntP (List.replicate (x.s + 1) 0) * Assn.list mP x.mb * Assn.list qP x.qb *
    Assn.list outP x.out * (posP ↦ z) * Assn.list bestP x.best * (resP ↦ b0) * (resP + 1 ↦ b1)
  post := fun x args c => ⨆ (aP : ℕ) (bdAP : ℕ) (dP : ℕ) (xsP : ℕ) (zP : ℕ) (emAP : ℕ)
      (iP : ℕ) (emP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ)
      (qP : ℕ) (outP : ℕ) (posP : ℕ) (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ) (b0 : ℕ)
      (b1 : ℕ) (arest' : List ℕ) (bdA' : List ℕ) (dbuf' : List ℕ) (xbuf' : List ℕ)
      (zbuf' : List ℕ) (ibuf' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ) (cb' : List ℕ)
      (mb' : List ℕ) (qb' : List ℕ) (out' : List ℕ) (best' : List ℕ),
    ⌜args = [x.L.descP, aP, x.A.length, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP, hdrP,
        cP, cntP, mP, qP, outP, posP, bestP, resP, x.s, x.k, x.r, x.p] ∧
      arest'.length = x.arest.length ∧ bdA'.length = x.bdA.length ∧
      dbuf'.length = x.dbuf.length ∧ xbuf'.length = x.xbuf.length ∧
      zbuf'.length = x.zbuf.length ∧ ibuf'.length = x.ibuf.length ∧
      vOut'.length = x.vOut.length ∧ bdOut'.length = x.bdOut.length ∧
      cb'.length = x.cb.length ∧ mb'.length = x.mb.length ∧ qb'.length = x.qb.length ∧
      out'.length = x.out.length ∧ best'.length = x.best.length ∧
      KwMainOut x.S.toHGraph x.s x.k x.p x.A c mb' best' ∧ (c = 1 → ∀ e ∈ mb', e ∈ R)⌝ *
    hgAssn x.L x.S * Assn.list aP (x.A ++ arest') * Assn.list bdAP bdA' *
    Assn.list dP dbuf' * Assn.list xsP xbuf' * Assn.list zP zbuf' *
    Assn.list emAP (List.replicate x.S.capE 0) * Assn.list iP ibuf' *
    Assn.list emP (List.replicate x.S.capE 0) * Assn.list vOutP vOut' *
    Assn.list bdOutP bdOut' * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP cb' *
    Assn.list cntP (List.replicate (x.s + 1) 0) * Assn.list mP mb' * Assn.list qP qb' *
    Assn.list outP out' * (posP ↦ z) * Assn.list bestP best' * (resP ↦ b0) * (resP + 1 ↦ b1)

lemma kwMainSpecOn_univ (w : ℕ) : kwMainSpecOn w Set.univ = kwMainSpec w := by
  simp only [kwMainSpecOn, kwMainSpec, KwMainIn.okOn_univ, Set.mem_univ, implies_true, and_true]

set_option maxHeartbeats 4000000 in
theorem kwMain_meetsOn {w : ℕ} {p : Program} {f bdP markP powP loopP : ℕ} (R : Set ℕ)
    (hp : p.procs[f]? = some (kwMain bdP markP powP loopP))
    (hbd : Meets w p bdP ((hgComputeBdSpec w).withCost fun x _ =>
      220 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 150))
    (hmark : Meets w p markP ((lcMarkListSpec w).withCost fun x _ => 22 * x.2.2.1 + 15))
    (hpow : Meets w p powP ((lcPowSpec w).withCost fun x _ => 20 * x.2.2 + 20))
    (hloop : Meets w p loopP ((kwLoopSpecOn w R).withCost fun x _ =>
      kwLoopCost x.A.length x.D.length x.s1 x.k x.r x.p x.T)) :
    Meets w p f ((kwMainSpecOn w R).withCost fun x _ =>
      kwMainCost x.A.length (x.S.toHGraph.lam x.A.toFinset) x.s x.k x.r x.p) := by
  sep_enter ⟨L, S, A, arest, bdA, dbuf, xbuf, zbuf, ibuf, vOut, bdOut, cb, mb, qb, out, best, s,
      k, r, p⟩
    with hOk haP hbAP hxsP hzP hiP hvOutP hbdOutP hhdrP hcntP hqP houtP hbestP hresP
  obtain ⟨hV, hAn, hAE, hrk, hs, hk, hR, hAR, hun, hbA, hdb, hxb, hzb, hib, hTa, hTb, hvO, hbO, hcb, hmb,
    hqb, hout, hwD, hwI, hwA, hws, hwO, hwv, hwb, hwB, hA⟩ := hOk
  dsimp only [KwMainIn.T] at *
  have hAs : A.toFinset ⊆ S.toHGraph.edges := fun e he => hAE e (List.mem_toFinset.mp he)
  have hAR' : A.toFinset ⊆ S.toHGraph.edgesIn R := fun e he =>
    mem_edgesIn.mpr ⟨hAs he, hAR e (List.mem_toFinset.mp he)⟩
  have hr : ∀ e ∈ A, (S.toHGraph.inc e).card ≤ r := fun e he =>
    card_inc_le_of_rank hrk (hAE e he)
  have hsum : (A.map fun e => (S.toHGraph.inc e).card).sum ≤ A.length * r :=
    sum_card_le_of_rank hr
  have hlamA : S.toHGraph.lam A.toFinset ≤ A.length * r :=
    (hgOps_lam_le_sum_inc _ hAE).trans hsum
  have hesw := edgeSetWork_le_of_rank hr
  have hAc : ∀ e ∈ A, e < S.capE := fun e he => hV.lt_capE (hAE e he)
  have hAI : A.length ≤ ibuf.length := by wr_omega
  have hAr : A.length * r ≤ bdOut.length :=
    le_trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hAI) hbO
  have hAv : A.length * r ≤ vOut.length :=
    le_trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hAI) hvO
  obtain ⟨hdesc, hvD, -, hvM, heH, hiV, -, -, heiN⟩ := id hA
  -- `β = λ(A)` and `bd(A)` in the array of `bdAP`
  sep_apply (Assn.list_append aP A arest)
  have haP' : aP + A.length < 2 ^ w := by wr_omega
  have hsv : (A.map fun e => (S.toHGraph.inc e).card).sum ≤ vOut.length := by wr_omega
  have hsb : (A.map fun e => (S.toHGraph.inc e).card).sum ≤ bdA.length := by wr_omega
  have hwA' : A.length + 1 < 2 ^ w := by wr_omega
  sep_step from (L, S, A, vOut, bdA)
  rename' vOut' => vOutB, bdOut' => bdAB
  have hb3 : beta = S.toHGraph.lam A.toFinset := by assumption
  have hb1 : (bdAB.take beta).Nodup := by rwa [hb3]
  have hb2 : (bdAB.take beta).toFinset = S.toHGraph.bd A.toFinset := by rwa [hb3]
  have hvB : vOutB.length = vOut.length := by assumption
  have hbB : bdAB.length = bdA.length := by assumption
  sep_apply (Assn.list_append aP A arest).symm
  -- mark `A`
  have htk : (A ++ arest).take A.length = A := by simp
  have hmk : ∀ e ∈ (A ++ arest).take A.length, e < (List.replicate S.capE 0).length := by
    rw [htk, List.length_replicate]; exact hAc
  have hnA : A.length ≤ (A ++ arest).length := by simp
  sep_step from (List.replicate S.capE 0, A ++ arest, A.length, 1)
  sep_apply (show Assn.list emAP (lcMarks (List.replicate S.capE 0) ((A ++ arest).take A.length)
      1) = Assn.list emAP (lcMarks (List.replicate S.capE 0) A 1) by rw [htk])
  -- `T = p s^r`
  have hpw : p * s ^ r < 2 ^ w := by wr_omega
  sep_step from (p, s, r)
  have hT : T = p * s ^ r := by assumption
  subst hT
  -- the best value `2 λ(A)`, and `s1 = s - 1`
  have h2b : beta + beta < 2 ^ w := by wr_omega
  sep_step
  sep_step
  sep_step
  -- the loop over all guesses
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, D₀ = dbuf.take beta := ⟨_, rfl⟩
  have hD₀l : D₀.length = beta := by rw [hD₀, List.length_take]; wr_omega
  obtain ⟨bdl, hbdl⟩ : ∃ bdl, bdl = bdAB.take beta := ⟨_, rfl⟩
  have hbdll : bdl.length = beta := by rw [hbdl, List.length_take]; wr_omega
  sep_apply (show Assn.list dP dbuf =
      Assn.list dP D₀ * Assn.list (dP + D₀.length) (dbuf.drop beta) by
    rw [← Assn.list_append, hD₀, List.take_append_drop])
  sep_apply (show Assn.list bdAP bdAB =
      Assn.list bdAP bdl * Assn.list (bdAP + bdl.length) (bdAB.drop beta) by
    rw [← Assn.list_append, hbdl, List.take_append_drop])
  sep_apply (show Assn.list cntP (List.replicate (s + 1) 0) =
      Assn.list cntP (List.replicate (s - 1 + 1 + 1) 0) by rw [show s - 1 + 1 + 1 = s + 1 by wr_omega])
  have hbv : ∀ v ∈ bdl, v < S.capV := by
    intro v hv
    have h1 : v ∈ S.toHGraph.bd A.toFinset := by
      rw [← hb2, ← hbdl]; exact List.mem_toFinset.mpr hv
    exact edgeVerts_lt_capV hV hAs (S.toHGraph.bd_subset_edgeVerts hAs h1)
  have hbR : ∀ v ∈ bdl, ∀ e ∈ S.toHGraph.incEdges v, e ∈ R := by
    intro v hv e he
    have h1 : v ∈ S.toHGraph.bd A.toFinset := by
      rw [← hb2, ← hbdl]; exact List.mem_toFinset.mpr hv
    obtain ⟨f, hf, hvf⟩ := mem_edgeVerts.mp (S.toHGraph.bd_subset_edgeVerts hAs h1)
    obtain ⟨heG, hve⟩ := Finset.mem_filter.mp he
    exact hR.mem_of_inc (hAs hf) heG (hAR f (List.mem_toFinset.mp hf)) hvf hve
  have hbest0 : KwBest S.toHGraph (s - 1 + 1) k A (beta + beta) b1 best := by
    rw [show beta + beta = 2 * S.toHGraph.lam A.toFinset by wr_omega]
    exact kwBest_init _ _ _ _ _ _
  have hOkL : (KwGuessIn.mk L S A arest bdl D₀ xbuf zbuf ibuf vOutB bdOut cb mb qb out best
      (beta + beta) b1 (s - 1) k r p (p * s ^ r)).Ok w := by
    refine ⟨hV, hAn, hAE, by rw [hbdl]; exact hb1, hbv, by dsimp only; wr_omega, hrk, hk,
      by dsimp only; rw [Nat.sub_add_cancel hs], by dsimp only; wr_omega, by dsimp only; wr_omega,
      hib, hTa, hTb, by dsimp only; wr_omega, hbO, hcb, hmb, hqb,
      by dsimp only; rw [Nat.sub_add_cancel hs]; exact hout, by dsimp only; wr_omega, hwI, hwA,
      by dsimp only; wr_omega, hwO, by dsimp only; wr_omega, hwb, hbest0, hA⟩
  have hvOutP' : vOutP + vOutB.length < 2 ^ w := by wr_omega
  have hcntP' : cntP + (s - 1 + 1 + 1) < 2 ^ w := by wr_omega
  sep_step from (KwGuessIn.mk L S A arest bdl D₀ xbuf zbuf ibuf vOutB bdOut cb mb qb out best
    (beta + beta) b1 (s - 1) k r p (p * s ^ r))
  have hlo : KwLoopOut S.toHGraph (s - 1 + 1) k p A bdl c mb' bv' := by assumption
  have hloR : c = 1 → ∀ e ∈ mb', e ∈ R := by assumption
  have hbe : KwBest S.toHGraph (s - 1 + 1) k A bv' bl' best' := by assumption
  have hle : bv' ≤ beta + beta := by assumption
  have hDl' : D'.length = D₀.length := by assumption
  rw [Nat.sub_add_cancel hs] at hlo hbe
  have hbdlF : bdl.toFinset = S.toHGraph.bd A.toFinset := by rw [hbdl]; exact hb2
  have hl1 : (bdl ++ bdAB.drop beta).length = bdA.length := by simp; wr_omega
  have hl2 : (D' ++ dbuf.drop beta).length = dbuf.length := by simp; wr_omega
  clear hOkL hbest0 hbv hb1 hb2 hbA hdb hxb hzb hib hTa hTb hvO hbO hcb hmb hqb hout hwD hwI hws
    hwO hwv hwb hrk hA hsum hlamA hAr hAv hdesc hvD hvM heH hiV heiN haP' hsv hsb hwA' htk hmk
    hnA hpw hvOutP' hcntP' hr hbAP hxsP hzP hiP hvOutP hbdOutP hhdrP hcntP hqP houtP
  -- unmark `A`
  have htk' : (A ++ arest').take A.length = A := by simp
  have hmk' : ∀ e ∈ (A ++ arest').take A.length,
      e < (lcMarks (List.replicate S.capE 0) A 1).length := by
    rw [htk', length_lcMarks, List.length_replicate]; exact hAc
  have hnA' : A.length ≤ (A ++ arest').length := by simp
  sep_step from (lcMarks (List.replicate S.capE 0) A 1, A ++ arest', A.length, 0)
  have hum : lcMarks (lcMarks (List.replicate S.capE 0) A 1) ((A ++ arest').take A.length) 0 =
      List.replicate S.capE 0 := by
    have h := lcMarks_unmark (n := S.capE) (A := []) (I := A) (by simp) (by simpa using hAc)
    rw [htk']
    simpa [lcMarks] using h
  sep_apply (show Assn.list emAP (lcMarks (lcMarks (List.replicate S.capE 0) A 1)
      ((A ++ arest').take A.length) 0) = Assn.list emAP (List.replicate S.capE 0) by rw [hum])
  sep_apply (Assn.list_append bdAP bdl (bdAB.drop beta)).symm
  sep_apply (Assn.list_append dP D' (dbuf.drop beta)).symm
  sep_apply (show Assn.list cntP (List.replicate (s - 1 + 1 + 1) 0) =
      Assn.list cntP (List.replicate (s + 1) 0) by rw [show s - 1 + 1 + 1 = s + 1 by wr_omega])
  have hLc : kwLoopCost A.length D₀.length (s - 1) k r p (p * s ^ r) =
      kwLoopCost A.length (S.toHGraph.lam A.toFinset) (s - 1) k r p (p * (s - 1 + 1) ^ r) := by
    rw [hD₀l, hb3, Nat.sub_add_cancel hs]
  sep_step
  · -- a violator
    have hc1 : c = 1 := by assumption
    have hfin : KwMainOut S.toHGraph s k p A 1 mb' best' := by
      rcases hlo with ⟨h, -⟩ | ⟨-, h⟩
      · wr_omega
      · exact Or.inl ⟨rfl, h⟩
    have hR1 : (1 : ℕ) = 1 → ∀ e ∈ mb', e ∈ R := fun _ => hloR hc1
    sep_run
    all_goals unfold kwMainCost; wr_omega
  · have hc1 : c ≠ 1 := by assumption
    have hall := (hlo.resolve_right fun h => hc1 h.1).2
    sep_step
    sep_step
    sep_step
    · -- `Ā` is `k`-well-linked
      have hbv' : bv' = beta + beta := by assumption
      have hfin : KwMainOut S.toHGraph s k p A 0 mb' best' := by
        refine Or.inr (Or.inl ⟨rfl, kw_wl_on hAs hR hAR' hun hbdlF fun E hE hE3 => ?_⟩)
        have := hall E hE hE3
        rwa [hbv', show beta + beta = 2 * S.toHGraph.lam A.toFinset by wr_omega] at this
      have hR0 : (0 : ℕ) = 1 → ∀ e ∈ mb', e ∈ R := fun h => absurd h (by norm_num)
      sep_run
      all_goals unfold kwMainCost; wr_omega
    · -- the best set is `B₁`
      have hbv' : bv' ≠ beta + beta := by assumption
      have hlt : bv' < 2 * S.toHGraph.lam A.toFinset := by wr_omega
      obtain ⟨hbl, hnd, hsp⟩ := kw_split_on hAs hR hAR' hun hbdlF hall hbe hlt
      have hfin : KwMainOut S.toHGraph s k p A (bl' + 2) mb' best' := by
        refine Or.inr (Or.inr ⟨by wr_omega, by simp; wr_omega, by simpa using hnd, by simpa using hsp⟩)
      have hR2 : bl' + 2 = 1 → ∀ e ∈ mb', e ∈ R := fun h => absurd h (by wr_omega)
      sep_step
      sep_step
      sep_run
      all_goals unfold kwMainCost; wr_omega

theorem kwMain_meets {w : ℕ} {p : Program} {f bdP markP powP loopP : ℕ}
    (hp : p.procs[f]? = some (kwMain bdP markP powP loopP))
    (hbd : Meets w p bdP ((hgComputeBdSpec w).withCost fun x _ =>
      220 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 150))
    (hmark : Meets w p markP ((lcMarkListSpec w).withCost fun x _ => 22 * x.2.2.1 + 15))
    (hpow : Meets w p powP ((lcPowSpec w).withCost fun x _ => 20 * x.2.2 + 20))
    (hloop : Meets w p loopP ((kwLoopSpec w).withCost fun x _ =>
      kwLoopCost x.A.length x.D.length x.s1 x.k x.r x.p x.T)) :
    Meets w p f ((kwMainSpec w).withCost fun x _ =>
      kwMainCost x.A.length (x.S.toHGraph.lam x.A.toFinset) x.s x.k x.r x.p) := by
  rw [← kwMainSpecOn_univ]
  rw [← kwLoopSpecOn_univ] at hloop
  exact kwMain_meetsOn _ hp hbd hmark hpow hloop

end MinorDecomp

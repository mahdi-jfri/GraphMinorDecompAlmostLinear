module

public import MinorDecomp.Lean.TubrAlgoSmallPackHelpers
public import MinorDecomp.Lean.TubrAlgoBigMath

import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Chiplet Finder for Korhonen, Lemma 13.11 (`lem:tubrtoubralgremovebigchipsalg`)

This file implements and verifies the per-edge chiplet finder used inside the queue loop of
**Korhonen, Lemma 13.11**:

1. `tubrAnyGeSize`: checks whether some hyperedge `e ∈ A` has `eSize[e] ≥ lim`.
2. `tubrExtractInc`: extracts the incident vertices of a single hyperedge `e` into `dstP[0..sz-1]`.
3. `tubrBigScan`: scans the encoded list `lcEnc As` returned by Lemma 7.3 (`lcChip`) for a
   `(chipH k, k)`-bigchip, copying its edges into `cBuf`, leaving its boundary in `bdOut`, and
   storing `[cLen, vDrop, bdLen]` at `resP`.
4. `tubrBigFind`: runs Lemma 7.3 (`lcChip`) with `I = [e]`, `X = []`, `s = chipH k`, `kB = k - 1`,
   `p = 3`; if a multiplicity-`3`-violator `mb[0..3]` is returned, emits the rank-`(k - 1)`
   multiplicity-`1`-violator `[mb[0], mb[1]]` and its incidence set in `bdOut`; otherwise calls
   `tubrBigScan` to find a `(chipH k, k)`-bigchip containing `e` or certify none exists.

Running time per call: `k^{O(k(k + r))}` (parameter-free, fixed word size).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep Finset HGraph

/-- Opaque frame wrapper to hide untouched atoms during `sep_step`/`sep_while`. -/
private def bfFrame (A : Assn) : Assn := A

/-! ## Pure math helpers for bigchip detection -/

/-- Every `(h, k)`-bigchip `C` containing `e` satisfies `LcCond G h (k - 1) {e} ∅ C`. -/
lemma isBigChip_lcCond {G : HGraph ℕ ℕ} {h k e : ℕ} {C : Finset ℕ}
    (hbig : G.IsBigChip h k C) (he : e ∈ C) :
    LcCond G h (k - 1) ({e} : Finset ℕ) ∅ C := by
  obtain ⟨hCG, hlam, _, hVle, hic, _⟩ := hbig
  refine ⟨Finset.singleton_subset_iff.mpr he, hCG, hVle, Finset.empty_subset _, by wr_omega, ?_⟩
  intro K hK
  have hKeq : K = C := by
    by_contra hne
    have hdiff_ne : (C \ K).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hne (Finset.Subset.antisymm hK.1 (Finset.sdiff_eq_empty_iff_subset.mp hemp))
    have hbdK : G.bd K ⊆ G.bd C := HGraph.IsInternalComponent.bd_subset hCG hK
    have hbdDiff : G.bd (C \ K) ⊆ G.bd C := by
      intro v hv
      obtain ⟨⟨e₁, he₁, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂not, hv₂⟩⟩ := HGraph.mem_bd.mp hv
      rw [Finset.mem_sdiff] at he₁
      by_cases he₂C : e₂ ∈ C
      · have he₂K : e₂ ∈ K := by
          by_contra hnotK; exact he₂not (Finset.mem_sdiff.mpr ⟨he₂C, hnotK⟩)
        exact hbdK (HGraph.mem_bd.mpr ⟨⟨e₂, he₂K, he₂G, hv₂⟩, ⟨e₁, he₁G, he₁.2, hv₁⟩⟩)
      · exact HGraph.mem_bd.mpr ⟨⟨e₁, he₁.1, he₁G, hv₁⟩, ⟨e₂, he₂G, he₂C, hv₂⟩⟩
    exact hic.2 K (C \ K) (Finset.union_sdiff_of_subset hK.1)
      Finset.disjoint_sdiff hK.2.1.1 hdiff_ne ⟨hbdK, hbdDiff⟩
  subst hKeq
  exact ⟨e, Finset.mem_inter.mpr ⟨he, Finset.mem_singleton_self e⟩⟩

/-- In a normal hypergraph (`1 ≤ k`), any `LcSound` set `A` that is internally connected, has
`λ(A) < |V(A)|`, and contains an edge of size `≥ k - 1` is an `(h, k)`-bigchip. -/
lemma isBigChip_of_lcSound {G : HGraph ℕ ℕ} {h k T e : ℕ} {A : List ℕ}
    (hnorm : G.IsNormal) (hk : 1 ≤ k)
    (hsnd : LcSound G h (k - 1) T [e] [] A)
    (hbigE : ∃ x ∈ A, k - 1 ≤ (G.inc x).card)
    (hic : G.IsInternallyConnected A.toFinset)
    (hdrop : G.lam A.toFinset < (G.edgeVerts A.toFinset).card) :
    G.IsBigChip h k A.toFinset := by
  obtain ⟨_, _, _, hAG, hVle, _, hlam⟩ := hsnd
  obtain ⟨x, hxA, hxSz⟩ := hbigE
  refine ⟨hAG, by wr_omega, hdrop, hVle, hic, x, List.mem_toFinset.mpr hxA, ?_⟩
  rw [hnorm.lam_singleton (hAG (List.mem_toFinset.mpr hxA))]
  exact hxSz

/-- Split `hgAssn L S` to expose `eSize` as a standalone list atom. -/
private lemma hgAssn_split_eSize_bf (L : HGLayout) (S : HGState) :
    hgAssn L S =
      Assn.list L.eSizeP S.eSize *
      bfFrame (Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
        Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead *
        Assn.list L.vMarkP S.vMark * Assn.list L.eActiveP S.eActive *
        Assn.list L.eIncHeadP S.eIncHead * Assn.list L.eMarkP S.eMark *
        Assn.list L.incVP S.incV * Assn.list L.incEP S.incE *
        Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext *
        Assn.list L.eiNextP S.eiNext) := by
  rw [tubr_hgAssn_unfold]; unfold bfFrame; ac_rfl

/-- Split `hgAssn L S` to expose `L.descP` as a standalone list atom. -/
private lemma hgAssn_split_desc_bf (L : HGLayout) (S : HGState) :
    hgAssn L S =
      Assn.list L.descP L.descList *
      bfFrame (Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
        Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead *
        Assn.list L.vMarkP S.vMark * Assn.list L.eActiveP S.eActive *
        Assn.list L.eSizeP S.eSize * Assn.list L.eIncHeadP S.eIncHead *
        Assn.list L.eMarkP S.eMark * Assn.list L.incVP S.incV * Assn.list L.incEP S.incE *
        Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext *
        Assn.list L.eiNextP S.eiNext) := by
  rw [tubr_hgAssn_unfold]; unfold bfFrame; ac_rfl

/-- Split `hgAssn L S` to expose `eIncHead`, `incV`, `eiNext` for `tubrExtractInc`. -/
private lemma hgAssn_split_inc_bf (L : HGLayout) (S : HGState) :
    hgAssn L S =
      Assn.list L.eIncHeadP S.eIncHead * Assn.list L.incVP S.incV * Assn.list L.eiNextP S.eiNext *
      bfFrame (Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
        Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead *
        Assn.list L.vMarkP S.vMark * Assn.list L.eActiveP S.eActive *
        Assn.list L.eSizeP S.eSize * Assn.list L.eMarkP S.eMark *
        Assn.list L.incEP S.incE * Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext) := by
  rw [tubr_hgAssn_unfold]; unfold bfFrame; ac_rfl

/-! ## Procedure 1: `tubrAnyGeSize` -/

/-- Returns `1` iff some hyperedge `e ∈ A` has `lim ≤ eSize[e]`, else `0`. -/
wram_def tubrAnyGeSize (eSizeP, aPtr, aLen, lim) {
  found := 0
  i := 0
  while i < aLen {
    e := mem[aPtr + i]
    sz := mem[eSizeP + e]
    if sz < lim {
      found := found
    } else {
      found := 1
    }
    i := i + 1
  }
  return found
}

private structure AnyGeInv (eSize A : List ℕ) (lim i found : ℕ) : Prop where
  hi : i ≤ A.length
  hfound : found = 0 ∨ found = 1
  hiff : found = 1 ↔ ∃ e ∈ A.take i, lim ≤ eSize.getD e 0

/-- Specification of `tubrAnyGeSize`. -/
def tubrAnyGeSizeSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun ⟨eSize, A, lim⟩ args => ⨆ (eSizeP : ℕ) (aPtr : ℕ),
    ⌜args = [eSizeP, aPtr, A.length, lim] ∧
      (∀ e ∈ A, e < eSize.length) ∧
      eSizeP + eSize.length < 2 ^ w ∧ aPtr + A.length < 2 ^ w ∧
      lim < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list eSizeP eSize * Assn.list aPtr A
  post := fun ⟨eSize, A, lim⟩ args r => ⨆ (eSizeP : ℕ) (aPtr : ℕ),
    ⌜args = [eSizeP, aPtr, A.length, lim] ∧
      (r = 0 ∨ r = 1) ∧ (r = 1 ↔ ∃ e ∈ A, lim ≤ eSize.getD e 0)⌝ *
    Assn.list eSizeP eSize * Assn.list aPtr A

theorem tubrAnyGeSize_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some tubrAnyGeSize) :
    Meets w p f ((tubrAnyGeSizeSpec w).withCost fun x _ => 45 * x.2.1.length + 30) := by
  sep_enter ⟨eSize, A, lim⟩ with hlt heSP haP hlimW h1W
  sep_step; sep_step
  sep_while (fun (q : ℕ × ℕ × ℕ × ℕ) =>
    (⟨[eSizeP, aPtr, A.length, lim, q.2.1, q.1, q.2.2.1, q.2.2.2],
      AnyGeInv eSize A lim q.1 q.2.1,
      45 * (A.length - q.1) + 15,
      [Assn.list eSizeP eSize, Assn.list aPtr A]⟩ : SInv))
    (fun q => A.length - q.1)
    from (0, 0, 0, 0)
    with ⟨i, found, eO, szO⟩
  · have hi_lt : i < A.length := hcond
    have he_lt : A[i]'hi_lt < eSize.length := hlt _ (List.getElem_mem hi_lt)
    have hsz_g : eSize[A[i]'hi_lt]'he_lt = eSize.getD (A[i]'hi_lt) 0 := (List.getD_eq_getElem _ _ _).symm
    have htake : A.take (i + 1) = A.take i ++ [A[i]'hi_lt] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some]
    sep_step; sep_step; rw [hsz_g] at hsz; subst hsz
    sep_step
    · sep_step; sep_step
      refine ⟨by wr_omega, hinv.hfound, ?_⟩
      rw [htake]; constructor
      · intro h1; obtain ⟨e', he', hge⟩ := hinv.hiff.mp h1; exact ⟨e', List.mem_append_left _ he', hge⟩
      · rintro ⟨e', he', hge⟩
        rw [List.mem_append, List.mem_singleton] at he'
        rcases he' with h1 | rfl
        · exact hinv.hiff.mpr ⟨e', h1, hge⟩
        · wr_omega
    · sep_step; sep_step
      refine ⟨by wr_omega, Or.inr rfl, ?_⟩
      rw [htake]; exact ⟨fun _ => ⟨A[i]'hi_lt, List.mem_append_right _ (List.mem_singleton_self _), by wr_omega⟩, fun _ => rfl⟩
  · have hi_eq : i = A.length := by have := hinv.hi; wr_omega
    subst hi_eq
    have hiff := hinv.hiff; rw [List.take_length] at hiff
    have hor := hinv.hfound
    sep_run
  · exact ⟨Nat.zero_le _, Or.inl rfl, by simp⟩

/-! ## Procedure 2: `tubrExtractInc` -/

/-- Extracts the incident vertices of an active hyperedge `e` into `dstP[0 .. sz - 1]`, returning `sz`. -/
wram_def tubrExtractInc (eIncHP, incVP, eiNextP, e, dstP) {
  sz := 0
  sl := mem[eIncHP + e]
  while 0 < sl {
    v := mem[incVP + sl]
    mem[dstP + sz] := v
    sz := sz + 1
    sl := mem[eiNextP + sl]
  }
  return sz
}

private structure ExtractIncInv (S : HGState) (e : ℕ) (dst0Len : ℕ)
    (done rem dst : List ℕ) (sz sl : ℕ) : Prop where
  split : done ++ rem = S.eSlots e
  sll : ValidSLL sl S.eiNext S.incNext rem
  sz_eq : sz = done.length
  len_dst : dst.length = dst0Len
  pref : dst.take sz = done.map fun s => S.incV.getD s 0

/-- Specification of `tubrExtractInc`. -/
def tubrExtractIncSpec (w : ℕ) : Spec (HGState × ℕ × List ℕ) where
  pre := fun ⟨S, e, dst⟩ args => ⨆ (eIncHP : ℕ) (incVP : ℕ) (eiNextP : ℕ) (dstP : ℕ),
    ⌜args = [eIncHP, incVP, eiNextP, e, dstP] ∧
      S.Valid ∧ e ∈ S.toHGraph.edges ∧ (S.toHGraph.inc e).card ≤ dst.length ∧
      eIncHP + S.capE < 2 ^ w ∧ incVP + S.capI < 2 ^ w ∧
      eiNextP + S.capI < 2 ^ w ∧ dstP + dst.length < 2 ^ w ∧
      (S.toHGraph.inc e).card + 1 < 2 ^ w⌝ *
    Assn.list eIncHP S.eIncHead * Assn.list incVP S.incV *
    Assn.list eiNextP S.eiNext * Assn.list dstP dst
  post := fun ⟨S, e, dst⟩ args sz => ⨆ (eIncHP : ℕ) (incVP : ℕ) (eiNextP : ℕ) (dstP : ℕ) (dst' : List ℕ),
    ⌜args = [eIncHP, incVP, eiNextP, e, dstP] ∧
      sz = (S.toHGraph.inc e).card ∧ dst'.length = dst.length ∧
      (dst'.take sz).Nodup ∧ (dst'.take sz).toFinset = S.toHGraph.inc e⌝ *
    Assn.list eIncHP S.eIncHead * Assn.list incVP S.incV *
    Assn.list eiNextP S.eiNext * Assn.list dstP dst'

private lemma bf_validSLL_cons_tail {s cap : ℕ} {nxt : List ℕ} {sl : ℕ} {rest : List ℕ}
    (hsll : ValidSLL s nxt cap (sl :: rest)) :
    s = sl ∧ 0 < sl ∧ sl < cap ∧ ValidSLL (nxt.getD sl 0) nxt cap rest := by
  have hs_eq : s = sl := by simpa using hsll.head_eq
  have hmem : sl ∈ sl :: rest := List.mem_cons_self
  have hbd := hsll.bounds sl hmem
  have hnd := hsll.nodup
  refine ⟨hs_eq, hbd.1, hbd.2, ?_⟩
  refine ⟨(List.nodup_cons.mp hnd).2, fun x hx => hsll.bounds x (List.mem_cons_of_mem sl hx), ?_, ?_, ?_⟩
  · cases rest with
    | nil =>
      have hlast := hsll.last_zero (by simp)
      simpa using hlast
    | cons sl2 rest2 =>
      have hstep := hsll.step 0 (by simp)
      simpa using hstep
  · intro i hi
    have hstep := hsll.step (i + 1) (by simp at hi ⊢; wr_omega)
    simpa using hstep
  · intro hne
    have hlast := hsll.last_zero (by simp)
    simpa [List.getLast_cons (List.ne_nil_of_length_pos (List.length_pos_iff.mpr hne))] using hlast

private lemma bf_validSLL_zero_eq_nil {nxt : List ℕ} {cap : ℕ} {slots : List ℕ}
    (hsll : ValidSLL 0 nxt cap slots) : slots = [] := by
  cases slots with
  | nil => rfl
  | cons sl rest =>
    have := bf_validSLL_cons_tail hsll
    wr_omega

theorem tubrExtractInc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some tubrExtractInc) :
    Meets w p f ((tubrExtractIncSpec w).withCost fun x _ => 45 * (x.1.toHGraph.inc x.2.1).card + 35) := by
  sep_enter ⟨S, e, dst⟩ with hV he hdstL heIH hincV heiN hdstP hszW
  have ⟨he_lt, he_act⟩ := hV.mem_edges_iff.mp he
  have he_cap : e < S.capE := lt_of_lt_of_le he_lt hV.edgeNext_le
  have ⟨hsll0, hlen0, hnd0, _⟩ := (hV.eSLL e he_cap).1 he_act
  have hcard_eq : (S.eSlots e).length = (S.toHGraph.inc e).card := by
    have : S.toHGraph.inc e = ((S.eSlots e).map fun s => S.incV.getD s 0).toFinset := rfl
    rw [this, List.toFinset_card_of_nodup hnd0, List.length_map]
  have he_len : e < S.eIncHead.length := by rw [hV.len_eIncHead]; exact he_cap
  have he_g : S.eIncHead[e]'he_len = S.eIncHead.getD e 0 := (List.getD_eq_getElem _ _ _).symm
  have heIH' : eIncHP + S.eIncHead.length < 2 ^ w := by rw [hV.len_eIncHead]; exact heIH
  have hincV' : incVP + S.incV.length < 2 ^ w := by rw [hV.len_incV]; exact hincV
  have heiN' : eiNextP + S.eiNext.length < 2 ^ w := by rw [hV.len_eiNext]; exact heiN
  sep_step -- sz := 0
  sep_step; rw [he_g] at hsl; subst hsl
  sep_while (fun (q : List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
    (⟨[eIncHP, incVP, eiNextP, e, dstP, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2],
      ExtractIncInv S e dst.length q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1,
      45 * q.2.1.length + 15,
      [Assn.list eIncHP S.eIncHead, Assn.list incVP S.incV,
       Assn.list eiNextP S.eiNext, Assn.list dstP q.2.2.1]⟩ : SInv))
    (fun q => q.2.1.length)
    from ([], S.eSlots e, dst, 0, S.eIncHead.getD e 0, 0)
    with ⟨done, rem, dstC, sz, sl, vO⟩
  · have hlen_d : dstC.length = dst.length := hinv.len_dst
    have hrem_ne : rem ≠ [] := by
      intro hemp; subst hemp
      have := hinv.sll.head_eq; simp at this; wr_omega
    obtain ⟨s0, rem', hrem_eq⟩ := List.exists_cons_of_ne_nil hrem_ne
    subst hrem_eq
    obtain ⟨hs0_eq, hs0_pos, hs0_lt, hsll'⟩ := bf_validSLL_cons_tail hinv.sll
    subst sl
    have hs0_capI : s0 < S.capI := lt_of_lt_of_le hs0_lt hV.incNext_le
    have hs0_incV : s0 < S.incV.length := by rw [hV.len_incV]; exact hs0_capI
    have hs0_eiN : s0 < S.eiNext.length := by rw [hV.len_eiNext]; exact hs0_capI
    have hsz_lt_card : sz < (S.toHGraph.inc e).card := by
      have h1 := congrArg List.length hinv.split
      simp only [List.length_append, List.length_cons, hcard_eq, ← hinv.sz_eq] at h1; wr_omega
    have hsz_lt_dst : sz < dstC.length := by wr_omega
    have hdstP' : dstP + dstC.length < 2 ^ w := by rw [hlen_d]; exact hdstP
    have hv_g : S.incV[s0]'hs0_incV = S.incV.getD s0 0 := (List.getD_eq_getElem _ _ _).symm
    have hn_g : S.eiNext[s0]'hs0_eiN = S.eiNext.getD s0 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step; rw [hv_g] at hv; subst hv
    sep_step -- mem[dstP + sz] := v
    sep_step -- sz := sz + 1
    sep_step -- sl := mem[eiNextP + s0]
    sep_exists (done ++ [s0], rem', dstC.set sz (S.incV.getD s0 0), sz + 1, S.eiNext.getD s0 0, S.incV.getD s0 0)
    refine ⟨by rw [List.append_assoc]; exact hinv.split, hsll',
      by simp [hinv.sz_eq], by rw [List.length_set, hlen_d], ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_set]; exact hsz_lt_dst),
      List.getElem_set_self, Option.toList_some, List.take_set_of_le (le_refl _), hinv.pref,
      List.map_append, List.map_singleton]
  · have hlen_d : dstC.length = dst.length := hinv.len_dst
    have hsl0 : sl = 0 := by wr_omega
    subst hsl0
    have hrem_nil : rem = [] := bf_validSLL_zero_eq_nil hinv.sll
    subst hrem_nil
    have hdone_eq : done = S.eSlots e := by simpa using hinv.split
    subst hdone_eq
    have hsz_eq : sz = (S.toHGraph.inc e).card := by rw [hinv.sz_eq, hcard_eq]
    have hpref : dstC.take sz = (S.eSlots e).map fun s => S.incV.getD s 0 := hinv.pref
    have hnd_out : (dstC.take sz).Nodup := by rw [hpref]; exact hnd0
    have hset_out : (dstC.take sz).toFinset = S.toHGraph.inc e := by rw [hpref]; rfl
    sep_run
  · exact ⟨rfl, hsll0, rfl, rfl, by simp⟩

/-! ## Procedure 3: `tubrBigScan` -/

/-- Scans `lcEnc As` in `outP[0 .. pos - 1]` for a `(h, k)`-bigchip. If found, copies it into
`cBufP[0 .. cLen - 1]`, leaves its boundary in `bdOutP[0 .. bdLen - 1]`, stores
`[cLen, vDrop, bdLen]` at `resP`, and returns `1`. Otherwise returns `0`. -/
wram_def tubrBigScan (anyGeP checkICP copySliceP : ℕ)
    (hgDescP, eSizeP, outP, pos, vOutP, bdOutP, hdrP, qBufP, k, cBufP, resP) {
  km1 := k - 1
  idx := 0
  while idx < pos {
    aLen := mem[outP + idx]
    aPtr := outP + idx + 1
    hasBig := anyGeP(eSizeP, aPtr, aLen, km1)
    if hasBig == 1 {
      ic := checkICP(hgDescP, aPtr, aLen, vOutP, bdOutP, hdrP, qBufP)
      if ic == 1 {
        vLen := mem[hdrP]
        bdLen := mem[hdrP + 1]
        if bdLen < vLen {
          lo := idx + 1
          hi := lo + aLen
          u := copySliceP(outP, lo, hi, cBufP, 0)
          vDrop := vLen - bdLen
          mem[resP] := aLen
          mem[resP + 1] := vDrop
          mem[resP + 2] := bdLen
          return 1
        }
      }
    }
    idx := idx + 1 + aLen
  }
  return 0
}

/-- Per-record cost upper bound of `tubrBigScan`. -/
def tubrBigScanStepCost (r T : ℕ) : ℕ :=
  700 * (r + 1) * T + 1400

/-- Input bundle for `tubrBigScanSpec`. -/
structure BigScanIn where
  L : HGLayout
  S : HGState
  As : List (List ℕ)
  orest : List ℕ
  e0 : ℕ
  h : ℕ
  k : ℕ
  r : ℕ
  T : ℕ
  vOut : List ℕ
  bdOut : List ℕ
  qBuf : List ℕ
  cBuf : List ℕ

/-- Preconditions for `tubrBigScanSpec`. -/
structure BigScanIn.Ok (w : ℕ) (I : BigScanIn) : Prop where
  hV : I.S.Valid
  hnorm : I.S.toHGraph.IsNormal
  hk : 1 ≤ I.k
  hrk : I.S.toHGraph.rank ≤ I.r
  hsnd : ∀ A ∈ I.As, LcSound I.S.toHGraph I.h (I.k - 1) I.T [I.e0] [] A
  hvOL : I.r * I.T ≤ I.vOut.length
  hbdOL : I.r * I.T ≤ I.bdOut.length
  hqBL : I.T + 1 ≤ I.qBuf.length
  hcBL : I.T ≤ I.cBuf.length
  hTW : I.T + 2 < 2 ^ w
  hrTW : I.r * I.T + 1 < 2 ^ w
  hkW : I.k + 1 < 2 ^ w
  h2W : 2 < 2 ^ w
  hdescP : I.L.descP + 13 < 2 ^ w
  hvDegP : I.L.vDegP + I.S.capV < 2 ^ w
  hvIHP : I.L.vIncHeadP + I.S.capV < 2 ^ w
  hvMP : I.L.vMarkP + I.S.capV < 2 ^ w
  heIHP : I.L.eIncHeadP + I.S.capE < 2 ^ w
  heMP : I.L.eMarkP + I.S.capE < 2 ^ w
  heSP : I.L.eSizeP + I.S.capE < 2 ^ w
  hincVP : I.L.incVP + I.S.capI < 2 ^ w
  hincEP : I.L.incEP + I.S.capI < 2 ^ w
  hviNP : I.L.viNextP + I.S.capI < 2 ^ w
  heiNP : I.L.eiNextP + I.S.capI < 2 ^ w

/-- Postcondition of `tubrBigScanSpec`. -/
structure BigScanPost (I : BigScanIn) (ret r0 r1 r2 : ℕ)
    (vOut' bdOut' qBuf' cBuf' : List ℕ) : Prop where
  ret_or : ret = 0 ∨ ret = 1
  len_vOut : vOut'.length = I.vOut.length
  len_bdOut : bdOut'.length = I.bdOut.length
  len_qBuf : qBuf'.length = I.qBuf.length
  len_cBuf : cBuf'.length = I.cBuf.length
  if_one : ret = 1 →
    r0 ≤ I.T ∧
    (cBuf'.take r0).Nodup ∧
    I.S.toHGraph.IsBigChip I.h I.k (cBuf'.take r0).toFinset ∧
    r1 = (I.S.toHGraph.edgeVerts (cBuf'.take r0).toFinset).card -
         I.S.toHGraph.lam (cBuf'.take r0).toFinset ∧
    r2 = I.S.toHGraph.lam (cBuf'.take r0).toFinset ∧
    (bdOut'.take r2).Nodup ∧
    (bdOut'.take r2).toFinset = I.S.toHGraph.bd (cBuf'.take r0).toFinset
  if_zero : ret = 0 → ∀ A ∈ I.As, ¬ I.S.toHGraph.IsBigChip I.h I.k A.toFinset

/-- Specification of `tubrBigScan`. -/
def tubrBigScanSpec (w : ℕ) : Spec BigScanIn where
  pre := fun I args => ⨆ (outP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ)
      (qBufP : ℕ) (cBufP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (r0 : ℕ) (r1 : ℕ) (r2 : ℕ),
    ⌜args = [I.L.descP, I.L.eSizeP, outP, (lcEnc I.As).length,
        vOutP, bdOutP, hdrP, qBufP, I.k, cBufP, resP] ∧
      I.Ok w ∧
      outP + (lcEnc I.As ++ I.orest).length < 2 ^ w ∧
      vOutP + I.vOut.length < 2 ^ w ∧ bdOutP + I.bdOut.length < 2 ^ w ∧
      hdrP + 2 < 2 ^ w ∧ qBufP + I.qBuf.length < 2 ^ w ∧
      cBufP + I.cBuf.length < 2 ^ w ∧ resP + 3 < 2 ^ w⌝ *
    hgAssn I.L I.S * Assn.list outP (lcEnc I.As ++ I.orest) *
    Assn.list vOutP I.vOut * Assn.list bdOutP I.bdOut *
    (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list qBufP I.qBuf *
    Assn.list cBufP I.cBuf * (resP ↦ r0) * (resP + 1 ↦ r1) * (resP + 2 ↦ r2)
  post := fun I args ret => ⨆ (outP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ)
      (qBufP : ℕ) (cBufP : ℕ) (resP : ℕ) (a0' : ℕ) (a1' : ℕ) (r0' : ℕ) (r1' : ℕ) (r2' : ℕ)
      (vOut' : List ℕ) (bdOut' : List ℕ) (qBuf' : List ℕ) (cBuf' : List ℕ),
    ⌜args = [I.L.descP, I.L.eSizeP, outP, (lcEnc I.As).length,
        vOutP, bdOutP, hdrP, qBufP, I.k, cBufP, resP] ∧
      BigScanPost I ret r0' r1' r2' vOut' bdOut' qBuf' cBuf'⌝ *
    hgAssn I.L I.S * Assn.list outP (lcEnc I.As ++ I.orest) *
    Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
    (hdrP ↦ a0') * (hdrP + 1 ↦ a1') * Assn.list qBufP qBuf' *
    Assn.list cBufP cBuf' * (resP ↦ r0') * (resP + 1 ↦ r1') * (resP + 2 ↦ r2')

private structure BigScanLoopInv (I : BigScanIn) (done rem : List (List ℕ)) (idx : ℕ)
    (vOut bdOut qBuf : List ℕ) : Prop where
  hsplit : done ++ rem = I.As
  hidx : idx = (lcEnc done).length
  len_vOut : vOut.length = I.vOut.length
  len_bdOut : bdOut.length = I.bdOut.length
  len_qBuf : qBuf.length = I.qBuf.length
  none_done : ∀ A ∈ done, ¬ I.S.toHGraph.IsBigChip I.h I.k A.toFinset

private lemma bf_list_map_sum_le_mul {f : ℕ → ℕ} {B : ℕ} {l : List ℕ}
    (h : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    wr_omega

private lemma tubrBigScanStepCost_arith {r T aLen sumInc : ℕ}
    (haLen : aLen ≤ T) (hsum : sumInc ≤ r * T) :
    45 * aLen + 30 + (580 * (sumInc + aLen + 1) + 550) + (40 * aLen + 25) + 180 ≤
    tubrBigScanStepCost r T := by
  unfold tubrBigScanStepCost
  have hmul : (r + 1) * T = r * T + T := by rw [Nat.add_mul, Nat.one_mul]
  have hmul2 : 700 * (r + 1) * T = 700 * (r * T) + 700 * T := by
    rw [Nat.mul_assoc, hmul, Nat.mul_add]
  wr_omega

set_option maxHeartbeats 1200000 in
theorem tubrBigScan_meets {w : ℕ} {p : Program} {f anyGeP checkICP copySliceP : ℕ}
    (hp : p.procs[f]? = some (tubrBigScan anyGeP checkICP copySliceP))
    (hAnyGe : Meets w p anyGeP ((tubrAnyGeSizeSpec w).withCost fun x _ => 45 * x.2.1.length + 30))
    (hIC : Meets w p checkICP ((tubrCheckIntConnSpec w).withCost fun I _ =>
      580 * edgeSetWork I.S.toHGraph I.A + 550))
    (hCS : Meets w p copySliceP ((tubrCopySliceSpec w).withCost fun x _ =>
      40 * (x.2.2.2.1 - x.2.2.1) + 25)) :
    Meets w p f ((tubrBigScanSpec w).withCost fun I _ =>
      tubrBigScanStepCost I.r I.T * I.As.length + 80) := by
  sep_enter I with hOk houtP hvOutP hbdOutP hhdrP hqBP hcBP hresP
  have hV := hOk.hV; have hnorm := hOk.hnorm; have hk := hOk.hk; have hrk := hOk.hrk
  have hsnd := hOk.hsnd; have hvOL := hOk.hvOL; have hbdOL := hOk.hbdOL
  have hqBL := hOk.hqBL; have hcBL := hOk.hcBL
  have hTW := hOk.hTW; have hrTW := hOk.hrTW; have hkW := hOk.hkW; have h2W := hOk.h2W
  have h1W : 1 < 2 ^ w := by wr_omega
  have hdescP := hOk.hdescP; have hvDegP := hOk.hvDegP; have hvIHP := hOk.hvIHP
  have hvMP := hOk.hvMP; have heIHP := hOk.heIHP; have heMP := hOk.heMP; have heSP := hOk.heSP
  have hincVP := hOk.hincVP; have hincEP := hOk.hincEP; have hviNP := hOk.hviNP; have heiNP := hOk.heiNP
  have heSize_len : I.S.eSize.length = I.S.capE := hV.len_eSize
  sep_step; subst hkm1
  sep_step
  have hresPack : Assn.list cBufP I.cBuf * (resP ↦ r0) * (resP + 1 ↦ r1) * (resP + 2 ↦ r2) =
      bfFrame (Assn.list cBufP I.cBuf * (resP ↦ r0) * (resP + 1 ↦ r1) * (resP + 2 ↦ r2)) := rfl
  sep_apply hresPack
  sep_while (fun (q : List (List ℕ) × List (List ℕ) × ℕ ×
      List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[I.L.descP, I.L.eSizeP, outP, (lcEnc I.As).length,
       vOutP, bdOutP, hdrP, qBufP, I.k, cBufP, resP,
       I.k - 1, q.2.2.1,
       q.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.1,
       q.2.2.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2],
      BigScanLoopInv I q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1,
      tubrBigScanStepCost I.r I.T * q.2.1.length + 45,
      [hgAssn I.L I.S, Assn.list outP (lcEnc I.As ++ I.orest),
       Assn.list vOutP q.2.2.2.1, Assn.list bdOutP q.2.2.2.2.1,
       (hdrP ↦ q.2.2.2.2.2.2.1), (hdrP + 1 ↦ q.2.2.2.2.2.2.2.1),
       Assn.list qBufP q.2.2.2.2.2.1,
       bfFrame (Assn.list cBufP I.cBuf * (resP ↦ r0) * (resP + 1 ↦ r1) * (resP + 2 ↦ r2))]⟩ : SInv))
    (fun q => q.2.1.length)
    from ([], I.As, 0, I.vOut, I.bdOut, I.qBuf, a0, a1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨done, rem, idx, vOutC, bdOutC, qBufC, h0C, h1C,
      aLenO, aPtrO, hasBigO, icO, vLenO, bdLenO, loO, hiO, uO, vDropO⟩
  · -- Body: `rem = A :: rem'`
    have hrem_ne : rem ≠ [] := by
      intro hemp
      have h1 := hinv.hsplit; rw [hemp, List.append_nil] at h1
      have := hinv.hidx; rw [h1] at this; wr_omega
    obtain ⟨A, rem', hrem_eq⟩ := List.exists_cons_of_ne_nil hrem_ne
    subst hrem_eq
    have hAs_eq : done ++ (A :: rem') = I.As := hinv.hsplit
    have hA_in : A ∈ I.As := by rw [← hAs_eq]; simp
    have hA_snd : LcSound I.S.toHGraph I.h (I.k - 1) I.T [I.e0] [] A := hsnd A hA_in
    obtain ⟨hA_nd, hA_leT, hA_e0, hA_sub, hA_vle, _, hA_lam⟩ := hA_snd
    have henc_split : lcEnc I.As ++ I.orest =
        lcEnc done ++ (A.length :: A) ++ (lcEnc rem' ++ I.orest) := by
      rw [← hAs_eq]
      simp only [lcEnc, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    have hidx_eq : idx = (lcEnc done).length := hinv.hidx
    have hidx_lt : idx < (lcEnc I.As ++ I.orest).length := by
      rw [henc_split]; simp [hidx_eq]
    have hget_aLen : (lcEnc I.As ++ I.orest)[idx]'hidx_lt = A.length := by
      have h1 : (lcEnc I.As ++ I.orest)[idx]'hidx_lt =
          (lcEnc done ++ (A.length :: (A ++ lcEnc rem' ++ I.orest)))[(lcEnc done).length]'(by simp) := by
        simp [henc_split, hidx_eq, List.append_assoc]
      rw [h1, List.getElem_append_right (le_refl _)]; simp
    sep_step; rw [hget_aLen] at haLen; subst haLen
    sep_step -- aPtr := outP + idx + 1
    have hout_sp :
        Assn.list outP (lcEnc I.As ++ I.orest) =
        Assn.list outP (lcEnc done ++ [A.length]) *
        Assn.list (outP + idx + 1) A *
        Assn.list (outP + idx + 1 + A.length) (lcEnc rem' ++ I.orest) := by
      rw [henc_split, show lcEnc done ++ (A.length :: A) ++ (lcEnc rem' ++ I.orest) =
        (lcEnc done ++ [A.length]) ++ (A ++ (lcEnc rem' ++ I.orest)) by simp [List.append_assoc]]
      rw [Assn.list_append (l₁ := lcEnc done ++ [A.length]), Assn.list_append (l₁ := A),
        List.length_append, List.length_singleton, ← hidx_eq]
      simp only [Nat.add_assoc]; ac_rfl
    sep_apply hout_sp
    have hA_lt_eSize : ∀ e ∈ A, e < I.S.eSize.length := fun e he => by
      rw [heSize_len]
      exact lt_of_lt_of_le (hV.mem_edges_iff.mp (hA_sub (List.mem_toFinset.mpr he))).1 hV.edgeNext_le
    have haPtr_bd : outP + idx + 1 + A.length < 2 ^ w := by
      have hlen_tot : idx + 1 + A.length ≤ (lcEnc I.As ++ I.orest).length := by
        rw [henc_split, hidx_eq]; simp; wr_omega
      wr_omega
    have heSP' : I.L.eSizeP + I.S.eSize.length < 2 ^ w := by rw [heSize_len]; exact heSP
    sep_apply (hgAssn_split_eSize_bf I.L I.S)
    sep_step from (I.S.eSize, A, I.k - 1)
    have hhb_or : hasBig = 0 ∨ hasBig = 1 := by assumption
    have hhb_iff : hasBig = 1 ↔ ∃ e ∈ A, I.k - 1 ≤ I.S.eSize.getD e 0 := by assumption
    sep_apply (hgAssn_split_eSize_bf I.L I.S).symm
    have hsum_le : (A.map fun e => (I.S.toHGraph.inc e).card).sum ≤ I.r * I.T := by
      have h1 : (A.map fun e => (I.S.toHGraph.inc e).card).sum ≤ A.length * I.r :=
        bf_list_map_sum_le_mul fun e he => card_inc_le_of_rank hrk (hA_sub (List.mem_toFinset.mpr he))
      exact h1.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left I.r hA_leT)
    have hcost_step := tubrBigScanStepCost_arith hA_leT hsum_le
    have hstep_eSW : edgeSetWork I.S.toHGraph A =
        (A.map fun e => (I.S.toHGraph.inc e).card).sum + A.length + 1 := by
      unfold edgeSetWork
      have hsp : (A.map fun e => (I.S.toHGraph.inc e).card + 1).sum =
          (A.map fun e => (I.S.toHGraph.inc e).card).sum + A.length := by
        induction A with | nil => simp | cons _ _ ih => simp; wr_omega
      rw [hsp]
    have hrem_mul : tubrBigScanStepCost I.r I.T * (A :: rem').length =
        tubrBigScanStepCost I.r I.T * rem'.length + tubrBigScanStepCost I.r I.T := by
      simp [Nat.mul_succ]
    have hidx_next : idx + 1 + A.length = (lcEnc (done ++ [A])).length := by
      rw [lcEnc_append, lcEnc_single, List.length_append, List.length_cons, hidx_eq]; wr_omega
    have hsplit_next : (done ++ [A]) ++ rem' = I.As := by
      rw [List.append_assoc]; exact hAs_eq
    have hlen_vO := hinv.len_vOut; have hlen_bdO := hinv.len_bdOut; have hlen_qB := hinv.len_qBuf
    have heSize_card : ∀ x ∈ A, (I.S.toHGraph.inc x).card = I.S.eSize.getD x 0 := fun x hx => by
      have hxG := hA_sub (List.mem_toFinset.mpr hx)
      have hSLL := (hV.eSLL x (lt_of_lt_of_le (hV.mem_edges_iff.mp hxG).1 hV.edgeNext_le)).1
        (hV.mem_edges_iff.mp hxG).2
      rw [← hSLL.2.1]
      have : I.S.toHGraph.inc x = ((I.S.eSlots x).map fun sl => I.S.incV.getD sl 0).toFinset := rfl
      rw [this, List.toFinset_card_of_nodup hSLL.2.2.1, List.length_map]
    sep_step -- if hasBig == 1
    · -- `hasBig = 1`: call `checkICP`!
      have hbigE : ∃ x ∈ A, I.k - 1 ≤ (I.S.toHGraph.inc x).card := by
        obtain ⟨x, hxA, hxge⟩ := hhb_iff.mp hcond_1
        exact ⟨x, hxA, by rw [heSize_card x hxA]; exact hxge⟩
      have hvOutP' : vOutP + vOutC.length < 2 ^ w := by rw [hlen_vO]; exact hvOutP
      have hbdOutP' : bdOutP + bdOutC.length < 2 ^ w := by rw [hlen_bdO]; exact hbdOutP
      have hqBP' : qBufP + qBufC.length < 2 ^ w := by rw [hlen_qB]; exact hqBP
      have hA_sub_list : ∀ e ∈ A, e ∈ I.S.toHGraph.edges := fun e he => hA_sub (List.mem_toFinset.mpr he)
      have hA_pos : 1 ≤ A.length :=
        List.length_pos_of_mem (List.mem_toFinset.mp (hA_e0 (List.mem_toFinset.mpr List.mem_cons_self)))
      sep_step
      sep_step from (CheckIntConnIn.mk I.L I.S A vOutC bdOutC qBufC)
      have hICp : CheckIntConnPost (CheckIntConnIn.mk I.L I.S A vOutC bdOutC qBufC)
          ic vLen bdLen vOut' bdOut' qBuf' := by assumption
      sep_step -- if ic == 1
      · -- `ic = 1`: read `vLen`, `bdLen`, check `bdLen < vLen`!
        have hA_ic : I.S.toHGraph.IsInternallyConnected A.toFinset := hICp.ret_iff.mp hcond_2
        sep_step; sep_step; sep_step; sep_step -- peel & vLen; peel & bdLen
        sep_step -- if bdLen < vLen
        · -- `bdLen < vLen`: FOUND a `(h, k)`-bigchip! Copy `A` into `cBufP` and return 1!
          have hA_drop : I.S.toHGraph.lam A.toFinset < (I.S.toHGraph.edgeVerts A.toFinset).card := by
            rw [← hICp.vLen_eq, ← hICp.bdLen_eq]; exact hcond_3
          have hA_big : I.S.toHGraph.IsBigChip I.h I.k A.toFinset :=
            isBigChip_of_lcSound hnorm hk (hsnd A hA_in) hbigE hA_ic hA_drop
          sep_apply hout_sp.symm
          sep_apply hresPack.symm
          sep_step; sep_step -- peel & lo := idx + 1
          sep_step; sep_step -- peel & hi := lo + aLen
          have hlo_hi : idx + 1 ≤ idx + 1 + A.length := Nat.le_add_right _ _
          have hhi_le : idx + 1 + A.length ≤ (lcEnc I.As ++ I.orest).length := by
            rw [henc_split, hidx_eq]; simp; wr_omega
          have hcs_len : 0 + (idx + 1 + A.length - (idx + 1)) ≤ I.cBuf.length := by wr_omega
          sep_step -- peel `;;`
          sep_step from (lcEnc I.As ++ I.orest, I.cBuf, idx + 1, idx + 1 + A.length, 0)
          have hdst'_len : dst'.length = I.cBuf.length := by assumption
          have hdst'_cop : (dst'.drop 0).take (idx + 1 + A.length - (idx + 1)) =
              ((lcEnc I.As ++ I.orest).drop (idx + 1)).take (idx + 1 + A.length - (idx + 1)) := by
            assumption
          have htake_eq : dst'.take A.length = A := by
            have h1 : (dst'.drop 0).take (idx + 1 + A.length - (idx + 1)) = dst'.take A.length := by
              simp
            have h2 : ((lcEnc I.As ++ I.orest).drop (idx + 1)).take (idx + 1 + A.length - (idx + 1)) = A := by
              rw [henc_split, show lcEnc done ++ (A.length :: A) ++ (lcEnc rem' ++ I.orest) =
                (lcEnc done ++ [A.length]) ++ (A ++ (lcEnc rem' ++ I.orest)) by simp [List.append_assoc]]
              have hlen1 : (lcEnc done ++ [A.length]).length = idx + 1 := by simp [hidx_eq]
              rw [show idx + 1 + A.length - (idx + 1) = A.length by wr_omega,
                ← hlen1, List.drop_left, List.take_left]
            rw [← h1, hdst'_cop, h2]
          sep_step; sep_step -- peel & vDrop := vLen - bdLen
          sep_step; sep_step -- peel & mem[resP] := aLen
          sep_step; sep_step -- peel & mem[resP + 1] := vDrop
          sep_step; sep_step -- peel & mem[resP + 2] := bdLen
          have hPost : BigScanPost I 1 A.length (vLen - bdLen) bdLen vOut' bdOut' qBuf' dst' :=
            ⟨Or.inr rfl, hICp.len_vOut.trans hlen_vO, hICp.len_bdOut.trans hlen_bdO,
             hICp.len_qBuf.trans hlen_qB, hdst'_len,
             fun _ => ⟨hA_leT, by rw [htake_eq]; exact hA_nd, by rw [htake_eq]; exact hA_big,
               by rw [htake_eq, hICp.vLen_eq, hICp.bdLen_eq],
               by rw [htake_eq, hICp.bdLen_eq],
               hICp.bd_nd, by rw [htake_eq]; exact hICp.bd_set⟩,
             fun h => by wr_omega⟩
          have hcost_ret : 45 * A.length + 30 + (580 * edgeSetWork I.S.toHGraph A + 550) +
              (40 * (idx + 1 + A.length - (idx + 1)) + 25) + 180 ≤
              tubrBigScanStepCost I.r I.T * (A :: rem').length := by
            rw [hstep_eSW, show idx + 1 + A.length - (idx + 1) = A.length by wr_omega, hrem_mul]
            wr_omega
          sep_run
        · -- `vLen ≤ bdLen`: NOT a bigchip!
          have hA_notBig : ¬ I.S.toHGraph.IsBigChip I.h I.k A.toFinset := fun hbig => by
            have := hbig.2.2.1; rw [← hICp.vLen_eq, ← hICp.bdLen_eq] at this; wr_omega
          sep_apply hout_sp.symm
          sep_step; sep_step -- nop; idx := idx + 1 + aLen
          sep_exists (done ++ [A], rem', idx + 1 + A.length, vOut', bdOut', qBuf',
            vLen, bdLen, A.length, outP + idx + 1, 1, 1, vLen, bdLen, loO, hiO, uO, vDropO)
          refine ⟨hsplit_next, hidx_next, hICp.len_vOut.trans hlen_vO,
            hICp.len_bdOut.trans hlen_bdO, hICp.len_qBuf.trans hlen_qB, ?_⟩
          intro B hB
          rw [List.mem_append, List.mem_singleton] at hB
          rcases hB with h1 | rfl; exact hinv.none_done B h1; exact hA_notBig
      · -- `ic ≠ 1`: NOT internally connected → NOT a bigchip!
        have hA_notBig : ¬ I.S.toHGraph.IsBigChip I.h I.k A.toFinset := fun hbig =>
          hcond_2 (hICp.ret_iff.mpr hbig.2.2.2.2.1)
        sep_apply hout_sp.symm
        sep_step; sep_step
        sep_exists (done ++ [A], rem', idx + 1 + A.length, vOut', bdOut', qBuf',
          vLen, bdLen, A.length, outP + idx + 1, 1, ic, vLenO, bdLenO, loO, hiO, uO, vDropO)
        refine ⟨hsplit_next, hidx_next, hICp.len_vOut.trans hlen_vO,
          hICp.len_bdOut.trans hlen_bdO, hICp.len_qBuf.trans hlen_qB, ?_⟩
        intro B hB
        rw [List.mem_append, List.mem_singleton] at hB
        rcases hB with h1 | rfl; exact hinv.none_done B h1; exact hA_notBig
    · -- `hasBig ≠ 1`: all edges in `A` have size `< k - 1` → NOT a bigchip!
      have hA_notBig : ¬ I.S.toHGraph.IsBigChip I.h I.k A.toFinset := fun hbig => by
        obtain ⟨x, hxA, hxge⟩ := hbig.2.2.2.2.2
        have hxL : x ∈ A := List.mem_toFinset.mp hxA
        rw [hnorm.lam_singleton (hA_sub hxA), heSize_card x hxL] at hxge
        exact hcond_1 (hhb_iff.mpr ⟨x, hxL, hxge⟩)
      sep_apply hout_sp.symm
      sep_step; sep_step
      sep_exists (done ++ [A], rem', idx + 1 + A.length, vOutC, bdOutC, qBufC,
        h0C, h1C, A.length, outP + idx + 1, hasBig, icO, vLenO, bdLenO, loO, hiO, uO, vDropO)
      refine ⟨hsplit_next, hidx_next, hlen_vO, hlen_bdO, hlen_qB, ?_⟩
      intro B hB
      rw [List.mem_append, List.mem_singleton] at hB
      rcases hB with h1 | rfl; exact hinv.none_done B h1; exact hA_notBig
  · -- Loop exit: no bigchip found in `I.As`!
    have hrem_nil : rem = [] := by
      cases rem with
      | nil => rfl
      | cons B Bs =>
        have h1 := congrArg (fun l => (lcEnc l).length) hinv.hsplit
        simp only [lcEnc, List.flatMap_append, List.flatMap_cons, List.length_append,
          List.length_cons] at h1
        have h2 : idx = (List.flatMap (fun A => A.length :: A) done).length := hinv.hidx
        unfold lcEnc at hcond
        wr_omega
    subst hrem_nil
    have hdone_eq : done = I.As := by simpa using hinv.hsplit
    subst hdone_eq
    sep_apply hresPack.symm
    have hPost : BigScanPost I 0 r0 r1 r2 vOutC bdOutC qBufC I.cBuf :=
      ⟨Or.inl rfl, hinv.len_vOut, hinv.len_bdOut, hinv.len_qBuf, rfl,
       fun h => by wr_omega, fun _ => hinv.none_done⟩
    sep_run
  · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => by simp at h⟩

/-! ## Procedure 4: `tubrBigFind` -/

/-- Searches for a `k`-chiplet of the hypergraph at `hgDescP` starting from active hyperedge `e`.
Calls Lemma 7.3 (`lcChip`) with `I = [e]`, `X = []`, `s = chipH k`, `kB = k - 1`, `p = 3`.
- If `lcChip` finds a multiplicity-`3`-violator `mb[0..3]`, writes `[mb[0], mb[1]]` to `cBufP`,
  extracts `inc(mb[0])` to `bdOutP`, stores `[2, 0, bdLen]` at `resP`, and returns `1`.
- Otherwise scans `lcEnc As` via `tubrBigScan` for a `(chipH k, k)`-bigchip, returning `1` if
  found or `0` if no `(chipH k, k)`-bigchip contains `e`. -/
wram_def tubrBigFind (lcChipP bigScanP extractIncP : ℕ)
    (hgDescP, e, h, k, r, iP, xP, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, outP, posP, cBufP, resP) {
  eSizeP := mem[hgDescP + 5]
  eIncHP := mem[hgDescP + 6]
  incVP := mem[hgDescP + 8]
  eiNextP := mem[hgDescP + 12]
  mem[iP] := e
  km1 := k - 1
  c := lcChipP(hgDescP, iP, 1, xP, 0, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, outP, posP, h, km1, r, 3)
  if c == 1 {
    e0 := mem[mP]
    e1 := mem[mP + 1]
    mem[cBufP] := e0
    mem[cBufP + 1] := e1
    bdLen := extractIncP(eIncHP, incVP, eiNextP, e0, bdOutP)
    mem[resP] := 2
    mem[resP + 1] := 0
    mem[resP + 2] := bdLen
    return 1
  } else {
    pos := mem[posP]
    found := bigScanP(hgDescP, eSizeP, outP, pos, vOutP, bdOutP, hdrP, qP, k, cBufP, resP)
    return found
  }
}

/-- Cost upper bound of one call to `tubrBigFind`. -/
def tubrBigFindCost (h k r : ℕ) : ℕ :=
  30000 * lcChipBound 1 0 h (k - 1) r 3 +
  tubrBigScanStepCost r (tubrEnumT h r) * tubrEnumEdgeBound h k + 45 * r + 350

/-- Input bundle for `tubrBigFindSpec`. -/
structure BigFindIn where
  L : HGLayout
  S : HGState
  e : ℕ
  k : ℕ
  r : ℕ
  iBuf : List ℕ
  xBuf : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  cb : List ℕ
  mb : List ℕ
  qb : List ℕ
  out : List ℕ
  cBuf : List ℕ

/-- Preconditions for `tubrBigFindSpec`. -/
structure BigFindIn.Ok (w : ℕ) (I : BigFindIn) : Prop where
  hV : I.S.Valid
  hnorm : I.S.toHGraph.IsNormal
  he : I.e ∈ I.S.toHGraph.edges
  hk : 1 ≤ I.k
  hrk : I.S.toHGraph.rank ≤ I.r
  hnoMultNe : ∀ A : Finset ℕ, I.S.toHGraph.IsMultViolator 3 A →
    ∀ x ∈ A, (I.S.toHGraph.inc x).card = I.k - 1
  hA : LcAddrs w I.L I.S
  heMP : I.L.eMarkP + I.S.capE < 2 ^ w
  heSP : I.L.eSizeP + I.S.capE < 2 ^ w
  hiBuf : 2 * tubrEnumT (chipH I.k) I.r + 1 ≤ I.iBuf.length
  hxBuf : I.k ≤ I.xBuf.length
  hvO : I.r * I.iBuf.length ≤ I.vOut.length
  hbO : I.r * I.iBuf.length ≤ I.bdOut.length
  hcb : tubrEnumT (chipH I.k) I.r + 1 ≤ I.cb.length
  hmb : I.mb.length = 4
  hqb : I.qb.length = tubrEnumT (chipH I.k) I.r + 1
  hout : tubrEnumEdgeBound (chipH I.k) I.k * (tubrEnumT (chipH I.k) I.r + 1) ≤ I.out.length
  hcBuf : max 2 (tubrEnumT (chipH I.k) I.r) ≤ I.cBuf.length
  hwI : I.iBuf.length + 2 < 2 ^ w
  hwk : I.k + 2 < 2 ^ w
  hwh : chipH I.k + 2 < 2 ^ w
  hwT : tubrEnumT (chipH I.k) I.r + 2 < 2 ^ w
  hwrT : I.r * tubrEnumT (chipH I.k) I.r + 1 < 2 ^ w
  hwO : I.out.length + 2 < 2 ^ w
  hw3 : 3 < 2 ^ w

/-- Postcondition of `tubrBigFindSpec`. -/
structure BigFindPost (I : BigFindIn) (ret cLen vDrop bdLen : ℕ)
    (iBuf' xBuf' vOut' bdOut' cb' mb' qb' out' cBuf' : List ℕ) : Prop where
  ret_or : ret = 0 ∨ ret = 1
  len_iBuf : iBuf'.length = I.iBuf.length
  len_xBuf : xBuf'.length = I.xBuf.length
  len_vOut : vOut'.length = I.vOut.length
  len_bdOut : bdOut'.length = I.bdOut.length
  len_cb : cb'.length = I.cb.length
  len_mb : mb'.length = I.mb.length
  len_qb : qb'.length = I.qb.length
  len_out : out'.length = I.out.length
  len_cBuf : cBuf'.length = I.cBuf.length
  if_one : ret = 1 →
    cLen ≤ max 2 (tubrEnumT (chipH I.k) I.r) ∧
    (cBuf'.take cLen).Nodup ∧
    I.S.toHGraph.IsChiplet I.k (cBuf'.take cLen).toFinset ∧
    vDrop = (I.S.toHGraph.edgeVerts (cBuf'.take cLen).toFinset).card -
            I.S.toHGraph.lam (cBuf'.take cLen).toFinset ∧
    bdLen = I.S.toHGraph.lam (cBuf'.take cLen).toFinset ∧
    (bdOut'.take bdLen).Nodup ∧
    (bdOut'.take bdLen).toFinset = I.S.toHGraph.bd (cBuf'.take cLen).toFinset
  if_zero : ret = 0 → ∀ D : Finset ℕ, I.S.toHGraph.IsBigChip (chipH I.k) I.k D → I.e ∉ D

/-- Specification of `tubrBigFind`. -/
def tubrBigFindSpec (w : ℕ) : Spec BigFindIn where
  pre := fun I args => ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ)
      (cntP : ℕ) (mP : ℕ) (qP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ) (cBufP : ℕ) (resP : ℕ)
      (a0 : ℕ) (a1 : ℕ) (z : ℕ) (r0 : ℕ) (r1 : ℕ) (r2 : ℕ),
    ⌜args = [I.L.descP, I.e, chipH I.k, I.k, I.r,
        iP, xP, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, outP, posP, cBufP, resP] ∧
      I.Ok w ∧
      iP + I.iBuf.length < 2 ^ w ∧ xP + I.xBuf.length < 2 ^ w ∧
      vOutP + I.vOut.length < 2 ^ w ∧ bdOutP + I.bdOut.length < 2 ^ w ∧
      hdrP + 2 < 2 ^ w ∧ cntP + (chipH I.k + 1 + 1) < 2 ^ w ∧ mP + 4 < 2 ^ w ∧
      qP + (tubrEnumT (chipH I.k) I.r + 1) < 2 ^ w ∧ outP + I.out.length < 2 ^ w ∧
      cBufP + I.cBuf.length < 2 ^ w ∧ resP + 3 < 2 ^ w⌝ *
    hgAssn I.L I.S * Assn.list emP (List.replicate I.S.capE 0) *
    Assn.list iP I.iBuf * Assn.list xP I.xBuf *
    Assn.list vOutP I.vOut * Assn.list bdOutP I.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list cP I.cb * Assn.list cntP (List.replicate (chipH I.k + 1 + 1) 0) *
    Assn.list mP I.mb * Assn.list qP I.qb * Assn.list outP I.out * (posP ↦ z) *
    Assn.list cBufP I.cBuf * (resP ↦ r0) * (resP + 1 ↦ r1) * (resP + 2 ↦ r2)
  post := fun I args ret => ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ)
      (cntP : ℕ) (mP : ℕ) (qP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ) (cBufP : ℕ) (resP : ℕ)
      (a0' : ℕ) (a1' : ℕ) (z' : ℕ) (cLen : ℕ) (vDrop : ℕ) (bdLen : ℕ)
      (iBuf' : List ℕ) (xBuf' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ)
      (cb' : List ℕ) (mb' : List ℕ) (qb' : List ℕ) (out' : List ℕ) (cBuf' : List ℕ),
    ⌜args = [I.L.descP, I.e, chipH I.k, I.k, I.r,
        iP, xP, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, outP, posP, cBufP, resP] ∧
      BigFindPost I ret cLen vDrop bdLen iBuf' xBuf' vOut' bdOut' cb' mb' qb' out' cBuf'⌝ *
    hgAssn I.L I.S * Assn.list emP (List.replicate I.S.capE 0) *
    Assn.list iP iBuf' * Assn.list xP xBuf' *
    Assn.list vOutP vOut' * Assn.list bdOutP bdOut' * (hdrP ↦ a0') * (hdrP + 1 ↦ a1') *
    Assn.list cP cb' * Assn.list cntP (List.replicate (chipH I.k + 1 + 1) 0) *
    Assn.list mP mb' * Assn.list qP qb' * Assn.list outP out' * (posP ↦ z') *
    Assn.list cBufP cBuf' * (resP ↦ cLen) * (resP + 1 ↦ vDrop) * (resP + 2 ↦ bdLen)

set_option maxHeartbeats 1200000 in
theorem tubrBigFind_meets {w : ℕ} {p : Program} {f lcChipP bigScanP extractIncP : ℕ}
    (hp : p.procs[f]? = some (tubrBigFind lcChipP bigScanP extractIncP))
    (hLC : Meets w p lcChipP ((lcChipSpec w).withCost fun x _ =>
      30000 * lcChipBound x.I.length x.X.length x.s x.kB x.r x.p))
    (hScan : Meets w p bigScanP ((tubrBigScanSpec w).withCost fun I _ =>
      tubrBigScanStepCost I.r I.T * I.As.length + 80))
    (hExt : Meets w p extractIncP ((tubrExtractIncSpec w).withCost fun x _ =>
      45 * (x.1.toHGraph.inc x.2.1).card + 35)) :
    Meets w p f ((tubrBigFindSpec w).withCost fun I _ =>
      tubrBigFindCost (chipH I.k) I.k I.r) := by
  sep_enter I with hOk hiP hxP hvOutP hbdOutP hhdrP hcntP hmP hqP houtP hcBufP hresP
  have hV := hOk.hV; have hnorm := hOk.hnorm; have he := hOk.he
  have hk := hOk.hk; have hrk := hOk.hrk; have hnoMultNe := hOk.hnoMultNe
  obtain ⟨hdescP, hvDegP, hvIHP, hvMP, heIHP, hincVP, hincEP, hviNP, heiNP⟩ := hOk.hA
  have heMP := hOk.heMP; have heSP := hOk.heSP
  have h1W : 1 < 2 ^ w := by have := hOk.hw3; wr_omega
  have h2W : 2 < 2 ^ w := by have := hOk.hw3; wr_omega
  wr_set h := chipH I.k
  wr_set B := tubrEnumEdgeBound h I.k
  wr_set T := tubrEnumT h I.r
  -- queue buffer bound with tubrEnumT unfolded
  have hqP_unfold : qP + (3 * (h + 1) ^ I.r + 1) < 2 ^ w := hqP
  -- Read `eSizeP, eIncHP, incVP, eiNextP` from `hgDescP`.
  have hscr0 :
      Assn.list emP (List.replicate I.S.capE 0) * Assn.list iP I.iBuf * Assn.list xP I.xBuf *
      Assn.list vOutP I.vOut * Assn.list bdOutP I.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
      Assn.list cP I.cb * Assn.list cntP (List.replicate (h + 1 + 1) 0) *
      Assn.list mP I.mb * Assn.list qP I.qb * Assn.list outP I.out * (posP ↦ z) *
      Assn.list cBufP I.cBuf * (resP ↦ r0) * (resP + 1 ↦ r1) * (resP + 2 ↦ r2) =
      bfFrame (Assn.list emP (List.replicate I.S.capE 0) * Assn.list iP I.iBuf * Assn.list xP I.xBuf *
        Assn.list vOutP I.vOut * Assn.list bdOutP I.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
        Assn.list cP I.cb * Assn.list cntP (List.replicate (h + 1 + 1) 0) *
        Assn.list mP I.mb * Assn.list qP I.qb * Assn.list outP I.out * (posP ↦ z) *
        Assn.list cBufP I.cBuf * (resP ↦ r0) * (resP + 1 ↦ r1) * (resP + 2 ↦ r2)) := rfl
  sep_apply hscr0
  sep_apply (hgAssn_split_desc_bf I.L I.S)
  sep_apply (tubr_hg_desc_eq I.L)
  sep_step; subst heSizeP
  sep_step; subst heIncHP
  sep_step; subst hincVP_1
  sep_step; subst heiNextP
  sep_apply (tubr_hg_desc_eq I.L).symm
  sep_apply (hgAssn_split_desc_bf I.L I.S).symm
  sep_apply hscr0.symm
  -- Write `mem[iP] := e`, `km1 := k - 1`, call `lcChipP`.
  have hi_pos : 0 < I.iBuf.length := by have := hOk.hiBuf; wr_omega
  sep_step -- mem[iP] := e
  sep_step; subst hkm1 -- km1 := k - 1
  have hcResPack : Assn.list cBufP I.cBuf * (resP ↦ r0) * (resP + 1 ↦ r1) * (resP + 2 ↦ r2) =
      bfFrame (Assn.list cBufP I.cBuf * (resP ↦ r0) * (resP + 1 ↦ r1) * (resP + 2 ↦ r2)) := rfl
  sep_apply hcResPack
  have hiBuf_eq : I.iBuf.set 0 I.e = [I.e] ++ I.iBuf.drop 1 := by
    cases h : I.iBuf with
    | nil => simp [h] at hi_pos
    | cons _ tl => simp
  have hxBuf_eq : I.xBuf = [] ++ I.xBuf := rfl
  rw [hiBuf_eq]
  have hlc_in : (LcChipIn.mk I.L I.S [I.e] (I.iBuf.drop 1) [] I.xBuf
      I.vOut I.bdOut I.cb I.mb I.qb I.out h (I.k - 1) I.r 3).toRec.Ok w := by
    refine ⟨hV, List.nodup_singleton I.e,
      fun x hx => by simp only [LcChipIn.toRec, List.mem_singleton] at hx; rw [hx]; exact he,
      List.nodup_nil, hrk, le_refl _,
      by simp only [LcChipIn.toRec, List.length_singleton, List.length_drop, h]; have := hOk.hiBuf; dsimp only [tubrEnumT] at this ⊢; wr_omega,
      by simp only [LcChipIn.toRec, List.length_nil]; have := hOk.hxBuf; wr_omega,
      by simp only [LcChipIn.toRec, List.length_singleton, List.length_drop]
         have : 1 + (I.iBuf.length - 1) = I.iBuf.length := by wr_omega
         rw [this]; exact hOk.hvO,
      by simp only [LcChipIn.toRec, List.length_singleton, List.length_drop]
         have : 1 + (I.iBuf.length - 1) = I.iBuf.length := by wr_omega
         rw [this]; exact hOk.hbO,
      by simp only [LcChipIn.toRec]; exact hOk.hcb,
      by simp only [LcChipIn.toRec]; exact hOk.hmb,
      by simp only [LcChipIn.toRec]; exact hOk.hqb,
      ?_,
      by simp only [LcChipIn.toRec, List.length_singleton, List.length_drop]; have := hOk.hwI; wr_omega,
      by simp only [LcChipIn.toRec]; have := hOk.hwk; wr_omega,
      by simp only [LcChipIn.toRec]; exact hOk.hwh,
      by simp only [LcChipIn.toRec]; exact hOk.hwT,
      by simp only [LcChipIn.toRec, List.length_nil, Nat.zero_add]; exact hOk.hwO,
      ⟨hdescP, hvDegP, hvIHP, hvMP, heIHP, hincVP, hincEP, hviNP, heiNP⟩⟩
    simp only [LcChipIn.toRec]
    have hbd := lcBound_le_pow I.S.toHGraph h (I.k - 1) [I.e] []
    simp only [List.length_nil] at hbd
    have hexp : I.k - 1 + 1 - 0 + 1 = I.k + 1 := by wr_omega
    rw [hexp] at hbd
    exact le_trans (Nat.mul_le_mul_right (T + 1) hbd) hOk.hout
  have hiP_lc : iP + (([I.e] : List ℕ).length + (I.iBuf.drop 1).length) < 2 ^ w := by
    simp; wr_omega
  have hxP_lc : xP + (([] : List ℕ).length + I.xBuf.length) < 2 ^ w := by simpa using hxP
  sep_step from (LcChipIn.mk I.L I.S [I.e] (I.iBuf.drop 1) [] I.xBuf
    I.vOut I.bdOut I.cb I.mb I.qb I.out h (I.k - 1) I.r 3)
  have hlc_out : LcRecOut I.S.toHGraph h (I.k - 1) T 3 [I.e] [] [] I.out c mb' out' pos' := by
    assumption
  have hirest'_len : irest'.length = (I.iBuf.drop 1).length := by assumption
  have hxrest'_len : xrest'.length = I.xBuf.length := by assumption
  have hvOut'_len : vOut'.length = I.vOut.length := by assumption
  have hbdOut'_len : bdOut'.length = I.bdOut.length := by assumption
  have hcb'_len : cb'.length = I.cb.length := by assumption
  have hmb'_len : mb'.length = I.mb.length := by assumption
  have hqb'_len : qb'.length = I.qb.length := by assumption
  have hout'_len : out'.length = I.out.length := by assumption
  have hiBuf'_len : ([I.e] ++ irest').length = I.iBuf.length := by
    simp [hirest'_len]; wr_omega
  sep_apply hcResPack.symm
  sep_step -- if c == 1
  · -- Branch `c = 1`: `mb'` is a multiplicity-`3`-violator of `I.S.toHGraph`!
    rcases hlc_out with ⟨hc0, _⟩ | ⟨_, hmb_nd, hmb_viol⟩
    · wr_omega
    have hmb4 : mb'.length = 4 := hmb'_len.trans hOk.hmb
    have hmbP_bd : mP + mb'.length < 2 ^ w := by wr_omega
    have he0_lt : 0 < mb'.length := by wr_omega
    have he1_lt : 1 < mb'.length := by wr_omega
    have he2_lt : 2 < mb'.length := by wr_omega
    wr_set e0 := mb'[0]'he0_lt
    wr_set e1 := mb'[1]'he1_lt
    wr_set e2 := mb'[2]'he2_lt
    have he0_in : e0 ∈ mb'.toFinset := List.mem_toFinset.mpr (List.getElem_mem he0_lt)
    have he1_in : e1 ∈ mb'.toFinset := List.mem_toFinset.mpr (List.getElem_mem he1_lt)
    have he2_in : e2 ∈ mb'.toFinset := List.mem_toFinset.mpr (List.getElem_mem he2_lt)
    have hne01 : e0 ≠ e1 := fun heq => by
      have hinj := List.nodup_iff_injective_getElem.mp hmb_nd
      have := congrArg Fin.val (@hinj ⟨0, he0_lt⟩ ⟨1, he1_lt⟩ heq); dsimp only at this; wr_omega
    have hne02 : e0 ≠ e2 := fun heq => by
      have hinj := List.nodup_iff_injective_getElem.mp hmb_nd
      have := congrArg Fin.val (@hinj ⟨0, he0_lt⟩ ⟨2, he2_lt⟩ heq); dsimp only at this; wr_omega
    have hne12 : e1 ≠ e2 := fun heq => by
      have hinj := List.nodup_iff_injective_getElem.mp hmb_nd
      have := congrArg Fin.val (@hinj ⟨1, he1_lt⟩ ⟨2, he2_lt⟩ heq); dsimp only at this; wr_omega
    have he0_G : e0 ∈ I.S.toHGraph.edges := hmb_viol.1 he0_in
    have he1_G : e1 ∈ I.S.toHGraph.edges := hmb_viol.1 he1_in
    have he2_G : e2 ∈ I.S.toHGraph.edges := hmb_viol.1 he2_in
    have hinc01 : I.S.toHGraph.inc e0 = I.S.toHGraph.inc e1 := hmb_viol.2.2 e0 he0_in e1 he1_in
    have hinc02 : I.S.toHGraph.inc e0 = I.S.toHGraph.inc e2 := hmb_viol.2.2 e0 he0_in e2 he2_in
    have hcard_e0 : (I.S.toHGraph.inc e0).card = I.k - 1 := hnoMultNe _ hmb_viol e0 he0_in
    have hcard_le_r : (I.S.toHGraph.inc e0).card ≤ I.r := card_inc_le_of_rank hrk he0_G
    -- Read `e0, e1`, write `cBuf[0] := e0, cBuf[1] := e1`, call `extractIncP`, write `resP`.
    have hcBuf2 : 2 ≤ I.cBuf.length := le_trans (le_max_left 2 _) hOk.hcBuf
    sep_step; sep_step -- e0 := mem[mP]; e1 := mem[mP + 1]
    sep_step; sep_step -- mem[cBufP] := e0; mem[cBufP + 1] := e1
    have hbd_cap : (I.S.toHGraph.inc e0).card ≤ bdOut'.length := by
      rw [hbdOut'_len]
      have h1 : I.r ≤ I.r * I.iBuf.length := Nat.le_mul_of_pos_right _ hi_pos
      have h2 := hOk.hbO
      wr_omega
    have hbdOutP' : bdOutP + bdOut'.length < 2 ^ w := by rw [hbdOut'_len]; exact hbdOutP
    have hszW_e0 : (I.S.toHGraph.inc e0).card + 1 < 2 ^ w := by have := hOk.hwk; wr_omega
    -- Pack everything except `eIncHead, incV, eiNext, bdOut'` for `extractIncP`.
    sep_apply (hgAssn_split_inc_bf I.L I.S)
    have hexPack :
        Assn.list emP (List.replicate I.S.capE 0) * Assn.list iP ([I.e] ++ irest') *
        Assn.list xP ([] ++ xrest') * Assn.list vOutP vOut' *
        (hdrP ↦ a0_1) * (hdrP + 1 ↦ a1_1) * Assn.list cP cb' *
        Assn.list cntP (List.replicate (h + 1 + 1) 0) * Assn.list mP mb' *
        Assn.list qP qb' * Assn.list outP out' * (posP ↦ pos') *
        Assn.list cBufP ((I.cBuf.set 0 e0).set 1 e1) *
        (resP ↦ r0) * (resP + 1 ↦ r1) * (resP + 2 ↦ r2) =
        bfFrame (Assn.list emP (List.replicate I.S.capE 0) * Assn.list iP ([I.e] ++ irest') *
          Assn.list xP ([] ++ xrest') * Assn.list vOutP vOut' *
          (hdrP ↦ a0_1) * (hdrP + 1 ↦ a1_1) * Assn.list cP cb' *
          Assn.list cntP (List.replicate (h + 1 + 1) 0) * Assn.list mP mb' *
          Assn.list qP qb' * Assn.list outP out' * (posP ↦ pos') *
          Assn.list cBufP ((I.cBuf.set 0 e0).set 1 e1) *
          (resP ↦ r0) * (resP + 1 ↦ r1) * (resP + 2 ↦ r2)) := rfl
    sep_apply hexPack
    sep_step from (I.S, e0, bdOut')
    have hbdLen_eq : bdLen = (I.S.toHGraph.inc e0).card := by assumption
    have hbd2_len : dst'.length = bdOut'.length := by assumption
    have hbd2_nd : (dst'.take (I.S.toHGraph.inc e0).card).Nodup := by assumption
    have hbd2_set : (dst'.take (I.S.toHGraph.inc e0).card).toFinset = I.S.toHGraph.inc e0 := by assumption
    rw [← hbdLen_eq] at hbd2_nd hbd2_set
    sep_apply hexPack.symm
    sep_apply (hgAssn_split_inc_bf I.L I.S).symm
    sep_step; sep_step; sep_step -- mem[resP] := 2; mem[resP + 1] := 0; mem[resP + 2] := bdLen
    -- Prove `BigFindPost` for `C = [e0, e1]`!
    wr_set cBuf' := (I.cBuf.set 0 e0).set 1 e1
    have hcBuf'_len : cBuf'.length = I.cBuf.length := by simp [cBuf']
    have htk2 : cBuf'.take 2 = [e0, e1] := by
      dsimp only [cBuf']
      cases hcb : I.cBuf with
      | nil => simp [hcb] at hcBuf2
      | cons x0 rest0 =>
        cases hcb2 : rest0 with
        | nil => simp [hcb, hcb2] at hcBuf2
        | cons x1 rest1 => simp
    have hC_nd : (cBuf'.take 2).Nodup := by rw [htk2]; simp [hne01]
    have hC_fs : (cBuf'.take 2).toFinset = {e0, e1} := by rw [htk2]; simp
    have hC_sub : ({e0, e1} : Finset ℕ) ⊆ I.S.toHGraph.edges := by
      intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact he0_G; exact he1_G
    have hC_ev : I.S.toHGraph.edgeVerts ({e0, e1} : Finset ℕ) = I.S.toHGraph.inc e0 := by
      ext v; simp only [HGraph.mem_edgeVerts, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl | rfl, hv⟩; exact hv; exact hinc01 ▸ hv
      · intro hv; exact ⟨e0, Or.inl rfl, hv⟩
    have hC_bd : I.S.toHGraph.bd ({e0, e1} : Finset ℕ) = I.S.toHGraph.inc e0 := by
      ext v; simp only [HGraph.mem_bd]
      constructor
      · rintro ⟨⟨x, hx, _, hv⟩, _⟩
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact hv; exact hinc01 ▸ hv
      · intro hv
        refine ⟨⟨e0, Finset.mem_insert_self _ _, he0_G, hv⟩,
          ⟨e2, he2_G, fun hm => by
            rw [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h; exact hne02 h.symm; exact hne12 h.symm,
            hinc02 ▸ hv⟩⟩
    have hC_lam : I.S.toHGraph.lam ({e0, e1} : Finset ℕ) = (I.S.toHGraph.inc e0).card := by
      unfold HGraph.lam; rw [hC_bd]
    have hC_chip : I.S.toHGraph.IsChiplet I.k ({e0, e1} : Finset ℕ) := by
      right
      refine ⟨⟨hC_sub, Finset.card_pair hne01, fun a ha b hb => ?_⟩, fun x hx => ?_, mb'.toFinset, hmb_viol, ?_⟩
      · rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · exact hinc01
        · exact hinc01.symm
        · rfl
      · rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact hcard_e0; rw [← hinc01]; exact hcard_e0
      · intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact he0_in; exact he1_in
    have hPost : BigFindPost I 1 2 0 bdLen ([I.e] ++ irest') xrest' vOut' dst' cb' mb' qb' out' cBuf' :=
      ⟨Or.inr rfl, hiBuf'_len, hxrest'_len, hvOut'_len, hbd2_len.trans hbdOut'_len,
       hcb'_len, hmb'_len, hqb'_len, hout'_len, hcBuf'_len,
       fun _ => ⟨le_max_left 2 _, hC_nd, by rw [hC_fs]; exact hC_chip,
         by rw [hC_fs, hC_ev, hC_lam]; wr_omega, by rw [hC_fs, hC_lam]; exact hbdLen_eq,
         hbd2_nd, by rw [hC_fs, hC_bd]; exact hbd2_set⟩,
       fun h => by wr_omega⟩
    have hcost1 : 30000 * lcChipBound 1 0 h (I.k - 1) I.r 3 + (45 * (I.S.toHGraph.inc e0).card + 35) + 120 ≤
        tubrBigFindCost h I.k I.r := by
      unfold tubrBigFindCost
      have : 45 * (I.S.toHGraph.inc e0).card ≤ 45 * I.r := Nat.mul_le_mul_left 45 hcard_le_r
      wr_omega
    simp only [List.length_singleton, List.length_nil]
    sep_run
  · -- Branch `c ≠ 1`: `lcChip` returned `c = 0` with `As`! Call `tubrBigScan`!
    rcases hlc_out with ⟨_, As, hAs, hout'_eq, hpos'_eq⟩ | ⟨hc1, _, _⟩
    · sep_step -- pos := mem[posP]
      obtain ⟨hAs_snd, hAs_comp, hAs_len⟩ := hAs
      have hAs_leB : As.length ≤ B := by
        have h1 := lcBound_le_pow I.S.toHGraph h (I.k - 1) [I.e] []
        simp only [List.length_nil] at h1
        have hexp : I.k - 1 + 1 - 0 + 1 = I.k + 1 := by wr_omega
        rw [hexp] at h1
        exact le_trans hAs_len h1
      have hpos'_val : pos' = (lcEnc As).length := by simpa using hpos'_eq
      have hout'_val : out' = lcEnc As ++ I.out.drop (lcEnc As).length := by simpa using hout'_eq
      rw [hout'_val, hpos'_val]
      have hpackS :
          Assn.list emP (List.replicate I.S.capE 0) * Assn.list iP ([I.e] ++ irest') *
          Assn.list xP ([] ++ xrest') * Assn.list cP cb' *
          Assn.list cntP (List.replicate (h + 1 + 1) 0) * Assn.list mP mb' * (posP ↦ (lcEnc As).length) =
          bfFrame (Assn.list emP (List.replicate I.S.capE 0) * Assn.list iP ([I.e] ++ irest') *
            Assn.list xP ([] ++ xrest') * Assn.list cP cb' *
            Assn.list cntP (List.replicate (h + 1 + 1) 0) * Assn.list mP mb' * (posP ↦ (lcEnc As).length)) := rfl
      sep_apply hpackS
      let scanIn : BigScanIn :=
        ⟨I.L, I.S, As, I.out.drop (lcEnc As).length, I.e, h, I.k, I.r, T, vOut', bdOut', qb', I.cBuf⟩
      have hScanOk : scanIn.Ok w :=
        ⟨hV, hnorm, hk, hrk, hAs_snd,
         by dsimp only [scanIn, T, h]; rw [hvOut'_len]; exact le_trans (Nat.mul_le_mul_left I.r (by have := hOk.hiBuf; wr_omega)) hOk.hvO,
         by dsimp only [scanIn, T, h]; rw [hbdOut'_len]; exact le_trans (Nat.mul_le_mul_left I.r (by have := hOk.hiBuf; wr_omega)) hOk.hbO,
         by dsimp only [scanIn, T, h]; rw [hqb'_len, hOk.hqb], le_trans (le_max_right 2 T) hOk.hcBuf,
         hOk.hwT, hOk.hwrT, by dsimp only [scanIn]; have := hOk.hwk; wr_omega, h2W,
         hdescP, hvDegP, hvIHP, hvMP, heIHP, heMP, heSP, hincVP, hincEP, hviNP, heiNP⟩
      have houtP' : outP + (lcEnc As ++ I.out.drop (lcEnc As).length).length < 2 ^ w := by
        rw [← hout'_val, hout'_len]; exact houtP
      have hvOutP' : vOutP + vOut'.length < 2 ^ w := by rw [hvOut'_len]; exact hvOutP
      have hbdOutP' : bdOutP + bdOut'.length < 2 ^ w := by rw [hbdOut'_len]; exact hbdOutP
      have hqP' : qP + qb'.length < 2 ^ w := by rw [hqb'_len, hOk.hqb]; exact hqP
      sep_step from scanIn
      have hScP : BigScanPost scanIn found r0' r1' r2' vOut'_1 bdOut'_1 qBuf' cBuf' := by assumption
      sep_apply hpackS.symm
      have hPost : BigFindPost I found r0' r1' r2' ([I.e] ++ irest') xrest' vOut'_1 bdOut'_1
          cb' mb' qBuf' (lcEnc As ++ I.out.drop (lcEnc As).length) cBuf' := by
        refine ⟨hScP.ret_or, hiBuf'_len, hxrest'_len, hScP.len_vOut.trans hvOut'_len,
          hScP.len_bdOut.trans hbdOut'_len, hcb'_len, hmb'_len, hScP.len_qBuf.trans hqb'_len,
          by rw [← hout'_val]; exact hout'_len, hScP.len_cBuf, ?_, ?_⟩
        · intro h1
          obtain ⟨hle, hnd, hbig, hdrop, hbdl, hbdnd, hbdset⟩ := hScP.if_one h1
          exact ⟨le_trans hle (le_max_right 2 T), hnd, Or.inl hbig, hdrop, hbdl, hbdnd, hbdset⟩
        · intro h0 D hD heD
          have hcond_D : LcCond I.S.toHGraph h (I.k - 1) ({I.e} : Finset ℕ) ∅ D :=
            isBigChip_lcCond hD heD
          obtain ⟨A, hA_in, hA_eq⟩ := hAs_comp D (by simpa using hcond_D)
          exact hScP.if_zero h0 A hA_in (hA_eq.symm ▸ hD)
      have hcost0 : 30000 * lcChipBound 1 0 h (I.k - 1) I.r 3 +
          (tubrBigScanStepCost I.r T * As.length + 80) + 120 ≤ tubrBigFindCost h I.k I.r := by
        unfold tubrBigFindCost
        have h1 : tubrBigScanStepCost I.r T * As.length ≤ tubrBigScanStepCost I.r T * B :=
          Nat.mul_le_mul_left _ hAs_leB
        dsimp only [B, T] at h1 ⊢
        wr_omega
      dsimp only [scanIn] at *
      simp only [List.length_singleton, List.length_nil]
      sep_run
    · exact (hcond hc1).elim

end MinorDecomp

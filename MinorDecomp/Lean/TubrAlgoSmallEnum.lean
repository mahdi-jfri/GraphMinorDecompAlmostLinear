module

public import MinorDecomp.Lean.LocalChip
public import MinorDecomp.Lean.TubrAlgoIntConn
public import MinorDecomp.Lean.TubrAlgoMultHelpers
public import MinorDecomp.Lean.TubrAlgoRadix
public import MinorDecomp.Lean.TubrAlgoMath

import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Prechip Enumeration for Lemma 13.7

This file implements the prechip enumeration phase of Korhonen's Lemma 13.7
(`lem:tubrtoubrremovesmallchipsalg`):

1. `tubrAllLtSize`: checks whether every hyperedge in a candidate set `A` has size `< k - 1`.
2. `tubrWritePrechip`: stores an accepted `(h, k)`-prechip `A` into a CSR table
   `(pOff, pEdges, pVerts)` together with its canonical sorted boundary key `canonicalKey (bd A) k nV`.
3. `tubrSmallFilter`: scans one output buffer `lcEnc As` produced by Lemma 7.3 (`lcChip`),
   filtering for `(h, k)`-prechips via `tubrAllLtSize` and `tubrCheckIntConn`.
4. `tubrSmallEnum`: iterates Lemma 7.3 (`lcChip`) over all hyperedges `e < d` of size `< k - 1`
   and runs `tubrSmallFilter`, enumerating every `(h, k)`-prechip of `G` at least once.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep Finset HGraph

/-- Opaque frame wrapper to hide untouched atoms during `sep_step`/`sep_while`. -/
private def seFrame (A : Assn) : Assn := A

/-! ## Math helpers for prechip enumeration -/

/-- A hypergraph with `multiplicity ≤ p` has no multiplicity-`p`-violator. -/
lemma not_isMultViolator_of_multiplicity_le {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : HGraph V E} {p : ℕ} (hm : G.multiplicity ≤ p) {M : Finset E} :
    ¬ G.IsMultViolator p M := by
  rintro ⟨hMsub, hMcard, hMinc⟩
  have hMne : M.Nonempty := Finset.card_pos.mp (by wr_omega)
  obtain ⟨e₀, he₀⟩ := hMne
  have hsub : M ⊆ G.edges.filter (fun e => G.inc e = G.inc e₀) := fun e he =>
    Finset.mem_filter.mpr ⟨hMsub he, hMinc e he e₀ he₀⟩
  have hle : M.card ≤ G.edgeMult e₀ := Finset.card_le_card hsub
  have hle2 : G.edgeMult e₀ ≤ G.multiplicity :=
    Finset.le_sup (f := G.edgeMult) (hMsub he₀)
  wr_omega

/-- Every `(h, k)`-prechip `C` containing `e` (with `2 ≤ k`) satisfies `LcCond G h (k - 1) {e} ∅ C`. -/
lemma isPreChip_lcCond {G : HGraph ℕ ℕ} {h k e : ℕ} {C : Finset ℕ}
    (hpre : G.IsPreChip h k C) (he : e ∈ C) :
    LcCond G h (k - 1) ({e} : Finset ℕ) ∅ C := by
  obtain ⟨hCG, hVle, hlam, hic, _⟩ := hpre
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

/-- In a normal hypergraph (`2 ≤ k`), any `LcSound` set `A` that is internally connected and has
all edge sizes `< k - 1` is an `(h, k)`-prechip. -/
lemma isPreChip_of_lcSound {G : HGraph ℕ ℕ} {h k T e : ℕ} {A : List ℕ}
    (hnorm : G.IsNormal) (hk : 2 ≤ k)
    (hsnd : LcSound G h (k - 1) T [e] [] A)
    (hsz : ∀ x ∈ A, (G.inc x).card < k - 1)
    (hic : G.IsInternallyConnected A.toFinset) :
    G.IsPreChip h k A.toFinset := by
  obtain ⟨_, _, _, hAG, hVle, _, hlam⟩ := hsnd
  refine ⟨hAG, hVle, by wr_omega, hic, fun x hx => ?_⟩
  rw [hnorm.lam_singleton (hAG hx)]
  exact hsz x (List.mem_toFinset.mp hx)

/-- The `j`-th prechip edge list stored in the CSR table `(pOff, pEdges)`. -/
def prechipSlice (pEdges pOff : List ℕ) (j : ℕ) : List ℕ :=
  (pEdges.drop (pOff.getD j 0)).take (pOff.getD (j + 1) 0 - pOff.getD j 0)

/-- Invariant of the accumulated prechip table `(keys, pVerts, pOff, pEdges)` with `M` entries
and `pPos` total stored edge references. -/
structure PrechipTableInv (G : HGraph ℕ ℕ) (h k nV : ℕ)
    (keys pVerts pOff pEdges : List ℕ) (M pPos : ℕ) : Prop where
  hM_keys : M * k ≤ keys.length
  hM_pv : M ≤ pVerts.length
  hM_poff : M + 1 ≤ pOff.length
  hpPos_le : pPos ≤ pEdges.length
  hpoff_0 : pOff.getD 0 0 = 0
  hpoff_M : pOff.getD M 0 = pPos
  hpoff_mono : ∀ j < M, pOff.getD j 0 ≤ pOff.getD (j + 1) 0
  hpoff_le : ∀ j ≤ M, pOff.getD j 0 ≤ pPos
  hpre : ∀ j < M,
    let A := prechipSlice pEdges pOff j
    A.Nodup ∧ G.IsPreChip h k A.toFinset ∧
      pVerts.getD j 0 = (G.edgeVerts A.toFinset).card ∧
      keyVecAt keys k j = canonicalKey (G.bd A.toFinset) k nV

lemma prechipSlice_eq_of_prefix {pEdges pEdges' pOff pOff' : List ℕ} {M pPos j : ℕ}
    (hj : j < M)
    (hmono : pOff.getD j 0 ≤ pOff.getD (j + 1) 0)
    (hle : pOff.getD (j + 1) 0 ≤ pPos)
    (hpe : pEdges'.take pPos = pEdges.take pPos)
    (hpo : pOff'.take (M + 1) = pOff.take (M + 1)) :
    prechipSlice pEdges' pOff' j = prechipSlice pEdges pOff j := by
  have hpo_eq : ∀ t ≤ M, pOff'.getD t 0 = pOff.getD t 0 := fun t ht => by
    have h1 := congrArg (fun l => l.getD t 0) hpo
    have h2 : ∀ l : List ℕ, (l.take (M + 1)).getD t 0 = l.getD t 0 := fun l => by
      by_cases hlt : t < l.length
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; wr_omega),
            List.getElem_take, List.getD_eq_getElem _ _ hlt]
      · rw [List.getD_eq_default _ _ (by rw [List.length_take]; wr_omega),
            List.getD_eq_default _ _ (by wr_omega)]
    rwa [h2 pOff', h2 pOff] at h1
  unfold prechipSlice
  rw [hpo_eq j (by wr_omega), hpo_eq (j + 1) (by wr_omega)]
  wr_set lo := pOff.getD j 0
  wr_set hi := pOff.getD (j + 1) 0
  have hsub : ∀ l : List ℕ, (l.drop lo).take (hi - lo) = ((l.take pPos).drop lo).take (hi - lo) := by
    intro l
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by wr_omega)]
  rw [hsub pEdges', hsub pEdges, hpe]

/-- Split `hgAssn L S` to expose `eSize` as a standalone list atom. -/
private lemma hgAssn_split_eSize (L : HGLayout) (S : HGState) :
    hgAssn L S =
      Assn.list L.eSizeP S.eSize *
      seFrame (Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
        Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead *
        Assn.list L.vMarkP S.vMark * Assn.list L.eActiveP S.eActive *
        Assn.list L.eIncHeadP S.eIncHead * Assn.list L.eMarkP S.eMark *
        Assn.list L.incVP S.incV * Assn.list L.incEP S.incE *
        Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext *
        Assn.list L.eiNextP S.eiNext) := by
  rw [tubr_hgAssn_unfold]
  unfold seFrame
  ac_rfl

/-! ## Procedure 1: `tubrAllLtSize` -/

/-- Returns `1` iff every hyperedge `e ∈ A` has `eSize[e] < lim`, else `0`. -/
wram_def tubrAllLtSize (eSizeP, aPtr, aLen, lim) {
  ok := 1
  i := 0
  while i < aLen {
    e := mem[aPtr + i]
    sz := mem[eSizeP + e]
    if sz < lim {
      ok := ok
    } else {
      ok := 0
    }
    i := i + 1
  }
  return ok
}

/-- Loop invariant for `tubrAllLtSize`. -/
private structure AllLtInv (eSize A : List ℕ) (lim i ok : ℕ) : Prop where
  hi : i ≤ A.length
  hok : ok = 0 ∨ ok = 1
  hiff : ok = 1 ↔ ∀ e ∈ A.take i, eSize.getD e 0 < lim

/-- Specification of `tubrAllLtSize`. -/
def tubrAllLtSizeSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun ⟨eSize, A, lim⟩ args => ⨆ (eSizeP : ℕ) (aPtr : ℕ),
    ⌜args = [eSizeP, aPtr, A.length, lim] ∧
      (∀ e ∈ A, e < eSize.length) ∧
      eSizeP + eSize.length < 2 ^ w ∧ aPtr + A.length < 2 ^ w ∧
      lim < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list eSizeP eSize * Assn.list aPtr A
  post := fun ⟨eSize, A, lim⟩ args r => ⨆ (eSizeP : ℕ) (aPtr : ℕ),
    ⌜args = [eSizeP, aPtr, A.length, lim] ∧
      (r = 0 ∨ r = 1) ∧ (r = 1 ↔ ∀ e ∈ A, eSize.getD e 0 < lim)⌝ *
    Assn.list eSizeP eSize * Assn.list aPtr A

theorem tubrAllLtSize_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some tubrAllLtSize) :
    Meets w p f ((tubrAllLtSizeSpec w).withCost fun x _ => 45 * x.2.1.length + 30) := by
  sep_enter ⟨eSize, A, lim⟩ with hlt heSP haP hlimW h1W
  sep_step; sep_step
  sep_while (fun (q : ℕ × ℕ × ℕ × ℕ) =>
    (⟨[eSizeP, aPtr, A.length, lim, q.2.1, q.1, q.2.2.1, q.2.2.2],
      AllLtInv eSize A lim q.1 q.2.1,
      45 * (A.length - q.1) + 15,
      [Assn.list eSizeP eSize, Assn.list aPtr A]⟩ : SInv))
    (fun q => A.length - q.1)
    from (0, 1, 0, 0)
    with ⟨i, ok, eO, szO⟩
  · have hi_lt : i < A.length := hcond
    have he_lt : A[i]'hi_lt < eSize.length := hlt _ (List.getElem_mem hi_lt)
    sep_step
    have hsz_g : eSize[A[i]'hi_lt]'he_lt = eSize.getD (A[i]'hi_lt) 0 :=
      (List.getD_eq_getElem _ _ he_lt).symm
    sep_step; rw [hsz_g] at hsz; subst hsz
    sep_step
    · sep_step; sep_step
      refine ⟨by wr_omega, hinv.hok, ?_⟩
      rw [hinv.hiff, List.take_succ_eq_append_getElem hi_lt]
      constructor
      · intro hall x hx
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with h | rfl
        · exact hall x h
        · exact hcond_1
      · intro hall x hx
        exact hall x (List.mem_append_left _ hx)
    · sep_step; sep_step
      refine ⟨by wr_omega, Or.inl rfl, ?_⟩
      constructor
      · intro h; wr_omega
      · intro hall
        have hmem : A[i]'hi_lt ∈ A.take (i + 1) := by
          rw [List.take_succ_eq_append_getElem hi_lt]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        have := hall _ hmem; wr_omega
  · have hi_eq : i = A.length := by have := hinv.hi; wr_omega
    have hiff : ok = 1 ↔ ∀ e ∈ A, eSize.getD e 0 < lim := by
      have := hinv.hiff; rwa [hi_eq, List.take_length] at this
    have hok := hinv.hok
    sep_run
  · exact ⟨Nat.zero_le _, Or.inr rfl, by simp⟩

/-! ## Procedure 2: `tubrWritePrechip` -/

/-- Append a prechip `(bdOut[0..bdLen-1], vLen, A)` at slot `M` (`pPos .. pPos + aLen`)
of the prechip table `(keys, pVerts, pOff, pEdges)`. Returns `pPos + aLen`. -/
wram_def tubrWritePrechip (insSortP : ℕ)
    (bdOutP, bdLen, vLen, aPtr, aLen, k, nV, keysP, pVertsP, pOffP, pEdgesP, M, pPos) {
  rowP := keysP + M * k
  i := 0
  while i < bdLen {
    v := mem[bdOutP + i]
    mem[rowP + i] := v
    i := i + 1
  }
  z := insSortP(rowP, bdLen)
  i := bdLen
  while i < k {
    mem[rowP + i] := nV
    i := i + 1
  }
  mem[pVertsP + M] := vLen
  dstP := pEdgesP + pPos
  i := 0
  while i < aLen {
    e := mem[aPtr + i]
    mem[dstP + i] := e
    i := i + 1
  }
  newPos := pPos + aLen
  m1 := M + 1
  mem[pOffP + m1] := newPos
  return newPos
}

/-- Input bundle for `tubrWritePrechipSpec`. -/
structure WritePrechipIn where
  bdList : List ℕ
  A : List ℕ
  vLen : ℕ
  k : ℕ
  nV : ℕ
  keys : List ℕ
  pVerts : List ℕ
  pOff : List ℕ
  pEdges : List ℕ
  M : ℕ
  pPos : ℕ

/-- Postcondition of `tubrWritePrechipSpec`. -/
structure WritePrechipPost (I : WritePrechipIn) (r : ℕ)
    (keys' pVerts' pOff' pEdges' : List ℕ) : Prop where
  ret_eq : r = I.pPos + I.A.length
  len_keys : keys'.length = I.keys.length
  len_pv : pVerts'.length = I.pVerts.length
  len_poff : pOff'.length = I.pOff.length
  len_pe : pEdges'.length = I.pEdges.length
  key_new : keyVecAt keys' I.k I.M = canonicalKey I.bdList.toFinset I.k I.nV
  key_old : ∀ j ≠ I.M, keyVecAt keys' I.k j = keyVecAt I.keys I.k j
  pv_eq : pVerts' = I.pVerts.set I.M I.vLen
  poff_eq : pOff' = I.pOff.set (I.M + 1) (I.pPos + I.A.length)
  pe_pref : pEdges'.take I.pPos = I.pEdges.take I.pPos
  pe_new : (pEdges'.drop I.pPos).take I.A.length = I.A

/-- Specification of `tubrWritePrechip`. -/
def tubrWritePrechipSpec (w : ℕ) : Spec WritePrechipIn where
  pre := fun I args => ⨆ (bdOutP : ℕ) (aPtr : ℕ) (keysP : ℕ) (pVertsP : ℕ) (pOffP : ℕ) (pEdgesP : ℕ),
    ⌜args = [bdOutP, I.bdList.length, I.vLen, aPtr, I.A.length, I.k, I.nV,
        keysP, pVertsP, pOffP, pEdgesP, I.M, I.pPos] ∧
      I.bdList.Nodup ∧ I.bdList.length ≤ I.k ∧
      I.M * I.k + I.k ≤ I.keys.length ∧
      I.M < I.pVerts.length ∧ I.M + 1 < I.pOff.length ∧
      I.pPos + I.A.length ≤ I.pEdges.length ∧
      bdOutP + I.bdList.length < 2 ^ w ∧ aPtr + I.A.length < 2 ^ w ∧
      keysP + I.keys.length < 2 ^ w ∧ pVertsP + I.pVerts.length < 2 ^ w ∧
      pOffP + I.pOff.length < 2 ^ w ∧ pEdgesP + I.pEdges.length < 2 ^ w ∧
      I.vLen < 2 ^ w ∧ I.k < 2 ^ w ∧ I.nV < 2 ^ w ∧
      I.M + 1 < 2 ^ w ∧ I.pPos + I.A.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list bdOutP I.bdList * Assn.list aPtr I.A *
    Assn.list keysP I.keys * Assn.list pVertsP I.pVerts *
    Assn.list pOffP I.pOff * Assn.list pEdgesP I.pEdges
  post := fun I args r => ⨆ (bdOutP : ℕ) (aPtr : ℕ) (keysP : ℕ) (pVertsP : ℕ) (pOffP : ℕ) (pEdgesP : ℕ)
      (keys' : List ℕ) (pVerts' : List ℕ) (pOff' : List ℕ) (pEdges' : List ℕ),
    ⌜args = [bdOutP, I.bdList.length, I.vLen, aPtr, I.A.length, I.k, I.nV,
        keysP, pVertsP, pOffP, pEdgesP, I.M, I.pPos] ∧
      WritePrechipPost I r keys' pVerts' pOff' pEdges'⌝ *
    Assn.list bdOutP I.bdList * Assn.list aPtr I.A *
    Assn.list keysP keys' * Assn.list pVertsP pVerts' *
    Assn.list pOffP pOff' * Assn.list pEdgesP pEdges'

private structure CopyPrefInv (src cur : List ℕ) (len i : ℕ) : Prop where
  hi : i ≤ src.length
  hlen : cur.length = len
  hpref : cur.take i = src.take i

private structure PadKeyInv (ys cur : List ℕ) (k nV i : ℕ) : Prop where
  hlo : ys.length ≤ i
  hhi : i ≤ k
  hlen : cur.length = k
  hpref : cur.take i = ys ++ List.replicate (i - ys.length) nV

set_option maxHeartbeats 600000 in
theorem tubrWritePrechip_meets {w : ℕ} {p : Program} {f insSortP : ℕ}
    (hp : p.procs[f]? = some (tubrWritePrechip insSortP))
    (hSort : Meets w p insSortP ((tubrInsSortSpec w).withCost fun xs _ =>
      60 * xs.length * xs.length + 70 * xs.length + 40)) :
    Meets w p f ((tubrWritePrechipSpec w).withCost fun I _ =>
      60 * I.k * I.k + 150 * I.k + 45 * I.A.length + 140) := by
  sep_enter I with hbdNd hbdLe hMkeys hMpv hMpoff hpPosLe hbdP haP hkeysP hpvP hpoffP hpeP
    hvW hkW hnVW hM1W hpPosW h1W
  wr_set lo := I.M * I.k
  wr_set row0 := (I.keys.drop lo).take I.k
  have hrow0_len : row0.length = I.k := by
    simp only [row0, List.length_take, List.length_drop]; wr_omega
  have hrowP_bd : keysP + lo + I.k < 2 ^ w := by wr_omega
  have hkeys_sp := assn_list_slice3 keysP (xs := I.keys) (lo := lo) (hi := lo + I.k) (by wr_omega) hMkeys
  rw [show lo + I.k - lo = I.k by wr_omega] at hkeys_sp
  sep_apply hkeys_sp
  have hpe_sp := assn_list_slice3 pEdgesP (xs := I.pEdges) (lo := I.pPos) (hi := I.pPos + I.A.length)
    (by wr_omega) hpPosLe
  rw [show I.pPos + I.A.length - I.pPos = I.A.length by wr_omega] at hpe_sp
  sep_apply hpe_sp
  wr_set dst0 := (I.pEdges.drop I.pPos).take I.A.length
  have hdst0_len : dst0.length = I.A.length := by
    simp only [dst0, List.length_take, List.length_drop]; wr_omega
  -- Pack unused atoms during Loop 1 + Sort + Loop 2.
  have hpack1 :
      Assn.list aPtr I.A * Assn.list keysP (I.keys.take lo) * Assn.list (keysP + (lo + I.k)) (I.keys.drop (lo + I.k)) *
      Assn.list pVertsP I.pVerts * Assn.list pOffP I.pOff *
      Assn.list pEdgesP (I.pEdges.take I.pPos) * Assn.list (pEdgesP + I.pPos) dst0 *
      Assn.list (pEdgesP + (I.pPos + I.A.length)) (I.pEdges.drop (I.pPos + I.A.length)) =
      seFrame (Assn.list aPtr I.A * Assn.list keysP (I.keys.take lo) * Assn.list (keysP + (lo + I.k)) (I.keys.drop (lo + I.k)) *
        Assn.list pVertsP I.pVerts * Assn.list pOffP I.pOff *
        Assn.list pEdgesP (I.pEdges.take I.pPos) * Assn.list (pEdgesP + I.pPos) dst0 *
        Assn.list (pEdgesP + (I.pPos + I.A.length)) (I.pEdges.drop (I.pPos + I.A.length))) := rfl
  sep_apply hpack1
  sep_step -- rowP := keysP + M * k
  sep_step -- i := 0
  -- Loop 1: copy `bdOut[0..bdLen-1]` into `row[0..bdLen-1]`.
  sep_while (fun (q : ℕ × List ℕ × ℕ) =>
    (⟨[bdOutP, I.bdList.length, I.vLen, aPtr, I.A.length, I.k, I.nV,
       keysP, pVertsP, pOffP, pEdgesP, I.M, I.pPos, keysP + lo, q.1, q.2.2, 0, 0, 0, 0, 0],
      CopyPrefInv I.bdList q.2.1 I.k q.1,
      35 * (I.bdList.length - q.1) + 60 * I.k * I.k + 115 * I.k + 45 * I.A.length + 115,
      [Assn.list bdOutP I.bdList, Assn.list (keysP + lo) q.2.1,
       seFrame (Assn.list aPtr I.A * Assn.list keysP (I.keys.take lo) * Assn.list (keysP + (lo + I.k)) (I.keys.drop (lo + I.k)) *
         Assn.list pVertsP I.pVerts * Assn.list pOffP I.pOff *
         Assn.list pEdgesP (I.pEdges.take I.pPos) * Assn.list (pEdgesP + I.pPos) dst0 *
         Assn.list (pEdgesP + (I.pPos + I.A.length)) (I.pEdges.drop (I.pPos + I.A.length)))]⟩ : SInv))
    (fun q => I.bdList.length - q.1)
    from (0, row0, 0)
    with ⟨i, rowC, vO⟩
  · have hi_lt : i < I.bdList.length := hcond
    have hlen_r := hinv.hlen
    have hi_r : i < rowC.length := by wr_omega
    sep_step; subst hv; sep_step; sep_step
    refine ⟨by wr_omega, by rw [List.length_set, hlen_r], ?_⟩
    rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hi_r),
      List.take_set_of_le (le_refl i), hinv.hpref, List.getElem_set_self,
      List.take_succ_eq_append_getElem hi_lt]
  · have hi_eq : i = I.bdList.length := by have := hinv.hi; wr_omega
    subst hi_eq
    have hlen_r := hinv.hlen
    have hpref_r : rowC.take I.bdList.length = I.bdList := by
      have := hinv.hpref; rwa [List.take_length] at this
    -- Sort `rowC.take I.bdList.length`.
    have hrow_sp : Assn.list (keysP + lo) rowC =
        Assn.list (keysP + lo) (rowC.take I.bdList.length) *
        Assn.list (keysP + lo + I.bdList.length) (rowC.drop I.bdList.length) := by
      conv_lhs => rw [← List.take_append_drop I.bdList.length rowC]
      rw [Assn.list_append, List.length_take, Nat.min_eq_left (by wr_omega)]
    sep_apply hrow_sp
    have htk_len : (rowC.take I.bdList.length).length = I.bdList.length := by
      rw [List.length_take, Nat.min_eq_left (by wr_omega)]
    have hrowP_tk : keysP + lo + (rowC.take I.bdList.length).length < 2 ^ w := by rw [htk_len]; wr_omega
    have h60 : 60 * (rowC.take I.bdList.length).length * (rowC.take I.bdList.length).length ≤
        60 * I.k * I.k := by
      rw [htk_len]; exact Nat.mul_le_mul (Nat.mul_le_mul_left 60 hbdLe) hbdLe
    sep_step from (rowC.take I.bdList.length)
    have hys_len : ys.length = (rowC.take I.bdList.length).length := by assumption
    have hys_perm : ys.Perm (rowC.take I.bdList.length) := by assumption
    have hys_sort : ∀ p q, p < q → q < ys.length → ys.getD p 0 ≤ ys.getD q 0 := by assumption
    have hys_eq : ys = I.bdList.toFinset.sort (· ≤ ·) := by
      have hys_perm' : ys.Perm I.bdList := hpref_r ▸ hys_perm
      apply sorted_nodup_eq_finset_sort
      · exact hys_perm'.nodup_iff.mpr hbdNd
      · ext x; simp only [List.mem_toFinset, hys_perm'.mem_iff]
      · exact hys_sort
    have hreasm : Assn.list (keysP + lo) ys * Assn.list (keysP + lo + I.bdList.length) (rowC.drop I.bdList.length) =
        Assn.list (keysP + lo) (ys ++ rowC.drop I.bdList.length) := by
      rw [Assn.list_append, hys_len, htk_len]
    sep_apply hreasm
    sep_step -- i := bdLen
    -- Loop 2: pad `row[bdLen .. k - 1]` with `nV`.
    sep_while (fun (q : ℕ × List ℕ) =>
      (⟨[bdOutP, I.bdList.length, I.vLen, aPtr, I.A.length, I.k, I.nV,
         keysP, pVertsP, pOffP, pEdgesP, I.M, I.pPos, keysP + lo, q.1, vO, 0, 0, 0, 0, 0],
        PadKeyInv ys q.2 I.k I.nV q.1,
        25 * (I.k - q.1) + 45 * I.A.length + 55,
        [Assn.list bdOutP I.bdList, Assn.list (keysP + lo) q.2,
         seFrame (Assn.list aPtr I.A * Assn.list keysP (I.keys.take lo) * Assn.list (keysP + (lo + I.k)) (I.keys.drop (lo + I.k)) *
           Assn.list pVertsP I.pVerts * Assn.list pOffP I.pOff *
           Assn.list pEdgesP (I.pEdges.take I.pPos) * Assn.list (pEdgesP + I.pPos) dst0 *
           Assn.list (pEdgesP + (I.pPos + I.A.length)) (I.pEdges.drop (I.pPos + I.A.length)))]⟩ : SInv))
      (fun q => I.k - q.1)
      from (I.bdList.length, ys ++ rowC.drop I.bdList.length)
      with ⟨c, rowP2⟩
    · have hc_lt : c < I.k := hcond_1
      have hlen_p2 := hinv_1.hlen
      have hc_r : c < rowP2.length := by wr_omega
      sep_step; sep_step
      refine ⟨by have := hinv_1.hlo; wr_omega, by wr_omega, by rw [List.length_set, hlen_p2], ?_⟩
      rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hc_r),
        List.take_set_of_le (le_refl c), hinv_1.hpref, List.getElem_set_self,
        show c + 1 - ys.length = (c - ys.length) + 1 by have := hinv_1.hlo; wr_omega,
        List.replicate_succ', List.append_assoc]
    · have hc_eq : c = I.k := by have := hinv_1.hhi; wr_omega
      subst hc_eq
      have hrow_final : rowP2 = canonicalKey I.bdList.toFinset I.k I.nV := by
        have h1 := hinv_1.hpref
        rw [show rowP2.take I.k = rowP2 by rw [← hinv_1.hlen, List.take_length]] at h1
        have hcard : I.bdList.toFinset.card = ys.length := by
          rw [List.toFinset_card_of_nodup hbdNd, hys_len, htk_len]
        rw [h1, ← hcard, hys_eq]; rfl
      sep_apply hpack1.symm
      -- Reassemble `keys'`.
      wr_set keys' := I.keys.take lo ++ rowP2 ++ I.keys.drop (lo + I.k)
      have hkeys_reasm :
          Assn.list keysP (I.keys.take lo) * Assn.list (keysP + lo) rowP2 *
          Assn.list (keysP + (lo + I.k)) (I.keys.drop (lo + I.k)) =
          Assn.list keysP keys' := by
        have htk1 : (I.keys.take lo).length = lo := by rw [List.length_take]; wr_omega
        rw [show keys' = I.keys.take lo ++ (rowP2 ++ I.keys.drop (lo + I.k)) by simp [keys'],
          Assn.list_append, Assn.list_append, htk1, hinv_1.hlen, Nat.add_assoc]
        ac_rfl
      sep_apply hkeys_reasm
      sep_step -- mem[pVertsP + M] := vLen
      sep_step -- dstP := pEdgesP + pPos
      sep_step -- i := 0
      -- Pack unused atoms for Loop 3 (`pEdges` copy).
      have hpack3 :
          Assn.list bdOutP I.bdList * Assn.list keysP keys' *
          Assn.list pVertsP (I.pVerts.set I.M I.vLen) * Assn.list pOffP I.pOff *
          Assn.list pEdgesP (I.pEdges.take I.pPos) *
          Assn.list (pEdgesP + (I.pPos + I.A.length)) (I.pEdges.drop (I.pPos + I.A.length)) =
          seFrame (Assn.list bdOutP I.bdList * Assn.list keysP keys' *
            Assn.list pVertsP (I.pVerts.set I.M I.vLen) * Assn.list pOffP I.pOff *
            Assn.list pEdgesP (I.pEdges.take I.pPos) *
            Assn.list (pEdgesP + (I.pPos + I.A.length)) (I.pEdges.drop (I.pPos + I.A.length))) := rfl
      sep_apply hpack3
      have hdstP_bd : pEdgesP + I.pPos + dst0.length < 2 ^ w := by rw [hdst0_len]; wr_omega
      -- Loop 3: copy `A[0..aLen-1]` into `pEdges[pPos .. pPos + aLen - 1]`.
      sep_while (fun (q : ℕ × List ℕ × ℕ) =>
        (⟨[bdOutP, I.bdList.length, I.vLen, aPtr, I.A.length, I.k, I.nV,
           keysP, pVertsP, pOffP, pEdgesP, I.M, I.pPos, keysP + lo, q.1, vO, 0,
           pEdgesP + I.pPos, q.2.2, 0, 0],
          CopyPrefInv I.A q.2.1 I.A.length q.1,
          35 * (I.A.length - q.1) + 30,
          [Assn.list aPtr I.A, Assn.list (pEdgesP + I.pPos) q.2.1,
           seFrame (Assn.list bdOutP I.bdList * Assn.list keysP keys' *
             Assn.list pVertsP (I.pVerts.set I.M I.vLen) * Assn.list pOffP I.pOff *
             Assn.list pEdgesP (I.pEdges.take I.pPos) *
             Assn.list (pEdgesP + (I.pPos + I.A.length)) (I.pEdges.drop (I.pPos + I.A.length)))]⟩ : SInv))
        (fun q => I.A.length - q.1)
        from (0, dst0, 0)
        with ⟨j, dstC, eO⟩
      · have hj_lt : j < I.A.length := hcond_2
        have hlen_d := hinv_2.hlen
        have hj_d : j < dstC.length := by wr_omega
        sep_step; subst he; sep_step; sep_step
        refine ⟨by wr_omega, by rw [List.length_set, hlen_d], ?_⟩
        rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hj_d),
          List.take_set_of_le (le_refl j), hinv_2.hpref, List.getElem_set_self,
          List.take_succ_eq_append_getElem hj_lt]
      · have hj_eq : j = I.A.length := by have := hinv_2.hi; wr_omega
        subst hj_eq
        have hdst_eq : dstC = I.A := by
          have h1 := hinv_2.hpref
          rw [show dstC.take I.A.length = dstC by rw [← hinv_2.hlen, List.take_length],
            List.take_length] at h1
          exact h1
        sep_apply hpack3.symm
        wr_set pEdges' := I.pEdges.take I.pPos ++ dstC ++ I.pEdges.drop (I.pPos + I.A.length)
        have hpe_reasm :
            Assn.list pEdgesP (I.pEdges.take I.pPos) * Assn.list (pEdgesP + I.pPos) dstC *
            Assn.list (pEdgesP + (I.pPos + I.A.length)) (I.pEdges.drop (I.pPos + I.A.length)) =
            Assn.list pEdgesP pEdges' := by
          have htk1 : (I.pEdges.take I.pPos).length = I.pPos := by rw [List.length_take]; wr_omega
          rw [show pEdges' = I.pEdges.take I.pPos ++ (dstC ++ I.pEdges.drop (I.pPos + I.A.length)) by simp [pEdges'],
            Assn.list_append, Assn.list_append, htk1, hinv_2.hlen, Nat.add_assoc]
          ac_rfl
        sep_apply hpe_reasm
        sep_step; sep_step; sep_step
        have hPost : WritePrechipPost I (I.pPos + I.A.length) keys' (I.pVerts.set I.M I.vLen)
            (I.pOff.set (I.M + 1) (I.pPos + I.A.length)) pEdges' := by
          refine ⟨rfl, ?_, by simp, by simp, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
          · simp only [keys', List.length_append, List.length_take, List.length_drop, hinv_1.hlen]
            wr_omega
          · simp only [pEdges', List.length_append, List.length_take, List.length_drop, hinv_2.hlen]
            wr_omega
          · rw [← hrow_final]
            exact keyVecAt_of_replace_slice rfl hinv_1.hlen hMkeys
          · intro j hj
            exact keyVecAt_of_replace_slice_ne rfl hinv_1.hlen hMkeys hj
          · simp only [pEdges', List.append_assoc]
            rw [List.take_append_of_le_length (by rw [List.length_take]; wr_omega),
              List.take_take, Nat.min_self]
          · simp only [pEdges', List.append_assoc]
            have htk1 : (I.pEdges.take I.pPos).length = I.pPos := by rw [List.length_take]; wr_omega
            rw [List.drop_append, htk1, Nat.sub_self, List.drop_of_length_le (by wr_omega),
              List.nil_append, List.drop_zero,
              List.take_append_of_le_length (by rw [hinv_2.hlen]),
              List.take_of_length_le (le_of_eq hinv_2.hlen), hdst_eq]
        sep_run
      · exact ⟨Nat.zero_le _, hdst0_len, by simp⟩
    · have h60z : (↑(60 * (rowC.take I.bdList.length).length * (rowC.take I.bdList.length).length) : ℤ) ≤
          60 * ↑I.k * ↑I.k := by exact_mod_cast h60
      wr_omega
    · refine ⟨by wr_omega, hbdLe,
        by rw [List.length_append, hys_len, htk_len, List.length_drop, hlen_r]; wr_omega, ?_⟩
      rw [show I.bdList.length - ys.length = 0 by wr_omega, List.replicate_zero, List.append_nil,
        List.take_append_of_le_length (by wr_omega), List.take_of_length_le (by wr_omega)]
  · exact ⟨Nat.zero_le _, hrow0_len, by simp⟩

/-! ## Procedure 3: `tubrSmallFilter` -/

/-- Scan `lcEnc As` in `outP[0 .. pos - 1]`, filtering for `(h, k)`-prechips via
`tubrAllLtSize` and `tubrCheckIntConn`, and appending each accepted prechip to the table
`(keys, pVerts, pOff, pEdges)` whose `[M, pPos]` counter pair lives at `mPosP`. -/
wram_def tubrSmallFilter (allLtP checkICP writeP : ℕ)
    (hgDescP, eSizeP, outP, pos, vOutP, bdOutP, hdrP, qBufP, k, nV,
     keysP, pVertsP, pOffP, pEdgesP, mPosP) {
  M := mem[mPosP]
  pPos := mem[mPosP + 1]
  km1 := k - 1
  idx := 0
  while idx < pos {
    aLen := mem[outP + idx]
    aPtr := outP + idx + 1
    ok := allLtP(eSizeP, aPtr, aLen, km1)
    if ok == 1 {
      ic := checkICP(hgDescP, aPtr, aLen, vOutP, bdOutP, hdrP, qBufP)
      if ic == 1 {
        vLen := mem[hdrP]
        bdLen := mem[hdrP + 1]
        pPos := writeP(bdOutP, bdLen, vLen, aPtr, aLen, k, nV, keysP, pVertsP, pOffP, pEdgesP, M, pPos)
        M := M + 1
      }
    }
    idx := idx + 1 + aLen
  }
  mem[mPosP] := M
  mem[mPosP + 1] := pPos
  return 0
}

/-- Per-candidate cost bound of `tubrSmallFilter`. -/
def tubrFilterStepCost (k r T : ℕ) : ℕ :=
  60 * k * k + 150 * k + 700 * (r + 1) * T + 1500

/-- Input bundle for `tubrSmallFilterSpec`. -/
structure SmallFilterIn where
  L : HGLayout
  S : HGState
  As : List (List ℕ)
  orest : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  qBuf : List ℕ
  e0 : ℕ
  h : ℕ
  k : ℕ
  r : ℕ
  T : ℕ
  nV : ℕ
  keys : List ℕ
  pVerts : List ℕ
  pOff : List ℕ
  pEdges : List ℕ
  M : ℕ
  pPos : ℕ

/-- Preconditions for `tubrSmallFilterSpec`. -/
structure SmallFilterIn.Ok (w : ℕ) (I : SmallFilterIn) : Prop where
  hV : I.S.Valid
  hnorm : I.S.toHGraph.IsNormal
  hk : 2 ≤ I.k
  hrk : I.S.toHGraph.rank ≤ I.r
  hVcap : I.S.capV ≤ I.nV
  hsnd : ∀ A ∈ I.As, LcSound I.S.toHGraph I.h (I.k - 1) I.T [I.e0] [] A
  hvOL : I.r * I.T ≤ I.vOut.length
  hbdOL : I.r * I.T ≤ I.bdOut.length
  hqBL : I.T ≤ I.qBuf.length
  hTbl : PrechipTableInv I.S.toHGraph I.h I.k I.nV I.keys I.pVerts I.pOff I.pEdges I.M I.pPos
  hcapM_keys : (I.M + I.As.length) * I.k ≤ I.keys.length
  hcapM_pv : I.M + I.As.length ≤ I.pVerts.length
  hcapM_poff : I.M + I.As.length + 1 ≤ I.pOff.length
  hcapP : I.pPos + I.As.length * I.T ≤ I.pEdges.length
  hTW : I.T + 1 < 2 ^ w
  hrTW : I.r * I.T + 1 < 2 ^ w
  hkW : I.k < 2 ^ w
  hnVW : I.nV < 2 ^ w
  hM1W : I.M + I.As.length + 1 < 2 ^ w
  hpPosW : I.pPos + I.As.length * I.T < 2 ^ w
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

/-- Postcondition of `tubrSmallFilterSpec`. -/
structure SmallFilterPost (I : SmallFilterIn) (M' pPos' : ℕ)
    (vOut' bdOut' qBuf' keys' pVerts' pOff' pEdges' : List ℕ) : Prop where
  le_M : I.M ≤ M'
  M_le : M' ≤ I.M + I.As.length
  le_pPos : I.pPos ≤ pPos'
  pPos_le : pPos' ≤ I.pPos + I.As.length * I.T
  len_vOut : vOut'.length = I.vOut.length
  len_bdOut : bdOut'.length = I.bdOut.length
  len_qBuf : qBuf'.length = I.qBuf.length
  len_keys : keys'.length = I.keys.length
  len_pv : pVerts'.length = I.pVerts.length
  len_poff : pOff'.length = I.pOff.length
  len_pe : pEdges'.length = I.pEdges.length
  hTbl : PrechipTableInv I.S.toHGraph I.h I.k I.nV keys' pVerts' pOff' pEdges' M' pPos'
  keep_old : ∀ j < I.M, prechipSlice pEdges' pOff' j = prechipSlice I.pEdges I.pOff j
  cover_new : ∀ A ∈ I.As, I.S.toHGraph.IsPreChip I.h I.k A.toFinset →
    ∃ j, I.M ≤ j ∧ j < M' ∧ (prechipSlice pEdges' pOff' j).toFinset = A.toFinset

/-- Specification of `tubrSmallFilter`. -/
def tubrSmallFilterSpec (w : ℕ) : Spec SmallFilterIn where
  pre := fun I args => ⨆ (outP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (qBufP : ℕ)
      (keysP : ℕ) (pVertsP : ℕ) (pOffP : ℕ) (pEdgesP : ℕ) (mPosP : ℕ) (a0 : ℕ) (a1 : ℕ),
    ⌜args = [I.L.descP, I.L.eSizeP, outP, (lcEnc I.As).length, vOutP, bdOutP, hdrP, qBufP,
        I.k, I.nV, keysP, pVertsP, pOffP, pEdgesP, mPosP] ∧
      I.Ok w ∧
      outP + (lcEnc I.As ++ I.orest).length < 2 ^ w ∧
      vOutP + I.vOut.length < 2 ^ w ∧ bdOutP + I.bdOut.length < 2 ^ w ∧
      hdrP + 2 < 2 ^ w ∧ qBufP + I.qBuf.length < 2 ^ w ∧
      keysP + I.keys.length < 2 ^ w ∧ pVertsP + I.pVerts.length < 2 ^ w ∧
      pOffP + I.pOff.length < 2 ^ w ∧ pEdgesP + I.pEdges.length < 2 ^ w ∧
      mPosP + 2 < 2 ^ w⌝ *
    hgAssn I.L I.S * Assn.list outP (lcEnc I.As ++ I.orest) *
    Assn.list vOutP I.vOut * Assn.list bdOutP I.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list qBufP I.qBuf *
    Assn.list keysP I.keys * Assn.list pVertsP I.pVerts *
    Assn.list pOffP I.pOff * Assn.list pEdgesP I.pEdges *
    (mPosP ↦ I.M) * (mPosP + 1 ↦ I.pPos)
  post := fun I args r => ⨆ (outP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (qBufP : ℕ)
      (keysP : ℕ) (pVertsP : ℕ) (pOffP : ℕ) (pEdgesP : ℕ) (mPosP : ℕ)
      (a0' : ℕ) (a1' : ℕ) (M' : ℕ) (pPos' : ℕ)
      (vOut' : List ℕ) (bdOut' : List ℕ) (qBuf' : List ℕ)
      (keys' : List ℕ) (pVerts' : List ℕ) (pOff' : List ℕ) (pEdges' : List ℕ),
    ⌜args = [I.L.descP, I.L.eSizeP, outP, (lcEnc I.As).length, vOutP, bdOutP, hdrP, qBufP,
        I.k, I.nV, keysP, pVertsP, pOffP, pEdgesP, mPosP] ∧
      r = 0 ∧
      SmallFilterPost I M' pPos' vOut' bdOut' qBuf' keys' pVerts' pOff' pEdges'⌝ *
    hgAssn I.L I.S * Assn.list outP (lcEnc I.As ++ I.orest) *
    Assn.list vOutP vOut' * Assn.list bdOutP bdOut' * (hdrP ↦ a0') * (hdrP + 1 ↦ a1') *
    Assn.list qBufP qBuf' *
    Assn.list keysP keys' * Assn.list pVertsP pVerts' *
    Assn.list pOffP pOff' * Assn.list pEdgesP pEdges' *
    (mPosP ↦ M') * (mPosP + 1 ↦ pPos')

private structure SmallFilterLoopInv (I : SmallFilterIn) (done rem : List (List ℕ))
    (idx M pPos : ℕ) (vOut bdOut qBuf keys pVerts pOff pEdges : List ℕ) : Prop where
  hsplit : done ++ rem = I.As
  hidx : idx = (lcEnc done).length
  le_M : I.M ≤ M
  M_le : M ≤ I.M + done.length
  le_pPos : I.pPos ≤ pPos
  pPos_le : pPos ≤ I.pPos + done.length * I.T
  len_vOut : vOut.length = I.vOut.length
  len_bdOut : bdOut.length = I.bdOut.length
  len_qBuf : qBuf.length = I.qBuf.length
  len_keys : keys.length = I.keys.length
  len_pv : pVerts.length = I.pVerts.length
  len_poff : pOff.length = I.pOff.length
  len_pe : pEdges.length = I.pEdges.length
  hTbl : PrechipTableInv I.S.toHGraph I.h I.k I.nV keys pVerts pOff pEdges M pPos
  keep_old : ∀ j < I.M, prechipSlice pEdges pOff j = prechipSlice I.pEdges I.pOff j
  cover_done : ∀ A ∈ done, I.S.toHGraph.IsPreChip I.h I.k A.toFinset →
    ∃ j, I.M ≤ j ∧ j < M ∧ (prechipSlice pEdges pOff j).toFinset = A.toFinset

/-- Helper: appending a prechip preserves `PrechipTableInv`. -/
private lemma prechipTableInv_append {G : HGraph ℕ ℕ} {h k nV M pPos : ℕ}
    {keys pVerts pOff pEdges keys' pVerts' pOff' pEdges' A bdList : List ℕ}
    (hTbl : PrechipTableInv G h k nV keys pVerts pOff pEdges M pPos)
    (hA_nd : A.Nodup) (hA_pre : G.IsPreChip h k A.toFinset)
    (hbd_set : bdList.toFinset = G.bd A.toFinset)
    (hW : WritePrechipPost ⟨bdList, A, (G.edgeVerts A.toFinset).card, k, nV, keys, pVerts, pOff, pEdges, M, pPos⟩
      (pPos + A.length) keys' pVerts' pOff' pEdges')
    (hM1_keys : (M + 1) * k ≤ keys.length)
    (hM1_pv : M + 1 ≤ pVerts.length)
    (hM1_poff : M + 2 ≤ pOff.length)
    (hpPos1 : pPos + A.length ≤ pEdges.length) :
    PrechipTableInv G h k nV keys' pVerts' pOff' pEdges' (M + 1) (pPos + A.length) ∧
    (∀ j < M, prechipSlice pEdges' pOff' j = prechipSlice pEdges pOff j) ∧
    prechipSlice pEdges' pOff' M = A := by
  have hpoff_pref : pOff'.take (M + 1) = pOff.take (M + 1) := by
    rw [hW.poff_eq, List.take_set_of_le (le_refl (M + 1))]
  have hkeep : ∀ j < M, prechipSlice pEdges' pOff' j = prechipSlice pEdges pOff j := fun j hj =>
    prechipSlice_eq_of_prefix hj (hTbl.hpoff_mono j hj) (hTbl.hpoff_le (j + 1) (by wr_omega))
      hW.pe_pref hpoff_pref
  have hpoff_lt : ∀ j ≤ M, pOff'.getD j 0 = pOff.getD j 0 := fun j hj => by
    have heq : pOff' = pOff.set (M + 1) (pPos + A.length) := hW.poff_eq
    rw [heq, hg_getD_set_ne (by wr_omega)]
  have hpoff_M1 : pOff'.getD (M + 1) 0 = pPos + A.length := by
    have heq : pOff' = pOff.set (M + 1) (pPos + A.length) := hW.poff_eq
    rw [heq, hg_getD_set_self (by wr_omega)]
  have hslice_M : prechipSlice pEdges' pOff' M = A := by
    unfold prechipSlice
    rw [hpoff_lt M (le_refl M), hTbl.hpoff_M, hpoff_M1, show pPos + A.length - pPos = A.length by wr_omega]
    exact hW.pe_new
  refine ⟨⟨by rw [hW.len_keys]; exact hM1_keys, by rw [hW.len_pv]; exact hM1_pv,
    by rw [hW.len_poff]; exact hM1_poff, by rw [hW.len_pe]; exact hpPos1,
    by rw [hpoff_lt 0 (Nat.zero_le M), hTbl.hpoff_0], hpoff_M1, ?_, ?_, ?_⟩, hkeep, hslice_M⟩
  · intro j hj
    by_cases hjm : j < M
    · rw [hpoff_lt j (by wr_omega), hpoff_lt (j + 1) (by wr_omega)]; exact hTbl.hpoff_mono j hjm
    · have hjeq : j = M := by wr_omega
      subst hjeq
      rw [hpoff_lt j (le_refl j), hTbl.hpoff_M, hpoff_M1]; wr_omega
  · intro j hj
    by_cases hjm : j ≤ M
    · rw [hpoff_lt j hjm]; exact le_trans (hTbl.hpoff_le j hjm) (Nat.le_add_right _ _)
    · have hjeq : j = M + 1 := by wr_omega
      subst hjeq; rw [hpoff_M1]
  · intro j hj
    have hpv_eq : pVerts' = pVerts.set M (G.edgeVerts A.toFinset).card := hW.pv_eq
    by_cases hjm : j < M
    · dsimp only
      rw [hkeep j hjm, hpv_eq, hg_getD_set_ne (by wr_omega), hW.key_old j (show j ≠ _ from by dsimp; wr_omega)]
      exact hTbl.hpre j hjm
    · have hjeq : j = M := by wr_omega
      subst hjeq
      dsimp only
      rw [hslice_M, hpv_eq, hg_getD_set_self (by wr_omega), hW.key_new, hbd_set]
      exact ⟨hA_nd, hA_pre, rfl, rfl⟩

/-- Helper: sum of values bounded by `r` over a list `A` is at most `A.length * r`. -/
private lemma list_map_sum_le_mul {f : ℕ → ℕ} {A : List ℕ} {r : ℕ}
    (h : ∀ e ∈ A, f e ≤ r) : (A.map f).sum ≤ A.length * r := by
  induction A with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [Nat.add_mul, Nat.one_mul]; wr_omega

/-- Arithmetic helper bounding one iteration's cost in `tubrSmallFilter`. -/
private lemma tubrFilterStepCost_arith {k r T aLen sumInc : ℕ}
    (haLen : aLen ≤ T) (hsum : sumInc ≤ r * T) :
    45 * aLen + 30 + (580 * (sumInc + aLen + 1) + 550) +
      (60 * k * k + 150 * k + 45 * aLen + 140) + 180 ≤
    tubrFilterStepCost k r T := by
  unfold tubrFilterStepCost
  have h1 : 580 * (sumInc + aLen + 1) + 90 * aLen ≤ 700 * (r + 1) * T + 580 := by
    have hmul : (r + 1) * T = r * T + T := by rw [Nat.add_mul, Nat.one_mul]
    have hmul2 : 700 * (r + 1) * T = 700 * (r * T) + 700 * T := by
      rw [Nat.mul_assoc, hmul, Nat.mul_add]
    wr_omega
  wr_omega

set_option maxHeartbeats 800000 in
theorem tubrSmallFilter_meets {w : ℕ} {p : Program} {f allLtP checkICP writeP : ℕ}
    (hp : p.procs[f]? = some (tubrSmallFilter allLtP checkICP writeP))
    (hAllLt : Meets w p allLtP ((tubrAllLtSizeSpec w).withCost fun x _ => 45 * x.2.1.length + 30))
    (hIC : Meets w p checkICP ((tubrCheckIntConnSpec w).withCost fun I _ =>
      580 * edgeSetWork I.S.toHGraph I.A + 550))
    (hWr : Meets w p writeP ((tubrWritePrechipSpec w).withCost fun I _ =>
      60 * I.k * I.k + 150 * I.k + 45 * I.A.length + 140)) :
    Meets w p f ((tubrSmallFilterSpec w).withCost fun I _ =>
      tubrFilterStepCost I.k I.r I.T * I.As.length + 80) := by
  sep_enter I with hOk houtP hvOutP hbdOutP hhdrP hqBP hkeysP hpvP hpoffP hpeP hmPosP
  have hV := hOk.hV; have hnorm := hOk.hnorm; have hk := hOk.hk; have hrk := hOk.hrk
  have hVcap := hOk.hVcap; have hsnd := hOk.hsnd
  have hvOL := hOk.hvOL; have hbdOL := hOk.hbdOL; have hqBL := hOk.hqBL
  have hTW := hOk.hTW; have hrTW := hOk.hrTW; have hkW := hOk.hkW; have hnVW := hOk.hnVW
  have hM1W := hOk.hM1W; have hpPosW := hOk.hpPosW; have h2W := hOk.h2W
  have hdescP := hOk.hdescP; have hvDegP := hOk.hvDegP; have hvIHP := hOk.hvIHP
  have hvMP := hOk.hvMP; have heIHP := hOk.heIHP; have heMP := hOk.heMP; have heSP := hOk.heSP
  have hincVP := hOk.hincVP; have hincEP := hOk.hincEP; have hviNP := hOk.hviNP; have heiNP := hOk.heiNP
  have heSize_len : I.S.eSize.length = I.S.capE := hV.len_eSize
  have h1W : 1 < 2 ^ w := by wr_omega
  sep_step; sep_step; sep_step; subst hkm1; sep_step
  -- Pack `mPosP` cell pair during the `while` loop.
  have hmpack : (mPosP ↦ I.M) * (mPosP + 1 ↦ I.pPos) = seFrame ((mPosP ↦ I.M) * (mPosP + 1 ↦ I.pPos)) := rfl
  sep_apply hmpack
  sep_while (fun (q : List (List ℕ) × List (List ℕ) × ℕ × ℕ × ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[I.L.descP, I.L.eSizeP, outP, (lcEnc I.As).length, vOutP, bdOutP, hdrP, qBufP,
       I.k, I.nV, keysP, pVertsP, pOffP, pEdgesP, mPosP,
       q.2.2.2.1, q.2.2.2.2.1, I.k - 1, q.2.2.1,
       q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2],
      SmallFilterLoopInv I q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1
        q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.1
        q.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2.2.1
        q.2.2.2.2.2.2.2.2.2.2.2.1,
      tubrFilterStepCost I.k I.r I.T * q.2.1.length + 45,
      [hgAssn I.L I.S, Assn.list outP (lcEnc I.As ++ I.orest),
       Assn.list vOutP q.2.2.2.2.2.1, Assn.list bdOutP q.2.2.2.2.2.2.1,
       (hdrP ↦ q.2.2.2.2.2.2.2.2.2.2.2.2.1), (hdrP + 1 ↦ q.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
       Assn.list qBufP q.2.2.2.2.2.2.2.1,
       Assn.list keysP q.2.2.2.2.2.2.2.2.1, Assn.list pVertsP q.2.2.2.2.2.2.2.2.2.1,
       Assn.list pOffP q.2.2.2.2.2.2.2.2.2.2.1, Assn.list pEdgesP q.2.2.2.2.2.2.2.2.2.2.2.1,
       seFrame ((mPosP ↦ I.M) * (mPosP + 1 ↦ I.pPos))]⟩ : SInv))
    (fun q => q.2.1.length)
    from ([], I.As, 0, I.M, I.pPos, I.vOut, I.bdOut, I.qBuf, I.keys, I.pVerts, I.pOff, I.pEdges,
      a0, a1, 0, 0, 0, 0, 0, 0)
    with ⟨done, rem, idx, MC, pPosC, vOutC, bdOutC, qBufC, keysC, pVertsC, pOffC, pEdgesC,
      h0C, h1C, aLenO, aPtrO, okO, icO, vLenO, bdLenO⟩
  · -- Body: `idx < (lcEnc I.As).length`, so `rem = A :: rem'`.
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
    have hA_pos : 1 ≤ A.length := by
      have he0_mem : I.e0 ∈ A := List.mem_toFinset.mp (hA_e0 (by simp))
      exact List.length_pos_of_mem he0_mem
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
      rw [h1, List.getElem_append_right (le_refl _)]
      simp
    sep_step -- aLen := mem[outP + idx]
    rw [hget_aLen] at haLen; subst haLen
    sep_step -- aPtr := outP + idx + 1
    -- Split `outP` list around `A` at `[idx + 1, idx + 1 + A.length)`.
    have hout_sp :
        Assn.list outP (lcEnc I.As ++ I.orest) =
        Assn.list outP (lcEnc done ++ [A.length]) *
        Assn.list (outP + idx + 1) A *
        Assn.list (outP + idx + 1 + A.length) (lcEnc rem' ++ I.orest) := by
      rw [henc_split, show lcEnc done ++ (A.length :: A) ++ (lcEnc rem' ++ I.orest) =
        (lcEnc done ++ [A.length]) ++ (A ++ (lcEnc rem' ++ I.orest)) by simp [List.append_assoc]]
      rw [Assn.list_append (l₁ := lcEnc done ++ [A.length]), Assn.list_append (l₁ := A),
        List.length_append, List.length_singleton, ← hidx_eq]
      simp only [Nat.add_assoc]
      ac_rfl
    sep_apply hout_sp
    have hA_lt_eSize : ∀ e ∈ A, e < I.S.eSize.length := fun e he => by
      rw [heSize_len]
      have heG := hA_sub (List.mem_toFinset.mpr he)
      exact lt_of_lt_of_le (hV.mem_edges_iff.mp heG).1 hV.edgeNext_le
    have haPtr_bd : outP + idx + 1 + A.length < 2 ^ w := by
      have hlen_tot : idx + 1 + A.length ≤ (lcEnc I.As ++ I.orest).length := by
        rw [henc_split, hidx_eq]; simp; wr_omega
      wr_omega
    have heSP' : I.L.eSizeP + I.S.eSize.length < 2 ^ w := by rw [heSize_len]; exact heSP
    -- Expose `eSize` from `hgAssn` for `allLtP`.
    sep_apply (hgAssn_split_eSize I.L I.S)
    sep_step from (I.S.eSize, A, I.k - 1)
    have hok_or : ok = 0 ∨ ok = 1 := by assumption
    have hok_iff : ok = 1 ↔ ∀ e ∈ A, I.S.eSize.getD e 0 < I.k - 1 := by assumption
    sep_apply (hgAssn_split_eSize I.L I.S).symm
    -- Bound `edgeSetWork` for `A`.
    have hsum_le : (A.map fun e => (I.S.toHGraph.inc e).card).sum ≤ I.r * I.T := by
      have h1 : ∀ e ∈ A, (I.S.toHGraph.inc e).card ≤ I.r := fun e he =>
        card_inc_le_of_rank hrk (hA_sub (List.mem_toFinset.mpr he))
      exact (list_map_sum_le_mul h1).trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left I.r hA_leT)
    have hcost_step := tubrFilterStepCost_arith (k := I.k) hA_leT hsum_le
    have hstep_eSW : edgeSetWork I.S.toHGraph A =
        (A.map fun e => (I.S.toHGraph.inc e).card).sum + A.length + 1 := by
      unfold edgeSetWork
      have hsp : (A.map fun e => (I.S.toHGraph.inc e).card + 1).sum =
          (A.map fun e => (I.S.toHGraph.inc e).card).sum + A.length := by
        induction A with | nil => simp | cons x xs ih => simp; wr_omega
      rw [hsp]
    have hlen_done_lt : done.length + 1 ≤ I.As.length := by
      have := congrArg List.length hAs_eq; simp at this; wr_omega
    have hrem_mul : tubrFilterStepCost I.k I.r I.T * (A :: rem').length =
        tubrFilterStepCost I.k I.r I.T * rem'.length + tubrFilterStepCost I.k I.r I.T := by
      simp [Nat.mul_succ]
    have hidx_next : idx + 1 + A.length = (lcEnc (done ++ [A])).length := by
      rw [lcEnc_append, lcEnc_single, List.length_append, List.length_cons, hidx_eq]; wr_omega
    have hsplit_next : (done ++ [A]) ++ rem' = I.As := by
      rw [List.append_assoc]; exact hAs_eq
    have hM_le_done := hinv.M_le; have hpPos_le_done := hinv.pPos_le
    have hlen_vO := hinv.len_vOut; have hlen_bdO := hinv.len_bdOut; have hlen_qB := hinv.len_qBuf
    have hlen_k := hinv.len_keys; have hlen_pv := hinv.len_pv
    have hlen_po := hinv.len_poff; have hlen_pe := hinv.len_pe
    sep_step -- if ok == 1
    · -- `ok = 1`: all edges in `A` have size `< k - 1`; call `checkICP`.
      have hsz_A : ∀ x ∈ A, (I.S.toHGraph.inc x).card < I.k - 1 := fun x hx => by
        have hlt_sz := hok_iff.mp hcond_1 x hx
        have hxG := hA_sub (List.mem_toFinset.mpr hx)
        have hSLL := (hV.eSLL x (lt_of_lt_of_le (hV.mem_edges_iff.mp hxG).1 hV.edgeNext_le)).1
          (hV.mem_edges_iff.mp hxG).2
        have hcard_eq : (I.S.toHGraph.inc x).card = I.S.eSize.getD x 0 := by
          rw [← hSLL.2.1]
          have : I.S.toHGraph.inc x = ((I.S.eSlots x).map fun sl => I.S.incV.getD sl 0).toFinset := rfl
          rw [this, List.toFinset_card_of_nodup hSLL.2.2.1, List.length_map]
        wr_omega
      have hvOutP' : vOutP + vOutC.length < 2 ^ w := by rw [hlen_vO]; exact hvOutP
      have hbdOutP' : bdOutP + bdOutC.length < 2 ^ w := by rw [hlen_bdO]; exact hbdOutP
      have hqBP' : qBufP + qBufC.length < 2 ^ w := by rw [hlen_qB]; exact hqBP
      have hA_sub_list : ∀ e ∈ A, e ∈ I.S.toHGraph.edges := fun e he => hA_sub (List.mem_toFinset.mpr he)
      sep_step
      sep_step from (CheckIntConnIn.mk I.L I.S A vOutC bdOutC qBufC)
      have hICp : CheckIntConnPost (CheckIntConnIn.mk I.L I.S A vOutC bdOutC qBufC)
          ic vLen bdLen vOut' bdOut' qBuf' := by assumption
      sep_step -- if ic == 1
      · -- `ic = 1`: `A` is an `(h, k)`-prechip! Read `vLen`, `bdLen` and call `writeP`.
        have hA_ic : I.S.toHGraph.IsInternallyConnected A.toFinset := hICp.ret_iff.mp hcond_2
        have hA_pre : I.S.toHGraph.IsPreChip I.h I.k A.toFinset :=
          isPreChip_of_lcSound hnorm hk (hsnd A hA_in) hsz_A hA_ic
        sep_step; sep_step; sep_step; sep_step -- peel & vLen := mem[hdrP]; peel & bdLen := mem[hdrP + 1]
        have hbd_sp : Assn.list bdOutP bdOut' =
            Assn.list bdOutP (bdOut'.take bdLen) * Assn.list (bdOutP + bdLen) (bdOut'.drop bdLen) := by
          conv_lhs => rw [← List.take_append_drop bdLen bdOut']
          rw [Assn.list_append, List.length_take, Nat.min_eq_left (by have := hICp.bdLen_le; have := hICp.len_bdOut; wr_omega)]
        sep_apply hbd_sp
        have hbd_tk_len : (bdOut'.take bdLen).length = bdLen := by
          rw [List.length_take, Nat.min_eq_left (by have := hICp.bdLen_le; have := hICp.len_bdOut; wr_omega)]
        have hbd_le_k : bdLen ≤ I.k := by
          rw [hICp.bdLen_eq]; exact le_trans hA_lam (by wr_omega)
        have hM1_le : MC + 1 ≤ I.M + I.As.length := by wr_omega
        have hM1k_le : MC * I.k + I.k ≤ keysC.length := by
          rw [hlen_k]
          have h1 : MC * I.k + I.k = (MC + 1) * I.k := by rw [Nat.add_mul, Nat.one_mul]
          rw [h1]; exact (Nat.mul_le_mul_right I.k hM1_le).trans hOk.hcapM_keys
        have hpPos_new_le : pPosC + A.length ≤ I.pPos + (done.length + 1) * I.T := by
          rw [Nat.add_mul, Nat.one_mul]; wr_omega
        have hpPos_cap : pPosC + A.length ≤ pEdgesC.length := by
          rw [hlen_pe]
          exact hpPos_new_le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right I.T hlen_done_lt) I.pPos |>.trans hOk.hcapP)
        have hvLen_W : vLen < 2 ^ w := by
          have hv1 : vLen ≤ I.r * I.T := by
            rw [hICp.vLen_eq]
            have hle_sum : (I.S.toHGraph.edgeVerts A.toFinset).card ≤ (A.map fun e => (I.S.toHGraph.inc e).card).sum := by
              rw [← List.sum_toFinset _ hA_nd]
              exact (Finset.card_biUnion_le (s := A.toFinset) (t := I.S.toHGraph.inc))
            exact hle_sum.trans hsum_le
          wr_omega
        have hbdOutP_tk : bdOutP + (bdOut'.take bdLen).length < 2 ^ w := by
          rw [hbd_tk_len]; have : bdLen ≤ bdOutC.length := hICp.bdLen_le; wr_omega
        have hkeysP' : keysP + keysC.length < 2 ^ w := by rw [hlen_k]; exact hkeysP
        have hpvP' : pVertsP + pVertsC.length < 2 ^ w := by rw [hlen_pv]; exact hpvP
        have hpoffP' : pOffP + pOffC.length < 2 ^ w := by rw [hlen_po]; exact hpoffP
        have hpeP' : pEdgesP + pEdgesC.length < 2 ^ w := by rw [hlen_pe]; exact hpeP
        have hMC_pv : MC < pVertsC.length := by have := hOk.hcapM_pv; wr_omega
        have hMC_poff : MC + 1 < pOffC.length := by have := hOk.hcapM_poff; wr_omega
        have hpPos_W : pPosC + A.length < 2 ^ w := by
          have := Nat.mul_le_mul_right I.T hlen_done_lt; wr_omega
        have hbd_nd_tk := hICp.bd_nd
        sep_step
        sep_step from (WritePrechipIn.mk (bdOut'.take bdLen) A vLen I.k I.nV keysC pVertsC pOffC pEdgesC MC pPosC)
        have hWp : WritePrechipPost (WritePrechipIn.mk (bdOut'.take bdLen) A vLen I.k I.nV keysC pVertsC pOffC pEdgesC MC pPosC)
            pPos keys' pVerts' pOff' pEdges' := by assumption
        sep_apply hbd_sp.symm
        sep_apply hout_sp.symm
        sep_step; sep_step
        have hWp_eq : WritePrechipPost
            ⟨bdOut'.take bdLen, A, (I.S.toHGraph.edgeVerts A.toFinset).card, I.k, I.nV,
              keysC, pVertsC, pOffC, pEdgesC, MC, pPosC⟩
            (pPosC + A.length) keys' pVerts' pOff' pEdges' := by
          rw [← hICp.vLen_eq, ← hWp.ret_eq]; exact hWp
        obtain ⟨hTbl', hkeep', hslice_M⟩ := prechipTableInv_append hinv.hTbl hA_nd hA_pre hICp.bd_set hWp_eq
          (by rw [Nat.add_mul, Nat.one_mul]; exact hM1k_le) (by wr_omega) (by wr_omega) hpPos_cap
        sep_exists (done ++ [A], rem', idx + 1 + A.length, MC + 1, pPosC + A.length,
          vOut', bdOut', qBuf', keys', pVerts', pOff', pEdges',
          vLen, bdLen, A.length, outP + idx + 1, 1, 1, vLen, bdLen)
        · rw [hWp.ret_eq]
        · refine ⟨hsplit_next, hidx_next, by have := hinv.le_M; wr_omega,
            by simp only [List.length_append, List.length_singleton]; wr_omega,
            by have := hinv.le_pPos; wr_omega,
            by simp only [List.length_append, List.length_singleton]; exact hpPos_new_le,
            hICp.len_vOut.trans hlen_vO, hICp.len_bdOut.trans hlen_bdO, hICp.len_qBuf.trans hlen_qB,
            hWp.len_keys.trans hlen_k, hWp.len_pv.trans hlen_pv, hWp.len_poff.trans hlen_po,
            hWp.len_pe.trans hlen_pe, hTbl', ?_, ?_⟩
          · intro j hj
            rw [hkeep' j (lt_of_lt_of_le hj hinv.le_M)]
            exact hinv.keep_old j hj
          · intro B hB hBpre
            rw [List.mem_append, List.mem_singleton] at hB
            rcases hB with hBdone | rfl
            · obtain ⟨j, hj1, hj2, hjs⟩ := hinv.cover_done B hBdone hBpre
              exact ⟨j, hj1, by wr_omega, by rw [hkeep' j hj2]; exact hjs⟩
            · exact ⟨MC, hinv.le_M, Nat.lt_succ_self MC, by rw [hslice_M]⟩
      · -- `ic ≠ 1`: `A` is NOT internally connected, so `A` is NOT a prechip!
        have hA_notPre : ¬ I.S.toHGraph.IsPreChip I.h I.k A.toFinset := fun hpre =>
          hcond_2 (hICp.ret_iff.mpr hpre.2.2.2.1)
        sep_apply hout_sp.symm
        sep_step; sep_step
        sep_exists (done ++ [A], rem', idx + 1 + A.length, MC, pPosC,
          vOut', bdOut', qBuf', keysC, pVertsC, pOffC, pEdgesC,
          vLen, bdLen, A.length, outP + idx + 1, 1, ic, vLenO, bdLenO)
        refine ⟨hsplit_next, hidx_next, hinv.le_M,
          by simp only [List.length_append, List.length_singleton]; wr_omega,
          hinv.le_pPos,
          by simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]; wr_omega,
          hICp.len_vOut.trans hlen_vO, hICp.len_bdOut.trans hlen_bdO, hICp.len_qBuf.trans hlen_qB,
          hlen_k, hlen_pv, hlen_po, hlen_pe, hinv.hTbl, hinv.keep_old, ?_⟩
        intro B hB hBpre
        rw [List.mem_append, List.mem_singleton] at hB
        rcases hB with hBdone | rfl
        · exact hinv.cover_done B hBdone hBpre
        · exact (hA_notPre hBpre).elim
    · -- `ok ≠ 1`: some `e ∈ A` has `eSize[e] ≥ k - 1`, so `A` is NOT a prechip!
      have hA_notPre : ¬ I.S.toHGraph.IsPreChip I.h I.k A.toFinset := fun hpre => by
        apply hcond_1
        rw [hok_iff]
        intro x hx
        have hxG := hA_sub (List.mem_toFinset.mpr hx)
        have hSLL := (hV.eSLL x (lt_of_lt_of_le (hV.mem_edges_iff.mp hxG).1 hV.edgeNext_le)).1
          (hV.mem_edges_iff.mp hxG).2
        have hcard_eq : (I.S.toHGraph.inc x).card = I.S.eSize.getD x 0 := by
          rw [← hSLL.2.1]
          have : I.S.toHGraph.inc x = ((I.S.eSlots x).map fun sl => I.S.incV.getD sl 0).toFinset := rfl
          rw [this, List.toFinset_card_of_nodup hSLL.2.2.1, List.length_map]
        have hlam_x := hpre.2.2.2.2 x (List.mem_toFinset.mpr hx)
        rw [hnorm.lam_singleton hxG, hcard_eq] at hlam_x
        exact hlam_x
      sep_apply hout_sp.symm
      sep_step; sep_step
      sep_exists (done ++ [A], rem', idx + 1 + A.length, MC, pPosC,
        vOutC, bdOutC, qBufC, keysC, pVertsC, pOffC, pEdgesC,
        h0C, h1C, A.length, outP + idx + 1, ok, icO, vLenO, bdLenO)
      refine ⟨hsplit_next, hidx_next, hinv.le_M,
        by simp only [List.length_append, List.length_singleton]; wr_omega,
        hinv.le_pPos,
        by simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]; wr_omega,
        hlen_vO, hlen_bdO, hlen_qB, hlen_k, hlen_pv, hlen_po, hlen_pe,
        hinv.hTbl, hinv.keep_old, ?_⟩
      intro B hB hBpre
      rw [List.mem_append, List.mem_singleton] at hB
      rcases hB with hBdone | rfl
      · exact hinv.cover_done B hBdone hBpre
      · exact (hA_notPre hBpre).elim
  · -- Loop exit: `idx = (lcEnc I.As).length`, so `rem = []` and `done = I.As`!
    have hrem_nil : rem = [] := by
      cases rem with
      | nil => rfl
      | cons A rem' =>
        exfalso
        have h1 := congrArg (fun l => (lcEnc l).length) hinv.hsplit
        simp only [lcEnc, List.flatMap_append, List.flatMap_cons, List.length_append,
          List.length_cons] at h1
        have h2 : idx = (List.flatMap (fun A => A.length :: A) done).length := hinv.hidx
        unfold lcEnc at hcond
        wr_omega
    subst hrem_nil
    have hdone_eq : done = I.As := by simpa using hinv.hsplit
    subst hdone_eq
    sep_apply hmpack.symm
    sep_step; sep_step
    have hPost : SmallFilterPost I MC pPosC vOutC bdOutC qBufC keysC pVertsC pOffC pEdgesC :=
      ⟨hinv.le_M, hinv.M_le, hinv.le_pPos, hinv.pPos_le, hinv.len_vOut, hinv.len_bdOut,
       hinv.len_qBuf, hinv.len_keys, hinv.len_pv, hinv.len_poff, hinv.len_pe,
       hinv.hTbl, hinv.keep_old, hinv.cover_done⟩
    sep_run
  · exact ⟨rfl, rfl, le_refl _, by simp, le_refl _, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hOk.hTbl, fun _ _ => rfl, fun _ h => by simp at h⟩

/-! ## Procedure 4: `tubrSmallEnum` -/

/-- Enumerate all `(h, k)`-prechips of the hypergraph at `hgDescP` (with edges `0 .. d - 1`
and `multiplicity ≤ 3`) using Lemma 7.3 (`lcChip`) and `tubrSmallFilter`. Returns `M`, the
number of stored prechips, and stores `[M, pPos]` at `mPosP`. -/
wram_def tubrSmallEnum (lcChipP filterP : ℕ)
    (hgDescP, d, nV, h, k, r, iP, xP, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, outP, posP,
     keysP, pVertsP, pOffP, pEdgesP, mPosP) {
  eSizeP := mem[hgDescP + 5]
  mem[pOffP] := 0
  mem[mPosP] := 0
  mem[mPosP + 1] := 0
  km1 := k - 1
  e := 0
  while e < d {
    sz := mem[eSizeP + e]
    if sz < km1 {
      mem[iP] := e
      c := lcChipP(hgDescP, iP, 1, xP, 0, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, outP, posP, h, km1, r, 3)
      pos := mem[posP]
      z := filterP(hgDescP, eSizeP, outP, pos, vOutP, bdOutP, hdrP, qP, k, nV,
        keysP, pVertsP, pOffP, pEdgesP, mPosP)
    }
    e := e + 1
  }
  M := mem[mPosP]
  return M
}

/-- Per-edge candidate count upper bound `B_e = 2 * (h + 2)^(k + 1)` from `lcBound_le_pow`. -/
def tubrEnumEdgeBound (h k : ℕ) : ℕ :=
  2 * (h + 2) ^ (k + 1)

/-- Per-edge set-size upper bound `T = 3 * (h + 1)^r` for Lemma 7.3 with `p = 3`. -/
def tubrEnumT (h r : ℕ) : ℕ :=
  3 * (h + 1) ^ r

/-- Per-edge cost bound of `tubrSmallEnum`. -/
def tubrEnumStepCost (h k r : ℕ) : ℕ :=
  30000 * lcChipBound 1 0 h (k - 1) r 3 +
  tubrFilterStepCost k r (tubrEnumT h r) * tubrEnumEdgeBound h k + 250

/-- Input bundle for `tubrSmallEnumSpec`. -/
structure SmallEnumIn where
  L : HGLayout
  S : HGState
  d : ℕ
  nV : ℕ
  h : ℕ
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
  keys : List ℕ
  pVerts : List ℕ
  pOff : List ℕ
  pEdges : List ℕ

/-- Preconditions for `tubrSmallEnumSpec`. -/
structure SmallEnumIn.Ok (w : ℕ) (I : SmallEnumIn) : Prop where
  hV : I.S.Valid
  hnorm : I.S.toHGraph.IsNormal
  hmult : I.S.toHGraph.multiplicity ≤ 3
  hedges : I.S.toHGraph.edges = Finset.range I.d
  hk : 2 ≤ I.k
  hrk : I.S.toHGraph.rank ≤ I.r
  hVcap : I.S.capV ≤ I.nV
  hA : LcAddrs w I.L I.S
  heMP : I.L.eMarkP + I.S.capE < 2 ^ w
  heSP : I.L.eSizeP + I.S.capE < 2 ^ w
  hiBuf : 2 * tubrEnumT I.h I.r + 1 ≤ I.iBuf.length
  hxBuf : I.k ≤ I.xBuf.length
  hvO : I.r * I.iBuf.length ≤ I.vOut.length
  hbO : I.r * I.iBuf.length ≤ I.bdOut.length
  hcb : tubrEnumT I.h I.r + 1 ≤ I.cb.length
  hmb : I.mb.length = 4
  hqb : I.qb.length = tubrEnumT I.h I.r + 1
  hout : tubrEnumEdgeBound I.h I.k * (tubrEnumT I.h I.r + 1) ≤ I.out.length
  hkeys : I.d * tubrEnumEdgeBound I.h I.k * I.k ≤ I.keys.length
  hpv : I.d * tubrEnumEdgeBound I.h I.k ≤ I.pVerts.length
  hpoff : I.d * tubrEnumEdgeBound I.h I.k + 1 ≤ I.pOff.length
  hpe : I.d * tubrEnumEdgeBound I.h I.k * tubrEnumT I.h I.r ≤ I.pEdges.length
  hwI : I.iBuf.length + 2 < 2 ^ w
  hwk : I.k + 2 < 2 ^ w
  hwh : I.h + 2 < 2 ^ w
  hwT : tubrEnumT I.h I.r + 2 < 2 ^ w
  hwrT : I.r * tubrEnumT I.h I.r + 1 < 2 ^ w
  hwO : I.out.length + 2 < 2 ^ w
  hwnV : I.nV < 2 ^ w
  hwd : I.d < 2 ^ w
  hwM : I.d * tubrEnumEdgeBound I.h I.k + 1 < 2 ^ w
  hwP : I.d * tubrEnumEdgeBound I.h I.k * tubrEnumT I.h I.r < 2 ^ w
  hw3 : 3 < 2 ^ w

/-- Postcondition of `tubrSmallEnumSpec`. -/
structure SmallEnumPost (I : SmallEnumIn) (M pPos : ℕ)
    (iBuf' xBuf' vOut' bdOut' cb' mb' qb' out' keys' pVerts' pOff' pEdges' : List ℕ) : Prop where
  M_le : M ≤ I.d * tubrEnumEdgeBound I.h I.k
  pPos_le : pPos ≤ I.d * tubrEnumEdgeBound I.h I.k * tubrEnumT I.h I.r
  len_iBuf : iBuf'.length = I.iBuf.length
  len_xBuf : xBuf'.length = I.xBuf.length
  len_vOut : vOut'.length = I.vOut.length
  len_bdOut : bdOut'.length = I.bdOut.length
  len_cb : cb'.length = I.cb.length
  len_mb : mb'.length = I.mb.length
  len_qb : qb'.length = I.qb.length
  len_out : out'.length = I.out.length
  len_keys : keys'.length = I.keys.length
  len_pv : pVerts'.length = I.pVerts.length
  len_poff : pOff'.length = I.pOff.length
  len_pe : pEdges'.length = I.pEdges.length
  hTbl : PrechipTableInv I.S.toHGraph I.h I.k I.nV keys' pVerts' pOff' pEdges' M pPos
  complete : ∀ C, I.S.toHGraph.IsPreChip I.h I.k C →
    ∃ j < M, (prechipSlice pEdges' pOff' j).toFinset = C

/-- Specification of `tubrSmallEnum`. -/
def tubrSmallEnumSpec (w : ℕ) : Spec SmallEnumIn where
  pre := fun I args => ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ)
      (cntP : ℕ) (mP : ℕ) (qP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ)
      (keysP : ℕ) (pVertsP : ℕ) (pOffP : ℕ) (pEdgesP : ℕ) (mPosP : ℕ)
      (a0 : ℕ) (a1 : ℕ) (z : ℕ) (m0 : ℕ) (m1 : ℕ),
    ⌜args = [I.L.descP, I.d, I.nV, I.h, I.k, I.r,
        iP, xP, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, outP, posP,
        keysP, pVertsP, pOffP, pEdgesP, mPosP] ∧
      I.Ok w ∧
      iP + I.iBuf.length < 2 ^ w ∧ xP + I.xBuf.length < 2 ^ w ∧
      vOutP + I.vOut.length < 2 ^ w ∧ bdOutP + I.bdOut.length < 2 ^ w ∧
      hdrP + 2 < 2 ^ w ∧ cntP + (I.h + 1 + 1) < 2 ^ w ∧
      qP + (tubrEnumT I.h I.r + 1) < 2 ^ w ∧ outP + I.out.length < 2 ^ w ∧
      keysP + I.keys.length < 2 ^ w ∧ pVertsP + I.pVerts.length < 2 ^ w ∧
      pOffP + I.pOff.length < 2 ^ w ∧ pEdgesP + I.pEdges.length < 2 ^ w ∧
      mPosP + 2 < 2 ^ w⌝ *
    hgAssn I.L I.S * Assn.list emP (List.replicate I.S.capE 0) *
    Assn.list iP I.iBuf * Assn.list xP I.xBuf *
    Assn.list vOutP I.vOut * Assn.list bdOutP I.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list cP I.cb * Assn.list cntP (List.replicate (I.h + 1 + 1) 0) *
    Assn.list mP I.mb * Assn.list qP I.qb * Assn.list outP I.out * (posP ↦ z) *
    Assn.list keysP I.keys * Assn.list pVertsP I.pVerts *
    Assn.list pOffP I.pOff * Assn.list pEdgesP I.pEdges *
    (mPosP ↦ m0) * (mPosP + 1 ↦ m1)
  post := fun I args M => ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ)
      (cntP : ℕ) (mP : ℕ) (qP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ)
      (keysP : ℕ) (pVertsP : ℕ) (pOffP : ℕ) (pEdgesP : ℕ) (mPosP : ℕ)
      (a0' : ℕ) (a1' : ℕ) (z' : ℕ) (pPos : ℕ)
      (iBuf' : List ℕ) (xBuf' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ)
      (cb' : List ℕ) (mb' : List ℕ) (qb' : List ℕ) (out' : List ℕ)
      (keys' : List ℕ) (pVerts' : List ℕ) (pOff' : List ℕ) (pEdges' : List ℕ),
    ⌜args = [I.L.descP, I.d, I.nV, I.h, I.k, I.r,
        iP, xP, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, outP, posP,
        keysP, pVertsP, pOffP, pEdgesP, mPosP] ∧
      SmallEnumPost I M pPos iBuf' xBuf' vOut' bdOut' cb' mb' qb' out' keys' pVerts' pOff' pEdges'⌝ *
    hgAssn I.L I.S * Assn.list emP (List.replicate I.S.capE 0) *
    Assn.list iP iBuf' * Assn.list xP xBuf' *
    Assn.list vOutP vOut' * Assn.list bdOutP bdOut' * (hdrP ↦ a0') * (hdrP + 1 ↦ a1') *
    Assn.list cP cb' * Assn.list cntP (List.replicate (I.h + 1 + 1) 0) *
    Assn.list mP mb' * Assn.list qP qb' * Assn.list outP out' * (posP ↦ z') *
    Assn.list keysP keys' * Assn.list pVertsP pVerts' *
    Assn.list pOffP pOff' * Assn.list pEdgesP pEdges' *
    (mPosP ↦ M) * (mPosP + 1 ↦ pPos)

private structure SmallEnumLoopInv (I : SmallEnumIn) (e M pPos : ℕ)
    (iBuf xBuf vOut bdOut cb mb qb out keys pVerts pOff pEdges : List ℕ) : Prop where
  he : e ≤ I.d
  M_le : M ≤ e * tubrEnumEdgeBound I.h I.k
  pPos_le : pPos ≤ e * tubrEnumEdgeBound I.h I.k * tubrEnumT I.h I.r
  len_iBuf : iBuf.length = I.iBuf.length
  len_xBuf : xBuf.length = I.xBuf.length
  len_vOut : vOut.length = I.vOut.length
  len_bdOut : bdOut.length = I.bdOut.length
  len_cb : cb.length = I.cb.length
  len_mb : mb.length = I.mb.length
  len_qb : qb.length = I.qb.length
  len_out : out.length = I.out.length
  len_keys : keys.length = I.keys.length
  len_pv : pVerts.length = I.pVerts.length
  len_poff : pOff.length = I.pOff.length
  len_pe : pEdges.length = I.pEdges.length
  hTbl : PrechipTableInv I.S.toHGraph I.h I.k I.nV keys pVerts pOff pEdges M pPos
  cover_lt : ∀ C, I.S.toHGraph.IsPreChip I.h I.k C → (∃ x ∈ C, x < e) →
    ∃ j < M, (prechipSlice pEdges pOff j).toFinset = C

/-- Split `hgAssn L S` to expose `L.descP` for reading `eSizeP`. -/
private lemma hgAssn_split_desc (L : HGLayout) (S : HGState) :
    hgAssn L S =
      Assn.list L.descP L.descList *
      seFrame (Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
        Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead *
        Assn.list L.vMarkP S.vMark * Assn.list L.eActiveP S.eActive *
        Assn.list L.eSizeP S.eSize * Assn.list L.eIncHeadP S.eIncHead *
        Assn.list L.eMarkP S.eMark * Assn.list L.incVP S.incV * Assn.list L.incEP S.incE *
        Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext *
        Assn.list L.eiNextP S.eiNext) := by
  rw [tubr_hgAssn_unfold]; unfold seFrame; ac_rfl

set_option maxHeartbeats 900000 in
theorem tubrSmallEnum_meets {w : ℕ} {p : Program} {f lcChipP filterP : ℕ}
    (hp : p.procs[f]? = some (tubrSmallEnum lcChipP filterP))
    (hLC : Meets w p lcChipP ((lcChipSpec w).withCost fun x _ =>
      30000 * lcChipBound x.I.length x.X.length x.s x.kB x.r x.p))
    (hFilt : Meets w p filterP ((tubrSmallFilterSpec w).withCost fun I _ =>
      tubrFilterStepCost I.k I.r I.T * I.As.length + 80)) :
    Meets w p f ((tubrSmallEnumSpec w).withCost fun I _ =>
      tubrEnumStepCost I.h I.k I.r * I.d + 120) := by
  sep_enter I with hOk hiP hxP hvOutP hbdOutP hhdrP hcntP hqP houtP hkeysP hpvP hpoffP hpeP hmPosP
  have hV := hOk.hV; have hnorm := hOk.hnorm; have hmult := hOk.hmult
  have hedges := hOk.hedges; have hk := hOk.hk; have hrk := hOk.hrk
  have hVcap := hOk.hVcap; have hA := hOk.hA
  obtain ⟨hdescP, hvDegP, hvIHP, hvMP, heIHP, hincVP, hincEP, hviNP, heiNP⟩ := hA
  have heMP := hOk.heMP; have heSP := hOk.heSP
  have heSize_len : I.S.eSize.length = I.S.capE := hV.len_eSize
  have heSP' : I.L.eSizeP + I.S.eSize.length < 2 ^ w := by rw [heSize_len]; exact heSP
  have hpoff_pos : 0 < I.pOff.length := by have := hOk.hpoff; wr_omega
  -- Step 1: read `eSizeP := mem[hgDescP + 5]` from `descList`.
  sep_apply (hgAssn_split_desc I.L I.S)
  sep_apply (tubr_hg_desc_eq I.L)
  sep_step; subst heSizeP
  sep_apply (tubr_hg_desc_eq I.L).symm
  sep_apply (hgAssn_split_desc I.L I.S).symm
  -- Step 2: initialize `pOff[0] := 0`, `mPosP := [0, 0]`, `km1 := k - 1`, `e := 0`.
  sep_step; sep_step; sep_step; sep_step; subst hkm1; sep_step
  wr_set B := tubrEnumEdgeBound I.h I.k
  wr_set T := tubrEnumT I.h I.r
  sep_while (fun (q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[I.L.descP, I.d, I.nV, I.h, I.k, I.r,
       iP, xP, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, outP, posP,
       keysP, pVertsP, pOffP, pEdgesP, mPosP,
       I.L.eSizeP, I.k - 1, q.1, q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, 0],
      SmallEnumLoopInv I q.1 q.2.1 q.2.2.1
        q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2.1
        q.2.2.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2.2.2.2.1
        q.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      tubrEnumStepCost I.h I.k I.r * (I.d - q.1) + 40,
      [hgAssn I.L I.S, Assn.list emP (List.replicate I.S.capE 0),
       Assn.list iP q.2.2.2.2.2.2.1, Assn.list xP q.2.2.2.2.2.2.2.1,
       Assn.list vOutP q.2.2.2.2.2.2.2.2.1, Assn.list bdOutP q.2.2.2.2.2.2.2.2.2.1,
       (hdrP ↦ q.2.2.2.1), (hdrP + 1 ↦ q.2.2.2.2.1),
       Assn.list cP q.2.2.2.2.2.2.2.2.2.2.1, Assn.list cntP (List.replicate (I.h + 1 + 1) 0),
       Assn.list mP q.2.2.2.2.2.2.2.2.2.2.2.1, Assn.list qP q.2.2.2.2.2.2.2.2.2.2.2.2.1,
       Assn.list outP q.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (posP ↦ q.2.2.2.2.2.1),
       Assn.list keysP q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       Assn.list pVertsP q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       Assn.list pOffP q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       Assn.list pEdgesP q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       (mPosP ↦ q.2.1), (mPosP + 1 ↦ q.2.2.1)]⟩ : SInv))
    (fun q => I.d - q.1)
    from (0, 0, 0, a0, a1, z, I.iBuf, I.xBuf, I.vOut, I.bdOut, I.cb, I.mb, I.qb, I.out,
      I.keys, I.pVerts, I.pOff.set 0 0, I.pEdges, 0, 0, 0, 0)
    with ⟨e, MC, pPosC, h0C, h1C, zC, iBufC, xBufC, vOutC, bdOutC, cbC, mbC, qbC, outC,
      keysC, pVertsC, pOffC, pEdgesC, szO, cO, posO, zO⟩
  · have he_lt : e < I.d := hcond
    have he_inG : e ∈ I.S.toHGraph.edges := by rw [hedges]; exact Finset.mem_range.mpr he_lt
    have he_cap : e < I.S.capE := lt_of_lt_of_le (hV.mem_edges_iff.mp he_inG).1 hV.edgeNext_le
    have he_eSize : e < I.S.eSize.length := by rw [heSize_len]; exact he_cap
    have hSLL_e := (hV.eSLL e he_cap).1 (hV.mem_edges_iff.mp he_inG).2
    have hcard_e : (I.S.toHGraph.inc e).card = I.S.eSize.getD e 0 := by
      rw [← hSLL_e.2.1]
      have : I.S.toHGraph.inc e = ((I.S.eSlots e).map fun sl => I.S.incV.getD sl 0).toFinset := rfl
      rw [this, List.toFinset_card_of_nodup hSLL_e.2.2.1, List.length_map]
    -- Read `sz := mem[eSizeP + e]`.
    sep_apply (hgAssn_split_eSize I.L I.S)
    have hsz_g : I.S.eSize[e]'he_eSize = I.S.eSize.getD e 0 := (List.getD_eq_getElem _ _ he_eSize).symm
    sep_step; rw [hsz_g] at hsz; subst hsz
    sep_apply (hgAssn_split_eSize I.L I.S).symm
    have hstep_mul : tubrEnumStepCost I.h I.k I.r * (I.d - e) =
        tubrEnumStepCost I.h I.k I.r * (I.d - (e + 1)) + tubrEnumStepCost I.h I.k I.r := by
      rw [show I.d - e = (I.d - (e + 1)) + 1 by wr_omega, Nat.mul_succ]
    have hlen_i := hinv.len_iBuf; have hlen_x := hinv.len_xBuf
    have hlen_vO := hinv.len_vOut; have hlen_bdO := hinv.len_bdOut
    have hlen_cb := hinv.len_cb; have hlen_mb := hinv.len_mb; have hlen_qb := hinv.len_qb
    have hlen_out := hinv.len_out; have hlen_k := hinv.len_keys
    have hlen_pv := hinv.len_pv; have hlen_po := hinv.len_poff; have hlen_pe := hinv.len_pe
    sep_step -- if sz < km1
    · -- `sz < k - 1`: run `lcChip` on `I = [e], X = []`, then `tubrSmallFilter`.
      have hiBuf_pos : 0 < iBufC.length := by have := hOk.hiBuf; wr_omega
      have hiP' : iP + iBufC.length < 2 ^ w := by rw [hlen_i]; exact hiP
      sep_step; sep_step -- flatten `if` seq & `mem[iP] := e`
      wr_set irestC := iBufC.tail
      have hiBuf_eq : iBufC.set 0 e = [e] ++ irestC := by
        cases iBufC with
        | nil => simp at hiBuf_pos
        | cons a l => simp [irestC]
      have hirest_len : 1 + irestC.length = I.iBuf.length := by
        have := congrArg List.length hiBuf_eq
        rw [List.length_set, List.length_append, List.length_singleton, hlen_i] at this
        wr_omega
      sep_apply (show Assn.list iP (iBufC.set 0 e) = Assn.list iP ([e] ++ irestC) by rw [hiBuf_eq])
      -- Pack prechip table atoms during `lcChip`.
      have hpack_lc :
          Assn.list keysP keysC * Assn.list pVertsP pVertsC * Assn.list pOffP pOffC *
          Assn.list pEdgesP pEdgesC * (mPosP ↦ MC) * (mPosP + 1 ↦ pPosC) =
          seFrame (Assn.list keysP keysC * Assn.list pVertsP pVertsC * Assn.list pOffP pOffC *
            Assn.list pEdgesP pEdgesC * (mPosP ↦ MC) * (mPosP + 1 ↦ pPosC)) := rfl
      sep_apply hpack_lc
      have hlcOk : (LcChipIn.mk I.L I.S [e] irestC [] xBufC vOutC bdOutC cbC mbC qbC outC
          I.h (I.k - 1) I.r 3).toRec.Ok w := by
        have hB_le : lcBound I.S.toHGraph I.h (I.k - 1) [e] [] ≤ B := by
          have h1 := lcBound_le_pow I.S.toHGraph I.h (I.k - 1) [e] []
          simp only [List.length_nil, Nat.sub_zero, show I.k - 1 + 1 + 1 = I.k + 1 by wr_omega] at h1
          exact h1
        refine ⟨hV, List.nodup_singleton e, fun x hx => (List.mem_singleton.mp hx) ▸ he_inG,
          List.nodup_nil, hrk, le_refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hOk.hA⟩
        · dsimp [LcChipIn.toRec]; rw [hirest_len]; exact hOk.hiBuf
        · dsimp [LcChipIn.toRec]; rw [hlen_x]; have := hOk.hxBuf; wr_omega
        · dsimp [LcChipIn.toRec]; rw [hirest_len, hlen_vO]; exact hOk.hvO
        · dsimp [LcChipIn.toRec]; rw [hirest_len, hlen_bdO]; exact hOk.hbO
        · dsimp [LcChipIn.toRec]; rw [hlen_cb]; exact hOk.hcb
        · dsimp [LcChipIn.toRec]; rw [hlen_mb]; exact hOk.hmb
        · dsimp [LcChipIn.toRec]; rw [hlen_qb]; exact hOk.hqb
        · dsimp [LcChipIn.toRec]; rw [hlen_out]
          exact (Nat.mul_le_mul_right _ hB_le).trans hOk.hout
        · dsimp [LcChipIn.toRec]; rw [hirest_len]; exact hOk.hwI
        · dsimp [LcChipIn.toRec]; have := hOk.hwk; wr_omega
        · dsimp [LcChipIn.toRec]; exact hOk.hwh
        · dsimp [LcChipIn.toRec]; exact hOk.hwT
        · dsimp [LcChipIn.toRec]; rw [hlen_out]; simpa using hOk.hwO
      have hiP_lc : iP + ([e].length + irestC.length) < 2 ^ w := by
        simp only [List.length_singleton, hirest_len]; exact hiP
      have hxP_lc : xP + (([] : List ℕ).length + xBufC.length) < 2 ^ w := by
        simp only [List.length_nil, Nat.zero_add, hlen_x]; exact hxP
      -- queue buffer end fits in a word
      have hqP_lc : qP + (3 * (I.h + 1) ^ I.r + 1) < 2 ^ w := hqP
      have hvO_lc : vOutP + vOutC.length < 2 ^ w := by rw [hlen_vO]; exact hvOutP
      have hbdO_lc : bdOutP + bdOutC.length < 2 ^ w := by rw [hlen_bdO]; exact hbdOutP
      sep_step
      sep_step from (LcChipIn.mk I.L I.S [e] irestC [] xBufC vOutC bdOutC cbC mbC qbC outC
        I.h (I.k - 1) I.r 3)
      have hlcOut : LcRecOut I.S.toHGraph I.h (I.k - 1) T 3 [e] [] [] outC c mb' out' pos' := by assumption
      have hirest'_len : irest'.length = irestC.length := by assumption
      have hxrest'_len : xrest'.length = xBufC.length := by assumption
      have hvOut'_len : vOut'.length = vOutC.length := by assumption
      have hbdOut'_len : bdOut'.length = bdOutC.length := by assumption
      have hcb'_len : cb'.length = cbC.length := by assumption
      have hmb'_len : mb'.length = mbC.length := by assumption
      have hqb'_len : qb'.length = qbC.length := by assumption
      have hout'_len : out'.length = outC.length := by assumption
      -- Since `multiplicity ≤ 3`, `lcChip` MUST return `c = 0` with `As`!
      obtain ⟨hc0, As, hAs_ok, hout'_eq, hpos'_eq⟩ :
          c = 0 ∧ ∃ As, LcOutOk I.S.toHGraph I.h (I.k - 1) T [e] [] As ∧
            out' = lcEnc As ++ outC.drop (lcEnc As).length ∧ pos' = (lcEnc As).length := by
        rcases hlcOut with ⟨hc0, As, hAs, ho, hpo⟩ | ⟨_, _, hviol⟩
        · exact ⟨hc0, As, hAs, by simpa using ho, by simpa using hpo⟩
        · exact (not_isMultViolator_of_multiplicity_le hmult hviol).elim
      have hAs_le_B : As.length ≤ B := by
        have h1 := hAs_ok.count
        have h2 := lcBound_le_pow I.S.toHGraph I.h (I.k - 1) [e] []
        simp only [List.length_nil, Nat.sub_zero, show I.k - 1 + 1 + 1 = I.k + 1 by wr_omega] at h2
        exact h1.trans h2
      sep_apply hpack_lc.symm
      sep_step; sep_step -- peel `;;` and `pos := mem[posP]`
      -- Pack `emP`, `iP`, `xP`, `cP`, `cntP`, `mP`, `posP` during `tubrSmallFilter`.
      have hpack_filt :
          Assn.list emP (List.replicate I.S.capE 0) * Assn.list iP ([e] ++ irest') *
          Assn.list xP ([] ++ xrest') * Assn.list cP cb' *
          Assn.list cntP (List.replicate (I.h + 1 + 1) 0) * Assn.list mP mb' * (posP ↦ pos') =
          seFrame (Assn.list emP (List.replicate I.S.capE 0) * Assn.list iP ([e] ++ irest') *
            Assn.list xP ([] ++ xrest') * Assn.list cP cb' *
            Assn.list cntP (List.replicate (I.h + 1 + 1) 0) * Assn.list mP mb' * (posP ↦ pos')) := rfl
      sep_apply hpack_filt
      sep_apply (show Assn.list outP out' = Assn.list outP (lcEnc As ++ outC.drop (lcEnc As).length) by
        rw [hout'_eq])
      have he1_le_d : e + 1 ≤ I.d := by wr_omega
      have hMC_add_le : MC + As.length ≤ (e + 1) * B := by
        have hMle : MC ≤ e * B := hinv.M_le
        rw [Nat.add_mul, Nat.one_mul]; wr_omega
      have hpPos_add_le : pPosC + As.length * T ≤ (e + 1) * B * T := by
        have h1 : (e + 1) * B * T = e * B * T + B * T := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
        have h2 : As.length * T ≤ B * T := Nat.mul_le_mul_right T hAs_le_B
        have hpLe : pPosC ≤ e * B * T := hinv.pPos_le
        wr_omega
      have hfiltOk : (SmallFilterIn.mk I.L I.S As (outC.drop (lcEnc As).length) vOut' bdOut' qb'
          e I.h I.k I.r T I.nV keysC pVertsC pOffC pEdgesC MC pPosC).Ok w := by
        have hle_dB : (e + 1) * B ≤ I.d * B := Nat.mul_le_mul_right B he1_le_d
        have hle_dBT : (e + 1) * B * T ≤ I.d * B * T := Nat.mul_le_mul_right T hle_dB
        have hT_le_iBuf : T ≤ I.iBuf.length := by have := hOk.hiBuf; wr_omega
        have hwT' : T + 2 < 2 ^ w := hOk.hwT
        have hwM' : I.d * B + 1 < 2 ^ w := hOk.hwM
        have hwP' : I.d * B * T < 2 ^ w := hOk.hwP
        refine ⟨hV, hnorm, hk, hrk, hVcap, hAs_ok.sound, ?_, ?_, ?_, hinv.hTbl,
          ?_, ?_, ?_, ?_, ?_, hOk.hwrT, by dsimp only; have := hOk.hwk; wr_omega, hOk.hwnV, ?_, ?_,
          by have := hOk.hw3; wr_omega, hdescP, hvDegP, hvIHP, hvMP,
          heIHP, heMP, heSP, hincVP, hincEP, hviNP, heiNP⟩
        · dsimp only; rw [hvOut'_len, hlen_vO]; exact (Nat.mul_le_mul_left I.r hT_le_iBuf).trans hOk.hvO
        · dsimp only; rw [hbdOut'_len, hlen_bdO]; exact (Nat.mul_le_mul_left I.r hT_le_iBuf).trans hOk.hbO
        · dsimp only; rw [hqb'_len, hlen_qb, hOk.hqb]; wr_omega
        · dsimp only; rw [hlen_k]; exact (Nat.mul_le_mul_right I.k (hMC_add_le.trans hle_dB)).trans hOk.hkeys
        · dsimp only; rw [hlen_pv]; exact (hMC_add_le.trans hle_dB).trans hOk.hpv
        · dsimp only; rw [hlen_po]; exact (Nat.add_le_add_right (hMC_add_le.trans hle_dB) 1).trans hOk.hpoff
        · dsimp only; rw [hlen_pe]; exact (hpPos_add_le.trans hle_dBT).trans hOk.hpe
        · dsimp only; wr_omega
        · dsimp only; wr_omega
        · dsimp only; wr_omega
      have houtP_f : outP + (lcEnc As ++ outC.drop (lcEnc As).length).length < 2 ^ w := by
        rw [← hout'_eq, hout'_len, hlen_out]; exact houtP
      have hvOutP_f : vOutP + vOut'.length < 2 ^ w := by rw [hvOut'_len, hlen_vO]; exact hvOutP
      have hbdOutP_f : bdOutP + bdOut'.length < 2 ^ w := by rw [hbdOut'_len, hlen_bdO]; exact hbdOutP
      have hqBP_f : qP + qb'.length < 2 ^ w := by rw [hqb'_len, hlen_qb, hOk.hqb]; exact hqP
      have hkeysP_f : keysP + keysC.length < 2 ^ w := by rw [hlen_k]; exact hkeysP
      have hpvP_f : pVertsP + pVertsC.length < 2 ^ w := by rw [hlen_pv]; exact hpvP
      have hpoffP_f : pOffP + pOffC.length < 2 ^ w := by rw [hlen_po]; exact hpoffP
      have hpeP_f : pEdgesP + pEdgesC.length < 2 ^ w := by rw [hlen_pe]; exact hpeP
      have hpos_rw : pos' = (lcEnc As).length := hpos'_eq
      rw [hpos_rw]
      sep_step from (SmallFilterIn.mk I.L I.S As (outC.drop (lcEnc As).length) vOut' bdOut' qb'
        e I.h I.k I.r T I.nV keysC pVertsC pOffC pEdgesC MC pPosC)
      have hFp : SmallFilterPost
          (SmallFilterIn.mk I.L I.S As (outC.drop (lcEnc As).length) vOut' bdOut' qb'
            e I.h I.k I.r T I.nV keysC pVertsC pOffC pEdgesC MC pPosC)
          M' pPos' vOut'_1 bdOut'_1 qBuf' keys' pVerts' pOff' pEdges' := by assumption
      sep_apply hpack_filt.symm
      sep_apply (show Assn.list outP (lcEnc As ++ outC.drop (lcEnc As).length) = Assn.list outP out' by
        rw [hout'_eq])
      have hfilt_cost_le : tubrFilterStepCost I.k I.r T * As.length ≤ tubrFilterStepCost I.k I.r T * B :=
        Nat.mul_le_mul_left _ hAs_le_B
      sep_step -- e := e + 1
      · have hstep_z : (↑(tubrEnumStepCost I.h I.k I.r) : ℤ) * (↑I.d - ↑e) =
            ↑(tubrEnumStepCost I.h I.k I.r) * (↑I.d - ↑(e + 1)) + ↑(tubrEnumStepCost I.h I.k I.r) := by
          push_cast; ring
        have hsc_eq : tubrEnumStepCost I.h I.k I.r =
            30000 * lcChipBound 1 0 I.h (I.k - 1) I.r 3 +
            tubrFilterStepCost I.k I.r T * B + 250 := rfl
        have hle_z : (↑(tubrFilterStepCost I.k I.r T * As.length) : ℤ) ≤ ↑(tubrFilterStepCost I.k I.r T * B) := by
          exact_mod_cast hfilt_cost_le
        simp only [List.length_singleton, List.length_nil] at *
        dsimp only [T, B] at hsc_eq hle_z ⊢
        wr_omega
      · refine ⟨by wr_omega, hFp.M_le.trans hMC_add_le, hFp.pPos_le.trans hpPos_add_le,
          by simp [hirest'_len]; wr_omega, by simp [hxrest'_len, hlen_x],
          hFp.len_vOut.trans (hvOut'_len.trans hlen_vO), hFp.len_bdOut.trans (hbdOut'_len.trans hlen_bdO),
          hcb'_len.trans hlen_cb, hmb'_len.trans hlen_mb, hFp.len_qBuf.trans (hqb'_len.trans hlen_qb),
          hout'_len.trans hlen_out, hFp.len_keys.trans hlen_k, hFp.len_pv.trans hlen_pv,
          hFp.len_poff.trans hlen_po, hFp.len_pe.trans hlen_pe, hFp.hTbl, ?_⟩
        intro C hCpre ⟨x, hxC, hxlt⟩
        by_cases hx_lt_e : x < e
        · obtain ⟨j, hj, hjs⟩ := hinv.cover_lt C hCpre ⟨x, hxC, hx_lt_e⟩
          exact ⟨j, lt_of_lt_of_le hj hFp.le_M, by rw [hFp.keep_old j hj]; exact hjs⟩
        · have hxe : x = e := by wr_omega
          subst hxe
          have hcond_C := isPreChip_lcCond hCpre hxC
          obtain ⟨A, hA_mem, hA_eq⟩ := hAs_ok.complete C hcond_C
          obtain ⟨j, _, hj2, hjs⟩ := hFp.cover_new A hA_mem (hA_eq.symm ▸ hCpre)
          exact ⟨j, hj2, hjs.trans hA_eq⟩
    · -- `sz ≥ k - 1`: no `(h, k)`-prechip can contain `e`!
      have he_not_pre : ∀ C, I.S.toHGraph.IsPreChip I.h I.k C → e ∉ C := fun C hCpre heC => by
        have hlam_e := hCpre.2.2.2.2 e heC
        rw [hnorm.lam_singleton he_inG, hcard_e] at hlam_e
        wr_omega
      sep_step; sep_step -- exit `if` and `e := e + 1`
      · have hstep_z : (↑(tubrEnumStepCost I.h I.k I.r) : ℤ) * (↑I.d - ↑e) =
            ↑(tubrEnumStepCost I.h I.k I.r) * (↑I.d - ↑(e + 1)) + ↑(tubrEnumStepCost I.h I.k I.r) := by
          push_cast; ring
        have hpos_sc : 250 ≤ tubrEnumStepCost I.h I.k I.r := by unfold tubrEnumStepCost; wr_omega
        wr_omega
      · refine ⟨by wr_omega, hinv.M_le.trans (Nat.mul_le_mul_right B (by wr_omega)),
          hinv.pPos_le.trans (Nat.mul_le_mul_right T (Nat.mul_le_mul_right B (by wr_omega))),
          hlen_i, hlen_x, hlen_vO, hlen_bdO, hlen_cb, hlen_mb, hlen_qb, hlen_out,
          hlen_k, hlen_pv, hlen_po, hlen_pe, hinv.hTbl, ?_⟩
        intro C hCpre ⟨x, hxC, hxlt⟩
        have hne : x ≠ e := fun h => he_not_pre C hCpre (h ▸ hxC)
        exact hinv.cover_lt C hCpre ⟨x, hxC, by wr_omega⟩
  · -- Loop exit: `e = I.d`!
    have he_eq : e = I.d := by have := hinv.he; wr_omega
    subst he_eq
    sep_step -- M := mem[mPosP]
    have hPost : SmallEnumPost I MC pPosC iBufC xBufC vOutC bdOutC cbC mbC qbC outC
        keysC pVertsC pOffC pEdgesC := by
      refine ⟨hinv.M_le, hinv.pPos_le, hinv.len_iBuf, hinv.len_xBuf, hinv.len_vOut, hinv.len_bdOut,
        hinv.len_cb, hinv.len_mb, hinv.len_qb, hinv.len_out, hinv.len_keys, hinv.len_pv,
        hinv.len_poff, hinv.len_pe, hinv.hTbl, ?_⟩
      intro C hCpre
      obtain ⟨e₀, he₀⟩ := hCpre.2.2.2.1.1
      have he₀_lt : e₀ < I.d := Finset.mem_range.mp (hedges ▸ hCpre.1 he₀)
      exact hinv.cover_lt C hCpre ⟨e₀, he₀, he₀_lt⟩
    sep_run
  · refine ⟨Nat.zero_le _, by simp, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, by simp, rfl, ?_, fun _ _ ⟨_, _, hx⟩ => by wr_omega⟩
    refine ⟨by simp, by simp, by rw [List.length_set]; have := hOk.hpoff; wr_omega, Nat.zero_le _,
      hg_getD_set_self hpoff_pos, hg_getD_set_self hpoff_pos,
      fun _ h => by wr_omega, fun j hj => by rw [show j = 0 by wr_omega, hg_getD_set_self hpoff_pos],
      fun _ h => by wr_omega⟩

end MinorDecomp

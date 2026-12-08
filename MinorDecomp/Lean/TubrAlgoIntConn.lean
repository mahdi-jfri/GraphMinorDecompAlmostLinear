module

public import MinorDecomp.Lean.TubrAlgoMath
public import MinorDecomp.Lean.TubrAlgoTriv
public import MinorDecomp.Lean.HGraphDelBd
import MinorDecomp.Wram.FastArithHook

/-!
# Internal connectedness test via linear-time BFS (`tubrCheckIntConn`)

This file implements and verifies `tubrCheckIntConn`, a reusable Word-RAM procedure shared by
**Korhonen, Lemma 13.7** (`tubrSmall`) and **Korhonen, Lemma 13.11** (`tubrBig`). Given a nonempty
duplicate-free list `A` of active hyperedges in an `HGStore`, `tubrCheckIntConn`:

1. Computes `V(A)` and `bd(A)` via `hgComputeBd`;
2. Marks `eMark[e] = 1` for `e ∈ A` and `vMark[v] = 2` for `v ∈ bd(A)`;
3. Runs a BFS from `A[0]` traversing only internal vertices `v ∈ V(A) \ bd(A)` (every active edge
   incident to an internal vertex belongs to `A`, so the total work across all vertex incidence
   lists is at most `∑_{e ∈ A} |V(e)|`);
4. Restores `vMark` and `eMark` to all zeros and returns `1` iff all `|A|` edges were reached
   (equivalently, `S.toHGraph.IsInternallyConnected A.toFinset`).

Unlike `hgInternalComps`, `tubrCheckIntConn` uses only fixed-size scratch buffers (`vOut`, `bdOut`,
`qBuf`), consumes no tank memory, and leaves `vOut[0..vLen-1] = V(A)` and `bdOut[0..bdLen-1] = bd(A)`
available to the caller. Running time: `O(edgeSetWork S.toHGraph A)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open Finset HGraph

/-! ## Pure hypergraph facts for internal BFS -/

/-- A nonempty subset `A ⊆ E(G)` is internally connected iff `G.intComp A e₀ = A` for any `e₀ ∈ A`. -/
lemma isInternallyConnected_iff_intComp_eq {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : HGraph V E} {A : Finset E} (hA : A ⊆ G.edges) {e₀ : E} (he₀ : e₀ ∈ A) :
    G.IsInternallyConnected A ↔ G.intComp A e₀ = A := by
  have hcomp := G.intComp_isInternalComponent hA he₀
  constructor
  · intro hic
    exact (hcomp.2.2 A Subset.rfl hcomp.1 hic).symm
  · intro heq
    exact heq ▸ hcomp.2.1

/-- Every edge incident to an internal vertex `v ∈ V(A) \ bd(A)` belongs to `A`. -/
lemma mem_of_mem_inc_internal {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : HGraph V E} {A : Finset E} (hA : A ⊆ G.edges) {v : V} {e : E}
    (hv : v ∈ G.edgeVerts A \ G.bd A) (heG : e ∈ G.edges) (hve : v ∈ G.inc e) :
    e ∈ A := by
  by_contra hnot
  obtain ⟨hvA, hvNotBd⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨e₁, he₁A, hve₁⟩ := HGraph.mem_edgeVerts.mp hvA
  exact hvNotBd (HGraph.mem_bd.mpr ⟨⟨e₁, he₁A, hA he₁A, hve₁⟩, ⟨e, heG, hnot, hve⟩⟩)

/-- Membership in `S.toHGraph.inc e` via `S.eSlots e`. -/
private lemma hg_mem_inc_iff {S : HGState} (hV : S.Valid) {e v : ℕ} (he : e ∈ S.toHGraph.edges) :
    v ∈ S.toHGraph.inc e ↔ ∃ s ∈ S.eSlots e, S.incV.getD s 0 = v := by
  have _ := hV.mem_edges_iff.mp he
  simp [HGState.toHGraph]

private lemma validSLL_cons_tail {s s' cap : ℕ} {nxt rem' : List ℕ}
    (h : ValidSLL s nxt cap (s' :: rem')) :
    s = s' ∧ 1 ≤ s ∧ s < cap ∧ ValidSLL (nxt.getD s 0) nxt cap rem' := by
  have hs_eq : s = s' := h.head_eq
  subst hs_eq
  have hb := h.bounds s (List.mem_cons_self ..)
  refine ⟨rfl, hb.1, hb.2, ?_⟩
  refine ⟨(List.nodup_cons.mp h.nodup).2, fun x hx => h.bounds x (List.mem_cons_of_mem s hx), ?_, ?_, ?_⟩
  · cases rem' with
    | nil => exact h.last_zero (List.cons_ne_nil _ _)
    | cons y ys => exact h.step 0 (by simp)
  · intro i hi
    exact h.step (i + 1) (by simpa using hi)
  · intro hne
    have hlast : (s :: rem').getLast (List.cons_ne_nil _ _) = rem'.getLast hne := by
      cases rem' with | nil => exact (hne rfl).elim | cons _ _ => rfl
    rw [← hlast]; exact h.last_zero (List.cons_ne_nil _ _)

private lemma validSLL_zero_eq_nil {cap : ℕ} {nxt rem : List ℕ}
    (h : ValidSLL 0 nxt cap rem) : rem = [] := by
  cases rem with
  | nil => rfl
  | cons s' rem' =>
    have h0 : 0 = s' := h.head_eq
    have hb := h.bounds s' (List.mem_cons_self ..)
    wr_omega

/-- For a valid `HGState`, every slot `s ∈ S.vSlots v` corresponds to an active edge `e = S.incE[s]`
with `v ∈ S.toHGraph.inc e`, and conversely. -/
lemma hg_vSlots_mem_iff {S : HGState} (hV : S.Valid) {v : ℕ} (hv : v < S.capV) (e : ℕ) :
    (∃ s ∈ S.vSlots v, S.incE.getD s 0 = e) ↔ e ∈ S.toHGraph.edges ∧ v ∈ S.toHGraph.inc e := by
  obtain ⟨hdll, _, hprops⟩ := hV.vDLL v hv
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hvs, has⟩ := hprops s hs
    have hb := hdll.bounds s hs
    have hes : s ∈ S.eSlots (S.incE.getD s 0) := ((hV.duality s hb.1 hb.2).mp (hvs.symm ▸ hs)).1
    have he_lt : S.incE.getD s 0 < S.edgeNext := hV.eActive_lt_edgeNext has
    have heE : S.incE.getD s 0 ∈ S.toHGraph.edges := hV.mem_edges_iff.mpr ⟨he_lt, has⟩
    refine ⟨heE, ?_⟩
    rw [hg_mem_inc_iff hV heE]
    exact ⟨s, hes, hvs⟩
  · rintro ⟨heE, hve⟩
    obtain ⟨s, hes, hvs⟩ := (hg_mem_inc_iff hV heE).mp hve
    have he_lt := (hV.mem_edges_iff.mp heE).1
    have he_act := (hV.mem_edges_iff.mp heE).2
    have hSLL := (hV.eSLL e (lt_of_lt_of_le he_lt hV.edgeNext_le)).1 he_act
    have hb := hSLL.1.bounds s hes
    have he_s : S.incE.getD s 0 = e := (hSLL.2.2.2 s hes).1
    have hsv : s ∈ S.vSlots v := by
      rw [← hvs]; exact (hV.duality s hb.1 hb.2).mpr ⟨he_s.symm ▸ hes, he_s.symm ▸ he_act⟩
    exact ⟨s, hsv, he_s⟩

/-- For a valid `HGState` and `v < S.capV`, `(S.vSlots v).length` equals the number of active
hyperedges incident to `v`. -/
lemma hg_vSlots_length_eq_card {S : HGState} (hV : S.Valid) {v : ℕ} (hv : v < S.capV) :
    (S.vSlots v).length = (S.toHGraph.edges.filter fun e => v ∈ S.toHGraph.inc e).card := by
  obtain ⟨hdll, _, hprops⟩ := hV.vDLL v hv
  have hnd : ((S.vSlots v).map fun s => S.incE.getD s 0).Nodup := by
    refine hdll.nodup.map_on fun s₁ hs₁ s₂ hs₂ heq => ?_
    have hv₁ := (hprops s₁ hs₁).1
    have ha₁ := (hprops s₁ hs₁).2
    have hb₁ := hdll.bounds s₁ hs₁
    have hb₂ := hdll.bounds s₂ hs₂
    wr_set e₀ := S.incE.getD s₁ 0
    have he₁ : s₁ ∈ S.eSlots e₀ := ((hV.duality s₁ hb₁.1 hb₁.2).mp (hv₁.symm ▸ hs₁)).1
    have he₂ : s₂ ∈ S.eSlots e₀ := by
      have : S.incE.getD s₂ 0 = e₀ := heq.symm
      rw [← this]
      exact ((hV.duality s₂ hb₂.1 hb₂.2).mp ((hprops s₂ hs₂).1.symm ▸ hs₂)).1
    have he_lt : e₀ < S.capE := lt_of_lt_of_le (hV.eActive_lt_edgeNext ha₁) hV.edgeNext_le
    have hnd_v := ((hV.eSLL e₀ he_lt).1 ha₁).2.2.1
    obtain ⟨i₁, hi₁, h1eq⟩ := List.getElem_of_mem he₁
    obtain ⟨i₂, hi₂, h2eq⟩ := List.getElem_of_mem he₂
    have heq_v : S.incV.getD (S.eSlots e₀)[i₁] 0 = S.incV.getD (S.eSlots e₀)[i₂] 0 := by
      rw [h1eq, h2eq, hv₁, (hprops s₂ hs₂).1]
    have hi_eq : i₁ = i₂ := by
      have hinj := List.nodup_iff_injective_getElem.mp hnd_v
      have hmap : ((S.eSlots e₀).map fun s => S.incV.getD s 0)[i₁]'(by simpa) =
          ((S.eSlots e₀).map fun s => S.incV.getD s 0)[i₂]'(by simpa) := by
        simpa [List.getElem_map] using heq_v
      exact congrArg Fin.val (@hinj ⟨i₁, by simpa⟩ ⟨i₂, by simpa⟩ hmap)
    have h12 : (S.eSlots e₀)[i₁]'hi₁ = (S.eSlots e₀)[i₂]'hi₂ := by subst hi_eq; rfl
    rw [← h1eq, ← h2eq, h12]
  have hset : ((S.vSlots v).map fun s => S.incE.getD s 0).toFinset =
      S.toHGraph.edges.filter fun e => v ∈ S.toHGraph.inc e := by
    ext e
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_filter]
    exact hg_vSlots_mem_iff hV hv e
  rw [← hset, List.toFinset_card_of_nodup hnd, List.length_map]

/-- Sum of `(S.vSlots v).length` over any subset `U ⊆ V(A) \ bd(A)` is at most `∑_{e ∈ A} |V(e)|`. -/
lemma sum_vSlots_internal_le {S : HGState} {A : List ℕ} (hV : S.Valid)
    (hnd : A.Nodup) (hAsub : ∀ e ∈ A, e ∈ S.toHGraph.edges)
    {U : Finset ℕ} (hU : U ⊆ S.toHGraph.edgeVerts A.toFinset \ S.toHGraph.bd A.toFinset) :
    ∑ v ∈ U, (S.vSlots v).length ≤ (A.map fun e => (S.toHGraph.inc e).card).sum := by
  have hAF : A.toFinset ⊆ S.toHGraph.edges := fun e he => hAsub e (List.mem_toFinset.mp he)
  have hsum_eq : (A.map fun e => (S.toHGraph.inc e).card).sum =
      ∑ e ∈ A.toFinset, (S.toHGraph.inc e).card := (List.sum_toFinset _ hnd).symm
  rw [hsum_eq]
  have hle_each : ∀ v ∈ U, (S.vSlots v).length ≤ (A.toFinset.filter fun e => v ∈ S.toHGraph.inc e).card := by
    intro v hvU
    have hvInt := hU hvU
    have hvV : v ∈ S.toHGraph.verts :=
      S.toHGraph.edgeVerts_subset_verts hAF (Finset.mem_sdiff.mp hvInt).1
    obtain ⟨e₀, he₀E, hve₀⟩ := HGraph.mem_verts.mp hvV
    have hv_cap : v < S.capV := by
      obtain ⟨s, hs, hvs⟩ := (hg_mem_inc_iff hV he₀E).mp hve₀
      have hSLL := (hV.eSLL e₀ (lt_of_lt_of_le (hV.mem_edges_iff.mp he₀E).1 hV.edgeNext_le)).1
        (hV.mem_edges_iff.mp he₀E).2
      rw [← hvs]; exact (hSLL.2.2.2 s hs).2
    rw [hg_vSlots_length_eq_card hV hv_cap]
    refine Finset.card_le_card fun e he => ?_
    obtain ⟨heG, hve⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨mem_of_mem_inc_internal hAF hvInt heG hve, hve⟩
  calc ∑ v ∈ U, (S.vSlots v).length
      ≤ ∑ v ∈ U, (A.toFinset.filter fun e => v ∈ S.toHGraph.inc e).card :=
          Finset.sum_le_sum hle_each
    _ = ∑ v ∈ U, ∑ e ∈ A.toFinset, if v ∈ S.toHGraph.inc e then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_filter]
    _ = ∑ e ∈ A.toFinset, ∑ v ∈ U, if v ∈ S.toHGraph.inc e then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ e ∈ A.toFinset, (S.toHGraph.inc e).card := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [← Finset.card_filter]
          exact Finset.card_le_card fun v hv => (Finset.mem_filter.mp hv).2

/-! ## Procedure 1: `tubrMarkArr` -/

/-- Set `mark[arr[i]] := val` for `i = 0 .. len - 1`. Reusable across Lemma 13.7 and Lemma 13.11. -/
wram_def tubrMarkArr (arrP, len, markP, val) {
  i := 0
  while i < len {
    x := mem[arrP + i]
    mem[markP + x] := val
    i := i + 1
  }
  return 0
}

/-- Specification of `tubrMarkArr`: sets `mark'[x] = val` for every `x ∈ arr` and leaves all other
entries of `mark` unchanged. -/
def tubrMarkArrSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (arr, mark, val) args => ⨆ (arrP : ℕ) (markP : ℕ),
    ⌜args = [arrP, arr.length, markP, val] ∧
      (∀ x ∈ arr, x < mark.length) ∧
      arrP + arr.length < 2 ^ w ∧ markP + mark.length < 2 ^ w ∧
      arr.length + 1 < 2 ^ w ∧ val < 2 ^ w⌝ *
    Assn.list arrP arr * Assn.list markP mark
  post := fun (arr, mark, val) args r => ⨆ (arrP : ℕ) (markP : ℕ) (mark' : List ℕ),
    ⌜args = [arrP, arr.length, markP, val] ∧ r = 0 ∧
      mark'.length = mark.length ∧
      (∀ y < mark.length, mark'.getD y 0 = if y ∈ arr then val else mark.getD y 0)⌝ *
    Assn.list arrP arr * Assn.list markP mark'

private structure MarkArrInv (arr mark markC : List ℕ) (val i : ℕ) : Prop where
  hi : i ≤ arr.length
  len : markC.length = mark.length
  vals : ∀ y < mark.length, markC.getD y 0 = if y ∈ arr.take i then val else mark.getD y 0

theorem tubrMarkArr_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some tubrMarkArr) :
    Meets w p f ((tubrMarkArrSpec w).withCost fun x _ => 40 * x.1.length + 30) := by
  sep_enter ⟨arr, mark, val⟩ with hlt harrP hmarkP hlenW hvalW
  sep_step
  sep_while (fun (q : ℕ × List ℕ × ℕ) =>
    (⟨[arrP, arr.length, markP, val, q.1, q.2.2],
      MarkArrInv arr mark q.2.1 val q.1,
      40 * (arr.length - q.1) + 20,
      [Assn.list arrP arr, Assn.list markP q.2.1]⟩ : SInv))
    (fun q => arr.length - q.1)
    from (0, mark, 0)
    with ⟨i, markC, xO⟩
  · have hi_lt : i < arr.length := hcond
    have hlen_c := hinv.len
    have hx_lt : arr[i]'hi_lt < markC.length := by rw [hlen_c]; exact hlt _ (List.getElem_mem hi_lt)
    have hmarkP' : markP + markC.length < 2 ^ w := by rw [hlen_c]; exact hmarkP
    sep_step
    sep_step
    sep_step
    refine ⟨by wr_omega, by rw [List.length_set, hlen_c], fun y hy => ?_⟩
    by_cases hyx : y = arr[i]'hi_lt
    · subst hyx
      have hmem : arr[i]'hi_lt ∈ arr.take (i + 1) := by
        rw [List.take_succ_eq_append_getElem hi_lt]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      rw [hg_getD_set_self hx_lt, ite_eq_left hmem]
    · rw [hg_getD_set_ne (Ne.symm hyx), hinv.vals y hy]
      have hiff : y ∈ arr.take (i + 1) ↔ y ∈ arr.take i := by
        rw [List.take_succ_eq_append_getElem hi_lt, List.mem_append, List.mem_singleton]
        exact ⟨fun h => h.resolve_right hyx, Or.inl⟩
      by_cases hyi : y ∈ arr.take i
      · rw [ite_eq_left hyi, ite_eq_left (hiff.mpr hyi)]
      · rw [ite_eq_right hyi, ite_eq_right (fun h => hyi (hiff.mp h))]
  · have hi_eq : i = arr.length := by have := hinv.hi; wr_omega
    have hvals : ∀ y < mark.length, markC.getD y 0 = if y ∈ arr then val else mark.getD y 0 := by
      intro y hy; have := hinv.vals y hy; rwa [hi_eq, List.take_length] at this
    have hlen_c := hinv.len
    sep_run
  · exact ⟨Nat.zero_le _, rfl, fun y _ => by simp⟩

/-! ## Procedure 2: `tubrBfsScanVert` -/

/-- Scan vertex `v`'s incidence list `vIncHead[v]`; for every incident edge `e2` with `eMark[e2] == 1`,
set `eMark[e2] := 2` and append `e2` to `qBuf[qTail]`. Returns the updated `qTail`. -/
wram_def tubrBfsScanVert (vIncHP, incEP, viNextP, eMarkP, qBufP, v, qTail) {
  s := mem[vIncHP + v]
  while 0 < s {
    e2 := mem[incEP + s]
    mk := mem[eMarkP + e2]
    if mk == 1 {
      mem[eMarkP + e2] := 2
      mem[qBufP + qTail] := e2
      qTail := qTail + 1
    } else {
      qTail := qTail
    }
    s := mem[viNextP + s]
  }
  return qTail
}

/-- Input bundle for `tubrBfsScanVertSpec`. -/
structure BfsScanVertIn where
  S : HGState
  A : List ℕ
  eMark : List ℕ
  qBuf : List ℕ
  v : ℕ
  qTail : ℕ

/-- Postcondition of `tubrBfsScanVertSpec`. -/
structure BfsScanVertPost (I : BfsScanVertIn) (qTail' : ℕ) (eMark' qBuf' : List ℕ) : Prop where
  le_qTail : I.qTail ≤ qTail'
  qTail_le : qTail' ≤ I.A.length
  len_em : eMark'.length = I.S.capE
  len_q : qBuf'.length = I.qBuf.length
  q_pref : qBuf'.take I.qTail = I.qBuf.take I.qTail
  q_nd : (qBuf'.take qTail').Nodup
  q_sub : ∀ e ∈ qBuf'.take qTail', e ∈ I.A
  em_vals : ∀ e < I.S.capE, eMark'.getD e 0 =
    if e ∈ qBuf'.take qTail' then 2 else if e ∈ I.A then 1 else 0
  all_inc : ∀ s ∈ I.S.vSlots I.v, I.S.incE.getD s 0 ∈ I.A →
    I.S.incE.getD s 0 ∈ qBuf'.take qTail'
  only_inc : ∀ e ∈ qBuf'.take qTail', e ∈ I.qBuf.take I.qTail ∨
    ∃ s ∈ I.S.vSlots I.v, I.S.incE.getD s 0 = e

/-- Specification of `tubrBfsScanVert`. -/
def tubrBfsScanVertSpec (w : ℕ) : Spec BfsScanVertIn where
  pre := fun I args => ⨆ (vIncHP : ℕ) (incEP : ℕ) (viNextP : ℕ) (eMarkP : ℕ) (qBufP : ℕ),
    ⌜args = [vIncHP, incEP, viNextP, eMarkP, qBufP, I.v, I.qTail] ∧
      I.S.Valid ∧ I.v < I.S.capV ∧
      I.A.Nodup ∧ (∀ e ∈ I.A, e ∈ I.S.toHGraph.edges) ∧
      I.qTail ≤ I.A.length ∧ I.A.length ≤ I.qBuf.length ∧
      I.eMark.length = I.S.capE ∧
      (I.qBuf.take I.qTail).Nodup ∧
      (∀ e ∈ I.qBuf.take I.qTail, e ∈ I.A) ∧
      (∀ e < I.S.capE, I.eMark.getD e 0 =
        if e ∈ I.qBuf.take I.qTail then 2 else if e ∈ I.A then 1 else 0) ∧
      vIncHP + I.S.capV < 2 ^ w ∧ incEP + I.S.capI < 2 ^ w ∧ viNextP + I.S.capI < 2 ^ w ∧
      eMarkP + I.S.capE < 2 ^ w ∧ qBufP + I.qBuf.length < 2 ^ w ∧
      I.A.length + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list vIncHP I.S.vIncHead * Assn.list incEP I.S.incE * Assn.list viNextP I.S.viNext *
    Assn.list eMarkP I.eMark * Assn.list qBufP I.qBuf
  post := fun I args qTail' =>
    ⨆ (vIncHP : ℕ) (incEP : ℕ) (viNextP : ℕ) (eMarkP : ℕ) (qBufP : ℕ)
      (eMark' : List ℕ) (qBuf' : List ℕ),
    ⌜args = [vIncHP, incEP, viNextP, eMarkP, qBufP, I.v, I.qTail] ∧
      BfsScanVertPost I qTail' eMark' qBuf'⌝ *
    Assn.list vIncHP I.S.vIncHead * Assn.list incEP I.S.incE * Assn.list viNextP I.S.viNext *
    Assn.list eMarkP eMark' * Assn.list qBufP qBuf'

private structure ScanVertInv (I : BfsScanVertIn) (rem : List ℕ) (s qT : ℕ)
    (emC qC : List ℕ) : Prop where
  hsll : ValidSLL s I.S.viNext I.S.incNext rem
  hdrop : ∃ pref, pref ++ rem = I.S.vSlots I.v ∧
    (∀ sl ∈ pref, I.S.incE.getD sl 0 ∈ I.A → I.S.incE.getD sl 0 ∈ qC.take qT) ∧
    (∀ e ∈ qC.take qT, e ∈ I.qBuf.take I.qTail ∨ ∃ sl ∈ pref, I.S.incE.getD sl 0 = e)
  le_qT : I.qTail ≤ qT
  qT_le : qT ≤ I.A.length
  len_em : emC.length = I.S.capE
  len_q : qC.length = I.qBuf.length
  q_pref : qC.take I.qTail = I.qBuf.take I.qTail
  q_nd : (qC.take qT).Nodup
  q_sub : ∀ e ∈ qC.take qT, e ∈ I.A
  em_vals : ∀ e < I.S.capE, emC.getD e 0 =
    if e ∈ qC.take qT then 2 else if e ∈ I.A then 1 else 0

theorem tubrBfsScanVert_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some tubrBfsScanVert) :
    Meets w p f ((tubrBfsScanVertSpec w).withCost fun I _ => 65 * (I.S.vSlots I.v).length + 35) := by
  sep_enter I with hV hv hAnd hAsub hqT_le hA_q hemL hqnd hqsub hemV
    hvIH hincE hviN hemP hqP hAW h2W
  have hvIH_len : I.S.vIncHead.length = I.S.capV := hV.len_vIncHead
  have hincE_len : I.S.incE.length = I.S.capI := hV.len_incE
  have hviN_len : I.S.viNext.length = I.S.capI := hV.len_viNext
  have hvDLL := hV.vDLL I.v hv
  sep_step
  have hs0_g : I.S.vIncHead[I.v]'(by wr_omega) = I.S.vIncHead.getD I.v 0 :=
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  rw [hs0_g] at hs; subst hs
  sep_while (fun (q : ℕ × List ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
    (⟨[vIncHP, incEP, viNextP, eMarkP, qBufP, I.v, q.2.2.1, q.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2],
      ScanVertInv I q.2.1 q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1,
      65 * q.2.1.length + 20,
      [Assn.list vIncHP I.S.vIncHead, Assn.list incEP I.S.incE, Assn.list viNextP I.S.viNext,
       Assn.list eMarkP q.2.2.2.1, Assn.list qBufP q.2.2.2.2.1]⟩ : SInv))
    (fun q => q.2.1.length)
    from (I.S.vIncHead.getD I.v 0, I.S.vSlots I.v, I.qTail, I.eMark, I.qBuf, 0, 0)
    with ⟨s, rem, qT, emC, qC, e2O, mkO⟩
  · have hs_pos : 0 < s := hcond
    have hsll := hinv.hsll
    rcases rem with _ | ⟨s', rem'⟩
    · have := hsll.head_eq; simp at this; wr_omega
    · obtain ⟨rfl, _, hs_lt_iN, hsll'⟩ := validSLL_cons_tail hsll
      have hs_capI : s < I.S.capI := lt_of_lt_of_le hs_lt_iN hV.incNext_le
      obtain ⟨pref, hpref_eq, hpref_all, hpref_only⟩ := hinv.hdrop
      have hs_in_vS : s ∈ I.S.vSlots I.v := by rw [← hpref_eq]; simp
      have ha_s := (hvDLL.2.2 s hs_in_vS).2
      have he2_lt : I.S.incE.getD s 0 < I.S.capE :=
        lt_of_lt_of_le (hV.eActive_lt_edgeNext ha_s) hV.edgeNext_le
      have he2_g : I.S.incE[s]'(by wr_omega) = I.S.incE.getD s 0 :=
        (List.getD_eq_getElem _ _ (by wr_omega)).symm
      sep_step; rw [he2_g] at he2; subst he2
      have hlen_em := hinv.len_em; have hlen_q := hinv.len_q
      have hemP' : eMarkP + emC.length < 2 ^ w := by rw [hlen_em]; exact hemP
      have hqP' : qBufP + qC.length < 2 ^ w := by rw [hlen_q]; exact hqP
      have hmk_g : emC[I.S.incE.getD s 0]'(by wr_omega) = emC.getD (I.S.incE.getD s 0) 0 :=
        (List.getD_eq_getElem _ _ (by wr_omega)).symm
      sep_step; rw [hmk_g] at hmk; subst hmk
      wr_set e2 := I.S.incE.getD s 0
      sep_step
      · -- Branch `emC.getD e2 0 = 1`: `e2 ∈ I.A` and `e2 ∉ qC.take qT`!
        have he2_notQ : e2 ∉ qC.take qT := by
          intro hm; have := hinv.em_vals e2 he2_lt; rw [ite_eq_left hm] at this; wr_omega
        have he2_inA : e2 ∈ I.A := by
          by_contra hnot
          have := hinv.em_vals e2 he2_lt
          rw [ite_eq_right he2_notQ, ite_eq_right hnot] at this; wr_omega
        -- Since `qC.take qT ⊆ I.A`, `e2 ∈ I.A \ qC.take qT`, and both are nodup, `qT < I.A.length`!
        have hqT_lt_A : qT < I.A.length := by
          have hss : (qC.take qT).toFinset ⊂ I.A.toFinset := by
            rw [Finset.ssubset_iff_of_subset (fun x hx => List.mem_toFinset.mpr (hinv.q_sub x (List.mem_toFinset.mp hx)))]
            exact ⟨e2, List.mem_toFinset.mpr he2_inA, fun hm => he2_notQ (List.mem_toFinset.mp hm)⟩
          have hlt := Finset.card_lt_card hss
          rw [List.toFinset_card_of_nodup hinv.q_nd, List.toFinset_card_of_nodup hAnd,
            List.length_take, Nat.min_eq_left (by wr_omega)] at hlt
          exact hlt
        have hqT_lt_q : qT < qC.length := by wr_omega
        sep_step; sep_step; sep_step; sep_step; sep_step
        have hviN_g : I.S.viNext[s]'(by wr_omega) = I.S.viNext.getD s 0 :=
          (List.getD_eq_getElem _ _ (by wr_omega)).symm
        sep_step; rw [hviN_g]
        sep_exists (I.S.viNext.getD s 0, rem', qT + 1, emC.set e2 2, qC.set qT e2, e2, emC.getD e2 0)
        have htake_new : (qC.set qT e2).take (qT + 1) = qC.take qT ++ [e2] := by
          rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; wr_omega),
            List.take_set_of_le (le_refl qT), List.getElem_set_self]
        have hle_qT := hinv.le_qT
        refine ⟨hsll', ⟨pref ++ [s], by rw [List.append_assoc]; simpa using hpref_eq, ?_, ?_⟩,
          by wr_omega, by wr_omega, by rw [List.length_set, hlen_em], by rw [List.length_set, hlen_q],
          by rw [List.take_set_of_le hinv.le_qT, hinv.q_pref],
          by rw [htake_new, List.nodup_append]; exact ⟨hinv.q_nd, List.nodup_singleton e2, fun a ha b hb heq => by simp at hb; subst hb; subst heq; exact he2_notQ ha⟩,
          fun e he => by rw [htake_new, List.mem_append, List.mem_singleton] at he; rcases he with h | rfl; exact hinv.q_sub e h; exact he2_inA,
          fun e he => ?_⟩
        · intro sl hsl hslA
          rw [htake_new, List.mem_append, List.mem_singleton]
          rw [List.mem_append, List.mem_singleton] at hsl
          rcases hsl with h | rfl
          · exact Or.inl (hpref_all sl h hslA)
          · exact Or.inr rfl
        · intro e he
          rw [htake_new, List.mem_append, List.mem_singleton] at he
          rcases he with h | rfl
          · rcases hpref_only e h with h1 | ⟨sl, hsl, hEq⟩
            · exact Or.inl h1
            · exact Or.inr ⟨sl, List.mem_append_left _ hsl, hEq⟩
          · exact Or.inr ⟨s, List.mem_append_right _ (List.mem_singleton_self s), rfl⟩
        · by_cases hee : e = e2
          · subst hee
            have hmem : e2 ∈ (qC.set qT e2).take (qT + 1) := by rw [htake_new]; exact List.mem_append_right _ (List.mem_singleton_self _)
            rw [hg_getD_set_self (by wr_omega), ite_eq_left hmem]
          · rw [hg_getD_set_ne (Ne.symm hee), hinv.em_vals e he]
            have hiff : e ∈ (qC.set qT e2).take (qT + 1) ↔ e ∈ qC.take qT := by
              rw [htake_new, List.mem_append, List.mem_singleton]; exact ⟨fun h => h.resolve_right hee, Or.inl⟩
            by_cases hm : e ∈ qC.take qT
            · rw [ite_eq_left hm, ite_eq_left (hiff.mpr hm)]
            · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hiff.mp h))]
      · -- Branch `emC.getD e2 0 ≠ 1`: either `e2 ∈ qC.take qT` or `e2 ∉ I.A`!
        have he2_done : e2 ∈ I.A → e2 ∈ qC.take qT := fun he2A => by
          by_contra hnot
          have := hinv.em_vals e2 he2_lt
          rw [ite_eq_right hnot, ite_eq_left he2A] at this
          exact hcond_1 this
        sep_step
        have hviN_g : I.S.viNext[s]'(by wr_omega) = I.S.viNext.getD s 0 :=
          (List.getD_eq_getElem _ _ (by wr_omega)).symm
        sep_step; rw [hviN_g]
        sep_exists (I.S.viNext.getD s 0, rem', qT, emC, qC, e2, emC.getD e2 0)
        refine ⟨hsll', ⟨pref ++ [s], by rw [List.append_assoc]; simpa using hpref_eq, ?_, ?_⟩,
          hinv.le_qT, hinv.qT_le, hlen_em, hlen_q, hinv.q_pref, hinv.q_nd, hinv.q_sub, hinv.em_vals⟩
        · intro sl hsl hslA
          rw [List.mem_append, List.mem_singleton] at hsl
          rcases hsl with h | rfl
          · exact hpref_all sl h hslA
          · exact he2_done hslA
        · intro e he
          rcases hpref_only e he with h1 | ⟨sl, hsl, hEq⟩
          · exact Or.inl h1
          · exact Or.inr ⟨sl, List.mem_append_left _ hsl, hEq⟩
  · have hs0 : s = 0 := by wr_omega
    have hrem_nil : rem = [] := validSLL_zero_eq_nil (hs0 ▸ hinv.hsll)
    obtain ⟨pref, hpref_eq, hpref_all, hpref_only⟩ := hinv.hdrop
    rw [hrem_nil, List.append_nil] at hpref_eq
    subst hpref_eq
    have hPost : BfsScanVertPost I qT emC qC :=
      ⟨hinv.le_qT, hinv.qT_le, hinv.len_em, hinv.len_q, hinv.q_pref, hinv.q_nd,
       hinv.q_sub, hinv.em_vals, hpref_all, hpref_only⟩
    sep_run
  · exact ⟨hvDLL.1.toValidSLL, ⟨[], rfl, fun _ h => by simp at h, fun e he => Or.inl he⟩,
      le_refl _, hqT_le, hemL, rfl, rfl, hqnd, hqsub, hemV⟩

/-! ## Procedure 3: `tubrBfsExpandEdge` -/

/-- Potential: remaining BFS work over all still-unmarked (`vMark[v] = 0`) internal vertices `v ∈ V(A) \ bd(A)`. -/
def bfsVertWork (S : HGState) (A : List ℕ) (vMark : List ℕ) : ℕ :=
  ∑ v ∈ (S.toHGraph.edgeVerts A.toFinset \ S.toHGraph.bd A.toFinset).filter
      (fun v => vMark.getD v 0 = 0),
    (65 * (S.vSlots v).length + 35)

/-- Setting `vMark[v] := 1` for an unmarked internal vertex `v` drops `bfsVertWork` by exactly
`65 * (S.vSlots v).length + 35`. -/
lemma bfsVertWork_set_one {S : HGState} {A vMark : List ℕ} {v : ℕ}
    (hvInt : v ∈ S.toHGraph.edgeVerts A.toFinset \ S.toHGraph.bd A.toFinset)
    (hvLt : v < vMark.length) (hv0 : vMark.getD v 0 = 0) :
    bfsVertWork S A (vMark.set v 1) + (65 * (S.vSlots v).length + 35) = bfsVertWork S A vMark := by
  unfold bfsVertWork
  wr_set F0 := (S.toHGraph.edgeVerts A.toFinset \ S.toHGraph.bd A.toFinset).filter
      (fun u => vMark.getD u 0 = 0)
  wr_set F1 := (S.toHGraph.edgeVerts A.toFinset \ S.toHGraph.bd A.toFinset).filter
      (fun u => (vMark.set v 1).getD u 0 = 0)
  have hv_in : v ∈ F0 := Finset.mem_filter.mpr ⟨hvInt, hv0⟩
  have hF1_eq : F1 = F0.erase v := by
    ext u
    simp only [F1, F0, Finset.mem_filter, Finset.mem_erase]
    by_cases huv : u = v
    · subst huv
      have h1 : (vMark.set u 1).getD u 0 = 1 := hg_getD_set_self hvLt
      exact ⟨fun h => by wr_omega, fun h => (h.1 rfl).elim⟩
    · have h1 : (vMark.set v 1).getD u 0 = vMark.getD u 0 := hg_getD_set_ne (Ne.symm huv)
      exact ⟨fun h => ⟨huv, h.1, h1 ▸ h.2⟩, fun h => ⟨h.2.1, h1.symm ▸ h.2.2⟩⟩
  rw [hF1_eq, Finset.sum_erase_add _ _ hv_in]

/-- Initial `bfsVertWork` is bounded by `100 * sumInc(A)`. -/
lemma bfsVertWork_le_sumInc {S : HGState} {A vMark : List ℕ}
    (hV : S.Valid) (hnd : A.Nodup) (hAsub : ∀ e ∈ A, e ∈ S.toHGraph.edges) :
    bfsVertWork S A vMark ≤ 100 * (A.map fun e => (S.toHGraph.inc e).card).sum := by
  unfold bfsVertWork
  wr_set U := (S.toHGraph.edgeVerts A.toFinset \ S.toHGraph.bd A.toFinset).filter
      (fun v => vMark.getD v 0 = 0)
  have hUsub : U ⊆ S.toHGraph.edgeVerts A.toFinset \ S.toHGraph.bd A.toFinset := Finset.filter_subset _ _
  have hsum_v := sum_vSlots_internal_le hV hnd hAsub hUsub
  have hcard_U : U.card ≤ (A.map fun e => (S.toHGraph.inc e).card).sum := by
    have h1 : U.card ≤ (S.toHGraph.edgeVerts A.toFinset).card :=
      Finset.card_le_card (hUsub.trans Finset.sdiff_subset)
    have h2 : (S.toHGraph.edgeVerts A.toFinset).card ≤ (A.map fun e => (S.toHGraph.inc e).card).sum := by
      rw [← List.sum_toFinset _ hnd]
      exact Finset.card_biUnion_le
    exact le_trans h1 h2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
  wr_omega

/-- Expand an edge `e ∈ A`: scan `eIncHead[e]`, and for each unvisited internal vertex `v`
(`vMark[v] == 0`), mark `vMark[v] := 1` and scan `v`'s incidence list via `scanVertP`. -/
wram_def tubrBfsExpandEdge (scanVertP : ℕ)
    (eIncHP, incVP, eiNextP, vIncHP, incEP, viNextP, vMarkP, eMarkP, qBufP, e, qTail) {
  s := mem[eIncHP + e]
  while 0 < s {
    v := mem[incVP + s]
    vm := mem[vMarkP + v]
    if vm == 0 {
      mem[vMarkP + v] := 1
      qTail := scanVertP(vIncHP, incEP, viNextP, eMarkP, qBufP, v, qTail)
    } else {
      qTail := qTail
    }
    s := mem[eiNextP + s]
  }
  return qTail
}

/-- Input bundle for `tubrBfsExpandEdgeSpec`. -/
structure BfsExpandIn where
  S : HGState
  A : List ℕ
  vMark : List ℕ
  eMark : List ℕ
  qBuf : List ℕ
  e : ℕ
  qTail : ℕ

/-- Postcondition of `tubrBfsExpandEdgeSpec`. -/
structure BfsExpandPost (I : BfsExpandIn) (qTail' : ℕ) (vMark' eMark' qBuf' : List ℕ) : Prop where
  le_qTail : I.qTail ≤ qTail'
  qTail_le : qTail' ≤ I.A.length
  len_vm : vMark'.length = I.S.capV
  len_em : eMark'.length = I.S.capE
  len_q : qBuf'.length = I.qBuf.length
  q_pref : qBuf'.take I.qTail = I.qBuf.take I.qTail
  q_nd : (qBuf'.take qTail').Nodup
  q_sub : ∀ x ∈ qBuf'.take qTail', x ∈ I.A
  em_vals : ∀ x < I.S.capE, eMark'.getD x 0 =
    if x ∈ qBuf'.take qTail' then 2 else if x ∈ I.A then 1 else 0
  vm_bd : ∀ v < I.S.capV, v ∈ I.S.toHGraph.bd I.A.toFinset → vMark'.getD v 0 = 2
  vm_out : ∀ v < I.S.capV, v ∉ I.S.toHGraph.edgeVerts I.A.toFinset → vMark'.getD v 0 = 0
  vm_mono : ∀ v < I.S.capV, I.vMark.getD v 0 = 1 → vMark'.getD v 0 = 1
  vm_int_le : ∀ v < I.S.capV, v ∈ I.S.toHGraph.edgeVerts I.A.toFinset \ I.S.toHGraph.bd I.A.toFinset →
    vMark'.getD v 0 = 0 ∨ vMark'.getD v 0 = 1
  /-- Every internal vertex `v ∈ inc(e) \ bd(A)` is now marked `1`, and every edge `e2 ∈ A`
  sharing an internal vertex `v ∈ inc(e) \ bd(A)` that was unmarked (`vMark[v] = 0`) is now in `qBuf'[0..qTail'-1]`! -/
  vm_inc : ∀ v ∈ I.S.toHGraph.inc I.e, v ∉ I.S.toHGraph.bd I.A.toFinset → vMark'.getD v 0 = 1
  vm_closed : ∀ v < I.S.capV, v ∈ I.S.toHGraph.edgeVerts I.A.toFinset \ I.S.toHGraph.bd I.A.toFinset →
    vMark'.getD v 0 = 1 → ∀ x ∈ I.A, v ∈ I.S.toHGraph.inc x → x ∈ qBuf'.take qTail'
  /-- Every newly enqueued edge is reachable from `I.e` in `intAdj`. -/
  only_reach : ∀ x ∈ qBuf'.take qTail', x ∈ I.qBuf.take I.qTail ∨
    (I.S.toHGraph.intAdj I.A.toFinset).Reachable I.e x
  work_le : bfsVertWork I.S I.A vMark' ≤ bfsVertWork I.S I.A I.vMark

/-- Specification of `tubrBfsExpandEdge`, parameterized by the amortized drop in `bfsVertWork`. -/
def tubrBfsExpandEdgeSpec (w : ℕ) : Spec BfsExpandIn where
  pre := fun I args =>
    ⨆ (eIncHP : ℕ) (incVP : ℕ) (eiNextP : ℕ) (vIncHP : ℕ) (incEP : ℕ) (viNextP : ℕ)
      (vMarkP : ℕ) (eMarkP : ℕ) (qBufP : ℕ),
    ⌜args = [eIncHP, incVP, eiNextP, vIncHP, incEP, viNextP, vMarkP, eMarkP, qBufP, I.e, I.qTail] ∧
      I.S.Valid ∧ I.A.Nodup ∧ (∀ x ∈ I.A, x ∈ I.S.toHGraph.edges) ∧ I.e ∈ I.A ∧
      I.qTail ≤ I.A.length ∧ I.A.length ≤ I.qBuf.length ∧
      I.vMark.length = I.S.capV ∧ I.eMark.length = I.S.capE ∧
      (I.qBuf.take I.qTail).Nodup ∧
      (∀ x ∈ I.qBuf.take I.qTail, x ∈ I.A) ∧
      (∀ x < I.S.capE, I.eMark.getD x 0 =
        if x ∈ I.qBuf.take I.qTail then 2 else if x ∈ I.A then 1 else 0) ∧
      (∀ v < I.S.capV, v ∈ I.S.toHGraph.bd I.A.toFinset → I.vMark.getD v 0 = 2) ∧
      (∀ v < I.S.capV, v ∉ I.S.toHGraph.edgeVerts I.A.toFinset → I.vMark.getD v 0 = 0) ∧
      (∀ v < I.S.capV, v ∈ I.S.toHGraph.edgeVerts I.A.toFinset \ I.S.toHGraph.bd I.A.toFinset →
        I.vMark.getD v 0 = 0 ∨ I.vMark.getD v 0 = 1) ∧
      (∀ v < I.S.capV, v ∈ I.S.toHGraph.edgeVerts I.A.toFinset \ I.S.toHGraph.bd I.A.toFinset →
        I.vMark.getD v 0 = 1 → ∀ x ∈ I.A, v ∈ I.S.toHGraph.inc x → x ∈ I.qBuf.take I.qTail) ∧
      eIncHP + I.S.capE < 2 ^ w ∧ incVP + I.S.capI < 2 ^ w ∧ eiNextP + I.S.capI < 2 ^ w ∧
      vIncHP + I.S.capV < 2 ^ w ∧ incEP + I.S.capI < 2 ^ w ∧ viNextP + I.S.capI < 2 ^ w ∧
      vMarkP + I.S.capV < 2 ^ w ∧ eMarkP + I.S.capE < 2 ^ w ∧ qBufP + I.qBuf.length < 2 ^ w ∧
      I.A.length + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list eIncHP I.S.eIncHead * Assn.list incVP I.S.incV * Assn.list eiNextP I.S.eiNext *
    Assn.list vIncHP I.S.vIncHead * Assn.list incEP I.S.incE * Assn.list viNextP I.S.viNext *
    Assn.list vMarkP I.vMark * Assn.list eMarkP I.eMark * Assn.list qBufP I.qBuf
  post := fun I args qTail' =>
    ⨆ (eIncHP : ℕ) (incVP : ℕ) (eiNextP : ℕ) (vIncHP : ℕ) (incEP : ℕ) (viNextP : ℕ)
      (vMarkP : ℕ) (eMarkP : ℕ) (qBufP : ℕ)
      (vMark' : List ℕ) (eMark' : List ℕ) (qBuf' : List ℕ),
    ⌜args = [eIncHP, incVP, eiNextP, vIncHP, incEP, viNextP, vMarkP, eMarkP, qBufP, I.e, I.qTail] ∧
      BfsExpandPost I qTail' vMark' eMark' qBuf'⌝ *
    Assn.list eIncHP I.S.eIncHead * Assn.list incVP I.S.incV * Assn.list eiNextP I.S.eiNext *
    Assn.list vIncHP I.S.vIncHead * Assn.list incEP I.S.incE * Assn.list viNextP I.S.viNext *
    Assn.list vMarkP vMark' * Assn.list eMarkP eMark' * Assn.list qBufP qBuf'

private structure ExpandEdgeInv (I : BfsExpandIn) (rem : List ℕ) (s qT : ℕ)
    (vmC emC qC : List ℕ) : Prop where
  hsll : ValidSLL s I.S.eiNext I.S.incNext rem
  hdrop : ∃ pref, pref ++ rem = I.S.eSlots I.e ∧
    ∀ sl ∈ pref, I.S.incV.getD sl 0 ∉ I.S.toHGraph.bd I.A.toFinset → vmC.getD (I.S.incV.getD sl 0) 0 = 1
  le_qT : I.qTail ≤ qT
  qT_le : qT ≤ I.A.length
  len_vm : vmC.length = I.S.capV
  len_em : emC.length = I.S.capE
  len_q : qC.length = I.qBuf.length
  q_pref : qC.take I.qTail = I.qBuf.take I.qTail
  q_nd : (qC.take qT).Nodup
  q_sub : ∀ x ∈ qC.take qT, x ∈ I.A
  em_vals : ∀ x < I.S.capE, emC.getD x 0 =
    if x ∈ qC.take qT then 2 else if x ∈ I.A then 1 else 0
  vm_bd : ∀ v < I.S.capV, v ∈ I.S.toHGraph.bd I.A.toFinset → vmC.getD v 0 = 2
  vm_out : ∀ v < I.S.capV, v ∉ I.S.toHGraph.edgeVerts I.A.toFinset → vmC.getD v 0 = 0
  vm_mono : ∀ v < I.S.capV, I.vMark.getD v 0 = 1 → vmC.getD v 0 = 1
  vm_int_le : ∀ v < I.S.capV, v ∈ I.S.toHGraph.edgeVerts I.A.toFinset \ I.S.toHGraph.bd I.A.toFinset →
    vmC.getD v 0 = 0 ∨ vmC.getD v 0 = 1
  vm_closed : ∀ v < I.S.capV, v ∈ I.S.toHGraph.edgeVerts I.A.toFinset \ I.S.toHGraph.bd I.A.toFinset →
    vmC.getD v 0 = 1 → ∀ x ∈ I.A, v ∈ I.S.toHGraph.inc x → x ∈ qC.take qT
  only_reach : ∀ x ∈ qC.take qT, x ∈ I.qBuf.take I.qTail ∨ (I.S.toHGraph.intAdj I.A.toFinset).Reachable I.e x
  work_le : bfsVertWork I.S I.A vmC ≤ bfsVertWork I.S I.A I.vMark

/-- The spec `tubrBfsExpandEdgeSpec` with credits: the pre also holds
`Assn.credits (bfsVertWork I.S I.A I.vMark)` and the post holds
`Assn.credits (bfsVertWork I.S I.A vMark')`. The work of the vertices that the call marks is paid
by the difference of the credits, so the cost of one call depends only on the hyperedge `I.e`, and
the credits add up along the search loop of `tubrCheckIntConn`. -/
def tubrBfsExpandEdgeAmortSpec (w : ℕ) : Spec BfsExpandIn where
  pre := fun I args =>
    (tubrBfsExpandEdgeSpec w).pre I args * Assn.credits (bfsVertWork I.S I.A I.vMark)
  post := fun I args qTail' =>
    ⨆ (eIncHP : ℕ) (incVP : ℕ) (eiNextP : ℕ) (vIncHP : ℕ) (incEP : ℕ) (viNextP : ℕ)
      (vMarkP : ℕ) (eMarkP : ℕ) (qBufP : ℕ)
      (vMark' : List ℕ) (eMark' : List ℕ) (qBuf' : List ℕ),
    ⌜args = [eIncHP, incVP, eiNextP, vIncHP, incEP, viNextP, vMarkP, eMarkP, qBufP, I.e, I.qTail] ∧
      BfsExpandPost I qTail' vMark' eMark' qBuf'⌝ *
    Assn.list eIncHP I.S.eIncHead * Assn.list incVP I.S.incV * Assn.list eiNextP I.S.eiNext *
    Assn.list vIncHP I.S.vIncHead * Assn.list incEP I.S.incE * Assn.list viNextP I.S.viNext *
    Assn.list vMarkP vMark' * Assn.list eMarkP eMark' * Assn.list qBufP qBuf' *
    Assn.credits (bfsVertWork I.S I.A vMark')

set_option maxHeartbeats 800000 in
theorem tubrBfsExpandEdge_meets {w : ℕ} {p : Program} {f scanVertP : ℕ}
    (hp : p.procs[f]? = some (tubrBfsExpandEdge scanVertP))
    (hSV : Meets w p scanVertP ((tubrBfsScanVertSpec w).withCost fun I _ => 65 * (I.S.vSlots I.v).length + 35)) :
    Meets w p f ((tubrBfsExpandEdgeAmortSpec w).withCost fun I _ =>
      80 * (I.S.toHGraph.inc I.e).card + 45) := by
  unfold tubrBfsExpandEdgeAmortSpec tubrBfsExpandEdgeSpec
  sep_enter I with hV hAnd hAsub heA hqT_le hA_q hvmL hemL hqnd hqsub hemV hvmBd hvmOut hvmInt hvmCls
    heIH hincV heiN hvIH hincE hviN hvmP hemP hqP hAW h2W
  have heE : I.e ∈ I.S.toHGraph.edges := hAsub I.e heA
  have he_lt := (hV.mem_edges_iff.mp heE).1
  have he_act := (hV.mem_edges_iff.mp heE).2
  have he_cap : I.e < I.S.capE := lt_of_lt_of_le he_lt hV.edgeNext_le
  have hSLL := (hV.eSLL I.e he_cap).1 he_act
  have hlen_eIH : I.S.eIncHead.length = I.S.capE := hV.len_eIncHead
  have hlen_incV : I.S.incV.length = I.S.capI := hV.len_incV
  have hlen_eiN : I.S.eiNext.length = I.S.capI := hV.len_eiNext
  have hcard_eSlots : (I.S.eSlots I.e).length = (I.S.toHGraph.inc I.e).card := by
    have hinc_eq : I.S.toHGraph.inc I.e = ((I.S.eSlots I.e).map fun s => I.S.incV.getD s 0).toFinset := by
      ext v; rw [hg_mem_inc_iff hV heE]; simp
    rw [hinc_eq, List.toFinset_card_of_nodup hSLL.2.2.1, List.length_map]
  sep_step
  have hs0_g : I.S.eIncHead[I.e]'(by wr_omega) = I.S.eIncHead.getD I.e 0 :=
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  rw [hs0_g] at hs; subst hs
  sep_while (fun (q : ℕ × List ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
    (⟨[eIncHP, incVP, eiNextP, vIncHP, incEP, viNextP, vMarkP, eMarkP, qBufP, I.e,
       q.2.2.1, q.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2],
      ExpandEdgeInv I q.2.1 q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1,
      80 * q.2.1.length + bfsVertWork I.S I.A q.2.2.2.1 + 25,
      [Assn.list eIncHP I.S.eIncHead, Assn.list incVP I.S.incV, Assn.list eiNextP I.S.eiNext,
       Assn.list vIncHP I.S.vIncHead, Assn.list incEP I.S.incE, Assn.list viNextP I.S.viNext,
       Assn.list vMarkP q.2.2.2.1, Assn.list eMarkP q.2.2.2.2.1, Assn.list qBufP q.2.2.2.2.2.1]⟩ : SInv))
    (fun q => q.2.1.length)
    from (I.S.eIncHead.getD I.e 0, I.S.eSlots I.e, I.qTail, I.vMark, I.eMark, I.qBuf, 0, 0)
    with ⟨s, rem, qT, vmC, emC, qC, vO, vmO⟩
  · have hs_pos : 0 < s := hcond
    rcases rem with _ | ⟨s', rem'⟩
    · have := hinv.hsll.head_eq; simp at this; wr_omega
    · obtain ⟨rfl, _, hs_lt_iN, hsll'⟩ := validSLL_cons_tail hinv.hsll
      have hs_capI : s < I.S.capI := lt_of_lt_of_le hs_lt_iN hV.incNext_le
      obtain ⟨pref, hpref_eq, hpref_vm⟩ := hinv.hdrop
      have hs_in_eS : s ∈ I.S.eSlots I.e := by rw [← hpref_eq]; simp
      have hv_cap : I.S.incV.getD s 0 < I.S.capV := (hSLL.2.2.2 s hs_in_eS).2
      have hv_inc : I.S.incV.getD s 0 ∈ I.S.toHGraph.inc I.e :=
        (hg_mem_inc_iff hV heE).mpr ⟨s, hs_in_eS, rfl⟩
      have hv_ev : I.S.incV.getD s 0 ∈ I.S.toHGraph.edgeVerts I.A.toFinset :=
        HGraph.mem_edgeVerts.mpr ⟨I.e, List.mem_toFinset.mpr heA, hv_inc⟩
      have hlen_vm := hinv.len_vm; have hlen_em := hinv.len_em; have hlen_q := hinv.len_q
      have hvmP' : vMarkP + vmC.length < 2 ^ w := by rw [hlen_vm]; exact hvmP
      have hv_g : I.S.incV[s]'(by wr_omega) = I.S.incV.getD s 0 :=
        (List.getD_eq_getElem _ _ (by wr_omega)).symm
      sep_step; rw [hv_g] at hv; subst hv
      wr_set v := I.S.incV.getD s 0
      have hvm_g : vmC[v]'(by wr_omega) = vmC.getD v 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
      sep_step; rw [hvm_g] at *
      sep_step
      · -- Branch `vmC.getD v 0 = 0`: `v ∉ bd(A)`, so `v` is an unvisited internal vertex!
        have hv_notBd : v ∉ I.S.toHGraph.bd I.A.toFinset := fun hbd => by
          have := hinv.vm_bd v hv_cap hbd; wr_omega
        have hvInt : v ∈ I.S.toHGraph.edgeVerts I.A.toFinset \ I.S.toHGraph.bd I.A.toFinset :=
          Finset.mem_sdiff.mpr ⟨hv_ev, hv_notBd⟩
        have hdrop_w := bfsVertWork_set_one hvInt (by wr_omega) hcond_1
        sep_step; sep_step -- mem[vMarkP + v] := 1
        have hqP' : qBufP + qC.length < 2 ^ w := by rw [hlen_q]; exact hqP
        have hA_q' : I.A.length ≤ qC.length := by wr_omega
        have hqT_le_c := hinv.qT_le
        have hq_nd_c := hinv.q_nd; have hq_sub_c := hinv.q_sub; have hem_vals_c := hinv.em_vals
        sep_step from (BfsScanVertIn.mk I.S I.A emC qC v qT)
        have hSVp : BfsScanVertPost (BfsScanVertIn.mk I.S I.A emC qC v qT) qTail eMark' qBuf' := by assumption
        have heiN_g : I.S.eiNext[s]'(by wr_omega) = I.S.eiNext.getD s 0 :=
          (List.getD_eq_getElem _ _ (by wr_omega)).symm
        sep_step; rw [heiN_g]
        have hq_mono : ∀ x ∈ qC.take qT, x ∈ qBuf'.take qTail := fun x hx => by
          have h1 : (qBuf'.take qTail).take qT = qC.take qT := by
            rw [List.take_take, Nat.min_eq_left hSVp.le_qTail, hSVp.q_pref]
          rw [← h1] at hx; exact List.mem_of_mem_take hx
        have hq_pref_new : qBuf'.take I.qTail = I.qBuf.take I.qTail := by
          have h1 : (qBuf'.take qT).take I.qTail = qBuf'.take I.qTail := by
            rw [List.take_take, Nat.min_eq_left hinv.le_qT]
          have h2 : (qC.take qT).take I.qTail = qC.take I.qTail := by
            rw [List.take_take, Nat.min_eq_left hinv.le_qT]
          rw [← h1, hSVp.q_pref, h2, hinv.q_pref]
        sep_exists (I.S.eiNext.getD s 0, rem', qTail, vmC.set v 1, eMark', qBuf', v, vmC.getD v 0)
        refine ⟨hsll', ⟨pref ++ [s], by rw [List.append_assoc]; simpa using hpref_eq, ?_⟩,
          le_trans hinv.le_qT hSVp.le_qTail, hSVp.qTail_le,
          by rw [List.length_set, hlen_vm], hSVp.len_em, hSVp.len_q.trans hlen_q,
          hq_pref_new,
          hSVp.q_nd, hSVp.q_sub, hSVp.em_vals, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro sl hsl hnotBd
          rw [List.mem_append, List.mem_singleton] at hsl
          rcases hsl with h | rfl
          · by_cases heq : I.S.incV.getD sl 0 = v
            · rw [heq, hg_getD_set_self (by wr_omega)]
            · rw [hg_getD_set_ne (Ne.symm heq)]; exact hpref_vm sl h hnotBd
          · exact hg_getD_set_self (by wr_omega)
        · intro u hu hbd
          have hne : u ≠ v := fun h => hv_notBd (h ▸ hbd)
          rw [hg_getD_set_ne (Ne.symm hne)]; exact hinv.vm_bd u hu hbd
        · intro u hu hout
          have hne : u ≠ v := fun h => hout (h ▸ hv_ev)
          rw [hg_getD_set_ne (Ne.symm hne)]; exact hinv.vm_out u hu hout
        · intro u hu h1
          by_cases huv : u = v
          · subst huv; exact hg_getD_set_self (by wr_omega)
          · rw [hg_getD_set_ne (Ne.symm huv)]; exact hinv.vm_mono u hu h1
        · intro u hu huInt
          by_cases huv : u = v
          · subst huv; exact Or.inr (hg_getD_set_self (by wr_omega))
          · rw [hg_getD_set_ne (Ne.symm huv)]; exact hinv.vm_int_le u hu huInt
        · intro u hu huInt hu1 x hxA hux
          by_cases huv : u = v
          · subst huv
            obtain ⟨sl, hsl, hslE⟩ := (hg_vSlots_mem_iff hV hv_cap x).mpr ⟨hAsub x hxA, hux⟩
            exact hslE ▸ hSVp.all_inc sl hsl (hslE.symm ▸ hxA)
          · rw [hg_getD_set_ne (Ne.symm huv)] at hu1
            exact hq_mono x (hinv.vm_closed u hu huInt hu1 x hxA hux)
        · intro x hx
          rcases hSVp.only_inc x hx with h1 | ⟨sl, hsl, hslE⟩
          · exact hinv.only_reach x h1
          · by_cases hxe : x = I.e
            · subst hxe; exact Or.inr (SimpleGraph.Reachable.refl _)
            · right
              have hx_inc : v ∈ I.S.toHGraph.inc x :=
                ((hg_vSlots_mem_iff hV hv_cap x).mp ⟨sl, hsl, hslE⟩).2
              exact SimpleGraph.Adj.reachable
                ⟨Ne.symm hxe, List.mem_toFinset.mpr heA, List.mem_toFinset.mpr (hSVp.q_sub x hx),
                  v, hvInt, hv_inc, hx_inc⟩
        · have := hinv.work_le; wr_omega
      · -- Branch `vmC.getD v 0 ≠ 0`: either `v ∈ bd(A)` (`vm = 2`) or already visited internal (`vm = 1`)!
        sep_step
        have heiN_g : I.S.eiNext[s]'(by wr_omega) = I.S.eiNext.getD s 0 :=
          (List.getD_eq_getElem _ _ (by wr_omega)).symm
        sep_step; rw [heiN_g]
        sep_exists (I.S.eiNext.getD s 0, rem', qT, vmC, emC, qC, v, vmC.getD v 0)
        refine ⟨hsll', ⟨pref ++ [s], by rw [List.append_assoc]; simpa using hpref_eq, ?_⟩,
          hinv.le_qT, hinv.qT_le, hlen_vm, hlen_em, hlen_q, hinv.q_pref, hinv.q_nd, hinv.q_sub,
          hinv.em_vals, hinv.vm_bd, hinv.vm_out, hinv.vm_mono, hinv.vm_int_le, hinv.vm_closed,
          hinv.only_reach, hinv.work_le⟩
        intro sl hsl hnotBd
        rw [List.mem_append, List.mem_singleton] at hsl
        rcases hsl with h | rfl
        · exact hpref_vm sl h hnotBd
        · rcases hinv.vm_int_le v hv_cap (Finset.mem_sdiff.mpr ⟨hv_ev, hnotBd⟩) with h0 | h1
          · exact (hcond_1 h0).elim
          · exact h1
  · have hs0 : s = 0 := by wr_omega
    have hrem_nil : rem = [] := validSLL_zero_eq_nil (hs0 ▸ hinv.hsll)
    obtain ⟨pref, hpref_eq, hpref_vm⟩ := hinv.hdrop
    rw [hrem_nil, List.append_nil] at hpref_eq
    subst hpref_eq
    have hvm_inc : ∀ v ∈ I.S.toHGraph.inc I.e, v ∉ I.S.toHGraph.bd I.A.toFinset → vmC.getD v 0 = 1 := by
      intro v hv hnotBd
      obtain ⟨sl, hsl, hvs⟩ := (hg_mem_inc_iff hV heE).mp hv
      exact hvs ▸ hpref_vm sl hsl (hvs.symm ▸ hnotBd)
    have hPost : BfsExpandPost I qT vmC emC qC :=
      ⟨hinv.le_qT, hinv.qT_le, hinv.len_vm, hinv.len_em, hinv.len_q, hinv.q_pref,
       hinv.q_nd, hinv.q_sub, hinv.em_vals, hinv.vm_bd, hinv.vm_out, hinv.vm_mono,
       hinv.vm_int_le, hvm_inc, hinv.vm_closed, hinv.only_reach, hinv.work_le⟩
    sep_run
  · exact ⟨hSLL.1, ⟨[], rfl, fun _ h => by simp at h⟩, le_refl _, hqT_le, hvmL, hemL, rfl, rfl,
      hqnd, hqsub, hemV, hvmBd, hvmOut, fun _ _ h => h, hvmInt, hvmCls, fun x hx => Or.inl hx, le_refl _⟩

/-! ## Procedure 4: `tubrCheckIntConn` -/

/-- Test whether a nonempty duplicate-free edge list `aPtr[0..aLen-1]` is internally connected in
the hypergraph stored at `hgDescP`. Also writes `V(A)` into `vOutP[0..vLen-1]`, `bd(A)` into
`bdOutP[0..bdLen-1]`, `vLen` into `hdrP`, and `bdLen` into `hdrP + 1`. Returns `1` iff internally
connected, `0` otherwise. -/
wram_def tubrCheckIntConn (computeBdP markArrP expandEdgeP : ℕ)
    (hgDescP, aPtr, aLen, vOutP, bdOutP, hdrP, qBufP) {
  bdLen := computeBdP(hgDescP, aPtr, aLen, vOutP, bdOutP, hdrP)
  vLen := mem[hdrP]
  vIncHP  := mem[hgDescP + 2]
  vMarkP  := mem[hgDescP + 3]
  eIncHP  := mem[hgDescP + 6]
  eMarkP  := mem[hgDescP + 7]
  incVP   := mem[hgDescP + 8]
  incEP   := mem[hgDescP + 9]
  viNextP := mem[hgDescP + 11]
  eiNextP := mem[hgDescP + 12]
  u := markArrP(aPtr, aLen, eMarkP, 1)
  u := markArrP(bdOutP, bdLen, vMarkP, 2)
  e0 := mem[aPtr]
  mem[eMarkP + e0] := 2
  mem[qBufP] := e0
  qHead := 0
  qTail := 1
  while qHead < qTail {
    e := mem[qBufP + qHead]
    qHead := qHead + 1
    qTail := expandEdgeP(eIncHP, incVP, eiNextP, vIncHP, incEP, viNextP, vMarkP, eMarkP, qBufP, e, qTail)
  }
  u := markArrP(vOutP, vLen, vMarkP, 0)
  u := markArrP(aPtr, aLen, eMarkP, 0)
  if qTail == aLen {
    return 1
  } else {
    return 0
  }
}

/-- Input bundle for `tubrCheckIntConnSpec`. -/
structure CheckIntConnIn where
  L : HGLayout
  S : HGState
  A : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  qBuf : List ℕ

/-- Postcondition of `tubrCheckIntConnSpec`. -/
structure CheckIntConnPost (I : CheckIntConnIn) (r vLen bdLen : ℕ)
    (vOut' bdOut' qBuf' : List ℕ) : Prop where
  ret_le : r ≤ 1
  ret_iff : r = 1 ↔ I.S.toHGraph.IsInternallyConnected I.A.toFinset
  len_vOut : vOut'.length = I.vOut.length
  len_bdOut : bdOut'.length = I.bdOut.length
  len_qBuf : qBuf'.length = I.qBuf.length
  vLen_le : vLen ≤ I.vOut.length
  bdLen_le : bdLen ≤ I.bdOut.length
  v_nd : (vOut'.take vLen).Nodup
  v_set : (vOut'.take vLen).toFinset = I.S.toHGraph.edgeVerts I.A.toFinset
  bd_nd : (bdOut'.take bdLen).Nodup
  bd_set : (bdOut'.take bdLen).toFinset = I.S.toHGraph.bd I.A.toFinset
  vLen_eq : vLen = (I.S.toHGraph.edgeVerts I.A.toFinset).card
  bdLen_eq : bdLen = I.S.toHGraph.lam I.A.toFinset

/-- Specification of `tubrCheckIntConn`. -/
def tubrCheckIntConnSpec (w : ℕ) : Spec CheckIntConnIn where
  pre := fun I args =>
    ⨆ (aPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (qBufP : ℕ) (a0 : ℕ) (a1 : ℕ),
    let sumInc := (I.A.map fun e => (I.S.toHGraph.inc e).card).sum
    ⌜args = [I.L.descP, aPtr, I.A.length, vOutP, bdOutP, hdrP, qBufP] ∧
      I.S.Valid ∧ 1 ≤ I.A.length ∧ I.A.Nodup ∧ (∀ e ∈ I.A, e ∈ I.S.toHGraph.edges) ∧
      sumInc ≤ I.vOut.length ∧ sumInc ≤ I.bdOut.length ∧ I.A.length ≤ I.qBuf.length ∧
      I.A.length + 1 < 2 ^ w ∧ sumInc + 1 < 2 ^ w ∧ 2 < 2 ^ w ∧
      I.L.descP + 13 < 2 ^ w ∧ I.L.vDegP + I.S.capV < 2 ^ w ∧
      I.L.vIncHeadP + I.S.capV < 2 ^ w ∧ I.L.vMarkP + I.S.capV < 2 ^ w ∧
      I.L.eIncHeadP + I.S.capE < 2 ^ w ∧ I.L.eMarkP + I.S.capE < 2 ^ w ∧
      I.L.incVP + I.S.capI < 2 ^ w ∧ I.L.incEP + I.S.capI < 2 ^ w ∧
      I.L.viNextP + I.S.capI < 2 ^ w ∧ I.L.eiNextP + I.S.capI < 2 ^ w ∧
      aPtr + I.A.length < 2 ^ w ∧ vOutP + I.vOut.length < 2 ^ w ∧
      bdOutP + I.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧
      qBufP + I.qBuf.length < 2 ^ w⌝ *
    hgAssn I.L I.S * Assn.list aPtr I.A * Assn.list vOutP I.vOut * Assn.list bdOutP I.bdOut *
    (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list qBufP I.qBuf
  post := fun I args r =>
    ⨆ (aPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (qBufP : ℕ)
      (vLen : ℕ) (bdLen : ℕ) (vOut' : List ℕ) (bdOut' : List ℕ) (qBuf' : List ℕ),
    ⌜args = [I.L.descP, aPtr, I.A.length, vOutP, bdOutP, hdrP, qBufP] ∧
      CheckIntConnPost I r vLen bdLen vOut' bdOut' qBuf'⌝ *
    hgAssn I.L I.S * Assn.list aPtr I.A * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
    (hdrP ↦ vLen) * (hdrP + 1 ↦ bdLen) * Assn.list qBufP qBuf'

private def icFrame (A : Assn) : Assn := A

private lemma hgAssn_split_ic (L : HGLayout) (S : HGState) :
    hgAssn L S =
      Assn.list L.eIncHeadP S.eIncHead * Assn.list L.incVP S.incV * Assn.list L.eiNextP S.eiNext *
      Assn.list L.vIncHeadP S.vIncHead * Assn.list L.incEP S.incE * Assn.list L.viNextP S.viNext *
      Assn.list L.vMarkP S.vMark * Assn.list L.eMarkP S.eMark *
      icFrame (Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
        Assn.list L.vDegP S.vDeg * Assn.list L.eActiveP S.eActive *
        Assn.list L.eSizeP S.eSize * Assn.list L.viPrevP S.viPrev) := by
  unfold hgAssn icFrame; ac_rfl

private lemma icDesc_pack (aPtr vOutP bdOutP hdrP qBufP vLen bdLen : ℕ)
    (A vOut' bdOut' qBuf : List ℕ) :
    Assn.list aPtr A * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
      (hdrP ↦ vLen) * (hdrP + 1 ↦ bdLen) * Assn.list qBufP qBuf =
    icFrame (Assn.list aPtr A * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
      (hdrP ↦ vLen) * (hdrP + 1 ↦ bdLen) * Assn.list qBufP qBuf) := rfl

private structure IntConnLoopInv (S : HGState) (A qBuf : List ℕ) (e0 : ℕ)
    (qH qT : ℕ) (vmC emC qC : List ℕ) : Prop where
  le_qT : qH ≤ qT
  qT_le : qT ≤ A.length
  len_vm : vmC.length = S.capV
  len_em : emC.length = S.capE
  len_q : qC.length = qBuf.length
  q_nd : (qC.take qT).Nodup
  q_sub : ∀ x ∈ qC.take qT, x ∈ A
  e0_in : e0 ∈ qC.take qT
  reach : ∀ x ∈ qC.take qT, (S.toHGraph.intAdj A.toFinset).Reachable e0 x
  em_vals : ∀ x < S.capE, emC.getD x 0 =
    if x ∈ qC.take qT then 2 else if x ∈ A then 1 else 0
  vm_bd : ∀ v < S.capV, v ∈ S.toHGraph.bd A.toFinset → vmC.getD v 0 = 2
  vm_out : ∀ v < S.capV, v ∉ S.toHGraph.edgeVerts A.toFinset → vmC.getD v 0 = 0
  vm_int_le : ∀ v < S.capV, v ∈ S.toHGraph.edgeVerts A.toFinset \ S.toHGraph.bd A.toFinset →
    vmC.getD v 0 = 0 ∨ vmC.getD v 0 = 1
  vm_popped : ∀ e ∈ qC.take qH, ∀ v ∈ S.toHGraph.inc e, v ∉ S.toHGraph.bd A.toFinset →
    vmC.getD v 0 = 1
  vm_closed : ∀ v < S.capV, v ∈ S.toHGraph.edgeVerts A.toFinset \ S.toHGraph.bd A.toFinset →
    vmC.getD v 0 = 1 → ∀ x ∈ A, v ∈ S.toHGraph.inc x → x ∈ qC.take qT

private lemma ic_remSum_erase {S : HGState} {A qC : List ℕ} {qH qT : ℕ}
    (hH : qH < qT) (hT : qT ≤ qC.length) (hnd : (qC.take qT).Nodup)
    (hsub : ∀ x ∈ qC.take qT, x ∈ A) :
    let e := qC.getD qH 0
    (∑ x ∈ A.toFinset \ (qC.take (qH + 1)).toFinset, (S.toHGraph.inc x).card) +
      (S.toHGraph.inc e).card =
    ∑ x ∈ A.toFinset \ (qC.take qH).toFinset, (S.toHGraph.inc x).card := by
  intro e
  have hlt : qH < qC.length := lt_of_lt_of_le hH hT
  have he_eq : e = qC[qH]'hlt := List.getD_eq_getElem qC 0 hlt
  have htkH : qH < (qC.take qT).length := by rw [List.length_take]; wr_omega
  have he_inT : e ∈ qC.take qT := by
    rw [he_eq, ← List.getElem_take (i := qH) (h := htkH)]
    exact List.getElem_mem htkH
  have he_inA : e ∈ A.toFinset := List.mem_toFinset.mpr (hsub e he_inT)
  have he_notH : e ∉ (qC.take qH).toFinset := by
    rw [List.mem_toFinset]
    intro hm
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hm
    have hj_lt : j < qH := by rw [List.length_take] at hj; wr_omega
    rw [List.getElem_take] at hje
    have hT_len : (qC.take qT).length = qT := by rw [List.length_take]; wr_omega
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have h1 : (qC.take qT)[j]'(by wr_omega) = (qC.take qT)[qH]'(by wr_omega) := by
      simp only [List.getElem_take]; exact hje.trans he_eq
    have hjeq : j = qH := congrArg Fin.val (@hinj ⟨j, by wr_omega⟩ ⟨qH, by wr_omega⟩ h1)
    wr_omega
  have he_inDiff : e ∈ A.toFinset \ (qC.take qH).toFinset :=
    Finset.mem_sdiff.mpr ⟨he_inA, he_notH⟩
  have hset_eq : A.toFinset \ (qC.take (qH + 1)).toFinset =
      (A.toFinset \ (qC.take qH).toFinset).erase e := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset,
      List.take_succ_eq_append_getElem hlt, List.mem_append, List.mem_singleton, ← he_eq]
    tauto
  rw [hset_eq, Finset.sum_erase_add _ _ he_inDiff]

private lemma ic_done_card_eq {S : HGState} {A qBuf qC : List ℕ} {e0 qT : ℕ}
    {vmC emC : List ℕ} (hV : S.Valid) (hndA : A.Nodup)
    (hAsub : ∀ e ∈ A, e ∈ S.toHGraph.edges) (he0A : e0 ∈ A)
    (hinv : IntConnLoopInv S A qBuf e0 qT qT vmC emC qC) (hqT_le_q : qT ≤ qC.length) :
    (qT = A.length) ↔ S.toHGraph.IsInternallyConnected A.toFinset := by
  have hAF : A.toFinset ⊆ S.toHGraph.edges := fun e he => hAsub e (List.mem_toFinset.mp he)
  have hset : (qC.take qT).toFinset = S.toHGraph.intComp A.toFinset e0 := by
    ext x
    simp only [List.mem_toFinset, HGraph.intComp, Finset.mem_filter]
    constructor
    · intro hx; exact ⟨hinv.q_sub x hx, hinv.reach x hx⟩
    · rintro ⟨hxA, hreach⟩
      obtain ⟨w⟩ := hreach
      have hwalk : ∀ {a b : ℕ} (p : (S.toHGraph.intAdj A.toFinset).Walk a b),
          a ∈ qC.take qT → b ∈ qC.take qT := by
        intro a b p
        induction p with
        | nil => intro ha; exact ha
        | @cons a' b' c' hab' q ih =>
          intro ha'
          obtain ⟨_, _, hb'A, v, hvInt, hva', hvb'⟩ := hab'
          have hv_notBd : v ∉ S.toHGraph.bd A.toFinset := (Finset.mem_sdiff.mp hvInt).2
          have hv1 : vmC.getD v 0 = 1 := hinv.vm_popped a' ha' v hva' hv_notBd
          have hv_cap : v < S.capV := by
            have ha'E := hAsub a' (hinv.q_sub a' ha')
            obtain ⟨sl, hsl, hvs⟩ := (hg_mem_inc_iff hV ha'E).mp hva'
            have hSLL := (hV.eSLL a' (lt_of_lt_of_le (hV.mem_edges_iff.mp ha'E).1 hV.edgeNext_le)).1
              (hV.mem_edges_iff.mp ha'E).2
            rw [← hvs]; exact (hSLL.2.2.2 sl hsl).2
          exact ih (hinv.vm_closed v hv_cap hvInt hv1 b' (List.mem_toFinset.mp hb'A) hvb')
      exact hwalk w hinv.e0_in
  rw [isInternallyConnected_iff_intComp_eq hAF (List.mem_toFinset.mpr he0A), ← hset]
  have hsubF : (qC.take qT).toFinset ⊆ A.toFinset := fun x hx =>
    List.mem_toFinset.mpr (hinv.q_sub x (List.mem_toFinset.mp hx))
  have hcard_q : (qC.take qT).toFinset.card = qT := by
    rw [List.toFinset_card_of_nodup hinv.q_nd, List.length_take, Nat.min_eq_left hqT_le_q]
  have hcard_A : A.toFinset.card = A.length := List.toFinset_card_of_nodup hndA
  constructor
  · intro heq
    exact Finset.eq_of_subset_of_card_le hsubF (by rw [hcard_q, hcard_A, heq])
  · intro heq
    have := congrArg Finset.card heq
    rw [hcard_q, hcard_A] at this; exact this

set_option maxHeartbeats 800000 in
/-- `tubrCheckIntConn` satisfies `tubrCheckIntConnSpec` in `O(edgeSetWork S.toHGraph A)` time. -/
theorem tubrCheckIntConn_meets {w : ℕ} {p : Program}
    {f computeBdP markArrP expandEdgeP : ℕ}
    (hp : p.procs[f]? = some (tubrCheckIntConn computeBdP markArrP expandEdgeP))
    (hBD : Meets w p computeBdP ((hgComputeBdSpec w).withCost fun x _ =>
      220 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 150))
    (hMA : Meets w p markArrP ((tubrMarkArrSpec w).withCost fun x _ => 40 * x.1.length + 30))
    (hEE : Meets w p expandEdgeP ((tubrBfsExpandEdgeAmortSpec w).withCost fun I _ =>
      80 * (I.S.toHGraph.inc I.e).card + 45)) :
    Meets w p f ((tubrCheckIntConnSpec w).withCost fun I _ =>
      580 * edgeSetWork I.S.toHGraph I.A + 550) := by
  sep_enter I with hV hApos hAnd hAsub hvOL hbdOL hqBL hAW hsumW h2W
    hdescP hvDegP hvIHP hvMP heIHP heMP hincVP hincEP hviNP heiNP haP hvOutP hbdOutP hhdrP hqBP
  wr_set sumInc := (I.A.map fun e => (I.S.toHGraph.inc e).card).sum
  -- Step 1: `bdLen := computeBdP(...)`
  sep_step from (I.L, I.S, I.A, I.vOut, I.bdOut)
  have hvOut'_len : vOut'.length = I.vOut.length := by assumption
  have hbdOut'_len : bdOut'.length = I.bdOut.length := by assumption
  have hvLen_le : vLen ≤ I.vOut.length := by assumption
  have hbdLen_eq : bdLen = I.S.toHGraph.lam I.A.toFinset := by assumption
  have hbdLen_le : bdLen ≤ I.bdOut.length := by rwa [hbdLen_eq]
  have hv_nd : (vOut'.take vLen).Nodup := by assumption
  have hv_set : (vOut'.take vLen).toFinset = I.S.toHGraph.edgeVerts I.A.toFinset := by assumption
  have hbd_nd : (bdOut'.take bdLen).Nodup := by rwa [hbdLen_eq]
  have hbd_set : (bdOut'.take bdLen).toFinset = I.S.toHGraph.bd I.A.toFinset := by rwa [hbdLen_eq]
  have hvLen_eq : vLen = (I.S.toHGraph.edgeVerts I.A.toFinset).card := by assumption
  -- Step 2: read `vLen` and 8 pointers from `hgDescP` with packed frame!
  sep_step -- vLen := mem[hdrP]
  sep_apply (icDesc_pack aPtr vOutP bdOutP hdrP qBufP vLen bdLen I.A vOut' bdOut' I.qBuf)
  sep_apply (tubr_hgAssn_unfold I.L I.S)
  sep_apply (tubr_hg_desc_eq I.L)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (tubr_hg_desc_eq I.L).symm
  sep_apply (tubr_hgAssn_unfold I.L I.S).symm
  sep_apply (icDesc_pack aPtr vOutP bdOutP hdrP qBufP vLen bdLen I.A vOut' bdOut' I.qBuf).symm
  subst vIncHP vMarkP eIncHP eMarkP incVP incEP viNextP eiNextP
  -- Split `hgAssn` into the 8 arrays + packed frame; split `vOut'` and `bdOut'` at `vLen` / `bdLen`.
  sep_apply (hgAssn_split_ic I.L I.S)
  have hvLen_le_sum : vLen ≤ sumInc := by
    rw [hvLen_eq]; dsimp only [sumInc]; rw [← List.sum_toFinset _ hAnd]; exact Finset.card_biUnion_le
  have hbdLen_le_vLen : bdLen ≤ vLen := by
    rw [hbdLen_eq, hvLen_eq]; exact Finset.card_le_card (I.S.toHGraph.bd_subset_edgeVerts fun e he => hAsub e (List.mem_toFinset.mp he))
  have hv_sp : Assn.list vOutP vOut' =
      Assn.list vOutP (vOut'.take vLen) * Assn.list (vOutP + vLen) (vOut'.drop vLen) := by
    conv_lhs => rw [← List.take_append_drop vLen vOut']
    rw [Assn.list_append, List.length_take, Nat.min_eq_left (by wr_omega)]
  have hbd_sp : Assn.list bdOutP bdOut' =
      Assn.list bdOutP (bdOut'.take bdLen) * Assn.list (bdOutP + bdLen) (bdOut'.drop bdLen) := by
    conv_lhs => rw [← List.take_append_drop bdLen bdOut']
    rw [Assn.list_append, List.length_take, Nat.min_eq_left (by wr_omega)]
  sep_apply hv_sp; sep_apply hbd_sp
  have hA_lt_capE : ∀ e ∈ I.A, e < I.S.eMark.length := fun e he => by
    rw [hV.len_eMark]; exact lt_of_lt_of_le (hV.mem_edges_iff.mp (hAsub e he)).1 hV.edgeNext_le
  have hV_lt_capV : ∀ v ∈ vOut'.take vLen, v < I.S.vMark.length := fun v hv => by
    rw [hV.len_vMark]
    have hvE : v ∈ I.S.toHGraph.edgeVerts I.A.toFinset := hv_set ▸ List.mem_toFinset.mpr hv
    obtain ⟨e, heA, hve⟩ := HGraph.mem_edgeVerts.mp hvE
    have heG := hAsub e (List.mem_toFinset.mp heA)
    obtain ⟨sl, hsl, hvs⟩ := (hg_mem_inc_iff hV heG).mp hve
    have hSLL := (hV.eSLL e (lt_of_lt_of_le (hV.mem_edges_iff.mp heG).1 hV.edgeNext_le)).1
      (hV.mem_edges_iff.mp heG).2
    rw [← hvs]; exact (hSLL.2.2.2 sl hsl).2
  have hBd_lt_capV : ∀ v ∈ bdOut'.take bdLen, v < I.S.vMark.length := fun v hv => by
    have hvB : v ∈ I.S.toHGraph.bd I.A.toFinset := hbd_set ▸ List.mem_toFinset.mpr hv
    have hvE : v ∈ I.S.toHGraph.edgeVerts I.A.toFinset :=
      I.S.toHGraph.bd_subset_edgeVerts (fun e he => hAsub e (List.mem_toFinset.mp he)) hvB
    exact hV_lt_capV v (List.mem_toFinset.mp (hv_set.symm ▸ hvE))
  -- Step 3: `markArrP(aPtr, aLen, eMarkP, 1)` and `markArrP(bdOutP, bdLen, vMarkP, 2)`
  have heM_len : I.S.eMark.length = I.S.capE := hV.len_eMark
  have hvM_len : I.S.vMark.length = I.S.capV := hV.len_vMark
  have hbd_tk_len : (bdOut'.take bdLen).length = bdLen := by rw [List.length_take]; wr_omega
  have hv_tk_len : (vOut'.take vLen).length = vLen := by rw [List.length_take]; wr_omega
  have heMP' : I.L.eMarkP + I.S.eMark.length < 2 ^ w := by rw [heM_len]; exact heMP
  have hvMP' : I.L.vMarkP + I.S.vMark.length < 2 ^ w := by rw [hvM_len]; exact hvMP
  have hbdOutP_tk : bdOutP + (bdOut'.take bdLen).length < 2 ^ w := by rw [hbd_tk_len]; wr_omega
  sep_step from (I.A, I.S.eMark, 1)
  have hem1_len : mark'.length = I.S.capE := by
    have h1 : mark'.length = I.S.eMark.length := by assumption
    exact h1.trans heM_len
  have hem1_vals : ∀ y < I.S.eMark.length, mark'.getD y 0 = if y ∈ I.A then 1 else I.S.eMark.getD y 0 := by assumption
  sep_step from (bdOut'.take bdLen, I.S.vMark, 2)
  have hvm1_len : mark'_1.length = I.S.capV := by
    have h1 : mark'_1.length = I.S.vMark.length := by assumption
    exact h1.trans hvM_len
  have hvm1_vals : ∀ y < I.S.vMark.length, mark'_1.getD y 0 = if y ∈ bdOut'.take bdLen then 2 else I.S.vMark.getD y 0 := by assumption
  -- Step 4: seed BFS queue with `e0 := A[0]`
  have h0_lt_A : 0 < I.A.length := by wr_omega
  have he0_inA : I.A[0]'h0_lt_A ∈ I.A := List.getElem_mem h0_lt_A
  have he0_lt_em1 : I.A[0]'h0_lt_A < mark'.length := by rw [hem1_len, ← heM_len]; exact hA_lt_capE _ he0_inA
  have h0_lt_q : 0 < I.qBuf.length := by wr_omega
  have heMP1 : I.L.eMarkP + mark'.length < 2 ^ w := by rw [hem1_len]; exact heMP
  sep_step; sep_step; sep_step; sep_step; sep_step
  subst he0
  wr_set e0 := I.A[0]'h0_lt_A
  -- Pack unused atoms (`vOut'`, `bdOut'`, `hdrP`, `A`, `icFrame`) into one frame during BFS `sep_while`!
  have hbfs_pack :
      Assn.list aPtr I.A * Assn.list vOutP (vOut'.take vLen) * Assn.list (vOutP + vLen) (vOut'.drop vLen) *
        Assn.list bdOutP (bdOut'.take bdLen) * Assn.list (bdOutP + bdLen) (bdOut'.drop bdLen) *
        (hdrP ↦ vLen) * (hdrP + 1 ↦ bdLen) *
        icFrame (Assn.list I.L.descP I.L.descList *
          Assn.list I.L.hdrP [I.S.edgeNext, I.S.incNext, I.S.numEdges, I.S.totalInc] *
          Assn.list I.L.vDegP I.S.vDeg * Assn.list I.L.eActiveP I.S.eActive *
          Assn.list I.L.eSizeP I.S.eSize * Assn.list I.L.viPrevP I.S.viPrev) =
      icFrame (Assn.list aPtr I.A * Assn.list vOutP (vOut'.take vLen) * Assn.list (vOutP + vLen) (vOut'.drop vLen) *
        Assn.list bdOutP (bdOut'.take bdLen) * Assn.list (bdOutP + bdLen) (bdOut'.drop bdLen) *
        (hdrP ↦ vLen) * (hdrP + 1 ↦ bdLen) *
        icFrame (Assn.list I.L.descP I.L.descList *
          Assn.list I.L.hdrP [I.S.edgeNext, I.S.incNext, I.S.numEdges, I.S.totalInc] *
          Assn.list I.L.vDegP I.S.vDeg * Assn.list I.L.eActiveP I.S.eActive *
          Assn.list I.L.eSizeP I.S.eSize * Assn.list I.L.viPrevP I.S.viPrev)) := rfl
  sep_apply hbfs_pack
  -- Step 5: BFS `while qHead < qTail`
  have hsum_all_eq : ∑ x ∈ I.A.toFinset, (I.S.toHGraph.inc x).card = sumInc :=
    List.sum_toFinset _ hAnd
  have hwork_init : bfsVertWork I.S I.A mark'_1 ≤ 100 * sumInc :=
    bfsVertWork_le_sumInc hV hAnd hAsub
  have hsum_eSW : sumInc + I.A.length + 1 = edgeSetWork I.S.toHGraph I.A := by
    unfold edgeSetWork; dsimp only [sumInc]
    have hsplit : (I.A.map fun e => (I.S.toHGraph.inc e).card + 1).sum =
        (I.A.map fun e => (I.S.toHGraph.inc e).card).sum + I.A.length := by
      induction I.A with | nil => simp | cons x xs ih => simp [ih]; wr_omega
    rw [hsplit]
  have hsum_init : ∑ x ∈ I.A.toFinset \ ((I.qBuf.set 0 e0).take 0).toFinset, (I.S.toHGraph.inc x).card = sumInc := by
    simp [hsum_all_eq]
  sep_while (fun (q : ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ) =>
    (⟨[I.L.descP, aPtr, I.A.length, vOutP, bdOutP, hdrP, qBufP, bdLen, vLen,
       I.L.vIncHeadP, I.L.vMarkP, I.L.eIncHeadP, I.L.eMarkP, I.L.incVP, I.L.incEP,
       I.L.viNextP, I.L.eiNextP, 0, e0, q.1, q.2.1, q.2.2.2.2.2],
      IntConnLoopInv I.S I.A I.qBuf e0 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1,
      80 * (∑ x ∈ I.A.toFinset \ (q.2.2.2.2.1.take q.1).toFinset, (I.S.toHGraph.inc x).card) +
        80 * (I.A.length - q.1) + bfsVertWork I.S I.A q.2.2.1 + 40 * vLen + 40 * I.A.length + 150,
      [Assn.list I.L.eIncHeadP I.S.eIncHead, Assn.list I.L.incVP I.S.incV, Assn.list I.L.eiNextP I.S.eiNext,
       Assn.list I.L.vIncHeadP I.S.vIncHead, Assn.list I.L.incEP I.S.incE, Assn.list I.L.viNextP I.S.viNext,
       Assn.list I.L.vMarkP q.2.2.1, Assn.list I.L.eMarkP q.2.2.2.1, Assn.list qBufP q.2.2.2.2.1,
       icFrame (Assn.list aPtr I.A * Assn.list vOutP (vOut'.take vLen) * Assn.list (vOutP + vLen) (vOut'.drop vLen) *
         Assn.list bdOutP (bdOut'.take bdLen) * Assn.list (bdOutP + bdLen) (bdOut'.drop bdLen) *
         (hdrP ↦ vLen) * (hdrP + 1 ↦ bdLen) *
         icFrame (Assn.list I.L.descP I.L.descList *
           Assn.list I.L.hdrP [I.S.edgeNext, I.S.incNext, I.S.numEdges, I.S.totalInc] *
           Assn.list I.L.vDegP I.S.vDeg * Assn.list I.L.eActiveP I.S.eActive *
           Assn.list I.L.eSizeP I.S.eSize * Assn.list I.L.viPrevP I.S.viPrev))]⟩ : SInv))
    (fun q => I.A.length - q.1)
    from (0, 1, mark'_1, mark'.set e0 2, I.qBuf.set 0 e0, 0)
    with ⟨qH, qT, vmC, emC, qC, eO⟩
  · have hqH_lt : qH < qT := hcond
    have hqT_le := hinv.qT_le
    have hlen_vm := hinv.len_vm; have hlen_em := hinv.len_em; have hlen_q := hinv.len_q
    have hqH_lt_q : qH < qC.length := by wr_omega
    have hqBP' : qBufP + qC.length < 2 ^ w := by rw [hlen_q]; exact hqBP
    have he_g : qC[qH]'hqH_lt_q = qC.getD qH 0 := (List.getD_eq_getElem _ _ hqH_lt_q).symm
    sep_step; rw [he_g] at *
    wr_set e := qC.getD qH 0
    have he_eq_el : qC[qH]'hqH_lt_q = e := (List.getD_eq_getElem qC 0 hqH_lt_q).symm
    have he_inQT : e ∈ qC.take qT := by
      have htk : qH < (qC.take qT).length := by rw [List.length_take]; wr_omega
      rw [← he_eq_el, ← List.getElem_take (i := qH) (h := htk)]
      exact List.getElem_mem htk
    have he_inA : e ∈ I.A := hinv.q_sub e he_inQT
    sep_step -- qHead := qHead + 1
    have hdrop_sum := ic_remSum_erase (S := I.S) hqH_lt (by wr_omega) hinv.q_nd hinv.q_sub
    dsimp only at hdrop_sum
    have hA_q' : I.A.length ≤ qC.length := by wr_omega
    have hq_nd := hinv.q_nd; have hq_sub := hinv.q_sub; have hem_vals := hinv.em_vals
    have hvm_bd := hinv.vm_bd; have hvm_out := hinv.vm_out
    have hvm_int := hinv.vm_int_le; have hvm_cls := hinv.vm_closed
    sep_step from (BfsExpandIn.mk I.S I.A vmC emC qC e qT)
    · have hEEp : BfsExpandPost (BfsExpandIn.mk I.S I.A vmC emC qC e qT) qTail vMark' eMark' qBuf' := by assumption
      have htake_qH1 : qBuf'.take (qH + 1) = qC.take (qH + 1) := by
        have h1 : qH + 1 ≤ qT := by wr_omega
        have h2 : (qBuf'.take qT).take (qH + 1) = qBuf'.take (qH + 1) := by
          rw [List.take_take, Nat.min_eq_left h1]
        have h3 : (qC.take qT).take (qH + 1) = qC.take (qH + 1) := by
          rw [List.take_take, Nat.min_eq_left h1]
        rw [← h2, ← h3, hEEp.q_pref]
      have hsum_eq : ∑ x ∈ I.A.toFinset \ (qBuf'.take (qH + 1)).toFinset, (I.S.toHGraph.inc x).card =
          ∑ x ∈ I.A.toFinset \ (qC.take (qH + 1)).toFinset, (I.S.toHGraph.inc x).card := by
        rw [htake_qH1]
      have hcard_e : (I.S.toHGraph.inc e).card = (I.S.toHGraph.inc (qC.getD qH 0)).card := rfl
      wr_omega
    · have hEEp : BfsExpandPost (BfsExpandIn.mk I.S I.A vmC emC qC e qT) qTail vMark' eMark' qBuf' := by assumption
      have hq_mono : ∀ x ∈ qC.take qT, x ∈ qBuf'.take qTail := fun x hx => by
        have h1 : (qBuf'.take qTail).take qT = qC.take qT := by
          rw [List.take_take, Nat.min_eq_left hEEp.le_qTail, hEEp.q_pref]
        rw [← h1] at hx; exact List.mem_of_mem_take hx
      have htake_qH1 : qBuf'.take (qH + 1) = qC.take (qH + 1) := by
        have h1 : qH + 1 ≤ qT := by wr_omega
        have h2 : (qBuf'.take qT).take (qH + 1) = qBuf'.take (qH + 1) := by
          rw [List.take_take, Nat.min_eq_left h1]
        have h3 : (qC.take qT).take (qH + 1) = qC.take (qH + 1) := by
          rw [List.take_take, Nat.min_eq_left h1]
        rw [← h2, ← h3, hEEp.q_pref]
      refine ⟨by have : qT ≤ qTail := hEEp.le_qTail; wr_omega, hEEp.qTail_le, hEEp.len_vm, hEEp.len_em, hEEp.len_q.trans hlen_q,
        hEEp.q_nd, hEEp.q_sub, hq_mono e0 hinv.e0_in, ?_, hEEp.em_vals,
        hEEp.vm_bd, hEEp.vm_out, hEEp.vm_int_le, ?_, hEEp.vm_closed⟩
      · intro x hx
        rcases hEEp.only_reach x hx with h1 | h2
        · exact hinv.reach x h1
        · exact (hinv.reach e he_inQT).trans h2
      · intro x hx v hv hnotBd
        rw [htake_qH1, List.take_succ_eq_append_getElem hqH_lt_q, List.mem_append, List.mem_singleton] at hx
        rcases hx with h1 | rfl
        · have hv_cap : v < I.S.capV := by
            have hxG := hAsub x (hinv.q_sub x (by
              have h1' : (qC.take qT).take qH = qC.take qH := by rw [List.take_take, Nat.min_eq_left (by wr_omega)]
              rw [← h1'] at h1; exact List.mem_of_mem_take h1))
            obtain ⟨sl, hsl, hvs⟩ := (hg_mem_inc_iff hV hxG).mp hv
            have hSLL := (hV.eSLL x (lt_of_lt_of_le (hV.mem_edges_iff.mp hxG).1 hV.edgeNext_le)).1
              (hV.mem_edges_iff.mp hxG).2
            rw [← hvs]; exact (hSLL.2.2.2 sl hsl).2
          exact hEEp.vm_mono v hv_cap (hinv.vm_popped x h1 v hv hnotBd)
        · rw [he_eq_el] at hv; exact hEEp.vm_inc v hv hnotBd
  · -- BFS done (`qH = qT`)!
    have hqH_eq : qH = qT := by have := hinv.le_qT; wr_omega
    subst hqH_eq
    have hqH_le : qH ≤ I.A.length := hinv.qT_le
    sep_apply hbfs_pack.symm
    have hdone_iff := ic_done_card_eq hV hAnd hAsub he0_inA hinv (by rw [hinv.len_q]; have := hinv.qT_le; wr_omega)
    -- Cleanup `vMark` and `eMark` via `markArrP`!
    have hvmC_len := hinv.len_vm; have hemC_len := hinv.len_em; have hqC_len := hinv.len_q
    have hvOutP_tk : vOutP + (vOut'.take vLen).length < 2 ^ w := by rw [hv_tk_len]; wr_omega
    have hvMP_c : I.L.vMarkP + vmC.length < 2 ^ w := by rw [hvmC_len]; exact hvMP
    have heMP_c : I.L.eMarkP + emC.length < 2 ^ w := by rw [hemC_len]; exact heMP
    have hV_lt_vmC : ∀ v ∈ vOut'.take vLen, v < vmC.length := fun v hv => by
      rw [hvmC_len, ← hvM_len]; exact hV_lt_capV v hv
    have hA_lt_emC : ∀ e ∈ I.A, e < emC.length := fun e he => by
      rw [hemC_len, ← heM_len]; exact hA_lt_capE e he
    sep_step from (vOut'.take vLen, vmC, 0)
    have hvm2_len : mark'_2.length = vmC.length := by assumption
    have hvm2_vals : ∀ y < vmC.length, mark'_2.getD y 0 = if y ∈ vOut'.take vLen then 0 else vmC.getD y 0 := by assumption
    have hvm2_eq : mark'_2 = I.S.vMark := by
      apply List.ext_getElem (by rw [hvm2_len, hvmC_len, hvM_len])
      intro y h1 h2
      have hy_lt : y < vmC.length := by wr_omega
      have h0 : mark'_2.getD y 0 = 0 := by
        rw [hvm2_vals y hy_lt]
        by_cases hmem : y ∈ vOut'.take vLen
        · exact ite_eq_left hmem
        · rw [ite_eq_right hmem]
          exact hinv.vm_out y (by wr_omega) fun hvE => hmem (List.mem_toFinset.mp (hv_set.symm ▸ hvE))
      have hS0 : I.S.vMark.getD y 0 = 0 := by
        rw [hV.vMark_zero, List.getD_replicate]; exact by wr_omega
      rw [← List.getD_eq_getElem mark'_2 0 h1, ← List.getD_eq_getElem I.S.vMark 0 h2, h0, hS0]
    sep_step from (I.A, emC, 0)
    have hem2_len : mark'_3.length = emC.length := by assumption
    have hem2_vals : ∀ y < emC.length, mark'_3.getD y 0 = if y ∈ I.A then 0 else emC.getD y 0 := by assumption
    have hem2_eq : mark'_3 = I.S.eMark := by
      apply List.ext_getElem (by rw [hem2_len, hemC_len, heM_len])
      intro y h1 h2
      have hy_lt : y < emC.length := by wr_omega
      have h0 : mark'_3.getD y 0 = 0 := by
        rw [hem2_vals y hy_lt]
        by_cases hmem : y ∈ I.A
        · exact ite_eq_left hmem
        · rw [ite_eq_right hmem, hinv.em_vals y (by wr_omega),
            ite_eq_right (fun hm => hmem (hinv.q_sub y hm)), ite_eq_right hmem]
      have hS0 : I.S.eMark.getD y 0 = 0 := by
        rw [hV.eMark_zero, List.getD_replicate]; exact by wr_omega
      rw [← List.getD_eq_getElem mark'_3 0 h1, ← List.getD_eq_getElem I.S.eMark 0 h2, h0, hS0]
    rw [hvm2_eq, hem2_eq]
    sep_apply hbd_sp.symm; sep_apply hv_sp.symm
    sep_apply (hgAssn_split_ic I.L I.S).symm
    sep_step
    · have hPost : CheckIntConnPost I 1 vLen bdLen vOut' bdOut' qC :=
        ⟨le_refl 1, ⟨fun _ => hdone_iff.mp hcond_1, fun _ => rfl⟩, hvOut'_len, hbdOut'_len, hqC_len,
         hvLen_le, hbdLen_le, hv_nd, hv_set, hbd_nd, hbd_set, hvLen_eq, hbdLen_eq⟩
      sep_run
    · have hPost : CheckIntConnPost I 0 vLen bdLen vOut' bdOut' qC :=
        ⟨Nat.zero_le 1, ⟨fun h => by wr_omega, fun h => (hcond_1 (hdone_iff.mpr h)).elim⟩, hvOut'_len, hbdOut'_len, hqC_len,
         hvLen_le, hbdLen_le, hv_nd, hv_set, hbd_nd, hbd_set, hvLen_eq, hbdLen_eq⟩
      sep_run
  · -- Initial `IntConnLoopInv` at `(qH = 0, qT = 1)`!
    have hq_tk1 : (I.qBuf.set 0 e0).take 1 = [e0] := by
      rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; wr_omega), List.take_zero,
        List.nil_append, List.getElem_set_self]
    have hvm1_0 : ∀ y < I.S.capV, I.S.vMark.getD y 0 = 0 := fun y hy => by
      rw [hV.vMark_zero, List.getD_replicate]; exact hy
    have hem1_0 : ∀ y < I.S.capE, I.S.eMark.getD y 0 = 0 := fun y hy => by
      rw [hV.eMark_zero, List.getD_replicate]; exact hy
    refine IntConnLoopInv.mk (Nat.zero_le 1) hApos hvm1_len (by rw [List.length_set, hem1_len])
      (by rw [List.length_set]) (by rw [hq_tk1]; exact List.nodup_singleton e0)
      (fun x hx => by rw [hq_tk1, List.mem_singleton] at hx; exact hx ▸ he0_inA)
      (by rw [hq_tk1]; exact List.mem_singleton_self e0)
      (fun x hx => by rw [hq_tk1, List.mem_singleton] at hx; subst hx; exact SimpleGraph.Reachable.refl _)
      (fun x hx => ?_) (fun v hv hbd => ?_) (fun v hv hout => ?_) (fun v hv hvInt => ?_)
      (fun _ h => by simp at h) (fun v hv hvInt hv1 => ?_)
    · by_cases hxe : x = e0
      · subst hxe
        have hmem : e0 ∈ (I.qBuf.set 0 e0).take 1 := by rw [hq_tk1]; exact List.mem_singleton_self _
        rw [hg_getD_set_self he0_lt_em1, ite_eq_left hmem]
      · have hnot : x ∉ (I.qBuf.set 0 e0).take 1 := by rw [hq_tk1, List.mem_singleton]; exact hxe
        rw [hg_getD_set_ne (Ne.symm hxe), hem1_vals x (by wr_omega), hem1_0 x hx, ite_eq_right hnot]
    · rw [hvm1_vals v (by wr_omega), ite_eq_left (List.mem_toFinset.mp (hbd_set.symm ▸ hbd))]
    · have hnotBd : v ∉ bdOut'.take bdLen := fun hm =>
        hout (I.S.toHGraph.bd_subset_edgeVerts (fun e he => hAsub e (List.mem_toFinset.mp he))
          (hbd_set ▸ List.mem_toFinset.mpr hm))
      rw [hvm1_vals v (by wr_omega), ite_eq_right hnotBd, hvm1_0 v hv]
    · have hnotBd : v ∉ bdOut'.take bdLen := fun hm =>
        (Finset.mem_sdiff.mp hvInt).2 (hbd_set ▸ List.mem_toFinset.mpr hm)
      rw [hvm1_vals v (by wr_omega), ite_eq_right hnotBd, hvm1_0 v hv]; exact Or.inl rfl
    · have hnotBd : v ∉ bdOut'.take bdLen := fun hm =>
        (Finset.mem_sdiff.mp hvInt).2 (hbd_set ▸ List.mem_toFinset.mpr hm)
      rw [hvm1_vals v (by wr_omega), ite_eq_right hnotBd, hvm1_0 v hv] at hv1
      wr_omega

end MinorDecomp

module

public import MinorDecomp.Lean.HGraphOpsCompl
import MinorDecomp.Wram.FastArithHook

/-!
# Internal components of an edge set, and the module of Lemmas 3.9–3.13 (Korhonen, Section 3.6)

* **Korhonen, Lemma 3.13 (`lem:alg_internal_comps`)**: `hgInternalComps` — given `A ⊆ E(G)`,
  computes component labels `comp[0..|A|-1]` partitioning `A` into the internal components of `A`
  by reducing to `MinorDecomp.Wram.incBuild` + `MinorDecomp.Wram.components` on the bipartite
  incidence graph `(A, V(A) \ bd(A))`, in time `O(edgeSetWork G A)`.
* `hgOpsMod`: deterministic (`NoRand`) `WordRAM.Sep.Module` bundling Lemmas 3.9–3.13 together with
  their `MeetsO` bounds. The other operations are in `HGraphOpsBase.lean` (Lemma 3.12),
  `HGraphOpsCompl.lean` (Lemma 3.11), `HGraphDelBd.lean` and `HGraphStore.lean`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Korhonen, Lemma 3.13 (`lem:alg_internal_comps`): `hgInternalComps` -/

/-- Pure bipartite graph `(A, V(A) \ bd(A))` encoding internal adjacency on `A`.
Vertices `0 .. A.length - 1` represent edges `A[i]`, and vertices `A.length .. A.length + intV.length - 1`
represent internal vertices `intV[j]`. -/
def internalBipGraph (A intV : List ℕ) (edges : List (ℕ × ℕ)) : Graph where
  n := A.length + intV.length
  edges := edges

/-- Pure equivalence: if `G_bip` has left vertices `0 .. A.length - 1` (for `A[i]`), right vertices
`A.length .. A.length + intV.length - 1` (for `intV[j]`, a bijection with `V(A) \ bd(A)`), and edges
connecting `i < A.length` to `A.length + j` iff `intV[j] ∈ G.inc A[i]`, then two indices `i, j < A.length`
are reachable in `G_bip` iff `A[j] ∈ G.intComp A.toFinset A[i]`. -/
theorem internalBipGraph_reachable_iff {G : HGraph ℕ ℕ} {A intV : List ℕ} {es : List (ℕ × ℕ)}
    (hndA : A.Nodup)
    (hintV : intV.toFinset = G.edgeVerts A.toFinset \ G.bd A.toFinset)
    (hes : ∀ p ∈ es, ∃ (i : ℕ) (hi : i < A.length) (j : ℕ) (hj : j < intV.length),
      p = (i, A.length + j) ∧ intV[j]'hj ∈ G.inc (A[i]'hi))
    (hes_rev : ∀ i (hi : i < A.length), ∀ j (hj : j < intV.length),
      intV[j]'hj ∈ G.inc (A[i]'hi) → (i, A.length + j) ∈ es)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < A.length) (hi₂ : i₂ < A.length) :
    (internalBipGraph A intV es).adj.Reachable i₁ i₂ ↔
      A[i₂]'hi₂ ∈ G.intComp A.toFinset (A[i₁]'hi₁) := by
  classical
  wr_set B := internalBipGraph A intV es
  have hadj_iff : ∀ u v, B.adj.Adj u v ↔
      (∃ (i : ℕ) (hi : i < A.length) (j : ℕ) (hj : j < intV.length), intV[j]'hj ∈ G.inc (A[i]'hi) ∧
        ((u = i ∧ v = A.length + j) ∨ (u = A.length + j ∧ v = i))) := by
    intro u v
    simp only [B, internalBipGraph, Graph.adj, Joins]
    constructor
    · rintro ⟨_, p, hp, hpe⟩
      obtain ⟨i, hi, j, hj, rfl, hinc⟩ := hes p hp
      refine ⟨i, hi, j, hj, hinc, ?_⟩
      rcases hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rintro ⟨i, hi, j, hj, hinc, hpe⟩
      refine ⟨?_, (i, A.length + j), hes_rev i hi j hj hinc, ?_⟩
      · rcases hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> wr_omega
      · rcases hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  constructor
  · intro hr
    rw [HGraph.intComp, Finset.mem_filter]
    refine ⟨List.mem_toFinset.mpr (List.getElem_mem hi₂), ?_⟩
    obtain ⟨w⟩ := hr
    have hwalk : ∀ (n : ℕ) {u v : ℕ} (p : B.adj.Walk u v), p.length ≤ n →
        ∀ (hu : u < A.length) (hv : v < A.length),
        (G.intAdj A.toFinset).Reachable (A[u]'hu) (A[v]'hv) := by
      intro n
      induction n with
      | zero =>
        intro u v p hlen hu hv
        cases p with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons _ _ => simp at hlen
      | succ n ih =>
        intro u v p hlen hu hv
        cases p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons _ b _ hab q =>
          obtain ⟨i, hi, j, hj, hinc1, hpe1⟩ := (hadj_iff u b).mp hab
          have hbi : u = i ∧ b = A.length + j := by
            rcases hpe1 with h | h
            · exact h
            · wr_omega
          cases q with
          | nil => wr_omega
          | @cons _ d _ hbd q' =>
            obtain ⟨i', hi', j', hj', hinc2, hpe2⟩ := (hadj_iff b d).mp hbd
            have hdj : b = A.length + j' ∧ d = i' := by
              rcases hpe2 with h | h
              · wr_omega
              · exact h
            have hjj : j = j' := by wr_omega
            subst hjj
            have hd_lt : d < A.length := by wr_omega
            have hrest := ih q' (by simp at hlen; wr_omega) hd_lt hv
            have hstep : (G.intAdj A.toFinset).Reachable (A[u]'hu) (A[d]'hd_lt) := by
              by_cases had : A[u]'hu = A[d]'hd_lt
              · rw [had]
              · refine SimpleGraph.Adj.reachable ⟨had, List.mem_toFinset.mpr (List.getElem_mem hu),
                  List.mem_toFinset.mpr (List.getElem_mem hd_lt), intV[j]'hj, ?_, ?_, ?_⟩
                · rw [← hintV, List.mem_toFinset]; exact List.getElem_mem hj
                · have : u = i := hbi.1; subst this; exact hinc1
                · have : d = i' := hdj.2; subst this; exact hinc2
            exact hstep.trans hrest
    exact hwalk w.length w le_rfl hi₁ hi₂
  · intro hmem
    rw [HGraph.intComp, Finset.mem_filter] at hmem
    obtain ⟨w⟩ := hmem.2
    have hrev : ∀ {e₁ e₂ : ℕ} (p : (G.intAdj A.toFinset).Walk e₁ e₂),
        ∀ i₁ (hi₁ : i₁ < A.length), A[i₁]'hi₁ = e₁ →
        ∀ i₂ (hi₂ : i₂ < A.length), A[i₂]'hi₂ = e₂ →
        B.adj.Reachable i₁ i₂ := by
      intro e₁ e₂ p
      induction p with
      | nil =>
        intro i₁ hi₁ h1 i₂ hi₂ h2
        have hinj := List.nodup_iff_injective_getElem.mp hndA
        have hfi := hinj (a₁ := ⟨i₁, hi₁⟩) (a₂ := ⟨i₂, hi₂⟩) (h1.trans h2.symm)
        have : i₁ = i₂ := congrArg Fin.val hfi
        subst this; exact SimpleGraph.Reachable.refl _
      | @cons a b c hab q ih =>
        intro i₁ hi₁ h1 i₂ hi₂ h2
        obtain ⟨_, _, hbA, v, hvInt, hva, hvb⟩ := hab
        have hbL : b ∈ A := List.mem_toFinset.mp hbA
        obtain ⟨im, him, hm_eq⟩ := List.getElem_of_mem hbL
        have hvL : v ∈ intV := by rw [← List.mem_toFinset, hintV]; exact hvInt
        obtain ⟨jv, hjv, hv_eq⟩ := List.getElem_of_mem hvL
        have hstep1 : B.adj.Adj i₁ (A.length + jv) :=
          (hadj_iff _ _).mpr ⟨i₁, hi₁, jv, hjv, by rw [hv_eq, h1]; exact hva, Or.inl ⟨rfl, rfl⟩⟩
        have hstep2 : B.adj.Adj (A.length + jv) im :=
          (hadj_iff _ _).mpr ⟨im, him, jv, hjv, by rw [hv_eq, hm_eq]; exact hvb, Or.inr ⟨rfl, rfl⟩⟩
        exact (hstep1.reachable.trans hstep2.reachable).trans (ih im him hm_eq i₂ hi₂ h2)
    exact hrev w i₁ hi₁ rfl i₂ hi₂ rfl

/-- Helper: emit all bipartite edges `(idx, vMark[v] - 2)` for `v ∈ V(e)` with `1 < vMark[v]`
into `esPtr` starting at `mCur`, returning the updated edge count `mCur'`. Runs in `O(|V(e)| + 1)`. -/
wram_def hgEmitBipEdge (descP, e, idx, esPtr, mCur) {
  vMarkP := mem[descP + 3]
  eIncHeadP := mem[descP + 6]
  incVP := mem[descP + 8]
  eiNextP := mem[descP + 12]
  cur := mem[eIncHeadP + e]
  while 0 < cur {
    v := mem[incVP + cur]
    mv := mem[vMarkP + v]
    if 1 < mv {
      mem[esPtr + mCur + mCur] := idx
      mem[esPtr + mCur + mCur + 1] := mv - 2
      mCur := mCur + 1
    }
    cur := mem[eiNextP + cur]
  }
  return mCur
}

/-- Pure list of bipartite edges emitted by `hgEmitBipEdge` for one hyperedge `e`. -/
def emitBipPairs (incV vMark : List ℕ) (slots : List ℕ) (idx : ℕ) : List (ℕ × ℕ) :=
  (slots.filter fun s => decide (1 < vMark.getD (incV.getD s 0) 0)).map fun s =>
    (idx, vMark.getD (incV.getD s 0) 0 - 2)

/-- Helper: flatten `(u, v)` edge pairs into 2 words each (`Graph.encode` tail). -/
def hgFlatPairs (ps : List (ℕ × ℕ)) : List ℕ :=
  ps.flatMap fun p => [p.1, p.2]

private lemma hgFlatPairs_append (p q : List (ℕ × ℕ)) :
    hgFlatPairs (p ++ q) = hgFlatPairs p ++ hgFlatPairs q :=
  List.flatMap_append

private lemma hgFlatPairs_length (ps : List (ℕ × ℕ)) :
    (hgFlatPairs ps).length = ps.length + ps.length := by
  induction ps with
  | nil => simp [hgFlatPairs]
  | cons p rest ih => simp [hgFlatPairs, List.flatMap_cons]; wr_omega

def hgEmitBipEdgeSpec (w : ℕ) :
    Spec (HGLayout × HGState × List ℕ × ℕ × ℕ × List (ℕ × ℕ) × List ℕ) where
  pre := fun (L, S, vMark, e, idx, prevEs, buf) args =>
    ⨆ (esPtr : ℕ),
      ⌜args = [L.descP, e, idx, esPtr, prevEs.length] ∧ S.Valid ∧
        e ∈ S.toHGraph.edges ∧ vMark.length = S.capV ∧
        buf.take (prevEs.length + prevEs.length) = hgFlatPairs prevEs ∧
        2 * (prevEs.length + (S.toHGraph.inc e).card) ≤ buf.length ∧
        idx < 2 ^ w ∧
        L.descP + 13 < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
        L.eIncHeadP + S.capE < 2 ^ w ∧ L.incVP + S.capI < 2 ^ w ∧
        L.eiNextP + S.capI < 2 ^ w ∧ esPtr + buf.length < 2 ^ w⌝ *
      hgAssn L { S with vMark := vMark } * Assn.list esPtr buf
  post := fun (L, S, vMark, e, idx, prevEs, buf) args mNew =>
    ⨆ (esPtr : ℕ) (buf' : List ℕ),
      let newEs := prevEs ++ emitBipPairs S.incV vMark (S.eSlots e) idx
      ⌜args = [L.descP, e, idx, esPtr, prevEs.length] ∧
        mNew = newEs.length ∧ buf'.length = buf.length ∧
        buf'.take (mNew + mNew) = hgFlatPairs newEs⌝ *
      hgAssn L { S with vMark := vMark } * Assn.list esPtr buf'

private structure EmitBipInv (S : HGState) (vMark : List ℕ) (e idx : ℕ) (prevEs : List (ℕ × ℕ))
    (bufLen : ℕ) (done rem : List ℕ) (b : List ℕ) : Prop where
  split : S.eSlots e = done ++ rem
  sll : ValidSLL (rem.headD 0) S.eiNext S.incNext rem
  lenB : b.length = bufLen
  pref : b.take ((prevEs ++ emitBipPairs S.incV vMark done idx).length +
      (prevEs ++ emitBipPairs S.incV vMark done idx).length) =
    hgFlatPairs (prevEs ++ emitBipPairs S.incV vMark done idx)

theorem hgEmitBipEdge_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some hgEmitBipEdge) :
    Meets w p f ((hgEmitBipEdgeSpec w).withCost fun x _ => 80 * (x.2.1.toHGraph.inc x.2.2.2.1).card + 80) := by
  sep_enter ⟨L, S, vMark, e, idx, prevEs, buf⟩ with hV he hlenM hpref hcapB hidxW hdesc hvM heH hiV heiN hesP
  have ⟨he_lt, ha⟩ := hV.mem_edges_iff.mp he
  have he_cap : e < S.capE := lt_of_lt_of_le he_lt hV.edgeNext_le
  have ⟨hsll0, hlen0, _, hprops0⟩ := (hV.eSLL e he_cap).1 ha
  have hcard0 : (S.eSlots e).length = (S.toHGraph.inc e).card := by
    rw [hlen0, hV.eSize_eq_card_inc he]
  have hlen_eH := hV.len_eIncHead
  have hlen_iV := hV.len_incV
  have hlen_eiN := hV.len_eiNext
  have heH_g : S.eIncHead[e]'(by wr_omega) = S.eIncHead.getD e 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
  sep_apply (hgOps_assn_unfold L { S with vMark := vMark })
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP)
  sep_step; sep_step; sep_step; sep_step; sep_step
  rw [heH_g] at hcur; subst hcur
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  sep_apply (hgOps_assn_unfold L { S with vMark := vMark }).symm
  -- Registers: [descP, e, idx, esPtr, mCur, vMarkP, eIncHeadP, incVP, eiNextP, cur, v, mv]
  sep_while (fun (q : List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
    let curEs := prevEs ++ emitBipPairs S.incV vMark q.1 idx
    (⟨[L.descP, e, idx, esPtr, curEs.length, L.vMarkP, L.eIncHeadP, L.incVP, L.eiNextP,
       q.2.1.headD 0, q.2.2.2.1, q.2.2.2.2],
      EmitBipInv S vMark e idx prevEs buf.length q.1 q.2.1 q.2.2.1,
      80 * q.2.1.length + 35,
      [hgAssn L { S with vMark := vMark }, Assn.list esPtr q.2.2.1]⟩ : SInv))
    (fun q => q.2.1.length)
    from ([], S.eSlots e, buf, 0, 0)
    with ⟨done, rem, b, v_r, mv_r⟩
  · cases rem with
    | nil => simp at hcond
    | cons s rest =>
      dsimp only [List.headD] at *
      have hs_in0 : s ∈ S.eSlots e := by rw [hinv.split]; simp
      have hs_b := hsll0.bounds s hs_in0
      have hs_lt : s < S.capI := lt_of_lt_of_le hs_b.2 hV.incNext_le
      have hv_lt : S.incV.getD s 0 < S.capV := (hprops0 s hs_in0).2
      have hlt_iV : s < S.incV.length := by wr_omega
      have hlt_vM : S.incV.getD s 0 < vMark.length := by wr_omega
      have hlt_eiN : s < S.eiNext.length := by wr_omega
      have hiV_g : S.incV[s]'hlt_iV = S.incV.getD s 0 := by
        conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_iV]
        rfl
      have hvM_g : vMark[S.incV.getD s 0]'hlt_vM = vMark.getD (S.incV.getD s 0) 0 := by
        conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_vM]
        rfl
      have heiN_g : S.eiNext[s]'hlt_eiN = S.eiNext.getD s 0 := by
        conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_eiN]
        rfl
      have htail : ValidSLL (S.eiNext.getD s 0) S.eiNext S.incNext rest := hinv.sll.tail
      wr_set curEs := prevEs ++ emitBipPairs S.incV vMark done idx
      have hlen_curEs : curEs.length ≤ prevEs.length + done.length := by
        simp only [curEs, List.length_append, emitBipPairs, List.length_map]
        have := List.length_filter_le (fun s => decide (1 < vMark.getD (S.incV.getD s 0) 0)) done
        wr_omega
      have hdone_lt : done.length + 1 ≤ (S.toHGraph.inc e).card := by
        rw [← hcard0, hinv.split, List.length_append, List.length_cons]; wr_omega
      have hlb := hinv.lenB
      sep_apply (hgOps_assn_unfold L { S with vMark := vMark })
      sep_step; rw [hiV_g] at hv; subst hv
      sep_step; rw [hvM_g] at hmv; subst hmv
      sep_step -- if 1 < mv
      · sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
        wr_set b' := (b.set (curEs.length + curEs.length) idx).set
          (curEs.length + curEs.length + 1) (vMark.getD (S.incV.getD s 0) 0 - 2)
        have hstep_ep : emitBipPairs S.incV vMark (done ++ [s]) idx =
            emitBipPairs S.incV vMark done idx ++ [(idx, vMark.getD (S.incV.getD s 0) 0 - 2)] := by
          simp only [emitBipPairs, List.filter_append, List.filter_cons, decide_eq_true hcond_1,
            List.filter_nil, ↓reduceIte, List.map_append, List.map_singleton]
        sep_exists (done ++ [s], rest, b', S.incV.getD s 0, vMark.getD (S.incV.getD s 0) 0)
        rw [hgOps_assn_unfold L { S with vMark := vMark }]
        sep_entail
        · rw [hmCur, hstep_ep, ← List.append_assoc]; simp [curEs]; wr_omega
        · rw [heiN_g, htail.head_eq]; rfl
        · refine ⟨by rw [hinv.split]; simp, htail.head_eq ▸ htail, by simp [b', hlb], ?_⟩
          rw [hstep_ep, ← List.append_assoc, hgFlatPairs_append]
          simp only [List.length_append, List.length_singleton, hgFlatPairs, List.flatMap_cons,
            List.flatMap_nil, List.append_nil]
          have hpos1 : prevEs.length + (emitBipPairs S.incV vMark done idx).length + 1 +
              (prevEs.length + (emitBipPairs S.incV vMark done idx).length + 1) =
              (curEs.length + curEs.length) + 1 + 1 := by simp [curEs]; wr_omega
          rw [hpos1, List.take_add_one, List.take_add_one]
          have h1 : b'.take (curEs.length + curEs.length) = b.take (curEs.length + curEs.length) := by
            dsimp only [b']
            rw [List.take_set_of_le (by wr_omega), List.take_set_of_le (le_refl _)]
          have h2 : b'[curEs.length + curEs.length]? = some idx := by
            dsimp only [b']
            rw [List.getElem?_set_ne (by wr_omega), List.getElem?_set_self (by wr_omega)]
          have h3 : b'[curEs.length + curEs.length + 1]? = some (vMark.getD (S.incV.getD s 0) 0 - 2) := by
            dsimp only [b']
            rw [List.getElem?_set_self (by simp [hlb]; wr_omega)]
          rw [h1, hinv.pref, h2, h3]; simp [hgFlatPairs, List.flatMap_append, List.append_assoc]
      · sep_step; sep_step
        have hstep_ep : emitBipPairs S.incV vMark (done ++ [s]) idx =
            emitBipPairs S.incV vMark done idx := by
          simp only [emitBipPairs, List.filter_append, List.filter_cons,
            decide_eq_false (by wr_omega : ¬ 1 < vMark.getD (S.incV.getD s 0) 0),
            Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
        sep_exists (done ++ [s], rest, b, S.incV.getD s 0, vMark.getD (S.incV.getD s 0) 0)
        rw [hgOps_assn_unfold L { S with vMark := vMark }]
        sep_entail
        · rw [hstep_ep]
        · rw [heiN_g, htail.head_eq]; rfl
        · refine ⟨by rw [hinv.split]; simp, htail.head_eq ▸ htail, hlb, ?_⟩
          rw [hstep_ep]; exact hinv.pref
  · have hnil : rem = [] := by
      cases rem with
      | nil => rfl
      | cons s _ =>
        have h1 := (hinv.sll.bounds s (List.mem_cons_self ..)).1
        simp at hcond; wr_omega
    subst hnil
    have hdone : done = S.eSlots e := by simpa using hinv.split.symm
    subst hdone
    sep_run
    · exact hinv.lenB
    · exact hinv.pref
  · simp [emitBipPairs]
  · rw [hsll0.head_eq]
  · refine ⟨rfl, hsll0.head_eq ▸ hsll0, rfl, ?_⟩
    simpa [emitBipPairs] using hpref

/-- Helper: mark `bdOut[0..bdLen-1]` with `1` in `vMark`, then assign `aLen + j + 2` to each
internal vertex `vOut[i]` with `vMark[vOut[i]] == 0`, returning `intCnt` (`|V(A) \ bd(A)|`). -/
wram_def hgMarkInternalVerts (descP, vOut, vLen, bdOut, bdLen, aLen) {
  vMarkP := mem[descP + 3]
  j := 0
  while j < bdLen {
    v := mem[bdOut + j]
    mem[vMarkP + v] := 1
    j := j + 1
  }
  intCnt := 0
  i := 0
  while i < vLen {
    v := mem[vOut + i]
    c := mem[vMarkP + v]
    if c == 0 {
      mem[vMarkP + v] := aLen + intCnt + 2
      intCnt := intCnt + 1
    }
    i := i + 1
  }
  return intCnt
}

def hgMarkInternalVertsSpec (w : ℕ) : Spec (HGLayout × HGState × List ℕ × ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (L, S, vOut, vLen, bdOut, bdLen, aLen) args =>
    ⨆ (vOutP : ℕ) (bdOutP : ℕ),
      ⌜args = [L.descP, vOutP, vLen, bdOutP, bdLen, aLen] ∧ S.Valid ∧
        vLen ≤ vOut.length ∧ bdLen ≤ bdOut.length ∧
        (vOut.take vLen).Nodup ∧
        (∀ v ∈ vOut.take vLen, v < S.capV) ∧
        (∀ v ∈ bdOut.take bdLen, v ∈ vOut.take vLen) ∧
        aLen + vLen + 2 < 2 ^ w ∧
        L.descP + 13 < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
        vOutP + vOut.length < 2 ^ w ∧ bdOutP + bdOut.length < 2 ^ w⌝ *
      hgAssn L S * Assn.list vOutP vOut * Assn.list bdOutP bdOut
  post := fun (L, S, vOut, vLen, bdOut, bdLen, aLen) args intCnt =>
    ⨆ (vOutP : ℕ) (bdOutP : ℕ) (vMark : List ℕ) (intV : List ℕ),
      ⌜args = [L.descP, vOutP, vLen, bdOutP, bdLen, aLen] ∧
        intCnt = intV.length ∧ intV.Nodup ∧
        intV.toFinset = (vOut.take vLen).toFinset \ (bdOut.take bdLen).toFinset ∧
        vMark.length = S.capV ∧
        (∀ j (hj : j < intV.length), vMark.getD (intV[j]'hj) 0 = aLen + j + 2) ∧
        (∀ v ∈ bdOut.take bdLen, vMark.getD v 0 = 1) ∧
        (∀ v < S.capV, v ∉ vOut.take vLen → vMark.getD v 0 = 0)⌝ *
      hgAssn L { S with vMark := vMark } * Assn.list vOutP vOut * Assn.list bdOutP bdOut

private structure MarkBdLoopInv (S : HGState) (bdOut : List ℕ) (bdLen j : ℕ) (vm : List ℕ) : Prop where
  hj : j ≤ bdLen
  lenM : vm.length = S.capV
  val : ∀ v < S.capV, vm.getD v 0 = if v ∈ bdOut.take j then 1 else 0

private structure MarkIntLoopInv (S : HGState) (vOut bdOut : List ℕ) (vLen bdLen aLen i : ℕ)
    (vm intV : List ℕ) : Prop where
  hi : i ≤ vLen
  lenM : vm.length = S.capV
  nd : intV.Nodup
  intV_eq : intV = (vOut.take i).filter (fun v => decide (v ∉ bdOut.take bdLen))
  at_idx : ∀ k (hk : k < intV.length), vm.getD (intV[k]'hk) 0 = aLen + k + 2
  at_bd : ∀ v ∈ bdOut.take bdLen, vm.getD v 0 = 1
  unseen : ∀ v < S.capV, v ∉ bdOut.take bdLen → v ∉ vOut.take i → vm.getD v 0 = 0

theorem hgMarkInternalVerts_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some hgMarkInternalVerts) :
    Meets w p f ((hgMarkInternalVertsSpec w).withCost fun x _ => 70 * x.2.2.2.1 + 40 * x.2.2.2.2.2.1 + 90) := by
  sep_enter ⟨L, S, vOut, vLen, bdOut, bdLen, aLen⟩ with hV hleV hleB hndV hltV hbdSub hfitW hdesc hvM hvOutP hbdOutP
  sep_apply (hgOps_assn_unfold L S)
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP)
  sep_step; sep_step
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  sep_apply (hgOps_assn_unfold L { S with vMark := S.vMark }).symm
  -- Loop 1: mark `bdOut[0..bdLen-1]` with `1`
  sep_while (fun (q : ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, vOutP, vLen, bdOutP, bdLen, aLen, L.vMarkP, q.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2],
      MarkBdLoopInv S bdOut bdLen q.1 q.2.1,
      40 * (bdLen - q.1) + 70 * vLen + 50,
      [hgAssn L { S with vMark := q.2.1 }, Assn.list vOutP vOut, Assn.list bdOutP bdOut]⟩ : SInv))
    (fun q => bdLen - q.1)
    from (0, S.vMark, 0, 0, 0, 0)
    with ⟨j, vm, v_r, ic_r, i_r, c_r⟩
  · have hj_bo : j < bdOut.length := lt_of_lt_of_le hcond hleB
    wr_set v₀ := bdOut[j]'hj_bo
    have hv_in_bd : v₀ ∈ bdOut.take bdLen := hgOps_getElem_mem_take hcond hleB
    have hv_lt : v₀ < S.capV := hltV v₀ (hbdSub v₀ hv_in_bd)
    have htake_succ : bdOut.take (j + 1) = bdOut.take j ++ [v₀] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj_bo, Option.toList_some]
    have hlm := hinv.lenM
    sep_apply (hgOps_assn_unfold L { S with vMark := vm })
    sep_step; sep_step
    sep_apply (hgOps_assn_unfold L { S with vMark := vm.set v₀ 1 }).symm
    sep_step
    refine ⟨by wr_omega, by simp [hlm], fun u hu => ?_⟩
    simp only [htake_succ, List.mem_append, List.mem_singleton]
    by_cases huv : u = v₀
    · subst u; rw [hg_getD_set_self (by wr_omega : v₀ < vm.length), ite_eq_left (Or.inr rfl)]
    · rw [hg_getD_set_ne (Ne.symm huv), hinv.val u hu]
      by_cases hm : u ∈ bdOut.take j
      · rw [ite_eq_left hm, ite_eq_left (Or.inl hm)]
      · rw [ite_eq_right hm, ite_eq_right (by tauto)]
  · have hjeq : j = bdLen := by have := hinv.hj; wr_omega
    subst j
    sep_step; sep_step
    -- Loop 2: assign `aLen + intCnt + 2` to internal vertices in `vOut[0..vLen-1]`
    sep_while (fun (q : ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      (⟨[L.descP, vOutP, vLen, bdOutP, bdLen, aLen, L.vMarkP, bdLen, q.2.2.2.1, q.2.2.1.length, q.1, q.2.2.2.2],
        MarkIntLoopInv S vOut bdOut vLen bdLen aLen q.1 q.2.1 q.2.2.1,
        70 * (vLen - q.1) + 25,
        [hgAssn L { S with vMark := q.2.1 }, Assn.list vOutP vOut, Assn.list bdOutP bdOut]⟩ : SInv))
      (fun q => vLen - q.1)
      from (0, vm, [], v_r, c_r)
      with ⟨i, vm₂, intV, v_r2, c_r2⟩
    · have hi_vo : i < vOut.length := lt_of_lt_of_le hcond_1 hleV
      wr_set v₀ := vOut[i]'hi_vo
      have hv_in : v₀ ∈ vOut.take vLen := hgOps_getElem_mem_take hcond_1 hleV
      have hv_lt : v₀ < S.capV := hltV v₀ hv_in
      have hv_not_prev : v₀ ∉ vOut.take i := by
        intro hm
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hm
        have hk_i : k < i := by rw [List.length_take] at hk; wr_omega
        rw [List.getElem_take] at hkeq
        have hinj := List.nodup_iff_injective_getElem.mp hndV
        have h1 : k < (vOut.take vLen).length := by rw [List.length_take]; wr_omega
        have h2 : i < (vOut.take vLen).length := by rw [List.length_take]; wr_omega
        have hfi := hinj (a₁ := ⟨k, h1⟩) (a₂ := ⟨i, h2⟩) (by simpa [v₀] using hkeq)
        have : k = i := congrArg Fin.val hfi; wr_omega
      have htake_succ : vOut.take (i + 1) = vOut.take i ++ [v₀] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi_vo, Option.toList_some]
      have hlm2 := hinv_1.lenM
      have hlt_vm2 : v₀ < vm₂.length := by wr_omega
      have hvm2_g : vm₂[v₀]'hlt_vm2 = vm₂.getD v₀ 0 := by
        conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_vm2]
        rfl
      have hint_le_i : intV.length ≤ i := by
        rw [hinv_1.intV_eq]
        exact (List.length_filter_le _ _).trans (List.length_take_le i vOut)
      sep_apply (hgOps_assn_unfold L { S with vMark := vm₂ })
      sep_step
      sep_step; rw [hvm2_g] at hc; subst hc
      sep_step -- if c == 0
      · have hv_not_bd : v₀ ∉ bdOut.take bdLen := fun hbd => by
          have := hinv_1.at_bd v₀ hbd; wr_omega
        sep_step; sep_step; sep_step
        sep_apply (hgOps_assn_unfold L { S with vMark := vm₂.set v₀ (aLen + intV.length + 2) }).symm
        sep_step
        sep_exists (i + 1, vm₂.set v₀ (aLen + intV.length + 2), intV ++ [v₀], v₀, vm₂.getD v₀ 0)
        refine ⟨by wr_omega, by simp [hlm2], ?_, ?_, fun k hk => ?_, fun u hu => ?_, fun u hu hub hun => ?_⟩
        · rw [List.nodup_append]
          refine ⟨hinv_1.nd, List.nodup_singleton v₀, fun x hx y hy heq => ?_⟩
          rw [List.mem_singleton.mp hy] at heq; subst heq
          rw [hinv_1.intV_eq, List.mem_filter] at hx
          exact hv_not_prev hx.1
        · simp only [htake_succ, List.filter_append, List.filter_cons, decide_eq_true hv_not_bd,
            List.filter_nil, ↓reduceIte, hinv_1.intV_eq]
        · by_cases hkl : k < intV.length
          · have hget : (intV ++ [v₀])[k]'hk = intV[k]'hkl := List.getElem_append_left hkl
            rw [hget]
            have hne : intV[k]'hkl ≠ v₀ := fun heq => by
              have hm : v₀ ∈ intV := heq ▸ List.getElem_mem hkl
              rw [hinv_1.intV_eq, List.mem_filter] at hm; exact hv_not_prev hm.1
            rw [hg_getD_set_ne (Ne.symm hne)]; exact hinv_1.at_idx k hkl
          · have hkeq : k = intV.length := by simp at hk; wr_omega
            subst k
            have hget : (intV ++ [v₀])[intV.length]'hk = v₀ := by simp
            rw [hget, hg_getD_set_self hlt_vm2]
        · have hne : u ≠ v₀ := fun heq => hv_not_bd (heq ▸ hu)
          rw [hg_getD_set_ne (Ne.symm hne)]; exact hinv_1.at_bd u hu
        · rw [htake_succ, List.mem_append, List.mem_singleton, not_or] at hun
          rw [hg_getD_set_ne (Ne.symm hun.2)]; exact hinv_1.unseen u hu hub hun.1
      · have hv_in_bd : v₀ ∈ bdOut.take bdLen := by
          by_contra hnot
          have := hinv_1.unseen v₀ hv_lt hnot hv_not_prev; wr_omega
        sep_step
        sep_apply (hgOps_assn_unfold L { S with vMark := vm₂ }).symm
        sep_step
        refine ⟨by wr_omega, hlm2, hinv_1.nd, ?_, hinv_1.at_idx, hinv_1.at_bd, fun u hu hub hun => ?_⟩
        · simp only [htake_succ, List.filter_append, List.filter_cons,
            decide_eq_false (show ¬ v₀ ∉ bdOut.take bdLen from not_not.mpr hv_in_bd),
            Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil, hinv_1.intV_eq]
        · rw [htake_succ, List.mem_append, List.mem_singleton, not_or] at hun
          exact hinv_1.unseen u hu hub hun.1
    · have hieq : i = vLen := by have := hinv_1.hi; wr_omega
      subst i
      sep_run
      · exact hinv_1.nd
      · rw [hinv_1.intV_eq]; ext u; simp [Finset.mem_sdiff]
      · exact hinv_1.lenM
      · exact hinv_1.at_idx
      · exact hinv_1.at_bd
      · intro u hu hun
        exact hinv_1.unseen u hu (fun hbd => hun (hbdSub u hbd)) hun
    · refine ⟨Nat.zero_le _, hinv.lenM, List.nodup_nil, by simp, fun _ h => by simp at h,
        fun v hv => by rw [hinv.val v (hltV v (hbdSub v hv)), ite_eq_left hv],
        fun v hv hnb _ => by rw [hinv.val v hv, ite_eq_right hnb]⟩
  · refine ⟨Nat.zero_le _, hV.len_vMark, fun v hv => ?_⟩
    simp only [List.take_zero, List.not_mem_nil, ↓reduceIte]
    rw [hV.vMark_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; wr_omega),
      List.getElem_replicate]; rfl

/-- **Korhonen, Lemma 3.13 (`lem:alg_internal_comps`)**:
Given a duplicate-free list `A` of active hyperedges of `G`, builds the bipartite graph
`(A, V(A) \ bd(A))`, runs `incBuild` and `components` (`MinorDecomp.Wram`), restores `G` unchanged,
and writes valid component labels `L` at `compPtr` (stored in `outHdr + 2`) with
`L[i] = L[j] ↔ A[j] ∈ G.intComp A A[i]`, returning the number of internal components `c`, in
`O(edgeSetWork G A) = O(|A| · (rank(G) + 1) + 1)` time. -/
wram_def hgInternalComps (computeBdP markIntP emitBipP clearMarksP incBuildP compP : ℕ)
    (descP, aPtr, aLen, vOut, bdOut, outHdr, bipBuf, tankP) {
  bdLen := computeBdP(descP, aPtr, aLen, vOut, bdOut, outHdr)
  vLen := mem[outHdr]
  intCnt := markIntP(descP, vOut, vLen, bdOut, bdLen, aLen)
  nBip := aLen + intCnt
  mBip := 0
  i := 0
  while i < aLen {
    e := mem[aPtr + i]
    mBip := emitBipP(descP, e, i, bipBuf + 2, mBip)
    i := i + 1
  }
  mem[bipBuf] := nBip
  mem[bipBuf + 1] := mBip
  x := clearMarksP(descP, vOut, vLen)
  h2 := incBuildP(bipBuf, tankP)
  c := compP(tankP, tankP + nBip + 1, nBip, h2)
  mem[outHdr + 2] := h2
  return c
}

def hgInternalCompsSpec (w : ℕ) : Spec (HGLayout × HGState × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (L, S, A, vOut, bdOut, bipEsBuf) args =>
    ⨆ (aPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ) (a0 : ℕ) (a1 : ℕ) (a2 : ℕ)
      (bipBuf : ℕ) (b0 : ℕ) (b1 : ℕ) (tankP : ℕ) (remTank : ℕ),
      let sumInc := (A.map fun e => (S.toHGraph.inc e).card).sum
      let tankNeed := 3 * (A.length + sumInc) + 1 + 4 * sumInc
      ⌜args = [L.descP, aPtr, A.length, vOutP, bdOutP, outHdr, bipBuf, tankP] ∧
        S.Valid ∧ A.Nodup ∧ (∀ e ∈ A, e ∈ S.toHGraph.edges) ∧
        sumInc ≤ vOut.length ∧ sumInc ≤ bdOut.length ∧
        2 * sumInc ≤ bipEsBuf.length ∧
        A.length + sumInc + 2 < 2 ^ w ∧
        L.descP + 13 < 2 ^ w ∧ L.vDegP + S.capV < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
        L.eIncHeadP + S.capE < 2 ^ w ∧ L.incVP + S.capI < 2 ^ w ∧ L.eiNextP + S.capI < 2 ^ w ∧
        aPtr + A.length < 2 ^ w ∧ vOutP + vOut.length < 2 ^ w ∧
        bdOutP + bdOut.length < 2 ^ w ∧ outHdr + 3 < 2 ^ w ∧
        bipBuf + 2 + bipEsBuf.length < 2 ^ w ∧
        tankP + tankNeed < 2 ^ w⌝ *
      hgAssn L S * Assn.list aPtr A * Assn.list vOutP vOut * Assn.list bdOutP bdOut *
      (outHdr ↦ a0) * (outHdr + 1 ↦ a1) * (outHdr + 2 ↦ a2) *
      (bipBuf ↦ b0) * (bipBuf + 1 ↦ b1) * Assn.list (bipBuf + 2) bipEsBuf *
      Assn.tank tankP (tankNeed + remTank)
  post := fun (L, S, A, _vOut, _bdOut, _bipEsBuf) args c =>
    ⨆ (aPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ)
      (bipBuf : ℕ) (tankP : ℕ)
      (vOut' : List ℕ) (bdOut' : List ℕ) (vLen : ℕ) (bdLen : ℕ)
      (h2 : ℕ) (compLabels : List ℕ),
      ⌜args = [L.descP, aPtr, A.length, vOutP, bdOutP, outHdr, bipBuf, tankP] ∧
        A.length ≤ compLabels.length ∧
        (∀ i < A.length, compLabels.getD i 0 < c) ∧
        (∀ i < A.length, compLabels.getD i 0 ≤ i) ∧
        (∀ i (hi : i < A.length), ∀ j (hj : j < A.length),
          compLabels.getD i 0 = compLabels.getD j 0 ↔
            A[j]'hj ∈ S.toHGraph.intComp A.toFinset (A[i]'hi))⌝ *
      hgAssn L S * Assn.list aPtr A * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
      (outHdr ↦ vLen) * (outHdr + 1 ↦ bdLen) * (outHdr + 2 ↦ h2) *
      Assn.list h2 compLabels * Assn.gc

private structure BipBuildInv (S : HGState) (A vMark : List ℕ) (bufLen i : ℕ)
    (es : List (ℕ × ℕ)) (buf : List ℕ) : Prop where
  hi : i ≤ A.length
  lenB : buf.length = bufLen
  lenE : es.length ≤ ((A.take i).map fun e => (S.toHGraph.inc e).card).sum
  pref : buf.take (es.length + es.length) = hgFlatPairs es
  es_eq : es = (List.range i).flatMap fun k =>
    emitBipPairs S.incV vMark (S.eSlots (A.getD k 0)) k

theorem hgInternalComps_meets {w : ℕ} {p : Program}
    {f computeBdP markIntP emitBipP clearMarksP incBuildP compP : ℕ}
    (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (hgInternalComps computeBdP markIntP emitBipP clearMarksP incBuildP compP))
    (hbd : Meets w p computeBdP ((hgComputeBdSpec w).withCost fun x _ => 220 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 150))
    (hmi : Meets w p markIntP ((hgMarkInternalVertsSpec w).withCost fun x _ => 70 * x.2.2.2.1 + 40 * x.2.2.2.2.2.1 + 90))
    (hem : Meets w p emitBipP ((hgEmitBipEdgeSpec w).withCost fun x _ => 80 * (x.2.1.toHGraph.inc x.2.2.2.1).card + 80))
    (hclr : Meets w p clearMarksP ((hgClearMarksSpec w).withCost fun x _ => 40 * x.2.2.2.2 + 40))
    (hinc : Meets w p incBuildP ((MinorDecomp.Wram.incBuildSpec w).withCost fun x _ =>
      MinorDecomp.Wram.incBuildCost x.1.n x.1.m))
    (hcomp : Meets w p compP ((MinorDecomp.Wram.componentsSpec w).withCost fun x _ =>
      MinorDecomp.Wram.componentsCost x.1.n x.1.m)) :
    Meets w p f ((hgInternalCompsSpec w).withCost fun x _ => 1700 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 1200) := by
  sep_enter ⟨L, S, A, vOut, bdOut, bipEsBuf⟩ with hV hndA hAsub hcapVOut hcapBOut hcapBip hfitA hdesc hvD hvM heH hiV heiN haP hvOutP hbdOutP hhdrP hbipP htankP
  wr_set sumInc := (A.map fun e => (S.toHGraph.inc e).card).sum
  wr_set tankNeed := 3 * (A.length + sumInc) + 1 + 4 * sumInc
  have hsum_split : ∀ i ≤ A.length,
      ((A.take i).map fun e => (S.toHGraph.inc e).card).sum +
      ((A.drop i).map fun e => (S.toHGraph.inc e).card).sum = sumInc := fun i _ => by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have hVcard_le : (S.toHGraph.edgeVerts A.toFinset).card ≤ sumInc :=
    hgOps_edgeVerts_card_le_sum_inc S.toHGraph A
  have hlam_le : S.toHGraph.lam A.toFinset ≤ sumInc := hgOps_lam_le_sum_inc S.toHGraph hAsub
  sep_step from (L, S, A, vOut, bdOut)
  sep_step
  have hvLen_eq : vLen = (S.toHGraph.edgeVerts A.toFinset).card := by assumption
  have hbdLen_eq : bdLen = S.toHGraph.lam A.toFinset := by assumption
  have hvOut'_nd : (vOut'.take vLen).Nodup := by assumption
  have hvOut'_set : (vOut'.take vLen).toFinset = S.toHGraph.edgeVerts A.toFinset := by assumption
  have hbdOut'_set : (bdOut'.take bdLen).toFinset = S.toHGraph.bd A.toFinset := by rw [hbdLen_eq]; assumption
  have hvOut'_ltV : ∀ v ∈ vOut'.take vLen, v < S.capV := fun v hv => by
    rw [← List.mem_toFinset, hvOut'_set] at hv
    obtain ⟨e, heA, hve⟩ := HGraph.mem_edgeVerts.mp hv
    have ⟨he_lt, ha⟩ := hV.mem_edges_iff.mp (hAsub e (List.mem_toFinset.mp heA))
    simp only [HGState.toHGraph, List.mem_toFinset, List.mem_map] at hve
    obtain ⟨s, hs, rfl⟩ := hve
    exact (((hV.eSLL e (lt_of_lt_of_le he_lt hV.edgeNext_le)).1 ha).2.2.2 s hs).2
  have hbdSubV : ∀ v ∈ bdOut'.take bdLen, v ∈ vOut'.take vLen := fun v hv => by
    rw [← List.mem_toFinset, hvOut'_set]
    have hAsub' : A.toFinset ⊆ S.toHGraph.edges := fun e he => hAsub e (List.mem_toFinset.mp he)
    exact S.toHGraph.bd_subset_edgeVerts hAsub' (by rw [← hbdOut'_set, List.mem_toFinset]; exact hv)
  sep_step from (L, S, vOut', vLen, bdOut', bdLen, A.length)
  have hint_nd : intV.Nodup := by assumption
  have hint_set : intV.toFinset = (vOut'.take vLen).toFinset \ (bdOut'.take bdLen).toFinset := by assumption
  have hint_set' : intV.toFinset = S.toHGraph.edgeVerts A.toFinset \ S.toHGraph.bd A.toFinset := by
    rw [hint_set, hvOut'_set, hbdOut'_set]
  have hint_le_vLen : intV.length ≤ vLen := by
    have h1 := List.toFinset_card_of_nodup hint_nd
    have h2 : intV.toFinset.card ≤ (vOut'.take vLen).toFinset.card :=
      Finset.card_le_card (by rw [hint_set]; exact Finset.sdiff_subset)
    have h3 : (vOut'.take vLen).toFinset.card = vLen := by
      rw [hvOut'_set, hvLen_eq]
    wr_omega
  sep_step; sep_step; sep_step
  -- Loop: emit bipartite edges for `i = 0 .. A.length - 1`
  sep_while (fun (q : ℕ × List (ℕ × ℕ) × List ℕ × ℕ) =>
    (⟨[L.descP, aPtr, A.length, vOutP, bdOutP, outHdr, bipBuf, tankP,
       bdLen, vLen, intV.length, A.length + intV.length, q.2.1.length, q.1, q.2.2.2, 0, 0, 0],
      BipBuildInv S A vMark bipEsBuf.length q.1 q.2.1 q.2.2.1,
      130 * ((A.drop q.1).map fun e => (S.toHGraph.inc e).card + 1).sum +
        40 * vLen +
        MinorDecomp.Wram.incBuildCost (A.length + intV.length) sumInc +
        MinorDecomp.Wram.componentsCost (A.length + intV.length) sumInc + 200,
      [hgAssn L { S with vMark := vMark }, Assn.list aPtr A, Assn.list vOutP vOut',
        Assn.list bdOutP bdOut', (outHdr ↦ vLen), (outHdr + 1 ↦ bdLen), (outHdr + 2 ↦ a2),
        (bipBuf ↦ b0), (bipBuf + 1 ↦ b1), Assn.list (bipBuf + 2) q.2.2.1,
        Assn.tank tankP (tankNeed + remTank)]⟩ : SInv))
    (fun q => A.length - q.1)
    from (0, [], bipEsBuf, 0)
    with ⟨i, es, buf, e_r⟩
  · wr_set e₀ := A[i]'hcond
    have he₀ : e₀ ∈ S.toHGraph.edges := hAsub e₀ (List.getElem_mem hcond)
    have hdrop_eq : A.drop i = e₀ :: A.drop (i + 1) := List.drop_eq_getElem_cons hcond
    have htake_eq : A.take (i + 1) = A.take i ++ [e₀] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hcond, Option.toList_some]
    have hs_part := hsum_split i (le_of_lt hcond)
    rw [hdrop_eq, List.map_cons, List.sum_cons] at hs_part
    have hlen_b := hinv.lenB
    have hlen_e := hinv.lenE
    have hpref_e := hinv.pref
    sep_step
    sep_step from (L, S, vMark, e₀, i, es, buf)
    sep_step
    wr_set newEs := es ++ emitBipPairs S.incV vMark (S.eSlots e₀) i
    sep_exists (i + 1, newEs, buf', e₀)
    · rw [hdrop_eq, List.map_cons, List.sum_cons]; wr_omega
    · refine ⟨by wr_omega, by rw [‹buf'.length = buf.length›]; exact hlen_b, ?_, by assumption, ?_⟩
      · rw [htake_eq, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have h1 : (emitBipPairs S.incV vMark (S.eSlots e₀) i).length ≤ (S.eSlots e₀).length := by
          simp only [emitBipPairs, List.length_map]; exact List.length_filter_le _ _
        have ⟨he_lt, ha⟩ := hV.mem_edges_iff.mp he₀
        have h2 : (S.eSlots e₀).length = (S.toHGraph.inc e₀).card := by
          rw [((hV.eSLL e₀ (lt_of_lt_of_le he_lt hV.edgeNext_le)).1 ha).2.1, hV.eSize_eq_card_inc he₀]
        simp only [newEs, List.length_append]; wr_omega
      · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← hinv.es_eq]
        have hgetA : A.getD i 0 = e₀ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcond]; rfl
        rw [hgetA]
  · -- Loop exit: `es` is the full bipartite edge list!
    have hieq : i = A.length := by have := hinv.hi; wr_omega
    subst i
    have htake_all : A.take A.length = A := List.take_length
    have hes_le_sum : es.length ≤ sumInc := by
      have h1 := hinv.lenE; rw [htake_all] at h1; exact h1
    have hes_props : (∀ p ∈ es, ∃ (k : ℕ) (hk : k < A.length) (j : ℕ) (hj : j < intV.length),
        p = (k, A.length + j) ∧ intV[j]'hj ∈ S.toHGraph.inc (A[k]'hk)) ∧
        (∀ k (hk : k < A.length), ∀ j (hj : j < intV.length),
          intV[j]'hj ∈ S.toHGraph.inc (A[k]'hk) → (k, A.length + j) ∈ es) := by
      have hvM_at : ∀ j (hj : j < intV.length), vMark.getD (intV[j]'hj) 0 = A.length + j + 2 := by assumption
      have hvM_bd : ∀ v ∈ bdOut'.take bdLen, vMark.getD v 0 = 1 := by assumption
      have hvM_out : ∀ v < S.capV, v ∉ vOut'.take vLen → vMark.getD v 0 = 0 := by assumption
      constructor
      · intro p hp
        rw [hinv.es_eq, List.mem_flatMap] at hp
        obtain ⟨k, hk, hpe⟩ := hp
        rw [List.mem_range] at hk
        have hgetA : A.getD k 0 = A[k]'hk := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
        rw [hgetA, emitBipPairs, List.mem_map] at hpe
        obtain ⟨s, hs, rfl⟩ := hpe
        rw [List.mem_filter, decide_eq_true_eq] at hs
        have hek := hAsub (A[k]'hk) (List.getElem_mem hk)
        have ⟨hek_lt, hak⟩ := hV.mem_edges_iff.mp hek
        wr_set v := S.incV.getD s 0
        have hv_lt : v < S.capV := (((hV.eSLL (A[k]'hk) (lt_of_lt_of_le hek_lt hV.edgeNext_le)).1 hak).2.2.2 s hs.1).2
        have hv_inc : v ∈ S.toHGraph.inc (A[k]'hk) := by
          simp only [HGState.toHGraph, List.mem_toFinset, List.mem_map]; exact ⟨s, hs.1, rfl⟩
        have hv_inV : v ∈ vOut'.take vLen := by
          rw [← List.mem_toFinset, hvOut'_set]
          exact HGraph.mem_edgeVerts.mpr ⟨A[k]'hk, List.mem_toFinset.mpr (List.getElem_mem hk), hv_inc⟩
        have hv_not_bd : v ∉ bdOut'.take bdLen := fun hbd => by
          have := hvM_bd v hbd; wr_omega
        have hv_int : v ∈ intV := by
          rw [← List.mem_toFinset, hint_set, Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset]
          exact ⟨hv_inV, hv_not_bd⟩
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hv_int
        refine ⟨k, hk, j, hj, ?_, by rw [hjeq]; exact hv_inc⟩
        have hmj := hvM_at j hj
        rw [hjeq] at hmj
        exact Prod.ext rfl (by wr_omega)
      · intro k hk j hj hinc
        rw [hinv.es_eq, List.mem_flatMap]
        refine ⟨k, List.mem_range.mpr hk, ?_⟩
        have hgetA : A.getD k 0 = A[k]'hk := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
        rw [hgetA, emitBipPairs, List.mem_map]
        simp only [HGState.toHGraph, List.mem_toFinset, List.mem_map] at hinc
        obtain ⟨s, hs, hvs⟩ := hinc
        have hmj := hvM_at j hj
        refine ⟨s, List.mem_filter.mpr ⟨hs, decide_eq_true (by rw [hvs, hmj]; wr_omega)⟩, ?_⟩
        exact Prod.ext rfl (by rw [hvs, hmj]; wr_omega)
    wr_set Gbip := internalBipGraph A intV es
    have hGbip_valid : Gbip.IsValid := fun p hp => by
      obtain ⟨k, hk, j, hj, rfl, _⟩ := hes_props.1 p hp
      dsimp only [Gbip, internalBipGraph]; wr_omega
    sep_step; sep_step
    sep_step from (L, S, vMark, vOut', vLen)
    have hsplit_buf : buf = hgFlatPairs es ++ buf.drop (es.length + es.length) := by
      rw [← hinv.pref, List.take_append_drop]
    have hG_enc : (bipBuf ↦ Gbip.n) * (bipBuf + 1 ↦ Gbip.m) * Assn.list (bipBuf + 2) (hgFlatPairs es) =
        Assn.list bipBuf Gbip.encode := by
      have hflat_eq : hgFlatPairs es = Gbip.edges.flatMap (fun e => [e.1, e.2]) := rfl
      rw [hflat_eq]
      unfold Graph.encode encPairs
      simp only [Graph.m, Assn.list_cons]
      have h2 : bipBuf + 1 + 1 = bipBuf + 2 := by wr_omega
      rw [h2]; ac_rfl
    have hbuf_split_assn : Assn.list (bipBuf + 2) buf =
        Assn.list (bipBuf + 2) (hgFlatPairs es) *
        Assn.list (bipBuf + 2 + (es.length + es.length)) (buf.drop (es.length + es.length)) := by
      conv_lhs => rw [hsplit_buf]
      rw [Assn.list_append, hgFlatPairs_length]
    sep_apply hbuf_split_assn
    have hnBip_eq : A.length + intV.length = Gbip.n := rfl
    have hmBip_eq : es.length = Gbip.m := rfl
    rw [hnBip_eq, hmBip_eq]
    sep_apply hG_enc
    have htank_split : tankNeed + remTank =
        (Gbip.n + 1 + (Gbip.m + Gbip.m) + (Gbip.m + Gbip.m)) +
        ((Gbip.n + Gbip.n) + (tankNeed - (3 * Gbip.n + 1 + 4 * Gbip.m) + remTank)) := by
      have : Gbip.n ≤ A.length + sumInc := by dsimp only [Gbip, internalBipGraph]; wr_omega
      dsimp only [tankNeed]; wr_omega
    rw [htank_split]
    sep_step from (Gbip, (Gbip.n + Gbip.n) + (tankNeed - (3 * Gbip.n + 1 + 4 * Gbip.m) + remTank))
    sep_apply (show MinorDecomp.Wram.incAssn tankP (tankP + Gbip.n + 1)
        (tankP + Gbip.n + 1 + (Gbip.m + Gbip.m)) Gbip =
      Assn.adj tankP (tankP + Gbip.n + 1) Gbip.n (MinorDecomp.Wram.incNbrList Gbip) *
        Assn.list (tankP + Gbip.n + 1 + (Gbip.m + Gbip.m))
          (targets Gbip.n (MinorDecomp.Wram.incEidList Gbip)) from rfl)
    sep_step from (Gbip, tankNeed - (3 * Gbip.n + 1 + 4 * Gbip.m) + remTank)
    sep_step
    have hcomp_elim : ∀ (h2_p : ℕ),
        MinorDecomp.Wram.compLabelsAssn h2_p Gbip c ≤
        ⨆ (compLabels : List ℕ),
          ⌜A.length ≤ compLabels.length ∧
            (∀ k < A.length, compLabels.getD k 0 < c) ∧
            (∀ k < A.length, compLabels.getD k 0 ≤ k) ∧
            (∀ i (hi : i < A.length), ∀ j (hj : j < A.length),
              compLabels.getD i 0 = compLabels.getD j 0 ↔
                A[j]'hj ∈ S.toHGraph.intComp A.toFinset (A[i]'hi))⌝ *
          Assn.list h2_p compLabels := by
      intro h2_p
      refine iSup_le fun compL => ?_
      refine Assn.pure_mul_le.mpr fun hCL => ?_
      refine le_trans ?_ (Assn.le_iSup_of compL le_rfl)
      have hlen_cL : A.length ≤ compL.length := by
        rw [hCL.1]; dsimp only [Gbip, internalBipGraph]; wr_omega
      have hlt_cL : ∀ k < A.length, compL.getD k 0 < c := fun k hk =>
        hCL.2.1 k (by dsimp only [Gbip, internalBipGraph]; wr_omega)
      have hiff_cL : ∀ i (hi : i < A.length), ∀ j (hj : j < A.length),
          compL.getD i 0 = compL.getD j 0 ↔
            A[j]'hj ∈ S.toHGraph.intComp A.toFinset (A[i]'hi) := fun i hi j hj => by
        rw [hCL.2.2.1 i (by dsimp only [Gbip, internalBipGraph]; wr_omega)
          j (by dsimp only [Gbip, internalBipGraph]; wr_omega)]
        exact internalBipGraph_reachable_iff hndA hint_set' hes_props.1 hes_props.2 hi hj
      have hle_cL : ∀ k < A.length, compL.getD k 0 ≤ k := fun k hk =>
        MinorDecomp.Wram.IsCompLabels.getD_le hCL (by dsimp only [Gbip, internalBipGraph]; wr_omega)
      rw [Assn.pure_of_holds ⟨hlen_cL, hlt_cL, hle_cL, hiff_cL⟩, one_mul]
    sep_apply (hcomp_elim (tankP + Gbip.n + 1 + (Gbip.m + Gbip.m) + (Gbip.m + Gbip.m)))
    have hcost_mono : MinorDecomp.Wram.incBuildCost Gbip.n Gbip.m +
        MinorDecomp.Wram.componentsCost Gbip.n Gbip.m ≤
        MinorDecomp.Wram.incBuildCost Gbip.n sumInc +
        MinorDecomp.Wram.componentsCost Gbip.n sumInc := by
      dsimp only [MinorDecomp.Wram.incBuildCost, MinorDecomp.Wram.componentsCost]
      wr_omega
    sep_run
    have hcr_nonneg : (0 : ℤ) ≤
        130 * ↑(List.map (fun e ↦ (S.toHGraph.inc e).card + 1) (List.drop A.length A)).sum + 40 * ↑vLen +
          ↑(MinorDecomp.Wram.incBuildCost Gbip.n sumInc) +
          ↑(MinorDecomp.Wram.componentsCost Gbip.n sumInc) + 200 - 14 - ↑(40 * vLen + 40) - 5 -
          ↑(MinorDecomp.Wram.incBuildCost Gbip.n Gbip.m) - 4 -
          ↑(MinorDecomp.Wram.componentsCost Gbip.n Gbip.m) - 18 := by
      wr_omega
    exact Assn.NoDebt.le_gc (Assn.NoDebt.mul (Assn.noDebt_credits hcr_nonneg)
      (Assn.NoDebt.mul (Assn.noDebt_list _ _) (Assn.NoDebt.mul (Assn.noDebt_list _ _)
        (Assn.NoDebt.mul (Assn.noDebt_list _ _)
          (Assn.NoDebt.mul ((Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _))
            (Assn.NoDebt.mul (Assn.noDebt_block _ _) (Assn.noDebt_tank _ _)))))))
  · have hsum_le := hgOps_sum_inc_le_edgeSetWork S.toHGraph A
    have hlen_le := hgOps_len_le_edgeSetWork S.toHGraph A
    have hinc_c : MinorDecomp.Wram.incBuildCost (A.length + intV.length) sumInc ≤
        200 * (A.length + sumInc) + 200 * sumInc + 200 := by
      dsimp only [MinorDecomp.Wram.incBuildCost]; wr_omega
    have hcomp_c : MinorDecomp.Wram.componentsCost (A.length + intV.length) sumInc ≤
        170 * (A.length + sumInc) + 90 * sumInc + 100 := by
      dsimp only [MinorDecomp.Wram.componentsCost]; wr_omega
    simp only [edgeSetWork, List.drop_zero] at hsum_le hlen_le ⊢
    wr_omega
  · refine ⟨Nat.zero_le _, rfl, by simp, by simp [hgFlatPairs], by simp⟩

/-! ## Bundled deterministic module `hgOpsMod` (Korhonen, Lemmas 3.9–3.13) -/

/-- Complete deterministic Word-RAM module for hypergraph operations (Korhonen, Lemmas 3.9–3.13).
Calls `incBuild` (`MinorDecomp.Wram.incMod`) and `components` (`MinorDecomp.Wram.compMod`). -/
def hgOpsMod : Module String :=
  ⟨[("hgInit", fun _ => hgInit),
    ("hgAddEdge", fun _ => hgAddEdge),
    ("hgAddInc", fun _ => hgAddInc),
    ("hgUnlinkSlot", fun _ => hgUnlinkSlot),
    ("hgDelEdge", fun idx => hgDelEdge (idx "hgUnlinkSlot")),
    ("hgMarkEdge", fun _ => hgMarkEdge),
    ("hgCollectBd", fun _ => hgCollectBd),
    ("hgComputeBd", fun idx => hgComputeBd (idx "hgMarkEdge") (idx "hgCollectBd")),
    ("hgAddIncList", fun idx => hgAddIncList (idx "hgAddInc")),
    ("hgContractInPlace", fun idx => hgContractInPlace (idx "hgComputeBd") (idx "hgDelEdge")
      (idx "hgAddEdge") (idx "hgAddIncList")),
    ("hgCopyEdgeMapped", fun idx => hgCopyEdgeMapped (idx "hgAddInc")),
    ("hgMarkCompact", fun _ => hgMarkCompact),
    ("hgClearMarks", fun _ => hgClearMarks),
    ("hgAddMappedList", fun idx => hgAddMappedList (idx "hgAddInc")),
    ("hgContractCompl", fun idx => hgContractCompl (idx "hgComputeBd") (idx "hgMarkCompact")
      (idx "hgInit") (idx "hgAddEdge") (idx "hgCopyEdgeMapped") (idx "hgAddMappedList")
      (idx "hgClearMarks")),
    ("hgEmitBipEdge", fun _ => hgEmitBipEdge),
    ("hgMarkInternalVerts", fun _ => hgMarkInternalVerts),
    ("hgInternalComps", fun idx => hgInternalComps (idx "hgComputeBd") (idx "hgMarkInternalVerts")
      (idx "hgEmitBipEdge") (idx "hgClearMarks") (idx "incBuild") (idx "components"))]⟩

theorem hgOpsMod_noRand : hgOpsMod.NoRand := by
  unfold hgOpsMod; wram_no_rand

end MinorDecomp

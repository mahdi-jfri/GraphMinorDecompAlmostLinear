module

public import MinorDecomp.Lean.LocalSearchPrimalMath
public import MinorDecomp.Lean.HGraphOps
import MinorDecomp.Wram.FastArithHook

/-!
# The keys of the hyperedges (for Lemma 9.2)

Lemma 9.2 (`lem:algdownwlsemicon`) groups the internal components `K` of the hyperedges of a
torso other than `e_p` by their boundaries `bd(K) = V(K) ∩ V(e_p)`. The program writes each such
set as a word: bit `j` is set when the `j`-th vertex of `e_p` (in the slot list of `e_p`) is in
the set (`posKey`). Since `|V(e_p)| ≤ 2k`, the word is below `2^{2k}`.

* `scVertKey` returns the word of `{v} ∩ V(e_p)`, in `O(|V(e_p)|)` steps;
* `scEdgeKey` returns the word of `V(e) ∩ V(e_p)`, in `O(|V(e)| · |V(e_p)|)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## The word of a set of positions -/

/-- The word with bit `j` set when `P` holds at the `j`-th entry of `us`. -/
def posKey : List ℕ → (ℕ → Bool) → ℕ
  | [], _ => 0
  | u :: us, P => (if P u then 1 else 0) + 2 * posKey us P

lemma testBit_posKey (us : List ℕ) (P : ℕ → Bool) (j : ℕ) :
    (posKey us P).testBit j = (decide (j < us.length) && P (us.getD j 0)) := by
  induction us generalizing j with
  | nil => simp [posKey]
  | cons u us ih =>
    unfold posKey
    rcases j with _ | j
    · by_cases hP : P u <;> simp [hP, Nat.add_mod]
    · rw [Nat.testBit_succ]
      have : ((if P u = true then 1 else 0) + 2 * posKey us P) / 2 = posKey us P := by
        split_ifs <;> wr_omega
      rw [this, ih]
      simp

lemma posKey_lt (us : List ℕ) (P : ℕ → Bool) : posKey us P < 2 ^ us.length := by
  induction us with
  | nil => simp [posKey]
  | cons u us ih =>
    unfold posKey
    rw [List.length_cons, pow_succ]
    split_ifs <;> wr_omega

/-- Two words of positions are equal when their bits are. -/
lemma posKey_eq_iff (us : List ℕ) (P Q : ℕ → Bool) :
    posKey us P = posKey us Q ↔ ∀ j < us.length, P (us.getD j 0) = Q (us.getD j 0) := by
  constructor
  · intro h j hj
    have := congrArg (fun x => x.testBit j) h
    simp only [testBit_posKey, hj, decide_true, Bool.true_and] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_posKey, testBit_posKey]
    by_cases hj : j < us.length
    · simp only [hj, decide_true, Bool.true_and]; exact h j hj
    · simp [hj]

lemma posKey_or (us : List ℕ) (P Q : ℕ → Bool) :
    posKey us P ||| posKey us Q = posKey us fun x => P x || Q x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, testBit_posKey, testBit_posKey, testBit_posKey]
  cases decide (j < us.length) <;> simp

lemma posKey_congr {us : List ℕ} {P Q : ℕ → Bool} (h : ∀ x ∈ us, P x = Q x) :
    posKey us P = posKey us Q := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    unfold posKey
    rw [h u List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

lemma posKey_false (us : List ℕ) : posKey us (fun _ => false) = 0 := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [posKey, ih]

/-- Adding one entry at the end sets the bit at the old length. -/
lemma posKey_concat (us : List ℕ) (P : ℕ → Bool) (u : ℕ) :
    posKey (us ++ [u]) P = posKey us P ||| ((if P u then 1 else 0) <<< us.length) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, testBit_posKey, testBit_posKey, Nat.shiftLeft_eq]
  have hb : ((if P u = true then 1 else 0) * 2 ^ us.length).testBit j =
      (P u && decide (us.length = j)) := by
    by_cases hP : P u
    · simp [hP, Nat.testBit_two_pow]
    · simp [hP]
  rw [hb, List.length_append, List.length_singleton]
  by_cases hj : j < us.length
  · have h1 : (us ++ [u]).getD j 0 = us.getD j 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
    simp [hj, h1, show j < us.length + 1 by wr_omega, show us.length ≠ j by wr_omega]
  · by_cases hj' : j = us.length
    · subst hj'
      have h1 : (us ++ [u]).getD us.length 0 = u := by simp [List.getD_eq_getElem?_getD]
      simp [h1]
    · simp [hj, show ¬ j < us.length + 1 by wr_omega, show us.length ≠ j by wr_omega]

/-- The vertices of the hyperedge `e`, in the order of its slot list. -/
def slotVerts (S : HGState) (e : ℕ) : List ℕ := (S.eSlots e).map fun s => S.incV.getD s 0

lemma mem_slotVerts {S : HGState} (hV : S.Valid) {e : ℕ} (he : e ∈ S.toHGraph.edges) (v : ℕ) :
    v ∈ slotVerts S e ↔ v ∈ S.toHGraph.inc e := by
  obtain ⟨-, -, -, hmem⟩ := lsEdge_facts hV he
  rw [hmem v]
  simp [slotVerts]

lemma length_slotVerts {S : HGState} (hV : S.Valid) {e : ℕ} (he : e ∈ S.toHGraph.edges) :
    (slotVerts S e).length = (S.toHGraph.inc e).card := by
  obtain ⟨-, hlen, -, -⟩ := lsEdge_facts hV he
  simp [slotVerts, hlen]

/-! ## The word of one vertex -/

/-- Return the word of `{v} ∩ V(e_p)`: bit `j` is set when the `j`-th slot of `e_p` holds `v`. -/
wram_def scVertKey (descP, v, ep) {
  eIncHeadP := mem[descP + 6]
  incVP := mem[descP + 8]
  eiNextP := mem[descP + 12]
  key := 0
  j := 0
  c := mem[eIncHeadP + ep]
  while 0 < c {
    u := mem[incVP + c]
    key := key ||| ((u == v) <<< j)
    j := j + 1
    c := mem[eiNextP + c]
  }
  return key
}

/-- The word bounds that the walks along the slot lists of the store need. -/
@[expose] def KeyOk (w : ℕ) (L : HGLayout) (S : HGState) (ep : ℕ) : Prop :=
  S.Valid ∧ ep ∈ S.toHGraph.edges ∧ 2 ^ (S.toHGraph.inc ep).card < 2 ^ w ∧
    L.descP + 13 < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧ L.eIncHeadP + S.capE < 2 ^ w ∧
    L.incVP + S.capI < 2 ^ w ∧ L.eiNextP + S.capI < 2 ^ w

def scVertKeySpec (w : ℕ) : Spec (HGLayout × HGState × ℕ × ℕ) where
  pre := fun (L, S, v, ep) args =>
    ⌜args = [L.descP, v, ep] ∧ KeyOk w L S ep⌝ * hgAssn L S
  post := fun (L, S, v, ep) args r =>
    ⌜args = [L.descP, v, ep] ∧ r = posKey (slotVerts S ep) fun u => u == v⌝ * hgAssn L S

private structure SlotInv (S : HGState) (e : ℕ) (done rem : List ℕ) : Prop where
  split : S.eSlots e = done ++ rem
  sll : ValidSLL (rem.headD 0) S.eiNext S.incNext rem

theorem scVertKey_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some scVertKey) :
    Meets w p f ((scVertKeySpec w).withCost fun x _ =>
      40 * (x.2.1.toHGraph.inc x.2.2.2).card + 60) := by
  sep_enter ⟨L, S, v, ep⟩ with hok
  obtain ⟨hV, he, hbw, hdesc, hvM, heH, hiV, heiN⟩ := hok
  have ⟨he_lt, ha⟩ := hV.mem_edges_iff.mp he
  have he_cap : ep < S.capE := lt_of_lt_of_le he_lt hV.edgeNext_le
  have ⟨hsll0, hlen0, _, hprops0⟩ := (hV.eSLL ep he_cap).1 ha
  have hcard0 : (S.eSlots ep).length = (S.toHGraph.inc ep).card := by
    rw [hlen0, hV.eSize_eq_card_inc he]
  have hlen_eH := hV.len_eIncHead
  have hlen_iV := hV.len_incV
  have hlen_eiN := hV.len_eiNext
  have heH_g : S.eIncHead[ep]'(by wr_omega) = S.eIncHead.getD ep 0 :=
    (List.getD_eq_getElem _ _ _).symm
  wr_set P : ℕ → Bool := fun u => u == v with hP_def
  sep_apply (hgOps_assn_unfold L S)
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  rw [heH_g] at hc; subst hc
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  sep_apply (hgOps_assn_unfold L S).symm
  -- Registers: [descP, v, ep, eIncHeadP, incVP, eiNextP, key, j, c, u]
  sep_while (fun (q : List ℕ × List ℕ × ℕ) =>
    (⟨[L.descP, v, ep, L.eIncHeadP, L.incVP, L.eiNextP,
       posKey (q.1.map fun s => S.incV.getD s 0) P, q.1.length, q.2.1.headD 0, q.2.2],
      SlotInv S ep q.1 q.2.1,
      40 * q.2.1.length + 20,
      [hgAssn L S]⟩ : SInv))
    (fun q => q.2.1.length)
    from ([], S.eSlots ep, 0)
    with ⟨done, rem, u_r⟩
  · cases rem with
    | nil => simp at hcond
    | cons s rest =>
      dsimp only [List.headD] at *
      have hs_in0 : s ∈ S.eSlots ep := by rw [hinv.split]; simp
      have hs_b := hsll0.bounds s hs_in0
      have hs_lt : s < S.capI := lt_of_lt_of_le hs_b.2 hV.incNext_le
      have hlt_iV : s < S.incV.length := by wr_omega
      have hlt_eiN : s < S.eiNext.length := by wr_omega
      have hiV_g : S.incV[s]'hlt_iV = S.incV.getD s 0 := (List.getD_eq_getElem _ _ _).symm
      have heiN_g : S.eiNext[s]'hlt_eiN = S.eiNext.getD s 0 := (List.getD_eq_getElem _ _ _).symm
      have htail : ValidSLL (S.eiNext.getD s 0) S.eiNext S.incNext rest := hinv.sll.tail
      have hsplit' : S.eSlots ep = (done ++ [s]) ++ rest := by rw [hinv.split]; simp
      have hdlen : done.length < (S.toHGraph.inc ep).card := by
        have := congrArg List.length hinv.split
        simp at this; wr_omega
      have hkey_lt : posKey (done.map fun s => S.incV.getD s 0) P < 2 ^ (S.toHGraph.inc ep).card :=
        lt_of_lt_of_le (posKey_lt _ _)
          (Nat.pow_le_pow_right (by wr_omega) (by simp; wr_omega))
      have hpow : 2 ^ done.length < 2 ^ (S.toHGraph.inc ep).card :=
        Nat.pow_lt_pow_right (by wr_omega) hdlen
      have hw_j : done.length + 1 < 2 ^ w := by
        have := Nat.lt_two_pow_self (n := (S.toHGraph.inc ep).card); wr_omega
      have hcat := posKey_concat (done.map fun s => S.incV.getD s 0) P (S.incV.getD s 0)
      rw [List.length_map] at hcat
      sep_apply (hgOps_assn_unfold L S)
      sep_step; rw [hiV_g] at hu; subst hu
      sep_apply (hgOps_assn_unfold L S).symm
      have hsh : (if S.incV.getD s 0 = v then 1 else 0) <<< done.length ≤ 2 ^ done.length := by
        rw [Nat.shiftLeft_eq]; split_ifs <;> simp
      have hstep : posKey (done.map fun s => S.incV.getD s 0) P |||
          ((if S.incV.getD s 0 = v then 1 else 0) <<< done.length) =
          posKey ((done ++ [s]).map fun s => S.incV.getD s 0) P := by
        rw [List.map_append, List.map_singleton, hcat]
        simp [hP_def]
      sep_step
      sep_step
      sep_apply (hgOps_assn_unfold L S)
      sep_step; simp only [heiN_g]
      sep_apply (hgOps_assn_unfold L S).symm
      sep_exists (done ++ [s], rest, S.incV.getD s 0)
      all_goals first
        | (rw [htail.head_eq]; cases rest <;> rfl)
        | exact ⟨hsplit', htail.head_eq ▸ htail⟩
  · have hnil : rem = [] := by
      cases rem with
      | nil => rfl
      | cons s _ =>
        have h1 := (hinv.sll.bounds s List.mem_cons_self).1
        simp at hcond; wr_omega
    subst hnil
    have hdone : done = S.eSlots ep := by simpa using hinv.split.symm
    subst hdone
    sep_run
  all_goals first
    | (simp; done)
    | rw [hsll0.head_eq]
    | exact ⟨by simp, hsll0.head_eq ▸ hsll0⟩
    | (rw [hcard0]; push_cast; wr_omega)

/-! ## The word of one hyperedge -/

/-- Return the word of `V(e) ∩ V(e_p)`: the `or` of the words of the vertices of `e`. -/
wram_def scEdgeKey (vkP : ℕ) (descP, e, ep) {
  eIncHeadP := mem[descP + 6]
  incVP := mem[descP + 8]
  eiNextP := mem[descP + 12]
  key := 0
  c := mem[eIncHeadP + e]
  while 0 < c {
    u := mem[incVP + c]
    x := vkP(descP, u, ep)
    key := key ||| x
    c := mem[eiNextP + c]
  }
  return key
}

def scEdgeKeySpec (w : ℕ) : Spec (HGLayout × HGState × ℕ × ℕ) where
  pre := fun (L, S, e, ep) args =>
    ⌜args = [L.descP, e, ep] ∧ KeyOk w L S ep ∧ e ∈ S.toHGraph.edges⌝ * hgAssn L S
  post := fun (L, S, e, ep) args r =>
    ⌜args = [L.descP, e, ep] ∧
      r = posKey (slotVerts S ep) fun u => decide (u ∈ S.toHGraph.inc e)⌝ * hgAssn L S

theorem scEdgeKey_meets {w : ℕ} {p : Program} {f vkP : ℕ}
    (hp : p.procs[f]? = some (scEdgeKey vkP))
    (hvk : Meets w p vkP ((scVertKeySpec w).withCost fun x _ =>
      40 * (x.2.1.toHGraph.inc x.2.2.2).card + 60)) :
    Meets w p f ((scEdgeKeySpec w).withCost fun x _ =>
      (40 * (x.2.1.toHGraph.inc x.2.2.2).card + 100) * (x.2.1.toHGraph.inc x.2.2.1).card + 60) := by
  sep_enter ⟨L, S, e, ep⟩ with hok heE
  have hok' := hok
  obtain ⟨hV, he, hbw, hdesc, hvM, heH, hiV, heiN⟩ := hok'
  have ⟨he_lt, ha⟩ := hV.mem_edges_iff.mp heE
  have he_cap : e < S.capE := lt_of_lt_of_le he_lt hV.edgeNext_le
  have ⟨hsll0, hlen0, _, hprops0⟩ := (hV.eSLL e he_cap).1 ha
  have hcard0 : (S.eSlots e).length = (S.toHGraph.inc e).card := by
    rw [hlen0, hV.eSize_eq_card_inc heE]
  have hlen_eH := hV.len_eIncHead
  have hlen_iV := hV.len_incV
  have hlen_eiN := hV.len_eiNext
  have heH_g : S.eIncHead[e]'(by wr_omega) = S.eIncHead.getD e 0 :=
    (List.getD_eq_getElem _ _ _).symm
  wr_set b := (S.toHGraph.inc ep).card with hb_def
  wr_set vsp := slotVerts S ep with hvsp
  have hkw : ∀ Q : ℕ → Bool, posKey vsp Q < 2 ^ w := fun Q =>
    lt_of_lt_of_le (posKey_lt _ _) (by rw [hvsp, length_slotVerts hV he]; exact hbw.le)
  sep_apply (hgOps_assn_unfold L S)
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP)
  sep_step; sep_step; sep_step; sep_step; sep_step
  rw [heH_g] at hc; subst hc
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  sep_apply (hgOps_assn_unfold L S).symm
  -- Registers: [descP, e, ep, eIncHeadP, incVP, eiNextP, key, c, u, x]
  sep_while (fun (q : List ℕ × List ℕ × ℕ × ℕ) =>
    (⟨[L.descP, e, ep, L.eIncHeadP, L.incVP, L.eiNextP,
       posKey vsp (fun u => decide (u ∈ q.1.map fun s => S.incV.getD s 0)),
       q.2.1.headD 0, q.2.2.1, q.2.2.2],
      SlotInv S e q.1 q.2.1,
      (40 * b + 100) * q.2.1.length + 20,
      [hgAssn L S]⟩ : SInv))
    (fun q => q.2.1.length)
    from ([], S.eSlots e, 0, 0)
    with ⟨done, rem, u_r, x_r⟩
  · cases rem with
    | nil => simp at hcond
    | cons s rest =>
      dsimp only [List.headD] at *
      have hs_in0 : s ∈ S.eSlots e := by rw [hinv.split]; simp
      have hs_b := hsll0.bounds s hs_in0
      have hs_lt : s < S.capI := lt_of_lt_of_le hs_b.2 hV.incNext_le
      have hlt_iV : s < S.incV.length := by wr_omega
      have hlt_eiN : s < S.eiNext.length := by wr_omega
      have hiV_g : S.incV[s]'hlt_iV = S.incV.getD s 0 := (List.getD_eq_getElem _ _ _).symm
      have heiN_g : S.eiNext[s]'hlt_eiN = S.eiNext.getD s 0 := (List.getD_eq_getElem _ _ _).symm
      have htail : ValidSLL (S.eiNext.getD s 0) S.eiNext S.incNext rest := hinv.sll.tail
      have hsplit' : S.eSlots e = (done ++ [s]) ++ rest := by rw [hinv.split]; simp
      have hstep : posKey vsp (fun u => decide (u ∈ done.map fun s => S.incV.getD s 0)) |||
          posKey vsp (fun u => u == S.incV.getD s 0) =
          posKey vsp (fun u => decide (u ∈ (done ++ [s]).map fun s => S.incV.getD s 0)) := by
        rw [posKey_or]
        refine posKey_congr fun u _ => ?_
        have hm : (u ∈ (done ++ [s]).map fun s => S.incV.getD s 0) ↔
            (u ∈ done.map fun s => S.incV.getD s 0) ∨ u = S.incV.getD s 0 := by
          rw [List.map_append, List.mem_append, List.map_singleton, List.mem_singleton]
        rw [Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, hm]
      have hk1 := hkw (fun u => decide (u ∈ done.map fun s => S.incV.getD s 0))
      have hk2 := hkw (fun u => u == S.incV.getD s 0)
      sep_apply (hgOps_assn_unfold L S)
      sep_step; rw [hiV_g] at hu; subst hu
      sep_apply (hgOps_assn_unfold L S).symm
      sep_step from (L, S, S.incV.getD s 0, ep)
      sep_step
      sep_apply (hgOps_assn_unfold L S)
      sep_step; simp only [heiN_g]
      sep_apply (hgOps_assn_unfold L S).symm
      sep_exists (done ++ [s], rest, S.incV.getD s 0, posKey vsp fun u => u == S.incV.getD s 0)
      all_goals first
        | (rw [htail.head_eq]; cases rest <;> rfl)
        | exact ⟨hsplit', htail.head_eq ▸ htail⟩
        | (subst_vars; rw [hstep])
        | (rw [← hb_def]; push_cast; ring_nf; wr_omega)
  · have hnil : rem = [] := by
      cases rem with
      | nil => rfl
      | cons s _ =>
        have h1 := (hinv.sll.bounds s List.mem_cons_self).1
        simp at hcond; wr_omega
    subst hnil
    have hdone : done = S.eSlots e := by simpa using hinv.split.symm
    subst hdone
    have hfin : posKey vsp (fun u => decide (u ∈ (S.eSlots e).map fun s => S.incV.getD s 0)) =
        posKey vsp fun u => decide (u ∈ S.toHGraph.inc e) := by
      refine posKey_congr fun u _ => ?_
      have := mem_slotVerts hV heE u
      unfold slotVerts at this
      simp only [this]
    sep_run
  all_goals first
    | (simp; done)
    | rw [hsll0.head_eq]
    | exact ⟨by simp, hsll0.head_eq ▸ hsll0⟩
    | (simp only [List.map_nil, List.not_mem_nil, decide_false]; exact (posKey_false vsp).symm)
    | (rw [hcard0]; push_cast; wr_nlinarith)

end MinorDecomp

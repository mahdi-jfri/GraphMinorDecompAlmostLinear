module

public import MinorDecomp.Lean.LocalSearchPrimal
import MinorDecomp.Wram.FastArithHook

/-!
# The side flags of a split (for Korhonen, Lemma 7.1)

When the flow of Lemma 7.1 (`lem:algffwlpre`) returns a separator with
reachable side `A_side`, Korhonen's proof puts a hyperedge `e ∈ A` into `B₁` when all vertices of
`e` lie in `C₁ = A_side ∪ Y₀`. Here `A_side` is given by a mark array `cM` over the vertices of
`G*`, and `Y₀` by the array `mV`, which is `0` on `Y₀` and `1` elsewhere. A vertex number `i` is in
`C₁` when `cM[i] ≠ 0` or `mV[i] ≠ 1` (`lsInside`).

* `lsEdgeInside` returns `1` when every vertex of `e` is in `C₁`, and `0` otherwise, in
  `O(|V(e)| + 1)` steps.
* `lsFlags` writes this flag for every hyperedge of `A`, in `O(Σ_{e ∈ A} (|V(e)| + 1))` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The vertex number `i` is in `C₁`: it is marked in `cM`, or `mV` does not allow it. -/
def lsInside (cM mV : List ℕ) (i : ℕ) : Prop := cM.getD i 0 ≠ 0 ∨ mV.getD i 0 ≠ 1

instance (cM mV : List ℕ) (i : ℕ) : Decidable (lsInside cM mV i) := by
  unfold lsInside; infer_instance

/-- The flag of a slot list: `1` when the vertex of every slot is in `C₁`. -/
def lsInsideFlag (cM mV : List ℕ) (g : ℕ → ℕ) (l : List ℕ) : ℕ :=
  if ∀ s ∈ l, lsInside cM mV (g s) then 1 else 0

lemma lsInsideFlag_concat (cM mV : List ℕ) (g : ℕ → ℕ) (l : List ℕ) (s : ℕ) :
    lsInsideFlag cM mV g (l ++ [s]) =
      if lsInside cM mV (g s) then lsInsideFlag cM mV g l else 0 := by
  unfold lsInsideFlag
  simp only [List.forall_mem_append, List.forall_mem_singleton]
  by_cases hs : lsInside cM mV (g s) <;> by_cases hl : ∀ x ∈ l, lsInside cM mV (g x) <;>
    simp [hs, hl]

/-- Return `1` when every vertex `u` of the hyperedge `e` has `vMark[u] - 1` in `C₁`. -/
wram_def lsEdgeInside (descP, e, cP, mVP) {
  vMarkP := mem[descP + 3]
  eIncHeadP := mem[descP + 6]
  incVP := mem[descP + 8]
  eiNextP := mem[descP + 12]
  flag := 1
  c := mem[eIncHeadP + e]
  while 0 < c {
    u := mem[incVP + c]
    iu := mem[vMarkP + u] - 1
    x := mem[cP + iu]
    y := mem[mVP + iu]
    flag := flag - (((x == 0) + (y == 1)) == 2)
    c := mem[eiNextP + c]
  }
  return flag
}

def lsEdgeInsideSpec (w : ℕ) :
    Spec (HGLayout × HGState × List ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (L, S, vMark, e, cM, mV) args =>
    ⨆ (cP : ℕ) (mVP : ℕ),
      ⌜args = [L.descP, e, cP, mVP] ∧ S.Valid ∧ e ∈ S.toHGraph.edges ∧
        vMark.length = S.capV ∧
        (∀ s ∈ S.eSlots e, lsSlotIdx S.incV vMark s < cM.length ∧
          lsSlotIdx S.incV vMark s < mV.length) ∧
        L.descP + 13 < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
        L.eIncHeadP + S.capE < 2 ^ w ∧ L.incVP + S.capI < 2 ^ w ∧
        L.eiNextP + S.capI < 2 ^ w⌝ *
      hgAssn L { S with vMark := vMark } * Assn.list cP cM * Assn.list mVP mV
  post := fun (L, S, vMark, e, cM, mV) args r =>
    ⨆ (cP : ℕ) (mVP : ℕ),
      ⌜args = [L.descP, e, cP, mVP] ∧
        r = lsInsideFlag cM mV (lsSlotIdx S.incV vMark) (S.eSlots e)⌝ *
      hgAssn L { S with vMark := vMark } * Assn.list cP cM * Assn.list mVP mV

private structure EdgeInsideInv (S : HGState) (e : ℕ) (done rem : List ℕ) : Prop where
  split : S.eSlots e = done ++ rem
  sll : ValidSLL (rem.headD 0) S.eiNext S.incNext rem

theorem lsEdgeInside_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some lsEdgeInside) :
    Meets w p f ((lsEdgeInsideSpec w).withCost fun x _ =>
      50 * (x.2.1.toHGraph.inc x.2.2.2.1).card + 60) := by
  sep_enter ⟨L, S, vMark, e, cM, mV⟩ with hV he hlenM hslot hdesc hvM heH hiV heiN
  have ⟨he_lt, ha⟩ := hV.mem_edges_iff.mp he
  have he_cap : e < S.capE := lt_of_lt_of_le he_lt hV.edgeNext_le
  have ⟨hsll0, hlen0, _, hprops0⟩ := (hV.eSLL e he_cap).1 ha
  have hcard0 : (S.eSlots e).length = (S.toHGraph.inc e).card := by
    rw [hlen0, hV.eSize_eq_card_inc he]
  have hlen_eH := hV.len_eIncHead
  have hlen_iV := hV.len_incV
  have hlen_eiN := hV.len_eiNext
  have heH_g : S.eIncHead[e]'(by wr_omega) = S.eIncHead.getD e 0 :=
    (List.getD_eq_getElem _ _ _).symm
  sep_apply (hgOps_assn_unfold L { S with vMark := vMark })
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  rw [heH_g] at hc; subst hc
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  sep_apply (hgOps_assn_unfold L { S with vMark := vMark }).symm
  wr_set g := lsSlotIdx S.incV vMark
  -- Registers: [descP, e, cP, mVP, vMarkP, eIncHeadP, incVP, eiNextP, flag, c, u, iu, x, y]
  sep_while (fun (q : List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, e, cP, mVP, L.vMarkP, L.eIncHeadP, L.incVP, L.eiNextP,
       lsInsideFlag cM mV g q.1, q.2.1.headD 0, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2],
      EdgeInsideInv S e q.1 q.2.1,
      50 * q.2.1.length + 20,
      [hgAssn L { S with vMark := vMark }, Assn.list cP cM, Assn.list mVP mV]⟩ : SInv))
    (fun q => q.2.1.length)
    from ([], S.eSlots e, 0, 0, 0, 0)
    with ⟨done, rem, u_r, iu_r, x_r, y_r⟩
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
      have hiV_g : S.incV[s]'hlt_iV = S.incV.getD s 0 := (List.getD_eq_getElem _ _ _).symm
      have hvM_g : vMark[S.incV.getD s 0]'hlt_vM = vMark.getD (S.incV.getD s 0) 0 :=
        (List.getD_eq_getElem _ _ _).symm
      have heiN_g : S.eiNext[s]'hlt_eiN = S.eiNext.getD s 0 := (List.getD_eq_getElem _ _ _).symm
      have htail : ValidSLL (S.eiNext.getD s 0) S.eiNext S.incNext rest := hinv.sll.tail
      have hgs : g s = vMark.getD (S.incV.getD s 0) 0 - 1 := rfl
      have hcM : g s < cM.length := (hslot s hs_in0).1
      have hmV : g s < mV.length := (hslot s hs_in0).2
      have hcM_g : cM[g s]'hcM = cM.getD (g s) 0 := (List.getD_eq_getElem _ _ _).symm
      have hmV_g : mV[g s]'hmV = mV.getD (g s) 0 := (List.getD_eq_getElem _ _ _).symm
      have hcat := lsInsideFlag_concat cM mV g done s
      have hsplit' : S.eSlots e = (done ++ [s]) ++ rest := by rw [hinv.split]; simp
      sep_apply (hgOps_assn_unfold L { S with vMark := vMark })
      sep_step; rw [hiV_g] at hu; subst hu
      sep_step; rw [hvM_g, ← hgs] at hiu; subst hiu
      sep_apply (hgOps_assn_unfold L { S with vMark := vMark }).symm
      have hstep : lsInsideFlag cM mV g done -
          (if (if cM.getD (g s) 0 = 0 then 1 else 0) + (if mV.getD (g s) 0 = 1 then 1 else 0) = 2
            then 1 else 0) = lsInsideFlag cM mV g (done ++ [s]) := by
        rw [hcat]
        have h01 : lsInsideFlag cM mV g done ≤ 1 := by unfold lsInsideFlag; split_ifs <;> wr_omega
        unfold lsInside
        split_ifs <;> wr_omega
      sep_step; rw [hcM_g] at hx; subst hx
      sep_step; rw [hmV_g] at hy; subst hy
      sep_step
      sep_apply (hgOps_assn_unfold L { S with vMark := vMark })
      sep_step; simp only [heiN_g]
      sep_apply (hgOps_assn_unfold L { S with vMark := vMark }).symm
      sep_exists (done ++ [s], rest, S.incV.getD s 0, g s, cM.getD (g s) 0, mV.getD (g s) 0)
      all_goals first
        | (rw [htail.head_eq]; cases rest <;> rfl)
        | exact ⟨hsplit', htail.head_eq ▸ htail⟩
        | (split_ifs <;> wr_omega)
  · have hnil : rem = [] := by
      cases rem with
      | nil => rfl
      | cons s _ =>
        have h1 := (hinv.sll.bounds s List.mem_cons_self).1
        simp at hcond; wr_omega
    subst hnil
    have hdone : done = S.eSlots e := by simpa using hinv.split.symm
    subst hdone
    sep_run
  all_goals first
    | (simp; done)
    | rw [hsll0.head_eq]
    | exact ⟨by simp, hsll0.head_eq ▸ hsll0⟩

/-- Write at `fP + i` the flag of the hyperedge `aPtr[i]`, for every `i < aLen`. -/
wram_def lsFlags (edgeP : ℕ) (descP, aPtr, aLen, cP, mVP, fP) {
  for i in 0 .. aLen {
    e := mem[aPtr + i]
    x := edgeP(descP, e, cP, mVP)
    mem[fP + i] := x
  }
  return 0
}

/-- The flags written by `lsFlags`. -/
def lsFlagList (S : HGState) (vMark A cM mV : List ℕ) : List ℕ :=
  A.map fun e => lsInsideFlag cM mV (lsSlotIdx S.incV vMark) (S.eSlots e)

/-- `Σ_{e ∈ l} (50 |V(e)| + c)`. -/
def lsFlagsWork (G : HGraph ℕ ℕ) (l : List ℕ) (c : ℕ) : ℕ :=
  (l.map fun e => 50 * (G.inc e).card + c).sum

lemma lsFlagsWork_add (G : HGraph ℕ ℕ) (l : List ℕ) (c d : ℕ) :
    lsFlagsWork G l (c + d) = lsFlagsWork G l c + d * l.length := by
  induction l with
  | nil => simp [lsFlagsWork]
  | cons e l ih =>
    simp only [lsFlagsWork, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]; ring

lemma lsFlagsWork_cons (G : HGraph ℕ ℕ) (e : ℕ) (l : List ℕ) (c : ℕ) :
    lsFlagsWork G (e :: l) c = 50 * (G.inc e).card + c + lsFlagsWork G l c := by
  simp [lsFlagsWork]

/-- The cost of `lsFlags`: `Σ_{e ∈ A} (50 |V(e)| + 100) + 30`. -/
def lsFlagsCost (G : HGraph ℕ ℕ) (A : List ℕ) : ℕ := lsFlagsWork G A 100 + 30

def lsFlagsSpec (w : ℕ) :
    Spec (HGLayout × HGState × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (L, S, vMark, A, cM, mV, F) args =>
    ⨆ (aPtr : ℕ) (cP : ℕ) (mVP : ℕ) (fP : ℕ),
      ⌜args = [L.descP, aPtr, A.length, cP, mVP, fP] ∧ S.Valid ∧
        (∀ e ∈ A, e ∈ S.toHGraph.edges) ∧ vMark.length = S.capV ∧
        (∀ e ∈ A, ∀ s ∈ S.eSlots e, lsSlotIdx S.incV vMark s < cM.length ∧
          lsSlotIdx S.incV vMark s < mV.length) ∧
        F.length = A.length ∧
        L.descP + 13 < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
        L.eIncHeadP + S.capE < 2 ^ w ∧ L.incVP + S.capI < 2 ^ w ∧
        L.eiNextP + S.capI < 2 ^ w⌝ *
      hgAssn L { S with vMark := vMark } * Assn.list aPtr A * Assn.list cP cM *
      Assn.list mVP mV * Assn.list fP F
  post := fun (L, S, vMark, A, cM, mV, _F) args r =>
    ⨆ (aPtr : ℕ) (cP : ℕ) (mVP : ℕ) (fP : ℕ),
      ⌜args = [L.descP, aPtr, A.length, cP, mVP, fP] ∧ r = 0⌝ *
      hgAssn L { S with vMark := vMark } * Assn.list aPtr A * Assn.list cP cM *
      Assn.list mVP mV * Assn.list fP (lsFlagList S vMark A cM mV)

theorem lsFlags_meets {w : ℕ} {p : Program} {f edgeP : ℕ}
    (hp : p.procs[f]? = some (lsFlags edgeP))
    (hedge : Meets w p edgeP ((lsEdgeInsideSpec w).withCost fun x _ =>
      50 * (x.2.1.toHGraph.inc x.2.2.2.1).card + 60)) :
    Meets w p f ((lsFlagsSpec w).withCost fun x _ => lsFlagsCost x.2.1.toHGraph x.2.2.2.1) := by
  sep_enter ⟨L, S, vMark, A, cM, mV, F⟩ with hV hA hlenM hslot hlenF hdesc hvM heH hiV heiN
  have hlenP : (lsFlagList S vMark A cM mV).length = A.length := by simp [lsFlagList]
  sep_for (fun i (st : ℕ × ℕ) => ⟨[L.descP, aPtr, A.length, cP, mVP, fP, i, st.1, st.2],
      i ≤ A.length,
      lsFlagsWork S.toHGraph (A.drop i) 80 + 10,
      [hgAssn L { S with vMark := vMark }, Assn.list aPtr A, Assn.list cP cM, Assn.list mVP mV,
        Assn.list fP ((lsFlagList S vMark A cM mV).take i ++ F.drop i)]⟩) with ⟨e0, x0⟩
  · have hmem : A[i] ∈ A := List.getElem_mem hhi
    have hdrop : A.drop i = A[i] :: A.drop (i + 1) := List.drop_eq_getElem_cons hhi
    have hcost : lsFlagsWork S.toHGraph (A.drop i) 80 =
        50 * (S.toHGraph.inc A[i]).card + 80 + lsFlagsWork S.toHGraph (A.drop (i + 1)) 80 := by
      rw [hdrop, lsFlagsWork_cons]
    have hAi := hA _ hmem
    have hsi := hslot _ hmem
    have hP : (lsFlagList S vMark A cM mV)[i]'(by wr_omega) =
        lsInsideFlag cM mV (lsSlotIdx S.incV vMark) (S.eSlots A[i]) := by
      simp [lsFlagList]
    have hset := WordRAM.Std.set_take_append_drop (P := lsFlagList S vMark A cM mV) (Y := F)
      (i := i) (by wr_omega) (by wr_omega) hP
    have hlenT : ((lsFlagList S vMark A cM mV).take i ++ F.drop i).length = A.length := by
      simp; wr_omega
    sep_step
    sep_step from (L, S, vMark, A[i], cM, mV)
    sep_step
  · have h1 : (lsFlagList S vMark A cM mV).take A.length ++ F.drop A.length =
        lsFlagList S vMark A cM mV := by
      rw [List.take_of_length_le (by wr_omega), List.drop_of_length_le (by wr_omega), List.append_nil]
    rw [h1]
    sep_run
  all_goals first
    | (simp; done)
    | (have h2 := lsFlagsWork_add S.toHGraph A 80 20
       simp only [lsFlagsCost, List.drop_zero, show (100 : ℕ) = 80 + 20 from rfl, h2]
       wr_omega)

end MinorDecomp

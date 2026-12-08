module

public import MinorDecomp.Lean.LocalSearchSide
import MinorDecomp.Wram.FastArithHook

/-!
# The search of Korhonen's Lemma 7.1 on a built primal graph

Lemma 7.1 (`lem:algffwlpre`) asks, for `A ⊆ E(G)` and bounds `b₁, b₂`,
for a bipartition `(B₁, B₂)` of `A` with `λ(B₁) ≤ b₁` and `λ(B₂) ≤ b₂`, or the answer that none
exists. This file handles the part after the primal graph `G*` of `A` is built.

`lsBipCore` runs `lsSearch` over all splits of `bd(A)`. When a split gives a separator, it marks
the reachable side, writes a flag for each hyperedge of `A` (`lsFlags`), and clears its work area,
so that it can run again with other bounds (as Lemma 7.2 does). The flags give `B₁`
(`lsFlagged`), and `B₂ = A \ B₁`.

The setting (`LsSetting`) states what the program needs to know about `G*`: it is the primal graph
of `A` with vertex numbers `v ↦ vMark[v] - 1`, and `I` lists the numbers of `bd(A)` once each.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## The setting and the answers -/

/-- The setting of the search: `H` is the primal graph of `A` with vertex numbers
`v ↦ vMark[v] - 1`, and `I` lists the numbers of the vertices of `bd(A)`, once each. -/
structure LsSetting (S : HGState) (vMark A : List ℕ) (H : Graph) (I : List ℕ) : Prop where
  valid : S.Valid
  memA : ∀ e ∈ A, e ∈ S.toHGraph.edges
  lenM : vMark.length = S.capV
  primal : ∃ vertOf, HGraph.PrimalGraphOf S.toHGraph A.toFinset H vertOf
    (fun v => vMark.getD v 0 - 1)
  nodupI : I.Nodup
  setI : I.toFinset = (S.toHGraph.bd A.toFinset).image (fun v => vMark.getD v 0 - 1)
  I_lt : ∀ t < I.length, I.getD t 0 < H.n

/-- `A` has a bipartition `(B₁, B₂)` with `λ(B₁) ≤ b₁` and `λ(B₂) ≤ b₂`. -/
def LsHasBip (G : HGraph ℕ ℕ) (A : Finset ℕ) (b₁ b₂ : ℕ) : Prop :=
  ∃ B₁ B₂ : Finset ℕ, B₁ ∪ B₂ = A ∧ Disjoint B₁ B₂ ∧ G.lam B₁ ≤ b₁ ∧ G.lam B₂ ≤ b₂

/-- The flags `F` give a valid bipartition: `B₁` is the set of flagged hyperedges of `A`, and `B₂`
is the rest of `A`. -/
def LsBipOk (G : HGraph ℕ ℕ) (A F : List ℕ) (b₁ b₂ : ℕ) : Prop :=
  G.lam (lsFlagged A F) ≤ b₁ ∧ G.lam (A.toFinset \ lsFlagged A F) ≤ b₂

lemma lsFlagged_subset (A F : List ℕ) : lsFlagged A F ⊆ A.toFinset := by
  intro e he
  simp only [lsFlagged, List.mem_toFinset, List.mem_map, List.mem_filter] at he ⊢
  obtain ⟨⟨a, b⟩, ⟨hab, _⟩, rfl⟩ := he
  exact (List.of_mem_zip hab).1

lemma ls_idx_lt {S : HGState} {vMark A : List ℕ} {H : Graph} {I : List ℕ}
    (hset : LsSetting S vMark A H I) {e : ℕ} (he : e ∈ A) :
    ∀ v ∈ S.toHGraph.inc e, vMark.getD v 0 - 1 < H.n := by
  obtain ⟨vertOf, hP⟩ := hset.primal
  intro v hv
  exact hP.idx_lt v (HGraph.mem_edgeVerts.mpr ⟨e, List.mem_toFinset.mpr he, hv⟩)

lemma ls_slot_lt {S : HGState} {vMark A : List ℕ} {H : Graph} {I : List ℕ}
    (hset : LsSetting S vMark A H I) {e : ℕ} (he : e ∈ A) :
    ∀ s ∈ S.eSlots e, lsSlotIdx S.incV vMark s < H.n := by
  have ⟨_, _, _, hmem⟩ := lsEdge_facts hset.valid (hset.memA e he)
  intro s hs
  exact ls_idx_lt hset he _ ((hmem _).mpr ⟨s, hs, rfl⟩)

/-- With the marks of a separator, the flagged hyperedges are the `B₁` of Korhonen's proof. -/
lemma lsFlagged_eq {S : HGState} {vMark A : List ℕ} {H : Graph} {I : List ℕ}
    (hset : LsSetting S vMark A H I) (Aside Y₀ : Finset ℕ) :
    lsFlagged A (lsFlagList S vMark A (lsMarkArr H.n Aside 1 0) (lsMarkArr H.n Y₀ 0 1)) =
      A.toFinset.filter fun e =>
        (S.toHGraph.inc e).image (fun v => vMark.getD v 0 - 1) ⊆ Aside ∪ Y₀ := by
  unfold lsFlagList
  rw [lsFlagged_map]
  apply Finset.filter_congr
  intro e he
  have he' := List.mem_toFinset.mp he
  exact lsFlag_iff hset.valid (hset.memA e he') (ls_idx_lt hset he')

/-- When no split is good, no bipartition exists (by `ls_split_complete`). -/
lemma ls_noBip_of_noSplit {S : HGState} {vMark A : List ℕ} {H : Graph} {I : List ℕ}
    (hset : LsSetting S vMark A H I) {b₁ b₂ : ℕ} (hno : LsNoSplit H I b₁ b₂) :
    ¬ LsHasBip S.toHGraph A.toFinset b₁ b₂ := by
  rintro ⟨B₁, B₂, hu, hd, h1, h2⟩
  obtain ⟨vertOf, hP⟩ := hset.primal
  have hA : A.toFinset ⊆ S.toHGraph.edges := fun e he => hset.memA e (List.mem_toFinset.mp he)
  obtain ⟨D, hDlen, hD3, hk, hall⟩ :=
    ls_split_complete hA hP hset.nodupI hset.setI hu hd h1 h2
  refine hno D hDlen (fun x hx => ?_) ⟨hk, hall⟩
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
  have := hD3 t (hDlen ▸ ht)
  rwa [List.getD_eq_getElem _ _ ht] at this

/-- When a split gives a separator, the flags computed from it give a valid bipartition (by
`ls_split_sound`). -/
lemma ls_bipOk_of_hit {S : HGState} {vMark A : List ℕ} {H : Graph} {I : List ℕ}
    (hset : LsSetting S vMark A H I) {D : List ℕ} (hD : ∀ x ∈ D, x < 3)
    (hDlen : D.length = I.length) {b₁ b₂ : ℕ} {out : List ℕ}
    (hans : LsAnswer H I D b₁ b₂ out) (hhd : out.headD 0 = 1) :
    ∃ S' Aside : List ℕ, out = 1 :: encList S' ++ encList Aside ∧ (∀ v ∈ Aside, v < H.n) ∧
      LsBipOk S.toHGraph A
        (lsFlagList S vMark A (lsMarkArr H.n Aside.toFinset 1 0)
          (lsMarkArr H.n (lsPartSet I D 2 I.length) 0 1)) b₁ b₂ := by
  obtain ⟨vertOf, hP⟩ := hset.primal
  have hA : A.toFinset ⊆ S.toHGraph.edges := fun e he => hset.memA e (List.mem_toFinset.mp he)
  have hD3 : ∀ t < I.length, D.getD t 0 < 3 := hDlen ▸ ls_getD_lt_three hD
  obtain ⟨S', Aside, hout, hlt, _, _, hb1, hb2⟩ :=
    ls_split_sound hA hP hset.nodupI hset.setI hD3 hans hhd
  refine ⟨S', Aside, hout, hlt, ?_⟩
  unfold LsBipOk
  rw [lsFlagged_eq hset]
  exact ⟨hb1, hb2⟩

/-! ## The program -/

/-- Search for a split with a separator. When one is found, mark its reachable side at `cP`, write
the flags of the hyperedges of `A` at `fP`, and clear the work area at `h`. Return `1` when one is
found. -/
wram_def lsBipCore (searchP markSideP flagsP fillP : ℕ)
    (idxP, digP, beta, mA, mB, mV, o, b, e, n, b1, b2, h, descP, aPtr, aLen, cP, fP) {
  found := searchP(idxP, digP, beta, mA, mB, mV, o, b, e, n, b1, b2, h)
  if found == 1 {
    x := fillP(cP, n, 0)
    sLen := mem[h + 1]
    sideLen := mem[h + 2 + sLen]
    x := markSideP(cP, h + 3 + sLen, sideLen)
    x := flagsP(descP, aPtr, aLen, cP, mV, fP)
    x := fillP(h, 14 * n + 5, 0)
  }
  return found
}

/-- The input of `lsBipCore`: the stored hypergraph, `A`, the primal graph `H`, the boundary
numbers `I`, the old contents of the arrays the program writes, the bounds, and the size `R` of the
tank after the work area. -/
structure LsCoreIn where
  L : HGLayout
  S : HGState
  vMark : List ℕ
  A : List ℕ
  H : Graph
  I : List ℕ
  D₀ : List ℕ
  mA : List ℕ
  mB : List ℕ
  mV : List ℕ
  cM : List ℕ
  F : List ℕ
  b₁ : ℕ
  b₂ : ℕ
  R : ℕ

/-- The cost of `lsBipCore`. -/
def lsCoreCost (S : HGState) (A : List ℕ) (H : Graph) (β : ℕ) : ℕ :=
  lsSearchCost H.n H.m β + lsFlagsCost S.toHGraph A + 700 * H.n + 500

def lsBipCoreSpec (w : ℕ) : Spec LsCoreIn where
  pre := fun x args =>
    ⨆ (idxP : ℕ) (digP : ℕ) (mAP : ℕ) (mBP : ℕ) (mVP : ℕ) (o : ℕ) (b : ℕ) (e : ℕ) (h : ℕ)
      (aPtr : ℕ) (cP : ℕ) (fP : ℕ),
      ⌜args = [idxP, digP, x.I.length, mAP, mBP, mVP, o, b, e, x.H.n, x.b₁, x.b₂, h, x.L.descP,
          aPtr, x.A.length, cP, fP] ∧
        LsSetting x.S x.vMark x.A x.H x.I ∧ x.D₀.length = x.I.length ∧
        x.mA.length = x.H.n ∧ x.mB.length = x.H.n ∧ x.mV.length = x.H.n ∧
        x.cM.length = x.H.n ∧ x.F.length = x.A.length ∧ x.I.length + 1 < 2 ^ w ∧
        h + Flow.flowSpace x.H.n < 2 ^ w ∧ 15 < 2 ^ w ∧
        x.L.descP + 13 < 2 ^ w ∧ x.L.vMarkP + x.S.capV < 2 ^ w ∧
        x.L.eIncHeadP + x.S.capE < 2 ^ w ∧ x.L.incVP + x.S.capI < 2 ^ w ∧
        x.L.eiNextP + x.S.capI < 2 ^ w⌝ *
      hgAssn x.L { x.S with vMark := x.vMark } * Wram.incAssn o b e x.H *
      Assn.list idxP x.I * Assn.list digP x.D₀ *
      Assn.list mAP x.mA * Assn.list mBP x.mB * Assn.list mVP x.mV *
      Assn.list aPtr x.A * Assn.list cP x.cM * Assn.list fP x.F *
      Assn.list h (List.replicate (Flow.flowSpace x.H.n) 0) *
      Assn.tank (h + Flow.flowSpace x.H.n) x.R
  post := fun x args v =>
    ⨆ (idxP : ℕ) (digP : ℕ) (mAP : ℕ) (mBP : ℕ) (mVP : ℕ) (o : ℕ) (b : ℕ) (e : ℕ) (h : ℕ)
      (aPtr : ℕ) (cP : ℕ) (fP : ℕ) (D : List ℕ) (cA : List ℕ) (cB : List ℕ) (cV : List ℕ)
      (cM' : List ℕ) (F' : List ℕ),
      ⌜args = [idxP, digP, x.I.length, mAP, mBP, mVP, o, b, e, x.H.n, x.b₁, x.b₂, h, x.L.descP,
          aPtr, x.A.length, cP, fP] ∧
        D.length = x.I.length ∧ cA.length = x.H.n ∧ cB.length = x.H.n ∧ cV.length = x.H.n ∧
        cM'.length = x.H.n ∧ F'.length = x.A.length ∧
        (v = 1 → LsBipOk x.S.toHGraph x.A F' x.b₁ x.b₂) ∧
        (v ≠ 1 → v = 0 ∧ ¬ LsHasBip x.S.toHGraph x.A.toFinset x.b₁ x.b₂)⌝ *
      hgAssn x.L { x.S with vMark := x.vMark } * Wram.incAssn o b e x.H *
      Assn.list idxP x.I * Assn.list digP D *
      Assn.list mAP cA * Assn.list mBP cB * Assn.list mVP cV *
      Assn.list aPtr x.A * Assn.list cP cM' * Assn.list fP F' *
      Assn.list h (List.replicate (Flow.flowSpace x.H.n) 0) *
      Assn.tank (h + Flow.flowSpace x.H.n) x.R

theorem lsBipCore_meets {w : ℕ} {p : Program} {f searchP markSideP flagsP fillP : ℕ}
    (hp : p.procs[f]? = some (lsBipCore searchP markSideP flagsP fillP))
    (hsearch : Meets w p searchP ((lsSearchSpec w).withCost fun x _ =>
      lsSearchCost x.1.n x.1.m x.2.1.length))
    (hside : Meets w p markSideP ((lsMarkSideSpec w).withCost fun x _ =>
      30 * x.2.2.length + 20))
    (hflags : Meets w p flagsP ((lsFlagsSpec w).withCost fun x _ =>
      lsFlagsCost x.2.1.toHGraph x.2.2.2.1))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((lsBipCoreSpec w).withCost fun x _ => lsCoreCost x.S x.A x.H x.I.length) := by
  sep_enter ⟨L, S, vMark, A, H, I, D₀, mA, mB, mV, cM, F, b₁, b₂, R⟩ with hset hD₀ hlA hlB hlV
    hlC hlF hw hhw hw15 hdesc hvM heH hiV heiN
  have hH := (hset.primal.choose_spec).valid
  have hfs : Flow.flowSpace H.n = 14 * H.n + 5 := rfl
  have hIlt := hset.I_lt
  sep_step from (H, I, D₀, mA, mB, mV, b₁, b₂, R)
  have hV := hset.valid
  have hmemA := hset.memA
  have hlenM := hset.lenM
  sep_step
  · obtain ⟨rfl, rfl, rfl, out, ⟨rest, rfl⟩, hans, hhd⟩ := h_7 hcond
    subst hcond
    obtain ⟨S', Aside, rfl, hAlt, hok⟩ := ls_bipOk_of_hit hset h_2 h_1 hans hhd
    have hslot : ∀ e ∈ A, ∀ s ∈ S.eSlots e,
        lsSlotIdx S.incV vMark s < (lsMarkArr H.n Aside.toFinset 1 0).length ∧
          lsSlotIdx S.incV vMark s < (lsMarkArr H.n (lsPartSet I D 2 I.length) 0 1).length :=
      fun e he s hs => by
        rw [length_lsMarkArr, length_lsMarkArr]
        exact ⟨ls_slot_lt hset he s hs, ls_slot_lt hset he s hs⟩
    have hlen6 := h_6
    simp only [encList, List.cons_append, List.length_cons, List.length_append] at hlen6
    have ha1 : h + 3 < 2 ^ w := by wr_omega
    have ha2 : h + 3 + S'.length < 2 ^ w := by wr_omega
    have ha3 : 14 * H.n < 2 ^ w := by wr_omega
    have ha4 : 14 * H.n + 5 < 2 ^ w := by wr_omega
    have ha5 : 14 * H.n + 5 = (1 :: encList S' ++ encList Aside ++ rest).length := by
      rw [h_6, hfs]
    sep_apply (ls_out_split h S' Aside rest)
    sep_step
    sep_step from (cM, 0)
    sep_apply (show Assn.list cP (List.replicate cM.length 0) =
      Assn.list cP (lsMarkArr H.n ∅ 1 0) by rw [lsMarkArr_empty, hlC])
    sep_step
    sep_step
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hsLen
    subst hsLen
    sep_step
    sep_step
    sep_step
    sep_step from (H.n, (∅ : Finset ℕ), Aside)
    simp only [Finset.empty_union]
    sep_step
    sep_step from (L, S, vMark, A, lsMarkArr H.n Aside.toFinset 1 0,
      lsMarkArr H.n (lsPartSet I D 2 I.length) 0 1, F)
    sep_apply (ls_out_split h S' Aside rest).symm
    sep_step from ((1 :: encList S' ++ encList Aside) ++ rest, 0)
    rw [h_6]
    have hFlen : (lsFlagList S vMark A (lsMarkArr H.n Aside.toFinset 1 0)
        (lsMarkArr H.n (lsPartSet I D 2 I.length) 0 1)).length = A.length := by
      simp [lsFlagList]
    generalize lsFlagList S vMark A (lsMarkArr H.n Aside.toFinset 1 0)
      (lsMarkArr H.n (lsPartSet I D 2 I.length) 0 1) = F' at hok hFlen ⊢
    generalize hcM' : lsMarkArr H.n Aside.toFinset 1 0 = cM'
    have hcMlen : cM'.length = H.n := by rw [← hcM', length_lsMarkArr]
    clear hcM'
    have hcAlen := length_lsMarkArr H.n (lsPartSet I D 0 I.length) 1 0
    have hcBlen := length_lsMarkArr H.n (lsPartSet I D 1 I.length) 1 0
    have hcVlen := length_lsMarkArr H.n (lsPartSet I D 2 I.length) 0 1
    generalize lsMarkArr H.n (lsPartSet I D 0 I.length) 1 0 = cA at hcAlen ⊢
    generalize lsMarkArr H.n (lsPartSet I D 1 I.length) 1 0 = cB at hcBlen ⊢
    generalize lsMarkArr H.n (lsPartSet I D 2 I.length) 0 1 = cV at hcVlen hslot ⊢
    have hp1 : (1 : ℕ) = 1 → LsBipOk S.toHGraph A F' b₁ b₂ := fun _ => hok
    have hp2 : (1 : ℕ) ≠ 1 → (1 : ℕ) = 0 ∧ ¬ LsHasBip S.toHGraph A.toFinset b₁ b₂ :=
      fun h => absurd rfl h
    clear hok hans
    sep_step
    unfold lsCoreCost; rw [hlC]; wr_omega
  · obtain ⟨hf0, hL, hno⟩ := h_8 hcond
    subst hL
    have hnb := ls_noBip_of_noSplit hset hno
    sep_run
    unfold lsCoreCost
    wr_omega

end MinorDecomp

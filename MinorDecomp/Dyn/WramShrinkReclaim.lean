module

public import MinorDecomp.Dyn.WramShrinkProcs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Scratch Reclamation, Cost Bounds, and `DynHdr` Helpers for `dynShrink` (`[Dyn2023, Lemma 3.9]`)

Provides the foundation shared by all phases of `dynShrink`:

* **Scratch reclamation (`tdLeanToShallowReclaimSpec`, `tdLeanToShallow_reclaim`):** upgrades
  `tdLeanToShallowSpec` via `Tri` semantics so that the
  unused bump-allocator tail `[hpEnd + r, hp + leanShallowSpace + r)` is reclaimed back into
  `Assn.block`, enabling `tdLeanToShallow` to run inside the fixed reusable scratch arena `pScr`.
* **Cost and word-size bounds (`dynCapFactor`, `dynCap_le_factor_mul`,
  `dynScrZeroWords_le_shrinkScr`, `dynShrinkCostConst`, `dynShrinkWordBound`,
  `dynShrinkLeanNeed_le_cost`, `dynShrinkLeanNeed_subbounds`):** linear-in-`(n + 1)` time and
  word-size bounds used by Phases 1, 2a, 2b, and `dynShrink`.
* **`DynHdr` field indexing and update helpers (`dynHdr_get_*`, `dynHdr_set_live_root_free`,
  `dynHdr_fixedEq_update`, `dynHdr_paramsMatch_update`):** direct per-word projection lemmas for
  `DynHdr.toList` so `sep_step` proofs never expand the 36-element list literal.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Reclaimed-Scratch Upgrade for `tdLeanToShallow` -/

section LeanShallowReclaim

private lemma heap_list_dom : ∀ {a : ℕ} {l : List ℕ} {h : Heap} {c : ℤ},
    Assn.list a l h c → ∀ x, h x ≠ none ↔ a ≤ x ∧ x < a + l.length
  | _, [], _, _, hh, x => by
    obtain ⟨rfl, _⟩ := hh
    simp
  | a, y :: ys, h, c, hh, x => by
    obtain ⟨h1, h2, c1, c2, _, rfl, _, ⟨rfl, _⟩, hh2⟩ := hh
    have ih := heap_list_dom hh2 x
    simp only [Heap.union_apply, Heap.single, List.length_cons]
    by_cases hxa : x = a
    · subst hxa; simp
    · simp only [hxa, ↓reduceIte, Option.none_or]
      rw [ih]; wr_omega

private lemma heap_block_dom {a n : ℕ} {h : Heap} {c : ℤ} (hh : Assn.block a n h c) :
    ∀ x, h x ≠ none ↔ a ≤ x ∧ x < a + n := by
  unfold Assn.block at hh
  rw [Assn.iSup_apply] at hh
  obtain ⟨l, h1, h2, _, _, _, rfl, _, ⟨hl, rfl, _⟩, hh2⟩ := hh
  rw [Heap.empty_union, ← hl]
  exact heap_list_dom hh2

private lemma heap_free_dom {a n : ℕ} {h : Heap} {c : ℤ} (hh : Assn.free a n h c) :
    ∀ x, h x ≠ none ↔ a ≤ x ∧ x < a + n := by
  have := heap_list_dom hh
  simpa [List.length_replicate] using this

private lemma heap_rcOut_dom {pOutPar capOut B3 : ℕ} {out : RcOutTD} {h : Heap} {c : ℤ}
    (hh : rcOutArraysAssn pOutPar capOut out h c)
    (h1 : out.outPar.length = capOut) (h2 : out.outLeft.length = capOut)
    (h3 : out.outRight.length = capOut) (h4 : out.outBL.length = capOut)
    (h5 : out.outBag.length = capOut * B3) :
    ∀ x, h x ≠ none ↔ pOutPar ≤ x ∧ x < pOutPar + 4 * capOut + capOut * B3 := by
  rw [rcOutArraysAssn_def] at hh
  obtain ⟨ha, he, _, _, _, rfl, _, hha, hhe⟩ := hh
  obtain ⟨hb, hd, _, _, _, rfl, _, hhb, hhd⟩ := hha
  obtain ⟨hc, hg, _, _, _, rfl, _, hhc, hhg⟩ := hhb
  obtain ⟨hf, hi, _, _, _, rfl, _, hhf, hhi⟩ := hhc
  intro x
  have d1 := heap_list_dom hhf x
  have d2 := heap_list_dom hhi x
  have d3 := heap_list_dom hhg x
  have d4 := heap_list_dom hhd x
  have d5 := heap_list_dom hhe x
  rw [h1] at d1; rw [h2] at d2; rw [h3] at d3; rw [h4] at d4; rw [h5] at d5
  have hne : ∀ (p q : Heap), (p.union q) x ≠ none ↔ p x ≠ none ∨ q x ≠ none := by
    intro p q; rw [ne_eq, Heap.union_eq_none, not_and_or]
  simp only [hne, d1, d2, d3, d4, d5]
  wr_omega

private lemma heap_of_mem_range_list (a : ℕ) (mem : ℕ → ℕ) :
    ∀ n : ℕ, ∃ l : List ℕ, l.length = n ∧
      Assn.list a l (fun x => if a ≤ x ∧ x < a + n then some (mem x) else none) 0
  | 0 => ⟨[], rfl, by
      refine ⟨?_, rfl⟩
      funext x; simp [Heap.empty]⟩
  | n + 1 => by
    obtain ⟨l, hlen, hl⟩ := heap_of_mem_range_list (a + 1) mem n
    refine ⟨mem a :: l, by simp [hlen], ?_⟩
    refine ⟨Heap.single a (mem a),
      (fun x => if a + 1 ≤ x ∧ x < a + 1 + n then some (mem x) else none), 0, 0, ?_, ?_, rfl,
      ⟨rfl, rfl⟩, hl⟩
    · intro x
      by_cases hx : x = a
      · subst hx; right; simp
      · left; simp [Heap.single, hx]
    · funext x
      simp only [Heap.union_apply, Heap.single]
      by_cases hx : x = a
      · subst hx; simp
      · simp only [hx, ↓reduceIte, Option.none_or]
        split_ifs with h1 h2 <;> first | rfl | wr_omega

private lemma heap_of_mem_range (a n : ℕ) (mem : ℕ → ℕ) :
    let h : Heap := fun x => if a ≤ x ∧ x < a + n then some (mem x) else none
    Assn.block a n h 0 ∧ h.In mem ∧ (∀ x, h x ≠ none ↔ a ≤ x ∧ x < a + n) := by
  intro h
  obtain ⟨l, hlen, hl⟩ := heap_of_mem_range_list a mem n
  refine ⟨?_, ?_, ?_⟩
  · unfold Assn.block; rw [Assn.iSup_apply]
    exact ⟨l, Heap.empty, h, 0, 0, Heap.disjoint_empty_left h, (Heap.empty_union h).symm, rfl,
      ⟨hlen, rfl, rfl⟩, hl⟩
  · intro x v hx; dsimp only [h] at hx
    by_cases hc : a ≤ x ∧ x < a + n
    · simp [hc] at hx; exact hx
    · simp [hc] at hx
  · intro x; dsimp only [h]; split_ifs with hc <;> simp [hc]

/-- Reclaimed-scratch specification of `tdLeanToShallow`: identical to `tdLeanToShallowSpec`, plus
the unused bump-allocator tail `[hpEnd + d.r, hp + leanShallowSpace + d.r)` returned as
`Assn.block`. -/
def tdLeanToShallowReclaimSpec (ws : ℕ) (C : ℕ → ℕ) (C' : ℕ) : Spec LeanBinStageIn where
  pre := (tdLeanToShallowSpec ws C C').pre
  post := fun d args hpEnd =>
    ⨆ (pG : ℕ) (hp : ℕ) (pOutHdr : ℕ)
      (K_orig : ℕ) (rootOut : ℕ) (ms : ℕ) (capOut : ℕ) (pOutPar : ℕ) (out : RcOutTD),
      ⌜args = [d.w, pG, d.G.encode.length, hp, pOutHdr] ∧
        1 ≤ K_orig ∧ K_orig ≤ leanBudget (C (d.w + 2)) C' d.G ∧
        1 ≤ ms ∧ ms ≤ 4 * K_orig ∧ ms ≤ capOut ∧ capOut ≤ 4 * K_orig ∧
        out.outPar.getD rootOut capOut = capOut ∧
        hp ≤ pOutPar ∧ pOutPar + 4 * capOut + capOut * (9 * d.w + 9) ≤ hpEnd ∧
        hpEnd ≤ hp + leanShallowSpace (C (d.w + 2)) C' d.w d.G ∧
        ∃ D_out : RootedTD (Fin ms),
          D_out.IsRootedTD d.G.adj (Finset.range d.G.n) ∧
          D_out.tree.IsBinary ∧
          D_out.WidthAtMost (9 * d.w + 8) ∧
          D_out.tree.height D_out.tree.root ≤ 24 * Nat.log 2 K_orig + 25 ∧
          (∀ ℓ : ℕ, tdPotential ℓ D_out ≤ gFun ℓ (9 * d.w + 9) * (18 * K_orig)) ∧
          D_out.tree.root.1 = rootOut ∧
          FlatOutTDMatches D_out out capOut (9 * d.w + 9)⌝ *
      Assn.list pG d.G.encode *
      Assn.block hp (pOutPar - hp) *
      rcOutArraysAssn pOutPar capOut out *
      Assn.block (pOutPar + 4 * capOut + capOut * (9 * d.w + 9))
        (hpEnd - (pOutPar + 4 * capOut + capOut * (9 * d.w + 9))) *
      Assn.free hpEnd d.r *
      Assn.list pOutHdr [rootOut, ms, capOut, pOutPar, pOutPar + capOut,
        pOutPar + capOut + capOut, pOutPar + capOut + capOut + capOut,
        pOutPar + capOut + capOut + capOut + capOut, hpEnd] *
      Assn.block (hpEnd + d.r) (hp + leanShallowSpace (C (d.w + 2)) C' d.w d.G - hpEnd)

/-- Upgrades any `Meets` proof for `tdLeanToShallowSpec` to `tdLeanToShallowReclaimSpec` via `Tri`
semantics: every cell in `[hpEnd + d.r, hp + leanShallowSpace + d.r)` was owned in the precondition
(hence disjoint from the frame `hf`, `pG`, `pOutHdr`, and `AddrOk ws`) and can be re-owned as an
`Assn.block` from `st'.mem`. -/
theorem tdLeanToShallow_reclaim {ws : ℕ} {prog : Program} {f : ℕ}
    {C : ℕ → ℕ} {C' : ℕ} {cost : LeanBinStageIn → List ℕ → ℕ}
    (hm : Meets ws prog f ((tdLeanToShallowSpec ws C C').withCost cost)) :
    Meets ws prog f ((tdLeanToShallowReclaimSpec ws C C').withCost cost) := by
  obtain ⟨body, hproc, ht⟩ := hm
  refine ⟨body, hproc, fun d args => ?_⟩
  intro st ω h0 hf c0 hpre hd0 hin0 hok0 hw0
  -- Extract disjointness and `AddrOk` of the `Assn.free hp (S + d.r)` input region:
  have hpre_copy := hpre
  obtain ⟨hR, hS, cR, cS, _, rfl, _, ⟨_, rfl, _⟩, hS_pre⟩ := hpre
  rw [Heap.empty_union] at hd0 hin0 hok0
  obtain ⟨hP, hC, _, _, _, rfl, _, hP_pre, ⟨rfl, _⟩⟩ := hS_pre
  rw [Heap.union_empty] at hd0 hin0 hok0
  simp only [tdLeanToShallowReclaimSpec, tdLeanToShallowSpec, Assn.iSup_apply] at hP_pre
  obtain ⟨pG, hp, pOutHdr, h12, hHdr, _, _, hd12_hdr, rfl, _, h12_pre, hHdr_pre⟩ := hP_pre
  obtain ⟨h01, hFr, _, _, hd01_fr, rfl, _, h01_pre, hFr_pre⟩ := h12_pre
  obtain ⟨hPu, hG, _, _, _, rfl, _, ⟨hargs_eq, rfl, _⟩, hG_pre⟩ := h01_pre
  rw [Heap.empty_union] at hd01_fr hd12_hdr hd0 hin0 hok0
  wr_set S := leanShallowSpace (C (d.w + 2)) C' d.w d.G
  have hFr_dom := heap_free_dom hFr_pre
  have hG_dom := heap_list_dom hG_pre
  have hHdr_dom := heap_block_dom hHdr_pre
  have hFr_disj_G : hFr.Disjoint hG := hd01_fr.symm
  have hFr_disj_Hdr : hFr.Disjoint hHdr := (Heap.disjoint_union_left.mp hd12_hdr).2
  have hFr_disj_hf : hFr.Disjoint hf :=
    (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd0).1).2
  have hFr_ok : hFr.AddrOk ws :=
    (Heap.addrOk_union.mp (Heap.addrOk_union.mp hok0).1).2
  -- Execute the underlying `tdLeanToShallowSpec` triple:
  rw [Heap.empty_union, Heap.union_empty, Heap.empty_union] at hpre_copy
  obtain ⟨o, st', k, h', c', hrun, hpost_gc, hd', hin', hok', hcost⟩ :=
    ht d args st ω ((hG.union hFr).union hHdr) hf c0 hpre_copy hd0 hin0 hok0 hw0
  obtain ⟨hpost, hgc, cpost, cgc, hd_pgc, rfl, rfl, hpost_ok, hgc_ok⟩ := hpost_gc
  simp only [Spec.withCost, tdLeanToShallowSpec, Assn.iSup_apply] at hpost_ok
  obtain ⟨pG', hp', pOutHdr', K_orig, rootOut, ms, capOut, pOutPar, out, h_a, h_hdr,
    c_a, c_hdr, hd_ah, rfl, rfl, h_a_ok, h_hdr_ok⟩ := hpost_ok
  obtain ⟨h_b, h_fr, c_b, c_fr, hd_bf, rfl, rfl, h_b_ok, h_fr_ok⟩ := h_a_ok
  obtain ⟨h_c, h_b2, c_c, c_b2, hd_cb2, rfl, rfl, h_c_ok, h_b2_ok⟩ := h_b_ok
  obtain ⟨h_d, h_rc, c_d, c_rc, hd_drc, rfl, rfl, h_d_ok, h_rc_ok⟩ := h_c_ok
  obtain ⟨h_e, h_b1, c_e, c_b1, hd_eb1, rfl, rfl, h_e_ok, h_b1_ok⟩ := h_d_ok
  obtain ⟨h_pu, h_g, c_pu, c_g, _, rfl, rfl, ⟨hpure, rfl, rfl⟩, h_g_ok⟩ := h_e_ok
  rw [Heap.empty_union] at hd_eb1 hd_drc hd_cb2 hd_bf hd_ah hd_pgc hd' hin' hok'
  -- Match `(pG', hp', pOutHdr') = (pG, hp, pOutHdr)` from `args`:
  have hargs' : args = [d.w, pG', d.G.encode.length, hp', pOutHdr'] := hpure.1
  rw [hargs_eq.1] at hargs'
  simp only [List.cons.injEq, and_true, true_and] at hargs'
  rcases hargs' with ⟨rfl, rfl, rfl⟩
  wr_set hpEnd := o.value
  have hhp_le : hp ≤ pOutPar := hpure.2.2.2.2.2.2.2.2.1
  have hout_le : pOutPar + 4 * capOut + capOut * (9 * d.w + 9) ≤ hpEnd :=
    hpure.2.2.2.2.2.2.2.2.2.1
  have hhpEnd_le : hpEnd ≤ hp + S := hpure.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨D_out, _, _, _, _, _, _, hflat⟩ := hpure.2.2.2.2.2.2.2.2.2.2.2
  -- Construct reclaimed tail heap on `[hpEnd + d.r, hp + S + d.r)` from `st'.mem`:
  wr_set tailLen := hp + S - hpEnd
  wr_set hTail : Heap := fun x => if hpEnd + d.r ≤ x ∧ x < hpEnd + d.r + tailLen then some (st'.mem x) else none
  obtain ⟨hTail_blk, hTail_in, hTail_dom⟩ := heap_of_mem_range (hpEnd + d.r) tailLen st'.mem
  have hTail_in_Fr : ∀ x, hTail x ≠ none → hFr x ≠ none := by
    intro x hx
    have hx1 := (hTail_dom x).mp hx
    exact (hFr_dom x).mpr (by wr_omega)
  have hTail_disj_hf : hTail.Disjoint hf := fun x => by
    by_cases hx : hTail x = none
    · exact Or.inl hx
    · rcases hFr_disj_hf x with h | h
      · exact absurd h (hTail_in_Fr x hx)
      · exact Or.inr h
  have hTail_ok : hTail.AddrOk ws := fun x v hx => by
    have hfr_ne : hFr x ≠ none := hTail_in_Fr x (by simp [hx])
    rcases Option.ne_none_iff_exists'.mp hfr_ne with ⟨u, hu⟩
    exact hFr_ok x u hu
  -- Show `hTail` is disjoint from every piece of `hpost`:
  have hTail_disj_g : hTail.Disjoint h_g := fun x => by
    by_cases hx : hTail x = none
    · exact Or.inl hx
    · right
      by_contra hg_ne
      have hxG : hG x ≠ none := (hG_dom x).mpr ((heap_list_dom h_g_ok x).mp hg_ne)
      rcases hFr_disj_G x with h | h
      · exact hTail_in_Fr x hx h
      · exact hxG h
  have hTail_disj_hdr : hTail.Disjoint h_hdr := fun x => by
    by_cases hx : hTail x = none
    · exact Or.inl hx
    · right
      by_contra hne
      have hxH : hHdr x ≠ none := (hHdr_dom x).mpr (by
        have := (heap_list_dom h_hdr_ok x).mp hne; simpa using this)
      rcases hFr_disj_Hdr x with h | h
      · exact hTail_in_Fr x hx h
      · exact hxH h
  have hTail_disj_b1 : hTail.Disjoint h_b1 := fun x => by
    by_cases hx : hTail x = none
    · exact Or.inl hx
    · right; by_contra hne
      have h1 := (hTail_dom x).mp hx; have h2 := (heap_block_dom h_b1_ok x).mp hne; wr_omega
  have hTail_disj_rc : hTail.Disjoint h_rc := fun x => by
    by_cases hx : hTail x = none
    · exact Or.inl hx
    · right; by_contra hne
      have h1 := (hTail_dom x).mp hx
      have h2 := (heap_rcOut_dom h_rc_ok hflat.2.1 hflat.2.2.1 hflat.2.2.2.1
        hflat.2.2.2.2.1 hflat.2.2.2.2.2.1 x).mp hne
      wr_omega
  have hTail_disj_b2 : hTail.Disjoint h_b2 := fun x => by
    by_cases hx : hTail x = none
    · exact Or.inl hx
    · right; by_contra hne
      have h1 := (hTail_dom x).mp hx; have h2 := (heap_block_dom h_b2_ok x).mp hne; wr_omega
  have hTail_disj_fr : hTail.Disjoint h_fr := fun x => by
    by_cases hx : hTail x = none
    · exact Or.inl hx
    · right; by_contra hne
      have h1 := (hTail_dom x).mp hx; have h2 := (heap_free_dom h_fr_ok x).mp hne; wr_omega
  wr_set hCore := (((((h_g.union h_b1).union h_rc).union h_b2).union h_fr).union h_hdr)
  have hCore_disj_Tail : hCore.Disjoint hTail := by
    simp only [hCore, Heap.disjoint_union_left]
    exact ⟨⟨⟨⟨⟨hTail_disj_g.symm, hTail_disj_b1.symm⟩, hTail_disj_rc.symm⟩,
      hTail_disj_b2.symm⟩, hTail_disj_fr.symm⟩, hTail_disj_hdr.symm⟩
  have hCore_disj_hf : hCore.Disjoint hf := (Heap.disjoint_union_left.mp hd').1
  have hCore_ok : hCore.AddrOk ws := (Heap.addrOk_union.mp hok').1
  have hCore_in : hCore.In st'.mem := (Heap.in_union hd_pgc).mp ((Heap.in_union hd').mp hin').1 |>.1
  have hf_in : hf.In st'.mem := ((Heap.in_union hd').mp hin').2
  -- Assemble the new post-heap `hCore.union hTail` with credits `cCore + cgc`:
  wr_set cCore : ℤ := 0 + c_g + c_b1 + c_rc + c_b2 + c_fr + c_hdr
  refine ⟨o, st', k, hCore.union hTail, cCore + cgc, hrun, ?_,
    Heap.disjoint_union_left.mpr ⟨hCore_disj_hf, hTail_disj_hf⟩, ?_,
    Heap.addrOk_union.mpr ⟨hCore_ok, hTail_ok⟩, hcost⟩
  · refine ⟨hCore.union hTail, Heap.empty, cCore, cgc, Heap.disjoint_empty_right _,
      (Heap.union_empty _).symm, rfl, ?_, hgc_ok⟩
    simp only [Spec.withCost, tdLeanToShallowReclaimSpec, Assn.iSup_apply]
    refine ⟨pG, hp, pOutHdr, K_orig, rootOut, ms, capOut, pOutPar, out,
      hCore, hTail, cCore, 0, hCore_disj_Tail, rfl, by wr_omega, ?_, hTail_blk⟩
    refine ⟨((((h_g.union h_b1).union h_rc).union h_b2).union h_fr), h_hdr,
      0 + c_g + c_b1 + c_rc + c_b2 + c_fr, c_hdr, hd_ah, rfl, rfl, ?_, h_hdr_ok⟩
    refine ⟨(((h_g.union h_b1).union h_rc).union h_b2), h_fr,
      0 + c_g + c_b1 + c_rc + c_b2, c_fr, hd_bf, rfl, rfl, ?_, h_fr_ok⟩
    refine ⟨((h_g.union h_b1).union h_rc), h_b2,
      0 + c_g + c_b1 + c_rc, c_b2, hd_cb2, rfl, rfl, ?_, h_b2_ok⟩
    refine ⟨(h_g.union h_b1), h_rc, 0 + c_g + c_b1, c_rc, hd_drc, rfl, rfl, ?_, h_rc_ok⟩
    refine ⟨h_g, h_b1, 0 + c_g, c_b1, hd_eb1, rfl, rfl, ?_, h_b1_ok⟩
    exact ⟨Heap.empty, h_g, 0, c_g, Heap.disjoint_empty_left _, (Heap.empty_union _).symm,
      rfl, ⟨hpure, rfl, rfl⟩, h_g_ok⟩
  · exact (Heap.in_union (Heap.disjoint_union_left.mpr ⟨hCore_disj_hf, hTail_disj_hf⟩)).mpr
      ⟨(Heap.in_union hCore_disj_Tail).mpr ⟨hCore_in, hTail_in⟩, hf_in⟩

end LeanShallowReclaim

/-! ## Section 2: Cost Bounds, Word-Size Bounds, and `DynHdr` Helpers -/

section ShrinkBounds

/-- Linear-in-`(n + 1)` coefficient bounding `dynCap M k n`. -/
def dynCapFactor (M k : ℕ) : ℕ :=
  let B := dynBagCap k
  let ℓ := leanDynWidth k
  (2 ^ (B + 3) * (4 * M * B ^ 5 + 4) + 16) * (36 * M * gFun ℓ (ℓ + 1) + 4)

lemma dynCap_le_factor_mul (M k n : ℕ) :
    dynCap M k n ≤ dynCapFactor M k * (n + 1) := by
  unfold dynCap dynCapFactor leanShrinkThreshLin
  dsimp only
  wr_set F := 2 ^ (dynBagCap k + 3) * (4 * M * dynBagCap k ^ 5 + 4) + 16
  wr_set G := 36 * M * gFun (leanDynWidth k) (leanDynWidth k + 1)
  have h1 : G * (n + 1) + 4 ≤ (G + 4) * (n + 1) := by
    have : (G + 4) * (n + 1) = G * (n + 1) + 4 * (n + 1) := by ring
    wr_omega
  calc F * (G * (n + 1) + 4) ≤ F * ((G + 4) * (n + 1)) := Nat.mul_le_mul_left F h1
    _ = F * (G + 4) * (n + 1) := by ring

lemma dynScrZeroWords_le_shrinkScr {M k n : ℕ} (hM : 1 ≤ M) :
    2 * (n + dynCap M k n) ≤ dynShrinkScrWords M k n := by
  unfold dynShrinkScrWords dynShrinkLeanNeed
  dsimp only
  have h1 : n + 1 ≤ M * (n + 1) := Nat.le_mul_of_pos_left _ hM
  wr_omega

/-- Constant factor (`O_{M, k, numColors, |φ|}(1)`) for the `O(n + 1)` running time of `dynShrink`. -/
def dynShrinkCostConst (M k numColors : ℕ) (φ : MSO2Formula numColors) : ℕ :=
  let ell := dynEllAut k
  let B := dynBagCap k
  let cCl := leanSmallClosureC k
  let Q := (witnessDTA ell numColors φ).numStates
  dynCapFactor M k * (B * B + clEvalCost cCl ell + witEvalCost ell Q + ell + 16) +
    M * (26 * B + 64) + 128

/-- Word-size bound sufficient for every intermediate address and value during `dynShrink`. -/
def dynShrinkWordBound (M k numColors : ℕ) (φ : MSO2Formula numColors) (n : ℕ) : ℕ :=
  let ell := dynEllAut k
  let B := dynBagCap k
  let cCl := leanSmallClosureC k
  let cap := dynCap M k n
  let A := witnessDTA ell numColors φ
  let Q := A.numStates
  let σ := treeAlphabetSize ell (2 ^ numColors) 1
  dynShrinkScrWords M k n + cap * (B * B) + cap * dynScl k + cap * dynSwit k Q +
    σ * 2 * Q * Q + 2 * cCl * (cap + 1) + 4 * cap + 4 * n + 512

lemma dynShrinkLeanNeed_le_cost {M : ℕ} (hM : 1 ≤ M) (k n : ℕ) :
    dynShrinkLeanNeed M k n ≤ (n + 1) * (M * (26 * dynBagCap k + 64) + 128) := by
  unfold dynShrinkLeanNeed dynBagCap dynEllAut leanDynWidth
  dsimp only
  wr_set b := M * (n + 1)
  have hb_ge : 1 ≤ b := Nat.mul_pos hM (Nat.succ_pos n)
  have hgoal : 8 + (8 + (b + 3 * b * (3 * k + 3 + 4) + 8) + (12 * b + 16)) +
      (2 * b * (14 + 7 * (3 * k + 3)) + 6 * (3 * k + 3) + 32) =
      b * (51 * k + 104) + 6 * (3 * k + 3) + 72 := by ring
  have h2 : 6 * (3 * k + 3) ≤ b * (18 * k + 18) := by
    calc 6 * (3 * k + 3) = 1 * (18 * k + 18) := by ring
      _ ≤ b * (18 * k + 18) := Nat.mul_le_mul_right _ hb_ge
  have h3 : b * (51 * k + 104) + b * (18 * k + 18) ≤ b * (26 * (18 * k + 19) + 64) := by
    have hr : b * (51 * k + 104) + b * (18 * k + 18) = b * (69 * k + 122) := by ring
    rw [hr]
    exact Nat.mul_le_mul_left b (by wr_omega)
  have h4 : 72 ≤ (n + 1) * 128 := by wr_omega
  have hmul : b * (26 * (18 * k + 19) + 64) + (n + 1) * 128 =
      (n + 1) * (M * (26 * (18 * k + 17 + 1 + 1) + 64) + 128) := by
    dsimp only [b]; ring
  rw [hgoal]; wr_omega

lemma dynHdr_set_live_root_free (h : DynHdr) (ms rootOut nFree : ℕ) :
    (((h.toList.set 7 ms).set 8 rootOut).set 32 nFree) =
      ({ h with mLive := ms, root := rootOut, nFree := nFree } : DynHdr).toList := rfl

lemma dynHdr_fixedEq_update (h : DynHdr) (ms rootOut nFree : ℕ) :
    h.FixedEq { h with mLive := ms, root := rootOut, nFree := nFree } := by
  simp [DynHdr.FixedEq]

lemma dynHdr_paramsMatch_update {h : DynHdr} {M k numColors Q n ms rootOut nFree : ℕ}
    (hp : h.ParamsMatch M k numColors Q n) :
    ({ h with mLive := ms, root := rootOut, nFree := nFree } : DynHdr).ParamsMatch M k numColors Q n :=
  hp

lemma dynHdr_get_0 (h : DynHdr) (hlt : 0 < h.toList.length) : h.toList[0]'hlt = h.n := rfl
lemma dynHdr_get_1 (h : DynHdr) (hlt : 1 < h.toList.length) : h.toList[1]'hlt = h.k := rfl
lemma dynHdr_get_3 (h : DynHdr) (hlt : 3 < h.toList.length) : h.toList[3]'hlt = h.ell_aut := rfl
lemma dynHdr_get_4 (h : DynHdr) (hlt : 4 < h.toList.length) : h.toList[4]'hlt = h.B := rfl
lemma dynHdr_get_6 (h : DynHdr) (hlt : 6 < h.toList.length) : h.toList[6]'hlt = h.cap := rfl
lemma dynHdr_get_7 (h : DynHdr) (hlt : 7 < h.toList.length) : h.toList[7]'hlt = h.mLive := rfl
lemma dynHdr_get_8 (h : DynHdr) (hlt : 8 < h.toList.length) : h.toList[8]'hlt = h.root := rfl
lemma dynHdr_get_12 (h : DynHdr) (hlt : 12 < h.toList.length) : h.toList[12]'hlt = h.Scl := rfl
lemma dynHdr_get_13 (h : DynHdr) (hlt : 13 < h.toList.length) : h.toList[13]'hlt = h.Swit := rfl
lemma dynHdr_get_15 (h : DynHdr) (hlt : 15 < h.toList.length) : h.toList[15]'hlt = h.pPar := rfl
lemma dynHdr_get_16 (h : DynHdr) (hlt : 16 < h.toList.length) : h.toList[16]'hlt = h.pLeft := rfl
lemma dynHdr_get_17 (h : DynHdr) (hlt : 17 < h.toList.length) : h.toList[17]'hlt = h.pRight := rfl
lemma dynHdr_get_18 (h : DynHdr) (hlt : 18 < h.toList.length) : h.toList[18]'hlt = h.pBagLen := rfl
lemma dynHdr_get_19 (h : DynHdr) (hlt : 19 < h.toList.length) : h.toList[19]'hlt = h.pBag := rfl
lemma dynHdr_get_20 (h : DynHdr) (hlt : 20 < h.toList.length) : h.toList[20]'hlt = h.pEdges := rfl
lemma dynHdr_get_21 (h : DynHdr) (hlt : 21 < h.toList.length) : h.toList[21]'hlt = h.pDep := rfl
lemma dynHdr_get_22 (h : DynHdr) (hlt : 22 < h.toList.length) : h.toList[22]'hlt = h.pHeight := rfl
lemma dynHdr_get_23 (h : DynHdr) (hlt : 23 < h.toList.length) : h.toList[23]'hlt = h.pSize := rfl
lemma dynHdr_get_24 (h : DynHdr) (hlt : 24 < h.toList.length) : h.toList[24]'hlt = h.pCmp := rfl
lemma dynHdr_get_25 (h : DynHdr) (hlt : 25 < h.toList.length) : h.toList[25]'hlt = h.pTop := rfl
lemma dynHdr_get_26 (h : DynHdr) (hlt : 26 < h.toList.length) : h.toList[26]'hlt = h.pClState := rfl
lemma dynHdr_get_27 (h : DynHdr) (hlt : 27 < h.toList.length) : h.toList[27]'hlt = h.pWitState := rfl
lemma dynHdr_get_28 (h : DynHdr) (hlt : 28 < h.toList.length) : h.toList[28]'hlt = h.pClCtx := rfl
lemma dynHdr_get_29 (h : DynHdr) (hlt : 29 < h.toList.length) : h.toList[29]'hlt = h.pWitCtx := rfl
lemma dynHdr_get_31 (h : DynHdr) (hlt : 31 < h.toList.length) : h.toList[31]'hlt = h.pFree := rfl
lemma dynHdr_get_35 (h : DynHdr) (hlt : 35 < h.toList.length) : h.toList[35]'hlt = h.M := rfl

/-- Bounds on every intermediate arithmetic value computed for `dynShrinkLeanNeed M k n`,
avoiding repeated `omega` work inside `sep_step` proofs. -/
lemma dynShrinkLeanNeed_subbounds (M k n : ℕ) :
    let bBud := M * (n + 1)
    let b0 := 3 * k + 3
    let ln := dynShrinkLeanNeed M k n
    bBud ≤ ln ∧ b0 ≤ ln ∧ 3 * bBud ≤ ln ∧ (3 * bBud) * (b0 + 4) ≤ ln ∧
    2 * bBud ≤ ln ∧ (2 * bBud) * (14 + 7 * b0) ≤ ln ∧
    (2 + 2 * (k * n + 1)) + 9 + ln ≤ dynShrinkScrWords M k n := by
  dsimp only
  have h1 : 3 * (M * (n + 1)) ≤ 3 * (M * (n + 1)) * (3 * k + 3 + 4) :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  have h2 : 2 * (M * (n + 1)) ≤ 2 * (M * (n + 1)) * (14 + 7 * (3 * k + 3)) :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  unfold dynShrinkScrWords dynShrinkLeanNeed
  dsimp only
  wr_omega

end ShrinkBounds

end MinorDecomp.Dyn

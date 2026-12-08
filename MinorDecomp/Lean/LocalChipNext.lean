module

public import MinorDecomp.Lean.LocalChipMath
public import MinorDecomp.Lean.HGraphOpsBase
import MinorDecomp.Wram.FastArithHook

/-!
# The next number of a hyperedge above a threshold (for Korhonen's Lemma 7.3)

The violator search of Lemma 7.3 numbers the vertices of `V(Q)` in the mark array of the store
(`vMark[v] = 1 + ` the place of `v`), and then asks, for a hyperedge `e` and a threshold `t`, for
the least number of a vertex of `e` above `t`. The program `lcNext` walks the incidence list of
`e` once and returns `lcNxt (lcIds S vm e) t s1`, in `O(|V(e)| + 1)` steps.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The numbers `vm[v]` of the vertices of `e`, in the order of its incidence list. -/
@[expose] def lcIds (S : HGState) (vm : List ℕ) (e : ℕ) : List ℕ :=
  (S.eSlots e).map fun sl => vm.getD (S.incV.getD sl 0) 0

private lemma lcNxt_cons (x : ℕ) (l : List ℕ) (t b : ℕ) :
    lcNxt (x :: l) t b = lcNxt l t (if t < x then (if x < b then x else b) else b) := rfl

wram_def lcNext (descP, e, t, s1) {
  vMarkP := mem[descP + 3]
  eIncHeadP := mem[descP + 6]
  incVP := mem[descP + 8]
  eiNextP := mem[descP + 12]
  cur := mem[eIncHeadP + e]
  b := s1
  while 0 < cur {
    v := mem[incVP + cur]
    x := mem[vMarkP + v]
    if t < x {
      if x < b {
        b := x
      }
    }
    cur := mem[eiNextP + cur]
  }
  return b
}

/-- `lcNext` returns the least number above `t` of a vertex of `e`, or `s1` if there is none. The
store holds the marks `vm`; its other arrays are those of the valid store `S`. -/
@[expose] def lcNextSpec (w : ℕ) : Spec (HGLayout × HGState × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (L, S, vm, e, t, s1) args =>
    ⌜args = [L.descP, e, t, s1] ∧ S.Valid ∧ e ∈ S.toHGraph.edges ∧ vm.length = S.capV ∧
      L.descP + 13 < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
      L.eIncHeadP + S.capE < 2 ^ w ∧ L.incVP + S.capI < 2 ^ w ∧
      L.eiNextP + S.capI < 2 ^ w⌝ *
    hgAssn L { S with vMark := vm }
  post := fun (L, S, vm, e, t, s1) args r =>
    ⌜args = [L.descP, e, t, s1] ∧ r = lcNxt (lcIds S vm e) t s1⌝ *
    hgAssn L { S with vMark := vm }

private structure NextInv (S : HGState) (vm : List ℕ) (e t s1 : ℕ) (rem : List ℕ) (b : ℕ) :
    Prop where
  sll : ValidSLL (rem.headD 0) S.eiNext S.incNext rem
  vlt : ∀ s ∈ rem, S.incV.getD s 0 < S.capV
  eq : lcNxt (rem.map fun sl => vm.getD (S.incV.getD sl 0) 0) t b = lcNxt (lcIds S vm e) t s1

theorem lcNext_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some lcNext) :
    Meets w p f ((lcNextSpec w).withCost fun x _ =>
      60 * (x.2.1.toHGraph.inc x.2.2.2.1).card + 80) := by
  sep_enter ⟨L, S, vm, e, t, s1⟩ with hV he hlenM hdesc hvM heH hiV heiN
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
  unfold hgAssn HGLayout.descList
  rw [hg_list_thirteen]
  sep_step; sep_step; sep_step; sep_step; sep_step
  rw [heH_g] at hcur; subst hcur
  sep_step
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  sep_apply (hgOps_assn_unfold L { S with vMark := vm }).symm
  -- Registers: [descP, e, t, s1, vMarkP, eIncHeadP, incVP, eiNextP, cur, b, v, x]
  sep_while (fun (q : List ℕ × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, e, t, s1, L.vMarkP, L.eIncHeadP, L.incVP, L.eiNextP,
       q.1.headD 0, q.2.1, q.2.2.1, q.2.2.2],
      NextInv S vm e t s1 q.1 q.2.1,
      60 * q.1.length + 30,
      [hgAssn L { S with vMark := vm }]⟩ : SInv))
    (fun q => q.1.length)
    from (S.eSlots e, s1, 0, 0)
    with ⟨rem, b, v_r, x_r⟩
  · obtain ⟨hsll, hlt, heq⟩ := hinv
    cases rem with
    | nil => simp at hcond
    | cons s rest =>
      dsimp only [List.headD] at *
      have hs_b := hsll.bounds s (List.mem_cons_self ..)
      have hs_lt : s < S.capI := lt_of_lt_of_le hs_b.2 hV.incNext_le
      have hv_lt : S.incV.getD s 0 < S.capV := hlt s (List.mem_cons_self ..)
      have hlt_iV : s < S.incV.length := by wr_omega
      have hlt_vm : S.incV.getD s 0 < vm.length := by wr_omega
      have hlt_eiN : s < S.eiNext.length := by wr_omega
      have hiV_g : S.incV[s]'hlt_iV = S.incV.getD s 0 := by
        conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_iV]
        rfl
      have hvm_g : vm[S.incV.getD s 0]'hlt_vm = vm.getD (S.incV.getD s 0) 0 := by
        conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_vm]
        rfl
      have heiN_g : S.eiNext[s]'hlt_eiN = S.eiNext.getD s 0 := by
        conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_eiN]
        rfl
      have htail : ValidSLL (S.eiNext.getD s 0) S.eiNext S.incNext rest := hsll.tail
      have hlt' : ∀ x ∈ rest, S.incV.getD x 0 < S.capV := fun x hx =>
        hlt x (List.mem_cons_of_mem s hx)
      rw [List.map_cons, lcNxt_cons] at heq
      sep_apply (hgOps_assn_unfold L { S with vMark := vm })
      sep_step; rw [hiV_g] at hv; subst hv
      sep_step; rw [hvm_g] at hx; subst hx
      sep_step
      · sep_step
        · sep_step; sep_step
          sep_exists (rest, vm.getD (S.incV.getD s 0) 0, S.incV.getD s 0,
            vm.getD (S.incV.getD s 0) 0)
          rw [hgOps_assn_unfold]
          sep_entail
          · rw [heiN_g, htail.head_eq]; rfl
          · refine ⟨htail.head_eq ▸ htail, hlt', ?_⟩
            rw [ite_eq_left hcond_1, ite_eq_left hcond_2] at heq; exact heq
        · sep_step; sep_step
          sep_exists (rest, b, S.incV.getD s 0, vm.getD (S.incV.getD s 0) 0)
          rw [hgOps_assn_unfold]
          sep_entail
          · rw [heiN_g, htail.head_eq]; rfl
          · refine ⟨htail.head_eq ▸ htail, hlt', ?_⟩
            rw [ite_eq_left hcond_1, ite_eq_right (Nat.not_lt.mpr hcond_2)] at heq; exact heq
      · sep_step; sep_step
        sep_exists (rest, b, S.incV.getD s 0, vm.getD (S.incV.getD s 0) 0)
        rw [hgOps_assn_unfold]
        sep_entail
        · rw [heiN_g, htail.head_eq]; rfl
        · refine ⟨htail.head_eq ▸ htail, hlt', ?_⟩
          rw [ite_eq_right (Nat.not_lt.mpr hcond_1)] at heq; exact heq
  · obtain ⟨hsll, _, heq⟩ := hinv
    have hnil : rem = [] := by
      cases rem with
      | nil => rfl
      | cons s _ =>
        have h1 := (hsll.bounds s (List.mem_cons_self ..)).1
        simp at hcond; wr_omega
    subst hnil
    have hb : b = lcNxt (lcIds S vm e) t s1 := heq
    subst hb
    sep_run
  · rw [hsll0.head_eq]
  · exact ⟨hsll0.head_eq ▸ hsll0, fun s hs => (hprops0 s hs).2, rfl⟩

end MinorDecomp

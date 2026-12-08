module

public import MinorDecomp.Lean.SmallAdhesionBfs
import MinorDecomp.Wram.FastArithHook

/-!
# The children of a node that are in `P_s` (Lemma 9.9, Case 2)

In Case 2 of Lemma 9.9, the node `y` absorbs its children in `P_s`. The program keeps `P_s` as
flags: `ps[c] = 1` when `c ∈ P_s`. Before the contractions change the half-edges of `y`, the
program `dwPsKids` walks them once and writes, for each child `c` of `y` with `ps[c] = 1`, the
half-edge of `y` towards `c` into a buffer. It costs `O(deg(y))`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Walk the half-edges of `y`, and write each one towards a child `c` with `ps[c] = 1` into the
buffer at `bufP`. Returns the number of half-edges written. -/
wram_def dwPsKids (nParP, nHeadP, hNodeP, hOppP, hEdgeP, hNextP, psP, y, bufP) {
  pe := mem[nParP + y]
  h := mem[nHeadP + y]
  m := 0
  while 0 < h {
    te := mem[hEdgeP + h]
    if te == pe {
    } else {
      ho := mem[hOppP + h]
      c := mem[hNodeP + ho]
      pc := mem[psP + c]
      if pc == 1 {
        mem[bufP + m] := h
        m := m + 1
      } else {
      }
    }
    h := mem[hNextP + h]
  }
  return m
}

/-- `dwPsKids` makes no random choice. -/
theorem dwPsKids_noRand : dwPsKids.NoRand := by
  wram_no_rand

namespace SBDState

/-- The half-edges in `hs` other than the parent edge of `y` whose other end `c` has
`ps[c] = 1`. -/
@[expose] def psSel (S : SBDState) (y : ℕ) (ps hs : List ℕ) : List ℕ :=
  hs.filter fun h => (S.hEdge.getD h 0 != S.nParEdge.getD y 0) &&
    (ps.getD (S.hNode.getD (S.hOpp.getD h 0) 0) 0 == 1)

/-- The half-edges of `y` towards its children `c` with `ps[c] = 1`. -/
@[expose] def psKids (S : SBDState) (y : ℕ) (ps : List ℕ) : List ℕ :=
  S.psSel y ps (S.nodeHalfEdges y)

private lemma psSel_append_no (S : SBDState) (y : ℕ) (ps hs : List ℕ) {h : ℕ}
    (hh : ¬ (S.hEdge.getD h 0 ≠ S.nParEdge.getD y 0 ∧
      ps.getD (S.hNode.getD (S.hOpp.getD h 0) 0) 0 = 1)) :
    S.psSel y ps (hs ++ [h]) = S.psSel y ps hs := by
  unfold psSel
  rw [List.filter_append]
  have hb : ((S.hEdge.getD h 0 != S.nParEdge.getD y 0) &&
      (ps.getD (S.hNode.getD (S.hOpp.getD h 0) 0) 0 == 1)) = false := by
    by_cases h1 : S.hEdge.getD h 0 = S.nParEdge.getD y 0
    · rw [h1, bne_self_eq_false, Bool.false_and]
    · have h2 : ps.getD (S.hNode.getD (S.hOpp.getD h 0) 0) 0 ≠ 1 := fun h2 => hh ⟨h1, h2⟩
      rw [bne_iff_ne.mpr h1, Bool.true_and]
      exact Bool.eq_false_iff.mpr fun h3 => h2 (beq_iff_eq.mp h3)
  simp only [List.filter_cons, List.filter_nil, hb, Bool.false_eq_true, ↓reduceIte,
    List.append_nil]

private lemma psSel_append_yes (S : SBDState) (y : ℕ) (ps hs : List ℕ) {h : ℕ}
    (h1 : S.hEdge.getD h 0 ≠ S.nParEdge.getD y 0)
    (h2 : ps.getD (S.hNode.getD (S.hOpp.getD h 0) 0) 0 = 1) :
    S.psSel y ps (hs ++ [h]) = S.psSel y ps hs ++ [h] := by
  unfold psSel
  rw [List.filter_append]
  have hb : ((S.hEdge.getD h 0 != S.nParEdge.getD y 0) &&
      (ps.getD (S.hNode.getD (S.hOpp.getD h 0) 0) 0 == 1)) = true := by
    rw [bne_iff_ne.mpr h1, Bool.true_and, beq_iff_eq.mpr h2]
  simp only [List.filter_cons, List.filter_nil, hb, ↓reduceIte]

lemma length_psSel_le (S : SBDState) (y : ℕ) (ps hs : List ℕ) :
    (S.psSel y ps hs).length ≤ hs.length :=
  List.length_filter_le _ _

/-- The input of `dwPsKids`: the store `S`, the flags `ps`, the node `y`, and the buffer `B0`. -/
structure DwKidsIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S : SBDState
  ps : List ℕ
  y : ℕ
  B0 : List ℕ

/-- **The children in `P_s`.** `dwPsKids` writes `psKids S y ps` at the start of the buffer and
returns its length. -/
@[expose] def dwPsKidsSpec (w : ℕ) : Spec DwKidsIn where
  pre := fun x args => ⨆ (psP : ℕ) (bufP : ℕ),
    ⌜args = [x.L.nParEdgeP, x.L.nEdgeHeadP, x.L.hNodeP, x.L.hOppP, x.L.hEdgeP, x.L.hNextP, psP,
        x.y, bufP] ∧
      x.S.Valid x.G ∧ x.y < x.S.capN ∧ x.S.nActive.getD x.y 0 = 1 ∧ x.ps.length = x.S.capN ∧
      (x.S.nodeHalfEdges x.y).length ≤ x.B0.length ∧ x.L.AddrsOk x.S w ∧
      psP + x.S.capN < 2 ^ w ∧ bufP + x.B0.length < 2 ^ w⌝ *
    Assn.list bufP x.B0 * Assn.list psP x.ps * x.S.bfsAssn x.L
  post := fun x args r => ⨆ (psP : ℕ) (bufP : ℕ) (B : List ℕ),
    ⌜args = [x.L.nParEdgeP, x.L.nEdgeHeadP, x.L.hNodeP, x.L.hOppP, x.L.hEdgeP, x.L.hNextP, psP,
        x.y, bufP] ∧
      r = (x.S.psKids x.y x.ps).length ∧ B.take r = x.S.psKids x.y x.ps ∧
      B.length = x.B0.length⌝ *
    Assn.list bufP B * Assn.list psP x.ps * x.S.bfsAssn x.L

private lemma take_set_succ' {q : List ℕ} {n e : ℕ} (h : n < q.length) :
    (q.set n e).take (n + 1) = q.take n ++ [e] := by
  rw [List.take_add_one, List.getElem?_set_self h, Option.toList_some,
    List.take_set_of_le (le_refl n)]

set_option maxHeartbeats 1000000 in
theorem dwPsKids_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some dwPsKids) :
    Meets w p f ((dwPsKidsSpec w).withCost fun x _ =>
      80 * (x.S.nodeHalfEdges x.y).length + 30) := by
  sep_enter ⟨G, L, S, ps, y, B0⟩ with hV hyc hya hps hlenB hAd hpsP hbufP
  have hdll := hV.node_dll y hyc hya
  have hy_par : y < S.nParEdge.length := by rw [hV.len_nParEdge]; exact hyc
  have hy_nh : y < S.nEdgeHead.length := by rw [hV.len_nEdgeHead]; exact hyc
  have hpe_g : S.nParEdge[y]'hy_par = S.nParEdge.getD y 0 := (List.getD_eq_getElem _ _ _).symm
  have hnh_g : S.nEdgeHead[y]'hy_nh = (S.nodeHalfEdges y).headD 0 := by
    rw [← List.getD_eq_getElem, hdll.1.head_eq]
  have hA_par : L.nParEdgeP + S.nParEdge.length < 2 ^ w := by
    rw [hV.len_nParEdge]; exact hAd.nParEdgeP
  have hA_nh : L.nEdgeHeadP + S.nEdgeHead.length < 2 ^ w := by
    rw [hV.len_nEdgeHead]; exact hAd.nEdgeHeadP
  have hte_le := hV.teNext_le
  sep_apply (bfsAssn_unfold L S)
  sep_step; rw [hpe_g] at *
  sep_step; rw [hnh_g] at *
  sep_apply (bfsAssn_unfold L S).symm
  sep_step -- m := 0
  sep_while (fun (r : List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[L.nParEdgeP, L.nEdgeHeadP, L.hNodeP, L.hOppP, L.hEdgeP, L.hNextP, psP, y, bufP,
        S.nParEdge.getD y 0, r.2.1.headD 0, (S.psSel y ps r.1).length, r.2.2.2.1, r.2.2.2.2.1,
        r.2.2.2.2.2.1, r.2.2.2.2.2.2],
      r.1 ++ r.2.1 = S.nodeHalfEdges y ∧ ValidSLL (r.2.1.headD 0) S.hNext (2 * S.teNext) r.2.1 ∧
        r.2.2.1.take (S.psSel y ps r.1).length = S.psSel y ps r.1 ∧ r.2.2.1.length = B0.length,
      80 * r.2.1.length + 10,
      [Assn.list bufP r.2.2.1, Assn.list psP ps, S.bfsAssn L]⟩ : SInv))
    (fun r => r.2.1.length)
    from ([], S.nodeHalfEdges y, B0, 0, 0, 0, 0)
    with ⟨done, rem, B, ote, oho, oc, opc⟩
  · -- The body: the half-edge `h`.
    cases rem with
    | nil => simp at hcond
    | cons h rest =>
      have hsplit := hinv
      have hsll := hinv_1
      have hsel := hinv_2
      have hlenB' := hinv_3
      have hh_in : h ∈ S.nodeHalfEdges y := by rw [← hsplit]; simp
      have hh_b := hsll.bounds h (List.mem_cons_self ..)
      have hh_cap : h < 2 * S.capTE := by wr_omega
      have hnx : S.hNext.getD h 0 = rest.headD 0 := hsll.tail.head_eq
      have hsll' : ValidSLL (rest.headD 0) S.hNext (2 * S.teNext) rest := by
        have := hsll.tail; rwa [hnx] at this
      -- The other end of `h` is an active node.
      obtain ⟨⟨hteA, hhe⟩, -⟩ := ((hdll.2.2.1) h).mp hh_in
      have hv := hV.te_valid _ hteA
      have hnl := hV.nodeNext_le
      have hte_lt := hteA.2.1
      have hoc : S.hOpp.getD h 0 < 2 * S.capTE ∧
          S.hNode.getD (S.hOpp.getD h 0) 0 < S.capN := by
        rcases hhe with he | he
        · have h1 : S.hOpp.getD (2 * S.hEdge.getD h 0) 0 = 2 * S.hEdge.getD h 0 + 1 :=
            hv.2.2.2.2.2.1
          have h2 : S.hNode.getD (2 * S.hEdge.getD h 0 + 1) 0 < S.nodeNext := hv.2.2.1
          rw [he, h1]; exact ⟨by wr_omega, by wr_omega⟩
        · have h1 : S.hOpp.getD (2 * S.hEdge.getD h 0 + 1) 0 = 2 * S.hEdge.getD h 0 :=
            hv.2.2.2.2.2.2.1
          have h2 : S.hNode.getD (2 * S.hEdge.getD h 0) 0 < S.nodeNext := hv.1
          rw [he, h1]; exact ⟨by wr_omega, by wr_omega⟩
      have hopp_lt := hoc.1
      have hc_lt := hoc.2
      have he_g : S.hEdge[h]'(by rw [hV.len_hEdge]; exact hh_cap) = S.hEdge.getD h 0 :=
        (List.getD_eq_getElem _ _ _).symm
      have ho_g : S.hOpp[h]'(by rw [hV.len_hOpp]; exact hh_cap) = S.hOpp.getD h 0 :=
        (List.getD_eq_getElem _ _ _).symm
      have hc_g : S.hNode[S.hOpp.getD h 0]'(by rw [hV.len_hNode]; exact hopp_lt) =
          S.hNode.getD (S.hOpp.getD h 0) 0 := (List.getD_eq_getElem _ _ _).symm
      have hpc_g : ps[S.hNode.getD (S.hOpp.getD h 0) 0]'(by rw [hps]; exact hc_lt) =
          ps.getD (S.hNode.getD (S.hOpp.getD h 0) 0) 0 := (List.getD_eq_getElem _ _ _).symm
      have hn_g : S.hNext[h]'(by rw [hV.len_hNext]; exact hh_cap) = rest.headD 0 := by
        rw [← hnx]; exact (List.getD_eq_getElem _ _ _).symm
      have hA_hE : L.hEdgeP + S.hEdge.length < 2 ^ w := by
        rw [hV.len_hEdge]; exact hAd.hEdgeP
      have hA_hX : L.hNextP + S.hNext.length < 2 ^ w := by
        rw [hV.len_hNext]; exact hAd.hNextP
      have hA_hO : L.hOppP + S.hOpp.length < 2 ^ w := by
        rw [hV.len_hOpp]; exact hAd.hOppP
      have hA_hN : L.hNodeP + S.hNode.length < 2 ^ w := by
        rw [hV.len_hNode]; exact hAd.hNodeP
      have hA_ps : psP + ps.length < 2 ^ w := by rw [hps]; exact hpsP
      have hh_e : (h :: rest).headD 0 < S.hEdge.length := by
        simp only [List.headD_cons]; rw [hV.len_hEdge]; exact hh_cap
      have hh_x : h < S.hNext.length := by rw [hV.len_hNext]; exact hh_cap
      have hh_o : h < S.hOpp.length := by rw [hV.len_hOpp]; exact hh_cap
      have hho_n : S.hOpp.getD h 0 < S.hNode.length := by rw [hV.len_hNode]; exact hopp_lt
      have hc_ps : S.hNode.getD (S.hOpp.getD h 0) 0 < ps.length := by rw [hps]; exact hc_lt
      have hdone_len : done.length + (rest.length + 1) = (S.nodeHalfEdges y).length := by
        rw [← hsplit]; simp
      have hsel_le := S.length_psSel_le y ps done
      have hm_lt : (S.psSel y ps done).length < B.length := by wr_omega
      have hsplit' : (done ++ [h]) ++ rest = S.nodeHalfEdges y := by rw [← hsplit]; simp
      sep_apply (bfsAssn_unfold L S)
      sep_step; simp only [List.headD_cons] at *; rw [he_g] at *
      sep_step -- if te == pe
      · -- The parent edge of `y`: nothing is written.
        subst hte
        have hskip := S.psSel_append_no y ps done (h := h) (fun h' => h'.1 (by assumption))
        sep_step; sep_step; rw [hn_g] at *
        sep_apply (bfsAssn_unfold L S).symm
        sep_exists (done ++ [h], rest, B, S.hEdge.getD h 0, oho, oc, opc)
        all_goals first
          | rw [hskip]
          | exact hsplit'
          | exact hsll'
          | (rw [hskip]; exact hsel)
          | exact hlenB'
          | wr_omega
      · -- Another half-edge: read its other end and its flag.
        subst hte
        have hne : S.hEdge.getD h 0 ≠ S.nParEdge.getD y 0 := by assumption
        sep_step; sep_step
        rw [ho_g] at hho; subst hho
        sep_step; sep_step
        rw [hc_g] at hc; subst hc
        sep_step; sep_step
        rw [hpc_g] at hpc; subst hpc
        sep_step -- if pc == 1
        · -- A child in `P_s`: write `h`.
          have hflag : ps.getD (S.hNode.getD (S.hOpp.getD h 0) 0) 0 = 1 := by assumption
          have htake := S.psSel_append_yes y ps done hne hflag
          have hA_b : bufP + B.length < 2 ^ w := by rw [hlenB']; exact hbufP
          have hm_W : (S.psSel y ps done).length + 1 < 2 ^ w := by wr_omega
          have hset : (B.set (S.psSel y ps done).length h).take
              (S.psSel y ps done).length.succ = S.psSel y ps (done ++ [h]) := by
            rw [Nat.succ_eq_add_one, take_set_succ' hm_lt, hsel, htake]
          have hlen_sel : (S.psSel y ps (done ++ [h])).length =
              (S.psSel y ps done).length + 1 := by
            rw [htake, List.length_append, List.length_singleton]
          sep_step; sep_step -- mem[bufP + m] := h
          sep_step -- m := m + 1
          sep_step; rw [hn_g] at *
          sep_apply (bfsAssn_unfold L S).symm
          sep_exists (done ++ [h], rest, B.set (S.psSel y ps done).length h,
            S.hEdge.getD h 0, S.hOpp.getD h 0, S.hNode.getD (S.hOpp.getD h 0) 0,
            ps.getD (S.hNode.getD (S.hOpp.getD h 0) 0) 0)
          all_goals first
            | exact hsplit'
            | exact hsll'
            | (rw [hlen_sel]; exact hset)
            | (rw [List.length_set]; exact hlenB')
            | wr_omega
        · -- Another child: nothing is written.
          have hskip := S.psSel_append_no y ps done (h := h)
            (fun h' => (by assumption : ¬ ps.getD (S.hNode.getD (S.hOpp.getD h 0) 0) 0 = 1) h'.2)
          sep_step; sep_step; rw [hn_g] at *
          sep_apply (bfsAssn_unfold L S).symm
          sep_exists (done ++ [h], rest, B, S.hEdge.getD h 0, S.hOpp.getD h 0,
            S.hNode.getD (S.hOpp.getD h 0) 0, ps.getD (S.hNode.getD (S.hOpp.getD h 0) 0) 0)
          all_goals first
            | rw [hskip]
            | exact hsplit'
            | exact hsll'
            | (rw [hskip]; exact hsel)
            | exact hlenB'
            | wr_omega
  · -- The exit.
    cases rem with
    | cons h rest =>
      have hpos := (hinv_1.bounds h (List.mem_cons_self ..)).1
      simp only [List.headD_cons] at hcond; wr_omega
    | nil =>
      have hdone : done = S.nodeHalfEdges y := by simpa using hinv
      subst hdone
      sep_step -- return m
      all_goals first | rfl | exact hinv_2 | exact hinv_3 | wr_omega
  all_goals first
    | wr_omega
    | rfl
    | (simp; done)
    | (have h1 := hdll.1.toValidSLL; rwa [hdll.1.head_eq] at h1)

end SBDState

end MinorDecomp

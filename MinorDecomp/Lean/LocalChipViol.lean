module

public import MinorDecomp.Lean.LocalChipRounds
public import MinorDecomp.Lean.LocalSearchPrimalMath
public import MinorDecomp.Lean.HGraphOpsComplHelpers
import WordRAM.Std.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# Finding a multiplicity violator (for Korhonen's Lemma 7.3)

The proof of Lemma 7.3 finds, in a set `Q` of hyperedges
with `|V(Q)| ≤ s` and `|Q| > p (s + 1)^{rank(G)}`, a multiplicity-`p`-violator inside `Q`, "using
radix sort for finding duplicates", in `p · s^{O(rank(G))}` time.

The program `lcViol` computes `V(Q)` (Lemma 3.10, `hgComputeBd`). If `|V(Q)| > s` it returns
`0`. Otherwise it numbers the vertices of `V(Q)` by `1, …, |V(Q)|` in the marks of the store
(`hgMarkCompact`), runs `r` rounds of grouping (`lcRounds`), copies the first `p + 1` kept
hyperedges to `mP`, clears the marks and returns `1`. Here `r` is a bound on the rank of the
hyperedges of `Q`. The kept hyperedges agree on their numbers in every place, so they have the
same vertex set (`lcViol_math`), and there are more than `p` of them since each round keeps a
`1/(s + 1)` share. The cost `lcViolCost` is `O(r · Σ_{e ∈ Q} (|V(e)| + 1) + r s)`, which is
`p · s^{O(r)}` when `|Q| = p (s + 1)^r + 1`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The marks number the vertices of `V(Q)` by `1, …, |V(Q)|`, so the kept hyperedges of the
rounds, which agree on their numbers in all places `0, …, r`, have the same vertex set. -/
private lemma lcViol_math {S : HGState} {Q vo vm C : List ℕ} {nv s r p t : ℕ}
    (hQ : ∀ e ∈ Q, e ∈ S.toHGraph.edges) (hnd : Q.Nodup)
    (hr : ∀ e ∈ Q, (S.toHGraph.inc e).card ≤ r)
    (hvo : (vo.take nv).toFinset = S.toHGraph.edgeVerts Q.toFinset) (hnv : nv ≤ s)
    (hvm : ∀ i < nv, vm.getD (vo.getD i 0) 0 = i + 1)
    (hI : LcRoundsInv S vm Q (s + 1) r C t) (hp : p < C.length) :
    (C.take (p + 1)).Nodup ∧ (∀ e ∈ C.take (p + 1), e ∈ Q) ∧
      S.toHGraph.IsMultViolator p (C.take (p + 1)).toFinset := by
  have hsubQ : (C.take (p + 1)).Sublist Q := (List.take_sublist _ _).trans hI.sub
  have hnd' : (C.take (p + 1)).Nodup := hsubQ.nodup hnd
  have hmemQ : ∀ e ∈ C.take (p + 1), e ∈ Q := fun e he => hsubQ.subset he
  -- Each vertex of `V(Q)` has a number `i + 1` with `i < nv`.
  have hnum : ∀ v ∈ S.toHGraph.edgeVerts Q.toFinset, ∃ i < nv, vo.getD i 0 = v ∧
      vm.getD v 0 = i + 1 := by
    intro v hv
    rw [← hvo, List.mem_toFinset, List.mem_iff_getElem] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    have hi' : i < nv := by simp at hi; wr_omega
    have hg : (vo.take nv)[i] = vo.getD i 0 := by
      rw [List.getElem_take, List.getD_eq_getElem]
    refine ⟨i, hi', hg.symm, ?_⟩
    rw [hg]; exact hvm i hi'
  have hids : ∀ e ∈ Q, (lcIds S vm e).toFinset = (S.toHGraph.inc e).image (vm.getD · 0) := by
    intro e _
    ext x
    simp only [lcIds, HGState.toHGraph, List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨sl, hsl, rfl⟩; exact ⟨_, ⟨sl, hsl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨sl, hsl, rfl⟩, rfl⟩; exact ⟨sl, hsl, rfl⟩
  have hinV : ∀ e ∈ Q, S.toHGraph.inc e ⊆ S.toHGraph.edgeVerts Q.toFinset := fun e he v hv =>
    HGraph.mem_edgeVerts.mpr ⟨e, List.mem_toFinset.mpr he, hv⟩
  have hent : ∀ e ∈ Q, ∀ x ∈ lcIds S vm e, 0 < x ∧ x < s + 1 := by
    intro e he x hx
    have hx' : x ∈ (lcIds S vm e).toFinset := List.mem_toFinset.mpr hx
    rw [hids e he, Finset.mem_image] at hx'
    obtain ⟨v, hv, rfl⟩ := hx'
    obtain ⟨i, hi, _, hvi⟩ := hnum v (hinV e he hv)
    wr_omega
  have hcard : ∀ e ∈ Q, (lcIds S vm e).toFinset.card ≤ r := fun e he => by
    rw [hids e he]; exact Finset.card_image_le.trans (hr e he)
  refine ⟨hnd', hmemQ, ?_, ?_, ?_⟩
  · intro e he
    exact hQ e (hmemQ e (List.mem_toFinset.mp he))
  · rw [List.toFinset_card_of_nodup hnd', List.length_take]; wr_omega
  · intro e₁ he₁ e₂ he₂
    have h1 := List.mem_toFinset.mp he₁
    have h2 := List.mem_toFinset.mp he₂
    have hq1 := hmemQ e₁ h1
    have hq2 := hmemQ e₂ h2
    have hc1 := (List.take_sublist _ _).subset h1
    have hc2 := (List.take_sublist _ _).subset h2
    have heq := toFinset_eq_of_lcSeq (hent e₁ hq1) (hent e₂ hq2) (hcard e₁ hq1) (hcard e₂ hq2)
      (hI.agree e₁ hc1 e₂ hc2)
    rw [hids e₁ hq1, hids e₂ hq2] at heq
    -- The numbers are one-to-one on `V(Q)`.
    have hinj : ∀ v ∈ S.toHGraph.edgeVerts Q.toFinset, ∀ v' ∈ S.toHGraph.edgeVerts Q.toFinset,
        vm.getD v 0 = vm.getD v' 0 → v = v' := by
      intro v hv v' hv' hvv
      obtain ⟨i, _, hiv, hvi⟩ := hnum v hv
      obtain ⟨i', _, hiv', hvi'⟩ := hnum v' hv'
      rw [hvi, hvi'] at hvv
      rw [← hiv, ← hiv', show i = i' by wr_omega]
    ext v
    constructor
    · intro hv
      have hv' : vm.getD v 0 ∈ (S.toHGraph.inc e₂).image (vm.getD · 0) := by
        rw [← heq]; exact Finset.mem_image_of_mem _ hv
      obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hv'
      rwa [hinj u (hinV e₂ hq2 hu) v (hinV e₁ hq1 hv) huv] at hu
    · intro hv
      have hv' : vm.getD v 0 ∈ (S.toHGraph.inc e₁).image (vm.getD · 0) := by
        rw [heq]; exact Finset.mem_image_of_mem _ hv
      obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hv'
      rwa [hinj u (hinV e₁ hq1 hu) v (hinV e₂ hq2 hv) huv] at hu

wram_def lcViol (bdP markP clearP copyP roundsP : ℕ)
    (descP, qP, qLen, vOutP, bdOutP, hdrP, cP, cntP, s, r, p, mP) {
  nb := bdP(descP, qP, qLen, vOutP, bdOutP, hdrP)
  nv := mem[hdrP]
  if s < nv { return 0 }
  x := markP(descP, vOutP, nv)
  x := copyP(qP, cP, qLen)
  s1 := s + 1
  cl := roundsP(descP, cP, qLen, s1, cntP, r)
  p1 := p + 1
  x := copyP(cP, mP, p1)
  x := clearP(descP, vOutP, nv)
  return 1
}

/-- The cost of `lcViol`. -/
@[expose] def lcViolCost (G : HGraph ℕ ℕ) (Q : List ℕ) (s r p : ℕ) : ℕ :=
  220 * edgeSetWork G Q + 80 * s + 17 * Q.length + 17 * p + lcRoundsCost G Q (s + 1) r + 500

/-- The two answers of `lcViol`: `0` when `|V(Q)| > s`, or `1` with a multiplicity-`p`-violator
`M ⊆ Q` (a list of `p + 1` hyperedges). -/
@[expose] def LcViolOut (G : HGraph ℕ ℕ) (Q : List ℕ) (s p : ℕ) (v : ℕ) (M : List ℕ) : Prop :=
  (v = 0 ∧ s < (G.edgeVerts Q.toFinset).card) ∨
    (v = 1 ∧ M.Nodup ∧ (∀ e ∈ M, e ∈ Q) ∧ G.IsMultViolator p M.toFinset)

/-- **The violator search.** For a duplicate-free list `Q` of hyperedges of rank at most `r` with
`|Q| > p (s + 1)^r`, `lcViol` returns `0` when `|V(Q)| > s`, and otherwise `1` with a
multiplicity-`p`-violator inside `Q` at `mP`. -/
@[expose] def lcViolSpec (w : ℕ) :
    Spec (HGLayout × HGState × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (L, S, Q, vOut, bdOut, cb, mb, s, r, p) args =>
    ⨆ (qP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ) (a0 : ℕ)
      (a1 : ℕ),
    ⌜args = [L.descP, qP, Q.length, vOutP, bdOutP, hdrP, cP, cntP, s, r, p, mP] ∧ S.Valid ∧
      Q.Nodup ∧ (∀ e ∈ Q, e ∈ S.toHGraph.edges) ∧ (∀ e ∈ Q, (S.toHGraph.inc e).card ≤ r) ∧
      p * (s + 1) ^ r < Q.length ∧
      (Q.map fun e => (S.toHGraph.inc e).card).sum ≤ vOut.length ∧
      (Q.map fun e => (S.toHGraph.inc e).card).sum ≤ bdOut.length ∧
      Q.length ≤ cb.length ∧ mb.length = p + 1 ∧ Q.length + 1 < 2 ^ w ∧ s + 2 < 2 ^ w ∧
      L.descP + 13 < 2 ^ w ∧ L.vDegP + S.capV < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
      L.eIncHeadP + S.capE < 2 ^ w ∧ L.incVP + S.capI < 2 ^ w ∧
      L.eiNextP + S.capI < 2 ^ w ∧ qP + Q.length < 2 ^ w ∧ vOutP + vOut.length < 2 ^ w ∧
      bdOutP + bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧ cntP + (s + 1 + 1) < 2 ^ w⌝ *
    hgAssn L S * Assn.list qP Q * Assn.list vOutP vOut * Assn.list bdOutP bdOut *
    (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP cb *
    Assn.list cntP (List.replicate (s + 1 + 1) 0) * Assn.list mP mb
  post := fun (L, S, Q, vOut, bdOut, cb, mb, s, r, p) args v =>
    ⨆ (qP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ) (a0 : ℕ)
      (a1 : ℕ) (vOut' : List ℕ) (bdOut' : List ℕ) (cb' : List ℕ) (mb' : List ℕ),
    ⌜args = [L.descP, qP, Q.length, vOutP, bdOutP, hdrP, cP, cntP, s, r, p, mP] ∧
      vOut'.length = vOut.length ∧ bdOut'.length = bdOut.length ∧
      cb'.length = cb.length ∧ mb'.length = mb.length ∧
      LcViolOut S.toHGraph Q s p v mb'⌝ *
    hgAssn L S * Assn.list qP Q * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
    (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP cb' *
    Assn.list cntP (List.replicate (s + 1 + 1) 0) * Assn.list mP mb'

theorem lcViol_meets {w : ℕ} {p : Program} {f bdP markP clearP copyP roundsP : ℕ}
    (hp : p.procs[f]? = some (lcViol bdP markP clearP copyP roundsP))
    (hbd : Meets w p bdP ((hgComputeBdSpec w).withCost fun x _ =>
      220 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 150))
    (hmark : Meets w p markP ((hgMarkCompactSpec w).withCost fun x _ => 40 * x.2.2.2 + 40))
    (hclear : Meets w p clearP ((hgClearMarksSpec w).withCost fun x _ => 40 * x.2.2.2.2 + 40))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hrounds : Meets w p roundsP ((lcRoundsSpec w).withCost fun x _ =>
      lcRoundsCost x.2.1.toHGraph x.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)) :
    Meets w p f ((lcViolSpec w).withCost fun x _ =>
      lcViolCost x.2.1.toHGraph x.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.2.2) := by
  sep_enter ⟨L, S, Q, vOut, bdOut, cb, mb, s, r, p⟩ with hV hnd hQ hr hbig hsv hsb hcb hmb hwQ hws
    hdesc hvD hvM heH hiV heiN hqP hvOutP hbdOutP hhdrP hcnt
  sep_step from (L, S, Q, vOut, bdOut)
  sep_step
  have hvLen_eq : vLen = (S.toHGraph.edgeVerts Q.toFinset).card := by assumption
  have hvo_nd : (vOut'.take vLen).Nodup := by assumption
  have hvo_set : (vOut'.take vLen).toFinset = S.toHGraph.edgeVerts Q.toFinset := by assumption
  have hvl_le : vLen ≤ vOut.length := by assumption
  have hlen_vo : vOut'.length = vOut.length := by assumption
  sep_step
  · sep_run
    · unfold lcViolCost; wr_omega
    · exact Or.inl ⟨rfl, by wr_omega⟩
  · sep_step
    have hvLen : vLen ≤ s := by wr_omega
    have hvo_lt : ∀ v ∈ vOut'.take vLen, v < S.capV := fun v hv => by
      rw [← List.mem_toFinset, hvo_set] at hv
      obtain ⟨e, heQ, hve⟩ := HGraph.mem_edgeVerts.mp hv
      have he := hQ e (List.mem_toFinset.mp heQ)
      obtain ⟨sl, hsl, rfl⟩ := ((lsEdge_facts hV he).2.2.2 _).mp hve
      exact (lsEdge_facts hV he).2.2.1 sl hsl
    sep_step from (L, S, vOut', vLen)
    have hmark_at : ∀ i < vLen, vMark.getD (vOut'.getD i 0) 0 = i + 1 := by assumption
    have hmark_out : ∀ v < S.capV, v ∉ vOut'.take vLen → vMark.getD v 0 = 0 := by assumption
    have hlen_vMark : vMark.length = S.capV := by assumption
    sep_apply list_split cP (xs := cb) (h := Q.length) hcb
    sep_step from (Q, cb.take Q.length)
    sep_apply list_join cP (xs := Q) (ys := cb.drop Q.length) (h := Q.length) rfl
    sep_step
    sep_step from (L, S, vMark, Q, cb.drop Q.length, s + 1, r)
    have hI : LcRoundsInv S vMark Q (s + 1) r C t := by assumption
    have hClen : (C ++ rest').length = (Q ++ cb.drop Q.length).length := by assumption
    -- More than `p` hyperedges are kept.
    have hpC : p < C.length := by
      have h1 := hI.size
      by_contra hc
      have h2 : (s + 1) ^ r * C.length ≤ (s + 1) ^ r * p := Nat.mul_le_mul_left _ (by wr_omega)
      have h3 : p * (s + 1) ^ r = (s + 1) ^ r * p := Nat.mul_comm _ _
      wr_omega
    have hM := lcViol_math hQ hnd hr hvo_set hvLen hmark_at hI hpC
    have htk : (C ++ rest').take (p + 1) = C.take (p + 1) :=
      List.take_append_of_le_length (by wr_omega)
    sep_step
    sep_apply list_split cP (xs := C ++ rest') (h := p + 1) (by simp; wr_omega)
    rw [htk]
    sep_step from (C.take (p + 1), mb)
    sep_apply list_join cP (xs := C.take (p + 1)) (ys := (C ++ rest').drop (p + 1)) (h := p + 1)
      (by simp; wr_omega)
    sep_step from (L, S, vMark, vOut', vLen)
    sep_run
    · have hvc := hgOps_edgeVerts_card_le_sum_inc S.toHGraph Q
      unfold lcViolCost; wr_omega
    · exact Or.inr ⟨rfl, hM⟩

end MinorDecomp

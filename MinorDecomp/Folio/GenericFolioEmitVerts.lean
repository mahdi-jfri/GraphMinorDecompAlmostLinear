module

public import MinorDecomp.Folio.GenericFolioBuild
public import MinorDecomp.Folio.GenericFolioTables
public import WordRAM.Module
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# Deterministic linear-time Word-RAM algorithm for `[KPS, Lemma 8.1]`

This file completes the formalization of `[KPS, Lemma 8.1]` (`arXiv:2404.03958v1`, pp. 71–72;
used in Lemma 14.1 of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)) as a single
parameter-free deterministic linkable `Module String` (`genericFolioMod`, independent of `k` and
`δ`) that accepts `(k, δ)` at run time and meets `genericFolioSpec`:

1. **Runtime table generation (`gfTablesMod` from `GenericFolioTables`)**: computes `subTable k δ`
   and `rowTable k δ` directly on the bump-allocated heap from `(k, δ)` without `rand`.
2. **Row-model emission (`gfEmitRowVerts`, `gfEmitRowTrees`, `gfEmitRowJEdges`, `gfEmitAllRows`)**:
   reads each canonical `RowSpec k δ` from `rowTable k δ` and emits the flat-encoded
   `RowTreeModel` (vertex lists, original spanning branch trees, and original joining edges)
   from `CliqueData` in time `O_{k, δ}(G.n + 1)` per row (`O_{k, δ}(G.n + 1)` total).
3. **Top-level parameter-free module (`genericFolioMod`)**:
   links `gfMainMod`, `gfAlgoMod`, `gfTablesMod`, `gfBuildMod`, `gfFindMod`, `Flow.flowMod`,
   `Wram.incMod`, `arrayMod`, and `stackMod` into one deterministic module (`genericFolioMod_noRand`,
   `genericFolioMod_names_nodup`) meeting `genericFolioSpec` with computable linear-time/space
   factor `genericFolioBudConst` (`genericFolioMod_meets`).
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Table offsets, slice helpers, and output-size bounds -/

/-- Word offset of the `idx`-th canonical row inside `rowTable k δ`. -/
def rowTableOff (k δ idx : ℕ) : ℕ :=
  (((allCanonicalRowSpecs k δ).take idx).flatMap RowSpec.encodeFlat).length

/-- Word offset of constituent `u` inside `encLists spec.constituents` (after the leading `rN`). -/
def constListOff (cs : List (List ℕ)) (u : ℕ) : ℕ :=
  1 + ((cs.take u).flatMap encList).length

theorem subTable_length (k δ : ℕ) :
    (subTable k δ).length = (subsetsOfSize (2 * k + δ) (k + δ)).length * (k + δ) := by
  unfold subTable
  have hgo : ∀ ls : List (List ℕ), (∀ s ∈ ls, s.length = k + δ) → ls.flatten.length = ls.length * (k + δ) := by
    intro ls; induction ls with
    | nil => intro _; simp
    | cons a t ih =>
      intro hlen
      simp only [List.flatten_cons, List.length_append, List.length_cons,
        hlen a (List.mem_cons_self ..), ih (fun s hs => hlen s (List.mem_cons_of_mem _ hs)),
        Nat.add_mul, Nat.one_mul]
      wr_omega
  exact hgo _ (fun s hs => (mem_subsetsOfSize_iff.mp hs).1)

theorem rowSpec_rEdges_length_le {k δ : ℕ} (spec : RowSpec k δ) :
    spec.rEdges.length ≤ (k + δ) * (k + δ) := by
  have hsub : spec.rEdges.toFinset ⊆ Finset.range (k + δ) ×ˢ Finset.range (k + δ) := by
    intro e he
    have hmem := List.mem_toFinset.mp he
    have hlt := spec.rEdges_lt e hmem
    have hrN := spec.rN_le
    simp only [Finset.mem_product, Finset.mem_range]
    wr_omega
  rw [← List.toFinset_card_of_nodup spec.rEdges_nd]
  calc spec.rEdges.toFinset.card ≤ (Finset.range (k + δ) ×ˢ Finset.range (k + δ)).card :=
        Finset.card_le_card hsub
    _ = (k + δ) * (k + δ) := by simp [Finset.card_product]

theorem rowSpec_constituents_sum_le {k δ : ℕ} (spec : RowSpec k δ) :
    (spec.constituents.map List.length).sum ≤ k + δ := by
  have hnd : spec.constituents.flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨spec.constituents_nd, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < spec.rN := by rw [← spec.constituents_len]; exact hi
    have hj' : j < spec.rN := by rw [← spec.constituents_len]; exact hj
    rw [← List.getD_eq_getElem _ [] hi, ← List.getD_eq_getElem _ [] hj]
    exact spec.constituents_disj ⟨i, hi'⟩ ⟨j, hj'⟩ (fun h => Nat.ne_of_lt hij (congrArg Fin.val h))
  have hsub : spec.constituents.flatten.toFinset ⊆ Finset.range (k + δ) := by
    intro x hx
    rcases List.mem_flatten.mp (List.mem_toFinset.mp hx) with ⟨c, hc, hxc⟩
    exact Finset.mem_range.mpr (spec.constituents_lt c hc x hxc)
  have hlen : (spec.constituents.map List.length).sum = spec.constituents.flatten.length :=
    List.length_flatten.symm
  rw [hlen, ← List.toFinset_card_of_nodup hnd]
  calc spec.constituents.flatten.toFinset.card ≤ (Finset.range (k + δ)).card := Finset.card_le_card hsub
    _ = k + δ := Finset.card_range _

theorem cliqueData_sum_cV_le {G : Graph} {X : Finset ℕ} {k δ : ℕ} (C : CliqueData G X k δ)
    {cs : List ℕ} (hnd : cs.Nodup) (hlt : ∀ c ∈ cs, c < k + δ) :
    (cs.flatMap C.cV).length ≤ G.n := by
  have hfl_nd : (cs.flatMap C.cV).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun c hc => C.cV_nd c (hlt c hc), ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hne : cs[i]'hi ≠ cs[j]'hj := fun heq => Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hnd).mp heq)
    intro v hv1 hv2
    exact Finset.disjoint_left.mp (C.cV_disj _ (hlt _ (List.getElem_mem hi)) _ (hlt _ (List.getElem_mem hj)) hne)
      (List.mem_toFinset.mpr hv1) (List.mem_toFinset.mpr hv2)
  have hsub : (cs.flatMap C.cV).toFinset ⊆ Finset.range G.n := by
    intro v hv
    rcases List.mem_flatMap.mp (List.mem_toFinset.mp hv) with ⟨c, hc, hvc⟩
    exact Finset.mem_range.mpr ((C.cV_tree c (hlt c hc)).2.1 v (List.mem_toFinset.mpr hvc))
  rw [← List.toFinset_card_of_nodup hfl_nd]
  calc (cs.flatMap C.cV).toFinset.card ≤ (Finset.range G.n).card := Finset.card_le_card hsub
    _ = G.n := Finset.card_range _

theorem cliqueData_cT_len_lt {G : Graph} {X : Finset ℕ} {k δ : ℕ} (C : CliqueData G X k δ)
    {c : ℕ} (hc : c < k + δ) : (C.cT c).length + 1 = (C.cV c).length := by
  have htr := C.cV_tree c hc
  have hcard := htr.2.2.2.1
  rw [List.toFinset_card_of_nodup (C.cV_nd c hc)] at hcard
  exact hcard

private lemma flatMap_flatten_eq {α β : Type*} (ls : List (List α)) (f : α → List β) :
    (ls.map fun l => l.flatMap f).flatten = ls.flatten.flatMap f := by
  induction ls with
  | nil => simp
  | cons a t ih => simp [ih]

theorem emitRowVerts_enc_len_le {G : Graph} {X : Finset ℕ} {k δ : ℕ}
    (C : CliqueData G X k δ) (spec : RowSpec k δ) :
    (encLists (emitRowVerts C.cV spec)).length ≤ G.n + (k + δ) + 1 := by
  have hnd : spec.constituents.flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨spec.constituents_nd, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < spec.rN := by rw [← spec.constituents_len]; exact hi
    have hj' : j < spec.rN := by rw [← spec.constituents_len]; exact hj
    rw [← List.getD_eq_getElem _ [] hi, ← List.getD_eq_getElem _ [] hj]
    exact spec.constituents_disj ⟨i, hi'⟩ ⟨j, hj'⟩ (fun h => Nat.ne_of_lt hij (congrArg Fin.val h))
  have hlt : ∀ c ∈ spec.constituents.flatten, c < k + δ := by
    intro c hc
    rcases List.mem_flatten.mp hc with ⟨l, hl, hcl⟩
    exact spec.constituents_lt l hl c hcl
  have hsum_v : (emitRowVerts C.cV spec).flatten.length ≤ G.n := by
    unfold emitRowVerts
    rw [flatMap_flatten_eq]
    exact cliqueData_sum_cV_le C hnd hlt
  have hgo : ∀ ls : List (List ℕ), (encLists ls).length = 1 + ls.length + ls.flatten.length := by
    intro ls
    simp only [encLists, List.length_cons, List.length_flatMap, List.length_flatten]
    have haux : ∀ m : List (List ℕ), (m.map fun l => (encList l).length).sum = m.length + (m.map List.length).sum := by
      intro m; induction m with
      | nil => simp
      | cons a t ih =>
        have hlen1 : (encList a).length = 1 + a.length := by simp [encList]; wr_omega
        simp only [List.map_cons, List.sum_cons, List.length_cons, hlen1, ih]; wr_omega
    rw [haux]; wr_omega
  rw [hgo, emitRowVerts, List.length_map, spec.constituents_len]
  have hrN := spec.rN_le
  change 1 + spec.rN + (emitRowVerts C.cV spec).flatten.length ≤ G.n + (k + δ) + 1
  wr_omega

theorem emitRowTrees_enc_len_le {G : Graph} {X : Finset ℕ} {k δ : ℕ}
    (C : CliqueData G X k δ) (spec : RowSpec k δ) :
    (encLists (emitRowTrees C.cT C.joinMat spec)).length ≤ G.n + (k + δ) + 1 := by
  have hgo : ∀ ls : List (List ℕ), (encLists ls).length = 1 + ls.length + ls.flatten.length := by
    intro ls
    simp only [encLists, List.length_cons, List.length_flatMap, List.length_flatten]
    have haux : ∀ m : List (List ℕ), (m.map fun l => (encList l).length).sum = m.length + (m.map List.length).sum := by
      intro m; induction m with
      | nil => simp
      | cons a t ih =>
        have hlen1 : (encList a).length = 1 + a.length := by simp [encList]; wr_omega
        simp only [List.map_cons, List.sum_cons, List.length_cons, hlen1, ih]; wr_omega
    rw [haux]; wr_omega
  have hle_each : ∀ cs ∈ spec.constituents,
      (cs.flatMap C.cT ++ cs.tail.map fun cj => C.joinMat.getD (cs.headD 0 * (k + δ) + cj) 0).length ≤
        (cs.flatMap C.cV).length := by
    intro cs hcs
    have hlt := spec.constituents_lt cs hcs
    have hsum_eq : ∀ l : List ℕ, (∀ c ∈ l, c < k + δ) →
        (l.flatMap C.cT).length + l.length = (l.flatMap C.cV).length := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hl
        have ha := cliqueData_cT_len_lt C (hl a (List.mem_cons_self ..))
        have ht := ih (fun c hc => hl c (List.mem_cons_of_mem _ hc))
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        wr_omega
    have h1 := hsum_eq cs hlt
    rw [List.length_append, List.length_map, List.length_tail]
    wr_omega
  have hsum_le : (emitRowTrees C.cT C.joinMat spec).flatten.length ≤
      (emitRowVerts C.cV spec).flatten.length := by
    simp only [emitRowTrees, emitRowVerts, List.length_flatten, List.map_map, Function.comp_def]
    have hmono : ∀ (l : List (List ℕ)) (f g : List ℕ → ℕ), (∀ a ∈ l, f a ≤ g a) →
        (l.map f).sum ≤ (l.map g).sum := by
      intro l f g hfg; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := hfg a (List.mem_cons_self ..)
        have h2 := ih (fun b hb => hfg b (List.mem_cons_of_mem _ hb))
        wr_omega
    exact hmono spec.constituents _ _ hle_each
  have hv := emitRowVerts_enc_len_le C spec
  rw [hgo] at hv ⊢
  have hlen_eq : (emitRowTrees C.cT C.joinMat spec).length = (emitRowVerts C.cV spec).length := by
    simp [emitRowTrees, emitRowVerts]
  wr_omega

theorem emitRowWords_len_le {G : Graph} {X : Finset ℕ} {k δ : ℕ}
    (C : CliqueData G X k δ) (spec : RowSpec k δ) :
    (emitRowWords C.cV C.cT C.joinMat spec).length ≤ oneRowOutCap k δ G.n := by
  unfold emitRowWords oneRowOutCap
  rw [List.length_append, List.length_append]
  have h1 := emitRowVerts_enc_len_le C spec
  have h2 := emitRowTrees_enc_len_le C spec
  have h3 : (encList (emitRowJEdges C.joinMat spec)).length ≤ (k + δ) * (k + δ) + 1 := by
    simp only [encList, emitRowJEdges, List.length_cons, List.length_map]
    have := rowSpec_rEdges_length_le spec; wr_omega
  wr_omega

theorem allRowsOut_len_le {G : Graph} {X : Finset ℕ} {k δ : ℕ}
    (C : CliqueData G X k δ) :
    (((allCanonicalRowSpecs k δ).map fun spec => emitRowWords C.cV C.cT C.joinMat spec).flatten).length ≤
      genericFolioOutCap k δ G.n := by
  unfold genericFolioOutCap
  have hgo : ∀ (specs : List (RowSpec k δ)),
      ((specs.map fun spec => emitRowWords C.cV C.cT C.joinMat spec).flatten).length ≤
        specs.length * oneRowOutCap k δ G.n := by
    intro specs; induction specs with
    | nil => simp
    | cons s t ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := emitRowWords_len_le C s
      wr_omega
  have := hgo (allCanonicalRowSpecs k δ)
  wr_omega

/-! ## Section 2: Row-model emission Word-RAM procedures -/

/-- Emit `encLists (emitRowVerts C.cV spec)` at `outBuf[outPos ..]` and record each branch's
representative constituent `cs.headD 0` in `headBuf[0 .. rN - 1]`. Writes `(tblPos', outPos')`
into `outMeta[0..1]`. -/
wram_def gfEmitRowVerts (copySliceP : ℕ)
    (tbl, tblPos, cVOff, cVBuf, headBuf, outBuf, outPos, outMeta) {
  rN := mem[tbl + tblPos]
  tblPos := tblPos + 1
  mem[outBuf + outPos] := rN
  outPos := outPos + 1
  for u in 0 .. rN {
    clen := mem[tbl + tblPos]
    tblPos := tblPos + 1
    mem[headBuf + u] := mem[tbl + tblPos]
    vTot := 0
    for j in 0 .. clen {
      c := mem[tbl + tblPos + j]
      vTot := vTot + (mem[cVOff + c + 1] - mem[cVOff + c])
    }
    mem[outBuf + outPos] := vTot
    outPos := outPos + 1
    for j in 0 .. clen {
      c := mem[tbl + tblPos + j]
      lo := mem[cVOff + c]
      len := mem[cVOff + c + 1] - lo
      x := copySliceP(cVBuf, lo, outBuf, outPos, len)
      outPos := outPos + len
    }
    tblPos := tblPos + clen
  }
  mem[outMeta] := tblPos
  mem[outMeta + 1] := outPos
  return 0
}

/-- Emit `encLists (emitRowTrees C.cT C.joinMat spec)` at `outBuf[outPos ..]`, reading the same
`constituents` block starting at `tblPos`. Writes `(tblPos', outPos')` into `outMeta[0..1]`. -/
wram_def gfEmitRowTrees (copySliceP : ℕ)
    (K, tbl, tblPos, cTOff, cTBuf, joinMat, outBuf, outPos, outMeta) {
  rN := mem[tbl + tblPos]
  tblPos := tblPos + 1
  mem[outBuf + outPos] := rN
  outPos := outPos + 1
  for u in 0 .. rN {
    clen := mem[tbl + tblPos]
    tblPos := tblPos + 1
    c0 := mem[tbl + tblPos]
    tTot := clen - 1
    for j in 0 .. clen {
      c := mem[tbl + tblPos + j]
      tTot := tTot + (mem[cTOff + c + 1] - mem[cTOff + c])
    }
    mem[outBuf + outPos] := tTot
    outPos := outPos + 1
    for j in 0 .. clen {
      c := mem[tbl + tblPos + j]
      lo := mem[cTOff + c]
      len := mem[cTOff + c + 1] - lo
      x := copySliceP(cTBuf, lo, outBuf, outPos, len)
      outPos := outPos + len
    }
    for j in 1 .. clen {
      cj := mem[tbl + tblPos + j]
      mem[outBuf + outPos] := mem[joinMat + c0 * K + cj]
      outPos := outPos + 1
    }
    tblPos := tblPos + clen
  }
  mem[outMeta] := tblPos
  mem[outMeta + 1] := outPos
  return 0
}

/-- Emit `encList (emitRowJEdges C.joinMat spec)` at `outBuf[outPos ..]`, reading the `rEdges`
section starting at `tblPos` and using `headBuf[u] = (spec.constituents.getD u []).headD 0`.
Writes `(tblPos', outPos')` into `outMeta[0..1]`. -/
wram_def gfEmitRowJEdges (K, tbl, tblPos, headBuf, joinMat, outBuf, outPos, outMeta) {
  rM := mem[tbl + tblPos]
  tblPos := tblPos + 1
  mem[outBuf + outPos] := rM
  outPos := outPos + 1
  for j in 0 .. rM {
    u := mem[tbl + tblPos]
    v := mem[tbl + tblPos + 1]
    tblPos := tblPos + 2
    cu := mem[headBuf + u]
    cv := mem[headBuf + v]
    mem[outBuf + outPos] := mem[joinMat + cu * K + cv]
    outPos := outPos + 1
  }
  mem[outMeta] := tblPos
  mem[outMeta + 1] := outPos
  return 0
}

/-- Emit one canonical row model (`verts`, `trees`, `jEdges`) at `outBuf[outPos ..]`, reading from
`tbl[tblPos ..]` and leaving the updated `(tblPos', outPos')` in `outMeta[0..1]`. -/
wram_def gfEmitOneRow (emitVP emitTP emitJP : ℕ)
    (K, tbl, tblPos, cVOff, cVBuf, cTOff, cTBuf, joinMat, headBuf, outBuf, outPos, outMeta) {
  x := emitVP(tbl, tblPos, cVOff, cVBuf, headBuf, outBuf, outPos, outMeta)
  outPos := mem[outMeta + 1]
  x := emitTP(K, tbl, tblPos, cTOff, cTBuf, joinMat, outBuf, outPos, outMeta)
  tblPos := mem[outMeta]
  outPos := mem[outMeta + 1]
  x := emitJP(K, tbl, tblPos, headBuf, joinMat, outBuf, outPos, outMeta)
  return 0
}

/-- Emit all canonical row models from `rowTable k δ` into `outBuf[0 ..]`, returning total output
word length. -/
wram_def gfEmitAllRows (emitOneP : ℕ)
    (K, numRows, tbl, cVOff, cVBuf, cTOff, cTBuf, joinMat, headBuf, outBuf, outMeta) {
  tblPos := 0
  outPos := 0
  for idx in 0 .. numRows {
    x := emitOneP(K, tbl, tblPos, cVOff, cVBuf, cTOff, cTBuf, joinMat, headBuf, outBuf, outPos, outMeta)
    tblPos := mem[outMeta]
    outPos := mem[outMeta + 1]
  }
  return outPos
}

/-! ### Helper lemmas for reading slices of `rowTable` / `encLists` -/

lemma list_drop_add {α : Type*} (a b : ℕ) (l : List α) :
    l.drop (a + b) = (l.drop a).drop b := by
  induction a generalizing l with
  | zero => simp
  | succ a ih =>
    cases l with
    | nil => simp
    | cons x xs => rw [Nat.succ_add, List.drop_succ_cons, List.drop_succ_cons, ih]

lemma drop_encLists_take {ls : List (List ℕ)} {u : ℕ} (hu : u < ls.length) :
    (encLists ls).drop (constListOff ls u) =
      (ls[u]'hu).length :: (ls[u]'hu ++ ((ls.drop (u + 1)).flatMap encList)) := by
  have hsplit : ls = ls.take u ++ (ls[u]'hu :: ls.drop (u + 1)) := by
    rw [← List.drop_eq_getElem_cons hu, List.take_append_drop]
  unfold constListOff encLists
  rw [list_drop_add]
  change (ls.flatMap encList).drop ((ls.take u).flatMap encList).length = _
  conv_lhs => arg 2; rw [hsplit]
  rw [List.flatMap_append, List.flatMap_cons, List.drop_append_of_le_length (le_refl _),
    List.drop_length, List.nil_append]
  rfl

lemma constListOff_zero (ls : List (List ℕ)) : constListOff ls 0 = 1 := by
  simp [constListOff]

lemma constListOff_succ {ls : List (List ℕ)} {u : ℕ} (hu : u < ls.length) :
    constListOff ls (u + 1) = constListOff ls u + 1 + (ls[u]'hu).length := by
  unfold constListOff
  rw [List.take_succ_eq_append_getElem hu, List.flatMap_append, List.length_append,
    List.flatMap_singleton, encList, List.length_cons]
  wr_omega

lemma constListOff_end (ls : List (List ℕ)) :
    constListOff ls ls.length = (encLists ls).length := by
  unfold constListOff encLists
  rw [List.take_length, List.length_cons]; wr_omega

lemma tbl_getElem_of_drop {tbl pref suf : List ℕ} {pos idx : ℕ}
    (hdrop : tbl.drop pos = pref ++ suf) (hidx : idx < pref.length)
    (hlt : pos + idx < tbl.length) :
    tbl[pos + idx]'hlt = pref[idx]'hidx := by
  have h1 : (tbl.drop pos).getD idx 0 = tbl[pos + idx]'hlt := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_drop]; wr_omega), List.getElem_drop]
  have h2 : (tbl.drop pos).getD idx 0 = pref[idx]'hidx := by
    rw [hdrop, List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left hidx]
  exact h1.symm.trans h2

lemma list_set_at_prefix_end {base pref : List ℕ} {val : ℕ}
    (hfit : pref.length < base.length) :
    (pref ++ base.drop pref.length).set pref.length val =
      (pref ++ [val]) ++ base.drop (pref.length + 1) := by
  have hdrop : base.drop pref.length = base[pref.length]'hfit :: base.drop (pref.length + 1) :=
    List.drop_eq_getElem_cons hfit
  rw [hdrop, List.set_append]
  simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero, List.append_assoc,
    List.singleton_append]

lemma list_copySlice_prefix_end {src base pref : List ℕ} {lo m : ℕ} :
    (pref ++ base.drop pref.length).take pref.length ++
      (((src.drop lo).take m) ++
        (pref ++ base.drop pref.length).drop (pref.length + m)) =
      (pref ++ (src.drop lo).take m) ++ base.drop (pref.length + m) := by
  rw [List.take_append_of_le_length (le_refl _), List.take_length,
    List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
    Nat.add_sub_cancel_left, List.drop_drop, Nat.add_comm, List.append_assoc]

lemma gf_targets_slice_eq {K : ℕ} {f : ℕ → List ℕ} {tail : List ℕ} {c : ℕ} (hc : c < K) :
    ((targets K f ++ tail).drop (start f c)).take (f c).length = f c := by
  have hblen := length_targets K f
  have hsm := start_mono f (show c + 1 ≤ K by wr_omega)
  have hss := start_succ f c
  rw [List.drop_append_of_le_length (by wr_omega), List.take_append_of_le_length (by
    rw [List.length_drop, hblen]; wr_omega)]
  exact List.ext_getElem (by rw [List.length_take, List.length_drop, hblen]; wr_omega) fun j hj1 hj2 => by
    rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ 0,
      targets_getD hc hj2, List.getD_eq_getElem _ _ hj2]

/-! ### Specification and verification of `gfEmitRowVerts` -/

/-- Specification of `gfEmitRowVerts`. -/
def gfEmitRowVertsSpec (w k δ : ℕ) :
    Spec (List ℕ × ℕ × RowSpec k δ × (ℕ → List ℕ) × List ℕ × List ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (tbl, tblPos0, spec, cV, cVTail, out0, outPos0, head0, om0) args =>
    let K := k + δ
    ⨆ (tblA : ℕ) (cVOffA : ℕ) (cVBufA : ℕ) (headA : ℕ) (outA : ℕ) (outMeta : ℕ),
    ⌜args = [tblA, tblPos0, cVOffA, cVBufA, headA, outA, outPos0, outMeta] ∧
      (∃ tblTail, tbl.drop tblPos0 = encLists spec.constituents ++ tblTail) ∧
      tblPos0 + (encLists spec.constituents).length ≤ tbl.length ∧
      head0.length = K ∧ om0.length = 2 ∧
      outPos0 + (encLists (emitRowVerts cV spec)).length ≤ out0.length ∧
      (∀ u < spec.rN, ((spec.constituents.getD u []).flatMap cV).length < 2 ^ w) ∧
      tbl.length < 2 ^ w ∧ out0.length < 2 ^ w ∧ outMeta + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list tblA tbl *
      Assn.list cVOffA (offsets K cV) *
      Assn.list cVBufA (targets K cV ++ cVTail) *
      Assn.list headA head0 *
      Assn.list outA out0 *
      Assn.list outMeta om0
  post := fun (tbl, tblPos0, spec, cV, cVTail, out0, outPos0, head0, _) args r =>
    let K := k + δ
    let emitted := encLists (emitRowVerts cV spec)
    let heads := spec.constituents.map fun cs => cs.headD 0
    ⨆ (tblA : ℕ) (cVOffA : ℕ) (cVBufA : ℕ) (headA : ℕ) (outA : ℕ) (outMeta : ℕ),
    ⌜args = [tblA, tblPos0, cVOffA, cVBufA, headA, outA, outPos0, outMeta] ∧ r = 0⌝ *
      Assn.list tblA tbl *
      Assn.list cVOffA (offsets K cV) *
      Assn.list cVBufA (targets K cV ++ cVTail) *
      Assn.list headA (heads ++ head0.drop spec.rN) *
      Assn.list outA (out0.take outPos0 ++ emitted ++ out0.drop (outPos0 + emitted.length)) *
      Assn.list outMeta [tblPos0 + (encLists spec.constituents).length, outPos0 + emitted.length]

/-- Step cost of `gfEmitRowVerts`: `O(out_verts + K + 1)`. -/
def gfEmitRowVertsCost (k δ : ℕ) (cV : ℕ → List ℕ) (spec : RowSpec k δ) : ℕ :=
  60 * (encLists (emitRowVerts cV spec)).length + 220 * (k + δ) + 180

private def emitVertsCopyInv (cV : ℕ → List ℕ) (out0 prefVerts cs : List ℕ)
    (outPos0 rN outPosC j oPos : ℕ) (oArr : List ℕ) : Prop :=
  j ≤ cs.length ∧
  oPos = outPosC + 1 + ((cs.take j).flatMap cV).length ∧
  oArr = (out0.take outPos0 ++ rN :: prefVerts ++ (cs.flatMap cV).length :: ((cs.take j).flatMap cV)) ++
    out0.drop oPos

private def emitVertsOuterInv {k δ : ℕ} (spec : RowSpec k δ) (cV : ℕ → List ℕ)
    (out0 head0 : List ℕ) (tblPos0 outPos0 u tblPosC outPosC : ℕ)
    (headArr outArr : List ℕ) : Prop :=
  let prefVerts := ((spec.constituents.take u).map fun cs => cs.flatMap cV).flatMap encList
  u ≤ spec.rN ∧
  tblPosC = tblPos0 + constListOff spec.constituents u ∧
  outPosC = outPos0 + 1 + prefVerts.length ∧
  headArr = (spec.constituents.take u).map (fun cs => cs.headD 0) ++ head0.drop u ∧
  outArr = (out0.take outPos0 ++ spec.rN :: prefVerts) ++ out0.drop outPosC

set_option maxHeartbeats 800000 in
theorem gfEmitRowVerts_meets {w k δ : ℕ} {p : Program} {f copySliceP : ℕ}
    (hp : p.procs[f]? = some (gfEmitRowVerts copySliceP))
    (hcopy : Meets w p copySliceP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((gfEmitRowVertsSpec w k δ).withCost fun x _ =>
      gfEmitRowVertsCost k δ x.2.2.2.1 x.2.2.1) := by
  sep_enter ⟨tbl, tblPos0, spec, cV, cVTail, out0, outPos0, head0, om0⟩
    with hdropE htbl_fit hhead0 hom0 hout_fit hv_w htbl_w hout_w houtMeta_w hw1
  wr_set K := k + δ
  rcases hdropE with ⟨tblTail, htbl_drop⟩
  have hcs_len : spec.constituents.length = spec.rN := spec.constituents_len
  have hrN_le : spec.rN ≤ K := spec.rN_le
  have hcVOff_len := length_offsets K cV
  have hcVBuf_len := length_targets K cV
  have hrN_eq : tbl[tblPos0]'(by unfold encLists at htbl_fit; simp at htbl_fit; wr_omega) = spec.rN := by
    have h1 := tbl_getElem_of_drop htbl_drop (idx := 0) (by simp [encLists]) (by unfold encLists at htbl_fit; simp at htbl_fit; wr_omega)
    simpa [encLists, hcs_len] using h1
  -- `rN := mem[tbl + tblPos]; tblPos := tblPos + 1; mem[outBuf + outPos] := rN; outPos := outPos + 1`
  have htblPos0_lt : tblPos0 < tbl.length := by unfold encLists at htbl_fit; simp at htbl_fit; wr_omega
  have houtPos0_lt : outPos0 < out0.length := by unfold encLists at hout_fit; simp at hout_fit; wr_omega
  sep_words
  have htbl_word : tblA + tbl.length ≤ 2 ^ w :=
    (by assumption : tbl ≠ [] → tblA + tbl.length ≤ 2 ^ w) (List.ne_nil_of_length_pos (by wr_omega))
  sep_step -- rN := mem[tbl + tblPos] (small: `tbl[tblPos0]`)
  sep_step -- tblPos := tblPos + 1
  sep_step -- mem[outBuf + outPos] := rN
  sep_step -- outPos := outPos + 1
  have hout_init : out0.set outPos0 (tbl[tblPos0]'htblPos0_lt) =
      (out0.take outPos0 ++ [spec.rN]) ++ out0.drop (outPos0 + 1) := by
    have htl : (out0.take outPos0).length = outPos0 := List.length_take_of_le (by wr_omega)
    have hset := list_set_at_prefix_end (base := out0) (pref := out0.take outPos0) (val := spec.rN) (by wr_omega)
    rw [htl, List.take_append_drop] at hset
    rw [hrN_eq, hset]
  -- Credit accounting: remaining vertex-emission words after index `u`
  let remEnc : ℕ → ℕ := fun u =>
    (((spec.constituents.drop u).map fun cs => cs.flatMap cV).flatMap encList).length
  let remCs : ℕ → ℕ := fun u =>
    ((spec.constituents.drop u).map List.length).sum
  have hremEnc_0 : remEnc 0 = (encLists (emitRowVerts cV spec)).length - 1 := by
    simp [remEnc, encLists, emitRowVerts]
  have hremCs_0 : remCs 0 ≤ K := by
    simpa [remCs] using rowSpec_constituents_sum_le spec
  have hremEnc_split : ∀ u (hu : u < spec.rN),
      remEnc u = 1 + ((spec.constituents[u]'(by wr_omega)).flatMap cV).length + remEnc (u + 1) := by
    intro u hu
    have hd : spec.constituents.drop u = spec.constituents[u]'(by wr_omega) :: spec.constituents.drop (u + 1) :=
      List.drop_eq_getElem_cons (by wr_omega)
    simp only [remEnc, hd, List.map_cons, List.flatMap_cons, List.length_append, encList, List.length_cons]
    wr_omega
  have hremCs_split : ∀ u (hu : u < spec.rN),
      remCs u = (spec.constituents[u]'(by wr_omega)).length + remCs (u + 1) := by
    intro u hu
    have hd : spec.constituents.drop u = spec.constituents[u]'(by wr_omega) :: spec.constituents.drop (u + 1) :=
      List.drop_eq_getElem_cons (by wr_omega)
    simp only [remCs, hd, List.map_cons, List.sum_cons]
  have hrem_pref : ∀ u ≤ spec.rN,
      (((spec.constituents.take u).map fun cs => cs.flatMap cV).flatMap encList).length + remEnc u =
        (encLists (emitRowVerts cV spec)).length - 1 := by
    intro u hu
    have hs : spec.constituents = spec.constituents.take u ++ spec.constituents.drop u :=
      (List.take_append_drop u spec.constituents).symm
    have h1 : (encLists (emitRowVerts cV spec)).length - 1 =
        ((spec.constituents.map fun cs => cs.flatMap cV).flatMap encList).length := by
      simp [encLists, emitRowVerts]
    rw [h1]; conv_rhs => rw [hs]
    simp [remEnc]
  -- Outer `for u in 0 .. rN`
  sep_for (fun u (st : List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let headArr := st.1; let outArr := st.2.1
    let tblPosC := st.2.2.1; let outPosC := st.2.2.2.1
    let clen0 := st.2.2.2.2.1; let vTot0 := st.2.2.2.2.2.1; let j0 := st.2.2.2.2.2.2.1
    let c0 := st.2.2.2.2.2.2.2.1; let lo0 := st.2.2.2.2.2.2.2.2.1
    let len0 := st.2.2.2.2.2.2.2.2.2.1; let x0 := st.2.2.2.2.2.2.2.2.2.2
    ⟨[tblA, tblPosC, cVOffA, cVBufA, headA, outA, outPosC, outMeta,
      spec.rN, u, clen0, vTot0, j0, c0, lo0, len0, x0],
     emitVertsOuterInv spec cV out0 head0 tblPos0 outPos0 u tblPosC outPosC headArr outArr,
     55 * remEnc u + 135 * remCs u + 60 * (spec.rN - u) + 30,
     [Assn.list tblA tbl,
      Assn.list cVOffA (offsets K cV),
      Assn.list cVBufA (targets K cV ++ cVTail),
      Assn.list headA headArr,
      Assn.list outA outArr,
      Assn.list outMeta om0]⟩) with ⟨headArr, outArr, tblPosC, outPosC,
        t_clen, t_vTot, t_j, t_c, t_lo, t_len, t_x⟩
  · dsimp only
    rw [hrN_eq] at hhi
    rcases hinv with ⟨_, htblC, houtC, hheadArr, houtArr⟩
    have hu_cs : u < spec.constituents.length := by wr_omega
    wr_set cs := spec.constituents[u]'hu_cs
    have hcs_mem : cs ∈ spec.constituents := List.getElem_mem hu_cs
    have hcs_ne : cs ≠ [] := spec.constituents_ne cs hcs_mem
    have hcs_pos : 0 < cs.length := List.length_pos_of_ne_nil hcs_ne
    have hcs_lt : ∀ c ∈ cs, c < K := spec.constituents_lt cs hcs_mem
    have hdrop_u : tbl.drop tblPosC = cs.length :: (cs ++ ((spec.constituents.drop (u + 1)).flatMap encList ++ tblTail)) := by
      rw [htblC, list_drop_add, htbl_drop]
      have hsub : constListOff spec.constituents u ≤ (encLists spec.constituents).length := by
        have h1 := constListOff_succ hu_cs
        have h2 : constListOff spec.constituents (u + 1) ≤ constListOff spec.constituents spec.constituents.length := by
          unfold constListOff
          have hsubL : (spec.constituents.take (u + 1)).Sublist (spec.constituents.take spec.constituents.length) := by
            rw [List.take_length]; exact List.take_sublist _ _
          have := (hsubL.flatMap encList).length_le
          wr_omega
        rw [constListOff_end] at h2; wr_omega
      rw [List.drop_append_of_le_length hsub, drop_encLists_take hu_cs]
      simp [List.append_assoc, cs]
    have htbl_step_le : tblPosC + 1 + cs.length ≤ tbl.length := by
      have h1 := constListOff_succ hu_cs
      have h2 : constListOff spec.constituents (u + 1) ≤ (encLists spec.constituents).length := by
        rw [← constListOff_end]
        unfold constListOff
        have hsubL : (spec.constituents.take (u + 1)).Sublist spec.constituents := List.take_sublist _ _
        rw [List.take_length]
        have := (hsubL.flatMap encList).length_le
        wr_omega
      dsimp only [cs] at *; wr_omega
    have hclen_eq : tbl[tblPosC]'(by wr_omega) = cs.length := by
      have h1 := tbl_getElem_of_drop (pref := [cs.length]) (suf := cs ++ ((spec.constituents.drop (u + 1)).flatMap encList ++ tblTail))
        (by simpa using hdrop_u) (idx := 0) (by simp) (by wr_omega)
      simpa using h1
    have htbl_at : ∀ j (hj : j < cs.length), tbl[tblPosC + 1 + j]'(by wr_omega) = cs[j]'hj := by
      intro j hj
      have h1 := tbl_getElem_of_drop (pref := cs.length :: cs)
        (suf := (spec.constituents.drop (u + 1)).flatMap encList ++ tblTail)
        (by simpa [List.cons_append] using hdrop_u) (idx := 1 + j) (by simp; wr_omega) (by wr_omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1
    have hhead_at : tbl[tblPosC + 1]'(by wr_omega) = cs.headD 0 := by
      have h1 := htbl_at 0 hcs_pos
      cases hcs : cs with
      | nil => exact absurd hcs hcs_ne
      | cons a t => simpa [hcs] using h1
    have hhead_len : headArr.length = K := by
      rw [hheadArr, List.length_append, List.length_map, List.length_take_of_le (by wr_omega), List.length_drop, hhead0]
      wr_omega
    have hvTot_le : (cs.flatMap cV).length < 2 ^ w := by
      have := hv_w u hhi
      rwa [List.getD_eq_getElem _ _ hu_cs] at this
    have hout_rem : outPosC + 1 + (cs.flatMap cV).length ≤ out0.length := by
      have h1 := hrem_pref u (by wr_omega)
      have h2 := hremEnc_split u hhi
      dsimp only [cs] at *; wr_omega
    have houtArr_len : outArr.length = out0.length := by
      rw [houtArr, List.length_append, List.length_append, List.length_take_of_le (by wr_omega),
        List.length_cons, List.length_drop]; wr_omega
    -- `clen := mem[tbl + tblPos]; tblPos := tblPos + 1; mem[headBuf + u] := mem[tbl + tblPos]; vTot := 0`
    have hfit_tp1 : tblPosC + 1 < 2 ^ w := by wr_omega
    have hfit_tbl1 : tblA + (tblPosC + 1) < 2 ^ w := by wr_omega
    have hu_hlen : u < headArr.length := by wr_omega
    sep_step -- clen
    sep_step -- tblPos := tblPos + 1
    sep_step -- mem[headBuf + u] := mem[tbl + tblPos]
    sep_step -- vTot := 0
    have hhead_next : headArr.set u (tbl[tblPosC + 1]'(by wr_omega)) =
        (spec.constituents.take (u + 1)).map (fun cs => cs.headD 0) ++ head0.drop (u + 1) := by
      have hdrop : head0.drop u = head0[u]'(by wr_omega) :: head0.drop (u + 1) :=
        List.drop_eq_getElem_cons (by wr_omega)
      rw [hheadArr, hdrop, List.set_append, List.length_map, List.length_take_of_le (by wr_omega),
        hhead_at, List.take_succ_eq_append_getElem hu_cs, List.map_append]
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero, List.append_assoc,
        List.singleton_append, List.map_singleton, cs]
    -- Inner loop 1: sum `(cV c).length` over `j in 0 .. cs.length`
    have hclen_pos : cs.length = tbl[tblPosC]'(by wr_omega) := hclen_eq.symm
    sep_for (fun j (ist : ℕ) =>
      ⟨[tblA, tblPosC + 1, cVOffA, cVBufA, headA, outA, outPosC, outMeta,
        spec.rN, u, cs.length, ((cs.take j).flatMap cV).length, j, ist, t_lo, t_len, t_x],
       j ≤ cs.length,
       35 * (cs.length - j) + 55 * remEnc u + 135 * remCs (u + 1) + 75 * cs.length + 60 * (spec.rN - (u + 1)) + 45,
       [Assn.list tblA tbl,
        Assn.list cVOffA (offsets K cV),
        Assn.list cVBufA (targets K cV ++ cVTail),
        Assn.list headA (headArr.set u (tbl[tblPosC + 1]'(by wr_omega))),
        Assn.list outA outArr,
        Assn.list outMeta om0]⟩) with t_c1
    · rw [hclen_eq] at hhi_1
      have hc_eq : tbl[tblPosC + 1 + j]'(by wr_omega) = cs[j]'hhi_1 := htbl_at j hhi_1
      have hc_lt : cs[j]'hhi_1 < K := hcs_lt _ (List.getElem_mem hhi_1)
      have hO0 : (offsets K cV)[cs[j]'hhi_1]'(by wr_omega) = start cV (cs[j]'hhi_1) := by
        rw [← List.getD_eq_getElem _ 0, offsets_getD cV (by wr_omega)]
      have hO1 : (offsets K cV)[cs[j]'hhi_1 + 1]'(by wr_omega) = start cV (cs[j]'hhi_1) + (cV (cs[j]'hhi_1)).length := by
        rw [← List.getD_eq_getElem _ 0, offsets_getD cV (by wr_omega), start_succ]
      have hsum_succ : ((cs.take (j + 1)).flatMap cV).length = ((cs.take j).flatMap cV).length + (cV (cs[j]'hhi_1)).length := by
        rw [List.take_succ_eq_append_getElem hhi_1, List.flatMap_append, List.flatMap_singleton, List.length_append]
      have hsum_le : ((cs.take (j + 1)).flatMap cV).length ≤ (cs.flatMap cV).length := by
        have := ((List.take_sublist (j + 1) cs).flatMap cV).length_le; exact this
      have hfit_j : tblPosC + 1 + j < 2 ^ w := by wr_omega
      have hfit_tj : tblA + (tblPosC + 1) + j < 2 ^ w := by wr_omega
      sep_step -- c := mem[tbl + tblPos + j]
      have hc_r : c = cs[j]'hhi_1 := by rw [hc, ← hc_eq]; congr 1; wr_omega
      subst hc_r
      sep_step -- vTot := vTot + (mem[cVOff + c + 1] - mem[cVOff + c])
    · -- Write `vTot` to `outBuf[outPos]`, increment `outPos`
      rw [hclen_eq, List.take_length]
      have hout_lt_arr : outPosC < outArr.length := by wr_omega
      sep_step -- mem[outBuf + outPos] := vTot
      sep_step -- outPos := outPos + 1
      wr_set prefVerts := ((spec.constituents.take u).map fun cs => cs.flatMap cV).flatMap encList
      have hout_after_len :
          outArr.set outPosC (cs.flatMap cV).length =
            (out0.take outPos0 ++ spec.rN :: prefVerts ++ [(cs.flatMap cV).length]) ++
              out0.drop (outPosC + 1) := by
        have hplen : (out0.take outPos0 ++ spec.rN :: prefVerts).length = outPosC := by
          simp [List.length_take_of_le (by wr_omega : outPos0 ≤ out0.length), houtC]; wr_omega
        rw [houtArr, ← hplen, list_set_at_prefix_end (by wr_omega), hplen]
      -- Inner loop 2: copy each `cV (cs[j])` into `outBuf`
      let remV : ℕ → ℕ := fun j => ((cs.drop j).flatMap cV).length
      have hremV_0 : remV 0 = (cs.flatMap cV).length := by simp [remV]
      have hremV_split : ∀ j (hj : j < cs.length), remV j = (cV (cs[j]'hj)).length + remV (j + 1) := by
        intro j hj
        dsimp only [remV]
        rw [List.drop_eq_getElem_cons hj, List.flatMap_cons, List.length_append]
      have hremV_add : ∀ j ≤ cs.length, ((cs.take j).flatMap cV).length + remV j = (cs.flatMap cV).length := by
        intro j hj
        have hs : cs = cs.take j ++ cs.drop j := (List.take_append_drop j cs).symm
        conv_rhs => rw [hs]
        simp [remV]
      sep_for (fun j (ist : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
        let oArr := ist.1; let oPos := ist.2.1
        ⟨[tblA, tblPosC + 1, cVOffA, cVBufA, headA, outA, oPos, outMeta,
          spec.rN, u, cs.length, (cs.flatMap cV).length, j, ist.2.2.1, ist.2.2.2.1, ist.2.2.2.2.1, ist.2.2.2.2.2],
         emitVertsCopyInv cV out0 prefVerts cs outPos0 spec.rN outPosC j oPos oArr,
         50 * remV j + 60 * (cs.length - j) + 55 * remEnc (u + 1) + 135 * remCs (u + 1) + 60 * (spec.rN - (u + 1)) + 40,
         [Assn.list tblA tbl,
          Assn.list cVOffA (offsets K cV),
          Assn.list cVBufA (targets K cV ++ cVTail),
          Assn.list headA (headArr.set u (tbl[tblPosC + 1]'(by wr_omega))),
          Assn.list outA oArr,
          Assn.list outMeta om0]⟩) with ⟨oArr, oPos, t_c2, t_lo2, t_len2, t_x2⟩
      · rcases hinv_1 with ⟨_, hoPos_eq, hoArr_eq⟩
        have hc_eq : tbl[tblPosC + 1 + j]'(by wr_omega) = cs[j]'hhi_1 := htbl_at j hhi_1
        have hc_lt : cs[j]'hhi_1 < K := hcs_lt _ (List.getElem_mem hhi_1)
        have hO0 : (offsets K cV)[cs[j]'hhi_1]'(by wr_omega) = start cV (cs[j]'hhi_1) := by
          rw [← List.getD_eq_getElem _ 0, offsets_getD cV (by wr_omega)]
        have hO1 : (offsets K cV)[cs[j]'hhi_1 + 1]'(by wr_omega) = start cV (cs[j]'hhi_1) + (cV (cs[j]'hhi_1)).length := by
          rw [← List.getD_eq_getElem _ 0, offsets_getD cV (by wr_omega), start_succ]
        have hsm := start_mono cV (show cs[j]'hhi_1 + 1 ≤ K by wr_omega)
        have hss := start_succ cV (cs[j]'hhi_1)
        have hsum_succ : ((cs.take (j + 1)).flatMap cV).length = ((cs.take j).flatMap cV).length + (cV (cs[j]'hhi_1)).length := by
          rw [List.take_succ_eq_append_getElem hhi_1, List.flatMap_append, List.flatMap_singleton, List.length_append]
        have hrem_j := hremV_add j (by wr_omega)
        have hrem_sp := hremV_split j hhi_1
        have hoArr_len : oArr.length = out0.length := by
          rw [hoArr_eq, List.length_append, List.length_append, List.length_append,
            List.length_take_of_le (by wr_omega), List.length_cons, List.length_cons, List.length_drop]
          wr_omega
        have hfit_tj : tblA + (tblPosC + 1) + j < 2 ^ w := by wr_omega
        sep_step -- c
        have hc_r : c = cs[j]'hhi_1 := by rw [hc, ← hc_eq]; congr 1; wr_omega
        subst hc_r
        sep_step -- lo
        have hlo_r : lo = start cV (cs[j]'hhi_1) := by rwa [← hO0]
        subst hlo_r
        sep_step -- len
        have hlen_r : len = (cV (cs[j]'hhi_1)).length := by rw [hO1] at hlen; wr_omega
        subst hlen_r
        sep_step from (targets K cV ++ cVTail, oArr, start cV (cs[j]'hhi_1), oPos, (cV (cs[j]'hhi_1)).length)
        sep_step -- outPos := outPos + len
        unfold emitVertsCopyInv; refine ⟨by wr_omega, by wr_omega, ?_⟩
        wr_set bigPref := out0.take outPos0 ++ spec.rN :: prefVerts ++ (cs.flatMap cV).length :: ((cs.take j).flatMap cV)
        have hbig_len : bigPref.length = oPos := by
          simp only [bigPref, List.length_append, List.length_take_of_le (by wr_omega : outPos0 ≤ out0.length),
            List.length_cons]; wr_omega
        have hslice := gf_targets_slice_eq (K := K) (f := cV) (tail := cVTail) hc_lt
        rw [hoArr_eq, ← hbig_len, list_copySlice_prefix_end, hslice, hbig_len]
        simp only [bigPref, List.take_succ_eq_append_getElem hhi_1, List.flatMap_append,
          List.flatMap_singleton, List.append_assoc, List.cons_append]
      · -- Exit inner loop 2: `tblPos := tblPos + clen`
        rcases hinv_1 with ⟨_, hoPos_eq, hoArr_eq⟩
        rw [List.take_length] at hoPos_eq hoArr_eq
        sep_step -- tblPos := tblPos + clen
        unfold emitVertsOuterInv
        have hpref_next : ((spec.constituents.take (u + 1)).map fun cs => cs.flatMap cV).flatMap encList =
            prefVerts ++ (cs.flatMap cV).length :: (cs.flatMap cV) := by
          rw [List.take_succ_eq_append_getElem hu_cs, List.map_append, List.flatMap_append,
            List.map_singleton, List.flatMap_singleton]
          rfl
        have htp_next : tblPosC + 1 + cs.length = tblPos0 + constListOff spec.constituents (u + 1) := by
          rw [htblC, constListOff_succ hu_cs]; dsimp only [cs]; wr_omega
        refine ⟨by wr_omega, htp_next, by rw [hpref_next, List.length_append, List.length_cons]; wr_omega,
          hhead_next, ?_⟩
        rw [hoArr_eq, hpref_next]
        simp only [List.append_assoc, List.cons_append]
      · have h1 := hremEnc_split u hhi; have h2 := hremCs_split u hhi
        rw [hremV_0]; dsimp only [cs] at *; push_cast; wr_omega
      · unfold emitVertsCopyInv
        refine ⟨Nat.zero_le _, by simp, ?_⟩
        simpa [List.append_assoc] using hout_after_len
    · have h1 := hremEnc_split u hhi; have h2 := hremCs_split u hhi
      rw [hclen_eq]; dsimp only [cs] at *; push_cast; wr_omega
  · -- Exit outer loop: write `(tblPos, outPos)` to `outMeta`, return 0!
    rw [hrN_eq] at hinv
    rcases hinv with ⟨_, htblC, houtC, hheadArr, houtArr⟩
    rw [← hcs_len, constListOff_end] at htblC
    rw [← hcs_len, List.take_length] at hheadArr houtC houtArr
    have hom_eq : om0 = [om0.getD 0 0, om0.getD 1 0] := by
      cases hc : om0 with
      | nil => rw [hc] at hom0; simp at hom0
      | cons a rest =>
        cases hr : rest with
        | nil => rw [hc, hr] at hom0; simp at hom0
        | cons b tl =>
          cases htl : tl with
          | nil => rfl
          | cons c u => rw [hc, hr, htl] at hom0; simp at hom0
    have hem_eq : spec.constituents.length :: ((spec.constituents.map fun cs => cs.flatMap cV).flatMap encList) =
        encLists (emitRowVerts cV spec) := by
      simp [encLists, emitRowVerts]
    have houtC_eq : outPosC = outPos0 + (encLists (emitRowVerts cV spec)).length := by
      rw [houtC, ← hem_eq, List.length_cons]; wr_omega
    have houtArr_fin : outArr = out0.take outPos0 ++ encLists (emitRowVerts cV spec) ++
        out0.drop (outPos0 + (encLists (emitRowVerts cV spec)).length) := by
      rw [houtArr, hem_eq, houtC_eq]
    sep_apply (congrArg (Assn.list outMeta) hom_eq)
    sep_step; sep_step
    sep_apply (congrArg (Assn.list outA) houtArr_fin)
    sep_apply (congrArg (Assn.list outMeta) (show [tblPosC, outPosC] =
      [tblPos0 + (encLists spec.constituents).length, outPos0 + (encLists (emitRowVerts cV spec)).length] by
      rw [htblC, houtC_eq]))
    refine SE.ret (EvalsTo.const (by wr_omega)) (by rfl : (((Expr.const 0).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
    sep_exists tblA, cVOffA, cVBufA, headA, outA, outMeta
  · unfold gfEmitRowVertsCost
    have hrem0 := hremEnc_0
    have hcs0 := hremCs_0
    have hpos_em : 1 ≤ (encLists (emitRowVerts cV spec)).length := by simp [encLists]
    rw [hrN_eq]; push_cast; wr_omega
  · unfold emitVertsOuterInv
    refine ⟨Nat.zero_le _, by rw [constListOff_zero], by simp, by simp, ?_⟩
    simp [hout_init]


end

end MinorDecomp

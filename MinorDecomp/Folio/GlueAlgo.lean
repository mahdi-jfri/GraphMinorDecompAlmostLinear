module

public import MinorDecomp.Folio.GlueAlgoMath
public import MinorDecomp.Folio.RowIsoHelpers
public import MinorDecomp.Society.CompactAlgoParts
public import WordRAM.Std.Adjacency
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Gluing Metadata Helpers for Lemma 14.1 (`GlueAlgo`)

Provides the linear-time Word-RAM helpers that record the `ConcreteGlue` metadata arrays alongside
`CompactAlgoParts` (`buildEmbR`, `emitVertPairs`, `emitEdgePairs`, `writeLocalIds`,
`emitPieceGraph`, `emitReplacement`) during the component loop of Lemma 14.1:

1. `fillPieceEdgeMetaProg`: for one replacement piece `H` of component `c` placed at edge offset
   `curM` in `J`, writes `eSup[curM + t] := c + 1`, `eLocU[curM + t] := H.edges[t].1`,
   `eLocV[curM + t] := H.edges[t].2` for `t < H.m`.
2. `copyMappedPortsProg`: writes `(N c).map embR` into `portsData` for component `c`.
3. `copyOrigVertsProg`: writes `N c ++ V c` into `origVData` for component `c`.
4. `buildNamedXProg`: maps the named vertex list `X` through `embR` to produce `X_J = X.map embR`.
5. Pure incremental-prefix lemmas proving that running these helpers over `c = 0, …, numC - 1`
   produces the exact arrays `glueVOwner`, `glueESup`, `eLocU`, `eLocV`, `repN`, `repPrivOff`,
   `ports`, `origV`, `origE` of `concreteGlueOfCompact` (`GlueAlgoMath.lean`).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Helper lemmas -/

private lemma padList_set_val {cap : ℕ} {xs : List ℕ} (h : xs.length < cap) (v : ℕ) :
    (Wram.padList cap xs).set xs.length v = Wram.padList cap (xs ++ [v]) :=
  Wram.padList_set_append h v

private lemma targets_getElem_slice_glue {numC c i : ℕ} {F : ℕ → List ℕ}
    (hc : c < numC) (hi : i < (F c).length) :
    (targets numC F)[start F c + i]'(by
      rw [length_targets]
      have h1 : start F c + (F c).length = start F (c + 1) := (start_succ F c).symm
      have h2 := start_mono F (show c + 1 ≤ numC by wr_omega)
      wr_omega) = (F c).getD i 0 := by
  have hlt : start F c + i < (targets numC F).length := by
    rw [length_targets]
    have h1 : start F c + (F c).length = start F (c + 1) := (start_succ F c).symm
    have h2 := start_mono F (show c + 1 ≤ numC by wr_omega)
    wr_omega
  rw [← List.getD_eq_getElem _ 0 hlt]
  exact targets_getD hc hi

/-! ## Section 1: `fillPieceEdgeMetaProg` -/

wram_def fillPieceEdgeMetaProg (c, hPtr, curM, eSupPtr, eLocUPtr, eLocVPtr) {
  hm := mem[hPtr + 1]
  he := hPtr + 2
  t := 0
  while t < hm {
    lu := mem[he + t + t]
    lv := mem[he + t + t + 1]
    mem[eSupPtr + curM + t] := c + 1
    mem[eLocUPtr + curM + t] := lu
    mem[eLocVPtr + curM + t] := lv
    t := t + 1
  }
  return 0
}

def fillPieceEdgeMetaSpec (w : ℕ) :
    Spec (ℕ × Graph × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (c, H, supPref, luPref, lvPref, cap) args =>
    ⨆ (hPtr : ℕ) (eSupPtr : ℕ) (eLocUPtr : ℕ) (eLocVPtr : ℕ),
    ⌜args = [c, hPtr, supPref.length, eSupPtr, eLocUPtr, eLocVPtr] ∧
      luPref.length = supPref.length ∧ lvPref.length = supPref.length ∧
      supPref.length + H.m ≤ cap ∧
      hPtr + H.encode.length < 2 ^ w ∧
      eSupPtr + cap < 2 ^ w ∧ eLocUPtr + cap < 2 ^ w ∧ eLocVPtr + cap < 2 ^ w ∧
      c + 2 < 2 ^ w ∧ 2 * H.m + 4 < 2 ^ w ∧ cap + 2 < 2 ^ w⌝ *
    Assn.list hPtr H.encode *
    Assn.list eSupPtr (Wram.padList cap supPref) *
    Assn.list eLocUPtr (Wram.padList cap luPref) *
    Assn.list eLocVPtr (Wram.padList cap lvPref)
  post := fun (c, H, supPref, luPref, lvPref, cap) args res =>
    ⨆ (hPtr : ℕ) (eSupPtr : ℕ) (eLocUPtr : ℕ) (eLocVPtr : ℕ),
    ⌜args = [c, hPtr, supPref.length, eSupPtr, eLocUPtr, eLocVPtr] ∧ res = 0⌝ *
    Assn.list hPtr H.encode *
    Assn.list eSupPtr (Wram.padList cap (supPref ++ List.replicate H.m (c + 1))) *
    Assn.list eLocUPtr (Wram.padList cap (luPref ++ H.edges.map Prod.fst)) *
    Assn.list eLocVPtr (Wram.padList cap (lvPref ++ H.edges.map Prod.snd))

def fillPieceEdgeMetaCost (hm : ℕ) : ℕ := 60 * hm + 40

theorem fillPieceEdgeMeta_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some fillPieceEdgeMetaProg) :
    Meets w prog f ((fillPieceEdgeMetaSpec w).withCost fun x _ => fillPieceEdgeMetaCost x.2.1.m) := by
  sep_enter ⟨c, H, supPref, luPref, lvPref, cap⟩ with hluLen hlvLen hcap hhW hsW hluW hlvW hcW h2mW hcapW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hh2W : hPtr + 2 < 2 ^ w := by
    have : 2 ≤ H.encode.length := by simp [Graph.encode, encPairs]
    wr_omega
  sep_apply Wram.list_encode_eq hPtr H
  sep_step -- hm := mem[hPtr + 1]
  sep_step -- he := hPtr + 2
  sep_step -- t := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ) =>
      let t := st.1; let lu_ := st.2.1; let lv_ := st.2.2
      ⟨[c, hPtr, supPref.length, eSupPtr, eLocUPtr, eLocVPtr, H.m, hPtr + 2, t, lu_, lv_],
       t ≤ H.m,
       55 * (H.m - t) + 15,
       [hPtr ↦ H.n, hPtr + 1 ↦ H.m, Assn.list (hPtr + 1 + 1) (edgeCells H.edges),
        Assn.list eSupPtr (Wram.padList cap (supPref ++ List.replicate t (c + 1))),
        Assn.list eLocUPtr (Wram.padList cap (luPref ++ (H.edges.take t).map Prod.fst)),
        Assn.list eLocVPtr (Wram.padList cap (lvPref ++ (H.edges.take t).map Prod.snd))]⟩)
    (fun st => H.m - st.1)
    from (0, 0, 0)
    with ⟨t, lu_, lv_⟩
  · have ht : t < H.m := by wr_omega
    have hec_len : (edgeCells H.edges).length = H.m + H.m := length_edgeCells H.edges
    have hsu_len : (supPref ++ List.replicate t (c + 1)).length = supPref.length + t := by simp
    have hlu_t_len : (luPref ++ (H.edges.take t).map Prod.fst).length = supPref.length + t := by
      simp [hluLen, Nat.min_eq_left (show t ≤ H.edges.length from Nat.le_of_lt ht)]
    have hlv_t_len : (lvPref ++ (H.edges.take t).map Prod.snd).length = supPref.length + t := by
      simp [hlvLen, Nat.min_eq_left (show t ≤ H.edges.length from Nat.le_of_lt ht)]
    have hpad1 : (Wram.padList cap (supPref ++ List.replicate t (c + 1))).length = cap :=
      Wram.length_padList (by wr_omega)
    have hpad2 : (Wram.padList cap (luPref ++ (H.edges.take t).map Prod.fst)).length = cap :=
      Wram.length_padList (by wr_omega)
    have hpad3 : (Wram.padList cap (lvPref ++ (H.edges.take t).map Prod.snd)).length = cap :=
      Wram.length_padList (by wr_omega)
    have hec_get := edgeCells_getD (E := H.edges) ht
    have hU : (edgeCells H.edges)[t + t]'(by wr_omega) = (H.edges.getD t (0, 0)).1 := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hec_get.1
    have hV : (edgeCells H.edges)[t + t + 1]'(by wr_omega) = (H.edges.getD t (0, 0)).2 := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hec_get.2
    sep_step -- lu
    have hlu_eq : lu = (H.edges.getD t (0, 0)).1 := by rw [‹lu = _›]; exact hU
    subst hlu_eq
    sep_step -- lv
    have hlv_eq : lv = (H.edges.getD t (0, 0)).2 := by rw [‹lv = _›]; exact hV
    subst hlv_eq
    sep_step -- mem[eSupPtr + curM + t] := c + 1
    sep_step -- mem[eLocUPtr + curM + t] := lu
    sep_step -- mem[eLocVPtr + curM + t] := lv
    sep_step -- t := t + 1
    · have h1 := padList_set_val (cap := cap) (xs := supPref ++ List.replicate t (c + 1)) (by wr_omega) (c + 1)
      rw [hsu_len] at h1
      rw [h1, List.append_assoc, ← List.replicate_succ']
    · have h2 := padList_set_val (cap := cap) (xs := luPref ++ (H.edges.take t).map Prod.fst) (by wr_omega)
        (H.edges.getD t (0, 0)).1
      rw [hlu_t_len] at h2
      rw [h2, List.append_assoc]
      congr 2; rw [List.take_succ_eq_append_getElem ht, List.map_append, List.map_singleton, List.getD_eq_getElem _ _ ht]
    · have h3 := padList_set_val (cap := cap) (xs := lvPref ++ (H.edges.take t).map Prod.snd) (by wr_omega)
        (H.edges.getD t (0, 0)).2
      rw [hlv_t_len] at h3
      rw [h3, List.append_assoc]
      congr 2; rw [List.take_succ_eq_append_getElem ht, List.map_append, List.map_singleton, List.getD_eq_getElem _ _ ht]
  · have hteq : t = H.m := by wr_omega
    subst hteq
    sep_apply (Wram.list_encode_eq hPtr H).symm
    have htake : H.edges.take H.m = H.edges := List.take_length
    rw [htake]
    sep_step -- return 0
  · unfold fillPieceEdgeMetaCost; wr_omega

/-! ## Section 2: `copyMappedPortsProg` -/

wram_def copyMappedPortsProg (nlist, no0, s, embR, dstPtr) {
  t := 0
  while t < s {
    v := mem[nlist + (no0 + t)]
    ev := mem[embR + v]
    mem[dstPtr + t] := ev
    t := t + 1
  }
  return 0
}

def copyMappedPortsSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × ℕ × List ℕ) where
  pre := fun (numC, N, c, embRList) args =>
    ⨆ (nlist : ℕ) (embR : ℕ) (dstPtr : ℕ),
    ⌜args = [nlist, start N c, (N c).length, embR, dstPtr] ∧
      c < numC ∧ (∀ x ∈ N c, x < embRList.length) ∧
      nlist + start N numC < 2 ^ w ∧
      embR + embRList.length < 2 ^ w ∧
      dstPtr + (N c).length < 2 ^ w ∧ (N c).length + 2 < 2 ^ w⌝ *
    Assn.list nlist (targets numC N) *
    Assn.list embR embRList *
    Assn.block dstPtr (N c).length
  post := fun (numC, N, c, embRList) args res =>
    ⨆ (nlist : ℕ) (embR : ℕ) (dstPtr : ℕ),
    ⌜args = [nlist, start N c, (N c).length, embR, dstPtr] ∧ res = 0⌝ *
    Assn.list nlist (targets numC N) *
    Assn.list embR embRList *
    Assn.list dstPtr ((N c).map fun x => embRList.getD x 0)

def copyMappedPortsCost (s : ℕ) : ℕ := 45 * s + 35

theorem copyMappedPorts_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some copyMappedPortsProg) :
    Meets w prog f ((copyMappedPortsSpec w).withCost fun x _ => copyMappedPortsCost (x.2.1 x.2.2.1).length) := by
  sep_enter ⟨numC, N, c, embRList⟩ with hc hNlt hnlW hembW hdstW hsW
  have hw1 : 1 < 2 ^ w := by wr_omega
  refine se_unpack_block
    (pre := [Assn.list nlist (targets numC N), Assn.list embR embRList])
    (post := []) fun dst0 hdst0 => ?_
  sep_step -- t := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × List ℕ) =>
      let t := st.1; let v_ := st.2.1; let ev_ := st.2.2.1; let dst := st.2.2.2
      ⟨[nlist, start N c, (N c).length, embR, dstPtr, t, v_, ev_],
       t ≤ (N c).length ∧ dst.length = (N c).length ∧
         ∀ k < t, dst.getD k 0 = embRList.getD ((N c).getD k 0) 0,
       40 * ((N c).length - t) + 15,
       [Assn.list nlist (targets numC N), Assn.list embR embRList, Assn.list dstPtr dst]⟩)
    (fun st => (N c).length - st.1)
    from (0, 0, 0, dst0)
    with ⟨t, v_, ev_, dst⟩
  · have ht : t < (N c).length := by wr_omega
    have htgt := targets_getElem_slice_glue hc ht
    have hidx_lt : start N c + t < (targets numC N).length := by
      rw [length_targets]; have h1 := (start_succ N c).symm
      have h2 := start_mono N (show c + 1 ≤ numC by wr_omega); wr_omega
    have hmem : (N c).getD t 0 ∈ N c := by rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
    have hv_lt : (N c).getD t 0 < embRList.length := hNlt _ hmem
    sep_step -- v
    have hv_eq : v = (N c).getD t 0 := by rw [‹v = _›]; exact htgt
    subst hv_eq
    have hev_get : embRList[(N c).getD t 0]'hv_lt = embRList.getD ((N c).getD t 0) 0 :=
      (List.getD_eq_getElem _ _ hv_lt).symm
    sep_step -- ev
    have hev_eq : ev = embRList.getD ((N c).getD t 0) 0 := by rw [‹ev = _›]; exact hev_get
    subst hev_eq
    sep_step -- mem[dstPtr + t] := ev
    sep_step -- t := t + 1
    · intro k hk
      by_cases hkt : k = t
      · subst hkt
        rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega), List.getElem_set_self (by rw [List.length_set, hinv_1]; exact ht)]
      · rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega), List.getElem_set_ne (by wr_omega),
          ← List.getD_eq_getElem _ 0 (by wr_omega)]
        exact hinv_2 k (by wr_omega)
  · have hteq : t = (N c).length := by wr_omega
    subst hteq
    have hdst_eq : dst = (N c).map fun x => embRList.getD x 0 := by
      apply List.ext_getElem (by simp [hinv_1])
      intro k hk _
      have hk' : k < (N c).length := by simpa [hinv_1] using hk
      simp only [List.getElem_map]
      have h1 := hinv_2 k hk'
      rwa [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk'] at h1
    sep_apply (congrArg (Assn.list dstPtr) hdst_eq)
    sep_step -- return 0
  · unfold copyMappedPortsCost; wr_omega

/-! ## Section 3: `copyOrigVertsProg` -/

wram_def copyOrigVertsProg (copyP : ℕ) (nlist, no0, s, vlist, vo0, vLen, dstPtr) {
  x := copyP(nlist + no0, dstPtr, s)
  x := copyP(vlist + vo0, dstPtr + s, vLen)
  return 0
}

def copyOrigVertsSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × (ℕ → List ℕ) × ℕ) where
  pre := fun (numC, N, V, c) args =>
    ⨆ (nlist : ℕ) (vlist : ℕ) (dstPtr : ℕ),
    ⌜args = [nlist, start N c, (N c).length, vlist, start V c, (V c).length, dstPtr] ∧
      c < numC ∧
      nlist + start N numC < 2 ^ w ∧
      vlist + start V (numC + 1) < 2 ^ w ∧
      dstPtr + ((N c).length + (V c).length) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list nlist (targets numC N) *
    Assn.list vlist (targets (numC + 1) V) *
    Assn.block dstPtr ((N c).length + (V c).length)
  post := fun (numC, N, V, c) args res =>
    ⨆ (nlist : ℕ) (vlist : ℕ) (dstPtr : ℕ),
    ⌜args = [nlist, start N c, (N c).length, vlist, start V c, (V c).length, dstPtr] ∧ res = 0⌝ *
    Assn.list nlist (targets numC N) *
    Assn.list vlist (targets (numC + 1) V) *
    Assn.list dstPtr (N c ++ V c)

def copyOrigVertsCost (s vLen : ℕ) : ℕ := 20 * s + 20 * vLen + 50

private lemma targets_split_glue (n : ℕ) (F : ℕ → List ℕ) {c : ℕ} (hc : c < n) :
    targets n F = targets c F ++ F c ++ ((List.range n).drop (c + 1)).flatMap F := by
  have hrange : List.range n = List.range c ++ c :: (List.range n).drop (c + 1) := by
    have h1 : (List.range n).take c = List.range c := by
      rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt hc)]
    have h2 : (List.range n).drop c = c :: (List.range n).drop (c + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hc]), List.getElem_range]
    rw [← h1, ← h2, List.take_append_drop]
  unfold targets; conv_lhs => rw [hrange]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]

theorem copyOrigVerts_meets {w : ℕ} {prog : Program} {f copyP : ℕ}
    (hp : prog.procs[f]? = some (copyOrigVertsProg copyP))
    (hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w prog f ((copyOrigVertsSpec w).withCost fun x _ =>
      copyOrigVertsCost (x.2.1 x.2.2.2).length (x.2.2.1 x.2.2.2).length) := by
  sep_enter ⟨numC, N, V, c⟩ with hc hnlW hvlW hdstW hw1
  have hN_mono : start N c ≤ start N numC := start_mono N (Nat.le_of_lt hc)
  have hc1 : c < numC + 1 := Nat.lt_succ_of_lt hc
  have hV_mono : start V c ≤ start V (numC + 1) := start_mono V (Nat.le_of_lt hc1)
  have hN_rejoin : Assn.list nlist (targets c N) *
      Assn.list (nlist + start N c) (N c) *
      Assn.list (nlist + start N c + (N c).length) (((List.range numC).drop (c + 1)).flatMap N) =
      Assn.list nlist (targets numC N) := by
    rw [targets_split_glue numC N hc, Assn.list_append, Assn.list_append, length_targets]
    simp only [List.length_append, length_targets, ← Nat.add_assoc]
  have hV_rejoin : Assn.list vlist (targets c V) *
      Assn.list (vlist + start V c) (V c) *
      Assn.list (vlist + start V c + (V c).length) (((List.range (numC + 1)).drop (c + 1)).flatMap V) =
      Assn.list vlist (targets (numC + 1) V) := by
    rw [targets_split_glue (numC + 1) V hc1, Assn.list_append, Assn.list_append, length_targets]
    simp only [List.length_append, length_targets, ← Nat.add_assoc]
  sep_apply (Assn.block_add dstPtr (N c).length (V c).length)
  refine se_unpack_block
    (pre := [Assn.list nlist (targets numC N), Assn.list vlist (targets (numC + 1) V)])
    (post := [Assn.block (dstPtr + (N c).length) (V c).length]) fun d1 hd1 => ?_
  refine se_unpack_block
    (pre := [Assn.list nlist (targets numC N), Assn.list vlist (targets (numC + 1) V), Assn.list dstPtr d1])
    (post := []) fun d2 hd2 => ?_
  sep_apply hN_rejoin.symm
  sep_step from (N c, d1) -- copyP
  sep_apply hN_rejoin
  sep_apply hV_rejoin.symm
  sep_step from (V c, d2) -- copyP
  sep_apply hV_rejoin
  sep_apply (show Assn.list dstPtr (N c) * Assn.list (dstPtr + (N c).length) (V c) =
      Assn.list dstPtr (N c ++ V c) by rw [Assn.list_append])
  sep_step -- return 0
  unfold copyOrigVertsCost; push_cast; wr_omega

/-! ## Section 4: `buildNamedXProg` -/

wram_def buildNamedXProg (xPtr, xLen, embR, xJOut) {
  i := 0
  while i < xLen {
    v := mem[xPtr + i]
    ev := mem[embR + v]
    mem[xJOut + i] := ev
    i := i + 1
  }
  return 0
}

def buildNamedXSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (X, embRList) args =>
    ⨆ (xPtr : ℕ) (embR : ℕ) (xJOut : ℕ),
    ⌜args = [xPtr, X.length, embR, xJOut] ∧
      (∀ v ∈ X, v < embRList.length) ∧
      xPtr + X.length < 2 ^ w ∧
      embR + embRList.length < 2 ^ w ∧
      xJOut + X.length < 2 ^ w ∧ X.length + 2 < 2 ^ w⌝ *
    Assn.list xPtr X *
    Assn.list embR embRList *
    Assn.block xJOut X.length
  post := fun (X, embRList) args res =>
    ⨆ (xPtr : ℕ) (embR : ℕ) (xJOut : ℕ),
    ⌜args = [xPtr, X.length, embR, xJOut] ∧ res = 0⌝ *
    Assn.list xPtr X *
    Assn.list embR embRList *
    Assn.list xJOut (X.map fun v => embRList.getD v 0)

def buildNamedXCost (a : ℕ) : ℕ := 45 * a + 35

theorem buildNamedX_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some buildNamedXProg) :
    Meets w prog f ((buildNamedXSpec w).withCost fun x _ => buildNamedXCost x.1.length) := by
  sep_enter ⟨X, embRList⟩ with hXlt hxW hembW hxjW haW
  have hw1 : 1 < 2 ^ w := by wr_omega
  refine se_unpack_block
    (pre := [Assn.list xPtr X, Assn.list embR embRList]) (post := []) fun out0 hout0 => ?_
  sep_step -- i := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × List ℕ) =>
      let i := st.1; let v_ := st.2.1; let ev_ := st.2.2.1; let out := st.2.2.2
      ⟨[xPtr, X.length, embR, xJOut, i, v_, ev_],
       i ≤ X.length ∧ out.length = X.length ∧
         ∀ k < i, out.getD k 0 = embRList.getD (X.getD k 0) 0,
       40 * (X.length - i) + 15,
       [Assn.list xPtr X, Assn.list embR embRList, Assn.list xJOut out]⟩)
    (fun st => X.length - st.1)
    from (0, 0, 0, out0)
    with ⟨i, v_, ev_, out⟩
  · have hi : i < X.length := by wr_omega
    have hv_get : X[i]'hi = X.getD i 0 := (List.getD_eq_getElem _ _ hi).symm
    have hv_lt : X[i]'hi < embRList.length := hXlt _ (List.getElem_mem hi)
    sep_step -- v
    have hev_get : embRList[X[i]'hi]'hv_lt = embRList.getD (X.getD i 0) 0 := by
      rw [← List.getD_eq_getElem _ 0 hv_lt, hv_get]
    sep_step -- ev
    sep_step -- mem[xJOut + i] := ev
    sep_step -- i := i + 1
    · intro k hk
      by_cases hki : k = i
      · subst hki
        rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega), List.getElem_set_self (by rw [List.length_set, hinv_1]; exact hi), ‹ev = _›, hev_get]
      · rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega), List.getElem_set_ne (by wr_omega),
          ← List.getD_eq_getElem _ 0 (by wr_omega)]
        exact hinv_2 k (by wr_omega)
  · have hieq : i = X.length := by wr_omega
    subst hieq
    have hout_eq : out = X.map fun v => embRList.getD v 0 := by
      apply List.ext_getElem (by simp [hinv_1])
      intro k hk _
      have hk' : k < X.length := by simpa [hinv_1] using hk
      simp only [List.getElem_map]
      have h1 := hinv_2 k hk'
      rwa [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk'] at h1
    sep_apply (congrArg (Assn.list xJOut) hout_eq)
    sep_step -- return 0
  · unfold buildNamedXCost; wr_omega

/-! ## Section 5: Pure prefix-concatenation lemmas matching `concreteGlueOfCompact` -/

/-- Accumulated `vOwner` list across components `0, …, k - 1`. -/
def vOwnerPrefix (C_R : Graph) (N : ℕ → List ℕ) (H_rep : ℕ → Graph) : ℕ → List ℕ
  | 0 => List.replicate C_R.n 0
  | k + 1 => vOwnerPrefix C_R N H_rep k ++ List.replicate ((H_rep k).n - (N k).length) (k + 1)

theorem vOwnerPrefix_length (C_R : Graph) (N : ℕ → List ℕ) (H_rep : ℕ → Graph) (k : ℕ) :
    (vOwnerPrefix C_R N H_rep k).length = privOff H_rep N C_R.n k := by
  induction k with
  | zero => simp [vOwnerPrefix, privOff]
  | succ k ih => simp [vOwnerPrefix, privOff, ih]

theorem vOwnerPrefix_getD (C_R : Graph) (numC : ℕ) (N : ℕ → List ℕ) (H_rep : ℕ → Graph)
    {v : ℕ} (hv : v < privOff H_rep N C_R.n numC) :
    (vOwnerPrefix C_R N H_rep numC).getD v 0 = glueVOwner C_R numC N H_rep v := by
  by_cases hv_ctx : v < C_R.n
  · rw [glueVOwner_ctx hv_ctx]
    suffices h : ∀ k, (vOwnerPrefix C_R N H_rep k).getD v 0 = 0 from h numC
    intro k; induction k with
    | zero => rw [vOwnerPrefix, List.getD_eq_getElem _ _ (by simp [hv_ctx]), List.getElem_replicate]
    | succ k ih =>
      rw [vOwnerPrefix, List.getD_append _ _ _ _ (by rw [vOwnerPrefix_length]; exact lt_of_lt_of_le hv_ctx (base_le_privOff H_rep N C_R.n k))]
      exact ih
  · obtain ⟨c, hc, h1, h2⟩ := exists_privInterval (C_R := C_R) (numC := numC) (N := N) (H_rep := H_rep) (by wr_omega) hv
    rw [(glueVOwner_priv hc h1 h2).1]
    suffices h : ∀ k, c < k → (vOwnerPrefix C_R N H_rep k).getD v 0 = c + 1 from h numC hc
    intro k; induction k with
    | zero => intro h; wr_omega
    | succ k ih =>
      intro hck
      by_cases hck' : c < k
      · rw [vOwnerPrefix, List.getD_append _ _ _ _ (by
          rw [vOwnerPrefix_length]
          exact lt_of_lt_of_le h2 (privOff_mono H_rep N C_R.n (Nat.succ_le_of_lt hck')))]
        exact ih hck'
      · have hkc : k = c := by wr_omega
        subst hkc
        rw [vOwnerPrefix, List.getD_append_right _ _ _ _ (by rw [vOwnerPrefix_length]; exact h1),
          vOwnerPrefix_length]
        have hlt : v - privOff H_rep N C_R.n k < (H_rep k).n - (N k).length := by
          simp only [privOff] at h2; wr_omega
        rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]

/-- Accumulated `eSup`, `eLocU`, `eLocV` lists across components `0, …, k - 1`. -/
def eSupPrefix (C_R : Graph) (H_rep : ℕ → Graph) : ℕ → List ℕ
  | 0 => List.replicate C_R.m 0
  | k + 1 => eSupPrefix C_R H_rep k ++ List.replicate (H_rep k).m (k + 1)

def eLocUPrefix (C_R : Graph) (H_rep : ℕ → Graph) : ℕ → List ℕ
  | 0 => List.replicate C_R.m 0
  | k + 1 => eLocUPrefix C_R H_rep k ++ (H_rep k).edges.map Prod.fst

def eLocVPrefix (C_R : Graph) (H_rep : ℕ → Graph) : ℕ → List ℕ
  | 0 => List.replicate C_R.m 0
  | k + 1 => eLocVPrefix C_R H_rep k ++ (H_rep k).edges.map Prod.snd

theorem eSupPrefix_length (C_R : Graph) (H_rep : ℕ → Graph) (k : ℕ) :
    (eSupPrefix C_R H_rep k).length = glueEdgeOff C_R H_rep k := by
  induction k with
  | zero => simp [eSupPrefix, glueEdgeOff]
  | succ k ih => simp [eSupPrefix, glueEdgeOff, ih]

theorem eLocUPrefix_length (C_R : Graph) (H_rep : ℕ → Graph) (k : ℕ) :
    (eLocUPrefix C_R H_rep k).length = glueEdgeOff C_R H_rep k := by
  induction k with
  | zero => simp [eLocUPrefix, glueEdgeOff]
  | succ k ih => simp [eLocUPrefix, glueEdgeOff, Graph.m, ih]

theorem eLocVPrefix_length (C_R : Graph) (H_rep : ℕ → Graph) (k : ℕ) :
    (eLocVPrefix C_R H_rep k).length = glueEdgeOff C_R H_rep k := by
  induction k with
  | zero => simp [eLocVPrefix, glueEdgeOff]
  | succ k ih => simp [eLocVPrefix, glueEdgeOff, Graph.m, ih]

theorem eSupPrefix_getD (C_R : Graph) (numC : ℕ) (H_rep : ℕ → Graph)
    {eid : ℕ} (heid : eid < glueEdgeOff C_R H_rep numC) :
    (eSupPrefix C_R H_rep numC).getD eid 0 = glueESup C_R numC H_rep eid := by
  by_cases hctx : eid < C_R.m
  · rw [glueESup_ctx hctx]
    suffices h : ∀ k, (eSupPrefix C_R H_rep k).getD eid 0 = 0 from h numC
    intro k; induction k with
    | zero => rw [eSupPrefix, List.getD_eq_getElem _ _ (by simp [hctx]), List.getElem_replicate]
    | succ k ih =>
      rw [eSupPrefix, List.getD_append _ _ _ _ (by rw [eSupPrefix_length]; exact lt_of_lt_of_le hctx (base_le_glueEdgeOff C_R H_rep k))]
      exact ih
  · obtain ⟨c, hc, h1, h2⟩ := exists_edgeInterval (C_R := C_R) (numC := numC) (H_rep := H_rep) (by wr_omega) heid
    rw [glueESup_piece hc h1 h2]
    suffices h : ∀ k, c < k → (eSupPrefix C_R H_rep k).getD eid 0 = c + 1 from h numC hc
    intro k; induction k with
    | zero => intro h; wr_omega
    | succ k ih =>
      intro hck
      by_cases hck' : c < k
      · rw [eSupPrefix, List.getD_append _ _ _ _ (by
          rw [eSupPrefix_length]
          exact lt_of_lt_of_le h2 (glueEdgeOff_mono C_R H_rep (Nat.succ_le_of_lt hck')))]
        exact ih hck'
      · have hkc : k = c := by wr_omega
        subst hkc
        rw [eSupPrefix, List.getD_append_right _ _ _ _ (by rw [eSupPrefix_length]; exact h1),
          eSupPrefix_length]
        have hlt : eid - glueEdgeOff C_R H_rep k < (H_rep k).m := by
          simp only [glueEdgeOff] at h2; wr_omega
        rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]

theorem eLocPrefix_getD_piece (C_R : Graph) (numC : ℕ) (H_rep : ℕ → Graph)
    {c : ℕ} (hc : c < numC) {t : ℕ} (ht : t < (H_rep c).m) :
    (eLocUPrefix C_R H_rep numC).getD (glueEdgeOff C_R H_rep c + t) 0 = ((H_rep c).edges.getD t (0, 0)).1 ∧
    (eLocVPrefix C_R H_rep numC).getD (glueEdgeOff C_R H_rep c + t) 0 = ((H_rep c).edges.getD t (0, 0)).2 := by
  have h2 : glueEdgeOff C_R H_rep c + t < glueEdgeOff C_R H_rep (c + 1) := by simp [glueEdgeOff, ht]
  constructor
  · suffices h : ∀ k, c < k →
        (eLocUPrefix C_R H_rep k).getD (glueEdgeOff C_R H_rep c + t) 0 = ((H_rep c).edges.getD t (0, 0)).1 from h numC hc
    intro k; induction k with
    | zero => intro h; wr_omega
    | succ k ih =>
      intro hck
      by_cases hck' : c < k
      · rw [eLocUPrefix, List.getD_append _ _ _ _ (by
          rw [eLocUPrefix_length]
          exact lt_of_lt_of_le h2 (glueEdgeOff_mono C_R H_rep (Nat.succ_le_of_lt hck')))]
        exact ih hck'
      · have hkc : k = c := by wr_omega
        subst hkc
        rw [eLocUPrefix, List.getD_append_right _ _ _ _ (by rw [eLocUPrefix_length]; wr_omega),
          eLocUPrefix_length, Nat.add_sub_cancel_left]
        have ht' : t < (H_rep k).edges.length := ht
        rw [List.getD_eq_getElem _ _ (by simp [ht']), List.getElem_map, ← List.getD_eq_getElem _ (0, 0) ht']
  · suffices h : ∀ k, c < k →
        (eLocVPrefix C_R H_rep k).getD (glueEdgeOff C_R H_rep c + t) 0 = ((H_rep c).edges.getD t (0, 0)).2 from h numC hc
    intro k; induction k with
    | zero => intro h; wr_omega
    | succ k ih =>
      intro hck
      by_cases hck' : c < k
      · rw [eLocVPrefix, List.getD_append _ _ _ _ (by
          rw [eLocVPrefix_length]
          exact lt_of_lt_of_le h2 (glueEdgeOff_mono C_R H_rep (Nat.succ_le_of_lt hck')))]
        exact ih hck'
      · have hkc : k = c := by wr_omega
        subst hkc
        rw [eLocVPrefix, List.getD_append_right _ _ _ _ (by rw [eLocVPrefix_length]; wr_omega),
          eLocVPrefix_length, Nat.add_sub_cancel_left]
        have ht' : t < (H_rep k).edges.length := ht
        rw [List.getD_eq_getElem _ _ (by simp [ht']), List.getElem_map, ← List.getD_eq_getElem _ (0, 0) ht']

/-- Deterministic linkable module for the `GlueAlgo` helpers. -/
def glueAlgoMod : Module String := ⟨[
  ("rm_fillPieceEdgeMeta", fun _ => fillPieceEdgeMetaProg),
  ("rm_copyMappedPorts", fun _ => copyMappedPortsProg),
  ("rm_copyOrigVerts", fun idx => copyOrigVertsProg (idx "copy")),
  ("rm_buildNamedX", fun _ => buildNamedXProg)
]⟩

theorem glueAlgoMod_noRand : glueAlgoMod.NoRand := by
  unfold glueAlgoMod; wram_no_rand

end MinorDecomp

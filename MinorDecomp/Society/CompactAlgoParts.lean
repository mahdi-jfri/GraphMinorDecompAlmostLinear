module

public import MinorDecomp.Society.CompactAlgoMath
public import MinorDecomp.Wram.Induced
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM helper procedures for Lemma 8.4 (Replacing components by bounded graphs)

This file implements and verifies the elementary linear-time word-RAM helper routines composed by
`MinorDecomp/Society/CompactAlgo.lean`:

1. `buildEmbR`: fills `embR[origV[i]] := i` for `i < C_R.n`.
2. `emitVertPairs` / `emitEdgePairs`: build the pair lists `vertPairs` and `edgePairs` passed to
   `WordRAM.Std.adjBuild` to bucket non-`R` vertices `V c` and non-`R`-incident edge IDs `E c`
   across all components `c < numC` in `O(G.size + 1)` total time.
3. `writeLocalIds` / `emitPieceGraph`: construct each component piece `P_c.encode` using a shared
   `G.n`-word `localId` table (never cleared between components) in `O(|N c| + |V c| + |E c| + 1)`.
4. `isDupProt` / `buildProtectedX`: construct the deduplicated protected-neighbour list
   `protectedX s P_c` of length `≤ 2s < 2k` in `O(|E c| + s² + 1)` time.
5. `markPortReach`: from component labels `LH` of `H₀`, mark all vertices in components meeting
   `{0, …, s - 1}` (`portReachMarks LH H₀.n s`) in `O(H₀.n + 1)` time.
6. `emitSmallCliqueRow` / `emitSmallClique`: emit the terminal-clique edges of a small-terminal
   component (`s ≤ 3`) directly into the output edge buffer in `O(s² + 1) = O(1)` time.
7. `emitReplacement`: map a bounded replacement graph `H` into the output edge buffer, mapping
   terminals `a < s` to `embR[N[c][a]]` and private vertices `a ≥ s` to `curN + (a - s)`, in
   `O(H.m + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Helper list lemmas -/

private lemma padList_set_two' {cap : ℕ} {es : List (ℕ × ℕ)} (h : es.length < cap) (u v : ℕ) :
    ((Wram.padList (cap + cap) (edgeCells es)).set (es.length + es.length) u).set
      (es.length + es.length + 1) v =
    Wram.padList (cap + cap) (edgeCells (es ++ [(u, v)])) := by
  have h1 := Wram.padList_set_two h u v
  simpa [edgeCells, List.flatMap_append] using h1

private lemma list_getD_set_eq {l : List ℕ} {i j x : ℕ} (hi : i < l.length) :
    (l.set i x).getD j 0 = if i = j then x else l.getD j 0 := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getD_eq_getElem _ _ hj, List.getElem_set]
  · have hne : i ≠ j := by wr_omega
    simp only [hne, ↓reduceIte]
    rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]

private lemma padList_eq_self {n : ℕ} {xs : List ℕ} (h : xs.length = n) :
    Wram.padList n xs = xs := by
  simp [Wram.padList, h]

private lemma targets_getElem_slice {numC c i : ℕ} {F : ℕ → List ℕ}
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

/-! ## 1. `buildEmbR`: inverse vertex map `embR[origV[i]] := i` -/

/-- Stepwise pure model of `buildEmbR`. -/
def embRListStep (origV : List ℕ) (n : ℕ) : ℕ → List ℕ
  | 0 => List.replicate n 0
  | r + 1 => (embRListStep origV n r).set (origV.getD r 0) r

theorem length_embRListStep (origV : List ℕ) (n r : ℕ) :
    (embRListStep origV n r).length = n := by
  induction r with
  | zero => simp [embRListStep]
  | succ k ih => simp [embRListStep, ih]

theorem embRListStep_getD_of_nodup {origV : List ℕ} {n : ℕ}
    (hnd : origV.Nodup) (hlt : ∀ i < origV.length, origV.getD i 0 < n)
    {r : ℕ} (hr : r ≤ origV.length) {i : ℕ} (hi : i < r) :
    (embRListStep origV n r).getD (origV.getD i 0) 0 = i := by
  induction r with
  | zero => wr_omega
  | succ k ih =>
    simp only [embRListStep]
    have hk : k < origV.length := by wr_omega
    rw [list_getD_set_eq (by rw [length_embRListStep]; exact hlt k hk)]
    by_cases hik : i = k
    · subst hik; simp
    · have hne : origV.getD k 0 ≠ origV.getD i 0 := by
        intro hEq
        rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by wr_omega)] at hEq
        exact hik ((List.Nodup.getElem_inj_iff hnd).mp hEq).symm
      simp only [hne, ↓reduceIte]
      exact ih (by wr_omega) (by wr_omega)

/-- Fill `embR[origV[i]] := i` for `i = 0, …, crN - 1`. -/
wram_def buildEmbR (ov, crN, embR) {
  for i in 0 .. crN {
    mem[embR + mem[ov + i]] := i
  }
  return 0
}

def buildEmbRSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (origV, n) args => ⨆ (ov : ℕ) (embR : ℕ),
    ⌜args = [ov, origV.length, embR] ∧ (∀ i < origV.length, origV.getD i 0 < n) ∧
      1 < 2 ^ w⌝ *
    Assn.list ov origV * Assn.list embR (List.replicate n 0)
  post := fun (origV, n) args v => ⨆ (ov : ℕ) (embR : ℕ),
    ⌜args = [ov, origV.length, embR] ∧ v = 0⌝ *
    Assn.list ov origV * Assn.list embR (embRListStep origV n origV.length)

theorem buildEmbR_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some buildEmbR) :
    Meets w p f ((buildEmbRSpec w).withCost fun x _ => 40 * x.1.length + 20) := by
  sep_enter ⟨origV, n⟩ with hlt hw1
  sep_for fun i =>
    ⟨[ov, origV.length, embR, i], i ≤ origV.length, 25 * (origV.length - i) + 5,
      [Assn.list ov origV, Assn.list embR (embRListStep origV n i)]⟩
  · have hlen := length_embRListStep origV n i
    have hvi : origV[i]'hhi < n := by
      rw [← List.getD_eq_getElem _ 0 hhi]; exact hlt i hhi
    sep_run
    rw [← List.getD_eq_getElem _ 0 hhi]; rfl
  · sep_run

/-! ## 2. `emitVertPairs` and `emitEdgePairs` -/

/-- Emit `(if L[i] < numC then L[i] else numC, i)` for `i = 0, …, n - 1` into `out`. -/
wram_def emitVertPairs (lp, n, numC, out) {
  for i in 0 .. n {
    lv := mem[lp + i]
    if lv < numC {
      mem[out + i + i] := lv
    } else {
      mem[out + i + i] := numC
    }
    mem[out + i + i + 1] := i
    lv := 0
  }
  return 0
}

def emitVertPairsSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (L, numC) args => ⨆ (lp : ℕ) (out : ℕ),
    ⌜args = [lp, L.length, numC, out] ∧ 1 < 2 ^ w⌝ *
    Assn.list lp L * Assn.list out (List.replicate (L.length + L.length) 0)
  post := fun (L, numC) args v => ⨆ (lp : ℕ) (out : ℕ),
    ⌜args = [lp, L.length, numC, out] ∧ v = 0⌝ *
    Assn.list lp L * Assn.list out (edgeCells (vertPairs L L.length numC))

theorem emitVertPairs_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some emitVertPairs) :
    Meets w p f ((emitVertPairsSpec w).withCost fun x _ => 60 * x.1.length + 20) := by
  sep_enter ⟨L, numC⟩ with hw1
  sep_apply (congrArg (Assn.list out) (Wram.padList_nil (L.length + L.length))).symm
  have h0 : vertPairs L 0 numC = [] := rfl
  sep_apply (congrArg (fun ps => Assn.list out (Wram.padList (L.length + L.length) (edgeCells ps))) h0).symm
  sep_for fun i =>
    ⟨[lp, L.length, numC, out, i, 0], i ≤ L.length, 45 * (L.length - i) + 5,
      [Assn.list lp L, Assn.list out (Wram.padList (L.length + L.length) (edgeCells (vertPairs L i numC)))]⟩
  · have hvp_len : (vertPairs L i numC).length = i := length_vertPairs L i numC
    have hpad_len : (Wram.padList (L.length + L.length) (edgeCells (vertPairs L i numC))).length =
        L.length + L.length := Wram.length_padList (by rw [length_edgeCells, hvp_len]; wr_omega)
    have hsucc : vertPairs L (i + 1) numC =
        vertPairs L i numC ++ [(if L.getD i 0 < numC then L.getD i 0 else numC, i)] := by
      simp [vertPairs, List.range_succ]
    have hLi : L[i]'hhi = L.getD i 0 := (List.getD_eq_getElem L 0 hhi).symm
    sep_step -- lv := mem[lp + i]
    sep_step -- if lv < numC
    · sep_step -- mem[out + i + i] := lv
      sep_step -- mem[out + i + i + 1] := i
      sep_run
      have hset := padList_set_two' (cap := L.length) (es := vertPairs L i numC) (by wr_omega) (L.getD i 0) i
      rw [hvp_len] at hset
      rw [hLi, hset, hsucc, ite_eq_left_iff.mpr (fun hn => absurd (by rw [← hLi]; exact hcond) hn)]
    · sep_step -- mem[out + i + i] := numC
      sep_step -- mem[out + i + i + 1] := i
      sep_run
      have hset := padList_set_two' (cap := L.length) (es := vertPairs L i numC) (by wr_omega) numC i
      rw [hvp_len] at hset
      have hge : ¬ L.getD i 0 < numC := by rw [← hLi]; wr_omega
      rw [hset, hsucc, ite_eq_right_iff.mpr (fun h => absurd h hge)]
  · sep_run
    rw [padList_eq_self (by rw [length_edgeCells, length_vertPairs])]

/-- Emit `(edgeOwner G L numC j, j)` for `j = 0, …, G.m - 1` into `out`. -/
wram_def emitEdgePairs (e, m, lp, numC, out) {
  for j in 0 .. m {
    u := mem[e + j + j]
    v := mem[e + j + j + 1]
    lu := mem[lp + u]
    lv := mem[lp + v]
    if lu < numC {
      mem[out + j + j] := lu
    } else {
      if lv < numC {
        mem[out + j + j] := lv
      } else {
        mem[out + j + j] := numC
      }
    }
    mem[out + j + j + 1] := j
    u := 0
    v := 0
    lu := 0
    lv := 0
  }
  return 0
}

def emitEdgePairsSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (G, L, numC) args => ⨆ (e : ℕ) (lp : ℕ) (out : ℕ),
    ⌜args = [e, G.m, lp, numC, out] ∧ G.IsValid ∧ L.length = G.n ∧ 1 < 2 ^ w⌝ *
    Assn.list e (edgeCells G.edges) * Assn.list lp L *
    Assn.list out (List.replicate (G.m + G.m) 0)
  post := fun (G, L, numC) args v => ⨆ (e : ℕ) (lp : ℕ) (out : ℕ),
    ⌜args = [e, G.m, lp, numC, out] ∧ v = 0⌝ *
    Assn.list e (edgeCells G.edges) * Assn.list lp L *
    Assn.list out (edgeCells (edgePairs G L numC))

theorem emitEdgePairs_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some emitEdgePairs) :
    Meets w p f ((emitEdgePairsSpec w).withCost fun x _ => 95 * x.1.m + 15) := by
  sep_enter ⟨G, L, numC⟩ with hG hLlen hw1
  sep_apply (congrArg (Assn.list out) (Wram.padList_nil (G.m + G.m))).symm
  let epPrefix (k : ℕ) : List (ℕ × ℕ) := (List.range k).map fun j => (edgeOwner G L numC j, j)
  have h0 : epPrefix 0 = [] := rfl
  sep_apply (congrArg (fun ps => Assn.list out (Wram.padList (G.m + G.m) (edgeCells ps))) h0).symm
  sep_for fun j =>
    ⟨[e, G.m, lp, numC, out, j, 0, 0, 0, 0], j ≤ G.m, 85 * (G.m - j) + 5,
      [Assn.list e (edgeCells G.edges), Assn.list lp L,
       Assn.list out (Wram.padList (G.m + G.m) (edgeCells (epPrefix j)))]⟩
  · have he_len : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
    have hep_len : (epPrefix j).length = j := by simp [epPrefix]
    have hpad_len : (Wram.padList (G.m + G.m) (edgeCells (epPrefix j))).length = G.m + G.m :=
      Wram.length_padList (by rw [length_edgeCells, hep_len]; wr_omega)
    have hmem : G.edges.getD j (0, 0) ∈ G.edges := by
      rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
    have hlt := hG _ hmem
    have hU : (edgeCells G.edges)[j + j]'(by wr_omega) = (G.edges.getD j (0, 0)).1 :=
      edgeCells_getElem_fst hhi _
    have hV : (edgeCells G.edges)[j + j + 1]'(by wr_omega) = (G.edges.getD j (0, 0)).2 :=
      edgeCells_getElem_snd hhi _
    have hsucc : epPrefix (j + 1) = epPrefix j ++ [(edgeOwner G L numC j, j)] := by
      simp [epPrefix, List.range_succ]
    sep_step -- u
    rw [hU] at hu; subst hu
    sep_step -- v
    rw [hV] at hv; subst hv
    have hLu : L[(G.edges.getD j (0, 0)).1]'(by wr_omega) = L.getD (G.edges.getD j (0, 0)).1 0 :=
      (List.getD_eq_getElem L 0 (by wr_omega)).symm
    have hLv : L[(G.edges.getD j (0, 0)).2]'(by wr_omega) = L.getD (G.edges.getD j (0, 0)).2 0 :=
      (List.getD_eq_getElem L 0 (by wr_omega)).symm
    sep_step -- lu
    rw [hLu] at hlu; subst hlu
    sep_step -- lv
    rw [hLv] at hlv; subst hlv
    sep_step -- if lu < numC
    · have hown : edgeOwner G L numC j = L.getD (G.edges.getD j (0, 0)).1 0 := by
        unfold edgeOwner; simp only [hcond, ↓reduceIte]
      sep_step; sep_step; sep_run
      have hset := padList_set_two' (cap := G.m) (es := epPrefix j) (by wr_omega) (edgeOwner G L numC j) j
      rw [hep_len, hown] at hset
      rw [hset, ← hown, ← hsucc]
    · sep_step -- if lv < numC
      · have hown : edgeOwner G L numC j = L.getD (G.edges.getD j (0, 0)).2 0 := by
          unfold edgeOwner; dsimp only; split_ifs <;> wr_omega
        sep_step; sep_step; sep_run
        have hset := padList_set_two' (cap := G.m) (es := epPrefix j) (by wr_omega) (edgeOwner G L numC j) j
        rw [hep_len, hown] at hset
        rw [hset, ← hown, ← hsucc]
      · have hown : edgeOwner G L numC j = numC := by
          unfold edgeOwner; dsimp only; split_ifs <;> wr_omega
        sep_step; sep_step; sep_run
        have hset := padList_set_two' (cap := G.m) (es := epPrefix j) (by wr_omega) (edgeOwner G L numC j) j
        rw [hep_len, hown] at hset
        rw [hset, ← hown, ← hsucc]
  · sep_run
    rw [padList_eq_self (by rw [length_edgeCells]; simp [epPrefix])]
    rfl

/-! ## 3. `writeLocalIds` and `emitPieceGraph` -/

/-- Pure update of `lid` by setting `lid[xs[i]] := base + i` for `i = 0, …, r - 1`. -/
def setIdsStep (lid xs : List ℕ) (base : ℕ) : ℕ → List ℕ
  | 0 => lid
  | r + 1 => (setIdsStep lid xs base r).set (xs.getD r 0) (base + r)

theorem length_setIdsStep (lid xs : List ℕ) (base r : ℕ) :
    (setIdsStep lid xs base r).length = lid.length := by
  induction r with
  | zero => rfl
  | succ k ih => simp [setIdsStep, ih]

theorem setIdsStep_getD_mem {lid xs : List ℕ} {base : ℕ}
    (hnd : xs.Nodup) (hlt : ∀ x ∈ xs, x < lid.length) {r : ℕ} (hr : r ≤ xs.length)
    {i : ℕ} (hi : i < r) :
    (setIdsStep lid xs base r).getD (xs.getD i 0) 0 = base + i := by
  induction r with
  | zero => wr_omega
  | succ k ih =>
    simp only [setIdsStep]
    have hk : k < xs.length := by wr_omega
    have hxk : xs.getD k 0 < lid.length := hlt _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk)
    rw [list_getD_set_eq (by rw [length_setIdsStep]; exact hxk)]
    by_cases hik : i = k
    · subst hik; simp
    · have hne : xs.getD k 0 ≠ xs.getD i 0 := by
        intro hEq
        rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by wr_omega)] at hEq
        exact hik ((List.Nodup.getElem_inj_iff hnd).mp hEq).symm
      simp only [hne, ↓reduceIte]
      exact ih (by wr_omega) (by wr_omega)

theorem setIdsStep_getD_notMem {lid xs : List ℕ} {base r v : ℕ}
    (hlt : ∀ x ∈ xs, x < lid.length) (hr : r ≤ xs.length) (hv : v ∉ xs) :
    (setIdsStep lid xs base r).getD v 0 = lid.getD v 0 := by
  induction r with
  | zero => rfl
  | succ k ih =>
    simp only [setIdsStep]
    have hk : k < xs.length := by wr_omega
    have hmem : xs.getD k 0 ∈ xs := by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    rw [list_getD_set_eq (by rw [length_setIdsStep]; exact hlt _ hmem)]
    have hne : xs.getD k 0 ≠ v := fun h => hv (h ▸ hmem)
    simp only [hne, ↓reduceIte]
    exact ih (by wr_omega)

/-- Assign local vertex IDs `0, …, s - 1` to terminals `N c` and `s, …, s + |V c| - 1` to `V c`. -/
wram_def writeLocalIds (nlist, no0, s, vlist, vo0, cv, lid) {
  for i in 0 .. s {
    mem[lid + mem[nlist + (no0 + i)]] := i
  }
  for j in 0 .. cv {
    mem[lid + mem[vlist + (vo0 + j)]] := s + j
  }
  return 0
}

def writeLocalIdsSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × (ℕ → List ℕ) × ℕ × List ℕ) where
  pre := fun (numC, N, V, c, lid) args => ⨆ (nlist : ℕ) (vlist : ℕ) (lidPtr : ℕ),
    ⌜args = [nlist, start N c, (N c).length, vlist, start V c, (V c).length, lidPtr] ∧
      c < numC ∧ (∀ x ∈ N c, x < lid.length) ∧ (∀ x ∈ V c, x < lid.length) ∧
      (N c).length + (V c).length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list nlist (targets numC N) * Assn.list vlist (targets (numC + 1) V) * Assn.list lidPtr lid
  post := fun (numC, N, V, c, lid) args v => ⨆ (nlist : ℕ) (vlist : ℕ) (lidPtr : ℕ),
    ⌜args = [nlist, start N c, (N c).length, vlist, start V c, (V c).length, lidPtr] ∧ v = 0⌝ *
    Assn.list nlist (targets numC N) * Assn.list vlist (targets (numC + 1) V) *
    Assn.list lidPtr (setIdsStep (setIdsStep lid (N c) 0 (N c).length) (V c) (N c).length (V c).length)

theorem writeLocalIds_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writeLocalIds) :
    Meets w p f ((writeLocalIdsSpec w).withCost fun x _ =>
      45 * ((x.2.1 x.2.2.2.1).length + (x.2.2.1 x.2.2.2.1).length) + 45) := by
  sep_enter ⟨numC, N, V, c, lid⟩ with hc hNlt hVlt hnvFit hw1
  sep_for fun i =>
    ⟨[nlist, start N c, (N c).length, vlist, start V c, (V c).length, lidPtr, i, 0],
      i ≤ (N c).length,
      30 * ((N c).length - i) + 42 * (V c).length + 25,
      [Assn.list nlist (targets numC N), Assn.list vlist (targets (numC + 1) V),
       Assn.list lidPtr (setIdsStep lid (N c) 0 i)]⟩
  · have hlen := length_setIdsStep lid (N c) 0 i
    have hidx_lt : start N c + i < (targets numC N).length := by
      rw [length_targets]
      have h1 := (start_succ N c).symm
      have h2 := start_mono N (show c + 1 ≤ numC by wr_omega); wr_omega
    have htgt := targets_getElem_slice hc hhi
    have hmem : (N c).getD i 0 ∈ N c := by rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
    have hxlt : (targets numC N)[start N c + i]'hidx_lt < lid.length := by
      rw [htgt]; exact hNlt _ hmem
    sep_run
    rw [htgt]; simp [setIdsStep]
  · sep_for (fun j (it : ℕ) =>
      ⟨[nlist, start N c, (N c).length, vlist, start V c, (V c).length, lidPtr, it, j],
        j ≤ (V c).length,
        30 * ((V c).length - j) + 5,
        [Assn.list nlist (targets numC N), Assn.list vlist (targets (numC + 1) V),
         Assn.list lidPtr (setIdsStep (setIdsStep lid (N c) 0 (N c).length) (V c) (N c).length j)]⟩)
      with it
    · have hlen1 := length_setIdsStep lid (N c) 0 (N c).length
      have hlen2 := length_setIdsStep (setIdsStep lid (N c) 0 (N c).length) (V c) (N c).length j
      have hc1 : c < numC + 1 := by wr_omega
      have hidx_lt : start V c + j < (targets (numC + 1) V).length := by
        rw [length_targets]
        have h1 := (start_succ V c).symm
        have h2 := start_mono V (show c + 1 ≤ numC + 1 by wr_omega); wr_omega
      have htgt := targets_getElem_slice hc1 hhi
      have hmem : (V c).getD j 0 ∈ V c := by rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
      have hxlt : (targets (numC + 1) V)[start V c + j]'hidx_lt < lid.length := by
        rw [htgt]; exact hVlt _ hmem
      sep_run
      rw [htgt]; rfl
    · sep_run

/-- Write `(bucketPieceGraph G L N numC c).encode` at `pcPtr` using the populated `localId` array. -/
wram_def emitPieceGraph (e, elist, eo0, ce, lid, nv, pcPtr) {
  mem[pcPtr] := nv
  mem[pcPtr + 1] := ce
  outE := pcPtr + 2
  for t in 0 .. ce {
    j := mem[elist + (eo0 + t)]
    u := mem[e + j + j]
    v := mem[e + j + j + 1]
    mem[outE + t + t] := mem[lid + u]
    mem[outE + t + t + 1] := mem[lid + v]
    j := 0
    u := 0
    v := 0
  }
  return 0
}

def emitPieceGraphSpec (w : ℕ) : Spec (Graph × List ℕ × (ℕ → List ℕ) × ℕ × ℕ × List ℕ) where
  pre := fun (G, L, N, numC, c, lid) args => ⨆ (e : ℕ) (elist : ℕ) (lidPtr : ℕ) (pcPtr : ℕ),
    let V := pieceVerts L G.n numC c
    let E := pieceEdgeIds G L numC c
    ⌜args = [e, elist, start (adjOf (edgePairs G L numC)) c, E.length, lidPtr,
        (N c ++ V).length, pcPtr] ∧
      G.IsValid ∧ c < numC ∧ lid.length = G.n ∧
      (∀ v ∈ N c ++ V, lid.getD v 0 = (N c ++ V).idxOf v) ∧
      (∀ j ∈ E, j < G.m ∧ (G.edges.getD j (0, 0)).1 ∈ N c ++ V ∧ (G.edges.getD j (0, 0)).2 ∈ N c ++ V) ∧
      pcPtr + 2 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.list elist (targets (numC + 1) (adjOf (edgePairs G L numC))) *
    Assn.list lidPtr lid *
    Assn.list pcPtr (List.replicate (2 + (E.length + E.length)) 0)
  post := fun (G, L, N, numC, c, lid) args v => ⨆ (e : ℕ) (elist : ℕ) (lidPtr : ℕ) (pcPtr : ℕ),
    let V := pieceVerts L G.n numC c
    let E := pieceEdgeIds G L numC c
    ⌜args = [e, elist, start (adjOf (edgePairs G L numC)) c, E.length, lidPtr,
        (N c ++ V).length, pcPtr] ∧ v = 0⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.list elist (targets (numC + 1) (adjOf (edgePairs G L numC))) *
    Assn.list lidPtr lid *
    Assn.list pcPtr (bucketPieceGraph G L N numC c).encode

theorem emitPieceGraph_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some emitPieceGraph) :
    Meets w p f ((emitPieceGraphSpec w).withCost fun x _ =>
      80 * (pieceEdgeIds x.1 x.2.1 x.2.2.2.1 x.2.2.2.2.1).length + 40) := by
  sep_enter ⟨G, L, N, numC, c, lid⟩ with hG hc hLlen hlid hEmem hpcFit hw2
  wr_set V := pieceVerts L G.n numC c
  wr_set E := pieceEdgeIds G L numC c
  wr_set verts := N c ++ V
  have hrep2 : Assn.list pcPtr (List.replicate (2 + (E.length + E.length)) 0) =
      (pcPtr ↦ 0) * (pcPtr + 1 ↦ 0) * Assn.list (pcPtr + 2) (List.replicate (E.length + E.length) 0) := by
    rw [show List.replicate (2 + (E.length + E.length)) 0 =
        [0, 0] ++ List.replicate (E.length + E.length) 0 by rw [List.replicate_add]; rfl,
      Assn.list_append]
    simp [Assn.list]
  sep_apply hrep2
  sep_apply (congrArg (Assn.list (pcPtr + 2)) (Wram.padList_nil (E.length + E.length))).symm
  let esPref (k : ℕ) : List (ℕ × ℕ) := (E.take k).map fun j =>
    let ep := G.edges.getD j (0, 0)
    (verts.idxOf ep.1, verts.idxOf ep.2)
  have h0 : esPref 0 = [] := rfl
  sep_apply (congrArg (fun ps => Assn.list (pcPtr + 2) (Wram.padList (E.length + E.length) (edgeCells ps))) h0).symm
  sep_step -- mem[pcPtr] := nv
  sep_step -- mem[pcPtr + 1] := ce
  sep_step -- outE := pcPtr + 2
  sep_for fun t =>
    ⟨[e, elist, start (adjOf (edgePairs G L numC)) c, E.length, lidPtr, verts.length, pcPtr,
      pcPtr + 2, t, 0, 0, 0],
      t ≤ E.length,
      65 * (E.length - t) + 5,
      [Assn.list e (edgeCells G.edges),
       Assn.list elist (targets (numC + 1) (adjOf (edgePairs G L numC))),
       Assn.list lidPtr lid,
       pcPtr ↦ verts.length, pcPtr + 1 ↦ E.length,
       Assn.list (pcPtr + 2) (Wram.padList (E.length + E.length) (edgeCells (esPref t)))]⟩
  · have hc1 : c < numC + 1 := by wr_omega
    have hEt : t < (adjOf (edgePairs G L numC) c).length := hhi
    have hidx_lt : start (adjOf (edgePairs G L numC)) c + t <
        (targets (numC + 1) (adjOf (edgePairs G L numC))).length := by
      rw [length_targets]
      have h1 := (start_succ (adjOf (edgePairs G L numC)) c).symm
      have h2 := start_mono (adjOf (edgePairs G L numC)) (show c + 1 ≤ numC + 1 by wr_omega); wr_omega
    have htgt := targets_getElem_slice (F := adjOf (edgePairs G L numC)) hc1 hEt
    have hj_mem : E.getD t 0 ∈ E := by rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
    obtain ⟨hj_lt, hu_v, hv_v⟩ := hEmem _ hj_mem
    have he_mem : G.edges.getD (E.getD t 0) (0, 0) ∈ G.edges := by
      rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
    have hlt := hG _ he_mem
    have hec_len : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
    have hes_len : (esPref t).length = t := by simp [esPref, Nat.min_eq_left (le_of_lt hhi)]
    have hpad_len : (Wram.padList (E.length + E.length) (edgeCells (esPref t))).length =
        E.length + E.length := Wram.length_padList (by rw [length_edgeCells, hes_len]; wr_omega)
    sep_step -- j
    rw [htgt] at hj; subst hj
    have hj_lt' : (adjOf (edgePairs G L numC) c).getD t 0 < G.m := hj_lt
    have hU : (edgeCells G.edges)[(adjOf (edgePairs G L numC) c).getD t 0 +
        (adjOf (edgePairs G L numC) c).getD t 0]'(by wr_omega) =
        (G.edges.getD (E.getD t 0) (0, 0)).1 := edgeCells_getElem_fst hj_lt _
    have hV : (edgeCells G.edges)[(adjOf (edgePairs G L numC) c).getD t 0 +
        (adjOf (edgePairs G L numC) c).getD t 0 + 1]'(by wr_omega) =
        (G.edges.getD (E.getD t 0) (0, 0)).2 := edgeCells_getElem_snd hj_lt _
    sep_step -- u
    rw [hU] at hu; subst hu
    sep_step -- v
    rw [hV] at hv; subst hv
    have hlid1 : lid[(G.edges.getD (E.getD t 0) (0, 0)).1]'(by wr_omega) =
        verts.idxOf (G.edges.getD (E.getD t 0) (0, 0)).1 := by
      rw [← List.getD_eq_getElem _ 0, hlid _ hu_v]
    have hlid2 : lid[(G.edges.getD (E.getD t 0) (0, 0)).2]'(by wr_omega) =
        verts.idxOf (G.edges.getD (E.getD t 0) (0, 0)).2 := by
      rw [← List.getD_eq_getElem _ 0, hlid _ hv_v]
    sep_step; sep_step; sep_run
    rw [hlid1, hlid2]
    have hset := padList_set_two' (cap := E.length) (es := esPref t) (by wr_omega)
      (verts.idxOf (G.edges.getD (E.getD t 0) (0, 0)).1)
      (verts.idxOf (G.edges.getD (E.getD t 0) (0, 0)).2)
    rw [hes_len] at hset
    rw [hset]
    have hsucc : esPref (t + 1) = esPref t ++
        [(verts.idxOf (G.edges.getD (E.getD t 0) (0, 0)).1,
          verts.idxOf (G.edges.getD (E.getD t 0) (0, 0)).2)] := by
      simp only [esPref, List.take_succ_eq_append_getElem hhi, List.map_append, List.map_cons,
        List.map_nil, List.getD_eq_getElem _ _ hhi]
    rw [← hsucc]
  · sep_run
    have hfull : esPref E.length = (bucketPieceGraph G L N numC c).edges := by
      simp [esPref, bucketPieceGraph, E, V, verts]
    rw [hfull, padList_eq_self (by rw [length_edgeCells]; simp [bucketPieceGraph, E])]
    have henc : (bucketPieceGraph G L N numC c).encode =
        [(bucketPieceGraph G L N numC c).n, (bucketPieceGraph G L N numC c).m] ++
          edgeCells (bucketPieceGraph G L N numC c).edges := by
      simp [Graph.encode, Graph.m, encPairs, edgeCells]
    have hnm : (bucketPieceGraph G L N numC c).n = verts.length ∧
        (bucketPieceGraph G L N numC c).m = E.length := ⟨rfl, by simp [bucketPieceGraph, Graph.m, E]⟩
    rw [henc, hnm.1, hnm.2, Assn.list_append]
    have h01 : Assn.list pcPtr [verts.length, E.length] =
        (pcPtr ↦ verts.length) * (pcPtr + 1 ↦ E.length) := by simp [Assn.list]
    rw [h01]
    simp only [List.length_cons, List.length_nil]
    sep_entail

/-! ## 4. `isDupProt` and `buildProtectedX` -/

/-- Return `1` iff `prot[i]` already appears at some index `j < i`, else `0`. -/
wram_def isDupProt (protPtr, i) {
  val := mem[protPtr + i]
  found := 0
  for j in 0 .. i {
    if mem[protPtr + j] == val {
      found := 1
    }
  }
  return found
}

def isDupProtSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (prot, i) args => ⨆ protPtr : ℕ,
    ⌜args = [protPtr, i] ∧ i < prot.length ∧ 1 < 2 ^ w⌝ * Assn.list protPtr prot
  post := fun (prot, i) args v => ⨆ protPtr : ℕ,
    ⌜args = [protPtr, i] ∧
      v = (if ∀ j < i, prot.getD j 0 ≠ prot.getD i 0 then 0 else 1)⌝ *
    Assn.list protPtr prot

theorem isDupProt_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some isDupProt) :
    Meets w p f ((isDupProtSpec w).withCost fun x _ => 35 * x.2 + 25) := by
  sep_enter ⟨prot, i⟩ with hi hw1
  have hval_eq : prot[i]'hi = prot.getD i 0 := (List.getD_eq_getElem prot 0 hi).symm
  sep_step -- val := mem[protPtr + i]
  sep_step -- found := 0
  sep_for fun j =>
    ⟨[protPtr, i, prot[i]'hi, if ∀ t < j, prot.getD t 0 ≠ prot.getD i 0 then 0 else 1, j],
      j ≤ i, 25 * (i - j) + 5, [Assn.list protPtr prot]⟩
  · have hgetj : prot[j]'(by wr_omega) = prot.getD j 0 := (List.getD_eq_getElem prot 0 (by wr_omega)).symm
    sep_step -- if mem[protPtr + j] == val
    · sep_run
      have hnot : ¬ ∀ t < j + 1, prot.getD t 0 ≠ prot.getD i 0 :=
        fun h => h j (by wr_omega) (by rw [← hgetj, ← hval_eq]; exact hcond)
      simp only [hnot, ↓reduceIte]
    · sep_run
      have hne : prot.getD j 0 ≠ prot.getD i 0 := by rw [← hgetj, ← hval_eq]; exact hcond
      have hiff : (∀ t < j + 1, prot.getD t 0 ≠ prot.getD i 0) ↔
          (∀ t < j, prot.getD t 0 ≠ prot.getD i 0) :=
        ⟨fun h t ht => h t (by wr_omega), fun h t ht => by
          by_cases htj : t < j
          · exact h t htj
          · have : t = j := by wr_omega
            subst this; exact hne⟩
      simp only [hiff]
  · sep_run

/-- Build `protectedX s P` at `xPtr` (padded to `2 * s` words) using `s`-word scratch `protPtr`.
Returns `(protectedX s P).length`. -/
wram_def buildProtectedX (dupP : ℕ) (pcPtr, s, xPtr, protPtr) {
  for i in 0 .. s {
    mem[xPtr + i] := i
  }
  ce := mem[pcPtr + 1]
  pe := pcPtr + 2
  for t in 0 .. ce {
    a := mem[pe + t + t]
    b := mem[pe + t + t + 1]
    if a < s {
      if b < s {
        d := 0
      } else {
        mem[protPtr + a] := b
      }
    } else {
      if b < s {
        mem[protPtr + b] := a
      }
    }
    a := 0
    b := 0
    d := 0
  }
  xLen := s
  for i in 0 .. s {
    dup := dupP(protPtr, i)
    if dup == 0 {
      mem[xPtr + xLen] := mem[protPtr + i]
      xLen := xLen + 1
    }
    dup := 0
  }
  return xLen
}

def buildProtectedXSpec (w : ℕ) : Spec (Graph × ℕ) where
  pre := fun (P, s) args => ⨆ (pcPtr : ℕ) (xPtr : ℕ) (protPtr : ℕ),
    ⌜args = [pcPtr, s, xPtr, protPtr] ∧ P.IsValid ∧ pcPtr + 2 < 2 ^ w ∧ s + s < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list pcPtr P.encode *
    Assn.list xPtr (List.replicate (s + s) 0) *
    Assn.list protPtr (List.replicate s 0)
  post := fun (P, s) args v => ⨆ (pcPtr : ℕ) (xPtr : ℕ) (protPtr : ℕ),
    ⌜args = [pcPtr, s, xPtr, protPtr] ∧ v = (protectedX s P).length⌝ *
    Assn.list pcPtr P.encode *
    Assn.list xPtr (Wram.padList (s + s) (protectedX s P)) *
    Assn.list protPtr (protScan s P.edges)

theorem buildProtectedX_meets {w : ℕ} {p : Program} {f dupP : ℕ}
    (hp : p.procs[f]? = some (buildProtectedX dupP))
    (hdup : Meets w p dupP ((isDupProtSpec w).withCost fun x _ => 35 * x.2 + 25)) :
    Meets w p f ((buildProtectedXSpec w).withCost fun x _ =>
      105 * x.1.m + 40 * x.2 * x.2 + 125 * x.2 + 90) := by
  sep_enter ⟨P, s⟩ with hP hpcFit hsFit hw2
  sep_apply Wram.list_encode_eq pcPtr P
  sep_apply (congrArg (Assn.list xPtr) (Wram.padList_nil (s + s))).symm
  have h0_rng : List.range 0 = [] := rfl
  sep_apply (congrArg (fun l => Assn.list xPtr (Wram.padList (s + s) l)) h0_rng).symm
  -- Loop 1: write `0, …, s - 1` into `xPtr`.
  sep_for fun i =>
    ⟨[pcPtr, s, xPtr, protPtr, i, 0, 0, 0, 0, 0, 0, 0, 0],
      i ≤ s,
      25 * (s - i) + 100 * P.m + 40 * s * s + 90 * s + 65,
      [pcPtr ↦ P.n, pcPtr + 1 ↦ P.m, Assn.list (pcPtr + 1 + 1) (edgeCells P.edges),
       Assn.list xPtr (Wram.padList (s + s) (List.range i)),
       Assn.list protPtr (List.replicate s 0)]⟩
  · have hpad : (Wram.padList (s + s) (List.range i)).length = s + s :=
      Wram.length_padList (by simp; wr_omega)
    sep_run
    have hset := Wram.padList_set_append (cap := s + s) (xs := List.range i) (by simp; wr_omega) i
    simp only [List.length_range] at hset
    rw [hset, ← List.range_succ]
  · -- Loop 2: scan `P.edges` to fill `protPtr` with `protScan s P.edges`.
    sep_step -- ce := mem[pcPtr + 1]
    sep_step -- pe := pcPtr + 2
    have hprot0 : List.replicate s 0 = protScan s (P.edges.take 0) := rfl
    sep_apply (congrArg (Assn.list protPtr) hprot0)
    sep_for (fun t (it : ℕ) =>
      ⟨[pcPtr, s, xPtr, protPtr, it, P.m, pcPtr + 2, t, 0, 0, 0, 0, 0],
        t ≤ P.m,
        85 * (P.m - t) + 40 * s * s + 80 * s + 40,
        [pcPtr ↦ P.n, pcPtr + 1 ↦ P.m, Assn.list (pcPtr + 1 + 1) (edgeCells P.edges),
         Assn.list xPtr (Wram.padList (s + s) (List.range s)),
         Assn.list protPtr (protScan s (P.edges.take t))]⟩)
      with it
    · have hec_len : (edgeCells P.edges).length = P.m + P.m := length_edgeCells P.edges
      have hprot_len : (protScan s (P.edges.take t)).length = s := length_protScan s _
      have hU : (edgeCells P.edges)[t + t]'(by wr_omega) = (P.edges.getD t (0, 0)).1 :=
        edgeCells_getElem_fst hhi _
      have hV : (edgeCells P.edges)[t + t + 1]'(by wr_omega) = (P.edges.getD t (0, 0)).2 :=
        edgeCells_getElem_snd hhi _
      have hstep := protScan_take_succ s P.edges hhi
      dsimp only at hstep
      sep_step -- a
      rw [hU] at ha; subst ha
      sep_step -- b
      rw [hV] at hb; subst hb
      sep_step -- if a < s
      · sep_step -- if b < s
        · sep_step; sep_run
          rw [hstep]
          have hc1 : ¬ ((P.edges.getD t (0, 0)).1 < s ∧ s ≤ (P.edges.getD t (0, 0)).2) := by wr_omega
          have hc2 : ¬ ((P.edges.getD t (0, 0)).2 < s ∧ s ≤ (P.edges.getD t (0, 0)).1) := by wr_omega
          simp only [hc1, hc2, ↓reduceIte]
        · sep_step; sep_run
          rw [hstep]
          have hc1 : (P.edges.getD t (0, 0)).1 < s ∧ s ≤ (P.edges.getD t (0, 0)).2 := by wr_omega
          have hc2 : ¬ ((P.edges.getD t (0, 0)).2 < s ∧ s ≤ (P.edges.getD t (0, 0)).1) := by wr_omega
          simp only [hc1.1, hc1.2, and_self, hc2, ↓reduceIte]
      · sep_step -- if b < s
        · sep_step; sep_run
          rw [hstep]
          have hc1 : ¬ ((P.edges.getD t (0, 0)).1 < s ∧ s ≤ (P.edges.getD t (0, 0)).2) := by wr_omega
          have hc2 : (P.edges.getD t (0, 0)).2 < s ∧ s ≤ (P.edges.getD t (0, 0)).1 := by wr_omega
          simp only [hc1, hc2.1, hc2.2, and_self, ↓reduceIte]
        · sep_run
          rw [hstep]
          have hc1 : ¬ ((P.edges.getD t (0, 0)).1 < s ∧ s ≤ (P.edges.getD t (0, 0)).2) := by wr_omega
          have hc2 : ¬ ((P.edges.getD t (0, 0)).2 < s ∧ s ≤ (P.edges.getD t (0, 0)).1) := by wr_omega
          simp only [hc1, hc2, ↓reduceIte]
    · -- Loop 3: deduplicate `prot[0..s-1]` onto `xPtr[s..]`.
      rw [show P.edges.take P.m = P.edges from List.take_length]
      sep_step -- xLen := s
      have hdp0 : List.range s = List.range s ++ dedupProt (protScan s P.edges) 0 := by
        simp [dedupProt_zero]
      sep_apply (congrArg (fun l => Assn.list xPtr (Wram.padList (s + s) l)) hdp0)
      sep_for (fun i (tt2 : ℕ) =>
        ⟨[pcPtr, s, xPtr, protPtr, i, P.m, pcPtr + 2, tt2, 0, 0, 0,
          s + (dedupProt (protScan s P.edges) i).length, 0],
          i ≤ s,
          (40 * s + 65) * (s - i) + 10,
          [pcPtr ↦ P.n, pcPtr + 1 ↦ P.m, Assn.list (pcPtr + 1 + 1) (edgeCells P.edges),
           Assn.list xPtr (Wram.padList (s + s) (List.range s ++ dedupProt (protScan s P.edges) i)),
           Assn.list protPtr (protScan s P.edges)]⟩)
        with tt2
      · have hprot_len : (protScan s P.edges).length = s := length_protScan s P.edges
        have hdp_le : (dedupProt (protScan s P.edges) i).length ≤ i := dedupProt_length_le _ i
        have hcur_len : (List.range s ++ dedupProt (protScan s P.edges) i).length =
            s + (dedupProt (protScan s P.edges) i).length := by simp
        have hcur_lt : (List.range s ++ dedupProt (protScan s P.edges) i).length < s + s := by wr_omega
        have hpad_len : (Wram.padList (s + s) (List.range s ++ dedupProt (protScan s P.edges) i)).length =
            s + s := Wram.length_padList (le_of_lt hcur_lt)
        sep_step -- dup := dupP(protPtr, i)
        have hdup_eq : dup = (if ∀ j < i, (protScan s P.edges).getD j 0 ≠ (protScan s P.edges).getD i 0 then 0 else 1) := by
          assumption
        subst hdup_eq
        sep_step -- if dup == 0
        · have hfresh : ∀ j < i, (protScan s P.edges).getD j 0 ≠ (protScan s P.edges).getD i 0 := by
            split_ifs at hcond with hf
            exact hf
          have hdp_succ : dedupProt (protScan s P.edges) (i + 1) =
              dedupProt (protScan s P.edges) i ++ [(protScan s P.edges).getD i 0] := by
            rw [dedupProt_succ]; split_ifs; rfl
          sep_step -- mem[xPtr + xLen] := mem[protPtr + i]
          sep_step -- xLen := xLen + 1
          sep_run
          · have hset := Wram.padList_set_append (cap := s + s)
              (xs := List.range s ++ dedupProt (protScan s P.edges) i) hcur_lt
              ((protScan s P.edges).getD i 0)
            rw [hcur_len] at hset
            rw [← List.getD_eq_getElem _ 0 (by wr_omega), hset, List.append_assoc, ← hdp_succ]
          · rw [hdp_succ, List.length_append, List.length_singleton]; wr_omega
        · have hnotfresh : ¬ ∀ j < i, (protScan s P.edges).getD j 0 ≠ (protScan s P.edges).getD i 0 := by
            split_ifs at hcond with hf
            · wr_omega
            · exact hf
          have hdp_succ : dedupProt (protScan s P.edges) (i + 1) =
              dedupProt (protScan s P.edges) i := by
            rw [dedupProt_succ]; split_ifs; rfl
          sep_run
          rw [hdp_succ]
      · sep_apply (Wram.list_encode_eq pcPtr P).symm
        sep_run
        simp [protectedX]

/-! ## 5. `markPortReach` -/

/-- Stepwise pure model of loop 1 of `markPortReach`. -/
def compHitStep (LH : List ℕ) (n : ℕ) : ℕ → List ℕ
  | 0 => List.replicate n 0
  | r + 1 => (compHitStep LH n r).set (LH.getD r 0) 1

theorem length_compHitStep (LH : List ℕ) (n r : ℕ) : (compHitStep LH n r).length = n := by
  induction r with
  | zero => simp [compHitStep]
  | succ k ih => simp [compHitStep, ih]

theorem compHitStep_eq_portReachCompHit {LH : List ℕ} {n s : ℕ}
    (hLlt : ∀ u < n, LH.getD u 0 < n) (hsn : s ≤ n) :
    compHitStep LH n s = portReachCompHit LH n s := by
  have haux : ∀ r ≤ n, compHitStep LH n r = portReachCompHit LH n r := by
    intro r hr
    induction r with
    | zero =>
      refine List.ext_getElem (by simp [compHitStep, portReachCompHit]) fun c hc _ => ?_
      simp [compHitStep, portReachCompHit]
    | succ k ih =>
      have hk : k < n := by wr_omega
      have hLk : LH.getD k 0 < n := hLlt k hk
      refine List.ext_getElem (by simp [length_compHitStep, portReachCompHit]) fun c hc _ => ?_
      simp only [length_compHitStep] at hc
      simp only [compHitStep, List.getElem_set]
      have hci : (compHitStep LH n k)[c]'(by rw [length_compHitStep]; exact hc) =
          (portReachCompHit LH n k)[c]'(by simp [portReachCompHit, hc]) := by
        simp only [ih (by wr_omega)]
      rw [hci]
      simp only [portReachCompHit, List.getElem_map, List.getElem_range]
      by_cases hEq : LH.getD k 0 = c
      · subst hEq
        have hex : ∃ p < k + 1, LH.getD p 0 = LH.getD k 0 := ⟨k, by wr_omega, rfl⟩
        simp only [hex, ↓reduceIte]
      · have hiff : (∃ p < k, LH.getD p 0 = c) ↔ (∃ p < k + 1, LH.getD p 0 = c) :=
          ⟨fun ⟨p, hp, h⟩ => ⟨p, by wr_omega, h⟩, fun ⟨p, hp, h⟩ => by
            by_cases hpk : p < k
            · exact ⟨p, hpk, h⟩
            · have : p = k := by wr_omega
              subst this; exact absurd h hEq⟩
        simp only [hEq, ↓reduceIte, hiff]
  exact haux s hsn

/-- Given component labels `LH` of length `n` (values `< n`), mark every vertex in the component
of some terminal `i < s` in `vis[0..n-1]`. -/
wram_def markPortReach (lh, n, s, compHit, vis) {
  for i in 0 .. s {
    mem[compHit + mem[lh + i]] := 1
  }
  for v in 0 .. n {
    mem[vis + v] := mem[compHit + mem[lh + v]]
  }
  return 0
}

def markPortReachSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (LH, s) args => ⨆ (lh : ℕ) (compHit : ℕ) (vis : ℕ),
    ⌜args = [lh, LH.length, s, compHit, vis] ∧ s ≤ LH.length ∧
      (∀ u < LH.length, LH.getD u 0 < LH.length) ∧ 1 < 2 ^ w⌝ *
    Assn.list lh LH * Assn.list compHit (List.replicate LH.length 0) *
    Assn.list vis (List.replicate LH.length 0)
  post := fun (LH, s) args v => ⨆ (lh : ℕ) (compHit : ℕ) (vis : ℕ),
    ⌜args = [lh, LH.length, s, compHit, vis] ∧ v = 0⌝ *
    Assn.list lh LH * Assn.list compHit (portReachCompHit LH LH.length s) *
    Assn.list vis (portReachMarks LH LH.length s)

theorem markPortReach_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some markPortReach) :
    Meets w p f ((markPortReachSpec w).withCost fun x _ => 45 * x.2 + 55 * x.1.length + 50) := by
  sep_enter ⟨LH, s⟩ with hsn hLlt hw1
  sep_for fun i =>
    ⟨[lh, LH.length, s, compHit, vis, i, 0], i ≤ s,
      30 * (s - i) + 50 * LH.length + 30,
      [Assn.list lh LH, Assn.list compHit (compHitStep LH LH.length i),
       Assn.list vis (List.replicate LH.length 0)]⟩
  · have hlen := length_compHitStep LH LH.length i
    have hLi : LH[i]'(by wr_omega) < LH.length := by
      rw [← List.getD_eq_getElem _ 0]; exact hLlt i (by wr_omega)
    sep_run
    rw [← List.getD_eq_getElem _ 0]; rfl
  · rw [compHitStep_eq_portReachCompHit hLlt hsn]
    sep_apply (congrArg (Assn.list vis) (Wram.padList_nil LH.length)).symm
    let prPref (k : ℕ) : List ℕ :=
      (List.range k).map fun v => (portReachCompHit LH LH.length s).getD (LH.getD v 0) 0
    have h0 : prPref 0 = [] := rfl
    sep_apply (congrArg (fun l => Assn.list vis (Wram.padList LH.length l)) h0).symm
    sep_for (fun v (it : ℕ) =>
      ⟨[lh, LH.length, s, compHit, vis, it, v], v ≤ LH.length,
        35 * (LH.length - v) + 5,
        [Assn.list lh LH, Assn.list compHit (portReachCompHit LH LH.length s),
         Assn.list vis (Wram.padList LH.length (prPref v))]⟩)
      with it
    · have hchLen : (portReachCompHit LH LH.length s).length = LH.length := by simp [portReachCompHit]
      have hprLen : (prPref v).length = v := by simp [prPref]
      have hpadLen : (Wram.padList LH.length (prPref v)).length = LH.length :=
        Wram.length_padList (by wr_omega)
      have hLv : LH[v]'hhi < LH.length := by rw [← List.getD_eq_getElem _ 0]; exact hLlt v hhi
      sep_run
      have hset := Wram.padList_set_append (cap := LH.length) (xs := prPref v) (by rw [hprLen]; wr_omega)
        ((portReachCompHit LH LH.length s).getD (LH.getD v 0) 0)
      rw [hprLen] at hset
      have hget : (portReachCompHit LH LH.length s)[LH[v]'hhi]'(by wr_omega) =
          (portReachCompHit LH LH.length s).getD (LH.getD v 0) 0 := by
        rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0 hhi]
      rw [hget, hset]
      have hsucc : prPref (v + 1) =
          prPref v ++ [(portReachCompHit LH LH.length s).getD (LH.getD v 0) 0] := by
        simp [prPref, List.range_succ]
      rw [← hsucc]
    · sep_run
      exact padList_eq_self (by simp [prPref])

/-! ## 6. `emitSmallCliqueRow` and `emitSmallClique` -/

/-- Pure row edges for `emitSmallCliqueRow`: pairs `(embR[N[c][i]], embR[N[c][i+1+t]])` for `t < r`. -/
def smallCliqueRowEdges (N : ℕ → List ℕ) (embR : ℕ → ℕ) (c i r : ℕ) : List (ℕ × ℕ) :=
  (List.range r).map fun t => (embR ((N c).getD i 0), embR ((N c).getD (i + 1 + t) 0))

/-- Prefix of `mapRepEdges N embR c base (portCliqueGraph (N c).length)` for rows `0, …, r - 1`. -/
def smallCliquePrefix (N : ℕ → List ℕ) (embR : ℕ → ℕ) (c r : ℕ) : List (ℕ × ℕ) :=
  (List.range r).flatMap fun i => smallCliqueRowEdges N embR c i ((N c).length - (i + 1))

theorem smallCliquePrefix_full (N : ℕ → List ℕ) (embR : ℕ → ℕ) (c base : ℕ) :
    smallCliquePrefix N embR c (N c).length =
      mapRepEdges N embR c base (portCliqueGraph (N c).length) := by
  unfold smallCliquePrefix smallCliqueRowEdges mapRepEdges portCliqueGraph cliqueEdges
  rw [List.map_flatMap]
  refine List.flatMap_congr fun i hi => ?_
  have hi' : i < (N c).length := List.mem_range.mp hi
  have hdrop : (List.range (N c).length).drop (i + 1) =
      (List.range ((N c).length - (i + 1))).map (fun t => i + 1 + t) := by
    refine List.ext_getElem (by simp) fun t ht _ => ?_
    simp [List.getElem_drop, List.getElem_range]
  rw [hdrop, List.map_map, List.map_map]
  refine List.map_congr_left fun t ht => ?_
  have ht' : t < (N c).length - (i + 1) := List.mem_range.mp ht
  simp only [Function.comp_def, Nat.zero_add, mapRepVert]
  have h1 : i < (N c).length := hi'
  have h2 : i + 1 + t < (N c).length := by wr_omega
  simp only [h1, h2, ↓reduceIte]

/-- Emit one row `(embR[N[c][i]], embR[N[c][j]])` for `j = i + 1, …, s - 1`. Returns updated `curM`. -/
wram_def emitSmallCliqueRow (nlist, no0, s, embR, outE, curM, i) {
  u := mem[embR + mem[nlist + (no0 + i)]]
  rem := s - (i + 1)
  for t in 0 .. rem {
    j := i + 1 + t
    v := mem[embR + mem[nlist + (no0 + j)]]
    mem[outE + curM + curM] := u
    mem[outE + curM + curM + 1] := v
    curM := curM + 1
    j := 0
    v := 0
  }
  return curM
}

def emitSmallCliqueRowSpec (w : ℕ) :
    Spec (ℕ × (ℕ → List ℕ) × List ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) where
  pre := fun (numC, N, embRList, c, i, es, cap) args => ⨆ (nlist : ℕ) (embR : ℕ) (outE : ℕ),
    ⌜args = [nlist, start N c, (N c).length, embR, outE, es.length, i] ∧
      c < numC ∧ i < (N c).length ∧ (∀ x ∈ N c, x < embRList.length) ∧
      es.length + ((N c).length - (i + 1)) ≤ cap ∧ cap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list nlist (targets numC N) * Assn.list embR embRList *
    Assn.list outE (Wram.padList (cap + cap) (edgeCells es))
  post := fun (numC, N, embRList, c, i, es, cap) args ret => ⨆ (nlist : ℕ) (embR : ℕ) (outE : ℕ),
    let row := smallCliqueRowEdges N (fun x => embRList.getD x 0) c i ((N c).length - (i + 1))
    ⌜args = [nlist, start N c, (N c).length, embR, outE, es.length, i] ∧
      ret = (es ++ row).length⌝ *
    Assn.list nlist (targets numC N) * Assn.list embR embRList *
    Assn.list outE (Wram.padList (cap + cap) (edgeCells (es ++ row)))

theorem emitSmallCliqueRow_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some emitSmallCliqueRow) :
    Meets w p f ((emitSmallCliqueRowSpec w).withCost fun x _ =>
      75 * ((x.2.1 x.2.2.2.1).length - (x.2.2.2.2.1 + 1)) + 35) := by
  sep_enter ⟨numC, N, embRList, c, i, es, cap⟩ with hc hi hNlt hcap hcapFit hw1
  have hidx_i : start N c + i < (targets numC N).length := by
    rw [length_targets]; have h1 := (start_succ N c).symm
    have h2 := start_mono N (show c + 1 ≤ numC by wr_omega); wr_omega
  have htgt_i := targets_getElem_slice hc hi
  have hmem_i : (N c).getD i 0 ∈ N c := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hlt_i : (targets numC N)[start N c + i]'hidx_i < embRList.length := by
    rw [htgt_i]; exact hNlt _ hmem_i
  sep_step -- u
  have hu_eq : embRList[(targets numC N)[start N c + i]'hidx_i]'hlt_i =
      embRList.getD ((N c).getD i 0) 0 := by
    rw [← List.getD_eq_getElem _ 0 hlt_i, htgt_i]
  rw [hu_eq] at hu; subst hu
  sep_step -- rem := s - (i + 1)
  have hrem_eq : rem = (N c).length - (i + 1) := by assumption
  subst hrem_eq
  have h0 : es = es ++ smallCliqueRowEdges N (fun x => embRList.getD x 0) c i 0 := by
    simp [smallCliqueRowEdges]
  sep_apply (congrArg (fun ps => Assn.list outE (Wram.padList (cap + cap) (edgeCells ps))) h0)
  have hlen0 : es.length = (es ++ smallCliqueRowEdges N (fun x => embRList.getD x 0) c i 0).length := by
    simp [smallCliqueRowEdges]
  rw [hlen0]
  sep_for fun t =>
    ⟨[nlist, start N c, (N c).length, embR, outE,
      (es ++ smallCliqueRowEdges N (fun x => embRList.getD x 0) c i t).length, i,
      embRList.getD ((N c).getD i 0) 0, (N c).length - (i + 1), t, 0, 0],
      t ≤ (N c).length - (i + 1),
      65 * ((N c).length - (i + 1) - t) + 5,
      [Assn.list nlist (targets numC N), Assn.list embR embRList,
       Assn.list outE (Wram.padList (cap + cap)
         (edgeCells (es ++ smallCliqueRowEdges N (fun x => embRList.getD x 0) c i t)))]⟩
  · have hrow_len : (smallCliqueRowEdges N (fun x => embRList.getD x 0) c i t).length = t := by
      simp [smallCliqueRowEdges]
    have hcur_lt : (es ++ smallCliqueRowEdges N (fun x => embRList.getD x 0) c i t).length < cap := by
      rw [List.length_append, hrow_len]; wr_omega
    have hpad_len : (Wram.padList (cap + cap)
        (edgeCells (es ++ smallCliqueRowEdges N (fun x => embRList.getD x 0) c i t))).length = cap + cap :=
      Wram.length_padList (by rw [length_edgeCells]; wr_omega)
    have hj_lt : i + 1 + t < (N c).length := by wr_omega
    have hidx_j : start N c + (i + 1 + t) < (targets numC N).length := by
      rw [length_targets]; have h1 := (start_succ N c).symm
      have h2 := start_mono N (show c + 1 ≤ numC by wr_omega); wr_omega
    have htgt_j := targets_getElem_slice hc hj_lt
    have hmem_j : (N c).getD (i + 1 + t) 0 ∈ N c := by
      rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
    have hlt_j : (targets numC N)[start N c + (i + 1 + t)]'hidx_j < embRList.length := by
      rw [htgt_j]; exact hNlt _ hmem_j
    sep_step -- j := i + 1 + t
    subst hj
    sep_step -- v
    have hv_eq : embRList[(targets numC N)[start N c + (i + 1 + t)]'hidx_j]'hlt_j =
        embRList.getD ((N c).getD (i + 1 + t) 0) 0 := by
      rw [← List.getD_eq_getElem _ 0 hlt_j, htgt_j]
    rw [hv_eq] at hv; subst hv
    sep_step; sep_step; sep_step; sep_run
    · have hset := padList_set_two' hcur_lt
        (embRList.getD ((N c).getD i 0) 0) (embRList.getD ((N c).getD (i + 1 + t) 0) 0)
      rw [hset, List.append_assoc]
      have hsucc : smallCliqueRowEdges N (fun x => embRList.getD x 0) c i (t + 1) =
          smallCliqueRowEdges N (fun x => embRList.getD x 0) c i t ++
            [(embRList.getD ((N c).getD i 0) 0, embRList.getD ((N c).getD (i + 1 + t) 0) 0)] := by
        simp [smallCliqueRowEdges, List.range_succ]
      rw [← hsucc]
    · have hcurM_eq : curM = (es ++ smallCliqueRowEdges N (fun x => embRList.getD x 0) c i t).length + 1 := by
        assumption
      rw [hcurM_eq]
      simp [smallCliqueRowEdges, List.range_succ]; wr_omega
  · sep_run

/-- Emit all terminal-clique edges for component `c` into `outE` at `curM`. Returns updated `curM`.
-/
wram_def emitSmallClique (rowP : ℕ) (nlist, no0, s, embR, outE, curM) {
  for i in 0 .. s {
    curM := rowP(nlist, no0, s, embR, outE, curM, i)
  }
  return curM
}

def emitSmallCliqueSpec (w : ℕ) :
    Spec (ℕ × (ℕ → List ℕ) × List ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ) where
  pre := fun (numC, N, embRList, c, es, cap, _base) args => ⨆ (nlist : ℕ) (embR : ℕ) (outE : ℕ),
    ⌜args = [nlist, start N c, (N c).length, embR, outE, es.length] ∧
      c < numC ∧ (∀ x ∈ N c, x < embRList.length) ∧
      es.length + (N c).length * (N c).length ≤ cap ∧ cap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list nlist (targets numC N) * Assn.list embR embRList *
    Assn.list outE (Wram.padList (cap + cap) (edgeCells es))
  post := fun (numC, N, embRList, c, es, cap, base) args ret => ⨆ (nlist : ℕ) (embR : ℕ) (outE : ℕ),
    let clq := mapRepEdges N (fun x => embRList.getD x 0) c base (portCliqueGraph (N c).length)
    ⌜args = [nlist, start N c, (N c).length, embR, outE, es.length] ∧
      ret = (es ++ clq).length⌝ *
    Assn.list nlist (targets numC N) * Assn.list embR embRList *
    Assn.list outE (Wram.padList (cap + cap) (edgeCells (es ++ clq)))

theorem emitSmallClique_meets {w : ℕ} {p : Program} {f rowP : ℕ}
    (hp : p.procs[f]? = some (emitSmallClique rowP))
    (hrow : Meets w p rowP ((emitSmallCliqueRowSpec w).withCost fun x _ =>
      75 * ((x.2.1 x.2.2.2.1).length - (x.2.2.2.2.1 + 1)) + 35)) :
    Meets w p f ((emitSmallCliqueSpec w).withCost fun x _ =>
      75 * (x.2.1 x.2.2.2.1).length * (x.2.1 x.2.2.2.1).length + 65 * (x.2.1 x.2.2.2.1).length + 35) := by
  sep_enter ⟨numC, N, embRList, c, es, cap, base⟩ with hc hNlt hcap hcapFit hw1
  wr_set s := (N c).length
  have h0 : es = es ++ smallCliquePrefix N (fun x => embRList.getD x 0) c 0 := by
    simp [smallCliquePrefix]
  sep_apply (congrArg (fun ps => Assn.list outE (Wram.padList (cap + cap) (edgeCells ps))) h0)
  have hlen0 : es.length = (es ++ smallCliquePrefix N (fun x => embRList.getD x 0) c 0).length := by
    simp [smallCliquePrefix]
  rw [hlen0]
  sep_for fun i =>
    ⟨[nlist, start N c, s, embR, outE,
      (es ++ smallCliquePrefix N (fun x => embRList.getD x 0) c i).length, i],
      i ≤ s,
      (75 * s + 50) * (s - i) + 5,
      [Assn.list nlist (targets numC N), Assn.list embR embRList,
       Assn.list outE (Wram.padList (cap + cap)
         (edgeCells (es ++ smallCliquePrefix N (fun x => embRList.getD x 0) c i)))]⟩
  · have hpref_le : (smallCliquePrefix N (fun x => embRList.getD x 0) c i).length ≤ i * s := by
      have haux : ∀ r, (smallCliquePrefix N (fun x => embRList.getD x 0) c r).length ≤ r * s := by
        intro r
        induction r with
        | zero => simp [smallCliquePrefix]
        | succ k ih =>
          simp only [smallCliquePrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, List.length_append] at ih ⊢
          have hrl : (smallCliqueRowEdges N (fun x => embRList.getD x 0) c k (s - (k + 1))).length =
              s - (k + 1) := by simp [smallCliqueRowEdges]
          rw [hrl, Nat.succ_mul]; wr_omega
      exact haux i
    have hcap_i : (es ++ smallCliquePrefix N (fun x => embRList.getD x 0) c i).length + (s - (i + 1)) ≤ cap := by
      rw [List.length_append]
      have hmul : (i + 1) * s ≤ s * s := Nat.mul_le_mul_right s hhi
      rw [Nat.add_mul, one_mul] at hmul
      wr_omega
    have hsucc : smallCliquePrefix N (fun x => embRList.getD x 0) c (i + 1) =
        smallCliquePrefix N (fun x => embRList.getD x 0) c i ++
          smallCliqueRowEdges N (fun x => embRList.getD x 0) c i ((N c).length - (i + 1)) := by
      simp [smallCliquePrefix, List.range_succ, List.flatMap_append]
    have hcat : es ++ smallCliquePrefix N (fun x => embRList.getD x 0) c i ++
        smallCliqueRowEdges N (fun x => embRList.getD x 0) c i ((N c).length - (i + 1)) =
        es ++ smallCliquePrefix N (fun x => embRList.getD x 0) c (i + 1) := by
      rw [List.append_assoc, ← hsucc]
    sep_step -- curM := rowP(...)
    · rw [hcat]
    · rw [h, hcat]
  · have hfull := smallCliquePrefix_full N (fun x => embRList.getD x 0) c base
    sep_run
    · rw [hfull]
    · rw [hfull]

/-! ## 7. `emitReplacement` -/

/-- Emit all edges of a replacement graph `H` (at `hPtr`) into `outE` at `curM`, mapping terminals
`a < s` to `embR[N[c][a]]` and private vertices `a ≥ s` to `curN + (a - s)`. Returns `curM + H.m`. -/
wram_def emitReplacement (hPtr, s, nlist, no0, embR, outE, curN, curM) {
  hm := mem[hPtr + 1]
  he := hPtr + 2
  for t in 0 .. hm {
    a := mem[he + t + t]
    b := mem[he + t + t + 1]
    if a < s {
      ua := mem[embR + mem[nlist + (no0 + a)]]
    } else {
      ua := curN + (a - s)
    }
    if b < s {
      ub := mem[embR + mem[nlist + (no0 + b)]]
    } else {
      ub := curN + (b - s)
    }
    mem[outE + curM + curM] := ua
    mem[outE + curM + curM + 1] := ub
    curM := curM + 1
    a := 0
    b := 0
    ua := 0
    ub := 0
  }
  return curM
}

def emitReplacementSpec (w : ℕ) :
    Spec (Graph × ℕ × (ℕ → List ℕ) × List ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ) where
  pre := fun (H, numC, N, embRList, c, es, cap, curN) args =>
    ⨆ (hPtr : ℕ) (nlist : ℕ) (embR : ℕ) (outE : ℕ),
    ⌜args = [hPtr, (N c).length, nlist, start N c, embR, outE, curN, es.length] ∧
      H.IsValid ∧ c < numC ∧ (∀ x ∈ N c, x < embRList.length) ∧
      es.length + H.m ≤ cap ∧ curN + H.n < 2 ^ w ∧ hPtr + 2 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list hPtr H.encode *
    Assn.list nlist (targets numC N) * Assn.list embR embRList *
    Assn.list outE (Wram.padList (cap + cap) (edgeCells es))
  post := fun (H, numC, N, embRList, c, es, cap, curN) args ret =>
    ⨆ (hPtr : ℕ) (nlist : ℕ) (embR : ℕ) (outE : ℕ),
    let mapped := mapRepEdges N (fun x => embRList.getD x 0) c curN H
    ⌜args = [hPtr, (N c).length, nlist, start N c, embR, outE, curN, es.length] ∧
      ret = (es ++ mapped).length⌝ *
    Assn.list hPtr H.encode *
    Assn.list nlist (targets numC N) * Assn.list embR embRList *
    Assn.list outE (Wram.padList (cap + cap) (edgeCells (es ++ mapped)))

theorem emitReplacement_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some emitReplacement) :
    Meets w p f ((emitReplacementSpec w).withCost fun x _ => 110 * x.1.m + 30) := by
  sep_enter ⟨H, numC, N, embRList, c, es, cap, curN⟩ with hH hc hNlt hcap hfitN hhFit hw2
  sep_apply Wram.list_encode_eq hPtr H
  sep_step -- hm := mem[hPtr + 1]
  sep_step -- he := hPtr + 2
  let mpPref (t : ℕ) : List (ℕ × ℕ) := (H.edges.take t).map fun e =>
    (mapRepVert N (fun x => embRList.getD x 0) c curN e.1,
     mapRepVert N (fun x => embRList.getD x 0) c curN e.2)
  have h0 : es = es ++ mpPref 0 := by simp [mpPref]
  sep_apply (congrArg (fun ps => Assn.list outE (Wram.padList (cap + cap) (edgeCells ps))) h0)
  have hlen0 : es.length = (es ++ mpPref 0).length := by simp [mpPref]
  rw [hlen0]
  sep_for fun t =>
    ⟨[hPtr, (N c).length, nlist, start N c, embR, outE, curN, (es ++ mpPref t).length,
      H.m, hPtr + 2, t, 0, 0, 0, 0],
      t ≤ H.m,
      100 * (H.m - t) + 10,
      [hPtr ↦ H.n, hPtr + 1 ↦ H.m, Assn.list (hPtr + 1 + 1) (edgeCells H.edges),
       Assn.list nlist (targets numC N), Assn.list embR embRList,
       Assn.list outE (Wram.padList (cap + cap) (edgeCells (es ++ mpPref t)))]⟩
  · have hec_len : (edgeCells H.edges).length = H.m + H.m := length_edgeCells H.edges
    have hmp_len : (mpPref t).length = t := by
      simp only [mpPref, List.length_map, List.length_take]
      exact Nat.min_eq_left (le_of_lt hhi)
    have hcur_lt : (es ++ mpPref t).length < cap := by simp [hmp_len]; wr_omega
    have hpad_len : (Wram.padList (cap + cap) (edgeCells (es ++ mpPref t))).length = cap + cap :=
      Wram.length_padList (by rw [length_edgeCells]; wr_omega)
    have he_mem : H.edges.getD t (0, 0) ∈ H.edges := by
      rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
    have hlt := hH _ he_mem
    have hU : (edgeCells H.edges)[t + t]'(by wr_omega) = (H.edges.getD t (0, 0)).1 :=
      edgeCells_getElem_fst hhi _
    have hV : (edgeCells H.edges)[t + t + 1]'(by wr_omega) = (H.edges.getD t (0, 0)).2 :=
      edgeCells_getElem_snd hhi _
    have hsucc : mpPref (t + 1) = mpPref t ++
        [(mapRepVert N (fun x => embRList.getD x 0) c curN (H.edges.getD t (0, 0)).1,
          mapRepVert N (fun x => embRList.getD x 0) c curN (H.edges.getD t (0, 0)).2)] := by
      simp only [mpPref, List.take_succ_eq_append_getElem hhi, List.map_append, List.map_cons,
        List.map_nil, List.getD_eq_getElem _ _ hhi]
    sep_step -- a
    rw [hU] at ha; subst ha
    sep_step -- b
    rw [hV] at hb; subst hb
    wr_set a0 := (H.edges.getD t (0, 0)).1
    wr_set b0 := (H.edges.getD t (0, 0)).2
    have ha_fit : curN + (a0 - (N c).length) < 2 ^ w := by wr_omega
    have hb_fit : curN + (b0 - (N c).length) < 2 ^ w := by wr_omega
    have hfinish : ∀ ua ub : ℕ,
        ua = mapRepVert N (fun x => embRList.getD x 0) c curN a0 →
        ub = mapRepVert N (fun x => embRList.getD x 0) c curN b0 →
        ((Wram.padList (cap + cap) (edgeCells (es ++ mpPref t))).set
            ((es ++ mpPref t).length + (es ++ mpPref t).length) ua).set
            ((es ++ mpPref t).length + (es ++ mpPref t).length + 1) ub =
          Wram.padList (cap + cap) (edgeCells (es ++ mpPref (t + 1))) := by
      intro ua ub hua hub
      rw [hua, hub, padList_set_two' hcur_lt, List.append_assoc, ← hsucc]
    have hlen_succ : (es ++ mpPref t).length + 1 = (es ++ mpPref (t + 1)).length := by
      rw [hsucc, List.length_append, List.length_append, List.length_append, List.length_singleton]
      wr_omega
    sep_step -- if a < s
    · have hidx_a : start N c + a0 < (targets numC N).length := by
        rw [length_targets]; have h1 := (start_succ N c).symm
        have h2 := start_mono N (show c + 1 ≤ numC by wr_omega); wr_omega
      have htgt_a := targets_getElem_slice hc hcond
      have hmem_a : (N c).getD a0 0 ∈ N c := by
        rw [List.getD_eq_getElem _ _ hcond]; exact List.getElem_mem hcond
      have hlt_a : (targets numC N)[start N c + a0]'hidx_a < embRList.length := by
        rw [htgt_a]; exact hNlt _ hmem_a
      sep_step -- ua := mem[embR + ...]
      have hua_eq : embRList[(targets numC N)[start N c + a0]'hidx_a]'hlt_a =
          mapRepVert N (fun x => embRList.getD x 0) c curN a0 := by
        rw [← List.getD_eq_getElem _ 0 hlt_a, htgt_a]
        simp [mapRepVert, hcond]
      rw [hua_eq] at hua; subst hua
      sep_step -- if b < s
      · have hidx_b : start N c + b0 < (targets numC N).length := by
          rw [length_targets]; have h1 := (start_succ N c).symm
          have h2 := start_mono N (show c + 1 ≤ numC by wr_omega); wr_omega
        have htgt_b := targets_getElem_slice hc hcond_1
        have hmem_b : (N c).getD b0 0 ∈ N c := by
          rw [List.getD_eq_getElem _ _ hcond_1]; exact List.getElem_mem hcond_1
        have hlt_b : (targets numC N)[start N c + b0]'hidx_b < embRList.length := by
          rw [htgt_b]; exact hNlt _ hmem_b
        sep_step -- ub
        have hub_eq : embRList[(targets numC N)[start N c + b0]'hidx_b]'hlt_b =
            mapRepVert N (fun x => embRList.getD x 0) c curN b0 := by
          rw [← List.getD_eq_getElem _ 0 hlt_b, htgt_b]
          simp [mapRepVert, hcond_1]
        rw [hub_eq] at hub; subst hub
        sep_step; sep_step; sep_step; sep_run
        exact hfinish _ _ rfl rfl
      · sep_step -- ub := curN + (b - s)
        have hub_eq : curN + (b0 - (N c).length) = mapRepVert N (fun x => embRList.getD x 0) c curN b0 := by
          simp [mapRepVert, hcond_1]
        rw [hub_eq] at hub; subst hub
        sep_step; sep_step; sep_step; sep_run
        exact hfinish _ _ rfl rfl
    · sep_step -- ua := curN + (a - s)
      have hua_eq : curN + (a0 - (N c).length) = mapRepVert N (fun x => embRList.getD x 0) c curN a0 := by
        simp [mapRepVert, hcond]
      rw [hua_eq] at hua; subst hua
      sep_step -- if b < s
      · have hidx_b : start N c + b0 < (targets numC N).length := by
          rw [length_targets]; have h1 := (start_succ N c).symm
          have h2 := start_mono N (show c + 1 ≤ numC by wr_omega); wr_omega
        have htgt_b := targets_getElem_slice hc hcond_1
        have hmem_b : (N c).getD b0 0 ∈ N c := by
          rw [List.getD_eq_getElem _ _ hcond_1]; exact List.getElem_mem hcond_1
        have hlt_b : (targets numC N)[start N c + b0]'hidx_b < embRList.length := by
          rw [htgt_b]; exact hNlt _ hmem_b
        sep_step -- ub
        have hub_eq : embRList[(targets numC N)[start N c + b0]'hidx_b]'hlt_b =
            mapRepVert N (fun x => embRList.getD x 0) c curN b0 := by
          rw [← List.getD_eq_getElem _ 0 hlt_b, htgt_b]
          simp [mapRepVert, hcond_1]
        rw [hub_eq] at hub; subst hub
        sep_step; sep_step; sep_step; sep_run
        exact hfinish _ _ rfl rfl
      · sep_step -- ub := curN + (b - s)
        have hub_eq : curN + (b0 - (N c).length) = mapRepVert N (fun x => embRList.getD x 0) c curN b0 := by
          simp [mapRepVert, hcond_1]
        rw [hub_eq] at hub; subst hub
        sep_step; sep_step; sep_step; sep_run
        exact hfinish _ _ rfl rfl
  · sep_apply (Wram.list_encode_eq hPtr H).symm
    have hfull : mpPref H.m = mapRepEdges N (fun x => embRList.getD x 0) c curN H := by
      simp [mpPref, mapRepEdges, Graph.m]
    sep_run
    · rw [hfull]
    · rw [hfull]

end MinorDecomp

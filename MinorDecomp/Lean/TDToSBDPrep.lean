module

public import MinorDecomp.Lean.TDToSBDPrepMath
import MinorDecomp.Wram.FastArithHook

/-!
# The pruning of Main Lemma 4.2 as programs

These programs find which nodes of `T` survive Korhonen's pruning and contraction
(arXiv:2411.02658v1), each in `O(|V(T)| + N)` steps, where `N` is the
number of hyperedges.

* `tdsCount` counts, for every node `u`, the hyperedges attached at `u` and those attached in the
  subtree of `u`, by the sums of `Centroid.lean`.
* `tdsFlags` marks the branching nodes (`IsBr`) and the top (`IsZ`).
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

namespace LeafCtx

variable (X : LeafCtx)

/-- The number of hyperedges attached at each node. -/
@[expose] def acL : List ℕ := bagWtList X.D X.att (fun _ => 1) X.N

/-- The number of hyperedges attached in the subtree of each node. -/
@[expose] noncomputable def cntL : List ℕ := subAt (fakeG X.N) X.D X.att (fun _ => 1) X.hR 1

private lemma length_cntL : X.cntL.length = X.D.k := length_subAt _ _ _ _ _ _

private lemma length_acL : X.acL.length = X.D.k := length_bagWtList _ _ _ _

/-- A function on the nodes, read as a function on `ℕ` that is `0` past the last node. -/
@[expose] def liftF (f : Fin X.D.k → ℕ) (u : ℕ) : ℕ := if h : u < X.D.k then f ⟨u, h⟩ else 0

lemma liftF_val (f : Fin X.D.k → ℕ) (u : Fin X.D.k) : X.liftF f u.1 = f u := by
  simp [liftF, u.2]

end LeafCtx

/-! ## Lists given by a function -/

/-- The list `[F 0, …, F (k - 1)]`. The programs below change such lists one entry at a time. -/
@[expose] def fnL (k : ℕ) (F : ℕ → ℕ) : List ℕ := (List.range k).map F

@[simp] lemma length_fnL (k : ℕ) (F : ℕ → ℕ) : (fnL k F).length = k := by simp [fnL]

lemma getD_fnL {k i : ℕ} (F : ℕ → ℕ) (h : i < k) : (fnL k F).getD i 0 = F i := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp [fnL]

private lemma getElem_fnL {k i : ℕ} (F : ℕ → ℕ) (h : i < (fnL k F).length) : (fnL k F)[i] = F i := by
  simp [fnL]

lemma set_fnL (k : ℕ) (F : ℕ → ℕ) (i a : ℕ) :
    (fnL k F).set i a = fnL k (Function.update F i a) := by
  apply List.ext_getElem (by simp)
  intro u h1 _
  rw [List.getElem_set]
  simp only [fnL, List.getElem_map, List.getElem_range]
  split_ifs with h
  · subst h; simp
  · rw [Function.update_of_ne (Ne.symm h)]

lemma fnL_congr {k : ℕ} {F F' : ℕ → ℕ} (h : ∀ i < k, F i = F' i) : fnL k F = fnL k F' := by
  apply List.ext_getElem (by simp)
  intro u h1 _
  simp only [fnL, List.getElem_map, List.getElem_range]
  exact h u (by simpa using h1)

lemma replicate_eq_fnL (k a : ℕ) : List.replicate k a = fnL k (fun _ => a) := by
  simp [fnL, List.map_const']

lemma getElem_eq_of_getD {l : List ℕ} {i v : ℕ} (h : i < l.length) (hv : l.getD i 0 = v) :
    l[i] = v := by
  rw [← hv, List.getD_eq_getElem _ _ h]

private lemma fnL_eq_of_getD {k : ℕ} {l : List ℕ} (F : ℕ → ℕ) (hl : l.length = k)
    (h : ∀ i < k, l.getD i 0 = F i) : l = fnL k F := by
  apply List.ext_getElem (by simp [hl])
  intro u h1 _
  rw [getElem_fnL, ← h u (by wr_omega), List.getD_eq_getElem _ _ h1]

/-! ## The counts -/

wram_def tdsCount (fillP bagWtP sumsP : ℕ) (attP, oneP, acP, cntP, ordP, parP, nn, k) {
  z := fillP(oneP, nn, 1)
  z := bagWtP(attP, oneP, nn, acP)
  z := bagWtP(attP, oneP, nn, cntP)
  z := sumsP(ordP, parP, cntP, k)
  return 0
}

/-- `tdsCount` makes no random choice. -/
theorem tdsCount_noRand (fillP bagWtP sumsP : ℕ) :
    (tdsCount fillP bagWtP sumsP).NoRand := by
  wram_no_rand

/-- `attL` stores the attachment node of each hyperedge of `X`. -/
@[expose] def AttList (X : LeafCtx) (attL : List ℕ) : Prop :=
  attL.length = X.N ∧ ∀ e < X.N, attL.getD e 0 = (X.att e).1

/-- `tdsCount` writes, for every node `u`, the number of hyperedges attached at `u` (`acL`) and
in the subtree of `u` (`cntL`). -/
@[expose] def tdsCountSpec (w : ℕ) : Spec (LeafCtx × List ℕ × List ℕ) where
  pre := fun (X, attL, oneL) args => ⨆ (attP : ℕ) (oneP : ℕ) (acP : ℕ) (cntP : ℕ) (ordP : ℕ)
      (parP : ℕ),
    ⌜args = [attP, oneP, acP, cntP, ordP, parP, X.N, X.D.k] ∧ AttList X attL ∧
      oneL.length = X.N ∧ 1 < 2 ^ w ∧ X.N < 2 ^ w⌝ *
    Assn.list attP attL * Assn.list oneP oneL * Assn.list acP (List.replicate X.D.k 0) *
    Assn.list cntP (List.replicate X.D.k 0) * Assn.list ordP X.ord * Assn.list parP X.par
  post := fun (X, attL, oneL) args r => ⨆ (attP : ℕ) (oneP : ℕ) (acP : ℕ) (cntP : ℕ) (ordP : ℕ)
      (parP : ℕ),
    ⌜args = [attP, oneP, acP, cntP, ordP, parP, X.N, X.D.k] ∧ r = 0⌝ *
    Assn.list attP attL * Assn.list oneP (List.replicate X.N 1) * Assn.list acP X.acL *
    Assn.list cntP X.cntL * Assn.list ordP X.ord * Assn.list parP X.par

theorem tdsCount_meets {w : ℕ} {p : Program} {f fillP bagWtP sumsP : ℕ}
    (hp : p.procs[f]? = some (tdsCount fillP bagWtP sumsP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hbag : Meets w p bagWtP ((centroidBagWtSpec w).withCost fun x _ => 35 * x.G.n + 15))
    (hsums : Meets w p sumsP ((centroidSubtreeSumsSpec w).withCost fun x _ => 45 * x.D.k + 20)) :
    Meets w p f ((tdsCountSpec w).withCost fun x _ => 90 * x.1.N + 45 * x.1.D.k + 100) := by
  sep_enter ⟨X, attL, oneL⟩ with hatt hone hw1 hwN
  obtain ⟨hal, hag⟩ := hatt
  sep_step from (oneL, 1)
  rw [hone]
  have htot := X.totalWt_one
  have hfn : (fakeG X.N).n = X.N := rfl
  have hown : ∀ v < (fakeG X.N).n, attL.getD v 0 = (X.att v).1 ∧
      (List.replicate X.N 1).getD v 0 = 1 := fun v hv =>
    ⟨hag v hv, List.getD_replicate (x := 1) (y := 0) (n := X.N) (h := hv)⟩
  have hlr : (List.replicate X.N 1).length = (fakeG X.N).n := by simp [fakeG]
  have hT := X.hT
  sep_step from (BagWtArg.mk (fakeG X.N) X.D X.att (fun _ => 1) attL (List.replicate X.N 1))
  sep_step from (BagWtArg.mk (fakeG X.N) X.D X.att (fun _ => 1) attL (List.replicate X.N 1))
  sep_step from (SubSumsArg.mk (fakeG X.N) X.D X.att (fun _ => 1) X.ord X.par X.hR)
  sep_run

/-! ## The number of directions -/

wram_def tdsDirs (parP, cntP, acP, dP, nn, k) {
  for c in 1 .. k {
    if 0 < mem[cntP + c] {
      mem[dP + mem[parP + c]] := mem[dP + mem[parP + c]] + 1
    }
  }
  for u in 0 .. k {
    if mem[cntP + u] < nn {
      mem[dP + u] := mem[dP + u] + mem[acP + u] + 1
    } else {
      mem[dP + u] := mem[dP + u] + mem[acP + u]
    }
  }
  return 0
}

/-- `tdsDirs` makes no random choice. -/
theorem tdsDirs_noRand : tdsDirs.NoRand := by
  wram_no_rand

/-- `tdsDirs` writes `dirs u` for every node `u`: the children with a hyperedge below, the
hyperedges attached at `u`, and one more when some hyperedge is not below `u`. -/
@[expose] def tdsDirsSpec (w : ℕ) : Spec LeafCtx where
  pre := fun X args => ⨆ (parP : ℕ) (cntP : ℕ) (acP : ℕ) (dP : ℕ),
    ⌜args = [parP, cntP, acP, dP, X.N, X.D.k] ∧ X.N + X.D.k + 2 < 2 ^ w⌝ *
    Assn.list parP X.par * Assn.list cntP X.cntL * Assn.list acP X.acL *
    Assn.list dP (List.replicate X.D.k 0)
  post := fun X args r => ⨆ (parP : ℕ) (cntP : ℕ) (acP : ℕ) (dP : ℕ),
    ⌜args = [parP, cntP, acP, dP, X.N, X.D.k] ∧ r = 0⌝ *
    Assn.list parP X.par * Assn.list cntP X.cntL * Assn.list acP X.acL *
    Assn.list dP (fnL X.D.k (X.liftF X.dirs))

private lemma LeafCtx.getD_cntL (X : LeafCtx) (u : Fin X.D.k) : X.cntL.getD u.1 0 = (X.leafSet u).card :=
  X.getD_subAt_one u

private lemma LeafCtx.getD_acL (X : LeafCtx) (u : Fin X.D.k) : X.acL.getD u.1 0 = (X.attSet u).card :=
  X.getD_bagWtList_one u

private lemma card_filter_range_le (i : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range i).filter p).card ≤ i :=
  (Finset.card_filter_le _ _).trans (by simp)

open LeafCtx in
theorem tdsDirs_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some tdsDirs) :
    Meets w p f ((tdsDirsSpec w).withCost fun X _ => 70 * X.D.k + 40) := by
  sep_enter X with hw
  have hk := RootedOrder.k_pos X.hT
  have hpl := X.hR.par_len
  have hcl := X.length_cntL
  have hal := X.length_acL
  have h1 : List.replicate X.D.k 0 = pkList X.D.k X.par X.cntL 1 := by
    rw [← pkList_succ_zero (by simp), pkList_zero]
  sep_apply (congrArg (Assn.list dP) h1)
  sep_for fun c => ⟨[parP, cntP, acP, dP, X.N, X.D.k, c, 0], 1 ≤ c ∧ c ≤ X.D.k,
    25 * (X.D.k - c) + 34 * X.D.k + 20,
    [Assn.list parP X.par, Assn.list cntP X.cntL, Assn.list acP X.acL,
      Assn.list dP (pkList X.D.k X.par X.cntL c)]⟩
  · have hpc : X.par.getD c 0 < X.D.k := X.hR.par_lt ⟨c, by wr_omega⟩
    have hle := card_filter_range_le c (fun c' => c' ≠ 0 ∧ X.par.getD c' 0 = X.par.getD c 0 ∧
      0 < X.cntL.getD c' 0)
    have hgv := getD_pkList (par := X.par) (cnt := X.cntL) (i := c) hpc
    have hlp := length_pkList X.D.k X.par X.cntL c
    have hst1 := pkList_succ_pos (k := X.D.k) (par := X.par) (cnt := X.cntL) (i := c)
        (by wr_omega) hpc
    have hst0 := pkList_succ_zero (k := X.D.k) (par := X.par) (cnt := X.cntL) (i := c)
    obtain ⟨q, hq⟩ : ∃ q, X.par.getD c 0 = q := ⟨_, rfl⟩
    have hq' : X.par[c]'(by wr_omega) = q := getElem_eq_of_getD _ hq
    rw [hq] at hpc hgv hst1 hle
    obtain ⟨V, hV⟩ : ∃ V, (pkList X.D.k X.par X.cntL c).getD q 0 = V := ⟨_, rfl⟩
    have hA : (pkList X.D.k X.par X.cntL c)[X.par[c]'(by wr_omega)]'(by rw [hq', hlp]; exact hpc) =
        V := getElem_eq_of_getD _ (by rw [hq']; exact hV)
    rw [hV] at hgv hst1
    have hVb : (pkList X.D.k X.par X.cntL c)[X.par[c]'(by wr_omega)]'(by rw [hq', hlp]; exact hpc) +
        1 < 2 ^ w := by rw [hA]; wr_omega
    by_cases hc : 0 < X.cntL.getD c 0
    · have hce : 0 < X.cntL[c]'(by wr_omega) := by rw [← List.getD_eq_getElem _ 0]; exact hc
      have hst : (pkList X.D.k X.par X.cntL c).set (X.par[c]'(by wr_omega))
          ((pkList X.D.k X.par X.cntL c)[X.par[c]'(by wr_omega)]'(by rw [hq', hlp]; exact hpc) + 1) =
          pkList X.D.k X.par X.cntL (c + 1) := by rw [hA, hq']; exact hst1 hc
      clear hst0 hst1 hV hgv hle hA
      sep_run
    · have hce : ¬ 0 < X.cntL[c]'(by wr_omega) := by rw [← List.getD_eq_getElem _ 0]; exact hc
      have hst := hst0 (fun h => hc h.2)
      clear hst0 hst1 hV hgv hle hA hVb
      sep_run
  · obtain ⟨pk, hpk⟩ : ∃ pk, pk = pkList X.D.k X.par X.cntL X.D.k := ⟨_, rfl⟩
    rw [← hpk]
    have hpkl : pk.length = X.D.k := by rw [hpk]; exact length_pkList _ _ _ _
    have h2 : pk = fnL X.D.k (fun v => if v < 0 then X.liftF X.dirs v else pk.getD v 0) :=
      fnL_eq_of_getD _ hpkl fun i _ => by simp
    sep_apply (congrArg (Assn.list dP) h2)
    sep_for fun u => ⟨[parP, cntP, acP, dP, X.N, X.D.k, X.D.k, u], u ≤ X.D.k,
      25 * (X.D.k - u) + 5,
      [Assn.list parP X.par, Assn.list cntP X.cntL, Assn.list acP X.acL,
        Assn.list dP (fnL X.D.k (fun v => if v < u then X.liftF X.dirs v else pk.getD v 0))]⟩
    · have hdu := X.dirs_eq X.getD_cntL X.getD_acL ⟨u, hhi⟩
      rw [← hpk] at hdu
      have hlv : X.liftF X.dirs u = X.dirs ⟨u, hhi⟩ := X.liftF_val X.dirs ⟨u, hhi⟩
      have hdl : X.dirs ⟨u, hhi⟩ ≤ X.D.k + X.N + 1 := by
        have := card_filter_range_le X.D.k (fun c' => c' ≠ 0 ∧ X.par.getD c' 0 = u ∧
          0 < X.cntL.getD c' 0)
        have h3 := X.card_leafSet_le ⟨u, hhi⟩
        have h4 := Finset.card_le_card (X.attSet_subset ⟨u, hhi⟩)
        have h5 : pk.getD u 0 ≤ X.D.k := by rw [hpk, getD_pkList hhi]; exact this
        have h6 : pk.getD (⟨u, hhi⟩ : Fin X.D.k).1 0 = pk.getD u 0 := rfl
        rw [show X.acL.getD (⟨u, hhi⟩ : Fin X.D.k).1 0 = (X.attSet ⟨u, hhi⟩).card from
          X.getD_acL ⟨u, hhi⟩] at hdu
        split_ifs at hdu <;> wr_omega
      have hcu : X.cntL[u]'(by wr_omega) = X.cntL.getD u 0 := by rw [List.getD_eq_getElem]
      have hau : X.acL[u]'(by wr_omega) = X.acL.getD u 0 := by rw [List.getD_eq_getElem]
      have hfl : (fnL X.D.k (fun v => if v < u then X.liftF X.dirs v else pk.getD v 0)).length =
          X.D.k := length_fnL _ _
      have hdu' : (fnL X.D.k (fun v => if v < u then X.liftF X.dirs v else pk.getD v 0))[u]'(by
          simp; wr_omega) = pk.getD u 0 := by rw [getElem_fnL]; simp
      have hset : ∀ a, a = X.liftF X.dirs u →
          (fnL X.D.k (fun v => if v < u then X.liftF X.dirs v else pk.getD v 0)).set u a =
          fnL X.D.k (fun v => if v < u + 1 then X.liftF X.dirs v else pk.getD v 0) := by
        intro a ha
        rw [set_fnL]
        apply fnL_congr
        intro i _
        by_cases hiu : i = u
        · subst hiu; simp [ha]
        · rw [Function.update_of_ne hiu]
          by_cases hlt : i < u
          · simp [hlt, show i < u + 1 by wr_omega]
          · simp [hlt, show ¬ i < u + 1 by wr_omega]
      have hcl' : X.cntL.getD (⟨u, hhi⟩ : Fin X.D.k).1 0 = X.cntL.getD u 0 := rfl
      have hal' : X.acL.getD (⟨u, hhi⟩ : Fin X.D.k).1 0 = X.acL.getD u 0 := rfl
      have hpk' : pk.getD (⟨u, hhi⟩ : Fin X.D.k).1 0 = pk.getD u 0 := rfl
      rw [hcl', hal', hpk'] at hdu
      by_cases hc : X.cntL.getD u 0 < X.N
      · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)] at hdu
        have hs1 := hset (pk.getD u 0 + X.acL.getD u 0 + 1) (by rw [hlv, hdu])
        have hs2 : (fnL X.D.k (fun v => if v < u then X.liftF X.dirs v else pk.getD v 0)).set u
            ((fnL X.D.k (fun v => if v < u then X.liftF X.dirs v else pk.getD v 0))[u]'(by
              simp; wr_omega) + X.acL[u]'(by wr_omega) + 1) =
            fnL X.D.k (fun v => if v < u + 1 then X.liftF X.dirs v else pk.getD v 0) := by
          rw [hdu', hau]; exact hs1
        have hs3 : (fnL X.D.k (fun v => if v < u then X.liftF X.dirs v else pk.getD v 0))[u]'(by
              simp; wr_omega) + X.acL[u]'(by wr_omega) + 1 < 2 ^ w := by
          rw [hdu', hau, ← hdu]; wr_omega
        have hcu' : X.cntL[u]'(by wr_omega) < X.N := by rw [hcu]; exact hc
        clear hs1 hset hdu hdl hlv
        sep_run
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hc), Nat.add_zero] at hdu
        have hs1 := hset (pk.getD u 0 + X.acL.getD u 0) (by rw [hlv, hdu])
        have hs2 : (fnL X.D.k (fun v => if v < u then X.liftF X.dirs v else pk.getD v 0)).set u
            ((fnL X.D.k (fun v => if v < u then X.liftF X.dirs v else pk.getD v 0))[u]'(by
              simp; wr_omega) + X.acL[u]'(by wr_omega)) =
            fnL X.D.k (fun v => if v < u + 1 then X.liftF X.dirs v else pk.getD v 0) := by
          rw [hdu', hau]; exact hs1
        have hs3 : (fnL X.D.k (fun v => if v < u then X.liftF X.dirs v else pk.getD v 0))[u]'(by
              simp; wr_omega) + X.acL[u]'(by wr_omega) < 2 ^ w := by
          rw [hdu', hau, ← hdu]; wr_omega
        have hcu' : ¬ X.cntL[u]'(by wr_omega) < X.N := by rw [hcu]; exact hc
        clear hs1 hset hdu hdl hlv
        sep_run
    · have h3 : fnL X.D.k (fun v => if v < X.D.k then X.liftF X.dirs v else pk.getD v 0) =
          fnL X.D.k (X.liftF X.dirs) := fnL_congr fun i hi => by simp [hi]
      sep_apply (congrArg (Assn.list dP) h3)
      sep_run

/-! ## The flags of branching nodes and of the top -/

namespace LeafCtx

variable (X : LeafCtx)

open Classical in
/-- The flag of a property of nodes: `1` where it holds. -/
@[expose] noncomputable def flagF (P : Fin X.D.k → Prop) (u : Fin X.D.k) : ℕ := if P u then 1 else 0

lemma flagF_pos {P : Fin X.D.k → Prop} {u : Fin X.D.k} : 0 < X.flagF P u ↔ P u := by
  unfold flagF; split_ifs with h <;> simp [h]

lemma flagF_eq_zero {P : Fin X.D.k → Prop} {u : Fin X.D.k} : X.flagF P u = 0 ↔ ¬ P u := by
  unfold flagF; split_ifs with h <;> simp [h]

lemma flagF_le (P : Fin X.D.k → Prop) (u : Fin X.D.k) : X.flagF P u ≤ 1 := by
  unfold flagF; split_ifs <;> simp

/-- The list of `IsBr` flags. -/
@[expose] noncomputable def brL : List ℕ := fnL X.D.k (X.liftF (X.flagF X.IsBr))

/-- The list of `IsZ` flags. -/
@[expose] noncomputable def zL : List ℕ := fnL X.D.k (X.liftF (X.flagF X.IsZ))

lemma getD_brL (u : Fin X.D.k) : X.brL.getD u.1 0 = X.flagF X.IsBr u := by
  rw [brL, getD_fnL _ u.2, liftF_val]

lemma getD_zL (u : Fin X.D.k) : X.zL.getD u.1 0 = X.flagF X.IsZ u := by
  rw [zL, getD_fnL _ u.2, liftF_val]

end LeafCtx

wram_def tdsFlags (cntP, dP, brP, zP, nn, k) {
  for u in 0 .. k {
    if 2 < mem[dP + u] {
      mem[brP + u] := 1
    }
    if mem[cntP + u] == nn {
      if 1 < mem[dP + u] {
        mem[zP + u] := 1
      }
    }
  }
  return 0
}

/-- `tdsFlags` makes no random choice. -/
theorem tdsFlags_noRand : tdsFlags.NoRand := by
  wram_no_rand

/-- `tdsFlags` marks the branching nodes (`IsBr`, at least three directions) and the top (`IsZ`,
all hyperedges below and at least two directions). -/
@[expose] def tdsFlagsSpec (w : ℕ) : Spec LeafCtx where
  pre := fun X args => ⨆ (cntP : ℕ) (dP : ℕ) (brP : ℕ) (zP : ℕ),
    ⌜args = [cntP, dP, brP, zP, X.N, X.D.k] ∧ 2 < 2 ^ w⌝ *
    Assn.list cntP X.cntL * Assn.list dP (fnL X.D.k (X.liftF X.dirs)) *
    Assn.list brP (List.replicate X.D.k 0) * Assn.list zP (List.replicate X.D.k 0)
  post := fun X args r => ⨆ (cntP : ℕ) (dP : ℕ) (brP : ℕ) (zP : ℕ),
    ⌜args = [cntP, dP, brP, zP, X.N, X.D.k] ∧ r = 0⌝ *
    Assn.list cntP X.cntL * Assn.list dP (fnL X.D.k (X.liftF X.dirs)) *
    Assn.list brP X.brL * Assn.list zP X.zL

open LeafCtx in
theorem tdsFlags_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some tdsFlags) :
    Meets w p f ((tdsFlagsSpec w).withCost fun X _ => 45 * X.D.k + 20) := by
  sep_enter X with hw
  have hcl := X.length_cntL
  have hb0 : List.replicate X.D.k 0 =
      fnL X.D.k (fun v => if v < 0 then X.liftF (X.flagF X.IsBr) v else 0) :=
    (replicate_eq_fnL _ _).trans (fnL_congr fun i _ => by simp)
  have hz0 : List.replicate X.D.k 0 =
      fnL X.D.k (fun v => if v < 0 then X.liftF (X.flagF X.IsZ) v else 0) :=
    (replicate_eq_fnL _ _).trans (fnL_congr fun i _ => by simp)
  sep_apply (congrArg (Assn.list brP) hb0)
  sep_apply (congrArg (Assn.list zP) hz0)
  sep_for fun u => ⟨[cntP, dP, brP, zP, X.N, X.D.k, u], u ≤ X.D.k, 35 * (X.D.k - u) + 5,
    [Assn.list cntP X.cntL, Assn.list dP (fnL X.D.k (X.liftF X.dirs)),
      Assn.list brP (fnL X.D.k (fun v => if v < u then X.liftF (X.flagF X.IsBr) v else 0)),
      Assn.list zP (fnL X.D.k (fun v => if v < u then X.liftF (X.flagF X.IsZ) v else 0))]⟩
  · have hstep : ∀ (P : Fin X.D.k → Prop),
        (P ⟨u, hhi⟩ → (fnL X.D.k (fun v => if v < u then X.liftF (X.flagF P) v else 0)).set u 1 =
          fnL X.D.k (fun v => if v < u + 1 then X.liftF (X.flagF P) v else 0)) ∧
        (¬ P ⟨u, hhi⟩ → fnL X.D.k (fun v => if v < u then X.liftF (X.flagF P) v else 0) =
          fnL X.D.k (fun v => if v < u + 1 then X.liftF (X.flagF P) v else 0)) := by
      intro P
      refine ⟨fun hP => ?_, fun hP => ?_⟩
      · rw [set_fnL]
        apply fnL_congr
        intro i hi
        by_cases hiu : i = u
        · subst hiu; simp [liftF, hhi, flagF, hP]
        · rw [Function.update_of_ne hiu]
          by_cases hlt : i < u
          · simp [hlt, show i < u + 1 by wr_omega]
          · simp [hlt, show ¬ i < u + 1 by wr_omega]
      · apply fnL_congr
        intro i hi
        by_cases hiu : i = u
        · subst hiu; simp [liftF, hhi, flagF, hP]
        · by_cases hlt : i < u
          · simp [hlt, show i < u + 1 by wr_omega]
          · simp [hlt, show ¬ i < u + 1 by wr_omega]
    obtain ⟨hB1, hB0⟩ := hstep X.IsBr
    obtain ⟨hZ1, hZ0⟩ := hstep X.IsZ
    clear hstep
    have hdu : (fnL X.D.k (X.liftF X.dirs))[u]'(by simp; wr_omega) = X.dirs ⟨u, hhi⟩ := by
      rw [getElem_fnL]; exact X.liftF_val X.dirs ⟨u, hhi⟩
    have hcu : X.cntL[u]'(by wr_omega) = (X.leafSet ⟨u, hhi⟩).card := by
      rw [← X.getD_cntL ⟨u, hhi⟩, List.getD_eq_getElem]
    have hl1 : (fnL X.D.k (X.liftF X.dirs)).length = X.D.k := length_fnL _ _
    have hl2 : (fnL X.D.k (fun v => if v < u then X.liftF (X.flagF X.IsBr) v else 0)).length =
      X.D.k := length_fnL _ _
    have hl3 : (fnL X.D.k (fun v => if v < u then X.liftF (X.flagF X.IsZ) v else 0)).length =
      X.D.k := length_fnL _ _
    unfold IsBr at hB1 hB0
    unfold IsZ at hZ1 hZ0
    by_cases h1 : 2 < X.dirs ⟨u, hhi⟩
    · have hb := hB1 (by wr_omega)
      clear hB1 hB0
      by_cases h2 : (X.leafSet ⟨u, hhi⟩).card = X.N
      · by_cases h3 : 1 < X.dirs ⟨u, hhi⟩
        · have hz := hZ1 ⟨h2, by wr_omega⟩
          clear hZ1 hZ0
          sep_run
        · wr_omega
      · have hz := hZ0 (fun h => h2 h.1)
        clear hZ1 hZ0
        sep_run
    · have hb := hB0 (by wr_omega)
      clear hB1 hB0
      by_cases h2 : (X.leafSet ⟨u, hhi⟩).card = X.N
      · by_cases h3 : 1 < X.dirs ⟨u, hhi⟩
        · have hz := hZ1 ⟨h2, by wr_omega⟩
          clear hZ1 hZ0
          sep_run
        · have hz := hZ0 (fun h => by wr_omega)
          clear hZ1 hZ0
          sep_run
      · have hz := hZ0 (fun h => h2 h.1)
        clear hZ1 hZ0
        sep_run
  · have h1 : fnL X.D.k (fun v => if v < X.D.k then X.liftF (X.flagF X.IsBr) v else 0) = X.brL :=
      fnL_congr fun i hi => by simp [hi]
    have h2 : fnL X.D.k (fun v => if v < X.D.k then X.liftF (X.flagF X.IsZ) v else 0) = X.zL :=
      fnL_congr fun i hi => by simp [hi]
    sep_apply (congrArg (Assn.list brP) h1)
    sep_apply (congrArg (Assn.list zP) h2)
    sep_run

end MinorDecomp

module

public import MinorDecomp.Lean.TDToSBDPrep
import MinorDecomp.Wram.FastArithHook

/-!
# The deepest key node above each node, as a program

After the pruning and contraction of Main Lemma 4.2 (arXiv:2411.02658v1),
the parent of a kept item is the deepest key node above it (`LeafCtx.IsNb`). The program
`tdsNb` finds it for every node in one pass of `ord` from the root down: a key node is its own
answer, the root has none (written `k`), and any other node takes the answer of its parent.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

namespace LeafCtx

variable (X : LeafCtx)

lemma ordAt_lt {j : ℕ} (hj : j < X.D.k) : X.ord.getD j 0 < X.D.k := by
  rw [List.getD_eq_getElem _ _ (by rw [X.hR.ord_len]; exact hj)]
  exact X.hR.ord_lt _ (List.getElem_mem _)

/-- The list of the deepest key nodes above each node. -/
@[expose] noncomputable def nbL : List ℕ := fnL X.D.k (X.liftF X.nbVal)

lemma getD_nbL (u : Fin X.D.k) : X.nbL.getD u.1 0 = X.nbVal u := by
  rw [nbL, getD_fnL _ u.2, liftF_val]

/-- The partial list after the first `j` places of `ord`. -/
noncomputable def nbPart (j : ℕ) : List ℕ :=
  fnL X.D.k (fun v => if X.ord.idxOf v < j then X.liftF X.nbVal v else 0)

private lemma nbPart_zero : X.nbPart 0 = List.replicate X.D.k 0 :=
  ((replicate_eq_fnL _ _).trans (fnL_congr fun i _ => by simp)).symm

private lemma nbPart_k : X.nbPart X.D.k = X.nbL :=
  fnL_congr fun i hi => by simp [X.hR.idxOf_lt ⟨i, hi⟩]

private lemma getD_nbPart {j : ℕ} {v : Fin X.D.k} (hv : X.ord.idxOf v.1 < j) :
    (X.nbPart j).getD v.1 0 = X.nbVal v := by
  rw [nbPart, getD_fnL _ v.2]; simp [hv, liftF_val]

private lemma nbPart_succ {j : ℕ} (hj : j < X.D.k) (a : ℕ)
    (ha : a = X.nbVal ⟨X.ord.getD j 0, X.ordAt_lt hj⟩) :
    (X.nbPart j).set (X.ord.getD j 0) a = X.nbPart (j + 1) := by
  rw [nbPart, set_fnL]
  apply fnL_congr
  intro i hi
  by_cases hiu : i = X.ord.getD j 0
  · subst hiu
    rw [Function.update_self, X.hR.idxOf_getD hj, ha]
    simp only [show j < j + 1 by wr_omega, ↓reduceIte]
    exact (X.liftF_val X.nbVal _).symm
  · rw [Function.update_of_ne hiu]
    have hne : X.ord.idxOf i ≠ j := by
      intro h
      apply hiu
      rw [← h]
      exact (X.hR.getD_idxOf ⟨i, hi⟩).symm
    by_cases hlt : X.ord.idxOf i < j
    · simp [hlt, show X.ord.idxOf i < j + 1 by wr_omega]
    · simp [hlt, show ¬ X.ord.idxOf i < j + 1 by wr_omega]

end LeafCtx

wram_def tdsNb (ordP, parP, brP, zP, nbP, k) {
  for j in 0 .. k {
    u := mem[ordP + j]
    if 0 < mem[brP + u] + mem[zP + u] {
      mem[nbP + u] := u
    } else {
      if u == 0 {
        mem[nbP + u] := k
      } else {
        mem[nbP + u] := mem[nbP + mem[parP + u]]
      }
    }
  }
  return 0
}

/-- `tdsNb` makes no random choice. -/
theorem tdsNb_noRand : tdsNb.NoRand := by
  wram_no_rand

/-- `tdsNb` writes, for every node `u`, the deepest key node above `u` (or `u` itself), and `k`
when there is none. -/
@[expose] def tdsNbSpec (w : ℕ) : Spec LeafCtx where
  pre := fun X args => ⨆ (ordP : ℕ) (parP : ℕ) (brP : ℕ) (zP : ℕ) (nbP : ℕ),
    ⌜args = [ordP, parP, brP, zP, nbP, X.D.k] ∧ X.D.k + 2 < 2 ^ w⌝ *
    Assn.list ordP X.ord * Assn.list parP X.par * Assn.list brP X.brL * Assn.list zP X.zL *
    Assn.list nbP (List.replicate X.D.k 0)
  post := fun X args r => ⨆ (ordP : ℕ) (parP : ℕ) (brP : ℕ) (zP : ℕ) (nbP : ℕ),
    ⌜args = [ordP, parP, brP, zP, nbP, X.D.k] ∧ r = 0⌝ *
    Assn.list ordP X.ord * Assn.list parP X.par * Assn.list brP X.brL * Assn.list zP X.zL *
    Assn.list nbP X.nbL

open LeafCtx in
theorem tdsNb_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some tdsNb) :
    Meets w p f ((tdsNbSpec w).withCost fun X _ => 45 * X.D.k + 20) := by
  sep_enter X with hw
  have hol := X.hR.ord_len
  have hpl := X.hR.par_len
  have hbl : X.brL.length = X.D.k := length_fnL _ _
  have hzl : X.zL.length = X.D.k := length_fnL _ _
  sep_apply (congrArg (Assn.list nbP) X.nbPart_zero.symm)
  sep_for (fun j (u : ℕ) => ⟨[ordP, parP, brP, zP, nbP, X.D.k, j, u], j ≤ X.D.k,
    35 * (X.D.k - j) + 5,
    [Assn.list ordP X.ord, Assn.list parP X.par, Assn.list brP X.brL, Assn.list zP X.zL,
      Assn.list nbP (X.nbPart j)]⟩) with u
  · have hnl : (X.nbPart j).length = X.D.k := length_fnL _ _
    have huk : X.ord.getD j 0 < X.D.k := X.ordAt_lt hhi
    have hst := X.nbPart_succ hhi
    have hu : X.ord[j]'(by wr_omega) = X.ord.getD j 0 := getElem_eq_of_getD _ rfl
    have hbr : X.brL[X.ord[j]'(by wr_omega)]'(by wr_omega) = X.flagF X.IsBr ⟨_, huk⟩ :=
      getElem_eq_of_getD _ (by rw [hu]; exact X.getD_brL ⟨_, huk⟩)
    have hz : X.zL[X.ord[j]'(by wr_omega)]'(by wr_omega) = X.flagF X.IsZ ⟨_, huk⟩ :=
      getElem_eq_of_getD _ (by rw [hu]; exact X.getD_zL ⟨_, huk⟩)
    have hb1 := X.flagF_le X.IsBr ⟨_, huk⟩
    have hz1 := X.flagF_le X.IsZ ⟨_, huk⟩
    have hbz : X.brL[X.ord[j]'(by wr_omega)]'(by wr_omega) + X.zL[X.ord[j]'(by wr_omega)]'(by wr_omega) <
        2 ^ w := by rw [hbr, hz]; wr_omega
    by_cases hkey : X.IsKey ⟨_, huk⟩
    · have hc : 0 < X.brL[X.ord[j]'(by wr_omega)]'(by wr_omega) + X.zL[X.ord[j]'(by wr_omega)]'(by wr_omega) := by
        rw [hbr, hz]
        rcases hkey with h | h
        · have := X.flagF_pos.mpr h; wr_omega
        · have := X.flagF_pos.mpr h; wr_omega
      have hs : (X.nbPart j).set (X.ord[j]'(by wr_omega)) (X.ord[j]'(by wr_omega)) = X.nbPart (j + 1) := by
        rw [hu]; exact hst _ (X.nbVal_of_key hkey).symm
      clear hst
      sep_run
    · have hc : ¬ 0 < X.brL[X.ord[j]'(by wr_omega)]'(by wr_omega) + X.zL[X.ord[j]'(by wr_omega)]'(by wr_omega) := by
        rw [hbr, hz]
        have h1 := X.flagF_eq_zero.mpr (fun h => hkey (Or.inl h))
        have h2 := X.flagF_eq_zero.mpr (fun h => hkey (Or.inr h))
        wr_omega
      by_cases hu00 : X.ord.getD j 0 = 0
      · have hr : (⟨_, huk⟩ : Fin X.D.k) = X.root := Fin.ext hu00
        have hs : (X.nbPart j).set (X.ord[j]'(by wr_omega)) X.D.k = X.nbPart (j + 1) := by
          rw [hu]; exact hst _ (by rw [hr, X.nbVal_root (hr ▸ hkey)])
        have hu0' : X.ord[j]'(by wr_omega) = 0 := hu.trans hu00
        clear hst
        sep_run
      · have hun : (⟨_, huk⟩ : Fin X.D.k).1 ≠ 0 := hu00
        have hpk : X.par.getD (X.ord.getD j 0) 0 < X.D.k := X.hR.par_lt ⟨_, huk⟩
        have hpi : X.ord.idxOf (X.hR.parFin ⟨_, huk⟩).1 < j := by
          have := X.hR.idxOf_par_lt hun
          rwa [X.hR.idxOf_getD hhi] at this
        have hp : X.par[X.ord[j]'(by wr_omega)]'(by wr_omega) = X.par.getD (X.ord.getD j 0) 0 :=
          getElem_eq_of_getD _ (by rw [hu])
        have hv : (X.nbPart j)[X.par[X.ord[j]'(by wr_omega)]'(by wr_omega)]'(by wr_omega) =
            X.nbVal ⟨_, huk⟩ := by
          apply getElem_eq_of_getD
          rw [hp]
          change (X.nbPart j).getD (X.hR.parFin ⟨_, huk⟩).1 0 = _
          rw [X.getD_nbPart (v := X.hR.parFin ⟨_, huk⟩) hpi]
          exact (X.nbVal_of_par hkey hun).symm
        have hs : (X.nbPart j).set (X.ord[j]'(by wr_omega))
            ((X.nbPart j)[X.par[X.ord[j]'(by wr_omega)]'(by wr_omega)]'(by wr_omega)) = X.nbPart (j + 1) := by
          rw [hv, hu]; exact hst _ rfl
        have hnk : (X.nbPart j)[X.par[X.ord[j]'(by wr_omega)]'(by wr_omega)]'(by wr_omega) ≤ X.D.k := by
          rw [hv]; exact X.nbVal_le _
        have hu0' : X.ord[j]'(by wr_omega) ≠ 0 := by rw [hu]; exact hu00
        clear hst
        sep_run
  · sep_apply (congrArg (Assn.list nbP) X.nbPart_k)
    sep_run

end MinorDecomp

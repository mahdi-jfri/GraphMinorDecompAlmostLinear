module

public import MinorDecomp.Wall.Lemma131AlgoAns
public import MinorDecomp.Wall.Lemma131AlgoEmitProc
public import MinorDecomp.Wall.L131CylSpec
public import MinorDecomp.Wall.Lemma131ReadProcs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The last steps of the program of Lemma 13.1

After the top of the program of Lemma 13.1 (`l131TopSpec`) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026), the procedure
`c1eOut` does three more steps:

1. it collapses the working disk of the sphere rendition into one cell (`l131CollapseSpec`);
2. it writes the words of the working cylinder for one traced map (`l131CylSpec`);
3. it writes the output words (`c1eEmitSpec`), and their pointer and length at `h0`.

It reads the pointers and lengths of the outputs of the top from the header that the top left
at `x.hp`. The output words are a correct output of Lemma 13.1 by `c1e_answer`. The main result
is `c1eOut_meets`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Collapse the working disk, write the cylinder words and then the output words, from the
outputs of the top whose header is at `tH`. The free memory starts at `b`, and the pointer and the
length of the output words go to `h0` and `h0 + 1`. -/
wram_def c1eOut (collP cylP emitP : ℕ) (σ, tH, b, h0) {
  zc := mem[tH + 0]
  pZ := mem[tH + 1]
  pR := mem[tH + 4]
  lR := mem[tH + 5]
  pG := mem[tH + 6]
  lG := mem[tH + 7]
  fe := mem[tH + 8]
  fx := mem[tH + 9]
  pS := mem[tH + 10]
  pW := mem[tH + 12]
  pV := mem[tH + 14]
  lV := mem[tH + 15]
  pE := mem[tH + 16]
  lE := mem[tH + 17]
  pC := mem[tH + 18]
  pP := mem[tH + 20]
  cE := collP(pR, lR, pG, lG, fe, fx, pV, lV, pE, lE, b)
  oR := mem[b + 0]
  oL := mem[b + 1]
  i0 := mem[b + 5]
  yE := cylP(pS, pW, pC, pP, σ, cE)
  yL := yE - cE
  eE := emitP(pZ, zc, i0, pV, lV, pE, lE, cE, yL, oR, oL, yE)
  mem[h0] := yE
  mem[h0 + 1] := eE - yE
  return eE
}

/-- The input of `c1eOut`: the input `x` of the top, its outputs `r` with the pointers of the
output arrays, and the free memory `rem` left to the caller. -/
structure C1eOutIn where
  /-- The input of the top. -/
  x : L131TopInput
  /-- The outputs of the top. -/
  r : L131TopRes x
  /-- The words of the apices. -/
  pZList : ℕ
  /-- The mask of the apices. -/
  pMz : ℕ
  /-- The words of the sphere rendition. -/
  pRsph : ℕ
  /-- The boundary of the working disk. -/
  pGws : ℕ
  /-- The words of the working society. -/
  pSwork : ℕ
  /-- The words of the working rendition. -/
  pRwork : ℕ
  /-- The vertices of the working society in `G`. -/
  pVsW : ℕ
  /-- The edges of the working society in `G`. -/
  pEW : ℕ
  /-- The words of the cycles. -/
  pCwork : ℕ
  /-- The words of the radial paths. -/
  pPwork : ℕ
  /-- The words of the rows. -/
  pRows : ℕ
  /-- The free memory left to the caller. -/
  rem : ℕ

/-- The input of the collapse, with the free memory `rem` left to its caller. -/
def C1eOutIn.coll (y : C1eOutIn) (rem : ℕ) : L131CollapseIdx :=
  ⟨y.x.G, y.r.Z, y.r.R_sph, y.r.Γ_work_sph, y.r.f_e, y.r.f_ext, y.r.vs_work, y.r.edges_work, rem⟩

/-- The length of the input words of the cylinder words. -/
def C1eOutIn.cylLen (y : C1eOutIn) : ℕ :=
  y.r.S_work.encode.length + y.r.R_work.encode.length + y.r.encC.length + y.r.encP.length

/-- The memory of the collapse. -/
def c1eOutColl (y : C1eOutIn) : ℕ := l131CollapseSpace (y.coll 0)

/-- The memory of the cylinder words. -/
def c1eOutCyl (y : C1eOutIn) : ℕ := 200 * (y.x.σ + 1) * (y.cylLen + 1)

/-- A bound on the number of output words. -/
def c1eOutWords (y : C1eOutIn) : ℕ :=
  2 * c1eOutColl y + 8 + y.r.zCnt + y.r.vs_work.length + y.r.edges_work.length + c1eOutCyl y

/-- The memory of `c1eOut`. -/
def c1eOutSpace (y : C1eOutIn) : ℕ := c1eOutColl y + (c1eOutCyl y + c1eOutWords y)

/-- The time of `c1eOut`. -/
def c1eOutCost (y : C1eOutIn) : ℕ :=
  l131CollapseCost (y.coll 0) + 100000 * (y.x.σ + 1) * (y.cylLen + 1) + 100 * c1eOutWords y + 1000

/-- Word-RAM specification of `c1eOut`.

* **Arguments:** `[σ, x.hp, b, h0]`.
* **Precondition:** the outputs of the top are in memory (`l131TopOutAssn`), with their header at
  `x.hp`; two free words at `h0`, and `c1eOutSpace y + rem` free words at `b`.
* **Postcondition:** the pointer and the length of the output words `out` are at `h0`, and
  `out` is a correct output of Lemma 13.1. It ends at the returned pointer, which is at most
  `b + c1eOutSpace y`. -/
def c1eOutSpec (w : ℕ) : Spec C1eOutIn where
  pre := fun y args => ⨆ (b : ℕ) (h0 : ℕ),
    ⌜args = [y.x.σ, y.x.hp, b, h0] ∧
      y.pZList + y.r.zList.length < 2 ^ w ∧ y.r.zCnt ≤ y.r.zList.length ∧
      y.pRsph + y.r.R_sph.encode.length < 2 ^ w ∧ y.pGws + y.r.Γ_work_sph.length < 2 ^ w ∧
      y.pSwork + y.r.S_work.encode.length < 2 ^ w ∧
      y.pRwork + y.r.R_work.encode.length < 2 ^ w ∧
      y.pVsW + y.r.vs_work.length < 2 ^ w ∧ y.pEW + y.r.edges_work.length < 2 ^ w ∧
      y.pCwork + y.r.encC.length < 2 ^ w ∧ y.pPwork + y.r.encP.length < 2 ^ w ∧
      y.x.hp + 23 < 2 ^ w ∧ h0 + 2 < 2 ^ w ∧ b + c1eOutSpace y + y.rem < 2 ^ w⌝ *
    l131TopOutAssn y.r y.pZList y.pMz y.pRsph y.pGws y.pSwork y.pRwork y.pVsW y.pEW y.pCwork
      y.pPwork y.pRows *
    Assn.free h0 2 * Assn.free b (c1eOutSpace y + y.rem) * $ (c1eOutCost y : ℤ)
  post := fun y args v => ⨆ (b : ℕ) (h0 : ℕ) (outPtr : ℕ) (out : List ℕ),
    ⌜args = [y.x.σ, y.x.hp, b, h0] ∧ b ≤ outPtr ∧ outPtr + out.length = v ∧
      v ≤ b + c1eOutSpace y ∧ IsLemma131Answer y.x.G y.x.p y.x.σ y.x.W out⌝ *
    Assn.list h0 [outPtr, out.length] * Assn.list outPtr out * Assn.free v y.rem * Assn.gc

end

/-- The outputs of the top as atoms, with the header written out. -/
private lemma c1e_topOut_eq {x : L131TopInput} (r : L131TopRes x)
    (pZList pMz pRsph pGws pSwork pRwork pVsW pEW pCwork pPwork pRows : ℕ) :
    l131TopOutAssn r pZList pMz pRsph pGws pSwork pRwork pVsW pEW pCwork pPwork pRows =
      Assn.list x.hp [r.zCnt, pZList, pMz, 1, pRsph, r.R_sph.encode.length, pGws,
        r.Γ_work_sph.length, r.f_e.1, r.f_ext.1, pSwork, r.S_work.encode.length, pRwork,
        r.R_work.encode.length, pVsW, r.vs_work.length, pEW, r.edges_work.length, pCwork,
        r.encC.length, pPwork, r.encP.length, pRows] *
      Assn.list pZList r.zList * Assn.list pRsph r.R_sph.encode *
      Assn.list pGws (r.Γ_work_sph.map Fin.val) * Assn.list pSwork r.S_work.encode *
      Assn.list pRwork r.R_work.encode * Assn.list pVsW r.vs_work *
      Assn.list pEW (r.edges_work.map Fin.val) *
      Assn.list pCwork (encodeCycles (List.ofFn r.C_work)) *
      Assn.list pPwork (Transaction.encode ⟨List.ofFn r.P_work⟩) * Assn.list pRows r.encR := rfl

/-- The number of cells of a rendition is at most the length of its words. -/
private lemma c1e_cells_le (R : SurfaceRendition) : R.cells.length ≤ R.encode.length := by
  obtain ⟨-, -, hRlen, -, -, -⟩ := c1e_encode_facts R
  have h : R.cells.length ≤ (R.cells.flatMap Cell.encode).length := by
    rw [List.length_flatMap]
    have : ∀ c ∈ R.cells, 1 ≤ c.encode.length := fun c _ => by
      rw [c1e_cell_encode_length]; wr_omega
    calc R.cells.length = (R.cells.map fun _ => 1).sum := by simp
      _ ≤ (R.cells.map fun c => c.encode.length).sum :=
        List.sum_le_sum (by simpa using this)
  wr_omega

set_option maxHeartbeats 2000000 in
/-- `c1eOut` meets `c1eOutSpec`, given the collapse, the cylinder words and `c1eEmit`. -/
public theorem c1eOut_meets {w : ℕ} {p : Program} {f collP cylP emitP : ℕ}
    (hproc : p.procs[f]? = some (c1eOut collP cylP emitP))
    (hcoll : Meets w p collP (l131CollapseSpec w))
    (hcyl : Meets w p cylP (l131CylSpec w))
    (hemit : Meets w p emitP ((c1eEmitSpec w).withCost fun x _ => c1eEmitCost x)) :
    Meets w p f (c1eOutSpec w) := by
  sep_enter ⟨x, r, pZList, pMz, pRsph, pGws, pSwork, pRwork, pVsW, pEW, pCwork, pPwork, pRows,
    rem⟩ with hzw hzl hRw hGw hSw hWw hVw hEw hCw hPw hHw hh0 hfit
  wr_set Y : C1eOutIn := ⟨x, r, pZList, pMz, pRsph, pGws, pSwork, pRwork, pVsW, pEW, pCwork, pPwork,
    pRows, rem⟩ with hY
  obtain ⟨hlab, hvs, hes, hR, hCyl, hall⟩ := r.hOut
  obtain ⟨T0⟩ := exists_tracedMap hR hCyl
  obtain ⟨hN0, hRoff, hχ, hcyc, hsep, hord, -⟩ := hall T0
  sep_apply c1e_topOut_eq r pZList pMz pRsph pGws pSwork pRwork pVsW pEW pCwork pPwork pRows
  rw [c1r_free_eq h0 2]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hzc hpZ hpR hlR hpG hlG hfe hfx
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpS hpW hpV hlV hpE hlE hpC hpP
  subst hzc hpZ hpR hlR hpG hlG hfe hfx hpS hpW hpV hlV hpE hlE hpC hpP
  have hpre : L131CollapsePre (Y.coll (c1eOutCyl Y + (c1eOutWords Y + rem))) :=
    ⟨hRoff, hχ, hcyc, hlab, hsep, hord, hvs, hes⟩
  have eColl : c1eOutColl Y = l131CollapseSpace ⟨x.G, r.Z, r.R_sph, r.Γ_work_sph, r.f_e, r.f_ext,
      r.vs_work, r.edges_work, c1eOutCyl Y + (c1eOutWords Y + rem)⟩ := rfl
  rw [show c1eOutSpace Y + rem = l131CollapseSpace ⟨x.G, r.Z, r.R_sph, r.Γ_work_sph, r.f_e, r.f_ext,
      r.vs_work, r.edges_work, c1eOutCyl Y + (c1eOutWords Y + rem)⟩ +
      (c1eOutCyl Y + (c1eOutWords Y + rem)) by
    simp only [c1eOutSpace]; wr_omega]
  have hcc : c1eOutCost Y = l131CollapseCost ⟨x.G, r.Z, r.R_sph, r.Γ_work_sph, r.f_e, r.f_ext,
      r.vs_work, r.edges_work, c1eOutCyl Y + (c1eOutWords Y + rem)⟩ +
      100000 * (x.σ + 1) * (Y.cylLen + 1) + 100 * c1eOutWords Y + 1000 := rfl
  sep_step from (⟨x.G, r.Z, r.R_sph, r.Γ_work_sph, r.f_e, r.f_ext, r.vs_work, r.edges_work,
    c1eOutCyl Y + (c1eOutWords Y + rem)⟩ : L131CollapseIdx)
  obtain ⟨R_coll, Γ_coll, f_e', f_ext', i₀, rfl, rfl, rfl, rfl, rfl, hi00, hpost⟩ := h_5
  sep_step; sep_step; sep_step
  have hN : ∀ T : TracedMap r.S_work r.R_work, T.IsNest hR r.C_work := fun T => (hall T).fst
  have eCyl : c1eOutCyl Y = l131CylSpace ⟨r.S_work, r.R_work, hR, hCyl, x.σ, r.C_work, r.P_work, hN,
      pS, pW, pC, pP, c1eOutWords Y + rem⟩ := rfl
  have eCylC : 100000 * (x.σ + 1) * (Y.cylLen + 1) = l131CylCost ⟨r.S_work, r.R_work, hR, hCyl,
      x.σ, r.C_work, r.P_work, hN, pS, pW, pC, pP, c1eOutWords Y + rem⟩ := rfl
  have hCw' : pC + (encodeCycles (List.ofFn r.C_work)).length < 2 ^ w := hCw
  have hPw' : pP + (Transaction.encode ⟨List.ofFn r.P_work⟩).length < 2 ^ w := hPw
  sep_step from (⟨r.S_work, r.R_work, hR, hCyl, x.σ, r.C_work, r.P_work, hN, pS, pW, pC, pP,
    c1eOutWords Y + rem⟩ : L131CylInput)
  subst hoL hi0 hyE
  obtain ⟨T, hT⟩ := h_6
  sep_step
  have hEl : (r.edges_work.map Fin.val).length = r.edges_work.length := List.length_map _
  have hWl := c1e_words_length (r.zList.take r.zCnt) i₀.1 r.vs_work (r.edges_work.map Fin.val)
    out R_coll
  have hzt : (r.zList.take r.zCnt).length = r.zCnt := by simp only [List.length_take]; wr_omega
  have hnc := c1e_cells_le R_coll
  have eSp : c1eOutSpace Y = c1eOutColl Y + (c1eOutCyl Y + c1eOutWords Y) := rfl
  have eW : c1eOutWords Y = 2 * c1eOutColl Y + 8 + r.zCnt + r.vs_work.length +
      r.edges_work.length + c1eOutCyl Y := rfl
  have hWle : (lemma131Words (r.zList.take r.zCnt) i₀.1 r.vs_work (r.edges_work.map Fin.val) out
      R_coll).length ≤ c1eOutWords Y := by wr_omega
  rw [show c1eOutWords Y + rem = (lemma131Words (r.zList.take r.zCnt) i₀.1 r.vs_work
      (r.edges_work.map Fin.val) out R_coll).length + (rem + (c1eOutWords Y -
      (lemma131Words (r.zList.take r.zCnt) i₀.1 r.vs_work (r.edges_work.map Fin.val) out
        R_coll).length)) by wr_omega]
  have eWl : (⟨r.zList, r.zCnt, i₀.1, r.vs_work, r.edges_work.map Fin.val, out, R_coll,
      rem + (c1eOutWords Y - (lemma131Words (r.zList.take r.zCnt) i₀.1 r.vs_work
        (r.edges_work.map Fin.val) out R_coll).length)⟩ : C1eEmitIn).words.length =
      (lemma131Words (r.zList.take r.zCnt) i₀.1 r.vs_work (r.edges_work.map Fin.val) out
        R_coll).length := rfl
  sep_step from (⟨r.zList, r.zCnt, i₀.1, r.vs_work, r.edges_work.map Fin.val, out, R_coll,
    rem + (c1eOutWords Y - (lemma131Words (r.zList.take r.zCnt) i₀.1 r.vs_work
      (r.edges_work.map Fin.val) out R_coll).length)⟩ : C1eEmitIn)
  sep_step
  sep_step
  subst heE
  rw [eWl]
  simp only [List.replicate_succ, List.replicate_zero, List.set_cons_zero, List.set_cons_succ,
    Nat.add_sub_cancel_left]
  sep_apply c1r_free_add (cE + out.length + (lemma131Words (r.zList.take r.zCnt) i₀.1 r.vs_work
    (r.edges_work.map Fin.val) out R_coll).length) rem (c1eOutWords Y -
      (lemma131Words (r.zList.take r.zCnt) i₀.1 r.vs_work (r.edges_work.map Fin.val) out
        R_coll).length)
  sep_run
  · simp only [hY] at hcc hWle eW ⊢
    simp only [c1eOutCost, c1eOutWords, c1eOutColl, c1eOutCyl, l131CollapseCost, l131CollapseSpace,
      l131CollapseInLen, l131CylCost, l131CylLen, c1eEmitCost, C1eEmitIn.words, C1eOutIn.coll,
      C1eOutIn.cylLen, L131TopRes.encC, L131TopRes.encP] at hWle ⊢
    wr_omega
  · rw [hT]
    exact c1e_answer r _ hzl hpost hN (fun T => (hall T).snd) T
  all_goals
    have eSp : c1eOutSpace Y = c1eOutColl Y + (c1eOutCyl Y + c1eOutWords Y) := rfl
    wr_omega

end MinorDecomp.Wall

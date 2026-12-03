module

public import MinorDecomp.Dyn.WramZetaNode
public import MinorDecomp.Dyn.WramZetaTrace1

import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic

/-!
# Per-Node `zetaDP` Traceback Config Wrappers (`WramZetaTrace2`)

Implements and verifies the `ZetaCfg`-unpacking per-node traceback wrappers used by
`zetaTraceStep` and `zetaTraceback` (`[Dyn2023, Lemma 4.23, App. A.3]`):

* `zetaMarkClEntry`: marks the vertex set `H_best.verts` of entry `best` in `pClState[u]` into
  `(pInX, pXToV, pVToX, nX)` via `zetaMarkUnique`.
* `zetaTraceNodeAppCore` & `zetaTraceNodeAppCfg`: resolves an appendix node `u ∈ App(T_pref)` via
  `tdAdhesion`, `zetaTraceApp`, `pLamIdx[u] := best`, and `zetaMarkClEntry`.
* `zetaTraceNodeOneCore` & `zetaTraceNodeOneCfg`: resolves a 1-child prefix node `u` via
  `tdAdhesion` and `zetaTraceOne`, writing `pSelIdx[y] := iy`.
* `zetaTraceNodeTwoCore` & `zetaTraceNodeTwoCfg`: resolves a 2-child prefix node `u` via
  `tdAdhesion` and `zetaTraceTwo` (using `pCand` as the 2-word output buffer), writing
  `pSelIdx[y] := iy` and `pSelIdx[z] := iz`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

/-! ## Section 1: Appendix Entry Vertex Marking (`zetaMarkClEntry`) -/

section ZetaTraceAppWrap

/-- Marks the sorted vertex list of entry `best` inside `pClState[u]` into `(pInX, pXToV, pVToX, nX)`. -/
wram_def zetaMarkClEntry (markP : ℕ) (pClState, S_cl, E, u, best, pInX, pXToV, pVToX, nX) {
  pEntry := pClState + u * S_cl + 1 + best * E
  kH := mem[pEntry + 1]
  nXOut := markP(pEntry + 2, kH, pInX, pXToV, pVToX, nX)
  return nXOut
}

structure ZetaMarkClEntryIn where
  c : ℕ
  ell : ℕ
  cap : ℕ
  u : ℕ
  best : ℕ
  n : ℕ
  clStateFlat : List ℕ
  X : Finset ℕ
  R : ClosureState
  qs : List (ℕ × FinGraph)
  inX : List ℕ
  xToV : List ℕ
  vToX : List ℕ
  S : Finset ℕ

def ZetaMarkClEntryIn.Pre (ws : ℕ) (d : ZetaMarkClEntryIn) : Prop :=
  d.u < d.cap ∧
  d.clStateFlat.length = d.cap * clStateRowWords d.c d.ell ∧
  d.X.card ≤ d.ell + 1 ∧
  ClStateRep d.c d.ell d.X d.qs d.R ∧
  (flatRow d.clStateFlat (clStateRowWords d.c d.ell) d.u).getD 0 0 = d.qs.length ∧
  ((flatRow d.clStateFlat (clStateRowWords d.c d.ell) d.u).drop 1).take
      (d.qs.length * clEntryWords d.c d.ell) = encodeClState d.c d.ell d.qs ∧
  d.best < d.qs.length ∧
  MarkSetRep d.n d.inX d.xToV d.vToX d.S ∧
  (∀ q ∈ d.qs, ∀ v ∈ q.2.verts, v < d.n) ∧
  d.cap * clStateRowWords d.c d.ell + d.n + clMaxVerts d.c d.ell + 64 < 2 ^ ws

def zetaMarkClEntrySpec (ws : ℕ) : Spec ZetaMarkClEntryIn where
  pre := fun d args =>
    ⨆ (pClState : ℕ) (pInX : ℕ) (pXToV : ℕ) (pVToX : ℕ),
      ⌜args = [pClState, clStateRowWords d.c d.ell, clEntryWords d.c d.ell,
          d.u, d.best, pInX, pXToV, pVToX, d.xToV.length] ∧ d.Pre ws⌝ *
      Assn.list pClState d.clStateFlat *
      Assn.list pInX d.inX *
      Assn.list pXToV d.xToV *
      Assn.block (pXToV + d.xToV.length) (d.n - d.xToV.length) *
      Assn.list pVToX d.vToX
  post := fun d args nXOut =>
    ⨆ (pClState : ℕ) (pInX : ℕ) (pXToV : ℕ) (pVToX : ℕ)
      (inX' : List ℕ) (xToV' : List ℕ) (vToX' : List ℕ),
      ⌜args = [pClState, clStateRowWords d.c d.ell, clEntryWords d.c d.ell,
          d.u, d.best, pInX, pXToV, pVToX, d.xToV.length] ∧
        nXOut = xToV'.length ∧
        ∀ hlt : d.best < d.qs.length,
          MarkSetRep d.n inX' xToV' vToX' (d.S ∪ (d.qs[d.best]'hlt).2.verts)⌝ *
      Assn.list pClState d.clStateFlat *
      Assn.list pInX inX' *
      Assn.list pXToV xToV' *
      Assn.block (pXToV + xToV'.length) (d.n - xToV'.length) *
      Assn.list pVToX vToX'

private lemma clState_focus_entry {c ell cap u best : ℕ} {X : Finset ℕ} {R : ClosureState}
    {clStateFlat : List ℕ} {qs : List (ℕ × FinGraph)} (pClState : ℕ)
    (hu : u < cap) (hcllen : clStateFlat.length = cap * clStateRowWords c ell)
    (hXleB : X.card ≤ ell + 1) (hqs_rep : ClStateRep c ell X qs R)
    (h0 : (flatRow clStateFlat (clStateRowWords c ell) u).getD 0 0 = qs.length)
    (htake : ((flatRow clStateFlat (clStateRowWords c ell) u).drop 1).take
      (qs.length * clEntryWords c ell) = encodeClState c ell qs)
    (hbest_lt : best < qs.length) :
    let Scl := clStateRowWords c ell
    let E := clEntryWords c ell
    let pE := pClState + u * Scl + 1 + best * E
    let q := qs[best]'hbest_lt
    ∃ F : Assn,
      Assn.list pClState clStateFlat =
        flatFrameAtom F * Assn.list pE [q.1, q.2.verts.card] * Assn.list (pE + 2) (q.2.verts.sort (· ≤ ·)) := by
  intro Scl E pE q
  have hScl_pos : 2 ≤ Scl := clStateRowWords_ge_two c ell
  have hcard_all : ∀ p ∈ qs, p.2.verts.card ≤ clMaxVerts c ell :=
    fun p hp => clEntryValid_card_le hXleB (hqs_rep.2.2 p hp)
  have hq_card : q.2.verts.card ≤ clMaxVerts c ell := hcard_all q (List.getElem_mem hbest_lt)
  have henc_len : (encodeClState c ell qs).length = qs.length * E := encodeClState_length hcard_all
  have hrow_eq : flatRow clStateFlat Scl u =
      [qs.length] ++ encodeClState c ell qs ++
      ((flatRow clStateFlat Scl u).drop 1).drop (qs.length * E) := by
    have hrow_pos : 0 < (flatRow clStateFlat Scl u).length := by rw [flatRow_length hcllen hu]; wr_omega
    have h1 : flatRow clStateFlat Scl u =
        [(flatRow clStateFlat Scl u).getD 0 0] ++ (flatRow clStateFlat Scl u).drop 1 := by
      cases h : flatRow clStateFlat Scl u with
      | nil => simp [h] at hrow_pos
      | cons a tl => simp
    rw [h0] at h1
    conv_lhs => rw [h1, ← List.take_append_drop (qs.length * E) ((flatRow clStateFlat Scl u).drop 1), htake]
    simp
  have hrow_split : Assn.list (pClState + u * Scl) (flatRow clStateFlat Scl u) =
      Assn.list (pClState + u * Scl) [qs.length] *
      Assn.list (pClState + u * Scl + 1) (encodeClState c ell qs) *
      Assn.list (pClState + u * Scl + 1 + qs.length * E)
        (((flatRow clStateFlat Scl u).drop 1).drop (qs.length * E)) := by
    conv_lhs => rw [hrow_eq]
    rw [Assn.list_append, Assn.list_append, List.length_append, List.length_singleton, henc_len]
    congr 2; wr_omega
  have hfull := assn_flat_split_row pClState hcllen hu
  rw [hrow_split, assn_encodeClState_split_at (pClState + u * Scl + 1) hXleB hqs_rep.2.2 hbest_lt,
      assn_encodeClEntry_split pE hq_card] at hfull
  refine ⟨Assn.list pClState (clStateFlat.take (u * Scl)) *
      Assn.list (pClState + u * Scl) [qs.length] *
      Assn.list (pClState + u * Scl + 1) (encodeClState c ell (qs.take best)) *
      Assn.list (pE + 2 + q.2.verts.card) (List.replicate (clMaxVerts c ell - q.2.verts.card) 0) *
      Assn.list (pE + 2 + clMaxVerts c ell) (encodeClAdj (clMaxVerts c ell) q.2) *
      Assn.list (pClState + u * Scl + 1 + (best + 1) * E) (encodeClState c ell (qs.drop (best + 1))) *
      Assn.list (pClState + u * Scl + 1 + qs.length * E) (((flatRow clStateFlat Scl u).drop 1).drop (qs.length * E)) *
      Assn.list (pClState + (u + 1) * Scl) (clStateFlat.drop ((u + 1) * Scl)), ?_⟩
  rw [flatFrameAtom_def, hfull]; ac_rfl

theorem zetaMarkClEntry_meets {ws : ℕ} {prog : Program} {f markP : ℕ} {Tmark : ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaMarkClEntry markP))
    (hmark : Meets ws prog markP ((zetaMarkUniqueSpec ws).withCost fun d _ => Tmark d.vs.length))
    (hmark_mono : ∀ a b, a ≤ b → Tmark a ≤ Tmark b) :
    Meets ws prog f ((zetaMarkClEntrySpec ws).withCost fun d _ =>
      Tmark (clMaxVerts d.c d.ell) + 80) := by
  sep_enter d with hpre
  rcases hpre with ⟨hu, hcllen, hXleB, hqs_rep, h0, htake, hbest_lt, hmark_rep, hvn, hws⟩
  sep_words
  wr_set Scl := clStateRowWords d.c d.ell
  wr_set E := clEntryWords d.c d.ell
  wr_set q := d.qs[d.best]'hbest_lt
  have hScl_pos : 2 ≤ Scl := clStateRowWords_ge_two d.c d.ell
  have hE_pos : 1 ≤ E := clEntryWords_pos d.c d.ell
  have hq_card : q.2.verts.card ≤ clMaxVerts d.c d.ell :=
    clEntryValid_card_le hXleB (hqs_rep.2.2 q (List.getElem_mem hbest_lt))
  have hcap_pos : 1 ≤ d.cap := by wr_omega
  have hpCl_end : pClState + d.cap * Scl ≤ 2 ^ ws := by
    have := ‹d.clStateFlat ≠ [] → pClState + d.clStateFlat.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hcllen]; exact Nat.mul_pos hcap_pos (by wr_omega)))
    rwa [hcllen] at this
  have hqlen_le : d.qs.length ≤ clMaxStates d.c d.ell := clStateRep_length_le hXleB hqs_rep
  have hScl_def : Scl = 1 + clMaxStates d.c d.ell * E := rfl
  have hE_def : E = 2 + clMaxVerts d.c d.ell + clMaxVerts d.c d.ell * clMaxVerts d.c d.ell := rfl
  have huScl_lt : (d.u + 1) * Scl ≤ d.cap * Scl := Nat.mul_le_mul_right Scl hu
  have hbestE_lt : (d.best + 1) * E ≤ d.qs.length * E := Nat.mul_le_mul_right E hbest_lt
  have hqE_le : d.qs.length * E ≤ clMaxStates d.c d.ell * E := Nat.mul_le_mul_right E hqlen_le
  have hpEntry_end : pClState + d.u * Scl + 1 + d.best * E + E ≤ 2 ^ ws := by
    have h1 : d.u * Scl + Scl = (d.u + 1) * Scl := by ring
    have h2 : d.best * E + E = (d.best + 1) * E := by ring
    wr_omega
  have huScl_ws : d.u * Scl < 2 ^ ws := by
    have : d.u * Scl + Scl = (d.u + 1) * Scl := by ring
    wr_omega
  have hbestE_ws : d.best * E < 2 ^ ws := by
    have : d.best * E + E = (d.best + 1) * E := by ring
    wr_omega
  have hpEntry_ws : pClState + d.u * Scl + 1 + d.best * E < 2 ^ ws := by wr_omega
  have hpEntry2_ws : pClState + d.u * Scl + 1 + d.best * E + 2 < 2 ^ ws := by
    have : 1 ≤ clMaxVerts d.c d.ell := by unfold clMaxVerts; wr_omega
    wr_omega
  obtain ⟨F, hF⟩ := clState_focus_entry pClState hu hcllen hXleB hqs_rep h0 htake hbest_lt
  have hvs_len : (d.qs[d.best]'hbest_lt).2.verts.card = (q.2.verts.sort (· ≤ ·)).length :=
    (Finset.length_sort _).symm
  have hvs_lt : ∀ v ∈ q.2.verts.sort (· ≤ ·), v < d.n := fun v hv =>
    hvn q (List.getElem_mem hbest_lt) v ((Finset.mem_sort (· ≤ ·)).mp hv)
  have hT_le : (Tmark (q.2.verts.sort (· ≤ ·)).length : ℤ) ≤ Tmark (clMaxVerts d.c d.ell) := by
    rw [← hvs_len]; exact Nat.cast_le.mpr (hmark_mono _ _ hq_card)
  have hws_mark : d.n + (q.2.verts.sort (· ≤ ·)).length + 32 < 2 ^ ws := by
    dsimp only [q] at hq_card; wr_omega
  clear hqlen_le hScl_def hE_def huScl_lt hbestE_lt hqE_le hpCl_end h0 htake hqs_rep hXleB hvn hws
  sep_step -- pEntry := pClState + u * S_cl + 1 + best * E
  subst pEntry
  sep_apply hF
  sep_step -- kH := mem[pEntry + 1]
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hkH
  subst kH
  sep_step from (⟨d.n, q.2.verts.sort (· ≤ ·), d.inX, d.xToV, d.vToX, d.S⟩ : ZetaMarkUniqueIn)
  sep_apply hF.symm
  have htoF : (q.2.verts.sort (· ≤ ·)).toFinset = q.2.verts := by
    ext v; rw [List.mem_toFinset, Finset.mem_sort]
  have hmark' : ∀ hlt : d.best < d.qs.length,
      MarkSetRep d.n inX' xToV' vToX' (d.S ∪ (d.qs[d.best]'hlt).2.verts) := fun _ => by
    rwa [htoF] at ‹MarkSetRep d.n inX' xToV' vToX' (d.S ∪ (q.2.verts.sort (· ≤ ·)).toFinset)›
  sep_step -- return nXOut

/-! ## Section 2: Appendix Node Traceback (`zetaTraceNodeAppCore` & `zetaTraceNodeAppCfg`) -/

/-- Core appendix traceback step: given precomputed `adh(u)` at `pAdhX` (`kX` vertices), calls
`zetaTraceApp`, stores `pLamIdx[u] := best`, and returns `best`. -/
wram_def zetaTraceNodeAppCore (traceAppP : ℕ)
    (tw, W, c, ell, tabCap, Z, qW, E, S_cl, L,
     pDep, pClState, pTabs, pSelIdx, pLamIdx,
     pAdhX, kX, pWOut, pQOut, pEvalScr, pInsScr, u) {
  depU := mem[pDep + u]
  eIdx := mem[pSelIdx + u]
  pClRow := pClState + u * S_cl
  pTarget := pTabs + u * (tabCap * Z) + eIdx * Z
  best := traceAppP(tw, W, c, ell, E, qW, L, pClRow, pAdhX, kX, depU, pTarget,
    pWOut, pQOut, pEvalScr, pInsScr)
  mem[pLamIdx + u] := best
  return best
}

/-- Config-unpacking appendix traceback wrapper: computes `adh(u)`, calls `zetaTraceNodeAppCore`,
and marks `H_best.verts` via `zetaMarkClEntry`, returning the updated `nX`. -/
wram_def zetaTraceNodeAppCfg (adhP appCoreP markClP : ℕ)
    (pCfg, pTabs, pSelIdx, pLamIdx, pInX, pXToV, pVToX, pScr, u, nX) {
  tw := mem[pCfg]
  W := mem[pCfg + 1]
  c := mem[pCfg + 2]
  ell := mem[pCfg + 3]
  cap := mem[pCfg + 4]
  tabCap := mem[pCfg + 5]
  Z := mem[pCfg + 6]
  qW := mem[pCfg + 8]
  E := mem[pCfg + 9]
  S_cl := mem[pCfg + 10]
  capOutQ := mem[pCfg + 11]
  evalScrW := mem[pCfg + 12]
  pPar := mem[pCfg + 13]
  pBagLen := mem[pCfg + 16]
  pBag := mem[pCfg + 17]
  pDep := mem[pCfg + 19]
  pClState := mem[pCfg + 20]
  B := ell + 1
  pAdhX := pScr
  pWOut := pScr + 3 * B
  pQOut := pWOut + B * B
  pEvalScr := pQOut + capOutQ + Z
  pInsScr := pEvalScr + evalScrW
  kX := adhP(pPar, pBagLen, pBag, cap, B, u, pAdhX)
  best := appCoreP(tw, W, c, ell, tabCap, Z, qW, E, S_cl, cap + 1,
    pDep, pClState, pTabs, pSelIdx, pLamIdx,
    pAdhX, kX, pWOut, pQOut, pEvalScr, pInsScr, u)
  nXOut := markClP(pClState, S_cl, E, u, best, pInX, pXToV, pVToX, nX)
  return nXOut
}

structure ZetaTraceNodeAppIn where
  cfg : ZetaCfg
  u : ℕ
  n : ℕ
  parList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  depList : List ℕ
  clStateFlat : List ℕ
  tabsFlat : List ℕ
  selIdx : List ℕ
  lamIdx : List ℕ
  inX : List ℕ
  xToV : List ℕ
  vToX : List ℕ
  S : Finset ℕ
  bu : Finset ℕ
  bp : Finset ℕ
  R : ClosureState
  esU : List (ZetaEntry cfg.tw cfg.W)

def ZetaTraceNodeAppIn.Pre (ws : ℕ) (d : ZetaTraceNodeAppIn) : Prop :=
  let B := d.cfg.ell + 1
  let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.bu ∩ d.bp
  let eIdx := d.selIdx.getD d.u 0
  d.cfg.DimsValid ∧
  d.u < d.cfg.cap ∧
  d.parList.length = d.cfg.cap ∧ d.blList.length = d.cfg.cap ∧
  d.bagFlat.length = d.cfg.cap * B ∧ d.depList.length = d.cfg.cap ∧
  d.clStateFlat.length = d.cfg.cap * d.cfg.clRowW ∧
  d.tabsFlat.length = d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) ∧
  d.selIdx.length = d.cfg.cap ∧ d.lamIdx.length = d.cfg.cap ∧
  d.parList.getD d.u d.cfg.cap ≤ d.cfg.cap ∧
  (d.parList.getD d.u d.cfg.cap < d.cfg.cap →
    d.parList.getD d.u d.cfg.cap ≠ d.u ∧
    d.blList.getD d.u 0 = d.bu.card ∧ d.bu.card ≤ B ∧
    flatRow d.bagFlat B d.u = encodeBagRow B d.bu ∧
    d.blList.getD (d.parList.getD d.u d.cfg.cap) 0 = d.bp.card ∧ d.bp.card ≤ B ∧
    flatRow d.bagFlat B (d.parList.getD d.u d.cfg.cap) = encodeBagRow B d.bp) ∧
  clMaxVerts d.cfg.c d.cfg.ell ≤ d.cfg.W + 1 ∧
  clStateRowRep d.cfg.c d.cfg.ell X d.R (flatRow d.clStateFlat d.cfg.clRowW d.u) ∧
  (∀ p ∈ d.R, p.1 + d.depList.getD d.u 0 * (p.2.verts.card - X.card) < 2 ^ ws) ∧
  d.esU.length ≤ d.cfg.tabCap ∧
  (flatRow d.tabsFlat (d.cfg.tabCap * d.cfg.Z) d.u).take (d.esU.length * d.cfg.Z) =
    encodeZetaTable (d.cfg.cap + 1) d.cfg.tw d.cfg.W d.cfg.ell X d.esU ∧
  (∃ he : eIdx < d.esU.length,
    (d.esU[eIdx]'he).2.2.1 ⊆ pairFinset X ∧
    ∃ q ∈ d.R, ZetaAppMatch d.cfg.tw d.cfg.W (d.depList.getD d.u 0) X q (d.esU[eIdx]'he)) ∧
  MarkSetRep d.n d.inX d.xToV d.vToX d.S ∧
  (∀ p ∈ d.R, ∀ v ∈ p.2.verts, v < d.n) ∧
  d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) + d.cfg.cap * d.cfg.clRowW + d.cfg.cap * (B * B) +
    zetaCfgScrWords d.cfg + (d.cfg.c + d.cfg.ell + 1) * (d.cfg.c + d.cfg.ell + 1) +
    d.n + 512 < 2 ^ ws

def ZetaTraceNodeAppIn.CorePost (d : ZetaTraceNodeAppIn) (best : ℕ) : Prop :=
  let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.bu ∩ d.bp
  let eIdx := d.selIdx.getD d.u 0
  ∃ qs : List (ℕ × FinGraph),
    ClStateRep d.cfg.c d.cfg.ell X qs d.R ∧
    (flatRow d.clStateFlat d.cfg.clRowW d.u).getD 0 0 = qs.length ∧
    ((flatRow d.clStateFlat d.cfg.clRowW d.u).drop 1).take (qs.length * d.cfg.E) =
      encodeClState d.cfg.c d.cfg.ell qs ∧
    ∃ hlt : best < qs.length,
      ∀ he : eIdx < d.esU.length,
        ZetaAppMatch d.cfg.tw d.cfg.W (d.depList.getD d.u 0) X (qs[best]'hlt) (d.esU[eIdx]'he)

noncomputable def zetaTraceNodeAppCoreSpec (ws : ℕ) : Spec ZetaTraceNodeAppIn where
  pre := fun d args =>
    ⨆ (pTabs : ℕ) (pSelIdx : ℕ) (pLamIdx : ℕ) (pAdhX : ℕ) (pWOut : ℕ) (pQOut : ℕ)
      (pEvalScr : ℕ) (pInsScr : ℕ),
      let B := d.cfg.ell + 1
      let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.bu ∩ d.bp
      ⌜args = [d.cfg.tw, d.cfg.W, d.cfg.c, d.cfg.ell, d.cfg.tabCap, d.cfg.Z, d.cfg.qW,
          d.cfg.E, d.cfg.clRowW, d.cfg.cap + 1, d.cfg.pDep, d.cfg.pClState,
          pTabs, pSelIdx, pLamIdx, pAdhX, X.card, pWOut, pQOut, pEvalScr, pInsScr, d.u] ∧
        pInsScr + d.cfg.insScrW < 2 ^ ws ∧ d.Pre ws⌝ *
      Assn.list d.cfg.pDep d.depList *
      Assn.list d.cfg.pClState d.clStateFlat *
      Assn.list pTabs d.tabsFlat *
      Assn.list pSelIdx d.selIdx *
      Assn.list pLamIdx d.lamIdx *
      Assn.list pAdhX (X.sort (· ≤ ·)) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.cfg.capOut * d.cfg.qW) *
      Assn.block pEvalScr d.cfg.evalScrW *
      Assn.block pInsScr d.cfg.insScrW
  post := fun d args best =>
    ⨆ (pTabs : ℕ) (pSelIdx : ℕ) (pLamIdx : ℕ) (pAdhX : ℕ) (pWOut : ℕ) (pQOut : ℕ)
      (pEvalScr : ℕ) (pInsScr : ℕ),
      let B := d.cfg.ell + 1
      let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.bu ∩ d.bp
      ⌜args = [d.cfg.tw, d.cfg.W, d.cfg.c, d.cfg.ell, d.cfg.tabCap, d.cfg.Z, d.cfg.qW,
          d.cfg.E, d.cfg.clRowW, d.cfg.cap + 1, d.cfg.pDep, d.cfg.pClState,
          pTabs, pSelIdx, pLamIdx, pAdhX, X.card, pWOut, pQOut, pEvalScr, pInsScr, d.u] ∧ d.CorePost best⌝ *
      Assn.list d.cfg.pDep d.depList *
      Assn.list d.cfg.pClState d.clStateFlat *
      Assn.list pTabs d.tabsFlat *
      Assn.list pSelIdx d.selIdx *
      Assn.list pLamIdx (d.lamIdx.set d.u best) *
      Assn.list pAdhX (X.sort (· ≤ ·)) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.cfg.capOut * d.cfg.qW) *
      Assn.block pEvalScr d.cfg.evalScrW *
      Assn.block pInsScr d.cfg.insScrW

noncomputable def zetaTraceNodeAppSpec (ws : ℕ) : Spec ZetaTraceNodeAppIn where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pSelIdx : ℕ) (pLamIdx : ℕ)
      (pInX : ℕ) (pXToV : ℕ) (pVToX : ℕ) (pScr : ℕ),
      ⌜args = [pCfg, pTabs, pSelIdx, pLamIdx, pInX, pXToV, pVToX, pScr, d.u, d.xToV.length] ∧
        pScr + zetaCfgScrWords d.cfg < 2 ^ ws ∧ d.Pre ws⌝ *
      Assn.list pCfg (encodeZetaCfg d.cfg) *
      Assn.list d.cfg.pPar d.parList *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pDep d.depList *
      Assn.list d.cfg.pClState d.clStateFlat *
      Assn.list pTabs d.tabsFlat *
      Assn.list pSelIdx d.selIdx *
      Assn.list pLamIdx d.lamIdx *
      Assn.list pInX d.inX *
      Assn.list pXToV d.xToV *
      Assn.block (pXToV + d.xToV.length) (d.n - d.xToV.length) *
      Assn.list pVToX d.vToX *
      Assn.block pScr (zetaCfgScrWords d.cfg)
  post := fun d args nXOut =>
    ⨆ (pCfg : ℕ) (pTabs : ℕ) (pSelIdx : ℕ) (pLamIdx : ℕ)
      (pInX : ℕ) (pXToV : ℕ) (pVToX : ℕ) (pScr : ℕ)
      (best : ℕ) (inX' : List ℕ) (xToV' : List ℕ) (vToX' : List ℕ),
      let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.bu ∩ d.bp
      let eIdx := d.selIdx.getD d.u 0
      ⌜args = [pCfg, pTabs, pSelIdx, pLamIdx, pInX, pXToV, pVToX, pScr, d.u, d.xToV.length] ∧
        nXOut = xToV'.length ∧
        ∃ qs : List (ℕ × FinGraph),
          ClStateRep d.cfg.c d.cfg.ell X qs d.R ∧
          (flatRow d.clStateFlat d.cfg.clRowW d.u).getD 0 0 = qs.length ∧
          ((flatRow d.clStateFlat d.cfg.clRowW d.u).drop 1).take (qs.length * d.cfg.E) =
            encodeClState d.cfg.c d.cfg.ell qs ∧
          ∃ hlt : best < qs.length,
            MarkSetRep d.n inX' xToV' vToX' (d.S ∪ (qs[best]'hlt).2.verts) ∧
            ∀ he : eIdx < d.esU.length,
              ZetaAppMatch d.cfg.tw d.cfg.W (d.depList.getD d.u 0) X (qs[best]'hlt) (d.esU[eIdx]'he)⌝ *
      Assn.list pCfg (encodeZetaCfg d.cfg) *
      Assn.list d.cfg.pPar d.parList *
      Assn.list d.cfg.pBagLen d.blList *
      Assn.list d.cfg.pBag d.bagFlat *
      Assn.list d.cfg.pDep d.depList *
      Assn.list d.cfg.pClState d.clStateFlat *
      Assn.list pTabs d.tabsFlat *
      Assn.list pSelIdx d.selIdx *
      Assn.list pLamIdx (d.lamIdx.set d.u best) *
      Assn.list pInX inX' *
      Assn.list pXToV xToV' *
      Assn.block (pXToV + xToV'.length) (d.n - xToV'.length) *
      Assn.list pVToX vToX' *
      Assn.block pScr (zetaCfgScrWords d.cfg)

lemma flat_focus_row {l : List ℕ} {cap S u : ℕ} (p : ℕ)
    (hlen : l.length = cap * S) (hu : u < cap) :
    ∃ F : Assn, Assn.list p l = flatFrameAtom F * Assn.list (p + u * S) (flatRow l S u) := by
  have h := assn_flat_split_row p hlen hu
  refine ⟨Assn.list p (l.take (u * S)) * Assn.list (p + (u + 1) * S) (l.drop ((u + 1) * S)), ?_⟩
  rw [flatFrameAtom_def, h]; ac_rfl

lemma tabs_focus_target_entry {L tw W ell cap tabCap Z u eIdx : ℕ} {X : Finset ℕ}
    {tabsFlat : List ℕ} {esU : List (ZetaEntry tw W)} (pTabs : ℕ)
    (hZeq : Z = zetaEntryWords tw W ell)
    (htablen : tabsFlat.length = cap * (tabCap * Z)) (hu : u < cap)
    (htake : (flatRow tabsFlat (tabCap * Z) u).take (esU.length * Z) =
        encodeZetaTable L tw W ell X esU)
    (heIdx : eIdx < esU.length) :
    ∃ F : Assn,
      Assn.list pTabs tabsFlat =
        flatFrameAtom F * Assn.list (pTabs + u * (tabCap * Z) + eIdx * Z)
          (encodeZetaEntry L tw W ell X (esU[eIdx]'heIdx)) := by
  subst hZeq
  have h := assn_flat_split_row pTabs htablen hu
  rw [assn_zeta_row_split (pTabs + u * (tabCap * zetaEntryWords tw W ell)) X esU _ htake,
      assn_encodeZetaTable_split_at (pTabs + u * (tabCap * zetaEntryWords tw W ell)) heIdx] at h
  refine ⟨Assn.list pTabs (tabsFlat.take (u * (tabCap * zetaEntryWords tw W ell))) *
      Assn.list (pTabs + u * (tabCap * zetaEntryWords tw W ell))
          (encodeZetaTable L tw W ell X (esU.take eIdx)) *
      Assn.list
          (pTabs + u * (tabCap * zetaEntryWords tw W ell) + (eIdx + 1) * zetaEntryWords tw W ell)
              (encodeZetaTable L tw W ell X (esU.drop (eIdx + 1))) *
      Assn.list (pTabs + u * (tabCap * zetaEntryWords tw W ell) + esU.length * zetaEntryWords tw W ell) ((flatRow tabsFlat (tabCap * zetaEntryWords tw W ell) u).drop (esU.length * zetaEntryWords tw W ell)) *
      Assn.list (pTabs + (u + 1) * (tabCap * zetaEntryWords tw W ell)) (tabsFlat.drop ((u + 1) * (tabCap * zetaEntryWords tw W ell))), ?_⟩
  rw [flatFrameAtom_def, h]; ac_rfl

private lemma zetaTraceNodeAppCore_arith {ws : ℕ} (d : ZetaTraceNodeAppIn) (pTabs : ℕ)
    (hdims : d.cfg.DimsValid) (hu : d.u < d.cfg.cap)
    (hpar_le : d.parList.getD d.u d.cfg.cap ≤ d.cfg.cap)
    (hpar_data : d.parList.getD d.u d.cfg.cap < d.cfg.cap →
      d.parList.getD d.u d.cfg.cap ≠ d.u ∧
      d.blList.getD d.u 0 = d.bu.card ∧ d.bu.card ≤ d.cfg.ell + 1 ∧
      flatRow d.bagFlat (d.cfg.ell + 1) d.u = encodeBagRow (d.cfg.ell + 1) d.bu ∧
      d.blList.getD (d.parList.getD d.u d.cfg.cap) 0 = d.bp.card ∧ d.bp.card ≤ d.cfg.ell + 1 ∧
      flatRow d.bagFlat (d.cfg.ell + 1) (d.parList.getD d.u d.cfg.cap) = encodeBagRow (d.cfg.ell + 1) d.bp)
    (hesU_cap : d.esU.length ≤ d.cfg.tabCap) (heIdx_lt : d.selIdx.getD d.u 0 < d.esU.length)
    (hws : d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) + d.cfg.cap * d.cfg.clRowW +
      d.cfg.cap * ((d.cfg.ell + 1) * (d.cfg.ell + 1)) + zetaCfgScrWords d.cfg +
      (d.cfg.c + d.cfg.ell + 1) * (d.cfg.c + d.cfg.ell + 1) + d.n + 512 < 2 ^ ws)
    (hpTabs_end : pTabs + d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) ≤ 2 ^ ws) :
    let B := d.cfg.ell + 1
    let X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.bu ∩ d.bp
    let eIdx := d.selIdx.getD d.u 0
    1 ≤ d.cfg.cap ∧ 0 < d.cfg.Z ∧ 0 < d.cfg.clRowW ∧ 1 ≤ d.cfg.tabCap ∧
    pTabs + d.u * (d.cfg.tabCap * d.cfg.Z) + eIdx * d.cfg.Z < 2 ^ ws ∧
    X.card ≤ B ∧
    d.cfg.cap * B + 2 * B + 32 < 2 ^ ws ∧
    d.cfg.clRowW + d.cfg.capOut * d.cfg.qW + d.cfg.evalScrW + d.cfg.insScrW +
      d.cfg.Z + B * B + 256 < 2 ^ ws ∧
    B < 2 ^ ws ∧
    d.u * d.cfg.clRowW < 2 ^ ws ∧
    d.cfg.tabCap * d.cfg.Z < 2 ^ ws ∧
    d.u * (d.cfg.tabCap * d.cfg.Z) < 2 ^ ws ∧
    eIdx * d.cfg.Z < 2 ^ ws := by
  intro B X eIdx
  have hcap_pos : 1 ≤ d.cfg.cap := by wr_omega
  have hZ_pos : 0 < d.cfg.Z := by rw [hdims.1]; unfold zetaEntryWords; wr_omega
  have hScl_pos : 0 < d.cfg.clRowW := by rw [hdims.2.2.2.1]; have := clStateRowWords_ge_two d.cfg.c d.cfg.ell; wr_omega
  have hcapTab_pos : 1 ≤ d.cfg.tabCap := le_trans (by
    unfold zetaMaxEntries
    exact Nat.mul_pos (Nat.two_pow_pos _) (bkMaxStates_pos _ _)) hdims.2.2.2.2.2.2.2
  have hB_le_BB : B ≤ B * B := Nat.le_mul_self B
  have hcapB_le : d.cfg.cap * B ≤ d.cfg.cap * (B * B) := Nat.mul_le_mul_left d.cfg.cap hB_le_BB
  have htab_le : d.cfg.tabCap * d.cfg.Z ≤ d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) := by
    simpa using Nat.mul_le_mul_right (d.cfg.tabCap * d.cfg.Z) hcap_pos
  have hScl_le : d.cfg.clRowW ≤ d.cfg.cap * d.cfg.clRowW := by
    simpa using Nat.mul_le_mul_right d.cfg.clRowW hcap_pos
  have huScl_lt : d.u * d.cfg.clRowW < d.cfg.cap * d.cfg.clRowW := Nat.mul_lt_mul_of_pos_right hu hScl_pos
  have huTab_end : (d.u + 1) * (d.cfg.tabCap * d.cfg.Z) ≤ d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) :=
    Nat.mul_le_mul_right _ hu
  have heIdx_Z_lt : eIdx * d.cfg.Z < d.cfg.tabCap * d.cfg.Z :=
    Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le heIdx_lt hesU_cap) hZ_pos
  have h1 : d.u * (d.cfg.tabCap * d.cfg.Z) + d.cfg.tabCap * d.cfg.Z = (d.u + 1) * (d.cfg.tabCap * d.cfg.Z) := by ring
  have hXleB : X.card ≤ B := by
    dsimp only [X]; split_ifs with h
    · simp
    · exact le_trans (Finset.card_le_card Finset.inter_subset_left) (hpar_data (by wr_omega)).2.2.1
  unfold zetaCfgScrWords at hws
  dsimp only [B] at hcapB_le hws ⊢
  refine ⟨hcap_pos, hZ_pos, hScl_pos, hcapTab_pos, by wr_omega, hXleB, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

theorem zetaTraceNodeAppCore_meets {ws : ℕ} {prog : Program} {f traceAppP : ℕ}
    {TtrApp : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaTraceNodeAppCore traceAppP))
    (htr : Meets ws prog traceAppP ((zetaTraceAppSpec ws).withCost fun d _ =>
      TtrApp d.tw d.W d.c d.ell)) :
    Meets ws prog f ((zetaTraceNodeAppCoreSpec ws).withCost fun d _ =>
      TtrApp d.cfg.tw d.cfg.W d.cfg.c d.cfg.ell + 120) := by
  sep_enter d with hpIns_ws hpre
  rcases hpre with ⟨hdims, hu, _, _, _, hdeplen, hcllen, htablen, hsellen, hlamlen,
    hpar_le, hpar_data, hrest⟩
  have hws : d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) + d.cfg.cap * d.cfg.clRowW +
      d.cfg.cap * ((d.cfg.ell + 1) * (d.cfg.ell + 1)) + zetaCfgScrWords d.cfg +
      (d.cfg.c + d.cfg.ell + 1) * (d.cfg.c + d.cfg.ell + 1) + d.n + 512 < 2 ^ ws := hrest.2.2.2.2.2.2.2.2
  have hesU_cap : d.esU.length ≤ d.cfg.tabCap := hrest.2.2.2.1
  have heIdx_lt : d.selIdx.getD d.u 0 < d.esU.length := hrest.2.2.2.2.2.1.1
  sep_words
  wr_set B := d.cfg.ell + 1
  wr_set X : Finset ℕ := if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.bu ∩ d.bp
  wr_set eIdx := d.selIdx.getD d.u 0
  have hcap_pos : 1 ≤ d.cfg.cap := by wr_omega
  have hZ_pos : 0 < d.cfg.Z := by rw [hdims.1]; unfold zetaEntryWords; wr_omega
  have hScl_pos : 0 < d.cfg.clRowW := by rw [hdims.2.2.2.1]; have := clStateRowWords_ge_two d.cfg.c d.cfg.ell; wr_omega
  have hcapTab_pos : 1 ≤ d.cfg.tabCap := le_trans (by
    unfold zetaMaxEntries
    exact Nat.mul_pos (Nat.two_pow_pos _) (bkMaxStates_pos _ _)) hdims.2.2.2.2.2.2.2
  have hpDep_u : d.cfg.pDep + d.u < 2 ^ ws := by
    have := ‹d.depList ≠ [] → d.cfg.pDep + d.depList.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpSel_u : pSelIdx + d.u < 2 ^ ws := by
    have := ‹d.selIdx ≠ [] → pSelIdx + d.selIdx.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpLam_u : pLamIdx + d.u < 2 ^ ws := by
    have := ‹d.lamIdx ≠ [] → pLamIdx + d.lamIdx.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpCl_u : d.cfg.pClState + d.u * d.cfg.clRowW < 2 ^ ws := by
    have huScl_lt : d.u * d.cfg.clRowW < d.cfg.cap * d.cfg.clRowW := Nat.mul_lt_mul_of_pos_right hu hScl_pos
    have := ‹d.clStateFlat ≠ [] → d.cfg.pClState + d.clStateFlat.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hcllen]; exact Nat.mul_pos hcap_pos hScl_pos)); wr_omega
  have hpTabs_end : pTabs + d.cfg.cap * (d.cfg.tabCap * d.cfg.Z) ≤ 2 ^ ws := by
    have := ‹d.tabsFlat ≠ [] → pTabs + d.tabsFlat.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [htablen]; exact Nat.mul_pos hcap_pos (Nat.mul_pos hcapTab_pos hZ_pos)))
    rwa [htablen] at this
  obtain ⟨_, _, _, _, hpTarget_ws, hXleB, _, hws_tr_plain, _, huScl_ws, htabZ_ws, huTab_ws, heZ_ws⟩ :=
    zetaTraceNodeAppCore_arith d pTabs hdims hu hpar_le hpar_data hesU_cap heIdx_lt hws hpTabs_end
  rcases hdims with ⟨hZeq, hqWeq, hEeq, hScleq, hcapOut_le, hEvWeq, hInsWeq, _⟩
  rcases hrest with ⟨hMW, hclRow, hdep_ws, _, htabU_take, ⟨heIdx_lt, htW, hq_ex⟩, _, _, _⟩
  sep_step -- depU := mem[pDep + u]
  have hdepU_eq : depU = d.depList.getD d.u 0 := by rw [hdepU, List.getD_eq_getElem _ 0 (by wr_omega)]
  subst hdepU_eq
  sep_step -- eIdx := mem[pSelIdx + u]
  have heIdx_eq : eIdx_1 = eIdx := by rw [heIdx_1, ← List.getD_eq_getElem _ 0 (by wr_omega)]
  subst heIdx_eq
  sep_step -- pClRow := pClState + u * S_cl
  subst pClRow
  sep_step -- pTarget := pTabs + u * (tabCap * Z) + eIdx * Z
  subst pTarget
  obtain ⟨Fcl, hFcl⟩ := flat_focus_row d.cfg.pClState hcllen hu
  obtain ⟨Ftab, hFtab⟩ := tabs_focus_target_entry pTabs hZeq htablen hu htabU_take heIdx_lt
  sep_apply hFcl
  sep_apply hFtab
  have hpIns_ws' : pInsScr + zetaInsScrWords d.cfg.tw d.cfg.W < 2 ^ ws := by
    rw [← hInsWeq]; exact hpIns_ws
  have hws_tr : clStateRowWords d.cfg.c d.cfg.ell + d.cfg.capOut * bkStateWords d.cfg.tw d.cfg.W +
      zetaEvalScrWords d.cfg.tw d.cfg.W + zetaInsScrWords d.cfg.tw d.cfg.W +
      zetaEntryWords d.cfg.tw d.cfg.W d.cfg.ell + (d.cfg.ell + 1) * (d.cfg.ell + 1) + 256 < 2 ^ ws := by
    rw [← hZeq, ← hqWeq, ← hEvWeq, ← hInsWeq, ← hScleq]; exact hws_tr_plain
  have hclRow' : clStateRowRep d.cfg.c d.cfg.ell X d.R (flatRow d.clStateFlat d.cfg.clRowW d.u) := hclRow
  have hAfter : Unit → _ := fun _ =>
    And.intro hqWeq (And.intro hEeq (And.intro hScleq (And.intro hEvWeq (And.intro hInsWeq
      (And.intro hFcl (And.intro hFtab (And.intro hq_ex (And.intro hpLam_u
        (And.intro hlamlen (And.intro hu (And.intro heIdx_lt hXleB)))))))))))
  sep_apply (show Assn.block pQOut (d.cfg.capOut * d.cfg.qW) =
    Assn.block pQOut (d.cfg.capOut * bkStateWords d.cfg.tw d.cfg.W) from by rw [hqWeq])
  sep_apply (show Assn.block pEvalScr d.cfg.evalScrW =
    Assn.block pEvalScr (zetaEvalScrWords d.cfg.tw d.cfg.W) from by rw [hEvWeq])
  sep_apply (show Assn.block pInsScr d.cfg.insScrW =
    Assn.block pInsScr (zetaInsScrWords d.cfg.tw d.cfg.W) from by rw [hInsWeq])
  clear * - htr hAfter hMW hclRow' hdep_ws htW hXleB hcapOut_le hpIns_ws' hws_tr hEeq hqWeq hdeplen hsellen
  sep_step from (⟨d.cfg.tw, d.cfg.W, d.cfg.c, d.cfg.ell, X, d.depList.getD d.u 0, d.R,
    flatRow d.clStateFlat d.cfg.clRowW d.u, d.esU[eIdx]'heIdx_lt, d.cfg.capOut,
    d.cfg.cap + 1⟩ : ZetaTraceAppIn)
  obtain ⟨hqWeq, hEeq, hScleq, hEvWeq, hInsWeq, hFcl, hFtab, hq_ex, hpLam_u, hlamlen, hu, heIdx_lt, hXleB⟩ := hAfter ()
  sep_apply (show Assn.block pQOut (d.cfg.capOut * bkStateWords d.cfg.tw d.cfg.W) =
    Assn.block pQOut (d.cfg.capOut * d.cfg.qW) from by rw [hqWeq])
  sep_apply (show Assn.block pEvalScr (zetaEvalScrWords d.cfg.tw d.cfg.W) =
    Assn.block pEvalScr d.cfg.evalScrW from by rw [hEvWeq])
  sep_apply (show Assn.block pInsScr (zetaInsScrWords d.cfg.tw d.cfg.W) =
    Assn.block pInsScr d.cfg.insScrW from by rw [hInsWeq])
  sep_apply hFtab.symm
  sep_apply hFcl.symm
  obtain ⟨hlt_best, hmatch_best⟩ := (‹(∃ q ∈ d.R, _) → _›) hq_ex
  have hbest_ws : best < 2 ^ ws := by
    have h1 := clStateRep_length_le hXleB ‹ClStateRep d.cfg.c d.cfg.ell X qs d.R›
    have hE1 : 1 ≤ clEntryWords d.cfg.c d.cfg.ell := clEntryWords_pos d.cfg.c d.cfg.ell
    have h2 : clMaxStates d.cfg.c d.cfg.ell ≤ clStateRowWords d.cfg.c d.cfg.ell := by
      unfold clStateRowWords
      have := Nat.mul_le_mul_left (clMaxStates d.cfg.c d.cfg.ell) hE1; wr_omega
    wr_omega
  have hcore_post : d.CorePost best :=
    ⟨qs, ‹ClStateRep d.cfg.c d.cfg.ell X qs d.R›, ‹(flatRow _ _ _).getD 0 0 = qs.length›,
      by rw [hEeq]; exact ‹((flatRow _ _ _).drop 1).take _ = _›, hlt_best, fun _ => hmatch_best⟩
  clear hFcl hFtab hws_tr hclRow' hpIns_ws'
  sep_step -- mem[pLamIdx + u] := best
  sep_step -- return best

theorem zetaTraceNodeAppCfg_meets {ws : ℕ} {prog : Program} {f adhP appCoreP markClP : ℕ}
    {Tadh : ℕ → ℕ} {Tcore : ZetaTraceNodeAppIn → ℕ} {TmarkCl : ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaTraceNodeAppCfg adhP appCoreP markClP))
    (hadh : Meets ws prog adhP ((tdAdhesionSpec ws).withCost fun (_, B, _, _, _, _, _, _) _ => Tadh B))
    (hcore : Meets ws prog appCoreP ((zetaTraceNodeAppCoreSpec ws).withCost fun d _ => Tcore d))
    (hmark : Meets ws prog markClP ((zetaMarkClEntrySpec ws).withCost fun d _ => TmarkCl d.c d.ell)) :
    Meets ws prog f ((zetaTraceNodeAppSpec ws).withCost fun d _ =>
      Tadh (d.cfg.ell + 1) + Tcore d + TmarkCl d.cfg.c d.cfg.ell + 240) := by
  sep_enter d with hpScr_ws hpre
  sep_words
  have hcfg_len : (encodeZetaCfg d.cfg).length = 22 := encodeZetaCfg_length d.cfg
  have hcfg_end : pCfg + 22 ≤ 2 ^ ws := by
    have := ‹encodeZetaCfg d.cfg ≠ [] → pCfg + (encodeZetaCfg d.cfg).length ≤ 2 ^ ws›
      (by simp [encodeZetaCfg])
    simpa [hcfg_len] using this
  have hws_pre := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hscr_sum : pScr + (3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) +
      d.cfg.capOut * d.cfg.qW + d.cfg.Z + d.cfg.evalScrW + d.cfg.insScrW) < 2 ^ ws := hpScr_ws
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hB_ws : d.cfg.ell + 1 < 2 ^ ws := by unfold zetaCfgScrWords at hws_pre; wr_omega
  have h3B_ws : 3 * (d.cfg.ell + 1) < 2 ^ ws := by unfold zetaCfgScrWords at hws_pre; wr_omega
  have hBB_ws : (d.cfg.ell + 1) * (d.cfg.ell + 1) < 2 ^ ws := by unfold zetaCfgScrWords at hws_pre; wr_omega
  have hpWOut_ws : pScr + 3 * (d.cfg.ell + 1) < 2 ^ ws := by wr_omega
  have hpQOut_ws : pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) < 2 ^ ws := by wr_omega
  have hpCand_ws : pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) +
      d.cfg.capOut * d.cfg.qW < 2 ^ ws := by wr_omega
  have hpEval_ws : pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) +
      d.cfg.capOut * d.cfg.qW + d.cfg.Z < 2 ^ ws := by wr_omega
  have hpIns_ws : pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) +
      d.cfg.capOut * d.cfg.qW + d.cfg.Z + d.cfg.evalScrW < 2 ^ ws := by wr_omega
  have hpIns_end_ws : pScr + 3 * (d.cfg.ell + 1) + (d.cfg.ell + 1) * (d.cfg.ell + 1) +
      d.cfg.capOut * d.cfg.qW + d.cfg.Z + d.cfg.evalScrW + d.cfg.insScrW < 2 ^ ws := by wr_omega
  have hws_adh : d.cfg.cap * (d.cfg.ell + 1) + 2 * (d.cfg.ell + 1) + 32 < 2 ^ ws := by
    have h1 : d.cfg.ell + 1 ≤ (d.cfg.ell + 1) * (d.cfg.ell + 1) := Nat.le_mul_self _
    have h2 : d.cfg.cap * (d.cfg.ell + 1) ≤ d.cfg.cap * ((d.cfg.ell + 1) * (d.cfg.ell + 1)) :=
      Nat.mul_le_mul_left _ h1
    unfold zetaCfgScrWords at hws_pre; wr_omega
  have hL_ws : d.cfg.cap + 1 < 2 ^ ws := by
    have := Nat.le_mul_of_pos_right d.cfg.cap (by wr_omega : 0 < d.cfg.ell + 1); wr_omega
  sep_apply (assn_zetaCfgScr_split pScr d.cfg)
  clear hws_pre hscr_sum
  sep_step -- tw
  sep_step -- W
  sep_step -- c
  sep_step -- ell
  sep_step -- cap
  sep_step -- tabCap
  sep_step -- Z
  sep_step -- qW
  sep_step -- E
  sep_step -- S_cl
  sep_step -- capOutQ
  sep_step -- evalScrW
  sep_step -- pPar
  sep_step -- pBagLen
  sep_step -- pBag
  sep_step -- pDep
  sep_step -- pClState
  simp only [encodeZetaCfg, List.getElem_cons_zero, List.getElem_cons_succ] at htw hW hc hell hcap htabCap hZ hqW hE hS_cl hcapOutQ hevalScrW hpPar hpBagLen hpBag hpDep hpClState
  subst tw; subst W; subst c; subst ell; subst cap; subst tabCap; subst Z; subst qW; subst E
  subst S_cl; subst capOutQ; subst evalScrW; subst pPar; subst pBagLen; subst pBag; subst pDep; subst pClState
  sep_step -- B := ell + 1
  subst B
  sep_step -- pAdhX := pScr
  sep_step -- pWOut := pScr + 3 * B
  subst pWOut
  sep_step -- pQOut := pWOut + B * B
  subst pQOut
  sep_step -- pEvalScr := pQOut + capOutQ + Z
  subst pEvalScr
  sep_step -- pInsScr := pEvalScr + evalScrW
  subst pInsScr
  have hu_pre : d.u < d.cfg.cap := hpre.2.1
  have hplen_pre : d.parList.length = d.cfg.cap := hpre.2.2.1
  have hbllen_pre : d.blList.length = d.cfg.cap := hpre.2.2.2.1
  have hbaglen_pre : d.bagFlat.length = d.cfg.cap * (d.cfg.ell + 1) := hpre.2.2.2.2.1
  have hpar_le_pre : d.parList.getD d.u d.cfg.cap ≤ d.cfg.cap := hpre.2.2.2.2.2.2.2.2.2.2.1
  have hpar_data_pre := hpre.2.2.2.2.2.2.2.2.2.2.2.1
  sep_step from (d.cfg.cap, d.cfg.ell + 1, d.u, d.parList, d.blList, d.bagFlat, d.bu, d.bp)
  sep_step from d
  rcases ‹d.CorePost best› with ⟨qs, hqs_rep, h0, htake, hbest_lt, hmatch_best⟩
  rcases hpre with ⟨hdims, hu, _, _, _, _, hcllen, _, _, _,
    _, hpar_data, _, _, _, _, _, _, hmark_rep, hvn_R, hws⟩
  have hXleB : (if d.parList.getD d.u d.cfg.cap = d.cfg.cap then (∅ : Finset ℕ) else d.bu ∩ d.bp).card ≤
      d.cfg.ell + 1 := by
    split_ifs with h
    · simp
    · have hlt : d.parList.getD d.u d.cfg.cap < d.cfg.cap := by wr_omega
      exact le_trans (Finset.card_le_card Finset.inter_subset_left) (hpar_data hlt).2.2.1
  sep_apply (repack_adh_block pScr (d.cfg.ell + 1) hXleB)
  have hvn_qs : ∀ q ∈ qs, ∀ v ∈ q.2.verts, v < d.n := fun q hq =>
    hvn_R q ((hqs_rep.2.1 q).mp hq)
  rcases hdims with ⟨_, _, hEeq, hScleq, _, _, _, _⟩
  have hws_mark : d.cfg.cap * clStateRowWords d.cfg.c d.cfg.ell + d.n + clMaxVerts d.cfg.c d.cfg.ell + 64 < 2 ^ ws := by
    rw [← hScleq]
    have hM1 : clMaxVerts d.cfg.c d.cfg.ell ≤ (d.cfg.c + d.cfg.ell + 1) * (d.cfg.c + d.cfg.ell + 1) :=
      Nat.le_mul_self _
    wr_omega
  have hpre_mark : (⟨d.cfg.c, d.cfg.ell, d.cfg.cap, d.u, best, d.n, d.clStateFlat,
      if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.bu ∩ d.bp,
      d.R, qs, d.inX, d.xToV, d.vToX, d.S⟩ : ZetaMarkClEntryIn).Pre ws :=
    ⟨hu, by rw [← hScleq]; exact hcllen, hXleB, hqs_rep,
     by rw [← hScleq]; exact h0, by rw [← hScleq, ← hEeq]; exact htake,
     hbest_lt, hmark_rep, hvn_qs, hws_mark⟩
  clear hws hpar_data hvn_R hB_ws h3B_ws hBB_ws hpWOut_ws hpQOut_ws hpCand_ws hpEval_ws hpIns_ws hpIns_end_ws
  sep_step from (⟨d.cfg.c, d.cfg.ell, d.cfg.cap, d.u, best, d.n, d.clStateFlat,
      if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.bu ∩ d.bp,
      d.R, qs, d.inX, d.xToV, d.vToX, d.S⟩ : ZetaMarkClEntryIn)
  sep_apply (assn_zetaCfgScr_split pScr d.cfg).symm
  have hpost_ex : ∃ qs' : List (ℕ × FinGraph),
      ClStateRep d.cfg.c d.cfg.ell
        (if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.bu ∩ d.bp) qs' d.R ∧
      (flatRow d.clStateFlat d.cfg.clRowW d.u).getD 0 0 = qs'.length ∧
      ((flatRow d.clStateFlat d.cfg.clRowW d.u).drop 1).take (qs'.length * d.cfg.E) =
        encodeClState d.cfg.c d.cfg.ell qs' ∧
      ∃ hlt : best < qs'.length,
        MarkSetRep d.n inX' xToV' vToX' (d.S ∪ (qs'[best]'hlt).2.verts) ∧
        ∀ he : d.selIdx.getD d.u 0 < d.esU.length,
          ZetaAppMatch d.cfg.tw d.cfg.W (d.depList.getD d.u 0)
            (if d.parList.getD d.u d.cfg.cap = d.cfg.cap then ∅ else d.bu ∩ d.bp)
            (qs'[best]'hlt) (d.esU[d.selIdx.getD d.u 0]'he) :=
    ⟨qs, hqs_rep, h0, htake, hbest_lt,
     (‹∀ hlt : best < qs.length, _›) hbest_lt, hmatch_best⟩
  sep_step -- return nXOut

end ZetaTraceAppWrap

end MinorDecomp.Dyn

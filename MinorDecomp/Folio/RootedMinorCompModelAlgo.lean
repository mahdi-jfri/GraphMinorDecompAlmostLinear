module

public import MinorDecomp.Folio.RootedMinorCompModelParts
public import MinorDecomp.Folio.LiftAlgo
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Model-Mode Component Loop and Gluing Bridge for Lemma 14.1 (`RootedMinorCompModelAlgo`)

Composes the 4 per-component sub-procedures from `RootedMinorCompModelParts` into:
1. `rmModReadOnlyMem` / `rmModLoopStateMem`: bundled heap assertions keeping `rmModOneSpec` and
   `rmModLoopSpec` to 5–6 atoms.
2. `rmModOneProg` / `rmModOne_meets`: processes one component `c < numC`, collapsing its bump-heap
   scratch `[hp, hpNext)` into `Assn.block hp (hpNext - hp)`.
3. `rmModLoopProg` / `rmModLoop_meets`: loops `c = 0, …, numC - 1`, then writes the final sentinel
   offsets `origVOff[numC]` and `tblOff[numC]`, producing the compact graph
   `J = compactGraph C_R numC N embRfn H_rep`, runtime `eMax`, and all `GlueLayout` arrays.
4. `mkGlueLayoutOfCompModel` and heap-layout bridge lemmas: converts the postcondition of
   `rmModLoop_meets` directly into a `gl : GlueLayout` and `liftGlueMem gl` for Lemma 14.2
   (`liftFolioTableProg` in `LiftAlgo.lean`).
5. `rmCompModelMod` / `rmCompModelMod_noRand`: deterministic linkable `Module String`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Bundled heap assertions and `rmModOneProg` -/

private lemma pure_eq_one_m {P : Prop} (h : P) : (⌜P⌝ : Assn) = 1 := by
  simp [h]

private lemma block_merge_eq' {a n m : ℕ} {b : ℕ} (h : b = a + n) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

private lemma collapse_hp_block {hp hPtr hLen hpNext : ℕ} {xs : List ℕ}
    (hlen : xs.length = hLen) (h1 : hp ≤ hPtr) (h2 : hPtr + hLen ≤ hpNext) :
    Assn.block hp (hPtr - hp) * Assn.list hPtr xs * Assn.block (hPtr + hLen) (hpNext - (hPtr + hLen)) ≤
      Assn.block hp (hpNext - hp) := by
  calc _ ≤ Assn.block hp (hPtr - hp) * Assn.block hPtr hLen *
            Assn.block (hPtr + hLen) (hpNext - (hPtr + hLen)) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block hlen)) le_rfl
    _ = Assn.block hp (hpNext - hp) := by
        rw [block_merge_eq' (by wr_omega), block_merge_eq' (by wr_omega)]
        exact congrArg (Assn.block hp) (by wr_omega)

/-- Read-only input arrays shared across all components of the model-mode loop. -/
def rmModReadOnlyMem (A : RmModArrs) (G : Graph) (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ)
    (embRList : List ℕ) : Assn :=
  Assn.list A.e (edgeCells G.edges) *
  Assn.adj A.noff A.nlist numC N *
  Assn.adj A.voff A.vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
  Assn.adj A.eoff A.elist (numC + 1) (adjOf (edgePairs G L numC)) *
  Assn.list A.embR embRList

/-- Mutable loop-state arrays updated on every component `c < numC` of the model-mode loop. -/
def rmModLoopStateMem (A : RmModArrs) (numC capV capE portsCap origVCap tblCap : ℕ)
    (es : List (ℕ × ℕ)) (hp eMax : ℕ)
    (vOwnerPref eSupPref eLocUPref eLocVPref repNPref repPrivOffPref
     portsPref origVOffPref origVDataPref tblOffPref tblDataPref : List ℕ) : Assn :=
  Assn.list A.outE (Wram.padList (capE + capE) (edgeCells es)) *
  (A.stPtr ↦ vOwnerPref.length) * (A.stPtr + 1 ↦ es.length) *
  (A.stPtr + 2 ↦ hp) * (A.stPtr + 3 ↦ eMax) *
  (A.stPtr + 4 ↦ origVDataPref.length) * (A.stPtr + 5 ↦ tblDataPref.length) *
  Assn.list A.vOwner (Wram.padList capV vOwnerPref) *
  Assn.list A.eSup (Wram.padList capE eSupPref) *
  Assn.list A.eLocU (Wram.padList capE eLocUPref) *
  Assn.list A.eLocV (Wram.padList capE eLocVPref) *
  Assn.list A.repN (Wram.padList numC repNPref) *
  Assn.list A.repPrivOff (Wram.padList numC repPrivOffPref) *
  Assn.list A.portsData (Wram.padList portsCap portsPref) *
  Assn.list A.origVOff (Wram.padList (numC + 1) origVOffPref) *
  Assn.list A.origVData (Wram.padList origVCap origVDataPref) *
  Assn.list A.tblOff (Wram.padList (numC + 1) tblOffPref) *
  Assn.list A.tblData (Wram.padList tblCap tblDataPref)

/-- Full model-mode step for one component `c < numC`. -/
wram_def rmModOneProg (recP realP glueAP glueBP : ℕ) (arrs, d, c) {
  hpAfterRec := recP(arrs, d, c)
  hPtr := realP(arrs, d, c, hpAfterRec)
  x := glueAP(arrs, c, hPtr)
  x := glueBP(arrs, c, hPtr)
  return 0
}

def RmModOnePre (w a : ℕ) (f : ℕ × ℕ → ℕ) (T_full : ℕ × ℕ → ℕ → ℕ)
    (G : Graph) (R : Finset ℕ) (numC d : ℕ) (L : List ℕ) (N : ℕ → List ℕ)
    (lid embRList : List ℕ) (c : ℕ) (es : List (ℕ × ℕ))
    (vOwnerPref eSupPref eLocUPref eLocVPref repNPref repPrivOffPref
     portsPref origVOffPref origVDataPref tblOffPref tblDataPref : List ℕ)
    (capV capE portsCap origVCap tblCap hp eMax r arrs : ℕ) (A : RmModArrs) : Prop :=
  let eBound := rmModMaxBound f a d
  let T_sub := rmModSubBudget T_full a d
  let P := bucketPieceGraph G L N numC c
  let V := adjOf (vertPairs L G.n numC)
  let s := (N c).length
  G.IsValid ∧ Wram.IsCompOff G (R : Set ℕ) numC L N ∧
  c < numC ∧ s < a ∧ lid.length = G.n ∧
  (∀ x ∈ N c, x < embRList.length) ∧
  vOwnerPref.length + eBound ≤ capV ∧
  eSupPref.length = es.length ∧ eLocUPref.length = es.length ∧ eLocVPref.length = es.length ∧
  es.length + eBound * eBound ≤ capE ∧
  repNPref.length = c ∧ repPrivOffPref.length = c ∧
  portsPref.length = start N c ∧ portsPref.length + s ≤ portsCap ∧
  origVOffPref.length = c ∧ origVDataPref.length + (s + (V c).length) ≤ origVCap ∧
  tblOffPref.length = c ∧ tblDataPref.length + folioTableEncBound a d P.size ≤ tblCap ∧
  eMax ≤ eBound ∧
  arrs + 22 < 2 ^ w ∧
  hp + rmModOneSpace T_sub a d eBound P.size + r < 2 ^ w ∧
  A.vOwner + capV < 2 ^ w ∧ A.eSup + capE < 2 ^ w ∧
  A.eLocU + capE < 2 ^ w ∧ A.eLocV + capE < 2 ^ w ∧
  A.repN + numC < 2 ^ w ∧ A.repPrivOff + numC < 2 ^ w ∧
  A.nlist + start N numC < 2 ^ w ∧ A.vlist + start V (numC + 1) < 2 ^ w ∧
  A.embR + embRList.length < 2 ^ w ∧
  A.portsData + portsCap < 2 ^ w ∧
  A.origVOff + (numC + 1) < 2 ^ w ∧ A.origVData + origVCap < 2 ^ w ∧
  A.tblOff + (numC + 1) < 2 ^ w ∧ A.tblData + tblCap < 2 ^ w ∧
  2 * G.m + 4 < 2 ^ w ∧ G.n + 2 < 2 ^ w ∧
  vOwnerPref.length + eBound < 2 ^ w ∧ capE + 2 < 2 ^ w ∧
  origVCap + 2 < 2 ^ w ∧ tblCap + 2 < 2 ^ w ∧
  numC + 2 < 2 ^ w ∧ a + 2 < 2 ^ w ∧ eBound * eBound * 2 + 4 < 2 ^ w ∧
  (a + d) * (a + d) * 2 + 4 * (a + d) + 10 < 2 ^ w ∧
  (∀ s' < a, (allCanonicalRowSpecs s' d).length + 2 ^ ((s' + d) * (s' + d)) + 2 < 2 ^ w ∧
    (rowTable s' d).length + 2 < 2 ^ w ∧ maxRowBufLen s' d + 4 < 2 ^ w) ∧
  2 < 2 ^ w

def rmModOneSpec (w a : ℕ) (f : ℕ × ℕ → ℕ) (T_full : ℕ × ℕ → ℕ → ℕ) :
    Spec (Graph × Finset ℕ × ℕ × ℕ × List ℕ × (ℕ → List ℕ) ×
          List ℕ × List ℕ × ℕ × List (ℕ × ℕ) ×
          List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
          List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
          ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × RmModArrs) where
  pre := fun (G, R, numC, d, L, N, lid, embRList, c, es,
              vOwnerPref, eSupPref, eLocUPref, eLocVPref, repNPref, repPrivOffPref,
              portsPref, origVOffPref, origVDataPref, tblOffPref, tblDataPref,
              capV, capE, portsCap, origVCap, tblCap, hp, eMax, r, A) args =>
    ⨆ arrs : ℕ,
    let eBound := rmModMaxBound f a d
    let T_sub := rmModSubBudget T_full a d
    let P := bucketPieceGraph G L N numC c
    ⌜args = [arrs, d, c] ∧
      RmModOnePre w a f T_full G R numC d L N lid embRList c es
        vOwnerPref eSupPref eLocUPref eLocVPref repNPref repPrivOffPref
        portsPref origVOffPref origVDataPref tblOffPref tblDataPref
        capV capE portsCap origVCap tblCap hp eMax r arrs A⌝ *
    Assn.list arrs A.toList *
    rmModReadOnlyMem A G numC L N embRList *
    Assn.list A.lid lid *
    rmModLoopStateMem A numC capV capE portsCap origVCap tblCap es hp eMax
      vOwnerPref eSupPref eLocUPref eLocVPref repNPref repPrivOffPref
      portsPref origVOffPref origVDataPref tblOffPref tblDataPref *
    Assn.free hp (rmModOneSpace T_sub a d eBound P.size + r)
  post := fun (G, _R, numC, d, L, N, _lid, embRList, c, es,
               vOwnerPref, eSupPref, eLocUPref, eLocVPref, repNPref, repPrivOffPref,
               portsPref, origVOffPref, origVDataPref, tblOffPref, tblDataPref,
               capV, capE, portsCap, origVCap, tblCap, hp, eMax, r, A) args res =>
    ⨆ (arrs : ℕ) (lid' : List ℕ) (H : Graph) (entries : List (ConcreteRow × RowWitness)) (hpNext : ℕ),
    let eBound := rmModMaxBound f a d
    let T_sub := rmModSubBudget T_full a d
    let P := bucketPieceGraph G L N numC c
    let V := adjOf (vertPairs L G.n numC)
    let s := (N c).length
    let embRfn := fun x => embRList.getD x 0
    let es' := es ++ mapRepEdges N embRfn c vOwnerPref.length H
    ⌜args = [arrs, d, c] ∧ res = 0 ∧
      lid'.length = G.n ∧
      H.IsSimple ∧ s ≤ H.n ∧ H.n ≤ eBound ∧
      folio H (Finset.range s) d = folio P (Finset.range s) d ∧
      IsFolioTable P (List.range s) List.nodup_range d entries ∧
      (encodeFolioTable entries).length ≤ T_sub P.size ∧
      (encodeFolioTable entries).length ≤ folioTableEncBound a d P.size ∧
      hp ≤ hpNext ∧ hpNext ≤ hp + rmModOneSpace T_sub a d eBound P.size⌝ *
    Assn.list arrs A.toList *
    rmModReadOnlyMem A G numC L N embRList *
    Assn.list A.lid lid' *
    rmModLoopStateMem A numC capV capE portsCap origVCap tblCap es' hpNext (max eMax H.n)
      (vOwnerPref ++ List.replicate (H.n - s) (c + 1))
      (eSupPref ++ List.replicate H.m (c + 1))
      (eLocUPref ++ H.edges.map Prod.fst)
      (eLocVPref ++ H.edges.map Prod.snd)
      (repNPref ++ [H.n])
      (repPrivOffPref ++ [vOwnerPref.length])
      (portsPref ++ (N c).map embRfn)
      (origVOffPref ++ [origVDataPref.length])
      (origVDataPref ++ (N c ++ V c))
      (tblOffPref ++ [tblDataPref.length])
      (tblDataPref ++ encodeFolioTable entries) *
    Assn.block hp (hpNext - hp) *
    Assn.free hpNext r

theorem rmModOne_meets {w a : ℕ} {f : ℕ × ℕ → ℕ} {T_full : ℕ × ℕ → ℕ → ℕ}
    (hf : ∀ (G : Graph) (X : List ℕ) (hnd : X.Nodup) (d : ℕ),
      G.IsValid → (∀ v ∈ X, v < G.n) →
      ∃ H : Graph, H.IsValid ∧ X.length ≤ H.n ∧ H.n ≤ f (X.length, d) ∧
        folioVia H X.toFinset (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd) d =
          folio G X.toFinset d)
    {prog : Program} {fIdx recP realP glueAP glueBP : ℕ}
    (hproc : prog.procs[fIdx]? = some (rmModOneProg recP realP glueAP glueBP))
    (hrec : Meets w prog recP ((rmModOneRecSpec w a T_full).withCost fun x _ =>
      rmModOneRecCost (rmModSubBudget T_full a x.2.2.2.1) a x.2.2.2.1
        (bucketPieceGraph x.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.1 x.2.2.2.2.2.2.2.1).size))
    (hreal : Meets w prog realP ((rmModOneRealSpec w a f).withCost fun x _ =>
      rmModOneRealCost a x.2.2.2.1 (rmModMaxBound f a x.2.2.2.1)
        (bucketPieceGraph x.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.1 x.2.2.2.2.2.2.1).size))
    (hga : ∀ M, Meets w prog glueAP ((rmModOneGlueASpec w M).withCost fun _ _ => rmModOneGlueACost M))
    (hgb : ∀ M, Meets w prog glueBP ((rmModOneGlueBSpec w a M).withCost fun x _ =>
      rmModOneGlueBCost a (bucketPieceGraph x.1 x.2.2.1 x.2.2.2.1 x.2.1 x.2.2.2.2.2.1).size)) :
    Meets w prog fIdx ((rmModOneSpec w a f T_full).withCost fun x _ =>
      rmModOneCost (rmModSubBudget T_full a x.2.2.2.1) a x.2.2.2.1 (rmModMaxBound f a x.2.2.2.1)
        (bucketPieceGraph x.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.1 x.2.2.2.2.2.2.2.2.1).size) := by
  sep_enter ⟨G, R, numC, d, L, N, lid, embRList, c, es,
    vOwnerPref, eSupPref, eLocUPref, eLocVPref, repNPref, repPrivOffPref,
    portsPref, origVOffPref, origVDataPref, tblOffPref, tblDataPref,
    capV, capE, portsCap, origVCap, tblCap, hp, eMax, r, A⟩ with hpre
  wr_set eBound := rmModMaxBound f a d
  wr_set T_sub := rmModSubBudget T_full a d
  wr_set P := bucketPieceGraph G L N numC c
  wr_set s := (N c).length
  have hgaM := hga eBound
  have hgbM := hgb eBound
  rcases hpre with ⟨hG, hComp, hc, hsa, hlidLen, hNemb, hvoCap,
    heSupLen, heLocULen, heLocVLen, heCap, hrnLen, hrpoLen, hpLen, hpCap,
    hovoLen, hovCap, htoLen, htdCap, heMaxLe, harrsW, hhpW,
    hvoW, heSupW, heLocUW, heLocVW, hrnW, hrpoW, hnlW, hvlW, hembW,
    hpdW, hovoW, hovdW, htoW, htdW, h2mW, hGnW, hvoEW, hcapEW,
    hovcW, htcW, hnumCW, haW, heB2W, hK2aW, hAllsW, hw2⟩
  -- Unpack the two bundled heap assertions once
  sep_apply (show rmModReadOnlyMem A G numC L N embRList =
      Assn.list A.e (edgeCells G.edges) * Assn.adj A.noff A.nlist numC N *
      Assn.adj A.voff A.vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
      Assn.adj A.eoff A.elist (numC + 1) (adjOf (edgePairs G L numC)) *
      Assn.list A.embR embRList from rfl)
  sep_apply (show rmModLoopStateMem A numC capV capE portsCap origVCap tblCap es hp eMax
      vOwnerPref eSupPref eLocUPref eLocVPref repNPref repPrivOffPref
      portsPref origVOffPref origVDataPref tblOffPref tblDataPref =
      Assn.list A.outE (Wram.padList (capE + capE) (edgeCells es)) *
      (A.stPtr ↦ vOwnerPref.length) * (A.stPtr + 1 ↦ es.length) *
      (A.stPtr + 2 ↦ hp) * (A.stPtr + 3 ↦ eMax) *
      (A.stPtr + 4 ↦ origVDataPref.length) * (A.stPtr + 5 ↦ tblDataPref.length) *
      Assn.list A.vOwner (Wram.padList capV vOwnerPref) *
      Assn.list A.eSup (Wram.padList capE eSupPref) *
      Assn.list A.eLocU (Wram.padList capE eLocUPref) *
      Assn.list A.eLocV (Wram.padList capE eLocVPref) *
      Assn.list A.repN (Wram.padList numC repNPref) *
      Assn.list A.repPrivOff (Wram.padList numC repPrivOffPref) *
      Assn.list A.portsData (Wram.padList portsCap portsPref) *
      Assn.list A.origVOff (Wram.padList (numC + 1) origVOffPref) *
      Assn.list A.origVData (Wram.padList origVCap origVDataPref) *
      Assn.list A.tblOff (Wram.padList (numC + 1) tblOffPref) *
      Assn.list A.tblData (Wram.padList tblCap tblDataPref) from rfl)
  wr_set spRec := 2 + 2 * P.size + a + T_sub P.size
  wr_set spReal := rmModRealSpaceBase a d eBound + P.size
  have hsp_eq : rmModOneSpace T_sub a d eBound P.size + r = spRec + (spReal + r) := by
    unfold rmModOneSpace; dsimp only [spRec, spReal]; wr_omega
  sep_apply (congrArg (Assn.free hp) hsp_eq)
  have hrecPre : RmModOneRecPre w a T_full G R numC d L N lid c hp tblOffPref tblDataPref tblCap
      (spReal + r) arrs A :=
    ⟨hG, hComp, hc, hsa, hlidLen, htoLen, htdCap, harrsW, htoW, htdW,
     hGnW, haW, htcW, by unfold rmModOneSpace at hhpW; dsimp only [spRec, spReal, P, T_sub, eBound] at hhpW ⊢; wr_omega, hw2⟩
  sep_step from (G, R, numC, d, L, N, lid, c, hp, tblOffPref, tblDataPref, tblCap, spReal + r, A)
    -- hpAfterRec := recP(arrs, d, c)
  clear hrecPre
  have hft_c : IsFolioTable P (List.range s) List.nodup_range d entries := by
    obtain ⟨_, hft⟩ := ‹∃ hnd : (List.range s).Nodup, IsFolioTable P (List.range s) hnd d entries›
    exact hft
  have hhpAfter_le : hpAfterRec ≤ hp + spRec := by
    simpa only [spRec, P, T_sub] using ‹hpAfterRec ≤ hp + (2 + 2 * (bucketPieceGraph G L N numC c).size + a + rmModSubBudget T_full a d (bucketPieceGraph G L N numC c).size)›
  have htblLen_le : (encodeFolioTable entries).length ≤ T_sub P.size := by
    simpa only [P, T_sub] using ‹(encodeFolioTable entries).length ≤ rmModSubBudget T_full a d (bucketPieceGraph G L N numC c).size›
  have htblEnc_le : (encodeFolioTable entries).length ≤ folioTableEncBound a d P.size := by
    simpa only [P] using ‹(encodeFolioTable entries).length ≤ folioTableEncBound a d (bucketPieceGraph G L N numC c).size›
  have hpriv := bucketPieceGraph_priv_conn_and_adj hG hComp hc
  have hex_H0 : ∃ H₀ : Graph, H₀.IsSimple ∧ s ≤ H₀.n ∧ H₀.n ≤ eBound ∧
      matchesFolio s d (folioPresenceBools s d (entries.map Prod.fst)) H₀ = true := by
    obtain ⟨H₀, hs0, hge0, hle0, hm0⟩ := exists_realizing_simple_of_kps613 hf hpriv.1 hpriv.2.1 hft_c
    exact ⟨H₀, hs0, hge0, le_trans hle0 (le_rmModMaxBound hsa), hm0⟩
  have hsW := hAllsW s hsa
  have hrealPre : RmModOneRealPre w a f G R numC d L N c hp tblPtr hpAfterRec r arrs A entries :=
    ⟨hG, hComp, hc, hsa, by wr_omega, by wr_omega, ⟨List.nodup_range, hft_c⟩, hex_H0,
     harrsW, by unfold rmModOneSpace at hhpW; dsimp only [spRec, spReal, P, T_sub, eBound] at hhpAfter_le hhpW ⊢; wr_omega,
     h2mW, hGnW, by wr_omega, hK2aW, hsW.1, hsW.2.1, hsW.2.2⟩
  sep_step from (G, R, numC, d, L, N, c, hp, tblPtr, hpAfterRec, r, A, entries)
    -- hPtr := realP(arrs, d, c, hpAfterRec)
  clear hrealPre hex_H0 hsW
  have heB_le_sq : eBound ≤ eBound * eBound := Nat.le_mul_self eBound
  have hH_m_le : H.m ≤ eBound * eBound :=
    le_trans (isSimple_m_le_sq ‹H.IsSimple›) (Nat.mul_le_mul ‹H.n ≤ eBound› ‹H.n ≤ eBound›)
  have hH_enc : H.encode.length = 2 + 2 * H.m := graph_encode_length H
  have hhpNext_le : hpNext ≤ hp + rmModOneSpace T_sub a d eBound P.size := by
    unfold rmModOneSpace
    dsimp only [spRec, spReal, P, T_sub, eBound] at hhpAfter_le ⊢; wr_omega
  have hglueAPre : RmModOneGlueAPre w eBound numC N embRList c H es
      vOwnerPref eSupPref eLocUPref eLocVPref repNPref repPrivOffPref capV capE arrs hPtr A :=
    ⟨hc, ‹H.IsSimple›, ‹s ≤ H.n›, ‹H.n ≤ eBound›, hNemb, by dsimp only [eBound] at *; wr_omega,
     heSupLen, heLocULen, heLocVLen,
     by dsimp only [eBound] at *; wr_omega, hrnLen, hrpoLen, harrsW,
     by dsimp only [P, T_sub, eBound] at hhpNext_le hhpW ⊢; wr_omega,
     hvoW, heSupW, heLocUW, heLocVW, hrnW, hrpoW,
     by dsimp only [eBound] at *; wr_omega, hcapEW, hnumCW,
     by dsimp only [eBound] at *; wr_omega, hw2⟩
  sep_step from (numC, N, embRList, c, H, es, vOwnerPref, eSupPref, eLocUPref, eLocVPref,
      repNPref, repPrivOffPref, capV, capE, A) -- x := glueAP(arrs, c, hPtr)
  clear hglueAPre
  have hglueBPre : RmModOneGlueBPre w a eBound G numC L N embRList c H
      portsPref origVOffPref origVDataPref portsCap origVCap eMax arrs hPtr A :=
    ⟨hc, hsa, ‹H.n ≤ eBound›, heMaxLe, hNemb, hpLen, hpCap, hovoLen, hovCap,
     harrsW, by dsimp only [P, T_sub, eBound] at hhpNext_le hhpW ⊢; wr_omega, hnlW, hvlW, hembW,
     hpdW, hovoW, hovdW, haW, by dsimp only [eBound] at heB_le_sq heB2W ⊢; wr_omega, hovcW, hw2⟩
  sep_step from (G, numC, L, N, embRList, c, H, portsPref, origVOffPref, origVDataPref,
      portsCap, origVCap, eMax, A) -- x := glueBP(arrs, c, hPtr)
  clear hglueBPre
  sep_apply (collapse_hp_block (hp := hp) (hPtr := hPtr) (hLen := H.encode.length) (hpNext := hpNext)
    rfl ‹hp ≤ hPtr› ‹hPtr + H.encode.length ≤ hpNext›)
  have hcr : (rmModOneRecCost T_sub a d P.size : ℤ) + (rmModOneRealCost a d eBound P.size : ℤ) +
      (rmModOneGlueACost eBound : ℤ) + (rmModOneGlueBCost a P.size : ℤ) + 80 ≤
      (rmModOneCost T_sub a d eBound P.size : ℤ) := by
    unfold rmModOneCost; push_cast; wr_omega
  refine SE.ret (EvalsTo.const (by wr_omega)) rfl rfl ?_
  simp only [Spec.withCost, Outcome.value]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ arrs) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ lid') le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ H) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ entries) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ hpNext) le_rfl)
  dsimp only
  have hret_pure : [arrs, d, c] = [arrs, d, c] ∧ (0 : ℕ) = 0 ∧
      lid'.length = G.n ∧
      H.IsSimple ∧ s ≤ H.n ∧ H.n ≤ eBound ∧
      folio H (Finset.range s) d = folio P (Finset.range s) d ∧
      IsFolioTable P (List.range s) List.nodup_range d entries ∧
      (encodeFolioTable entries).length ≤ T_sub P.size ∧
      (encodeFolioTable entries).length ≤ folioTableEncBound a d P.size ∧
      hp ≤ hpNext ∧ hpNext ≤ hp + rmModOneSpace T_sub a d eBound P.size :=
    ⟨rfl, rfl, ‹lid'.length = G.n›, ‹H.IsSimple›, ‹s ≤ H.n›, ‹H.n ≤ eBound›,
     ‹folio H (Finset.range s) d = folio P (Finset.range s) d›, hft_c, htblLen_le, htblEnc_le,
     by wr_omega, hhpNext_le⟩
  rw [pure_eq_one_m hret_pure, one_mul]
  refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by
    simp only [Expr.size]; dsimp only [P, T_sub, eBound] at hcr ⊢; wr_omega)) le_rfl) ?_
  rw [mul_comm Assn.gc]
  apply Assn.mul_le_mul_of_le _ le_rfl
  simp only [List.prod_cons, List.prod_nil, mul_one, rmModReadOnlyMem, rmModLoopStateMem,
    List.length_append, List.length_replicate, Nat.add_assoc]
  generalize Assn.list arrs A.toList = _O0
  generalize Assn.list A.e (edgeCells G.edges) = _O1
  generalize Assn.adj A.noff A.nlist numC N = _O2
  generalize Assn.adj A.voff A.vlist (numC + 1) (adjOf (vertPairs L G.n numC)) = _O3
  generalize Assn.adj A.eoff A.elist (numC + 1) (adjOf (edgePairs G L numC)) = _O4
  generalize Assn.list A.lid lid' = _O5
  generalize Assn.list A.embR embRList = _O6
  generalize Assn.list A.outE (Wram.padList (capE + capE) (edgeCells (es ++ mapRepEdges N (fun x => embRList.getD x 0) c vOwnerPref.length H))) = _O7
  generalize (A.stPtr ↦ vOwnerPref.length + (H.n - (N c).length)) = _O8
  generalize (A.stPtr + 1 ↦ (es ++ mapRepEdges N (fun x => embRList.getD x 0) c vOwnerPref.length H).length) = _O9
  generalize (A.stPtr + 2 ↦ hpNext) = _O10
  generalize (A.stPtr + 3 ↦ max eMax H.n) = _O11
  generalize (A.stPtr + 4 ↦ origVDataPref.length + ((N c).length + (adjOf (vertPairs L G.n numC) c).length)) = _O12
  generalize (A.stPtr + 5 ↦ tblDataPref.length + (encodeFolioTable entries).length) = _O13
  generalize Assn.list A.vOwner (Wram.padList capV (vOwnerPref ++ List.replicate (H.n - (N c).length) (c + 1))) = _O14
  generalize Assn.list A.eSup (Wram.padList capE (eSupPref ++ List.replicate H.m (c + 1))) = _O15
  generalize Assn.list A.eLocU (Wram.padList capE (eLocUPref ++ H.edges.map Prod.fst)) = _O16
  generalize Assn.list A.eLocV (Wram.padList capE (eLocVPref ++ H.edges.map Prod.snd)) = _O17
  generalize Assn.list A.repN (Wram.padList numC (repNPref ++ [H.n])) = _O18
  generalize Assn.list A.repPrivOff (Wram.padList numC (repPrivOffPref ++ [vOwnerPref.length])) = _O19
  generalize Assn.list A.portsData (Wram.padList portsCap (portsPref ++ (N c).map fun x => embRList.getD x 0)) = _O20
  generalize Assn.list A.origVOff (Wram.padList (numC + 1) (origVOffPref ++ [origVDataPref.length])) = _O21
  generalize Assn.list A.origVData (Wram.padList origVCap (origVDataPref ++ (N c ++ adjOf (vertPairs L G.n numC) c))) = _O22
  generalize Assn.list A.tblOff (Wram.padList (numC + 1) (tblOffPref ++ [tblDataPref.length])) = _O23
  generalize Assn.list A.tblData (Wram.padList tblCap (tblDataPref ++ encodeFolioTable entries)) = _O24
  generalize Assn.block hp (hpNext - hp) = _O25
  generalize Assn.free hpNext r = _O26
  exact le_of_eq (by ac_rfl)

/-! ## Section 2: Loop budget folds and prefix helpers -/

/-- Remaining bump-heap space for components `c, …, numC - 1`. -/
def rmModLoopRemSpace (T_sub : ℕ → ℕ) (a d eBound : ℕ)
    (G : Graph) (L : List ℕ) (N : ℕ → List ℕ) (numC c : ℕ) : ℕ :=
  ((List.range numC).drop c).foldr
    (fun i acc => rmModOneSpace T_sub a d eBound (bucketPieceGraph G L N numC i).size + acc) 0

/-- Remaining time cost for components `c, …, numC - 1`. -/
def rmModLoopRemCost (T_sub : ℕ → ℕ) (a d eBound : ℕ)
    (G : Graph) (L : List ℕ) (N : ℕ → List ℕ) (numC c : ℕ) : ℕ :=
  ((List.range numC).drop c).foldr
    (fun i acc => rmModOneCost T_sub a d eBound (bucketPieceGraph G L N numC i).size + acc) 0

/-- Remaining table-buffer words needed for components `c, …, numC - 1`. -/
def rmModLoopTblRem (T_sub : ℕ → ℕ)
    (G : Graph) (L : List ℕ) (N : ℕ → List ℕ) (numC c : ℕ) : ℕ :=
  ((List.range numC).drop c).foldr
    (fun i acc => T_sub (bucketPieceGraph G L N numC i).size + acc) 0

lemma rmModLoopRemSpace_end (T_sub : ℕ → ℕ) (a d eBound : ℕ) (G : Graph) (L : List ℕ) (N : ℕ → List ℕ) (numC : ℕ) :
    rmModLoopRemSpace T_sub a d eBound G L N numC numC = 0 := by
  simp [rmModLoopRemSpace, List.drop_of_length_le]

lemma rmModLoopRemCost_end (T_sub : ℕ → ℕ) (a d eBound : ℕ) (G : Graph) (L : List ℕ) (N : ℕ → List ℕ) (numC : ℕ) :
    rmModLoopRemCost T_sub a d eBound G L N numC numC = 0 := by
  simp [rmModLoopRemCost, List.drop_of_length_le]

lemma rmModLoopTblRem_end (T_sub : ℕ → ℕ) (G : Graph) (L : List ℕ) (N : ℕ → List ℕ) (numC : ℕ) :
    rmModLoopTblRem T_sub G L N numC numC = 0 := by
  simp [rmModLoopTblRem, List.drop_of_length_le]

lemma rmModLoopRemSpace_succ (T_sub : ℕ → ℕ) (a d eBound : ℕ) (G : Graph) (L : List ℕ) (N : ℕ → List ℕ)
    {numC c : ℕ} (hc : c < numC) :
    rmModLoopRemSpace T_sub a d eBound G L N numC c =
      rmModOneSpace T_sub a d eBound (bucketPieceGraph G L N numC c).size +
        rmModLoopRemSpace T_sub a d eBound G L N numC (c + 1) := by
  unfold rmModLoopRemSpace
  rw [List.drop_eq_getElem_cons (by simp [hc]), List.getElem_range]; rfl

lemma rmModLoopRemCost_succ (T_sub : ℕ → ℕ) (a d eBound : ℕ) (G : Graph) (L : List ℕ) (N : ℕ → List ℕ)
    {numC c : ℕ} (hc : c < numC) :
    rmModLoopRemCost T_sub a d eBound G L N numC c =
      rmModOneCost T_sub a d eBound (bucketPieceGraph G L N numC c).size +
        rmModLoopRemCost T_sub a d eBound G L N numC (c + 1) := by
  unfold rmModLoopRemCost
  rw [List.drop_eq_getElem_cons (by simp [hc]), List.getElem_range]; rfl

lemma rmModLoopTblRem_succ (T_sub : ℕ → ℕ) (G : Graph) (L : List ℕ) (N : ℕ → List ℕ)
    {numC c : ℕ} (hc : c < numC) :
    rmModLoopTblRem T_sub G L N numC c =
      T_sub (bucketPieceGraph G L N numC c).size +
        rmModLoopTblRem T_sub G L N numC (c + 1) := by
  unfold rmModLoopTblRem
  rw [List.drop_eq_getElem_cons (by simp [hc]), List.getElem_range]; rfl

lemma rmModLoopTblRem_zero_eq (T_sub : ℕ → ℕ) (G : Graph) (L : List ℕ) (N : ℕ → List ℕ) (numC : ℕ) :
    rmModLoopTblRem T_sub G L N numC 0 =
      ((List.range numC).map fun i => T_sub (bucketPieceGraph G L N numC i).size).sum := by
  unfold rmModLoopTblRem
  simp only [List.drop_zero]
  induction List.range numC with
  | nil => rfl
  | cons x xs ih => simp [ih]

lemma rmModLoopRemSpace_zero_le (T_sub : ℕ → ℕ) (a d eBound : ℕ)
    (G : Graph) (L : List ℕ) (N : ℕ → List ℕ) (numC : ℕ) :
    rmModLoopRemSpace T_sub a d eBound G L N numC 0 ≤
      numC * (2 + a + rmModRealSpaceBase a d eBound) +
      3 * ((List.range numC).map fun i => (bucketPieceGraph G L N numC i).size).sum +
      ((List.range numC).map fun i => T_sub (bucketPieceGraph G L N numC i).size).sum := by
  unfold rmModLoopRemSpace
  simp only [List.drop_zero]
  wr_set C := 2 + a + rmModRealSpaceBase a d eBound
  have haux : ∀ (l : List ℕ),
      l.foldr (fun i acc => rmModOneSpace T_sub a d eBound (bucketPieceGraph G L N numC i).size + acc) 0 ≤
        l.length * C +
        3 * (l.map fun i => (bucketPieceGraph G L N numC i).size).sum +
        (l.map fun i => T_sub (bucketPieceGraph G L N numC i).size).sum := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldr_cons, List.length_cons, List.map_cons, List.sum_cons]
      have h1 : rmModOneSpace T_sub a d eBound (bucketPieceGraph G L N numC x).size =
          C + 3 * (bucketPieceGraph G L N numC x).size +
            T_sub (bucketPieceGraph G L N numC x).size := by
        unfold rmModOneSpace; dsimp only [C]; ring
      have hmul : (xs.length + 1) * C = xs.length * C + C := by ring
      rw [h1, hmul]; wr_omega
  simpa only [List.length_range] using haux (List.range numC)

lemma rmModLoopRemCost_zero_le (T_sub : ℕ → ℕ) (a d eBound : ℕ)
    (G : Graph) (L : List ℕ) (N : ℕ → List ℕ) (numC : ℕ) :
    rmModLoopRemCost T_sub a d eBound G L N numC 0 ≤
      numC * (rmModRealCostBase a d eBound + 170 * (eBound * eBound) + 14 * eBound + 90 * a + 1460) +
      220 * ((List.range numC).map fun i => (bucketPieceGraph G L N numC i).size).sum +
      17 * ((List.range numC).map fun i => folioTableEncBound a d (bucketPieceGraph G L N numC i).size).sum +
      ((List.range numC).map fun i => T_sub (bucketPieceGraph G L N numC i).size).sum := by
  unfold rmModLoopRemCost
  simp only [List.drop_zero]
  wr_set K := rmModRealCostBase a d eBound + 170 * (eBound * eBound) + 14 * eBound + 90 * a + 1460
  have haux : ∀ (l : List ℕ),
      l.foldr (fun i acc => rmModOneCost T_sub a d eBound (bucketPieceGraph G L N numC i).size + acc) 0 ≤
        l.length * K +
        220 * (l.map fun i => (bucketPieceGraph G L N numC i).size).sum +
        17 * (l.map fun i => folioTableEncBound a d (bucketPieceGraph G L N numC i).size).sum +
        (l.map fun i => T_sub (bucketPieceGraph G L N numC i).size).sum := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldr_cons, List.length_cons, List.map_cons, List.sum_cons]
      have h1 : rmModOneCost T_sub a d eBound (bucketPieceGraph G L N numC x).size =
          K + 220 * (bucketPieceGraph G L N numC x).size +
            17 * folioTableEncBound a d (bucketPieceGraph G L N numC x).size +
            T_sub (bucketPieceGraph G L N numC x).size := by
        unfold rmModOneCost rmModOneRecCost rmModOneRealCost rmModOneGlueACost rmModOneGlueBCost
        dsimp only [K]; ring
      have hmul : (xs.length + 1) * K = xs.length * K + K := by ring
      wr_omega
  simpa only [List.length_range] using haux (List.range numC)

/-! ### Pure prefix lists for the model-mode component loop -/

def repNPrefix (H_rep : ℕ → Graph) (c : ℕ) : List ℕ :=
  (List.range c).map fun i => (H_rep i).n

def repPrivOffPrefix (C_R : Graph) (N : ℕ → List ℕ) (H_rep : ℕ → Graph) (c : ℕ) : List ℕ :=
  (List.range c).map fun i => privOff H_rep N C_R.n i

def portsPrefix (N : ℕ → List ℕ) (embRfn : ℕ → ℕ) (c : ℕ) : List ℕ :=
  targets c (fun i => (N i).map embRfn)

def origVOffPrefix (G : Graph) (L : List ℕ) (N : ℕ → List ℕ) (numC c : ℕ) : List ℕ :=
  (List.range c).map fun i => start (fun k => N k ++ adjOf (vertPairs L G.n numC) k) i

def origVDataPrefix (G : Graph) (L : List ℕ) (N : ℕ → List ℕ) (numC c : ℕ) : List ℕ :=
  targets c (fun k => N k ++ adjOf (vertPairs L G.n numC) k)

def tblOffPrefix (entries : ℕ → List (ConcreteRow × RowWitness)) (c : ℕ) : List ℕ :=
  (List.range c).map fun i => start (fun k => encodeFolioTable (entries k)) i

def tblDataPrefix (entries : ℕ → List (ConcreteRow × RowWitness)) (c : ℕ) : List ℕ :=
  targets c (fun k => encodeFolioTable (entries k))

private lemma privOff_congr_lt_m {H₁ H₂ : ℕ → Graph} {N : ℕ → List ℕ} {base c : ℕ}
    (h : ∀ i < c, H₁ i = H₂ i) : privOff H₁ N base c = privOff H₂ N base c := by
  induction c with
  | zero => rfl
  | succ k ih => simp only [privOff, ih (fun i hi => h i (by wr_omega)), h k (by wr_omega)]

private lemma compactEdgesPrefix_congr_lt_m {C_R : Graph} {N : ℕ → List ℕ} {embR : ℕ → ℕ}
    {H₁ H₂ : ℕ → Graph} {c : ℕ} (h : ∀ i < c, H₁ i = H₂ i) :
    compactEdgesPrefix C_R N embR H₁ c = compactEdgesPrefix C_R N embR H₂ c := by
  unfold compactEdgesPrefix; congr 1
  refine List.flatMap_congr fun i hi => ?_
  have hic : i < c := List.mem_range.mp hi
  rw [privOff_congr_lt_m (fun j hj => h j (lt_trans hj hic)), h i hic]

private lemma vOwnerPrefix_congr_lt {C_R : Graph} {N : ℕ → List ℕ} {H₁ H₂ : ℕ → Graph} {c : ℕ}
    (h : ∀ i < c, H₁ i = H₂ i) : vOwnerPrefix C_R N H₁ c = vOwnerPrefix C_R N H₂ c := by
  induction c with
  | zero => rfl
  | succ k ih => simp only [vOwnerPrefix, ih (fun i hi => h i (by wr_omega)), h k (by wr_omega)]

private lemma eSupPrefix_congr_lt {C_R : Graph} {H₁ H₂ : ℕ → Graph} {c : ℕ}
    (h : ∀ i < c, H₁ i = H₂ i) : eSupPrefix C_R H₁ c = eSupPrefix C_R H₂ c := by
  induction c with
  | zero => rfl
  | succ k ih => simp only [eSupPrefix, ih (fun i hi => h i (by wr_omega)), h k (by wr_omega)]

private lemma eLocUPrefix_congr_lt {C_R : Graph} {H₁ H₂ : ℕ → Graph} {c : ℕ}
    (h : ∀ i < c, H₁ i = H₂ i) : eLocUPrefix C_R H₁ c = eLocUPrefix C_R H₂ c := by
  induction c with
  | zero => rfl
  | succ k ih => simp only [eLocUPrefix, ih (fun i hi => h i (by wr_omega)), h k (by wr_omega)]

private lemma eLocVPrefix_congr_lt {C_R : Graph} {H₁ H₂ : ℕ → Graph} {c : ℕ}
    (h : ∀ i < c, H₁ i = H₂ i) : eLocVPrefix C_R H₁ c = eLocVPrefix C_R H₂ c := by
  induction c with
  | zero => rfl
  | succ k ih => simp only [eLocVPrefix, ih (fun i hi => h i (by wr_omega)), h k (by wr_omega)]

private lemma repNPrefix_succ (H_rep : ℕ → Graph) (c : ℕ) :
    repNPrefix H_rep (c + 1) = repNPrefix H_rep c ++ [(H_rep c).n] := by
  simp [repNPrefix, List.range_succ]

private lemma repNPrefix_congr_lt {H₁ H₂ : ℕ → Graph} {c : ℕ} (h : ∀ i < c, H₁ i = H₂ i) :
    repNPrefix H₁ c = repNPrefix H₂ c := by
  unfold repNPrefix; refine List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi)]

private lemma repPrivOffPrefix_succ (C_R : Graph) (N : ℕ → List ℕ) (H_rep : ℕ → Graph) (c : ℕ) :
    repPrivOffPrefix C_R N H_rep (c + 1) = repPrivOffPrefix C_R N H_rep c ++ [privOff H_rep N C_R.n c] := by
  simp [repPrivOffPrefix, List.range_succ]

private lemma repPrivOffPrefix_congr_lt {C_R : Graph} {N : ℕ → List ℕ} {H₁ H₂ : ℕ → Graph} {c : ℕ}
    (h : ∀ i < c, H₁ i = H₂ i) : repPrivOffPrefix C_R N H₁ c = repPrivOffPrefix C_R N H₂ c := by
  unfold repPrivOffPrefix
  refine List.map_congr_left fun i hi =>
    privOff_congr_lt_m fun j hj => h j (lt_trans hj (List.mem_range.mp hi))

private lemma targets_succ_eq (F : ℕ → List ℕ) (c : ℕ) :
    targets (c + 1) F = targets c F ++ F c := by
  simp [targets, List.range_succ, List.flatMap_append]

private lemma start_congr_lt {F₁ F₂ : ℕ → List ℕ} {c : ℕ} (h : ∀ i < c, F₁ i = F₂ i) :
    start F₁ c = start F₂ c := by
  induction c with
  | zero => rfl
  | succ k ih => simp only [start_succ, ih (fun i hi => h i (by wr_omega)), h k (by wr_omega)]

private lemma targets_congr_lt {F₁ F₂ : ℕ → List ℕ} {c : ℕ} (h : ∀ i < c, F₁ i = F₂ i) :
    targets c F₁ = targets c F₂ := by
  unfold targets; refine List.flatMap_congr fun i hi => h i (List.mem_range.mp hi)

private lemma start_map_eq (N : ℕ → List ℕ) (f : ℕ → ℕ) (c : ℕ) :
    start (fun i => (N i).map f) c = start N c := by
  induction c with
  | zero => rfl
  | succ k ih => simp only [start_succ, List.length_map, ih]

private lemma offsets_append_end (n : ℕ) (F : ℕ → List ℕ) :
    ((List.range n).map fun i => start F i) ++ [start F n] = offsets n F := by
  unfold offsets; rw [List.range_succ, List.map_append, List.map_singleton]

private lemma tblOffPrefix_succ (entries : ℕ → List (ConcreteRow × RowWitness)) (c : ℕ) :
    tblOffPrefix entries (c + 1) = tblOffPrefix entries c ++ [(tblDataPrefix entries c).length] := by
  simp [tblOffPrefix, tblDataPrefix, List.range_succ, length_targets]

private lemma tblOffPrefix_congr_lt {e₁ e₂ : ℕ → List (ConcreteRow × RowWitness)} {c : ℕ}
    (h : ∀ i < c, e₁ i = e₂ i) : tblOffPrefix e₁ c = tblOffPrefix e₂ c := by
  unfold tblOffPrefix
  refine List.map_congr_left fun i hi =>
    start_congr_lt fun j hj => by rw [h j (lt_trans hj (List.mem_range.mp hi))]

private lemma tblDataPrefix_congr_lt {e₁ e₂ : ℕ → List (ConcreteRow × RowWitness)} {c : ℕ}
    (h : ∀ i < c, e₁ i = e₂ i) : tblDataPrefix e₁ c = tblDataPrefix e₂ c :=
  targets_congr_lt fun i hi => by rw [h i hi]

/-! ## Section 3: `rmModLoopProg` (full model-mode component loop) -/

/-- Helper writing the final sentinel entries `origVOff[numC]` and `tblOff[numC]` after the loop. -/
wram_def rmModLoopFinishProg (arrs, numC) {
  stPtr := mem[arrs + 10]
  origVOff := mem[arrs + 18]
  tblOff := mem[arrs + 20]
  ovEnd := mem[stPtr + 4]
  tblEnd := mem[stPtr + 5]
  mem[origVOff + numC] := ovEnd
  mem[tblOff + numC] := tblEnd
  return 0
}

/-- Model-mode component loop over `c = 0, …, numC - 1`, followed by writing the final sentinel
entries `origVOff[numC]` and `tblOff[numC]`. -/
wram_def rmModLoopProg (oneP finishP : ℕ) (arrs, d, numC) {
  for c in 0..numC {
    x := oneP(arrs, d, c)
    x := 0
  }
  x := finishP(arrs, numC)
  return 0
}

def rmModLoopFinishSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × List ℕ × List ℕ × RmModArrs) where
  pre := fun (numC, ovEnd, tblEnd, ovoPref, toPref, A) args =>
    ⨆ arrs : ℕ,
    ⌜args = [arrs, numC] ∧
      ovoPref.length = numC ∧ toPref.length = numC ∧
      arrs + 22 < 2 ^ w ∧ A.origVOff + (numC + 1) < 2 ^ w ∧ A.tblOff + (numC + 1) < 2 ^ w ∧
      numC + 2 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list arrs A.toList *
    (A.stPtr + 4 ↦ ovEnd) * (A.stPtr + 5 ↦ tblEnd) *
    Assn.list A.origVOff (Wram.padList (numC + 1) ovoPref) *
    Assn.list A.tblOff (Wram.padList (numC + 1) toPref)
  post := fun (numC, ovEnd, tblEnd, ovoPref, toPref, A) args res =>
    ⨆ arrs : ℕ,
    ⌜args = [arrs, numC] ∧ res = 0⌝ *
    Assn.list arrs A.toList *
    (A.stPtr + 4 ↦ ovEnd) * (A.stPtr + 5 ↦ tblEnd) *
    Assn.list A.origVOff (ovoPref ++ [ovEnd]) *
    Assn.list A.tblOff (toPref ++ [tblEnd])

theorem rmModLoopFinish_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some rmModLoopFinishProg) :
    Meets w prog f ((rmModLoopFinishSpec w).withCost fun _ _ => 80) := by
  sep_enter ⟨numC, ovEnd, tblEnd, ovoPref, toPref, A⟩ with hovoLen htoLen harrsW hovoW htoW hnumCW hw2
  have hALen : A.toList.length = 22 := A.toList_length
  have hovo_pad : (Wram.padList (numC + 1) ovoPref).length = numC + 1 := Wram.length_padList (by wr_omega)
  have hto_pad : (Wram.padList (numC + 1) toPref).length = numC + 1 := Wram.length_padList (by wr_omega)
  sep_step -- stPtr
  sep_step -- origVOff
  sep_step -- tblOff
  simp only [RmModArrs.toList, List.getElem_cons_zero, List.getElem_cons_succ] at hstPtr horigVOff htblOff
  subst hstPtr horigVOff htblOff
  sep_step -- ovEnd
  sep_step -- tblEnd
  sep_step -- mem[origVOff + numC] := ovEnd
  sep_step -- mem[tblOff + numC] := tblEnd
  have h1 : (Wram.padList (numC + 1) ovoPref).set numC ovEnd = ovoPref ++ [ovEnd] := by
    rw [← hovoLen, Wram.padList_set_append (by wr_omega)]
    simp [Wram.padList, hovoLen]
  have h2 : (Wram.padList (numC + 1) toPref).set numC tblEnd = toPref ++ [tblEnd] := by
    rw [← htoLen, Wram.padList_set_append (by wr_omega)]
    simp [Wram.padList, htoLen]
  sep_apply (congrArg (Assn.list A.origVOff) h1)
  sep_apply (congrArg (Assn.list A.tblOff) h2)
  sep_step -- return 0

def RmModLoopPre (w a : ℕ) (f : ℕ × ℕ → ℕ) (T_full : ℕ × ℕ → ℕ → ℕ)
    (G C_R : Graph) (R : Finset ℕ) (numC d : ℕ) (L : List ℕ) (N : ℕ → List ℕ)
    (lid embRList : List ℕ) (capV capE portsCap origVCap tblCap hp0 r arrs : ℕ) (A : RmModArrs) : Prop :=
  let eBound := rmModMaxBound f a d
  let T_sub := rmModSubBudget T_full a d
  let V := adjOf (vertPairs L G.n numC)
  G.IsValid ∧ C_R.n ≤ G.n ∧ C_R.m ≤ G.m ∧
  Wram.IsCompOff G (R : Set ℕ) numC L N ∧
  (∀ c < numC, (N c).length < a) ∧
  lid.length = G.n ∧
  (∀ c < numC, ∀ x ∈ N c, x < embRList.length) ∧
  C_R.n + numC * eBound ≤ capV ∧
  C_R.m + numC * (eBound * eBound) ≤ capE ∧
  portsCap = start N numC ∧
  origVCap = start (fun k => N k ++ V k) numC ∧
  rmModLoopTblRem (folioTableEncBound a d) G L N numC 0 ≤ tblCap ∧
  arrs + 22 < 2 ^ w ∧
  hp0 + rmModLoopRemSpace T_sub a d eBound G L N numC 0 + r < 2 ^ w ∧
  A.vOwner + capV < 2 ^ w ∧ A.eSup + capE < 2 ^ w ∧
  A.eLocU + capE < 2 ^ w ∧ A.eLocV + capE < 2 ^ w ∧
  A.repN + numC < 2 ^ w ∧ A.repPrivOff + numC < 2 ^ w ∧
  A.nlist + start N numC < 2 ^ w ∧ A.vlist + start V (numC + 1) < 2 ^ w ∧
  A.embR + embRList.length < 2 ^ w ∧
  A.portsData + portsCap < 2 ^ w ∧
  A.origVOff + (numC + 1) < 2 ^ w ∧ A.origVData + origVCap < 2 ^ w ∧
  A.tblOff + (numC + 1) < 2 ^ w ∧ A.tblData + tblCap < 2 ^ w ∧
  2 * G.m + 4 < 2 ^ w ∧ G.n + 2 < 2 ^ w ∧
  capV + 2 < 2 ^ w ∧ capE + 2 < 2 ^ w ∧
  origVCap + 2 < 2 ^ w ∧ tblCap + 2 < 2 ^ w ∧
  numC + 2 < 2 ^ w ∧ a + 2 < 2 ^ w ∧ eBound * eBound * 2 + 4 < 2 ^ w ∧
  (a + d) * (a + d) * 2 + 4 * (a + d) + 10 < 2 ^ w ∧
  (∀ s' < a, (allCanonicalRowSpecs s' d).length + 2 ^ ((s' + d) * (s' + d)) + 2 < 2 ^ w ∧
    (rowTable s' d).length + 2 < 2 ^ w ∧ maxRowBufLen s' d + 4 < 2 ^ w) ∧
  2 < 2 ^ w

/-- Bundled final loop-state assertion after `rmModLoopProg` finishes. -/
def rmModLoopPostStateMem (A : RmModArrs) (G C_R : Graph) (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ)
    (embRList : List ℕ) (H_rep : ℕ → Graph) (entries : ℕ → List (ConcreteRow × RowWitness))
    (capV capE origVCap tblCap hpEnd eMax : ℕ) : Assn :=
  let V := adjOf (vertPairs L G.n numC)
  let embRfn := fun x => embRList.getD x 0
  let J := compactGraph C_R numC N embRfn H_rep
  Assn.list A.outE (Wram.padList (capE + capE) (edgeCells J.edges)) *
  (A.stPtr ↦ J.n) * (A.stPtr + 1 ↦ J.m) *
  (A.stPtr + 2 ↦ hpEnd) * (A.stPtr + 3 ↦ eMax) *
  (A.stPtr + 4 ↦ origVCap) * (A.stPtr + 5 ↦ (tblDataPrefix entries numC).length) *
  Assn.list A.vOwner (Wram.padList capV (vOwnerPrefix C_R N H_rep numC)) *
  Assn.list A.eSup (Wram.padList capE (eSupPrefix C_R H_rep numC)) *
  Assn.list A.eLocU (Wram.padList capE (eLocUPrefix C_R H_rep numC)) *
  Assn.list A.eLocV (Wram.padList capE (eLocVPrefix C_R H_rep numC)) *
  Assn.list A.repN (repNPrefix H_rep numC) *
  Assn.list A.repPrivOff (repPrivOffPrefix C_R N H_rep numC) *
  Assn.list A.portsData (portsPrefix N embRfn numC) *
  Assn.list A.origVOff (offsets numC (fun k => N k ++ V k)) *
  Assn.list A.origVData (origVDataPrefix G L N numC numC) *
  Assn.list A.tblOff (offsets numC (fun k => encodeFolioTable (entries k))) *
  Assn.list A.tblData (Wram.padList tblCap (tblDataPrefix entries numC))

/-- Opaque bundle of the 14 loop-state atoms untouched by `rmModLoopFinishProg`. -/
private def rmModRestMem (A : RmModArrs) (C_R : Graph) (numC : ℕ) (G : Graph) (L : List ℕ)
    (N : ℕ → List ℕ) (embRList : List ℕ) (H_rep : ℕ → Graph)
    (entCur : ℕ → List (ConcreteRow × RowWitness)) (capV capE tblCap hpCur eMaxCur : ℕ) : Assn :=
  let embRfn := fun x => embRList.getD x 0
  let J := compactGraph C_R numC N embRfn H_rep
  Assn.list A.outE (Wram.padList (capE + capE) (edgeCells J.edges)) *
  (A.stPtr ↦ J.n) * (A.stPtr + 1 ↦ J.m) *
  (A.stPtr + 2 ↦ hpCur) * (A.stPtr + 3 ↦ eMaxCur) *
  Assn.list A.vOwner (Wram.padList capV (vOwnerPrefix C_R N H_rep numC)) *
  Assn.list A.eSup (Wram.padList capE (eSupPrefix C_R H_rep numC)) *
  Assn.list A.eLocU (Wram.padList capE (eLocUPrefix C_R H_rep numC)) *
  Assn.list A.eLocV (Wram.padList capE (eLocVPrefix C_R H_rep numC)) *
  Assn.list A.repN (repNPrefix H_rep numC) *
  Assn.list A.repPrivOff (repPrivOffPrefix C_R N H_rep numC) *
  Assn.list A.portsData (portsPrefix N embRfn numC) *
  Assn.list A.origVData (origVDataPrefix G L N numC numC) *
  Assn.list A.tblData (Wram.padList tblCap (tblDataPrefix entCur numC))

def rmModLoopSpec (w a : ℕ) (f : ℕ × ℕ → ℕ) (T_full : ℕ × ℕ → ℕ → ℕ) :
    Spec (Graph × Graph × Finset ℕ × ℕ × ℕ × List ℕ × (ℕ → List ℕ) ×
          List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × RmModArrs) where
  pre := fun (G, C_R, R, numC, d, L, N, lid, embRList, capV, capE, portsCap, origVCap, tblCap, hp0, r, A) args =>
    ⨆ arrs : ℕ,
    let eBound := rmModMaxBound f a d
    let T_sub := rmModSubBudget T_full a d
    let sp0 := rmModLoopRemSpace T_sub a d eBound G L N numC 0
    let ct0 := rmModLoopRemCost T_sub a d eBound G L N numC 0
    ⌜args = [arrs, d, numC] ∧
      RmModLoopPre w a f T_full G C_R R numC d L N lid embRList capV capE portsCap origVCap tblCap hp0 r arrs A⌝ *
    Assn.list arrs A.toList *
    rmModReadOnlyMem A G numC L N embRList *
    Assn.list A.lid lid *
    rmModLoopStateMem A numC capV capE portsCap origVCap tblCap C_R.edges hp0 0
      (List.replicate C_R.n 0) (List.replicate C_R.m 0) (List.replicate C_R.m 0) (List.replicate C_R.m 0)
      [] [] [] [] [] [] [] *
    Assn.free hp0 (sp0 + r) *
    $ ((ct0 + 35 * numC + 140 : ℕ) : ℤ)
  post := fun (G, C_R, _R, numC, d, L, N, _lid, embRList, capV, capE, _portsCap, origVCap, tblCap, hp0, r, A) args res =>
    ⨆ (arrs : ℕ) (H_rep : ℕ → Graph) (entries : ℕ → List (ConcreteRow × RowWitness))
      (lid' : List ℕ) (hpEnd : ℕ) (eMax : ℕ),
    let eBound := rmModMaxBound f a d
    let T_sub := rmModSubBudget T_full a d
    let sp0 := rmModLoopRemSpace T_sub a d eBound G L N numC 0
    let embRfn := fun x => embRList.getD x 0
    let J := compactGraph C_R numC N embRfn H_rep
    ⌜args = [arrs, d, numC] ∧ res = 0 ∧
      lid'.length = G.n ∧
      (∀ c < numC, (H_rep c).IsSimple ∧ (N c).length ≤ (H_rep c).n ∧ (H_rep c).n ≤ eBound ∧
        folio (H_rep c) (Finset.range (N c).length) d =
          folio (bucketPieceGraph G L N numC c) (Finset.range (N c).length) d ∧
        IsFolioTable (bucketPieceGraph G L N numC c) (List.range (N c).length) List.nodup_range d (entries c) ∧
        (encodeFolioTable (entries c)).length ≤ T_sub (bucketPieceGraph G L N numC c).size) ∧
      (∀ c < numC, (H_rep c).n ≤ eMax) ∧ eMax ≤ eBound ∧
      J.n ≤ capV ∧ J.m ≤ capE ∧
      (tblDataPrefix entries numC).length ≤ tblCap ∧
      hp0 ≤ hpEnd ∧ hpEnd ≤ hp0 + sp0⌝ *
    Assn.list arrs A.toList *
    rmModReadOnlyMem A G numC L N embRList *
    Assn.list A.lid lid' *
    rmModLoopPostStateMem A G C_R numC L N embRList H_rep entries capV capE origVCap tblCap hpEnd eMax *
    Assn.block hp0 (hpEnd - hp0) *
    Assn.free hpEnd r

theorem rmModLoop_meets {w a : ℕ} {f : ℕ × ℕ → ℕ} {T_full : ℕ × ℕ → ℕ → ℕ}
    {prog : Program} {fIdx oneP finishP : ℕ}
    (hproc : prog.procs[fIdx]? = some (rmModLoopProg oneP finishP))
    (hone : Meets w prog oneP ((rmModOneSpec w a f T_full).withCost fun x _ =>
      rmModOneCost (rmModSubBudget T_full a x.2.2.2.1) a x.2.2.2.1 (rmModMaxBound f a x.2.2.2.1)
        (bucketPieceGraph x.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.1 x.2.2.2.2.2.2.2.2.1).size))
    (hfin : Meets w prog finishP ((rmModLoopFinishSpec w).withCost fun _ _ => 80)) :
    Meets w prog fIdx (rmModLoopSpec w a f T_full) := by
  sep_enter ⟨G, C_R, R, numC, d, L, N, lid, embRList, capV, capE, portsCap, origVCap, tblCap, hp0, r, A⟩ with hpre
  wr_set eBound := rmModMaxBound f a d
  wr_set T_sub := rmModSubBudget T_full a d
  wr_set V := adjOf (vertPairs L G.n numC)
  wr_set embRfn := fun x => embRList.getD x 0
  wr_set sp0 := rmModLoopRemSpace T_sub a d eBound G L N numC 0
  wr_set H0 : ℕ → Graph := fun _ => Graph.mk 0 []
  wr_set ent0 : ℕ → List (ConcreteRow × RowWitness) := fun _ => []
  have hlidLen : lid.length = G.n := hpre.2.2.2.2.2.1
  have hnumCW : numC + 2 < 2 ^ w := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hw2 : 2 < 2 ^ w := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hst0 : rmModLoopStateMem A numC capV capE portsCap origVCap tblCap C_R.edges hp0 0
      (List.replicate C_R.n 0) (List.replicate C_R.m 0) (List.replicate C_R.m 0) (List.replicate C_R.m 0)
      [] [] [] [] [] [] [] =
      rmModLoopStateMem A numC capV capE portsCap origVCap tblCap
        (compactEdgesPrefix C_R N embRfn H0 0) hp0 0
        (vOwnerPrefix C_R N H0 0) (eSupPrefix C_R H0 0) (eLocUPrefix C_R H0 0) (eLocVPrefix C_R H0 0)
        (repNPrefix H0 0) (repPrivOffPrefix C_R N H0 0) (portsPrefix N embRfn 0)
        (origVOffPrefix G L N numC 0) (origVDataPrefix G L N numC 0)
        (tblOffPrefix ent0 0) (tblDataPrefix ent0 0) := by
    simp [compactEdgesPrefix_zero, vOwnerPrefix, eSupPrefix, eLocUPrefix, eLocVPrefix,
      repNPrefix, repPrivOffPrefix, portsPrefix, origVOffPrefix, origVDataPrefix,
      tblOffPrefix, tblDataPrefix, targets]
  sep_apply hst0
  sep_apply (show Assn.free hp0 (sp0 + r) = Assn.block hp0 (hp0 - hp0) * Assn.free hp0 (sp0 + r) by simp)
  sep_for (fun c (st : (ℕ → Graph) × (ℕ → List (ConcreteRow × RowWitness)) × List ℕ × ℕ × ℕ) =>
    ⟨[arrs, d, numC, c, 0],
      c ≤ numC ∧ st.2.2.1.length = G.n ∧ hp0 ≤ st.2.2.2.1 ∧
        st.2.2.2.1 + rmModLoopRemSpace T_sub a d eBound G L N numC c ≤ hp0 + sp0 ∧
        (tblDataPrefix st.2.1 c).length + rmModLoopTblRem (folioTableEncBound a d) G L N numC c ≤ tblCap ∧
        (∀ i < c, (st.1 i).IsSimple ∧ (N i).length ≤ (st.1 i).n ∧ (st.1 i).n ≤ eBound ∧
          folio (st.1 i) (Finset.range (N i).length) d =
            folio (bucketPieceGraph G L N numC i) (Finset.range (N i).length) d ∧
          IsFolioTable (bucketPieceGraph G L N numC i) (List.range (N i).length) List.nodup_range d (st.2.1 i) ∧
          (encodeFolioTable (st.2.1 i)).length ≤ T_sub (bucketPieceGraph G L N numC i).size) ∧
        (∀ i < c, (st.1 i).n ≤ st.2.2.2.2) ∧ st.2.2.2.2 ≤ eBound,
      rmModLoopRemCost T_sub a d eBound G L N numC c + 20 * (numC - c) + 120,
      [Assn.list arrs A.toList,
       rmModReadOnlyMem A G numC L N embRList,
       Assn.list A.lid st.2.2.1,
       rmModLoopStateMem A numC capV capE portsCap origVCap tblCap
         (compactEdgesPrefix C_R N embRfn st.1 c) st.2.2.2.1 st.2.2.2.2
         (vOwnerPrefix C_R N st.1 c) (eSupPrefix C_R st.1 c)
         (eLocUPrefix C_R st.1 c) (eLocVPrefix C_R st.1 c)
         (repNPrefix st.1 c) (repPrivOffPrefix C_R N st.1 c) (portsPrefix N embRfn c)
         (origVOffPrefix G L N numC c) (origVDataPrefix G L N numC c)
         (tblOffPrefix st.2.1 c) (tblDataPrefix st.2.1 c),
       Assn.block hp0 (st.2.2.2.1 - hp0),
       Assn.free st.2.2.2.1 (rmModLoopRemSpace T_sub a d eBound G L N numC c + r)]⟩)
    with ⟨H_rep, entCur, lidCur, hpCur, eMaxCur⟩
  · have hsp_succ := rmModLoopRemSpace_succ T_sub a d eBound G L N hhi
    have hct_succ := rmModLoopRemCost_succ T_sub a d eBound G L N hhi
    have htb_succ := rmModLoopTblRem_succ (folioTableEncBound a d) G L N hhi
    have hvo_len : (vOwnerPrefix C_R N H_rep c).length = privOff H_rep N C_R.n c :=
      vOwnerPrefix_length C_R N H_rep c
    have hH_le_lt : ∀ i < c, (H_rep i).IsSimple ∧ (H_rep i).n ≤ eBound := fun i hi =>
      ⟨(hinv_5 i hi).1, (hinv_5 i hi).2.2.1⟩
    have hcapV : C_R.n + numC * eBound ≤ capV := hpre.2.2.2.2.2.2.2.1
    have hcapE : C_R.m + numC * (eBound * eBound) ≤ capE := hpre.2.2.2.2.2.2.2.2.1
    have hportsCap : portsCap = start N numC := hpre.2.2.2.2.2.2.2.2.2.1
    have horigVCap : origVCap = start (fun k => N k ++ V k) numC := hpre.2.2.2.2.2.2.2.2.2.2.1
    have hvo_cap_c : (vOwnerPrefix C_R N H_rep c).length + eBound ≤ capV := by
      rw [hvo_len]
      have h1 := privOff_le_add_mul (H_rep := H_rep) (N := N) (base := C_R.n) (M := eBound) (c := c)
        (fun i hi => (hH_le_lt i hi).2)
      have h2 : (c + 1) * eBound ≤ numC * eBound := Nat.mul_le_mul_right eBound hhi
      rw [Nat.add_mul, one_mul] at h2; wr_omega
    have hes_eq : ∀ k, (compactEdgesPrefix C_R N embRfn H_rep k).length = glueEdgeOff C_R H_rep k := fun k => by
      induction k with
      | zero => simp [compactEdgesPrefix_zero, glueEdgeOff, Graph.m]
      | succ k ih =>
        rw [compactEdgesPrefix_succ, List.length_append, ih]
        simp [glueEdgeOff, mapRepEdges, Graph.m]
    have hes_eq_c := hes_eq c
    have hcurM_le : (compactEdgesPrefix C_R N embRfn H_rep c).length + eBound * eBound ≤ capE := by
      have h1 := compactEdgesPrefix_length_le (C_R := C_R) (N := N) (embR := embRfn) (H_rep := H_rep)
        (M := eBound) (c := c) hH_le_lt
      have h2 : (c + 1) * (eBound * eBound) ≤ numC * (eBound * eBound) := Nat.mul_le_mul_right _ hhi
      rw [Nat.add_mul, one_mul] at h2; wr_omega
    have hports_len : (portsPrefix N embRfn c).length = start N c := by
      unfold portsPrefix; rw [length_targets, start_map_eq]
    have hports_cap_c : (portsPrefix N embRfn c).length + (N c).length ≤ portsCap := by
      rw [hports_len, hportsCap]
      have h1 := start_mono N (show c + 1 ≤ numC by wr_omega)
      rw [start_succ] at h1; exact h1
    have hov_cap_c : (origVDataPrefix G L N numC c).length + ((N c).length + (V c).length) ≤ origVCap := by
      unfold origVDataPrefix; rw [length_targets, horigVCap]
      have h1 := start_mono (fun k => N k ++ V k) (show c + 1 ≤ numC by wr_omega)
      rw [start_succ, List.length_append] at h1; exact h1
    have hsp_assoc : rmModLoopRemSpace T_sub a d eBound G L N numC c + r =
        rmModOneSpace T_sub a d eBound (bucketPieceGraph G L N numC c).size +
          (rmModLoopRemSpace T_sub a d eBound G L N numC (c + 1) + r) := by wr_omega
    sep_apply (congrArg (Assn.free hpCur) hsp_assoc)
    have honePre : RmModOnePre w a f T_full G R numC d L N lidCur embRList c
        (compactEdgesPrefix C_R N embRfn H_rep c)
        (vOwnerPrefix C_R N H_rep c) (eSupPrefix C_R H_rep c)
        (eLocUPrefix C_R H_rep c) (eLocVPrefix C_R H_rep c)
        (repNPrefix H_rep c) (repPrivOffPrefix C_R N H_rep c)
        (portsPrefix N embRfn c) (origVOffPrefix G L N numC c) (origVDataPrefix G L N numC c)
        (tblOffPrefix entCur c) (tblDataPrefix entCur c)
        capV capE portsCap origVCap tblCap hpCur eMaxCur
        (rmModLoopRemSpace T_sub a d eBound G L N numC (c + 1) + r) arrs A := by
      rcases hpre with ⟨hG, _, _, hComp, hNlt_a, _, hNemb,
        _, _, _, _, _, harrsW, hhp0W,
        hvoW, heSupW, heLocUW, heLocVW, hrnW, hrpoW, hnlW, hvlW, hembW,
        hpdW, hovoW, hovdW, htoW, htdW, h2mW, hGnW, hcapVW, hcapEW,
        hovcW, htcW, _, haW, heB2W, hK2aW, hAllsW, _⟩
      exact ⟨hG, hComp, hhi, hNlt_a c hhi, hinv_1, hNemb c hhi, hvo_cap_c,
       by rw [eSupPrefix_length, hes_eq_c], by rw [eLocUPrefix_length, hes_eq_c],
       by rw [eLocVPrefix_length, hes_eq_c], hcurM_le,
       by simp [repNPrefix], by simp [repPrivOffPrefix], hports_len, hports_cap_c,
       by simp [origVOffPrefix], hov_cap_c, by simp [tblOffPrefix],
       by wr_omega,
       hinv_7, harrsW, by dsimp only [T_sub, eBound, sp0] at hsp_succ hinv_3 hhp0W ⊢; wr_omega,
       hvoW, heSupW, heLocUW, heLocVW, hrnW, hrpoW, hnlW, hvlW, hembW,
       hpdW, hovoW, hovdW, htoW, htdW, h2mW, hGnW, by dsimp only [eBound] at hvo_cap_c ⊢; wr_omega, hcapEW,
       hovcW, htcW, hnumCW, haW, heB2W, hK2aW, hAllsW, hw2⟩
    sep_step from (G, R, numC, d, L, N, lidCur, embRList, c,
        compactEdgesPrefix C_R N embRfn H_rep c,
        vOwnerPrefix C_R N H_rep c, eSupPrefix C_R H_rep c,
        eLocUPrefix C_R H_rep c, eLocVPrefix C_R H_rep c,
        repNPrefix H_rep c, repPrivOffPrefix C_R N H_rep c,
        portsPrefix N embRfn c, origVOffPrefix G L N numC c, origVDataPrefix G L N numC c,
        tblOffPrefix entCur c, tblDataPrefix entCur c,
        capV, capE, portsCap, origVCap, tblCap, hpCur, eMaxCur,
        rmModLoopRemSpace T_sub a d eBound G L N numC (c + 1) + r, A) -- x := oneP(arrs, d, c)
    clear honePre hvo_cap_c hes_eq hes_eq_c hcurM_le hports_len hports_cap_c hov_cap_c hsp_assoc
      hcapV hcapE hportsCap horigVCap hH_le_lt hpre
    let H_next : ℕ → Graph := fun i => if i = c then H else H_rep i
    let ent_next : ℕ → List (ConcreteRow × RowWitness) := fun i => if i = c then entries else entCur i
    have hHc : ∀ i < c, H_next i = H_rep i := fun i hi => by simp [H_next, Nat.ne_of_lt hi]
    have hEc : ∀ i < c, ent_next i = entCur i := fun i hi => by simp [ent_next, Nat.ne_of_lt hi]
    have hst_next :
        rmModLoopStateMem A numC capV capE portsCap origVCap tblCap
          (compactEdgesPrefix C_R N embRfn H_rep c ++
            mapRepEdges N embRfn c (vOwnerPrefix C_R N H_rep c).length H)
          hpNext (max eMaxCur H.n)
          (vOwnerPrefix C_R N H_rep c ++ List.replicate (H.n - (N c).length) (c + 1))
          (eSupPrefix C_R H_rep c ++ List.replicate H.m (c + 1))
          (eLocUPrefix C_R H_rep c ++ H.edges.map Prod.fst)
          (eLocVPrefix C_R H_rep c ++ H.edges.map Prod.snd)
          (repNPrefix H_rep c ++ [H.n])
          (repPrivOffPrefix C_R N H_rep c ++ [(vOwnerPrefix C_R N H_rep c).length])
          (portsPrefix N embRfn c ++ (N c).map embRfn)
          (origVOffPrefix G L N numC c ++ [(origVDataPrefix G L N numC c).length])
          (origVDataPrefix G L N numC c ++ (N c ++ V c))
          (tblOffPrefix entCur c ++ [(tblDataPrefix entCur c).length])
          (tblDataPrefix entCur c ++ encodeFolioTable entries) =
        rmModLoopStateMem A numC capV capE portsCap origVCap tblCap
          (compactEdgesPrefix C_R N embRfn H_next (c + 1)) hpNext (max eMaxCur H.n)
          (vOwnerPrefix C_R N H_next (c + 1)) (eSupPrefix C_R H_next (c + 1))
          (eLocUPrefix C_R H_next (c + 1)) (eLocVPrefix C_R H_next (c + 1))
          (repNPrefix H_next (c + 1)) (repPrivOffPrefix C_R N H_next (c + 1))
          (portsPrefix N embRfn (c + 1))
          (origVOffPrefix G L N numC (c + 1)) (origVDataPrefix G L N numC (c + 1))
          (tblOffPrefix ent_next (c + 1)) (tblDataPrefix ent_next (c + 1)) := by
      congr 1
      · rw [hvo_len, compactEdgesPrefix_succ, compactEdgesPrefix_congr_lt_m hHc, privOff_congr_lt_m hHc]
        simp [H_next]
      · simp only [vOwnerPrefix, vOwnerPrefix_congr_lt hHc, H_next, ↓reduceIte]
      · simp only [eSupPrefix, eSupPrefix_congr_lt hHc, H_next, ↓reduceIte]
      · simp only [eLocUPrefix, eLocUPrefix_congr_lt hHc, H_next, ↓reduceIte]
      · simp only [eLocVPrefix, eLocVPrefix_congr_lt hHc, H_next, ↓reduceIte]
      · rw [repNPrefix_succ, repNPrefix_congr_lt hHc]; simp [H_next]
      · rw [hvo_len, repPrivOffPrefix_succ, repPrivOffPrefix_congr_lt hHc, privOff_congr_lt_m hHc]
      · unfold portsPrefix; rw [targets_succ_eq]
      · simp [origVOffPrefix, origVDataPrefix, List.range_succ, length_targets]
      · unfold origVDataPrefix; rw [targets_succ_eq]
      · rw [tblOffPrefix_succ, tblOffPrefix_congr_lt hEc, tblDataPrefix_congr_lt hEc]
      · unfold tblDataPrefix; rw [targets_succ_eq]
        rw [targets_congr_lt (fun i hi => congrArg encodeFolioTable (hEc i hi).symm)]
        simp [ent_next]
    have htdLen_next : (tblDataPrefix ent_next (c + 1)).length =
        (tblDataPrefix entCur c).length + (encodeFolioTable entries).length := by
      have htd : tblDataPrefix entCur c ++ encodeFolioTable entries = tblDataPrefix ent_next (c + 1) := by
        unfold tblDataPrefix; rw [targets_succ_eq]
        rw [targets_congr_lt (fun i hi => congrArg encodeFolioTable (hEc i hi).symm)]
        simp [ent_next]
      rw [← htd, List.length_append]
    have hblk_merge : Assn.block hp0 (hpCur - hp0) * Assn.block hpCur (hpNext - hpCur) =
        Assn.block hp0 (hpNext - hp0) := by
      rw [block_merge_eq' (by wr_omega)]; exact congrArg (Assn.block hp0) (by wr_omega)
    have hprop_next : ∀ i < c + 1, (H_next i).IsSimple ∧ (N i).length ≤ (H_next i).n ∧ (H_next i).n ≤ eBound ∧
        folio (H_next i) (Finset.range (N i).length) d =
          folio (bucketPieceGraph G L N numC i) (Finset.range (N i).length) d ∧
        IsFolioTable (bucketPieceGraph G L N numC i) (List.range (N i).length) List.nodup_range d (ent_next i) ∧
        (encodeFolioTable (ent_next i)).length ≤ T_sub (bucketPieceGraph G L N numC i).size := by
      intro i hi
      by_cases hic : i < c
      · simp only [H_next, ent_next, Nat.ne_of_lt hic, ↓reduceIte]; exact hinv_5 i hic
      · have hEq : i = c := by wr_omega
        subst i; simp only [H_next, ent_next, ↓reduceIte]
        exact ⟨‹H.IsSimple›, ‹(N c).length ≤ H.n›, ‹H.n ≤ eBound›,
          ‹folio H (Finset.range (N c).length) d = _›, ‹IsFolioTable _ _ _ _ entries›,
          ‹(encodeFolioTable entries).length ≤ T_sub _›⟩
    have heMax_next1 : ∀ i < c + 1, (H_next i).n ≤ max eMaxCur H.n := by
      intro i hi
      by_cases hic : i < c
      · simp only [H_next, Nat.ne_of_lt hic, ↓reduceIte]; exact le_trans (hinv_6 i hic) (Nat.le_max_left _ _)
      · have hEq : i = c := by wr_omega
        subst i; simp only [H_next, ↓reduceIte]; exact Nat.le_max_right _ _
    have heMax_next2 : max eMaxCur H.n ≤ eBound := by wr_omega
    sep_apply hst_next
    sep_apply hblk_merge
    sep_step -- x := 0
    all_goals (dsimp only [T_sub, eBound] at *; wr_omega)
  · rw [rmModLoopRemSpace_end, Nat.add_zero] at hinv_3
    rw [rmModLoopRemSpace_end, Nat.zero_add, rmModLoopRemCost_end]
    rw [rmModLoopTblRem_end, Nat.add_zero] at hinv_4
    have hcapV : C_R.n + numC * eBound ≤ capV := hpre.2.2.2.2.2.2.2.1
    have hcapE : C_R.m + numC * (eBound * eBound) ≤ capE := hpre.2.2.2.2.2.2.2.2.1
    have hportsCap : portsCap = start N numC := hpre.2.2.2.2.2.2.2.2.2.1
    have horigVCap : origVCap = start (fun k => N k ++ V k) numC := hpre.2.2.2.2.2.2.2.2.2.2.1
    have harrsW : arrs + 22 < 2 ^ w := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hovoW : A.origVOff + (numC + 1) < 2 ^ w := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have htoW : A.tblOff + (numC + 1) < 2 ^ w := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    clear hpre
    -- Extract the 4 cells needed by `finishP`, call `finishP`, then re-bundle into `rmModLoopPostStateMem`
    wr_set J := compactGraph C_R numC N embRfn H_rep
    have hJn_eq : (vOwnerPrefix C_R N H_rep numC).length = J.n := vOwnerPrefix_length C_R N H_rep numC
    have hJm_eq : (compactEdgesPrefix C_R N embRfn H_rep numC).length = J.m := rfl
    have hovd_len_eq : (origVDataPrefix G L N numC numC).length = origVCap := by
      simp [origVDataPrefix, length_targets, horigVCap, V]
    have hovo_len_end : (origVOffPrefix G L N numC numC).length = numC := by simp [origVOffPrefix]
    have hto_len_end : (tblOffPrefix entCur numC).length = numC := by simp [tblOffPrefix]
    have hJn_le : J.n ≤ capV := le_trans
      (privOff_le_add_mul (H_rep := H_rep) (N := N) (base := C_R.n) (M := eBound) (c := numC)
        (fun i hi => (hinv_5 i hi).2.2.1)) hcapV
    have hJm_le : J.m ≤ capE := le_trans
      (compactEdgesPrefix_length_le (C_R := C_R) (N := N) (embR := embRfn) (H_rep := H_rep)
        (M := eBound) (c := numC) (fun i hi => ⟨(hinv_5 i hi).1, (hinv_5 i hi).2.2.1⟩)) hcapE
    have hsplit_fin :
        rmModLoopStateMem A numC capV capE portsCap origVCap tblCap
          (compactEdgesPrefix C_R N embRfn H_rep numC) hpCur eMaxCur
          (vOwnerPrefix C_R N H_rep numC) (eSupPrefix C_R H_rep numC)
          (eLocUPrefix C_R H_rep numC) (eLocVPrefix C_R H_rep numC)
          (repNPrefix H_rep numC) (repPrivOffPrefix C_R N H_rep numC) (portsPrefix N embRfn numC)
          (origVOffPrefix G L N numC numC) (origVDataPrefix G L N numC numC)
          (tblOffPrefix entCur numC) (tblDataPrefix entCur numC) =
        rmModRestMem A C_R numC G L N embRList H_rep entCur capV capE tblCap hpCur eMaxCur *
        (A.stPtr + 4 ↦ origVCap) * (A.stPtr + 5 ↦ (tblDataPrefix entCur numC).length) *
        Assn.list A.origVOff (Wram.padList (numC + 1) (origVOffPrefix G L N numC numC)) *
        Assn.list A.tblOff (Wram.padList (numC + 1) (tblOffPrefix entCur numC)) := by
      have hrn_exact : Wram.padList numC (repNPrefix H_rep numC) = repNPrefix H_rep numC := by
        simp [Wram.padList, repNPrefix]
      have hrpo_exact : Wram.padList numC (repPrivOffPrefix C_R N H_rep numC) = repPrivOffPrefix C_R N H_rep numC := by
        simp [Wram.padList, repPrivOffPrefix]
      have hports_exact : Wram.padList portsCap (portsPrefix N embRfn numC) = portsPrefix N embRfn numC := by
        simp [Wram.padList, portsPrefix, length_targets, start_map_eq, hportsCap]
      have hovd_exact : Wram.padList origVCap (origVDataPrefix G L N numC numC) = origVDataPrefix G L N numC numC := by
        simp [Wram.padList, origVDataPrefix, length_targets, horigVCap, V]
      simp only [rmModLoopStateMem, rmModRestMem, hrn_exact, hrpo_exact, hports_exact, hovd_exact,
        hJn_eq, hJm_eq, hovd_len_eq]
      ac_rfl
    sep_apply hsplit_fin
    sep_step from (numC, origVCap, (tblDataPrefix entCur numC).length,
      origVOffPrefix G L N numC numC, tblOffPrefix entCur numC, A) -- x := finishP(arrs, numC)
    have hjoin_post :
        rmModRestMem A C_R numC G L N embRList H_rep entCur capV capE tblCap hpCur eMaxCur *
        (A.stPtr + 4 ↦ origVCap) * (A.stPtr + 5 ↦ (tblDataPrefix entCur numC).length) *
        Assn.list A.origVOff (origVOffPrefix G L N numC numC ++ [origVCap]) *
        Assn.list A.tblOff (tblOffPrefix entCur numC ++ [(tblDataPrefix entCur numC).length]) =
        rmModLoopPostStateMem A G C_R numC L N embRList H_rep entCur capV capE origVCap tblCap hpCur eMaxCur := by
      have hovo_eq : origVOffPrefix G L N numC numC ++ [origVCap] = offsets numC (fun k => N k ++ V k) := by
        rw [horigVCap]; exact offsets_append_end numC (fun k => N k ++ V k)
      have hto_eq : tblOffPrefix entCur numC ++ [(tblDataPrefix entCur numC).length] =
          offsets numC (fun k => encodeFolioTable (entCur k)) := by
        simp only [tblOffPrefix, tblDataPrefix, length_targets]
        exact offsets_append_end numC (fun k => encodeFolioTable (entCur k))
      simp only [rmModLoopPostStateMem, rmModRestMem, hovo_eq, hto_eq]
      ac_rfl
    sep_apply hjoin_post
    refine SE.ret (EvalsTo.const (by wr_omega)) rfl rfl ?_
    simp only [Outcome.value]
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ arrs) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ H_rep) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ entCur) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ lidCur) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ hpCur) le_rfl)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ eMaxCur) le_rfl)
    dsimp only
    have hret_pure : [arrs, d, numC] = [arrs, d, numC] ∧ (0 : ℕ) = 0 ∧
        lidCur.length = G.n ∧
        (∀ c < numC, (H_rep c).IsSimple ∧ (N c).length ≤ (H_rep c).n ∧ (H_rep c).n ≤ eBound ∧
          folio (H_rep c) (Finset.range (N c).length) d =
            folio (bucketPieceGraph G L N numC c) (Finset.range (N c).length) d ∧
          IsFolioTable (bucketPieceGraph G L N numC c) (List.range (N c).length) List.nodup_range d (entCur c) ∧
          (encodeFolioTable (entCur c)).length ≤ T_sub (bucketPieceGraph G L N numC c).size) ∧
        (∀ c < numC, (H_rep c).n ≤ eMaxCur) ∧ eMaxCur ≤ eBound ∧
        J.n ≤ capV ∧ J.m ≤ capE ∧
        (tblDataPrefix entCur numC).length ≤ tblCap ∧
        hp0 ≤ hpCur ∧ hpCur ≤ hp0 + sp0 :=
      ⟨rfl, rfl, hinv_1, hinv_5, hinv_6, hinv_7, hJn_le, hJm_le, hinv_4, hinv_2, hinv_3⟩
    rw [pure_eq_one_m hret_pure, one_mul]
    refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by
      simp only [Expr.size]; wr_omega)) le_rfl) ?_
    rw [mul_comm Assn.gc]
    apply Assn.mul_le_mul_of_le _ le_rfl
    simp only [List.prod_cons, List.prod_nil, mul_one]
    exact le_of_eq (by ac_rfl)
  · have htblCap : rmModLoopTblRem (folioTableEncBound a d) G L N numC 0 ≤ tblCap := hpre.2.2.2.2.2.2.2.2.2.2.2.1
    clear hpre
    simp only [tblDataPrefix, targets, List.range_zero, List.flatMap_nil, List.length_nil, Nat.zero_add]
    exact htblCap

/-! ## Section 4: Pure `GlueLayout` & `liftGlueMem` bridge for Lemma 14.2 -/

/-- Construct `gl : GlueLayout` directly from the postcondition of `rmModLoop_meets`. -/
def mkGlueLayoutOfCompModel
    {G : Graph} (hG : G.IsValid)
    {M : List ℕ} {R : Finset ℕ} (hM_len : M.length = G.n) (hM_set : Wram.markSet M = (R : Set ℕ))
    {numC a d eBound tblCap : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    (hComp : Wram.IsCompOff G (R : Set ℕ) numC L N)
    (hNlt_a : ∀ c < numC, (N c).length < a)
    {H_rep : ℕ → Graph} {entries : ℕ → List (ConcreteRow × RowWitness)}
    (hH_simp : ∀ c < numC, (H_rep c).IsSimple)
    (hH_ge : ∀ c < numC, (N c).length ≤ (H_rep c).n)
    (hH_le : ∀ c < numC, (H_rep c).n ≤ eBound)
    (hH_fol : ∀ c < numC,
      folio (H_rep c) (Finset.range (N c).length) d =
        folio (bucketPieceGraph G L N numC c) (Finset.range (N c).length) d)
    (hH_tbl : ∀ c < numC,
      IsFolioTable (bucketPieceGraph G L N numC c) (List.range (N c).length) List.nodup_range d (entries c))
    (htbl_le : (tblDataPrefix entries numC).length ≤ tblCap) :
    GlueLayout :=
  let C_R := Wram.inducedGraph G M
  let uList := Wram.inducedOrigV G M
  let embR : ℕ → ℕ := fun v => (embRListStep uList G.n C_R.n).getD v 0
  let CG := concreteGlueOfCompact hG hM_len hM_set hComp hH_simp hH_ge
  { G := G
    uList := uList
    c := numC
    d := d
    CG := CG
    entries := fun i => entries i.1
    vOwner := vOwnerPrefix C_R N H_rep numC
    eSup := eSupPrefix C_R H_rep numC
    eOrig := Wram.padList CG.J.m (Wram.inducedOrigE G M)
    eLocU := eLocUPrefix C_R H_rep numC
    eLocV := eLocVPrefix C_R H_rep numC
    repN := repNPrefix H_rep numC
    repPrivOff := repPrivOffPrefix C_R N H_rep numC
    maxA := a
    maxRepN := max a eBound
    wLocCap := tblCap
    vOwner_len := vOwnerPrefix_length C_R N H_rep numC
    vOwner_eq := fun v hv => vOwnerPrefix_getD C_R numC N H_rep hv
    eSup_len := by rw [eSupPrefix_length]; exact (compactGraph_m C_R numC N embR H_rep).symm
    eSup_eq := fun eid heid => by
      have h' : eid < glueEdgeOff C_R H_rep numC := by
        simpa [CG, concreteGlueOfCompact, compactGraph_m] using heid
      exact eSupPrefix_getD C_R numC H_rep h'
    eOrig_len := Wram.length_padList (by
      have h1 : (Wram.inducedOrigE G M).length = C_R.m := by
        simp only [C_R, Wram.inducedGraph, Wram.subGraph, Graph.m, Wram.subEdges, Wram.inducedOrigE, List.length_map]
      have h2 : CG.J.m = glueEdgeOff C_R H_rep numC := compactGraph_m C_R numC N embR H_rep
      rw [h1, h2]; exact base_le_glueEdgeOff C_R H_rep numC)
    eOrig_eq := fun eid heid h0 => by
      have hCRm : eid < C_R.m := by
        by_contra hge; push Not at hge
        have h' : eid < glueEdgeOff C_R H_rep numC := by
          simpa [CG, concreteGlueOfCompact, compactGraph_m] using heid
        obtain ⟨c, hc, h1, h2⟩ := exists_edgeInterval (C_R := C_R) (numC := numC) (H_rep := H_rep) hge h'
        have := glueESup_piece (C_R := C_R) (numC := numC) (H_rep := H_rep) hc h1 h2
        change glueESup C_R numC H_rep eid = 0 at h0; wr_omega
      have h1 : (Wram.inducedOrigE G M).length = C_R.m := by
        simp only [C_R, Wram.inducedGraph, Wram.subGraph, Graph.m, Wram.subEdges, Wram.inducedOrigE, List.length_map]
      unfold Wram.padList
      rw [List.getD_append _ _ _ _ (by wr_omega)]; rfl
    eLocU_len := by rw [eLocUPrefix_length]; exact (compactGraph_m C_R numC N embR H_rep).symm
    eLocV_len := by rw [eLocVPrefix_length]; exact (compactGraph_m C_R numC N embR H_rep).symm
    eLoc_spec := fun eid heid i hsup => by
      have h' : eid < glueEdgeOff C_R H_rep numC := by
        simpa [CG, concreteGlueOfCompact, compactGraph_m] using heid
      have hge : C_R.m ≤ eid := by
        by_contra hlt; push Not at hlt
        have := glueESup_ctx (C_R := C_R) (numC := numC) (H_rep := H_rep) hlt
        change glueESup C_R numC H_rep eid = i.1 + 1 at hsup; wr_omega
      obtain ⟨c, hc, h1, h2⟩ := exists_edgeInterval (C_R := C_R) (numC := numC) (H_rep := H_rep) hge h'
      have hs := glueESup_piece (C_R := C_R) (numC := numC) (H_rep := H_rep) hc h1 h2
      have hci : c = i.1 := by change glueESup C_R numC H_rep eid = i.1 + 1 at hsup; wr_omega
      subst hci
      wr_set t := eid - glueEdgeOff C_R H_rep i.1
      have ht : t < (H_rep i.1).m := by simp only [glueEdgeOff] at h2; wr_omega
      have heid_eq : eid = glueEdgeOff C_R H_rep i.1 + t := by wr_omega
      rw [heid_eq]
      obtain ⟨hu, hv⟩ := eLocPrefix_getD_piece C_R numC H_rep i.2 ht
      rw [hu, hv]
      have hmem : (H_rep i.1).edges.getD t (0, 0) ∈ (H_rep i.1).edges := by
        rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
      obtain ⟨hlu, hlv⟩ := (hH_simp i.1 i.2).1 _ hmem
      have hne : ((H_rep i.1).edges.getD t (0, 0)).1 ≠ ((H_rep i.1).edges.getD t (0, 0)).2 :=
        (hH_simp i.1 i.2).2.1 _ hmem
      have hadj : (H_rep i.1).adj.Adj ((H_rep i.1).edges.getD t (0, 0)).1 ((H_rep i.1).edges.getD t (0, 0)).2 :=
        ⟨hne, (H_rep i.1).edges.getD t (0, 0), hmem, Or.inl ⟨rfl, rfl⟩⟩
      have hedge := compactGraph_edge_piece (C_R := C_R) (numC := numC) (N := N) (embR := embR) (H_rep := H_rep) i.2 ht
      exact ⟨hlu, hlv, hedge, hadj⟩
    repN_len := by simp [repNPrefix]
    repN_eq := fun i => by
      rw [List.getD_eq_getElem _ _ (by simp [repNPrefix, i.2])]
      simp [repNPrefix, CG, concreteGlueOfCompact]
    repPrivOff_len := by simp [repPrivOffPrefix]
    repPrivOff_spec := fun i => by
      have hget : (repPrivOffPrefix C_R N H_rep numC).getD i.1 0 = privOff H_rep N C_R.n i.1 := by
        rw [List.getD_eq_getElem _ _ (by simp [repPrivOffPrefix, i.2])]
        simp [repPrivOffPrefix]
      rw [hget]
      refine ⟨?_, fun w _ => ?_⟩
      · have h1 : privOff H_rep N C_R.n (i.1 + 1) ≤ privOff H_rep N C_R.n numC :=
          privOff_mono H_rep N C_R.n i.2
        simpa [privOff, CG, concreteGlueOfCompact, compactGraph] using h1
      · simp only [CG, concreteGlueOfCompact, mapRepVert, List.length_map]
        split_ifs with hlt
        · rw [List.getD_eq_getElem ((N i.1).map _) 0 (by simp [hlt]), List.getElem_map,
            List.getD_eq_getElem (N i.1) 0 hlt]
        · rfl
    folio_eq := fun i => by
      change folio (bucketPieceGraph G L N numC i.1) (Finset.range ((N i.1).map embR).length) d =
        folio (H_rep i.1) (Finset.range ((N i.1).map embR).length) d
      rw [List.length_map]
      exact (hH_fol i.1 i.2).symm
    tbl_valid := fun i => by
      change IsFolioTable (bucketPieceGraph G L N numC i.1) (List.range ((N i.1).map embR).length)
        List.nodup_range d (entries i.1)
      simpa only [List.length_map] using hH_tbl i.1 i.2
    maxA_ge := fun i => by
      simp only [CG, concreteGlueOfCompact, List.length_map]
      exact Nat.le_of_lt (hNlt_a i.1 i.2)
    maxRepN_ge := fun i => le_trans (hH_le i.1 i.2) (Nat.le_max_right a eBound)
    maxA_le_maxRepN := Nat.le_max_left a eBound
    wLocCap_ge := fun i e he => by
      have h1 : e.2.encode.length ≤ (encodeFolioTable (entries i.1)).length := by
        unfold encodeFolioTable
        have hsum : (e.1.encode ++ e.2.encode).length ≤
            ((entries i.1).flatMap (fun p => p.1.encode ++ p.2.encode)).length := by
          rw [List.length_flatMap]
          have h2 : (e.1.encode ++ e.2.encode).length ∈
              ((entries i.1).map (fun p => (p.1.encode ++ p.2.encode).length)) :=
            List.mem_map.mpr ⟨e, he, rfl⟩
          exact List.le_sum_of_mem h2
        simp only [List.length_cons, List.length_append] at hsum ⊢; wr_omega
      have h2 : (encodeFolioTable (entries i.1)).length ≤ (tblDataPrefix entries numC).length := by
        unfold tblDataPrefix; rw [length_targets]
        have hm := start_mono (fun k => encodeFolioTable (entries k)) (show i.1 + 1 ≤ numC by exact i.2)
        rw [start_succ] at hm; wr_omega
      wr_omega }

/-! ### Heap-layout equalities linking `rmModLoopSpec.post` to `liftGlueMem` -/

lemma padList_split_exact {cap : ℕ} {xs : List ℕ} (_h : xs.length ≤ cap) (a : ℕ) :
    Assn.list a (Wram.padList cap xs) =
      Assn.list a xs * Assn.list (a + xs.length) (List.replicate (cap - xs.length) 0) := by
  unfold Wram.padList; rw [Assn.list_append]

lemma adj_portsFn_eq_of_compModel (gl : GlueLayout) (numC : ℕ) (N : ℕ → List ℕ) (embRfn : ℕ → ℕ)
    (hc : gl.c = numC)
    (hports : ∀ i < numC, gl.portsFn i = (N i).map embRfn)
    (noff portsData : ℕ) :
    Assn.list noff (offsets numC N) * Assn.list portsData (portsPrefix N embRfn numC) =
      Assn.adj noff portsData gl.c gl.portsFn := by
  subst hc
  rw [← adj_eq]
  have hoff : offsets gl.c N = offsets gl.c gl.portsFn := by
    unfold offsets
    refine List.map_congr_left fun i hi => ?_
    have hi' : i ≤ gl.c := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
    rw [← start_map_eq N embRfn i]
    exact start_congr_lt fun j hj => (hports j (lt_of_lt_of_le hj hi')).symm
  have htgt : portsPrefix N embRfn gl.c = targets gl.c gl.portsFn :=
    targets_congr_lt fun j hj => (hports j hj).symm
  rw [hoff, htgt]

lemma adj_origVFn_eq_of_compModel (gl : GlueLayout) (G : Graph) (L : List ℕ) (N : ℕ → List ℕ) (numC : ℕ)
    (hc : gl.c = numC)
    (horigV : ∀ i < numC, gl.origVFn i = N i ++ adjOf (vertPairs L G.n numC) i)
    (origVOff origVData : ℕ) :
    Assn.list origVOff (offsets numC (fun k => N k ++ adjOf (vertPairs L G.n numC) k)) *
        Assn.list origVData (origVDataPrefix G L N numC numC) =
      Assn.adj origVOff origVData gl.c gl.origVFn := by
  subst hc
  rw [← adj_eq]
  have hoff : offsets gl.c (fun k => N k ++ adjOf (vertPairs L G.n gl.c) k) = offsets gl.c gl.origVFn := by
    unfold offsets
    refine List.map_congr_left fun i hi => ?_
    have hi' : i ≤ gl.c := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
    exact start_congr_lt fun j hj => (horigV j (lt_of_lt_of_le hj hi')).symm
  have htgt : origVDataPrefix G L N gl.c gl.c = targets gl.c gl.origVFn :=
    targets_congr_lt fun j hj => (horigV j hj).symm
  rw [hoff, htgt]

lemma adj_tblFn_eq_of_compModel (gl : GlueLayout) (entries : ℕ → List (ConcreteRow × RowWitness)) (numC : ℕ)
    (hc : gl.c = numC)
    (htbl : ∀ i < numC, gl.tblFn i = encodeFolioTable (entries i))
    (tblOff tblData : ℕ) :
    Assn.list tblOff (offsets numC (fun k => encodeFolioTable (entries k))) *
        Assn.list tblData (tblDataPrefix entries numC) =
      Assn.adj tblOff tblData gl.c gl.tblFn := by
  subst hc
  rw [← adj_eq]
  have hoff : offsets gl.c (fun k => encodeFolioTable (entries k)) = offsets gl.c gl.tblFn := by
    unfold offsets
    refine List.map_congr_left fun i hi => ?_
    have hi' : i ≤ gl.c := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
    exact start_congr_lt fun j hj => (htbl j (lt_of_lt_of_le hj hi')).symm
  have htgt : tblDataPrefix entries gl.c = targets gl.c gl.tblFn :=
    targets_congr_lt fun j hj => (htbl j hj).symm
  rw [hoff, htgt]

/-- Zero-copy split of `Assn.adj eoff elist (numC + 1) E` into `Assn.adj eoff elist numC gl.origEFn`
plus the trailing context-edge sentinel cell and bucket! -/
lemma adj_origEFn_split_of_compModel (gl : GlueLayout) (G : Graph) (L : List ℕ) (numC : ℕ)
    (hc : gl.c = numC)
    (horigE : ∀ i < numC, gl.origEFn i = adjOf (edgePairs G L numC) i)
    (eoff elist : ℕ) :
    Assn.adj eoff elist (numC + 1) (adjOf (edgePairs G L numC)) =
      Assn.adj eoff elist gl.c gl.origEFn *
      (eoff + (numC + 1) ↦ start (adjOf (edgePairs G L numC)) (numC + 1)) *
      Assn.list (elist + start (adjOf (edgePairs G L numC)) numC) (adjOf (edgePairs G L numC) numC) := by
  subst hc
  wr_set E := adjOf (edgePairs G L gl.c)
  rw [← adj_eq, ← adj_eq]
  have hoff_split : offsets (gl.c + 1) E = offsets gl.c E ++ [start E (gl.c + 1)] := by
    unfold offsets; rw [List.range_succ, List.map_append, List.map_singleton]
  have htgt_split : targets (gl.c + 1) E = targets gl.c E ++ E gl.c := targets_succ_eq E gl.c
  have hoff_eq : offsets gl.c E = offsets gl.c gl.origEFn := by
    unfold offsets
    refine List.map_congr_left fun i hi => ?_
    have hi' : i ≤ gl.c := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
    exact start_congr_lt fun j hj => (horigE j (lt_of_lt_of_le hj hi')).symm
  have htgt_eq : targets gl.c E = targets gl.c gl.origEFn :=
    targets_congr_lt fun j hj => (horigE j hj).symm
  rw [hoff_split, htgt_split, Assn.list_append, Assn.list_append, length_offsets, length_targets,
    hoff_eq, htgt_eq]
  simp only [Assn.list, mul_one]
  ac_rfl

/-- Verifies the 4 pointwise `gl.*Fn` equalities for `gl = mkGlueLayoutOfCompModel ...`. -/
lemma mkGlueLayout_fns_eq
    {G : Graph} (hG : G.IsValid)
    {M : List ℕ} {R : Finset ℕ} (hM_len : M.length = G.n) (hM_set : Wram.markSet M = (R : Set ℕ))
    {numC a d eBound tblCap : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    (hComp : Wram.IsCompOff G (R : Set ℕ) numC L N)
    (hNlt_a : ∀ c < numC, (N c).length < a)
    {H_rep : ℕ → Graph} {entries : ℕ → List (ConcreteRow × RowWitness)}
    (hH_simp : ∀ c < numC, (H_rep c).IsSimple)
    (hH_ge : ∀ c < numC, (N c).length ≤ (H_rep c).n)
    (hH_le : ∀ c < numC, (H_rep c).n ≤ eBound)
    (hH_fol : ∀ c < numC,
      folio (H_rep c) (Finset.range (N c).length) d =
        folio (bucketPieceGraph G L N numC c) (Finset.range (N c).length) d)
    (hH_tbl : ∀ c < numC,
      IsFolioTable (bucketPieceGraph G L N numC c) (List.range (N c).length) List.nodup_range d (entries c))
    (htbl_le : (tblDataPrefix entries numC).length ≤ tblCap) :
    let gl := mkGlueLayoutOfCompModel hG hM_len hM_set hComp hNlt_a hH_simp hH_ge hH_le hH_fol hH_tbl htbl_le
    let embR : ℕ → ℕ := fun v => (embRListStep (Wram.inducedOrigV G M) G.n (Wram.inducedGraph G M).n).getD v 0
    (∀ i < numC, gl.portsFn i = (N i).map embR) ∧
    (∀ i < numC, gl.origVFn i = N i ++ adjOf (vertPairs L G.n numC) i) ∧
    (∀ i < numC, gl.origEFn i = adjOf (edgePairs G L numC) i) ∧
    (∀ i < numC, gl.tblFn i = encodeFolioTable (entries i)) := by
  intro gl embR
  refine ⟨fun i hi => by simp [gl, mkGlueLayoutOfCompModel, GlueLayout.portsFn, hi, concreteGlueOfCompact, embR],
    fun i hi => ?_, fun i hi => ?_,
    fun i hi => by simp [gl, mkGlueLayoutOfCompModel, GlueLayout.tblFn, hi]⟩
  · simp only [gl, mkGlueLayoutOfCompModel, GlueLayout.origVFn, hi, ↓reduceDIte, concreteGlueOfCompact]
    apply List.ext_getElem (by simp [bucketPieceGraph, pieceVerts])
    intro k hk _
    have hk' : k < (N i ++ pieceVerts L G.n numC i).length := by simpa [bucketPieceGraph] using hk
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ hk']; rfl
  · simp only [gl, mkGlueLayoutOfCompModel, GlueLayout.origEFn, hi, ↓reduceDIte, concreteGlueOfCompact]
    apply List.ext_getElem (by simp [bucketPieceGraph, Graph.m, pieceEdgeIds])
    intro k hk _
    have hk' : k < (pieceEdgeIds G L numC i).length := by simpa [bucketPieceGraph, Graph.m] using hk
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ hk']; rfl

/-! ## Section 5: Deterministic linkable module `rmCompModelMod` -/

/-- Deterministic linkable module for the model-mode component loop (`RootedMinorCompModelParts` +
`RootedMinorCompModelAlgo`), parameterized by the recursive model-mode procedure name `recFullName`. -/
def rmCompModelMod (recFullName : String) : Module String := ⟨[
  ("rm_modOneRec", fun idx => rmModOneRecProg (idx "rm_valBuildPiece") (idx recFullName) (idx "copy")),
  ("rm_modOneReal", fun idx => rmModOneRealProg (idx "rm_realizeFromSrc")),
  ("rm_modOneGlueA", fun idx => rmModOneGlueAProg (idx "emitReplacement") (idx "fill") (idx "rm_fillPieceEdgeMeta")),
  ("rm_modOneGlueB", fun idx => rmModOneGlueBProg (idx "rm_copyMappedPorts") (idx "rm_copyOrigVerts") (idx "rm_updateMax")),
  ("rm_modOne", fun idx => rmModOneProg (idx "rm_modOneRec") (idx "rm_modOneReal")
    (idx "rm_modOneGlueA") (idx "rm_modOneGlueB")),
  ("rm_modLoopFinish", fun _ => rmModLoopFinishProg),
  ("rm_modLoop", fun idx => rmModLoopProg (idx "rm_modOne") (idx "rm_modLoopFinish"))
]⟩

theorem rmCompModelMod_noRand (recFullName : String) : (rmCompModelMod recFullName).NoRand := by
  unfold rmCompModelMod; wram_no_rand

end MinorDecomp

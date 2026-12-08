module

public import MinorDecomp.Society.CylMainMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Top-level `Cylinder` program and correctness for Lemma 8.1

This file implements and verifies the top-level deterministic word-RAM program `cylMain` for
**Lemma 8.1 (`Cylinder`)** (`lem:promised-cylinder`) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

- Calls `Disk(G, Ω)` (Lemma 8.3).
- On a hit (`flag = 1`), calls `cylMainHit` (`cylMain_hit_branch`) to turn the ordinary rendition
  into a cylindrical rendition with one empty vortex cell (`cylDistRend`).
- On a miss (`flag = 0`), chains the five verified non-rural stage lemmas
  `cylMain_miss_A1 → cylMain_miss_A2 → cylMain_miss_B1 → cylMain_miss_B2 → cylMain_miss_C`,
  producing a cylindrical rendition of `(G, Ω)` of depth at most `18 * u + 4`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Top-level deterministic word-RAM program for **Lemma 8.1 (`Cylinder`)**:
runs `Disk(G, Ω)` and dispatches to `cylMainHit` on a hit (`flag = 1`) or the five non-rural
stages `cylMainMissA1 → cylMainMissA2 → cylMainMissB1 → cylMainMissB2 → cylMainMissC` on a miss. -/
wram_def cylMain (diskP hitP missA1P missA2P missB1P missB2P missCP : ℕ) (u, a, sLen, h) {
  infoPtr := h + 2
  hp0 := h + 12
  vD := diskP(a, sLen, hp0)
  flag := mem[hp0]
  if flag == 1 {
    rPtr := mem[hp0 + 2]
    rLen := mem[hp0 + 3]
    vEnd := hitP(rPtr, rLen, h, vD)
    return vEnd
  } else {
    gN := mem[a]
    gM := mem[a + 1]
    gSz := gN + gM
    omLen := mem[a + 2 + gM + gM]
    hpA1 := missA1P(u, a, omLen, infoPtr, vD)
    hpA2 := missA2P(a, infoPtr, hpA1)
    hpB1 := missB1P(gSz, omLen, infoPtr, hpA2)
    hpB2 := missB2P(u, omLen, infoPtr, hpB1)
    vEnd := missCP(u, h, infoPtr, hpB2)
    return vEnd
  }
}

section
attribute [local irreducible] cylA1LiveAssn cylA2LiveAssn cylB1LiveAssn
  cylA1LiveRest cylA2LiveRest cylB1LiveRest
  cylCompactScrAssn cylTorsoScrAssn cylLiftLiveAssn cylRelabelSocSpace
  cylMissA1Space cylMissA2Space cylMissB1Space cylMissB2Space cylMissCSpace
  cylMissA1Cost cylMissA2Cost cylMissB1Cost cylMissB2Cost cylMissCCost cylBudget
  compactOrderBound sumBoundCost rimBudgetRange cylCompactOnRelabBudget linkedBagTimeConst liftTimeConst

private def cylMainNames : List String :=
  ["u", "a", "sLen", "h", "infoPtr", "hp0", "vD", "flag", "rPtr", "rLen", "vEnd",
   "gN", "gM", "gSz", "omLen", "hpA1", "hpA2", "hpB1", "hpB2"]

private lemma SE.conseq_atoms {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs Hs' : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l c Hs' s Q) (hle : Hs.prod ≤ Hs'.prod) :
    SE w p names l c Hs s Q :=
  h.conseq (fun _ => le_trans (Assn.mul_le_mul_of_le le_rfl hle) (Assn.le_mul_gc _))
    (fun _ _ => Assn.le_mul_gc _)

/-- Hit branch of `cylMain` (`Disk` returned an ordinary rendition `R_G`). -/
private theorem cylMain_hit_branch {w C_disk u a h vD bPtr outPtr r : ℕ}
    {T : ℕ → ℕ → ℕ} {p : Program} {hitP : ℕ} {S : Society} {M_B : List ℕ} {R_G : Rendition}
    {c0 : ℤ}
    (hhit : Meets w p hitP (cylMainHitSpec w))
    (hB_hit : 100 * C_disk * (S.size + 1) + 10000 ≤ T u S.size)
    (hhFit : h + T u S.size + r < 2 ^ w)
    (hbPtr_lo : h + 12 + 4 ≤ bPtr) (hbPtr_hi : bPtr + M_B.length ≤ outPtr)
    (hout_hi : outPtr + R_G.encode.length ≤ vD)
    (hvD_hi : vD ≤ h + 12 + C_disk * (S.size + 1))
    (hRG_rend : R_G.IsRendition S) (hRG_ord : R_G.IsOrdinary)
    (hc0 : ((30 * R_G.encode.length + 760 : ℕ) : ℤ) + 30 ≤ c0) :
    SE w p cylMainNames
      [u, a, S.encode.length, h, h + 2, h + 12, vD, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      c0
      [Assn.list a S.encode, h ↦ 0, h + 1 ↦ 0,
       h + 2 ↦ 0, h + 2 + 1 ↦ 0, h + 2 + 2 ↦ 0, h + 2 + 3 ↦ 0, h + 2 + 4 ↦ 0,
       h + 2 + 5 ↦ 0, h + 2 + 6 ↦ 0, h + 2 + 7 ↦ 0, h + 2 + 8 ↦ 0, h + 2 + 9 ↦ 0,
       h + 12 ↦ 1, h + 12 + 1 ↦ bPtr, h + 12 + 2 ↦ outPtr, h + 12 + 3 ↦ R_G.encode.length,
       Assn.block (h + 12 + 4) (bPtr - (h + 12 + 4)), Assn.list bPtr M_B,
       Assn.block (bPtr + M_B.length) (outPtr - (bPtr + M_B.length)),
       Assn.list outPtr R_G.encode,
       Assn.block (outPtr + R_G.encode.length) (vD - (outPtr + R_G.encode.length)),
       Assn.free vD (T u S.size - 12 - C_disk * (S.size + 1) + r)]
      (Stmt.seq (Stmt.assign 8 (.load (.bin .add (.reg 5) (.const 2))))
        (Stmt.seq (Stmt.assign 9 (.load (.bin .add (.reg 5) (.const 3))))
          (Stmt.seq (Stmt.call 10 hitP [.reg 8, .reg 9, .reg 3, .reg 6])
            (Stmt.ret (.reg 10)))))
      (fun o _ => (cylinderSpec w T).post (u, S, r) [u, a, S.encode.length, h] o.value) := by
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylinderSpec w T).post (u, S, r) [u, a, S.encode.length, h] o.value) = postFn
  wr_set Btot := T u S.size
  wr_set tDisk := C_disk * (S.size + 1)
  have h100 : 100 * tDisk = 100 * C_disk * (S.size + 1) := by dsimp only [tDisk]; ring
  have hRG_len_le : R_G.encode.length ≤ tDisk := by wr_omega
  have h1 : h + 12 + 2 < 2 ^ w := by wr_omega
  have h2 : h + 12 + 3 < 2 ^ w := by wr_omega
  sep_step; sep_step -- rPtr, rLen
  subst hrLen
  have hrem_hit : Btot - 12 - tDisk + r =
      (R_G.encode.length + 20) + ((Btot - 12 - tDisk - (R_G.encode.length + 20)) + r) := by
    wr_omega
  sep_apply (congrArg (Assn.free vD) hrem_hit)
  sep_step from (S, R_G, (Btot - 12 - tDisk - (R_G.encode.length + 20)) + r)
    with hRdist_len hRdist_rend hRdist_cyl hRdist_dep -- vEnd := hitP(...)
  sep_apply cylM_info10_collapse (infoPtr := h + 2)
  sep_apply cylMain_disk_hit_collapse hbPtr_lo hbPtr_hi hout_hi
  sep_apply cylM_free_drop
  have hdep18 := hRdist_dep (18 * u + 4)
  sep_step -- return vEnd
  subst hPost; dsimp only [cylinderSpec]
  sep_exists a, h, vD, (cylDistRend R_G)

/-- Miss Stage A1 step of `cylMain`: runs `missA1P` and passes the updated state to `hcont`. -/
private theorem cylMain_miss_A1 {w C'_lean u a h vD remA1 : ℕ}
    {C_lean m_rm T_m : ℕ → ℕ} {p : Program} {missA1P : ℕ} {S : Society}
    {F : Assn} {rest : Stmt} {Q : Outcome → Regs → Assn} {c0 : ℤ}
    (hA1 : Meets w p missA1P (cylMainMissA1Spec w C_lean C'_lean m_rm T_m))
    (hu : 4 ≤ u) (hS : S.IsValid)
    (hM_lt : compactOrderBound m_rm (cylK u) < 2 ^ w)
    (h2k_lt : 2 * cylK u < 2 ^ w) (hw3 : 3 < 2 ^ w)
    (haFit : a + S.encode.length < 2 ^ w) (_hinfoFit : h + 2 + 10 < 2 ^ w)
    (hfit_A1 : vD + cylMissA1Space C_lean C'_lean T_m u S + remA1 < 2 ^ w)
    (hcont : ∀ (hpA1 hp1 : ℕ) (M_R : List ℕ) (R : Finset ℕ),
      vD ≤ hp1 →
      hp1 + cylRelabelSocSpace S.graph.n S.graph.m S.sites.length ≤ hpA1 →
      hpA1 ≤ vD + cylMissA1Space C_lean C'_lean T_m u S →
      M_R.length = S.graph.n → Wram.markSet M_R = (R : Set ℕ) →
      IsLinkedBag S.graph S.sites.toFinset R (cylK u) →
      SE w p cylMainNames
        [u, a, S.encode.length, h, h + 2, h + 12, vD, 0, 0, 0, 0,
         S.graph.n, S.graph.m, S.size, S.sites.length, hpA1, 0, 0, 0]
        (c0 - (cylMissA1Cost C_lean C'_lean T_m u S : ℤ) - 20)
        [F, Assn.list a S.encode,
         h + 2 ↦ hp1 + S.graph.n,
         h + 2 + 3 ↦ hp1 + S.graph.n + S.graph.n + S.graph.encode.length,
         h + 2 + 4 ↦ cylM m_rm u,
         h + 2 + 9 ↦ buildPermCount M_R S.graph.n,
         cylA1LiveAssn vD hp1 hpA1 S M_R,
         Assn.free hpA1 remA1]
        rest Q) :
    SE w p cylMainNames
      [u, a, S.encode.length, h, h + 2, h + 12, vD, 0, 0, 0, 0,
       S.graph.n, S.graph.m, S.size, S.sites.length, 0, 0, 0, 0]
      c0
      [F, Assn.list a S.encode,
       h + 2 ↦ 0, h + 2 + 3 ↦ 0, h + 2 + 4 ↦ 0, h + 2 + 9 ↦ 0,
       Assn.free vD (cylMissA1Space C_lean C'_lean T_m u S + remA1)]
      (Stmt.seq (Stmt.call 15 missA1P [.reg 0, .reg 1, .reg 14, .reg 4, .reg 6]) rest) Q := by
  sep_step from (u, S, remA1) with hhp1_lo hhpA1_lo hhpA1_hi hMR_len hMR_set hLinked_R
  exact SE.credits_le (SE.conseq_atoms
    (hcont hpA1 hp1 M_R R hhp1_lo hhpA1_lo hhpA1_hi hMR_len hMR_set hLinked_R)
    (le_of_eq (by simp only [List.prod_cons, List.prod_nil, mul_one]))) (by wr_omega)

/-- Miss Stage A2 step of `cylMain`: runs `missA2P` and passes the updated state to `hcont`. -/
private theorem cylMain_miss_A2 {w C_disk u a h vD hp1 hpA1 remA2 : ℕ}
    {m_rm : ℕ → ℕ} {T_rm : ℕ × ℕ → ℕ → ℕ} {p : Program} {missA2P : ℕ}
    {S : Society} {M_R : List ℕ} {R : Finset ℕ}
    {F : Assn} {rest : Stmt} {Q : Outcome → Regs → Assn} {c0 : ℤ}
    (hA2 : Meets w p missA2P (cylMainMissA2Spec w C_disk m_rm T_rm))
    (hu : 4 ≤ u) (hS : S.IsValid) (hcross : S.HasProperCross)
    (hMR_len : M_R.length = S.graph.n) (hMR_set : Wram.markSet M_R = (R : Set ℕ))
    (hLinked_R : IsLinkedBag S.graph S.sites.toFinset R (cylK u))
    (hhp1_lo : vD ≤ hp1)
    (hhpA1_lo : hp1 + cylRelabelSocSpace S.graph.n S.graph.m S.sites.length ≤ hpA1)
    (haFit : a + S.encode.length < 2 ^ w) (_hinfoFit : h + 2 + 10 < 2 ^ w)
    (hfit_A2 : hpA1 + cylMissA2Space C_disk m_rm T_rm u S.size + remA2 < 2 ^ w)
    (hcont : ∀ (hpA2 : ℕ) (outA2 : CylA2Out),
      let π : ℕ → ℕ := fun x => (buildPermArr M_R S.graph.n).getD x 0
      outA2.Valid m_rm u S M_R hpA1 hpA2 →
      hpA2 ≤ hpA1 + cylMissA2Space C_disk m_rm T_rm u S.size →
      SE w p cylMainNames
        [u, a, S.encode.length, h, h + 2, h + 12, vD, 0, 0, 0, 0,
         S.graph.n, S.graph.m, S.size, S.sites.length, hpA1, hpA2, 0, 0]
        (c0 - (cylMissA2Cost C_disk m_rm T_rm u S.size : ℤ) - 20)
        [F, Assn.list a S.encode,
         h + 2 ↦ hp1 + S.graph.n,
         h + 2 + 1 ↦ hpA1,
         h + 2 + 2 ↦ outA2.stPtr + 3,
         h + 2 + 3 ↦ hp1 + S.graph.n + S.graph.n + S.graph.encode.length,
         h + 2 + 4 ↦ cylM m_rm u,
         h + 2 + 5 ↦ outA2.bPtr,
         h + 2 + 9 ↦ buildPermCount M_R S.graph.n,
         cylA1LiveAssn vD hp1 hpA1 S M_R,
         cylA2LiveAssn hpA1 hpA2 (hp1 + S.graph.n + S.graph.n)
           (hp1 + S.graph.n + S.graph.n + S.graph.encode.length)
           (relabelGraph π S.graph) (buildPermCount M_R S.graph.n) (cylM m_rm u) outA2,
         Assn.free hpA2 remA2]
        rest Q) :
    SE w p cylMainNames
      [u, a, S.encode.length, h, h + 2, h + 12, vD, 0, 0, 0, 0,
       S.graph.n, S.graph.m, S.size, S.sites.length, hpA1, 0, 0, 0]
      c0
      [F, Assn.list a S.encode,
       h + 2 ↦ hp1 + S.graph.n, h + 2 + 1 ↦ 0, h + 2 + 2 ↦ 0,
       h + 2 + 3 ↦ hp1 + S.graph.n + S.graph.n + S.graph.encode.length,
       h + 2 + 4 ↦ cylM m_rm u, h + 2 + 5 ↦ 0,
       h + 2 + 9 ↦ buildPermCount M_R S.graph.n,
       cylA1LiveAssn vD hp1 hpA1 S M_R,
       Assn.free hpA1 (cylMissA2Space C_disk m_rm T_rm u S.size + remA2)]
      (Stmt.seq (Stmt.call 16 missA2P [.reg 1, .reg 4, .reg 15]) rest) Q := by
  sep_step from (u, S, M_R, vD, hp1, remA2) with houtA2_val hhpA2_hi
  · exact SE.credits_le (SE.conseq_atoms
      (hcont hpA2 out houtA2_val hhpA2_hi)
      (le_of_eq (by simp only [List.prod_cons, List.prod_nil, mul_one]))) (by wr_omega)
  · exact hMR_set
  · exact hLinked_R

/-- Miss Stage B1 step of `cylMain`: extracts `Ω₁`, `J`, `M_B`, runs `missB1P`, restores the
borrowed live assertions, and passes the updated state to `hcont`. -/
private theorem cylMain_miss_B1 {w u a h vD hp1 hpA1 hpA2 remB1 : ℕ}
    {m_rm : ℕ → ℕ} {p : Program} {missB1P : ℕ}
    {S : Society} {M_R : List ℕ} {R : Finset ℕ} {outA2 : CylA2Out}
    {F : Assn} {rest : Stmt} {Q : Outcome → Regs → Assn} {c0 : ℤ}
    (hB1 : Meets w p missB1P (cylMainMissB1Spec w))
    (hS : S.IsValid) (hM3 : 3 ≤ cylM m_rm u)
    (hΩ4 : 4 ≤ S.sites.length) (hΩ_le : S.sites.length ≤ S.graph.n)
    (hMR_len : M_R.length = S.graph.n) (hMR_set : Wram.markSet M_R = (R : Set ℕ))
    (hLinked_R : IsLinkedBag S.graph S.sites.toFinset R (cylK u))
    (hhpA1_lo : hp1 + cylRelabelSocSpace S.graph.n S.graph.m S.sites.length ≤ hpA1)
    (hA2 : outA2.Valid m_rm u S M_R hpA1 hpA2)
    (_hinfoFit : h + 2 + 10 < 2 ^ w)
    (hfit_B1 : hpA2 + cylMissB1Space (cylM m_rm u) S.size + remB1 < 2 ^ w)
    (hcont : ∀ (hpB1 : ℕ) (outB1 : CylB1Out),
      let π : ℕ → ℕ := fun x => (buildPermArr M_R S.graph.n).getD x 0
      let Ω1 := S.sites.map π
      let nB := buildPermCount outA2.M_B outA2.J.n
      let pad := cylPadCount outB1.T S.size
      outB1.Valid S.size outA2.J Ω1 outA2.M_B hpA2 hpB1 →
      hpB1 ≤ hpA2 + cylMissB1Space (cylM m_rm u) S.size →
      SE w p cylMainNames
        [u, a, S.encode.length, h, h + 2, h + 12, vD, 0, 0, 0, 0,
         S.graph.n, S.graph.m, S.size, S.sites.length, hpA1, hpA2, hpB1, 0]
        (c0 - (cylMissB1Cost (cylM m_rm u) S.size : ℤ) - 20)
        [F,
         h + 2 + 2 ↦ outA2.stPtr + 3,
         h + 2 + 3 ↦ hp1 + S.graph.n + S.graph.n + S.graph.encode.length,
         h + 2 + 5 ↦ outA2.bPtr,
         h + 2 + 6 ↦ hpA2 + outA2.J.n,
         h + 2 + 7 ↦ hpA2 + cylRelabelSocSpace outA2.J.n outA2.J.m Ω1.length,
         h + 2 + 9 ↦ outB1.hpT,
         cylA1LiveAssn vD hp1 hpA1 S M_R,
         cylA2LiveAssn hpA1 hpA2 (hp1 + S.graph.n + S.graph.n)
           (hp1 + S.graph.n + S.graph.n + S.graph.encode.length)
           (relabelGraph π S.graph) (buildPermCount M_R S.graph.n) (cylM m_rm u) outA2,
         cylB1LiveAssn hpA2 outA2.J Ω1 outA2.M_B nB pad outB1,
         Assn.free hpB1 remB1]
        rest Q) :
    let π : ℕ → ℕ := fun x => (buildPermArr M_R S.graph.n).getD x 0
    SE w p cylMainNames
      [u, a, S.encode.length, h, h + 2, h + 12, vD, 0, 0, 0, 0,
       S.graph.n, S.graph.m, S.size, S.sites.length, hpA1, hpA2, 0, 0]
      c0
      [F,
       h + 2 + 2 ↦ outA2.stPtr + 3,
       h + 2 + 3 ↦ hp1 + S.graph.n + S.graph.n + S.graph.encode.length,
       h + 2 + 5 ↦ outA2.bPtr,
       h + 2 + 6 ↦ 0, h + 2 + 7 ↦ 0, h + 2 + 9 ↦ buildPermCount M_R S.graph.n,
       cylA1LiveAssn vD hp1 hpA1 S M_R,
       cylA2LiveAssn hpA1 hpA2 (hp1 + S.graph.n + S.graph.n)
         (hp1 + S.graph.n + S.graph.n + S.graph.encode.length)
         (relabelGraph π S.graph) (buildPermCount M_R S.graph.n) (cylM m_rm u) outA2,
       Assn.free hpA2 (cylMissB1Space (cylM m_rm u) S.size + remB1)]
      (Stmt.seq (Stmt.call 17 missB1P [.reg 13, .reg 14, .reg 4, .reg 16]) rest) Q := by
  intro π
  wr_set Ω1 := S.sites.map π
  wr_set G1 := relabelGraph π S.graph
  wr_set nR := buildPermCount M_R S.graph.n
  wr_set M := cylM m_rm u
  obtain ⟨hΩ1_4, hΩ1_gSz, hSJ, hJsz_le, hMB2_len, hMB2_set, hLinked_B,
      hjFit_B1, hom1Fit_B1, hbFit_B1⟩ :=
    cylMain_stageB1_math hS hM3 hΩ4 hΩ_le hMR_len hMR_set hLinked_R hhpA1_lo hA2 hfit_B1
  clear hMR_set hLinked_R
  have hΩ1len : Ω1.length = S.sites.length := List.length_map ..
  change (Society.mk outA2.J Ω1).IsValid at hSJ
  change IsLinkedBag outA2.J Ω1.toFinset outA2.B 4 at hLinked_B
  change 4 ≤ Ω1.length at hΩ1_4
  change Ω1.length ≤ S.size at hΩ1_gSz
  change outA2.J.size ≤ 2 * M * M * S.size at hJsz_le
  change hp1 + S.graph.n + S.graph.n + S.graph.encode.length + (encList Ω1).length < 2 ^ w at hom1Fit_B1
  sep_apply cylA1Live_extract_om1 vD hp1 hpA1 S M_R
  sep_apply cylA2Live_extract_JM hpA1 hpA2 (hp1 + S.graph.n + S.graph.n)
    (hp1 + S.graph.n + S.graph.n + S.graph.encode.length) G1 nR M outA2
  sep_step from (S.size, outA2.J, Ω1, outA2.M_B, M, outA2.stPtr + 3,
      hp1 + S.graph.n + S.graph.n + S.graph.encode.length, outA2.bPtr, remB1)
    with _hom1 houtB1_val hhpB1_hi
  · sep_apply (cylA1Live_extract_om1 vD hp1 hpA1 S M_R).symm
    sep_apply (cylA2Live_extract_JM hpA1 hpA2 (hp1 + S.graph.n + S.graph.n)
      (hp1 + S.graph.n + S.graph.n + S.graph.encode.length) G1 nR M outA2).symm
    exact SE.credits_le (SE.conseq_atoms
      (hcont hpB1 out houtB1_val hhpB1_hi)
      (le_of_eq (by simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl))) (by wr_omega)
  · exact hMB2_set
  · exact hLinked_B

/-- Miss Stage B2 step of `cylMain`: borrows `T`, `Ω₂`, `hdr2`, `S_pad` from `cylB1LiveAssn`,
runs `missB2P` (`FindRim` + Claim 8.A exterior rendition), restores `cylB1LiveAssn`, and passes
the updated state to `hcont`. -/
private theorem cylMain_miss_B2 {w u a h vD hpA1 hpA2 hpB1 spC tail0 r : ℕ}
    {m_rm : ℕ → ℕ} {T_rim : ℕ × ℕ → ℕ → ℕ} {p : Program} {missB2P : ℕ}
    {S : Society} {M_R : List ℕ} {R : Finset ℕ} {outA2 : CylA2Out} {outB1 : CylB1Out}
    {F : Assn} {rest : Stmt} {Q : Outcome → Regs → Assn} {c0 : ℤ}
    (hB2 : Meets w p missB2P (cylMainMissB2Spec w m_rm T_rim))
    (hu : 4 ≤ u) (hS : S.IsValid)
    (hnoCr : ¬ ∃ Tr : Transaction, Tr.IsImproperTransaction S ∧ Tr.IsCrooked S.sites ∧
      Tr.paths.length = u)
    (hΩ4 : 4 ≤ S.sites.length) (hΩ_le : S.sites.length ≤ S.graph.n)
    (hM3 : 3 ≤ cylM m_rm u)
    (hMR_len : M_R.length = S.graph.n) (hMR_set : Wram.markSet M_R = (R : Set ℕ))
    (hLinked_R : IsLinkedBag S.graph S.sites.toFinset R (cylK u))
    (hA2 : outA2.Valid m_rm u S M_R hpA1 hpA2)
    (hB1 : outB1.Valid S.size outA2.J
      (S.sites.map fun v => (buildPermArr M_R S.graph.n).getD v 0)
      outA2.M_B hpA2 hpB1)
    (_hinfoFit : h + 2 + 10 < 2 ^ w) (hb_lt : cylB m_rm u < 2 ^ w) (h2k_lt : 2 * cylK u < 2 ^ w)
    (hfit_B2 : hpB1 + cylMissB2Space (rimBudgetRange T_rim m_rm u S.size) (cylM m_rm u) S.size +
      10 + (spC + (tail0 + r)) < 2 ^ w)
    (hcont : ∀ (hpB2 rtPtr : ℕ) (R_T : Rendition),
      let π : ℕ → ℕ := fun x => (buildPermArr M_R S.graph.n).getD x 0
      let Ω1 := S.sites.map π
      let σ : ℕ → ℕ := fun x => (buildPermArr outA2.M_B outA2.J.n).getD x 0
      let Ω2 := Ω1.map σ
      let M := cylM m_rm u
      let R_rim := rimBudgetRange T_rim m_rm u S.size
      let nB := buildPermCount outA2.M_B outA2.J.n
      let pad := cylPadCount outB1.T S.size
      hpB1 ≤ rtPtr → rtPtr + R_T.encode.length ≤ hpB2 →
      hpB2 ≤ hpB1 + cylMissB2Space R_rim M S.size →
      R_T.encode.length ≤ 700 * (R_rim + (M * M + 1) * (S.size + 1)) →
      R_T.IsRendition ⟨outB1.T, Ω2⟩ → R_T.IsCylindrical →
      R_T.DepthAtMost ⟨outB1.T, Ω2⟩ (cylD u) →
      SE w p cylMainNames
        [u, a, S.encode.length, h, h + 2, h + 12, vD, 0, 0, 0, 0,
         S.graph.n, S.graph.m, S.size, S.sites.length, hpA1, hpA2, hpB1, hpB2]
        (c0 - (cylMissB2Cost R_rim M S.size : ℤ) - 20)
        [F,
         h + 2 + 4 ↦ M,
         h + 2 + 7 ↦ hpA2 + cylRelabelSocSpace outA2.J.n outA2.J.m Ω1.length,
         h + 2 + 8 ↦ rtPtr,
         h + 2 + 9 ↦ outB1.hpT,
         cylB1LiveAssn hpA2 outA2.J Ω1 outA2.M_B nB pad outB1,
         Assn.block hpB1 (rtPtr - hpB1),
         Assn.list rtPtr R_T.encode,
         Assn.block (rtPtr + R_T.encode.length) (hpB2 - (rtPtr + R_T.encode.length)),
         Assn.free hpB2 (spC + (tail0 + r))]
        rest Q) :
    let π : ℕ → ℕ := fun x => (buildPermArr M_R S.graph.n).getD x 0
    let Ω1 := S.sites.map π
    let M := cylM m_rm u
    let R_rim := rimBudgetRange T_rim m_rm u S.size
    let nB := buildPermCount outA2.M_B outA2.J.n
    let pad := cylPadCount outB1.T S.size
    SE w p cylMainNames
      [u, a, S.encode.length, h, h + 2, h + 12, vD, 0, 0, 0, 0,
       S.graph.n, S.graph.m, S.size, S.sites.length, hpA1, hpA2, hpB1, 0]
      c0
      [F,
       h + 2 + 4 ↦ M,
       h + 2 + 7 ↦ hpA2 + cylRelabelSocSpace outA2.J.n outA2.J.m Ω1.length,
       h + 2 + 8 ↦ 0,
       h + 2 + 9 ↦ outB1.hpT,
       cylB1LiveAssn hpA2 outA2.J Ω1 outA2.M_B nB pad outB1,
       Assn.free hpB1 (cylMissB2Space R_rim M S.size + (spC + (tail0 + r)))]
      (Stmt.seq (Stmt.call 18 missB2P [.reg 0, .reg 14, .reg 4, .reg 17]) rest) Q := by
  intro π Ω1 M R_rim nB pad
  obtain ⟨hST, hJn_le, hJm_le, hTn_le, hTm_le, h4n_T, hRimH, hTrim_le⟩ :=
    cylMain_stageB2_math (T_rim := T_rim) hu hS hnoCr hΩ4 hΩ_le hM3 hMR_len hMR_set hLinked_R
      hA2 hB1
  wr_set σ : ℕ → ℕ := fun x => (buildPermArr outA2.M_B outA2.J.n).getD x 0
  wr_set Ω2 := Ω1.map σ
  have hΩ2len : Ω2.length = S.sites.length := by simp [Ω2, Ω1]
  have hΩ2_4 : 4 ≤ Ω2.length := by wr_omega
  have hΩ2_Gn : Ω2.length ≤ S.graph.n := by wr_omega
  have hΩ2enc : (encList Ω2).length = 1 + Ω1.length := by simp [encList, Ω2]; wr_omega
  have hspRel2_def : cylRelabelSocSpace outA2.J.n outA2.J.m Ω1.length =
      outA2.J.n + outA2.J.n + outA2.J.encode.length + (1 + Ω1.length) := by
    unfold cylRelabelSocSpace; rw [graph_encode_length]
  have hhpB1_eq_pad : hpB1 =
      outB1.hpT + (Society.mk (padLoops outB1.T Ω2 pad) Ω2).encode.length := hB1.2.2.2.2
  obtain ⟨htFit_B2, hom2Fit_B2, hspFit_B2, hhdr2Fit_B2⟩ :=
    cylMain_stageB2_fits hspRel2_def hB1.2.2.1 hB1.2.2.2.1 hB1.2.1
      (graph_encode_length outB1.T) hhpB1_eq_pad hfit_B2
  have hom2Fit_B2' : hpA2 + outA2.J.n + outA2.J.n + outA2.J.encode.length + (encList Ω2).length <
      2 ^ w := by rw [hΩ2enc]; exact hom2Fit_B2
  sep_apply cylB1Live_extract_B2 hpA2 outA2.J Ω1 outA2.M_B nB pad outB1
  sep_apply (show Assn.free hpB1 (cylMissB2Space R_rim M S.size + (spC + (tail0 + r))) =
      Assn.free hpB1 (cylMissB2Space R_rim (cylM m_rm u) S.graph.size + (spC + (tail0 + r))) from rfl)
  let J2_b := relabelGraph σ outA2.J
  let C_B_b := Wram.inducedGraph J2_b (cylPrefixMarks nB J2_b.n)
  let capE_b := J2_b.m + 9 * J2_b.n
  let ovjPtr_b := outB1.hBk + 5 + (capE_b + capE_b)
  let oejPtr_b := ovjPtr_b + C_B_b.n
  let hpEnd_b := oejPtr_b + capE_b
  let pLen_b := 1 + outB1.numC + start outB1.N outB1.numC
  have hfit_B2' : hpB1 + cylMissB2Space R_rim (cylM m_rm u) S.graph.size + 10 +
      (spC + (tail0 + r)) < 2 ^ w := hfit_B2
  sep_step from (u, S.graph, outA2.J, outB1.T, Ω2, pad, R_rim,
      hpA2 + cylRelabelSocSpace outA2.J.n outA2.J.m Ω1.length, outB1.hpT,
      hpA2 + outA2.J.n + outA2.J.n, outB1.hBk + 3,
      hpA2 + outA2.J.n + outA2.J.n + outA2.J.encode.length,
      [hpEnd_b, hpEnd_b + pLen_b, ovjPtr_b, hpEnd_b + pLen_b + J2_b.n, oejPtr_b,
       hpEnd_b + pLen_b + J2_b.n + J2_b.m, 0],
      spC + (tail0 + r))
    with _hom2 hrt_lo hrt_hi hhpB2_hi hRT_enc hRT_rend hRT_cyl hRT_dep
  sep_apply (cylB1Live_extract_B2 hpA2 outA2.J Ω1 outA2.M_B nB pad outB1).symm
  have hcost_eq : cylMissB2Cost R_rim (cylM m_rm u) S.graph.size =
      cylMissB2Cost (rimBudgetRange T_rim m_rm u S.size) (cylM m_rm u) S.size := rfl
  exact SE.credits_le (SE.conseq_atoms
    (hcont hpB2 rtPtr R_T hrt_lo hrt_hi hhpB2_hi hRT_enc hRT_rend hRT_cyl hRT_dep)
    (le_of_eq (by simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl)))
    (by dsimp only [R_rim, M]; rw [hcost_eq]; wr_omega)

/-- Miss Stage C step of `cylMain`: runs `missCP` (`Lift_1` + `Lift_2`), merges all blocks, and
returns `vEnd` meeting `(cylinderSpec w T).post`. -/
private theorem cylMain_miss_C {w C_disk u a h vD hp1 hpA1 hpA2 hpB1 hpB2 rtPtr R_rim tail0 r : ℕ}
    {m_rm : ℕ → ℕ} {T : ℕ → ℕ → ℕ} {p : Program} {missCP : ℕ}
    {S : Society} {M_R : List ℕ} {R : Finset ℕ} {outA2 : CylA2Out} {outB1 : CylB1Out}
    {R_T : Rendition} {c0 : ℤ}
    (hC : Meets w p missCP (cylMainMissCSpec w C_disk m_rm))
    (hu : 4 ≤ u) (hS : S.IsValid) (hcross : S.HasProperCross)
    (hMR_len : M_R.length = S.graph.n) (hMR_set : Wram.markSet M_R = (R : Set ℕ))
    (hLinked_R : IsLinkedBag S.graph S.sites.toFinset R (cylK u))
    (hA2 : outA2.Valid m_rm u S M_R hpA1 hpA2)
    (hB1 : outB1.Valid S.size outA2.J
      (S.sites.map fun v => (buildPermArr M_R S.graph.n).getD v 0)
      outA2.M_B hpA2 hpB1)
    (hRT_rend : R_T.IsRendition ⟨outB1.T,
      (S.sites.map fun v => (buildPermArr M_R S.graph.n).getD v 0).map
        fun v => (buildPermArr outA2.M_B outA2.J.n).getD v 0⟩)
    (hRT_cyl : R_T.IsCylindrical)
    (hRT_dep : R_T.DepthAtMost ⟨outB1.T,
      (S.sites.map fun v => (buildPermArr M_R S.graph.n).getD v 0).map
        fun v => (buildPermArr outA2.M_B outA2.J.n).getD v 0⟩ (cylD u))
    (hRT_enc : R_T.encode.length ≤ 700 * (R_rim + (cylM m_rm u * cylM m_rm u + 1) * (S.size + 1)))
    (hvD_lo : h + 12 ≤ vD) (hhp1_lo : vD ≤ hp1)
    (hhpA1_lo : hp1 + cylRelabelSocSpace S.graph.n S.graph.m S.sites.length ≤ hpA1)
    (hrt_lo : hpB1 ≤ rtPtr) (hrt_hi : rtPtr + R_T.encode.length ≤ hpB2)
    (_hinfoFit : h + 2 + 10 < 2 ^ w) (h2k_lt : 2 * cylK u < 2 ^ w)
    (hfit_C : hpB2 + cylMissCSpace C_disk (cylK u) R_rim (cylM m_rm u) S.size + (tail0 + r) < 2 ^ w)
    (hvEnd_le : hpB2 + cylMissCSpace C_disk (cylK u) R_rim (cylM m_rm u) S.size ≤ h + T u S.size)
    (hc0 : (cylMissCCost C_disk (cylK u) R_rim (cylM m_rm u) S.size : ℤ) + 20 ≤ c0) :
    let π : ℕ → ℕ := fun x => (buildPermArr M_R S.graph.n).getD x 0
    let Ω1 := S.sites.map π
    let M := cylM m_rm u
    let nB := buildPermCount outA2.M_B outA2.J.n
    let pad := cylPadCount outB1.T S.size
    SE w p cylMainNames
      [u, a, S.encode.length, h, h + 2, h + 12, vD, 0, 0, 0, 0,
       S.graph.n, S.graph.m, S.size, S.sites.length, hpA1, hpA2, hpB1, hpB2]
      c0
      [Assn.list a S.encode,
       Assn.block (h + 12) (vD - (h + 12)),
       h ↦ 0, h + 1 ↦ 0,
       h + 2 ↦ hp1 + S.graph.n,
       h + 2 + 1 ↦ hpA1,
       h + 2 + 2 ↦ outA2.stPtr + 3,
       h + 2 + 3 ↦ hp1 + S.graph.n + S.graph.n + S.graph.encode.length,
       h + 2 + 4 ↦ M,
       h + 2 + 5 ↦ outA2.bPtr,
       h + 2 + 6 ↦ hpA2 + outA2.J.n,
       h + 2 + 7 ↦ hpA2 + cylRelabelSocSpace outA2.J.n outA2.J.m Ω1.length,
       h + 2 + 8 ↦ rtPtr,
       h + 2 + 9 ↦ outB1.hpT,
       cylA1LiveAssn vD hp1 hpA1 S M_R,
       cylA2LiveAssn hpA1 hpA2 (hp1 + S.graph.n + S.graph.n)
         (hp1 + S.graph.n + S.graph.n + S.graph.encode.length)
         (relabelGraph π S.graph) (buildPermCount M_R S.graph.n) M outA2,
       cylB1LiveAssn hpA2 outA2.J Ω1 outA2.M_B nB pad outB1,
       Assn.block hpB1 (rtPtr - hpB1),
       Assn.list rtPtr R_T.encode,
       Assn.block (rtPtr + R_T.encode.length) (hpB2 - (rtPtr + R_T.encode.length)),
       Assn.free hpB2 (cylMissCSpace C_disk (cylK u) R_rim M S.size + (tail0 + r))]
      (Stmt.seq (Stmt.call 10 missCP [.reg 0, .reg 3, .reg 4, .reg 18]) (Stmt.ret (.reg 10)))
      (fun o _ => (cylinderSpec w T).post (u, S, r) [u, a, S.encode.length, h] o.value) := by
  intro π Ω1 M nB pad
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylinderSpec w T).post (u, S, r) [u, a, S.encode.length, h] o.value) = postFn
  let xC : CylMissCInput m_rm :=
    ⟨u, S, R_rim, vD, hp1, hpA1, hpA2, hpB1, hpB2, rtPtr,
     M_R, R, outA2, outB1, pad, R_T, tail0 + r⟩
  have hxC_valid : xC.Valid w C_disk :=
    ⟨hu, hS, hcross, hMR_len, hMR_set, hLinked_R, hA2, hB1, rfl,
     hRT_rend, hRT_cyl, hRT_dep, hRT_enc, hhp1_lo, hhpA1_lo, hrt_lo, hrt_hi, hfit_C,
     by dsimp only [xC]; wr_omega⟩
  sep_step from xC with houtF_lo hRF_rend hRF_cyl hRF_dep hvEnd_hi hvEnd_eq
  dsimp only [xC] at houtF_lo hRF_rend hRF_cyl hRF_dep hvEnd_hi hvEnd_eq
  have hvD_out : vD ≤ outPtr := by
    obtain ⟨_, _, _, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, _, _, _, _⟩ := hA2
    obtain ⟨_, _, hb1, hb2, hb3⟩ := hB1
    wr_omega
  sep_apply cylMain_miss_final_collapse hvD_lo hvD_out
  sep_apply cylM_free_drop
  sep_apply (show Assn.free vEnd r =
      Assn.block (outPtr + R_out.encode.length) (vEnd - (outPtr + R_out.encode.length)) *
      Assn.free vEnd r by rw [hvEnd_eq, Nat.sub_self, Assn.block_zero, one_mul])
  sep_step -- return vEnd
  subst hPost; dsimp only [cylinderSpec]
  sep_exists a, h, outPtr, R_out
  · wr_linarith only [hc0]

private theorem cylMain_meets_aux {w C'_lean C_disk : ℕ}
    {C_lean m_rm T_m : ℕ → ℕ} {T_rm T_rim : ℕ × ℕ → ℕ → ℕ} {T : ℕ → ℕ → ℕ}
    {p : Program} {f diskP hitP missA1P missA2P missB1P missB2P missCP : ℕ}
    (hp_proc : p.procs[f]? = some (cylMain diskP hitP missA1P missA2P missB1P missB2P missCP))
    (hdisk : Meets w p diskP (diskSpec w C_disk))
    (hhit : Meets w p hitP (cylMainHitSpec w))
    (hA1 : Meets w p missA1P (cylMainMissA1Spec w C_lean C'_lean m_rm T_m))
    (hA2 : Meets w p missA2P (cylMainMissA2Spec w C_disk m_rm T_rm))
    (hB1 : Meets w p missB1P (cylMainMissB1Spec w))
    (hB2 : Meets w p missB2P (cylMainMissB2Spec w m_rm T_rim))
    (hC : Meets w p missCP (cylMainMissCSpec w C_disk m_rm))
    (hT_hit : ∀ u N, 4 ≤ u → 100 * C_disk * (N + 1) + 10000 ≤ T u N)
    (hT_miss : ∀ u (S : Society), 4 ≤ u → S.sites.length ≤ S.graph.n →
      let k := cylK u
      let M := cylM m_rm u
      let R_rim := rimBudgetRange T_rim m_rm u S.size
      let tDisk := C_disk * (S.size + 1)
      let spA1 := cylMissA1Space C_lean C'_lean T_m u S
      let spA2 := cylMissA2Space C_disk m_rm T_rm u S.size
      let spB1 := cylMissB1Space M S.size
      let spB2 := cylMissB2Space R_rim M S.size
      let spC := cylMissCSpace C_disk k R_rim M S.size
      3 ≤ M ∧
      12 + tDisk + spA1 + spA2 + spB1 + spB2 + spC + 20 ≤ T u S.size ∧
      tDisk + cylMissA1Cost C_lean C'_lean T_m u S +
        cylMissA2Cost C_disk m_rm T_rm u S.size + cylMissB1Cost M S.size +
        cylMissB2Cost R_rim M S.size + cylMissCCost C_disk k R_rim M S.size + 250 ≤ T u S.size ∧
      compactOrderBound m_rm k ≤ T u S.size ∧ 2 * k ≤ T u S.size ∧ cylB m_rm u ≤ T u S.size) :
    Meets w p f (cylinderSpec w T) := by
  sep_enter ⟨u, S, r⟩ with hu hS hnoCr haFit hhFit
  wr_set Btot := T u S.size
  wr_set tDisk := C_disk * (S.size + 1)
  have hB_hit : 100 * C_disk * (S.size + 1) + 10000 ≤ Btot := hT_hit u S.size hu
  have h100_tDisk : 100 * tDisk = 100 * C_disk * (S.size + 1) := by dsimp only [tDisk]; ring
  have h12_disk : 12 + tDisk ≤ Btot := by wr_omega
  have hh2_lt : h + 2 < 2 ^ w := by wr_omega
  have hh12_lt : h + 12 < 2 ^ w := by wr_omega
  have hdisk_fit : h + 12 + tDisk + ((Btot - 12 - tDisk) + r) < 2 ^ w := by wr_omega
  sep_apply (congrArg (Assn.free h)
    (show Btot + r = 12 + (tDisk + ((Btot - 12 - tDisk) + r)) by wr_omega))
  sep_apply cylM_free_split h 12 (tDisk + ((Btot - 12 - tDisk) + r))
  sep_step; sep_step -- infoPtr := h + 2; hp0 := h + 12
  sep_step from (S, (Btot - 12 - tDisk) + r)
    with hbPtr_lo hbPtr_hi hout_hi hvD_hi hMB0_len hMB0_set hBag0 hRes0
  sep_apply cylM_free12_split h
  sep_step -- flag := mem[hp0]
  sep_step -- if flag == 1
  · -- HIT branch
    cases res with
    | none => simp [diskFlag] at hcond
    | some R_G =>
      simp only [diskFlag, diskWords] at *
      have hcred := cylMain_hit_credits hB_hit (show R_G.encode.length ≤ C_disk * (S.size + 1) by wr_omega)
      have hcast_td : ((C_disk * (S.size + 1) : ℕ) : ℤ) = (C_disk : ℤ) * ((S.size : ℤ) + 1) := by
        push_cast; rfl
      refine SE.conseq_atoms
        (cylMain_hit_branch hhit hB_hit hhFit hbPtr_lo hbPtr_hi hout_hi hvD_hi
          hRes0.1 hRes0.2.1 ?_) ?_
      · rw [hcast_td] at hcred; dsimp only [Btot] at hcred; wr_linarith only [hcred]
      · exact le_of_eq (by dsimp only [Btot, tDisk]; simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl)
  · -- MISS branch
    cases res with
    | some _ => simp [diskFlag] at hcond
    | none =>
      simp only [diskFlag, diskWords, Assn.list_nil, List.length_nil, Nat.add_zero] at *
      have hcross : S.HasProperCross := hRes0
      have hΩ4 : 4 ≤ S.sites.length := cylM_hasProperCross_sites_ge_4 hS hcross
      have hΩ_le : S.sites.length ≤ S.graph.n := cylM_sites_length_le hS
      have hGenc : S.graph.encode.length = 2 + 2 * S.graph.m := graph_encode_length S.graph
      sep_apply cylMain_disk_miss_collapse hbPtr_lo hbPtr_hi (by wr_omega)
      sep_apply cylM_society_split a S
      sep_apply Wram.list_encode_eq a S.graph
      sep_step; sep_step; sep_step -- gN, gM, gSz
      subst hgN hgM
      sep_apply (Wram.list_encode_eq a S.graph).symm
      sep_step -- omLen
      subst homLen
      sep_apply (cylM_society_split a S).symm
      wr_set spA1 := cylMissA1Space C_lean C'_lean T_m u S
      wr_set spA2 := cylMissA2Space C_disk m_rm T_rm u S.size
      wr_set spB1 := cylMissB1Space (cylM m_rm u) S.size
      wr_set spB2 := cylMissB2Space (rimBudgetRange T_rim m_rm u S.size) (cylM m_rm u) S.size
      wr_set spC := cylMissCSpace C_disk (cylK u) (rimBudgetRange T_rim m_rm u S.size) (cylM m_rm u) S.size
      obtain ⟨hM3, hsp_tot, hcost_tot, hM_B, h2k_B, hb_B⟩ := hT_miss u S hu hΩ_le
      change 12 + tDisk + spA1 + spA2 + spB1 + spB2 + spC + 20 ≤ Btot at hsp_tot
      have hM_lt : compactOrderBound m_rm (cylK u) < 2 ^ w := by wr_omega
      have h2k_lt : 2 * cylK u < 2 ^ w := by wr_omega
      have hb_lt : cylB m_rm u < 2 ^ w := by wr_omega
      have hw3 : 3 < 2 ^ w := by wr_omega
      have hinfoFit : h + 2 + 10 < 2 ^ w := by wr_omega
      have hvD_lo : h + 12 ≤ vD := by wr_omega
      wr_set tail0 := Btot - 12 - tDisk - spA1 - spA2 - spB1 - spB2 - spC - 10
      have hvD_free_eq : Btot - 12 - tDisk + r =
          10 + (spA1 + (spA2 + (spB1 + (spB2 + (spC + (tail0 + r)))))) := by
        dsimp only [tail0]; wr_omega
      have hfit_A1 : vD + spA1 + (spA2 + (spB1 + (spB2 + (spC + (tail0 + r))))) < 2 ^ w := by
        dsimp only [tail0]; wr_omega
      sep_apply (congrArg (Assn.free vD) hvD_free_eq)
      sep_apply cylM_free_drop
      -- Chain Stages A1 → A2 → B1 → B2 → C
      let F_A1 : Assn :=
        (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 + 1 ↦ 0) * (h + 2 + 2 ↦ 0) * (h + 2 + 5 ↦ 0) *
        (h + 2 + 6 ↦ 0) * (h + 2 + 7 ↦ 0) * (h + 2 + 8 ↦ 0) * Assn.block (h + 12) (vD - (h + 12))
      refine SE.conseq_atoms
        (cylMain_miss_A1 (F := F_A1) hA1 hu hS hM_lt h2k_lt hw3 haFit hinfoFit hfit_A1
          fun hpA1 hp1 M_R R hhp1_lo hhpA1_lo hhpA1_hi hMR_len hMR_set hLinked_R => ?_)
        (le_of_eq (by dsimp only [F_A1, spA1]; simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl))
      have hfit_A2 : hpA1 + spA2 + (spB1 + (spB2 + (spC + (tail0 + r)))) < 2 ^ w := by
        change hpA1 ≤ vD + spA1 at hhpA1_hi; wr_omega
      let F_A2 : Assn :=
        (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 + 6 ↦ 0) * (h + 2 + 7 ↦ 0) * (h + 2 + 8 ↦ 0) *
        Assn.block (h + 12) (vD - (h + 12))
      refine SE.conseq_atoms
        (cylMain_miss_A2 (F := F_A2) hA2 hu hS hcross hMR_len hMR_set hLinked_R hhp1_lo hhpA1_lo haFit
          hinfoFit hfit_A2 fun hpA2 outA2 houtA2_val hhpA2_hi => ?_)
        (le_of_eq (by dsimp only [F_A1, F_A2, spA2]; simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl))
      have hfit_B1 : hpA2 + spB1 + (spB2 + (spC + (tail0 + r))) < 2 ^ w := by
        change hpA2 ≤ hpA1 + spA2 at hhpA2_hi; wr_omega
      let F_B1 : Assn :=
        Assn.list a S.encode * (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ hp1 + S.graph.n) *
        (h + 2 + 1 ↦ hpA1) * (h + 2 + 4 ↦ cylM m_rm u) * (h + 2 + 8 ↦ 0) *
        Assn.block (h + 12) (vD - (h + 12))
      refine SE.conseq_atoms
        (cylMain_miss_B1 (F := F_B1) hB1 hS hM3 hΩ4 hΩ_le hMR_len hMR_set hLinked_R hhpA1_lo houtA2_val
          hinfoFit hfit_B1 fun hpB1 outB1 houtB1_val hhpB1_hi => ?_)
        (le_of_eq (by dsimp only [F_A2, F_B1, spB1]; simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl))
      have hfit_B2 : hpB1 + spB2 + 10 + (spC + (tail0 + r)) < 2 ^ w := by
        change hpB1 ≤ hpA2 + spB1 at hhpB1_hi; dsimp only [tail0] at *; wr_omega
      let F_B2 : Assn :=
        Assn.list a S.encode * (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ hp1 + S.graph.n) *
        (h + 2 + 1 ↦ hpA1) * (h + 2 + 2 ↦ outA2.stPtr + 3) *
        (h + 2 + 3 ↦ hp1 + S.graph.n + S.graph.n + S.graph.encode.length) *
        (h + 2 + 5 ↦ outA2.bPtr) * (h + 2 + 6 ↦ hpA2 + outA2.J.n) *
        cylA1LiveAssn vD hp1 hpA1 S M_R *
        cylA2LiveAssn hpA1 hpA2 (hp1 + S.graph.n + S.graph.n)
          (hp1 + S.graph.n + S.graph.n + S.graph.encode.length)
          (relabelGraph (fun x => (buildPermArr M_R S.graph.n).getD x 0) S.graph)
          (buildPermCount M_R S.graph.n) (cylM m_rm u) outA2 *
        Assn.block (h + 12) (vD - (h + 12))
      refine SE.conseq_atoms
        (cylMain_miss_B2 (F := F_B2) hB2 hu hS hnoCr hΩ4 hΩ_le hM3 hMR_len hMR_set hLinked_R houtA2_val
          houtB1_val hinfoFit hb_lt h2k_lt hfit_B2
          fun hpB2 rtPtr R_T hrt_lo hrt_hi hhpB2_hi hRT_enc hRT_rend hRT_cyl hRT_dep => ?_)
        (le_of_eq (by dsimp only [F_B1, F_B2, spB2]; simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl))
      have hfit_C : hpB2 + spC + (tail0 + r) < 2 ^ w := by
        change hpB2 ≤ hpB1 + spB2 at hhpB2_hi; wr_omega
      have hvEnd_le : hpB2 + spC ≤ h + Btot := by
        change hpA1 ≤ vD + spA1 at hhpA1_hi; change hpA2 ≤ hpA1 + spA2 at hhpA2_hi
        change hpB1 ≤ hpA2 + spB1 at hhpB1_hi; change hpB2 ≤ hpB1 + spB2 at hhpB2_hi; wr_omega
      have hcred := cylMain_miss_credits (ov := 150) hcost_tot (by wr_omega)
      have hcast_td : ((tDisk : ℕ) : ℤ) = (C_disk : ℤ) * ((S.size : ℤ) + 1) := by
        dsimp only [tDisk]; push_cast; rfl
      refine SE.conseq_atoms
        (cylMain_miss_C hC hu hS hcross hMR_len hMR_set hLinked_R houtA2_val houtB1_val
          hRT_rend hRT_cyl hRT_dep hRT_enc hvD_lo hhp1_lo hhpA1_lo hrt_lo hrt_hi hinfoFit
          h2k_lt hfit_C hvEnd_le ?_)
        (le_of_eq (by dsimp only [F_B2, spC]; simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl))
      rw [hcast_td, show ((150 : ℕ) : ℤ) = 150 from rfl] at hcred; dsimp only [Btot]; wr_linarith only [hcred]

end

/-- Main correctness and almost-linear time/space theorem for `cylMain` (**Lemma 8.1, `Cylinder`**).
-/
theorem cylMain_meets {w C'_lean C_disk : ℕ}
    {C_lean m_rm T_m : ℕ → ℕ} {T_rm T_rim : ℕ × ℕ → ℕ → ℕ}
    {p : Program} {f diskP hitP missA1P missA2P missB1P missB2P missCP : ℕ}
    (hp_proc : p.procs[f]? = some (cylMain diskP hitP missA1P missA2P missB1P missB2P missCP))
    (hdisk : Meets w p diskP (diskSpec w C_disk))
    (hhit : Meets w p hitP (cylMainHitSpec w))
    (hA1 : Meets w p missA1P (cylMainMissA1Spec w C_lean C'_lean m_rm T_m))
    (hA2 : Meets w p missA2P (cylMainMissA2Spec w C_disk m_rm T_rm))
    (hB1 : Meets w p missB1P (cylMainMissB1Spec w))
    (hB2 : Meets w p missB2P (cylMainMissB2Spec w m_rm T_rim))
    (hC : Meets w p missCP (cylMainMissCSpec w C_disk m_rm)) :
    Meets w p f (cylinderSpec w (cylBudget C_lean C'_lean C_disk m_rm T_m T_rm T_rim)) :=
  cylMain_meets_aux hp_proc hdisk hhit hA1 hA2 hB1 hB2 hC
    (fun _ N hu => (cyl_miss_budget_bounds (C_lean := C_lean) (C'_lean := C'_lean)
      (C_disk := C_disk) (m_rm := m_rm) (T_m := T_m) (T_rm := T_rm) (T_rim := T_rim) (N := N) hu).2.2.2.2.2.2)
    (fun _ _ hu hΩ => cylMain_miss_all_bounds (C_lean := C_lean) (C'_lean := C'_lean)
      (C_disk := C_disk) (m_rm := m_rm) (T_m := T_m) (T_rm := T_rm) (T_rim := T_rim) hu hΩ)

end

end MinorDecomp

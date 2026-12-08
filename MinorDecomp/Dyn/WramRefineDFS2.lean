module

public import MinorDecomp.Dyn.WramRefinePrefProf
public import MinorDecomp.Dyn.WramClAutWrap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Lazy Top-Down Profile Computation & Blockage DFS (`WramRefineDFS2`, `[Dyn2023, Lemma 4.23]`)

Implements and verifies the lazy Step 2 blockage-search driver of Lemma 4.23
(`[Dyn2023, §4.4 & App. A.3, Claims A.8 & A.10]`):
* `refZeroDiag` (`O(kB + 1)`): clears the diagonal of a dense `kB × kB` boolean matrix so that
  `clFwAll` receives exact `fwRel ... 0`.
* `refOrChildTorso` (`O(clMaxStates c ell * (M * B + 1) + B² * (M + B + 1) + 1)`): recovers a
  child's Claim A.8 local torso via `tdAdhesion` + `cqFindLocalTorso` and ORs its adhesion-restricted
  edges into the parent's local profile matrix via `refOrSubAdj`.
* `refComputeNodeProf` (`O(clMaxStates c ell * (M * B + 1) + B³ + 1)`): executes Claim A.10 on a
  popped node `y ∉ T_pref`, writing `profile(y)` directly into row `y` of `pProfFlat`.
* `refLazyDfsStep` & `refLazyProfileDFS`: lazy top-down blockage DFS from `appendices(T_pref)` in
  `O(maxSteps * (clMaxStates c ell * (M * B + 1) + B³ + 1) + 1)` time without touching nodes outside
  `T_pref ∪ F'`.
* Composed deterministic module `refineDfs2Mod`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

/-! ## Section 1: Pure Claim A.10 Bridge & Diagonal Zeroing (`refZeroDiag`) -/

section RefDfsMath

/-- A node `x`'s row in `profFlat` accurately encodes `profile G VG X AT x` on all off-diagonal pairs. -/
def ProfRowValid {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph ℕ) (VG X : Finset ℕ) (AT : AnnotatedTD V) (B : ℕ)
    (profFlat : List ℕ) (nid : V → ℕ) (x : V) : Prop :=
  let kB := (AT.bag x).card
  let bs := (AT.bag x).sort (· ≤ ·)
  let row := (flatRow profFlat (B * B) (nid x)).take (kB * kB)
  row.length = kB * kB ∧
  (∀ b ∈ row, b = 0 ∨ b = 1) ∧
  ∀ i (hi : i < kB) j (hj : j < kB), i ≠ j →
    (row.getD (i * kB + j) 0 = 1 ↔
      s(bs[i]'(by rw [Finset.length_sort]; exact hi),
        bs[j]'(by rw [Finset.length_sort]; exact hj)) ∈ profile G VG X AT x)

/-- Prefix-node `inducedAdjMat (torso G VG X) bagX` satisfies `ProfRowValid` whenever `bag x ⊆ X`. -/
lemma profRowValid_of_inducedAdjMat {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG X : Finset ℕ} {AT : AnnotatedTD V} {B : ℕ}
    {profFlat : List ℕ} {nid : V → ℕ} {x : V}
    (hsub : AT.bag x ⊆ X)
    (hrow : (flatRow profFlat (B * B) (nid x)).take ((AT.bag x).card * (AT.bag x).card) =
      inducedAdjMat (torso G VG X) ((AT.bag x).sort (· ≤ ·))) :
    ProfRowValid G VG X AT B profFlat nid x := by
  dsimp only [ProfRowValid]
  wr_set bs := (AT.bag x).sort (· ≤ ·)
  have hbs_len : bs.length = (AT.bag x).card := Finset.length_sort _
  rw [hrow]
  refine ⟨by rw [inducedAdjMat, encodeBoolMat_length, hbs_len], ?_, ?_⟩
  · intro b hb
    simp only [inducedAdjMat, encodeBoolMat, List.mem_map] at hb
    rcases hb with ⟨_, _, rfl⟩
    split_ifs <;> simp
  · intro i hi j hj hne
    have hi' : i < bs.length := by wr_omega
    have hj' : j < bs.length := by wr_omega
    have hidx_lt : i * bs.length + j < bs.length * bs.length := by
      have : (i + 1) * bs.length ≤ bs.length * bs.length := Nat.mul_le_mul_right _ hi'
      have : (i + 1) * bs.length = i * bs.length + bs.length := by ring
      wr_omega
    rw [List.getD_eq_getElem _ 0 (by rw [inducedAdjMat, encodeBoolMat_length, hbs_len]; simpa [hbs_len] using hidx_lt)]
    have hget := encodeBoolMat_getElem hi' hj' (fun a b => decide ((torso G VG X).Adj (bs.getD a 0) (bs.getD b 0)))
    have hget' : (inducedAdjMat (torso G VG X) bs)[i * (AT.bag x).card + j]'(by rw [inducedAdjMat, encodeBoolMat_length, hbs_len]; simpa [hbs_len] using hidx_lt) =
        if decide ((torso G VG X).Adj (bs.getD i 0) (bs.getD j 0)) then 1 else 0 := by
      simpa only [inducedAdjMat, hbs_len] using hget
    rw [hget', List.getD_eq_getElem _ 0 hi', List.getD_eq_getElem _ 0 hj']
    rw [mem_profile_iff_torso_of_bag_subset hsub]
    have hmi : bs[i]'hi' ∈ AT.bag x := (Finset.mem_sort _).mp (List.getElem_mem hi')
    have hmj : bs[j]'hj' ∈ AT.bag x := (Finset.mem_sort _).mp (List.getElem_mem hj')
    change (if decide ((torso G VG X).Adj (bs[i]'hi') (bs[j]'hj')) then (1 : ℕ) else 0) = 1 ↔
      bs[i]'hi' ∈ AT.bag x ∧ bs[j]'hj' ∈ AT.bag x ∧ (torso G VG X).Adj (bs[i]'hi') (bs[j]'hj')
    by_cases hadj : (torso G VG X).Adj (bs[i]'hi') (bs[j]'hj')
    · simp [hadj, hmi, hmj]
    · simp [hadj]

/-- Output of `clFwAll` on `localProfileGraph X AT hAT x y` satisfies `ProfRowValid` at `y`. -/
lemma profRowValid_of_fwRel {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG X : Finset ℕ} {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG)
    {x y : V} (hpy : AT.tree.parent y = some x) {B : ℕ}
    {profFlat : List ℕ} {nid : V → ℕ}
    (hrow : (flatRow profFlat (B * B) (nid y)).take ((AT.bag y).card * (AT.bag y).card) =
      encodeBoolMat ((AT.bag y).sort (· ≤ ·)).length
        (fwRel (localProfileGraph X AT hAT x y) ((AT.bag y).sort (· ≤ ·)) (X ∩ AT.bag y)
          ((AT.bag y).sort (· ≤ ·)).length)) :
    ProfRowValid G VG X AT B profFlat nid y := by
  dsimp only [ProfRowValid]
  wr_set bs := (AT.bag y).sort (· ≤ ·)
  have hbs_len : bs.length = (AT.bag y).card := Finset.length_sort _
  rw [hrow]
  refine ⟨by rw [encodeBoolMat_length, hbs_len], ?_, ?_⟩
  · intro b hb
    simp only [encodeBoolMat, List.mem_map] at hb
    rcases hb with ⟨_, _, rfl⟩; split_ifs <;> simp
  · intro i hi j hj hne
    have hi' : i < bs.length := by wr_omega
    have hj' : j < bs.length := by wr_omega
    have hidx_lt : i * bs.length + j < bs.length * bs.length := by
      have : (i + 1) * bs.length ≤ bs.length * bs.length := Nat.mul_le_mul_right _ hi'
      have : (i + 1) * bs.length = i * bs.length + bs.length := by ring
      wr_omega
    rw [List.getD_eq_getElem _ 0 (by rw [encodeBoolMat_length, hbs_len]; simpa [hbs_len] using hidx_lt)]
    have hget := encodeBoolMat_getElem hi' hj'
      (fwRel (localProfileGraph X AT hAT x y) bs (X ∩ AT.bag y) bs.length)
    have hget' : (encodeBoolMat bs.length (fwRel (localProfileGraph X AT hAT x y) bs (X ∩ AT.bag y) bs.length))[i * (AT.bag y).card + j]'(by rw [encodeBoolMat_length, hbs_len]; simpa [hbs_len] using hidx_lt) =
        if fwRel (localProfileGraph X AT hAT x y) bs (X ∩ AT.bag y) bs.length i j then 1 else 0 := by
      simpa only [hbs_len] using hget
    have hfw := fwRel_localProfile_iff (X := X) hAT hpy hi hj hne
    dsimp only at hfw
    rw [hget', ← hfw]
    cases fwRel (localProfileGraph X AT hAT x y) bs (X ∩ AT.bag y) bs.length i j <;> simp

/-- Zeroes the diagonal `pR[i * kB + i] := 0` for `i < kB` (`O(kB + 1)`). -/
wram_def refZeroDiag (pR, kB) {
  i := 0
  while i < kB {
    mem[pR + i * kB + i] := 0
    i := i + 1
  }
  return 0
}

def zeroDiagRel (R : ℕ → ℕ → Bool) (r : ℕ) (i j : ℕ) : Bool :=
  if i < r ∧ i = j then false else R i j

def refZeroDiagSpec (ws : ℕ) : Spec (ℕ × (ℕ → ℕ → Bool)) where
  pre := fun (kB, R) args =>
    ⨆ pR : ℕ,
      ⌜args = [pR, kB] ∧ kB * kB + 16 < 2 ^ ws⌝ *
      Assn.list pR (encodeBoolMat kB R)
  post := fun (kB, R) args r =>
    ⨆ pR : ℕ,
      ⌜args = [pR, kB] ∧ r = 0⌝ *
      Assn.list pR (encodeBoolMat kB (fun i j => if i = j then false else R i j))

theorem refZeroDiag_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hf : prog.procs[f]? = some refZeroDiag) :
    Meets ws prog f ((refZeroDiagSpec ws).withCost fun (kB, _) _ => 45 * kB + 30) := by
  sep_enter ⟨kB, R⟩ with hws
  sep_words
  have hlen : (encodeBoolMat kB R).length = kB * kB := encodeBoolMat_length _ _
  have hpR_end : 0 < kB → pR + kB * kB ≤ 2 ^ ws := fun hk => by
    have := hwords (List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.mul_pos hk hk)); wr_omega
  sep_step -- i := 0
  sep_apply (congrArg (Assn.list pR) (encodeBoolMat_congr fun i _ j _ => by simp [zeroDiagRel]) :
    Assn.list pR (encodeBoolMat kB R) = Assn.list pR (encodeBoolMat kB (zeroDiagRel R 0)))
  sep_while (fun i : ℕ =>
    (⟨[pR, kB, i],
      i ≤ kB,
      45 * (kB - i) + 12,
      [Assn.list pR (encodeBoolMat kB (zeroDiagRel R i))]⟩ : SInv))
    (fun i => kB - i)
    from 0 with i
  · have hi_lt : i < kB := by wr_omega
    have hidx_lt : i * kB + i < kB * kB := by
      have : (i + 1) * kB ≤ kB * kB := Nat.mul_le_mul_right kB hi_lt
      have : (i + 1) * kB = i * kB + kB := by ring
      wr_omega
    have hlen_cur : (encodeBoolMat kB (zeroDiagRel R i)).length = kB * kB := encodeBoolMat_length _ _
    have hpR := hpR_end (by wr_omega)
    sep_step -- mem[pR + i * kB + i] := 0
    have hmat_eq : (encodeBoolMat kB (zeroDiagRel R i)).set (i * kB + i) 0 =
        encodeBoolMat kB (zeroDiagRel R (i + 1)) := by
      conv_lhs => rw [show (0 : ℕ) = if false then 1 else 0 from rfl, encodeBoolMat_set hi_lt hi_lt]
      apply encodeBoolMat_congr; intro x _ y _
      unfold zeroDiagRel
      by_cases hxy : x = i ∧ y = i
      · rcases hxy with ⟨rfl, rfl⟩; simp
      · simp only [hxy, ↓reduceIte]
        have hiff : (x < i ∧ x = y) ↔ (x < i + 1 ∧ x = y) := by
          constructor <;> rintro ⟨a, b⟩
          · exact ⟨by wr_omega, b⟩
          · exact ⟨by have : x ≠ i := fun h => hxy ⟨h, b ▸ h⟩; wr_omega, b⟩
        simp only [hiff]
    rw [hmat_eq]
    sep_step -- i := i + 1
  · have hieq : i = kB := by wr_omega
    subst i
    sep_apply (show Assn.list pR (encodeBoolMat kB (zeroDiagRel R kB)) =
      Assn.list pR (encodeBoolMat kB (fun x y => if x = y then false else R x y)) from by
      congr 1; apply encodeBoolMat_congr; intro x hx y _; simp [zeroDiagRel, hx])
    sep_step -- return 0

end RefDfsMath

/-! ## Section 2: Shared Read-Only Config & Heap for Lazy Profile DFS -/

section RefDfsConfig

/-- Pointer bundle stored in the 16-word read-only config array `pCfg[0..16)`. -/
structure RefDfsAddrs where
  pPar : ℕ
  pLeft : ℕ
  pRight : ℕ
  pBagLen : ℕ
  pBag : ℕ
  pEdges : ℕ
  pClState : ℕ
  pInX : ℕ
  pProfFlat : ℕ

/-- Read-only TD + closure + `inX` arrays owned during lazy Step 2 profile DFS. -/
structure RefDfsROData where
  c : ℕ
  ell : ℕ
  cap : ℕ
  n : ℕ
  parList : List ℕ
  leftList : List ℕ
  rightList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ
  clStateFlat : List ℕ
  inX : List ℕ

def RefDfsROData.B (d : RefDfsROData) : ℕ := d.ell + 1
def RefDfsROData.S_cl (d : RefDfsROData) : ℕ := clStateRowWords d.c d.ell
def RefDfsROData.E_cl (d : RefDfsROData) : ℕ := clEntryWords d.c d.ell
def RefDfsROData.M_cl (d : RefDfsROData) : ℕ := clMaxVerts d.c d.ell

def refDfsCfgList (d : RefDfsROData) (a : RefDfsAddrs) : List ℕ :=
  [d.c, d.ell, d.cap, d.B, d.S_cl, d.E_cl, d.M_cl,
   a.pPar, a.pLeft, a.pRight, a.pBagLen, a.pBag, a.pEdges, a.pClState, a.pInX, a.pProfFlat]

/-- Bundled read-only heap atom (`pCfg` + all 8 read-only TD/closure/`inX` arrays). -/
irreducible_def RefDfsROHeap (pCfg : ℕ) (a : RefDfsAddrs) (d : RefDfsROData) : Assn :=
  Assn.list pCfg (refDfsCfgList d a) *
  Assn.list a.pPar d.parList * Assn.list a.pLeft d.leftList * Assn.list a.pRight d.rightList *
  Assn.list a.pBagLen d.blList * Assn.list a.pBag d.bagFlat * Assn.list a.pEdges d.edgesFlat *
  Assn.list a.pClState d.clStateFlat * Assn.list a.pInX d.inX

/-- Structural validity of the read-only DFS context relative to `(AT, hAT, X, repMap)`. -/
def RefDfsROValid {V : Type*} [Fintype V] [DecidableEq V] (ws : ℕ)
    (G : SimpleGraph ℕ) (VG X : Finset ℕ) (AT : AnnotatedTD V) (hAT : AT.IsAnnotatedTD G VG)
    (Tpref : Finset V) (repMap : V → ClosureState)
    (nid : V → ℕ) (qsOf : V → List (ℕ × FinGraph)) (d : RefDfsROData) : Prop :=
  let B := d.B
  let S_cl := d.S_cl
  let E_cl := d.E_cl
  d.parList.length = d.cap ∧ d.leftList.length = d.cap ∧ d.rightList.length = d.cap ∧
  d.blList.length = d.cap ∧ d.bagFlat.length = d.cap * B ∧
  d.edgesFlat.length = d.cap * (B * B) ∧ d.clStateFlat.length = d.cap * S_cl ∧
  d.inX.length = d.n ∧
  (∀ u < d.n, d.inX.getD u 0 = if u ∈ X then 1 else 0) ∧
  (∀ b ∈ d.inX, b = 0 ∨ b = 1) ∧
  Function.Injective nid ∧
  (∀ v : V, nid v < d.cap) ∧
  (∀ v : V, (AT.bag v).card ≤ B) ∧
  (∀ v : V, ∀ u ∈ AT.bag v, u < d.n) ∧
  (∀ v : V, d.blList.getD (nid v) 0 = (AT.bag v).card) ∧
  (∀ v : V, flatRow d.bagFlat B (nid v) = encodeBagRow B (AT.bag v)) ∧
  (∀ v : V, flatRow d.edgesFlat (B * B) (nid v) = encodeClAdj B (bagFinGraph (AT.bag v) (AT.edges v))) ∧
  (∀ v : V, match AT.tree.parent v with
    | none => d.parList.getD (nid v) d.cap = d.cap
    | some p => d.parList.getD (nid v) d.cap = nid p) ∧
  (∀ v : V,
    (d.leftList.getD (nid v) d.cap < d.cap → ∃ c ∈ AT.tree.children v, d.leftList.getD (nid v) d.cap = nid c) ∧
    (d.rightList.getD (nid v) d.cap < d.cap → ∃ c ∈ AT.tree.children v, d.rightList.getD (nid v) d.cap = nid c) ∧
    (∀ c ∈ AT.tree.children v, d.leftList.getD (nid v) d.cap = nid c ∨ d.rightList.getD (nid v) d.cap = nid c) ∧
    (d.leftList.getD (nid v) d.cap < d.cap → d.rightList.getD (nid v) d.cap < d.cap →
      d.leftList.getD (nid v) d.cap ≠ d.rightList.getD (nid v) d.cap)) ∧
  (∀ v : V, v ∉ Tpref →
    ClStateRep d.c d.ell (AT.adhesion v) (qsOf v) (repMap v) ∧
    (∀ q ∈ qsOf v, ∀ u ∈ q.2.verts, u < d.n) ∧
    (flatRow d.clStateFlat S_cl (nid v)).getD 0 0 = (qsOf v).length ∧
    ((flatRow d.clStateFlat S_cl (nid v)).drop 1).take ((qsOf v).length * E_cl) =
      encodeClState d.c d.ell (qsOf v) ∧
    (let BT := BoundariedTD.ofAnnotatedTD AT
     let hBT := ofAnnotatedTD_isBoundariedTD hAT
     let Xv := X ∩ AT.component v
     let tgt : ℕ × FinGraph :=
       (bDepthSum (BT.inducedSubTD v) (BT.inducedSubTD_isBoundariedTD hBT v) Xv,
        torsoFinGraph (BT.inducedBG hBT v).G (BT.inducedBG hBT v).verts (Xv ∪ AT.adhesion v))
     tgt ∈ repMap v ∧
     ∀ q ∈ repMap v, q.2.verts ⊆ X ∪ AT.adhesion v →
       q.2.verts.card ≤ tgt.2.verts.card ∧
       (q.2.verts.card = tgt.2.verts.card → q = tgt))) ∧
  d.cap * S_cl + d.cap * (B * B) + d.n + d.M_cl * d.M_cl + 2 * B + 128 < 2 ^ ws

end RefDfsConfig

/-! ## Section 3: Child Local Torso OR (`refOrChildTorso`) -/

section RefOrChildTorso

/-- Sub-helper 1: locates the Claim A.8 local torso index `idxZ` in `clState[z]` (`O(clMaxStates * M * B + 1)`). -/
wram_def refOrChildFind (findLocP : ℕ) (pClState, pInX, z, pAdh, kA, Scl, Ecl) {
  rowZ := pClState + z * Scl
  lenZ := mem[rowZ]
  idxZ := findLocP(rowZ + 1, lenZ, Ecl, pInX, pAdh, kA)
  return idxZ
}

/-- Sub-helper 2: given `idxZ`, ORs `H_z.edges ∩ pairFinset (adh z)` into `pProfY` (`O(B² * (M + B) + 1)`). -/
wram_def refOrChildOr (orSubP : ℕ) (pClState, pBagY, kB, z, idxZ, pAdh, kA, Scl, Ecl, Mcl, pProfY) {
  pe := pClState + z * Scl + 1 + idxZ * Ecl
  kH := mem[pe + 1]
  _r := orSubP(pAdh, kA, pe + 2, kH, pe + 2 + Mcl, Mcl, pBagY, kB, pProfY)
  return 0
}

/-- Inner helper of `refOrChildTorso`: locates `H_z` via `findP` and ORs via `orP`. -/
wram_def refOrChildApply (findP orP : ℕ)
    (pClState, pInX, pBagY, kB, z, pAdh, kA, Scl, Ecl, Mcl, pProfY) {
  idxZ := findP(pClState, pInX, z, pAdh, kA, Scl, Ecl)
  _r := orP(pClState, pBagY, kB, z, idxZ, pAdh, kA, Scl, Ecl, Mcl, pProfY)
  return 0
}

/-- For one child `z < cap` of `y`, extracts `adh(z)` via `tdAdhesion` and delegates to
`refOrChildApply`. -/
wram_def refOrChildTorso (adhP applyP : ℕ) (pCfg, pProfY, pBagY, kB, z, pAdh) {
  cap := mem[pCfg + 2]
  B := mem[pCfg + 3]
  Scl := mem[pCfg + 4]
  Ecl := mem[pCfg + 5]
  Mcl := mem[pCfg + 6]
  pPar := mem[pCfg + 7]
  pBagLen := mem[pCfg + 10]
  pBag := mem[pCfg + 11]
  pClState := mem[pCfg + 13]
  pInX := mem[pCfg + 14]
  kA := adhP(pPar, pBagLen, pBag, cap, B, z, pAdh)
  _r := applyP(pClState, pInX, pBagY, kB, z, pAdh, kA, Scl, Ecl, Mcl, pProfY)
  return 0
}

/-- Target local torso `H_z = torsoFinGraph G_z ((X ∩ comp z) ∪ adh z)` of child `z` (Claim A.8). -/
noncomputable def childTargetTorso {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} (X : Finset ℕ) (AT : AnnotatedTD V)
    (hAT : AT.IsAnnotatedTD G VG) (z : V) : FinGraph :=
  let BT := BoundariedTD.ofAnnotatedTD AT
  let hBT := ofAnnotatedTD_isBoundariedTD hAT
  torsoFinGraph (BT.inducedBG hBT z).G (BT.inducedBG hBT z).verts ((X ∩ AT.component z) ∪ AT.adhesion z)

/-- Relation after ORing `H_z.edges ∩ pairFinset (adh z)` into `R0` on `bagY`. -/
noncomputable def orChildTorsoRel {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} (X : Finset ℕ) (AT : AnnotatedTD V)
    (hAT : AT.IsAnnotatedTD G VG) (y z : V) (R0 : ℕ → ℕ → Bool) (i j : ℕ) : Bool :=
  let Hz := childTargetTorso X AT hAT z
  let bs := (AT.bag y).sort (· ≤ ·)
  R0 i j || decide (i < bs.length ∧ j < bs.length ∧
    s(bs.getD i 0, bs.getD j 0) ∈ Hz.edges ∩ pairFinset (AT.adhesion z))

lemma orSubAdjRel_childTorso_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {X : Finset ℕ} {AT : AnnotatedTD V}
    (hAT : AT.IsAnnotatedTD G VG) {y z : V} (hpz : AT.tree.parent z = some y)
    {M : ℕ} (R0 : ℕ → ℕ → Bool)
    (hcard : (childTargetTorso X AT hAT z).verts.card ≤ M) :
    let Hz := childTargetTorso X AT hAT z
    let adhZ := (AT.adhesion z).sort (· ≤ ·)
    let bagY := (AT.bag y).sort (· ≤ ·)
    encodeBoolMat bagY.length
      (orSubAdjRel adhZ (Hz.verts.sort (· ≤ ·)) (encodeClAdj M Hz) bagY M R0 adhZ.length) =
    encodeBoolMat bagY.length (orChildTorsoRel X AT hAT y z R0) := by
  intro Hz adhZ bagY
  have hsub_adh_Hz : AT.adhesion z ⊆ Hz.verts := by
    intro w hw; simp only [Hz, childTargetTorso, torsoFinGraph, Finset.mem_union]; exact Or.inr hw
  have hsub_adh_bagY : AT.adhesion z ⊆ AT.bag y := AT.toRootedTD.adhesion_subset_parent_bag hpz
  have hnd_bagY : bagY.Nodup := Finset.sort_nodup _ _
  apply encodeBoolMat_congr; intro i hi j hj
  unfold orSubAdjRel orChildTorsoRel
  apply congrArg (R0 i j || ·)
  rw [decide_eq_decide]
  constructor
  · rintro ⟨a, ha, b, hb, hi_eq, hj_eq, hadj⟩
    refine ⟨hi, hj, ?_⟩
    wr_set u := adhZ.getD a 0
    wr_set v := adhZ.getD b 0
    have hu_adh : u ∈ AT.adhesion z := by
      rw [show u = adhZ[a]'ha from List.getD_eq_getElem _ 0 ha]
      exact (Finset.mem_sort _).mp (List.getElem_mem ha)
    have hv_adh : v ∈ AT.adhesion z := by
      rw [show v = adhZ[b]'hb from List.getD_eq_getElem _ 0 hb]
      exact (Finset.mem_sort _).mp (List.getElem_mem hb)
    have hu_bagY : u ∈ bagY := (Finset.mem_sort _).mpr (hsub_adh_bagY hu_adh)
    have hv_bagY : v ∈ bagY := (Finset.mem_sort _).mpr (hsub_adh_bagY hv_adh)
    have hu_Hz : u ∈ Hz.verts.sort (· ≤ ·) := (Finset.mem_sort _).mpr (hsub_adh_Hz hu_adh)
    have hv_Hz : v ∈ Hz.verts.sort (· ≤ ·) := (Finset.mem_sort _).mpr (hsub_adh_Hz hv_adh)
    have hgi : bagY.getD i 0 = u := by
      rw [hi_eq, List.getD_eq_getElem _ 0 (List.idxOf_lt_length_iff.mpr hu_bagY), List.getElem_idxOf]
    have hgj : bagY.getD j 0 = v := by
      rw [hj_eq, List.getD_eq_getElem _ 0 (List.idxOf_lt_length_iff.mpr hv_bagY), List.getElem_idxOf]
    rw [hgi, hgj]
    have hiu : (Hz.verts.sort (· ≤ ·)).idxOf u < Hz.verts.card := by
      have := List.idxOf_lt_length_iff.mpr hu_Hz; rwa [Finset.length_sort] at this
    have hiv : (Hz.verts.sort (· ≤ ·)).idxOf v < Hz.verts.card := by
      have := List.idxOf_lt_length_iff.mpr hv_Hz; rwa [Finset.length_sort] at this
    rw [encodeClAdj_getD_lt hcard hiu hiv] at hadj
    have hgu : (Hz.verts.sort (· ≤ ·)).getD ((Hz.verts.sort (· ≤ ·)).idxOf u) 0 = u := by
      rw [List.getD_eq_getElem _ 0 (List.idxOf_lt_length_iff.mpr hu_Hz), List.getElem_idxOf]
    have hgv : (Hz.verts.sort (· ≤ ·)).getD ((Hz.verts.sort (· ≤ ·)).idxOf v) 0 = v := by
      rw [List.getD_eq_getElem _ 0 (List.idxOf_lt_length_iff.mpr hv_Hz), List.getElem_idxOf]
    rw [hgu, hgv] at hadj
    have hAdj : Hz.toSimpleGraph.Adj u v := by
      by_contra hna
      rw [ite_eq_right hna] at hadj; wr_omega
    exact Finset.mem_inter.mpr ⟨hAdj.2.2.2, mem_pairFinset_iff.mpr ⟨hAdj.1, hu_adh, hv_adh⟩⟩
  · rintro ⟨_, _, hmem⟩
    obtain ⟨hedge, hpair⟩ := Finset.mem_inter.mp hmem
    obtain ⟨hne, hu_adh, hv_adh⟩ := mem_pairFinset_iff.mp hpair
    wr_set u := bagY.getD i 0
    wr_set v := bagY.getD j 0
    have hu_adhL : u ∈ adhZ := (Finset.mem_sort _).mpr hu_adh
    have hv_adhL : v ∈ adhZ := (Finset.mem_sort _).mpr hv_adh
    obtain ⟨a, ha, hga⟩ := List.getElem_of_mem hu_adhL
    obtain ⟨b, hb, hgb⟩ := List.getElem_of_mem hv_adhL
    have hu_Hz : u ∈ Hz.verts.sort (· ≤ ·) := (Finset.mem_sort _).mpr (hsub_adh_Hz hu_adh)
    have hv_Hz : v ∈ Hz.verts.sort (· ≤ ·) := (Finset.mem_sort _).mpr (hsub_adh_Hz hv_adh)
    have hiu : (Hz.verts.sort (· ≤ ·)).idxOf u < Hz.verts.card := by
      have := List.idxOf_lt_length_iff.mpr hu_Hz; rwa [Finset.length_sort] at this
    have hiv : (Hz.verts.sort (· ≤ ·)).idxOf v < Hz.verts.card := by
      have := List.idxOf_lt_length_iff.mpr hv_Hz; rwa [Finset.length_sort] at this
    have hgu : (Hz.verts.sort (· ≤ ·)).getD ((Hz.verts.sort (· ≤ ·)).idxOf u) 0 = u := by
      rw [List.getD_eq_getElem _ 0 (List.idxOf_lt_length_iff.mpr hu_Hz), List.getElem_idxOf]
    have hgv : (Hz.verts.sort (· ≤ ·)).getD ((Hz.verts.sort (· ≤ ·)).idxOf v) 0 = v := by
      rw [List.getD_eq_getElem _ 0 (List.idxOf_lt_length_iff.mpr hv_Hz), List.getElem_idxOf]
    refine ⟨a, ha, b, hb, ?_, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ 0 ha, hga, show u = bagY[i]'hi from List.getD_eq_getElem _ 0 hi,
        List.Nodup.idxOf_getElem hnd_bagY]
    · rw [List.getD_eq_getElem _ 0 hb, hgb, show v = bagY[j]'hj from List.getD_eq_getElem _ 0 hj,
        List.Nodup.idxOf_getElem hnd_bagY]
    · rw [List.getD_eq_getElem _ 0 ha, hga, List.getD_eq_getElem _ 0 hb, hgb,
        encodeClAdj_getD_lt hcard hiu hiv, hgu, hgv]
      exact if_pos ⟨hne, hsub_adh_Hz hu_adh, hsub_adh_Hz hv_adh, hedge⟩

structure RefOrChildIn (V : Type*) [Fintype V] [DecidableEq V] where
  G : SimpleGraph ℕ
  VG : Finset ℕ
  X : Finset ℕ
  AT : AnnotatedTD V
  hAT : AT.IsAnnotatedTD G VG
  Tpref : Finset V
  repMap : V → ClosureState
  nid : V → ℕ
  qsOf : V → List (ℕ × FinGraph)
  ro : RefDfsROData
  addrs : RefDfsAddrs
  y : V
  z : V
  R0 : ℕ → ℕ → Bool

def refOrChildCost (c ell : ℕ) : ℕ :=
  let B := ell + 1
  let M := clMaxVerts c ell
  clMaxStates c ell * (M * (B + 1) + 1) + B * ((B + 1) * (M + B + 1)) + 1

def refOrChildTorsoSpec {V : Type*} [Fintype V] [DecidableEq V] (ws : ℕ) :
    Spec (RefOrChildIn V) where
  pre := fun d args =>
    ⨆ (pCfg : ℕ) (pProfY : ℕ) (pAdh : ℕ),
      ⌜args = [pCfg, pProfY, d.addrs.pBag + d.nid d.y * d.ro.B, (d.AT.bag d.y).card, d.nid d.z, pAdh] ∧
        RefDfsROValid ws d.G d.VG d.X d.AT d.hAT d.Tpref d.repMap d.nid d.qsOf d.ro ∧
        d.AT.tree.parent d.z = some d.y ∧ d.z ∉ d.Tpref⌝ *
      RefDfsROHeap pCfg d.addrs d.ro *
      Assn.list pProfY (encodeBoolMat (d.AT.bag d.y).card d.R0) *
      Assn.block pAdh d.ro.B
  post := fun d args r =>
    ⨆ (pCfg : ℕ) (pProfY : ℕ) (pAdh : ℕ),
      ⌜args = [pCfg, pProfY, d.addrs.pBag + d.nid d.y * d.ro.B, (d.AT.bag d.y).card, d.nid d.z, pAdh] ∧
        r = 0⌝ *
      RefDfsROHeap pCfg d.addrs d.ro *
      Assn.list pProfY (encodeBoolMat (d.AT.bag d.y).card (orChildTorsoRel d.X d.AT d.hAT d.y d.z d.R0)) *
      Assn.block pAdh d.ro.B

def refOrChildApplySpec {V : Type*} [Fintype V] [DecidableEq V] (ws : ℕ) :
    Spec (RefOrChildIn V) where
  pre := fun d args =>
    ⨆ (pClState : ℕ) (pInX : ℕ) (pBagY : ℕ) (pAdh : ℕ) (pProfY : ℕ),
      ⌜args = [pClState, pInX, pBagY, (d.AT.bag d.y).card, d.nid d.z,
          pAdh, (d.AT.adhesion d.z).card, d.ro.S_cl, d.ro.E_cl, d.ro.M_cl, pProfY] ∧
        RefDfsROValid ws d.G d.VG d.X d.AT d.hAT d.Tpref d.repMap d.nid d.qsOf d.ro ∧
        d.AT.tree.parent d.z = some d.y ∧ d.z ∉ d.Tpref⌝ *
      Assn.list pClState d.ro.clStateFlat * Assn.list pInX d.ro.inX *
      Assn.list pBagY ((d.AT.bag d.y).sort (· ≤ ·)) *
      Assn.list pAdh ((d.AT.adhesion d.z).sort (· ≤ ·)) *
      Assn.list pProfY (encodeBoolMat (d.AT.bag d.y).card d.R0)
  post := fun d args r =>
    ⨆ (pClState : ℕ) (pInX : ℕ) (pBagY : ℕ) (pAdh : ℕ) (pProfY : ℕ),
      ⌜args = [pClState, pInX, pBagY, (d.AT.bag d.y).card, d.nid d.z,
          pAdh, (d.AT.adhesion d.z).card, d.ro.S_cl, d.ro.E_cl, d.ro.M_cl, pProfY] ∧
        r = 0⌝ *
      Assn.list pClState d.ro.clStateFlat * Assn.list pInX d.ro.inX *
      Assn.list pBagY ((d.AT.bag d.y).sort (· ≤ ·)) *
      Assn.list pAdh ((d.AT.adhesion d.z).sort (· ≤ ·)) *
      Assn.list pProfY (encodeBoolMat (d.AT.bag d.y).card (orChildTorsoRel d.X d.AT d.hAT d.y d.z d.R0))

def refOrChildFindSpec {V : Type*} [Fintype V] [DecidableEq V] (ws : ℕ) :
    Spec (RefOrChildIn V) where
  pre := fun d args =>
    ⨆ (pClState : ℕ) (pInX : ℕ) (pAdh : ℕ),
      ⌜args = [pClState, pInX, d.nid d.z, pAdh, (d.AT.adhesion d.z).card, d.ro.S_cl, d.ro.E_cl] ∧
        RefDfsROValid ws d.G d.VG d.X d.AT d.hAT d.Tpref d.repMap d.nid d.qsOf d.ro ∧
        d.AT.tree.parent d.z = some d.y ∧ d.z ∉ d.Tpref⌝ *
      Assn.list pClState d.ro.clStateFlat * Assn.list pInX d.ro.inX *
      Assn.list pAdh ((d.AT.adhesion d.z).sort (· ≤ ·))
  post := fun d args idxOut =>
    ⨆ (pClState : ℕ) (pInX : ℕ) (pAdh : ℕ),
      ⌜args = [pClState, pInX, d.nid d.z, pAdh, (d.AT.adhesion d.z).card, d.ro.S_cl, d.ro.E_cl] ∧
        idxOut = (findLocalTorsoStep d.ro.inX ((d.AT.adhesion d.z).sort (· ≤ ·)) (d.qsOf d.z) (d.qsOf d.z).length).1⌝ *
      Assn.list pClState d.ro.clStateFlat * Assn.list pInX d.ro.inX *
      Assn.list pAdh ((d.AT.adhesion d.z).sort (· ≤ ·))

def refOrChildOrSpec {V : Type*} [Fintype V] [DecidableEq V] (ws : ℕ) :
    Spec (RefOrChildIn V) where
  pre := fun d args =>
    ⨆ (pClState : ℕ) (pBagY : ℕ) (pAdh : ℕ) (pProfY : ℕ),
      let idxBest := (findLocalTorsoStep d.ro.inX ((d.AT.adhesion d.z).sort (· ≤ ·)) (d.qsOf d.z) (d.qsOf d.z).length).1
      ⌜args = [pClState, pBagY, (d.AT.bag d.y).card, d.nid d.z, idxBest,
          pAdh, (d.AT.adhesion d.z).card, d.ro.S_cl, d.ro.E_cl, d.ro.M_cl, pProfY] ∧
        RefDfsROValid ws d.G d.VG d.X d.AT d.hAT d.Tpref d.repMap d.nid d.qsOf d.ro ∧
        d.AT.tree.parent d.z = some d.y ∧ d.z ∉ d.Tpref⌝ *
      Assn.list pClState d.ro.clStateFlat *
      Assn.list pBagY ((d.AT.bag d.y).sort (· ≤ ·)) *
      Assn.list pAdh ((d.AT.adhesion d.z).sort (· ≤ ·)) *
      Assn.list pProfY (encodeBoolMat (d.AT.bag d.y).card d.R0)
  post := fun d args r =>
    ⨆ (pClState : ℕ) (pBagY : ℕ) (pAdh : ℕ) (pProfY : ℕ),
      let idxBest := (findLocalTorsoStep d.ro.inX ((d.AT.adhesion d.z).sort (· ≤ ·)) (d.qsOf d.z) (d.qsOf d.z).length).1
      ⌜args = [pClState, pBagY, (d.AT.bag d.y).card, d.nid d.z, idxBest,
          pAdh, (d.AT.adhesion d.z).card, d.ro.S_cl, d.ro.E_cl, d.ro.M_cl, pProfY] ∧
        r = 0⌝ *
      Assn.list pClState d.ro.clStateFlat *
      Assn.list pBagY ((d.AT.bag d.y).sort (· ≤ ·)) *
      Assn.list pAdh ((d.AT.adhesion d.z).sort (· ≤ ·)) *
      Assn.list pProfY (encodeBoolMat (d.AT.bag d.y).card (orChildTorsoRel d.X d.AT d.hAT d.y d.z d.R0))

private lemma clState_row_split_dfs {c ell cap Scl Ecl : ℕ} {adh : Finset ℕ} {qs : List (ℕ × FinGraph)}
    {R : ClosureState} {clStateFlat : List ℕ} {zIdx : ℕ}
    (hScl : Scl = clStateRowWords c ell) (hEcl : Ecl = clEntryWords c ell)
    (hcl_l : clStateFlat.length = cap * Scl) (hz_cap : zIdx < cap)
    (hadh_card : adh.card ≤ ell + 1) (hrep : ClStateRep c ell adh qs R)
    (hlenZ : (flatRow clStateFlat Scl zIdx).getD 0 0 = qs.length)
    (hqs_enc : ((flatRow clStateFlat Scl zIdx).drop 1).take (qs.length * Ecl) =
      encodeClState c ell qs) (pClState : ℕ) :
    Assn.list (pClState + zIdx * Scl) (flatRow clStateFlat Scl zIdx) =
      Assn.list (pClState + zIdx * Scl) [qs.length] *
      Assn.list (pClState + zIdx * Scl + 1) (encodeClState c ell qs) *
      Assn.list (pClState + zIdx * Scl + 1 + qs.length * Ecl)
        (((flatRow clStateFlat Scl zIdx).drop 1).drop (qs.length * Ecl)) := by
  subst hScl hEcl
  have hScl_pos : 0 < clStateRowWords c ell := by have := clStateRowWords_ge_two c ell; wr_omega
  have hrow_len := flatRow_length hcl_l hz_cap
  have hrow_pos : 0 < (flatRow clStateFlat (clStateRowWords c ell) zIdx).length := by rw [hrow_len]; exact hScl_pos
  have hqs_enc_len : (encodeClState c ell qs).length = qs.length * clEntryWords c ell :=
    encodeClState_length fun q hq => clEntryValid_card_le hadh_card (hrep.2.2 q hq)
  have h1 : flatRow clStateFlat (clStateRowWords c ell) zIdx =
      [qs.length] ++ encodeClState c ell qs ++
      (((flatRow clStateFlat (clStateRowWords c ell) zIdx).drop 1).drop (qs.length * clEntryWords c ell)) := by
    have hhd : flatRow clStateFlat (clStateRowWords c ell) zIdx =
        [(flatRow clStateFlat (clStateRowWords c ell) zIdx).getD 0 0] ++
        (flatRow clStateFlat (clStateRowWords c ell) zIdx).drop 1 := by
      cases h : flatRow clStateFlat (clStateRowWords c ell) zIdx with
      | nil => rw [h] at hrow_pos; simp at hrow_pos
      | cons a tl => simp
    conv_lhs => rw [hhd, hlenZ]
    rw [List.append_assoc]; congr 1
    rw [← hqs_enc, List.take_append_drop]
  conv_lhs => rw [h1]
  rw [Assn.list_append, Assn.list_append, List.length_append, List.length_singleton, hqs_enc_len]
  simp only [Nat.add_assoc]

private irreducible_def dfsFrameAtom (F : Assn) : Assn := F

private lemma clState_focus_row_dfs {c ell cap Scl Ecl : ℕ} {adh : Finset ℕ} {qs : List (ℕ × FinGraph)}
    {R : ClosureState} {clStateFlat : List ℕ} {zIdx : ℕ}
    (hScl : Scl = clStateRowWords c ell) (hEcl : Ecl = clEntryWords c ell)
    (hcl_l : clStateFlat.length = cap * Scl) (hz_cap : zIdx < cap)
    (hadh_card : adh.card ≤ ell + 1) (hrep : ClStateRep c ell adh qs R)
    (hlenZ : (flatRow clStateFlat Scl zIdx).getD 0 0 = qs.length)
    (hqs_enc : ((flatRow clStateFlat Scl zIdx).drop 1).take (qs.length * Ecl) =
      encodeClState c ell qs) (pClState : ℕ) :
    ∃ F : Assn,
      Assn.list pClState clStateFlat =
        dfsFrameAtom F *
        Assn.list (pClState + zIdx * Scl) [qs.length] *
        Assn.list (pClState + zIdx * Scl + 1) (encodeClState c ell qs) := by
  have h1 := assn_flat_split_row pClState hcl_l hz_cap
  have h2 := clState_row_split_dfs hScl hEcl hcl_l hz_cap hadh_card hrep hlenZ hqs_enc pClState
  rw [h2] at h1
  refine ⟨Assn.list pClState (clStateFlat.take (zIdx * Scl)) *
      Assn.list (pClState + zIdx * Scl + 1 + qs.length * Ecl)
        (((flatRow clStateFlat Scl zIdx).drop 1).drop (qs.length * Ecl)) *
      Assn.list (pClState + (zIdx + 1) * Scl) (clStateFlat.drop ((zIdx + 1) * Scl)), ?_⟩
  rw [dfsFrameAtom_def, h1]; ac_rfl

private lemma clState_focus_entry_dfs {c ell cap Scl Ecl Mcl : ℕ} {adh : Finset ℕ}
    {qs : List (ℕ × FinGraph)} {R : ClosureState} {clStateFlat : List ℕ} {zIdx idxBest : ℕ}
    (hScl : Scl = clStateRowWords c ell) (hEcl : Ecl = clEntryWords c ell) (hMcl : Mcl = clMaxVerts c ell)
    (hcl_l : clStateFlat.length = cap * Scl) (hz_cap : zIdx < cap)
    (hadh_card : adh.card ≤ ell + 1) (hrep : ClStateRep c ell adh qs R)
    (hlenZ : (flatRow clStateFlat Scl zIdx).getD 0 0 = qs.length)
    (hqs_enc : ((flatRow clStateFlat Scl zIdx).drop 1).take (qs.length * Ecl) =
      encodeClState c ell qs)
    (hidx_lt : idxBest < qs.length) (pClState : ℕ) :
    let pe := pClState + zIdx * Scl + 1 + idxBest * Ecl
    let H := (qs[idxBest]'hidx_lt).2
    ∃ F : Assn,
      Assn.list pClState clStateFlat =
        dfsFrameAtom F *
        Assn.list pe [(qs[idxBest]'hidx_lt).1, H.verts.card] *
        Assn.list (pe + 2) (H.verts.sort (· ≤ ·)) *
        Assn.list (pe + 2 + Mcl) (encodeClAdj Mcl H) := by
  intro pe H
  obtain ⟨F0, hF0⟩ := clState_focus_row_dfs hScl hEcl hcl_l hz_cap hadh_card hrep hlenZ hqs_enc pClState
  have hst := assn_encodeClState_split_at (pClState + zIdx * Scl + 1) hadh_card hrep.2.2 hidx_lt
  have hent := assn_encodeClEntry_split (pClState + zIdx * Scl + 1 + idxBest * clEntryWords c ell)
    (clEntryValid_card_le hadh_card (hrep.2.2 _ (List.getElem_mem hidx_lt)))
  rw [hent] at hst
  rw [hst] at hF0
  have hpe_eq : pClState + zIdx * Scl + 1 + idxBest * clEntryWords c ell = pe := by rw [← hEcl]
  rw [hpe_eq] at hF0
  have hMcl_eq : clMaxVerts c ell = Mcl := hMcl.symm
  rw [hMcl_eq] at hF0
  refine ⟨dfsFrameAtom F0 *
      Assn.list (pClState + zIdx * Scl) [qs.length] *
      Assn.list (pClState + zIdx * Scl + 1) (encodeClState c ell (qs.take idxBest)) *
      Assn.list (pe + 2 + H.verts.card) (List.replicate (Mcl - H.verts.card) 0) *
      Assn.list (pClState + zIdx * Scl + 1 + (idxBest + 1) * clEntryWords c ell)
        (encodeClState c ell (qs.drop (idxBest + 1))), ?_⟩
  rw [dfsFrameAtom_def, hF0]; ac_rfl

theorem refOrChildFind_meets {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {prog : Program} {f findLocP : ℕ} {Kf : ℕ}
    (hf : prog.procs[f]? = some (refOrChildFind findLocP))
    (hfl : Meets ws prog findLocP ((cqFindLocalTorsoSpec ws).withCost fun (c, ell, adh, qs, _) _ =>
      Kf * (qs.length * (clMaxVerts c ell * (adh.card + 1) + 1) + 1))) :
    Meets ws prog f ((refOrChildFindSpec (V := V) ws).withCost fun d _ =>
      (Kf + 60) * refOrChildCost d.ro.c d.ro.ell) := by
  sep_enter d with hV hpz hzNot
  rcases hV with ⟨_, _, _, _, _, _, hcl_l, hinX_l, _, hinX01, _, hnid_lt, hbag_B, _, _, _, _, _, _, hcl_ok, hws⟩
  sep_words
  wr_set Scl := d.ro.S_cl; wr_set Ecl := d.ro.E_cl; wr_set Mcl := d.ro.M_cl; wr_set zIdx := d.nid d.z
  have hz_cap : zIdx < d.ro.cap := hnid_lt d.z
  have hadh_card_le : (d.AT.adhesion d.z).card ≤ d.ro.ell + 1 :=
    le_trans (Finset.card_le_card (d.AT.adhesion_subset_bag d.z)) (hbag_B d.z)
  rcases hcl_ok d.z hzNot with ⟨hrep_z, hqs_n, hlenZ_eq, hqs_enc, _, _⟩
  wr_set qs := d.qsOf d.z
  have hqs_len_le : qs.length ≤ clMaxStates d.ro.c d.ro.ell := clStateRep_length_le hadh_card_le hrep_z
  have hScl_ge2 : 2 ≤ Scl := by have := clStateRowWords_ge_two d.ro.c d.ro.ell; dsimp only [Scl, RefDfsROData.S_cl]; wr_omega
  have hpCl_end : pClState + d.ro.cap * Scl ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by rw [hcl_l]; exact Nat.mul_pos (by wr_omega) (by wr_omega))); wr_omega
  have hzS_lt : zIdx * Scl + Scl ≤ d.ro.cap * Scl := by
    have : (zIdx + 1) * Scl ≤ d.ro.cap * Scl := Nat.mul_le_mul_right Scl hz_cap
    have : (zIdx + 1) * Scl = zIdx * Scl + Scl := by ring
    wr_omega
  sep_step; subst rowZ
  obtain ⟨Fcl, hFcl⟩ := clState_focus_row_dfs (Scl := Scl) (Ecl := Ecl) rfl rfl hcl_l hz_cap hadh_card_le hrep_z hlenZ_eq hqs_enc pClState
  sep_apply hFcl
  sep_step; subst lenZ
  have hqsE_le : qs.length * Ecl < Scl := by
    have := Nat.mul_le_mul_right Ecl hqs_len_le
    dsimp only [Scl, Ecl, RefDfsROData.S_cl, RefDfsROData.E_cl, clStateRowWords] at this ⊢; wr_omega
  have hScl_le : Scl ≤ d.ro.cap * Scl := Nat.le_mul_of_pos_left Scl (by wr_omega)
  have h2Mcl : 2 * Mcl ≤ Mcl * Mcl + 2 := by
    by_cases h2 : 2 ≤ Mcl
    · have := Nat.mul_le_mul_right Mcl h2; wr_omega
    · wr_omega
  have hvalid : ∀ q ∈ qs, ClEntryValid d.ro.c d.ro.ell (d.AT.adhesion d.z) q := hrep_z.2.2
  have hqs_inX : ∀ q ∈ qs, ∀ v ∈ q.2.verts, v < d.ro.inX.length := by rw [hinX_l]; exact hqs_n
  have hws_fl : qs.length * Ecl + d.ro.inX.length + 2 * Mcl + 32 < 2 ^ ws := by wr_omega
  have hws_fl' : qs.length * clEntryWords d.ro.c d.ro.ell + d.ro.inX.length +
      2 * clMaxVerts d.ro.c d.ro.ell + 32 < 2 ^ ws := hws_fl
  sep_step from (d.ro.c, d.ro.ell, d.AT.adhesion d.z, qs, d.ro.inX)
  sep_apply hFcl.symm
  have hC2 : qs.length * (clMaxVerts d.ro.c d.ro.ell * ((d.AT.adhesion d.z).card + 1) + 1) + 1 ≤ refOrChildCost d.ro.c d.ro.ell := by
    unfold refOrChildCost; dsimp only
    have h1 : clMaxVerts d.ro.c d.ro.ell * ((d.AT.adhesion d.z).card + 1) + 1 ≤ clMaxVerts d.ro.c d.ro.ell * (d.ro.ell + 1 + 1) + 1 := by
      have := Nat.mul_le_mul_left (clMaxVerts d.ro.c d.ro.ell) (show (d.AT.adhesion d.z).card + 1 ≤ d.ro.ell + 1 + 1 by wr_omega); wr_omega
    have h2 := Nat.mul_le_mul hqs_len_le h1; wr_omega
  have hCpos : 1 ≤ refOrChildCost d.ro.c d.ro.ell := by unfold refOrChildCost; dsimp only; wr_omega
  have htot : Kf * (qs.length * (clMaxVerts d.ro.c d.ro.ell * ((d.AT.adhesion d.z).card + 1) + 1) + 1) + 50 ≤
      (Kf + 60) * refOrChildCost d.ro.c d.ro.ell := by
    have m2 := Nat.mul_le_mul_left Kf hC2
    have hsum : (Kf + 60) * refOrChildCost d.ro.c d.ro.ell =
      Kf * refOrChildCost d.ro.c d.ro.ell + 60 * refOrChildCost d.ro.c d.ro.ell := by ring
    wr_omega
  sep_step -- return idxZ

private lemma refOrChildOr_setup {V : Type*} [Fintype V] [DecidableEq V] {ws : ℕ}
    {d : RefOrChildIn V}
    (hV : RefDfsROValid ws d.G d.VG d.X d.AT d.hAT d.Tpref d.repMap d.nid d.qsOf d.ro)
    (hpz : d.AT.tree.parent d.z = some d.y) (hzNot : d.z ∉ d.Tpref) :
    let qs := d.qsOf d.z
    let idxBest := (findLocalTorsoStep d.ro.inX ((d.AT.adhesion d.z).sort (· ≤ ·)) qs qs.length).1
    ∃ hidx_lt : idxBest < qs.length,
      (qs[idxBest]'hidx_lt).2 = childTargetTorso d.X d.AT d.hAT d.z ∧
      (qs[idxBest]'hidx_lt).2.verts.card ≤ d.ro.M_cl ∧
      (∀ w ∈ (d.AT.adhesion d.z).sort (· ≤ ·),
        w ∈ (qs[idxBest]'hidx_lt).2.verts.sort (· ≤ ·) ∧ w ∈ (d.AT.bag d.y).sort (· ≤ ·)) ∧
      encodeBoolMat ((d.AT.bag d.y).sort (· ≤ ·)).length
        (orSubAdjRel ((d.AT.adhesion d.z).sort (· ≤ ·)) ((qs[idxBest]'hidx_lt).2.verts.sort (· ≤ ·))
          (encodeClAdj d.ro.M_cl (qs[idxBest]'hidx_lt).2) ((d.AT.bag d.y).sort (· ≤ ·)) d.ro.M_cl d.R0
          ((d.AT.adhesion d.z).sort (· ≤ ·)).length) =
        encodeBoolMat (d.AT.bag d.y).card (orChildTorsoRel d.X d.AT d.hAT d.y d.z d.R0) ∧
      ((d.AT.adhesion d.z).sort (· ≤ ·)).length *
        ((((d.AT.adhesion d.z).sort (· ≤ ·)).length + 1) *
          (((qs[idxBest]'hidx_lt).2.verts.sort (· ≤ ·)).length + ((d.AT.bag d.y).sort (· ≤ ·)).length + 1)) + 1 ≤
        refOrChildCost d.ro.c d.ro.ell := by
  rcases hV with ⟨_, _, _, _, _, _, _, hinX_l, hinX_ok, _, _, _, hbag_B, _, _, _, _, _, _, hcl_ok, _⟩
  have hadh_card_le : (d.AT.adhesion d.z).card ≤ d.ro.ell + 1 :=
    le_trans (Finset.card_le_card (d.AT.adhesion_subset_bag d.z)) (hbag_B d.z)
  rcases hcl_ok d.z hzNot with ⟨hrep_z, hqs_n, _, _, htgt_mem, htgt_max⟩
  wr_set idxBest := (findLocalTorsoStep d.ro.inX ((d.AT.adhesion d.z).sort (· ≤ ·)) (d.qsOf d.z) (d.qsOf d.z).length).1
  obtain ⟨_, hidx_lt, hq_eq⟩ := findLocalTorso_recovers_target hinX_l hinX_ok hrep_z hqs_n htgt_mem
    (by intro u hu; simp only [torsoFinGraph, Finset.mem_union, Finset.mem_inter] at hu
        rcases hu with ⟨huX, _⟩ | huA; exact Finset.mem_union_left _ huX; exact Finset.mem_union_right _ huA)
    htgt_max
  have hHz_eq : ((d.qsOf d.z)[idxBest]'hidx_lt).2 =
      childTargetTorso d.X d.AT d.hAT d.z := by rw [hq_eq]; rfl
  have hHz_card : ((d.qsOf d.z)[idxBest]'hidx_lt).2.verts.card ≤ d.ro.M_cl :=
    clEntryValid_card_le hadh_card_le (hrep_z.2.2 _ (List.getElem_mem hidx_lt))
  refine ⟨hidx_lt, hHz_eq, hHz_card, ?_, ?_, ?_⟩
  · intro w hw
    have hwa : w ∈ d.AT.adhesion d.z := (Finset.mem_sort _).mp hw
    refine ⟨(Finset.mem_sort _).mpr ?_, (Finset.mem_sort _).mpr (d.AT.toRootedTD.adhesion_subset_parent_bag hpz hwa)⟩
    rw [hHz_eq]; exact Finset.mem_union_right _ hwa
  · rw [hHz_eq, orSubAdjRel_childTorso_eq d.hAT hpz d.R0 (by rwa [← hHz_eq]), Finset.length_sort]
  · rw [Finset.length_sort, Finset.length_sort, Finset.length_sort]; unfold refOrChildCost; dsimp only
    have h1 : (d.AT.adhesion d.z).card + 1 ≤ d.ro.ell + 1 + 1 := by wr_omega
    have h2 : ((d.qsOf d.z)[idxBest]'hidx_lt).2.verts.card + (d.AT.bag d.y).card + 1 ≤ d.ro.M_cl + (d.ro.ell + 1) + 1 := by
      have := hbag_B d.y; dsimp only [RefDfsROData.B] at this; wr_omega
    have h3 := Nat.mul_le_mul hadh_card_le (Nat.mul_le_mul h1 h2)
    dsimp only [idxBest, RefDfsROData.M_cl] at h3; wr_omega

private structure RefOrChildCoreIn where
  adhs : List ℕ
  bys : List ℕ
  H : FinGraph
  depBest : ℕ
  zIdx : ℕ
  idxBest : ℕ
  Scl : ℕ
  Ecl : ℕ
  Mcl : ℕ
  R0 : ℕ → ℕ → Bool
  clStateFlat : List ℕ
  Fcl : Assn

private def refOrChildOrCoreSpec (ws : ℕ) : Spec RefOrChildCoreIn where
  pre := fun d args =>
    ⨆ (pClState : ℕ) (pBagY : ℕ) (pAdh : ℕ) (pProfY : ℕ),
      let pe := pClState + d.zIdx * d.Scl + 1 + d.idxBest * d.Ecl
      ⌜args = [pClState, pBagY, d.bys.length, d.zIdx, d.idxBest,
          pAdh, d.adhs.length, d.Scl, d.Ecl, d.Mcl, pProfY] ∧
        1 ≤ d.Mcl ∧ d.H.verts.card ≤ d.Mcl ∧
        d.zIdx * d.Scl + d.Scl ≤ d.clStateFlat.length ∧
        d.idxBest * d.Ecl + d.Ecl < d.Scl ∧
        2 + d.Mcl + d.Mcl * d.Mcl ≤ d.Ecl ∧
        d.adhs.length + d.Mcl * d.Mcl + d.bys.length * d.bys.length + 32 < 2 ^ ws ∧
        (∀ w ∈ d.adhs, w ∈ d.H.verts.sort (· ≤ ·) ∧ w ∈ d.bys) ∧
        Assn.list pClState d.clStateFlat =
          dfsFrameAtom d.Fcl * Assn.list pe [d.depBest, d.H.verts.card] *
          Assn.list (pe + 2) (d.H.verts.sort (· ≤ ·)) *
          Assn.list (pe + 2 + d.Mcl) (encodeClAdj d.Mcl d.H)⌝ *
      Assn.list pClState d.clStateFlat * Assn.list pBagY d.bys *
      Assn.list pAdh d.adhs * Assn.list pProfY (encodeBoolMat d.bys.length d.R0)
  post := fun d args r =>
    ⨆ (pClState : ℕ) (pBagY : ℕ) (pAdh : ℕ) (pProfY : ℕ),
      ⌜args = [pClState, pBagY, d.bys.length, d.zIdx, d.idxBest,
          pAdh, d.adhs.length, d.Scl, d.Ecl, d.Mcl, pProfY] ∧ r = 0⌝ *
      Assn.list pClState d.clStateFlat * Assn.list pBagY d.bys *
      Assn.list pAdh d.adhs *
      Assn.list pProfY (encodeBoolMat d.bys.length
        (orSubAdjRel d.adhs (d.H.verts.sort (· ≤ ·)) (encodeClAdj d.Mcl d.H) d.bys d.Mcl d.R0 d.adhs.length))

private theorem refOrChildOrCore_meets {ws : ℕ} {prog : Program} {f orSubP : ℕ} {Ko : ℕ}
    (hf : prog.procs[f]? = some (refOrChildOr orSubP))
    (hor : Meets ws prog orSubP ((refOrSubAdjSpec ws).withCost fun d _ =>
      Ko * (d.sub.length * ((d.sub.length + 1) * (d.srcV.length + d.dstV.length + 1)) + 1))) :
    Meets ws prog f ((refOrChildOrCoreSpec ws).withCost fun d _ =>
      Ko * (d.adhs.length * ((d.adhs.length + 1) * ((d.H.verts.sort (· ≤ ·)).length + d.bys.length + 1)) + 1) + 50) := by
  sep_enter d with hMcl_pos hHcard hzS_le hidxE_lt hEcl_ge hws_or hsub_mem hFcl
  sep_words
  have hMcl_sq : 1 ≤ d.Mcl * d.Mcl := Nat.mul_pos hMcl_pos hMcl_pos
  have hpCl_end : pClState + d.clStateFlat.length ≤ 2 ^ ws :=
    hwords (List.ne_nil_of_length_pos (by wr_omega))
  have hHz_len : (d.H.verts.sort (· ≤ ·)).length = d.H.verts.card := Finset.length_sort _
  have hHz_adj_len : (encodeClAdj d.Mcl d.H).length = d.Mcl * d.Mcl := encodeClAdj_length _ _
  sep_step; subst pe
  sep_apply hFcl
  sep_step; subst kH
  sep_step from (⟨d.adhs, d.H.verts.sort (· ≤ ·), encodeClAdj d.Mcl d.H, d.Mcl, d.bys, d.R0⟩ : RefOrSubIn)
  sep_apply hFcl.symm
  sep_step

theorem refOrChildOr_meets {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {prog : Program} {f orSubP : ℕ} {Ko : ℕ}
    (hf : prog.procs[f]? = some (refOrChildOr orSubP))
    (hor : Meets ws prog orSubP ((refOrSubAdjSpec ws).withCost fun d _ =>
      Ko * (d.sub.length * ((d.sub.length + 1) * (d.srcV.length + d.dstV.length + 1)) + 1))) :
    Meets ws prog f ((refOrChildOrSpec (V := V) ws).withCost fun d _ =>
      (Ko + 60) * refOrChildCost d.ro.c d.ro.ell) := by
  obtain ⟨body, hbody, hcore⟩ := refOrChildOrCore_meets hf hor
  refine ⟨body, hbody, fun d args => ?_⟩
  simp only [Spec.withCost, refOrChildOrSpec]
  refine Tri.mono_pre (P := fun ρ =>
    ⨆ (pClState : ℕ) (pBagY : ℕ) (pAdh : ℕ) (pProfY : ℕ),
      ⌜args = [pClState, pBagY, (d.AT.bag d.y).card, d.nid d.z,
          (findLocalTorsoStep d.ro.inX ((d.AT.adhesion d.z).sort (· ≤ ·)) (d.qsOf d.z) (d.qsOf d.z).length).1,
          pAdh, (d.AT.adhesion d.z).card, d.ro.S_cl, d.ro.E_cl, d.ro.M_cl, pProfY] ∧
        RefDfsROValid ws d.G d.VG d.X d.AT d.hAT d.Tpref d.repMap d.nid d.qsOf d.ro ∧
        d.AT.tree.parent d.z = some d.y ∧ d.z ∉ d.Tpref⌝ *
      (⌜ρ = argRegs args⌝ *
        (Assn.list pClState d.ro.clStateFlat * Assn.list pBagY ((d.AT.bag d.y).sort (· ≤ ·)) *
          Assn.list pAdh ((d.AT.adhesion d.z).sort (· ≤ ·)) *
          Assn.list pProfY (encodeBoolMat (d.AT.bag d.y).card d.R0) *
          $ (((Ko + 60) * refOrChildCost d.ro.c d.ro.ell : ℕ) : ℤ))))
    ?_ ?_
  · refine Tri.exists_pre fun pClState => Tri.exists_pre fun pBagY =>
      Tri.exists_pre fun pAdh => Tri.exists_pre fun pProfY =>
      Tri.pure_pre fun ⟨hargs, hV, hpz, hzNot⟩ => ?_
    obtain ⟨hidx_lt, _, hHz_card, hsub_mem, hmat_post, hC3⟩ := refOrChildOr_setup hV hpz hzNot
    rcases hV with ⟨_, _, _, _, _, _, hcl_l, _, _, _, _, hnid_lt, hbag_B, _, _, _, _, _, _, hcl_ok, hws⟩
    have hz_cap : d.nid d.z < d.ro.cap := hnid_lt d.z
    have hadh_card_le : (d.AT.adhesion d.z).card ≤ d.ro.ell + 1 :=
      le_trans (Finset.card_le_card (d.AT.adhesion_subset_bag d.z)) (hbag_B d.z)
    rcases hcl_ok d.z hzNot with ⟨hrep_z, _, hlenZ_eq, hqs_enc, _, _⟩
    wr_set qs := d.qsOf d.z
    wr_set idxBest := (findLocalTorsoStep d.ro.inX ((d.AT.adhesion d.z).sort (· ≤ ·)) qs qs.length).1
    obtain ⟨Fcl, hFcl⟩ := clState_focus_entry_dfs (Scl := d.ro.S_cl) (Ecl := d.ro.E_cl) (Mcl := d.ro.M_cl) rfl rfl rfl
      hcl_l hz_cap hadh_card_le hrep_z hlenZ_eq hqs_enc hidx_lt pClState
    let dc : RefOrChildCoreIn :=
      ⟨(d.AT.adhesion d.z).sort (· ≤ ·), (d.AT.bag d.y).sort (· ≤ ·),
       (qs[idxBest]'hidx_lt).2, (qs[idxBest]'hidx_lt).1, d.nid d.z, idxBest,
       d.ro.S_cl, d.ro.E_cl, d.ro.M_cl, d.R0, d.ro.clStateFlat, Fcl⟩
    have hby_len : dc.bys.length = (d.AT.bag d.y).card := Finset.length_sort _
    have hadh_len : dc.adhs.length = (d.AT.adhesion d.z).card := Finset.length_sort _
    have hqs_len_le : qs.length ≤ clMaxStates d.ro.c d.ro.ell := clStateRep_length_le hadh_card_le hrep_z
    have hMcl_pos : 1 ≤ dc.Mcl := by dsimp only [dc, RefDfsROData.M_cl, clMaxVerts]; wr_omega
    have hqsE_le : qs.length * d.ro.E_cl < d.ro.S_cl := by
      have := Nat.mul_le_mul_right d.ro.E_cl hqs_len_le
      dsimp only [RefDfsROData.S_cl, RefDfsROData.E_cl, clStateRowWords] at this ⊢; wr_omega
    have hidxE_lt : dc.idxBest * dc.Ecl + dc.Ecl < dc.Scl := by
      have h1 : (idxBest + 1) * d.ro.E_cl ≤ qs.length * d.ro.E_cl := Nat.mul_le_mul_right d.ro.E_cl hidx_lt
      have h2 : (idxBest + 1) * d.ro.E_cl = idxBest * d.ro.E_cl + d.ro.E_cl := by ring
      dsimp only [dc]; wr_omega
    have hzS_le : dc.zIdx * dc.Scl + dc.Scl ≤ dc.clStateFlat.length := by
      have h1 : (d.nid d.z + 1) * d.ro.S_cl ≤ d.ro.cap * d.ro.S_cl := Nat.mul_le_mul_right d.ro.S_cl hz_cap
      have h2 : (d.nid d.z + 1) * d.ro.S_cl = d.nid d.z * d.ro.S_cl + d.ro.S_cl := by ring
      dsimp only [dc]; wr_omega
    have hEcl_ge : 2 + dc.Mcl + dc.Mcl * dc.Mcl ≤ dc.Ecl := by
      dsimp only [dc, RefDfsROData.E_cl, RefDfsROData.M_cl, clEntryWords]; wr_omega
    have hadh_le_B : (d.AT.adhesion d.z).card ≤ d.ro.B := by dsimp only [RefDfsROData.B]; wr_omega
    have hB2_le : d.ro.B * d.ro.B ≤ d.ro.cap * (d.ro.B * d.ro.B) := Nat.le_mul_of_pos_left _ (by wr_omega)
    have hws_or : dc.adhs.length + dc.Mcl * dc.Mcl + dc.bys.length * dc.bys.length + 32 < 2 ^ ws := by
      rw [hadh_len, hby_len]
      have : (d.AT.bag d.y).card * (d.AT.bag d.y).card ≤ d.ro.B * d.ro.B := Nat.mul_le_mul (hbag_B d.y) (hbag_B d.y)
      dsimp only [dc]; wr_omega
    have hCpos : 1 ≤ refOrChildCost d.ro.c d.ro.ell := by unfold refOrChildCost; dsimp only; wr_omega
    have htot : Ko * (dc.adhs.length * ((dc.adhs.length + 1) * ((dc.H.verts.sort (· ≤ ·)).length + dc.bys.length + 1)) + 1) + 50 ≤
        (Ko + 60) * refOrChildCost d.ro.c d.ro.ell := by
      have m3 := Nat.mul_le_mul_left Ko hC3
      have hsum : (Ko + 60) * refOrChildCost d.ro.c d.ro.ell =
        Ko * refOrChildCost d.ro.c d.ro.ell + 60 * refOrChildCost d.ro.c d.ro.ell := by ring
      dsimp only [dc, qs, idxBest] at m3 ⊢; wr_omega
    have hcr : ($ (((Ko + 60) * refOrChildCost d.ro.c d.ro.ell : ℕ) : ℤ) : Assn) ≤
        $ ((Ko * (dc.adhs.length * ((dc.adhs.length + 1) * ((dc.H.verts.sort (· ≤ ·)).length + dc.bys.length + 1)) + 1) + 50 : ℕ) : ℤ) * Assn.gc := by
      have hdiff : (((Ko + 60) * refOrChildCost d.ro.c d.ro.ell : ℕ) : ℤ) =
          ((Ko * (dc.adhs.length * ((dc.adhs.length + 1) * ((dc.H.verts.sort (· ≤ ·)).length + dc.bys.length + 1)) + 1) + 50 : ℕ) : ℤ) +
          ((((Ko + 60) * refOrChildCost d.ro.c d.ro.ell : ℕ) : ℤ) -
            ((Ko * (dc.adhs.length * ((dc.adhs.length + 1) * ((dc.H.verts.sort (· ≤ ·)).length + dc.bys.length + 1)) + 1) + 50 : ℕ) : ℤ)) := by ring
      rw [hdiff, Assn.credits_add]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))
    refine ((hcore dc args).gc_pre.mono_pre ?_).mono_post ?_
    · intro ρ
      simp only [Spec.withCost, refOrChildOrCoreSpec]
      have hargs' : args = [pClState, pBagY, dc.bys.length, dc.zIdx, dc.idxBest,
          pAdh, dc.adhs.length, dc.Scl, dc.Ecl, dc.Mcl, pProfY] := by
        rw [hargs, hby_len, hadh_len]
      have h1 :
          Assn.list pClState d.ro.clStateFlat * Assn.list pBagY ((d.AT.bag d.y).sort (· ≤ ·)) *
          Assn.list pAdh ((d.AT.adhesion d.z).sort (· ≤ ·)) *
          Assn.list pProfY (encodeBoolMat (d.AT.bag d.y).card d.R0) ≤
          ⨆ p1 : ℕ, ⨆ p2 : ℕ, ⨆ p3 : ℕ, ⨆ p4 : ℕ,
            ⌜args = [p1, p2, dc.bys.length, dc.zIdx, dc.idxBest, p3, dc.adhs.length, dc.Scl, dc.Ecl, dc.Mcl, p4] ∧
              1 ≤ dc.Mcl ∧ dc.H.verts.card ≤ dc.Mcl ∧
              dc.zIdx * dc.Scl + dc.Scl ≤ dc.clStateFlat.length ∧
              dc.idxBest * dc.Ecl + dc.Ecl < dc.Scl ∧
              2 + dc.Mcl + dc.Mcl * dc.Mcl ≤ dc.Ecl ∧
              dc.adhs.length + dc.Mcl * dc.Mcl + dc.bys.length * dc.bys.length + 32 < 2 ^ ws ∧
              (∀ w ∈ dc.adhs, w ∈ dc.H.verts.sort (· ≤ ·) ∧ w ∈ dc.bys) ∧
              Assn.list p1 dc.clStateFlat =
                dfsFrameAtom dc.Fcl * Assn.list (p1 + dc.zIdx * dc.Scl + 1 + dc.idxBest * dc.Ecl) [dc.depBest, dc.H.verts.card] *
                Assn.list (p1 + dc.zIdx * dc.Scl + 1 + dc.idxBest * dc.Ecl + 2) (dc.H.verts.sort (· ≤ ·)) *
                Assn.list (p1 + dc.zIdx * dc.Scl + 1 + dc.idxBest * dc.Ecl + 2 + dc.Mcl) (encodeClAdj dc.Mcl dc.H)⌝ *
            Assn.list p1 dc.clStateFlat * Assn.list p2 dc.bys * Assn.list p3 dc.adhs *
            Assn.list p4 (encodeBoolMat dc.bys.length dc.R0) := by
        refine le_trans ?_ (le_iSup _ pClState)
        refine le_trans ?_ (le_iSup _ pBagY)
        refine le_trans ?_ (le_iSup _ pAdh)
        refine le_trans ?_ (le_iSup _ pProfY)
        rw [← hby_len]; simp only [mul_assoc]
        exact Assn.le_pure_mul ⟨hargs', hMcl_pos, hHz_card, hzS_le, hidxE_lt, hEcl_ge, hws_or, hsub_mem, by dsimp only [dc]; rw [hFcl]; ac_rfl⟩ le_rfl
      calc ⌜ρ = argRegs args⌝ *
            (Assn.list pClState d.ro.clStateFlat * Assn.list pBagY ((d.AT.bag d.y).sort (· ≤ ·)) *
              Assn.list pAdh ((d.AT.adhesion d.z).sort (· ≤ ·)) *
              Assn.list pProfY (encodeBoolMat (d.AT.bag d.y).card d.R0) *
              $ (((Ko + 60) * refOrChildCost d.ro.c d.ro.ell : ℕ) : ℤ))
          ≤ ⌜ρ = argRegs args⌝ *
            ((⨆ p1 : ℕ, ⨆ p2 : ℕ, ⨆ p3 : ℕ, ⨆ p4 : ℕ,
              ⌜args = [p1, p2, dc.bys.length, dc.zIdx, dc.idxBest, p3, dc.adhs.length, dc.Scl, dc.Ecl, dc.Mcl, p4] ∧
                1 ≤ dc.Mcl ∧ dc.H.verts.card ≤ dc.Mcl ∧
                dc.zIdx * dc.Scl + dc.Scl ≤ dc.clStateFlat.length ∧
                dc.idxBest * dc.Ecl + dc.Ecl < dc.Scl ∧
                2 + dc.Mcl + dc.Mcl * dc.Mcl ≤ dc.Ecl ∧
                dc.adhs.length + dc.Mcl * dc.Mcl + dc.bys.length * dc.bys.length + 32 < 2 ^ ws ∧
                (∀ w ∈ dc.adhs, w ∈ dc.H.verts.sort (· ≤ ·) ∧ w ∈ dc.bys) ∧
                Assn.list p1 dc.clStateFlat =
                  dfsFrameAtom dc.Fcl * Assn.list (p1 + dc.zIdx * dc.Scl + 1 + dc.idxBest * dc.Ecl) [dc.depBest, dc.H.verts.card] *
                  Assn.list (p1 + dc.zIdx * dc.Scl + 1 + dc.idxBest * dc.Ecl + 2) (dc.H.verts.sort (· ≤ ·)) *
                  Assn.list (p1 + dc.zIdx * dc.Scl + 1 + dc.idxBest * dc.Ecl + 2 + dc.Mcl) (encodeClAdj dc.Mcl dc.H)⌝ *
              Assn.list p1 dc.clStateFlat * Assn.list p2 dc.bys * Assn.list p3 dc.adhs *
              Assn.list p4 (encodeBoolMat dc.bys.length dc.R0)) *
              ($ ((Ko * (dc.adhs.length * ((dc.adhs.length + 1) * ((dc.H.verts.sort (· ≤ ·)).length + dc.bys.length + 1)) + 1) + 50 : ℕ) : ℤ) * Assn.gc)) :=
            Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le h1 hcr)
        _ = _ := by ac_rfl
    · intro r ρ
      simp only [Spec.withCost, refOrChildOrCoreSpec]
      refine iSup_le fun p1 => iSup_le fun p2 => iSup_le fun p3 => iSup_le fun p4 => ?_
      rw [mul_assoc, mul_assoc, mul_assoc, Assn.pure_mul_le]
      rintro ⟨hargs', hr⟩
      refine le_trans ?_ (le_iSup _ p1)
      refine le_trans ?_ (le_iSup _ p2)
      refine le_trans ?_ (le_iSup _ p3)
      refine le_trans ?_ (le_iSup _ p4)
      have hargs'' : args = [p1, p2, (d.AT.bag d.y).card, d.nid d.z, idxBest,
          p3, (d.AT.adhesion d.z).card, d.ro.S_cl, d.ro.E_cl, d.ro.M_cl, p4] := by
        rw [hargs', hby_len, hadh_len]
      rw [hmat_post]; simp only [mul_assoc]
      exact Assn.le_pure_mul ⟨hargs'', hr⟩ (le_of_eq (by ac_rfl))
  · intro ρ
    simp only [Assn.mul_iSup, Assn.iSup_mul]
    refine iSup_le fun p1 => le_trans ?_ (le_iSup _ p1)
    refine iSup_le fun p2 => le_trans ?_ (le_iSup _ p2)
    refine iSup_le fun p3 => le_trans ?_ (le_iSup _ p3)
    refine iSup_le fun p4 => le_trans ?_ (le_iSup _ p4)
    refine le_of_eq (by ac_rfl)

theorem refOrChildApply_meets {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {prog : Program} {f findP orP : ℕ} {K1 K2 : ℕ}
    (hf : prog.procs[f]? = some (refOrChildApply findP orP))
    (h1 : Meets ws prog findP ((refOrChildFindSpec (V := V) ws).withCost fun d _ => K1 * refOrChildCost d.ro.c d.ro.ell))
    (h2 : Meets ws prog orP ((refOrChildOrSpec (V := V) ws).withCost fun d _ => K2 * refOrChildCost d.ro.c d.ro.ell)) :
    Meets ws prog f ((refOrChildApplySpec (V := V) ws).withCost fun d _ =>
      (K1 + K2 + 50) * refOrChildCost d.ro.c d.ro.ell) := by
  sep_enter d with hV hpz hzNot
  sep_words
  sep_step from d
  subst idxZ
  sep_step from d
  have hCpos : 1 ≤ refOrChildCost d.ro.c d.ro.ell := by unfold refOrChildCost; dsimp only; wr_omega
  have hsum : (K1 + K2 + 50) * refOrChildCost d.ro.c d.ro.ell =
      K1 * refOrChildCost d.ro.c d.ro.ell + K2 * refOrChildCost d.ro.c d.ro.ell +
      50 * refOrChildCost d.ro.c d.ro.ell := by ring
  sep_step -- return 0

theorem refOrChildTorso_meets {V : Type*} [Fintype V] [DecidableEq V]
    {ws : ℕ} {prog : Program} {f adhP applyP : ℕ} {Ka Kap : ℕ}
    (hf : prog.procs[f]? = some (refOrChildTorso adhP applyP))
    (hadh : Meets ws prog adhP ((tdAdhesionSpec ws).withCost fun (_, B, _, _, _, _, _, _) _ => Ka * (B + 1)))
    (happ : Meets ws prog applyP ((refOrChildApplySpec (V := V) ws).withCost fun d _ =>
      Kap * refOrChildCost d.ro.c d.ro.ell)) :
    Meets ws prog f ((refOrChildTorsoSpec (V := V) ws).withCost fun d _ =>
      (Ka + Kap + 140) * refOrChildCost d.ro.c d.ro.ell) := by
  sep_enter d with hV hpz hzNot
  have hV_keep := hV
  rcases hV with ⟨hpar_l, _, _, hbl_l, hbag_l, _, _, _, _, _, hnid_inj, hnid_lt, hbag_B, _,
    hbl_ok, hbag_ok, _, hpar_ok, _, _, hws⟩
  sep_apply (RefDfsROHeap_def pCfg d.addrs d.ro)
  sep_words
  wr_set B := d.ro.B
  wr_set zIdx := d.nid d.z
  wr_set yIdx := d.nid d.y
  have hz_cap : zIdx < d.ro.cap := hnid_lt d.z
  have hy_cap : yIdx < d.ro.cap := hnid_lt d.y
  have hzy_ne : zIdx ≠ yIdx := fun heq => by
    have h1 := hnid_inj heq
    have hd := d.AT.tree.depth_eq_succ_of_parent hpz
    rw [h1] at hd; wr_omega
  have hpar_z : d.ro.parList.getD zIdx d.ro.cap = yIdx := by
    have h := hpar_ok d.z; rw [hpz] at h; exact h
  have hadh_eq : d.AT.adhesion d.z = d.AT.bag d.z ∩ d.AT.bag d.y := by
    unfold RootedTD.adhesion; rw [hpz]
  have hadh_card_le : (d.AT.adhesion d.z).card ≤ B :=
    le_trans (Finset.card_le_card (d.AT.adhesion_subset_bag d.z)) (hbag_B d.z)
  have hpCfg_end : pCfg + 16 ≤ 2 ^ ws := by have := hwords (by simp [refDfsCfgList]); simp [refDfsCfgList] at this; wr_omega
  sep_apply (show Assn.list pCfg (refDfsCfgList d.ro d.addrs) =
    Assn.list pCfg [d.ro.c, d.ro.ell, d.ro.cap, d.ro.B, d.ro.S_cl, d.ro.E_cl, d.ro.M_cl,
      d.addrs.pPar, d.addrs.pLeft, d.addrs.pRight, d.addrs.pBagLen, d.addrs.pBag, d.addrs.pEdges,
      d.addrs.pClState, d.addrs.pInX, d.addrs.pProfFlat] from rfl)
  sep_step; subst cap
  sep_step; subst B_1
  sep_step; subst Scl
  sep_step; subst Ecl
  sep_step; subst Mcl
  sep_step; subst pPar
  sep_step; subst pBagLen
  sep_step; subst pBag
  sep_step; subst pClState
  sep_step; subst pInX
  sep_apply (show Assn.list pCfg [d.ro.c, d.ro.ell, d.ro.cap, d.ro.B, d.ro.S_cl, d.ro.E_cl, d.ro.M_cl,
      d.addrs.pPar, d.addrs.pLeft, d.addrs.pRight, d.addrs.pBagLen, d.addrs.pBag, d.addrs.pEdges,
      d.addrs.pClState, d.addrs.pInX, d.addrs.pProfFlat] =
    Assn.list pCfg (refDfsCfgList d.ro d.addrs) from rfl)
  have hcapB_le : d.ro.cap * B ≤ d.ro.cap * (B * B) := Nat.mul_le_mul_left _ (Nat.le_mul_self B)
  have hws_adh : d.ro.cap * B + 2 * B + 32 < 2 ^ ws := by wr_omega
  have hadh_pre : d.ro.parList.getD zIdx d.ro.cap < d.ro.cap →
      d.ro.parList.getD zIdx d.ro.cap ≠ zIdx ∧
      d.ro.blList.getD zIdx 0 = (d.AT.bag d.z).card ∧ (d.AT.bag d.z).card ≤ B ∧
      flatRow d.ro.bagFlat B zIdx = encodeBagRow B (d.AT.bag d.z) ∧
      d.ro.blList.getD (d.ro.parList.getD zIdx d.ro.cap) 0 = (d.AT.bag d.y).card ∧ (d.AT.bag d.y).card ≤ B ∧
      flatRow d.ro.bagFlat B (d.ro.parList.getD zIdx d.ro.cap) = encodeBagRow B (d.AT.bag d.y) := fun _ =>
    ⟨by rw [hpar_z]; exact Ne.symm hzy_ne, hbl_ok d.z, hbag_B d.z, hbag_ok d.z,
     by rw [hpar_z]; exact hbl_ok d.y, hbag_B d.y, by rw [hpar_z]; exact hbag_ok d.y⟩
  sep_step from (d.ro.cap, B, zIdx, d.ro.parList, d.ro.blList, d.ro.bagFlat, d.AT.bag d.z, d.AT.bag d.y)
  have hite_adh : (if d.ro.parList.getD zIdx d.ro.cap = d.ro.cap then (∅ : Finset ℕ) else d.AT.bag d.z ∩ d.AT.bag d.y) =
      d.AT.adhesion d.z := by rw [hpar_z, ite_eq_right (by wr_omega), hadh_eq]
  rw [hite_adh] at hkA ⊢; subst hkA
  sep_apply (assn_flat_split_row d.addrs.pBag hbag_l hy_cap)
  sep_apply (show Assn.list (d.addrs.pBag + yIdx * B) (flatRow d.ro.bagFlat B yIdx) =
    Assn.list (d.addrs.pBag + yIdx * B) ((d.AT.bag d.y).sort (· ≤ ·)) *
    Assn.list (d.addrs.pBag + yIdx * B + (d.AT.bag d.y).card) (List.replicate (B - (d.AT.bag d.y).card) 0) from by
    rw [hbag_ok d.y, assn_encodeBagRow_split])
  sep_step from d
  sep_apply (show Assn.list (d.addrs.pBag + yIdx * B) ((d.AT.bag d.y).sort (· ≤ ·)) *
      Assn.list (d.addrs.pBag + yIdx * B + (d.AT.bag d.y).card) (List.replicate (B - (d.AT.bag d.y).card) 0) =
    Assn.list (d.addrs.pBag + yIdx * B) (flatRow d.ro.bagFlat B yIdx) from by
    rw [hbag_ok d.y, assn_encodeBagRow_split])
  sep_apply (assn_flat_split_row d.addrs.pBag hbag_l hy_cap).symm
  sep_apply (RefDfsROHeap_def pCfg d.addrs d.ro).symm
  have hadh_list_len : ((d.AT.adhesion d.z).sort (· ≤ ·)).length = (d.AT.adhesion d.z).card := Finset.length_sort _
  sep_apply (show Assn.list pAdh ((d.AT.adhesion d.z).sort (· ≤ ·)) *
      Assn.block (pAdh + (d.AT.adhesion d.z).card) (B - (d.AT.adhesion d.z).card) ≤ Assn.block pAdh B from by
    calc _ ≤ Assn.block pAdh (d.AT.adhesion d.z).card *
              Assn.block (pAdh + (d.AT.adhesion d.z).card) (B - (d.AT.adhesion d.z).card) :=
            Assn.mul_le_mul_of_le (Assn.list_le_block hadh_list_len) le_rfl
      _ = Assn.block pAdh B := by rw [← Assn.block_add, Nat.add_sub_of_le hadh_card_le])
  have hC1 : B + 1 ≤ refOrChildCost d.ro.c d.ro.ell := by
    unfold refOrChildCost; dsimp only
    have h1 : 1 ≤ clMaxStates d.ro.c d.ro.ell := clMaxStates_pos _ _
    have h2 : 1 ≤ clMaxVerts d.ro.c d.ro.ell := clMaxVerts_pos _ _
    have h3 : B + 1 ≤ clMaxVerts d.ro.c d.ro.ell * (d.ro.ell + 1 + 1) := by
      dsimp only [B, RefDfsROData.B]
      calc d.ro.ell + 1 + 1 = 1 * (d.ro.ell + 1 + 1) := (Nat.one_mul _).symm
        _ ≤ clMaxVerts d.ro.c d.ro.ell * (d.ro.ell + 1 + 1) := Nat.mul_le_mul_right _ h2
    have h4 : B + 1 ≤ clMaxStates d.ro.c d.ro.ell * (clMaxVerts d.ro.c d.ro.ell * (d.ro.ell + 1 + 1) + 1) :=
      le_trans (by wr_omega) (Nat.le_mul_of_pos_left _ h1)
    wr_omega
  have hCpos : 1 ≤ refOrChildCost d.ro.c d.ro.ell := by unfold refOrChildCost; dsimp only; wr_omega
  have htot : Ka * (B + 1) + Kap * refOrChildCost d.ro.c d.ro.ell + 120 ≤
      (Ka + Kap + 140) * refOrChildCost d.ro.c d.ro.ell := by
    have m1 := Nat.mul_le_mul_left Ka hC1
    have m4 : 120 ≤ 140 * refOrChildCost d.ro.c d.ro.ell := by wr_omega
    have hsum : (Ka + Kap + 140) * refOrChildCost d.ro.c d.ro.ell =
      Ka * refOrChildCost d.ro.c d.ro.ell + Kap * refOrChildCost d.ro.c d.ro.ell +
      140 * refOrChildCost d.ro.c d.ro.ell := by ring
    wr_omega
  sep_step -- return 0

end RefOrChildTorso

end MinorDecomp.Dyn

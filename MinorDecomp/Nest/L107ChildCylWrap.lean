module

public import MinorDecomp.Nest.L107ChildCylWrapFacts
import WordRAM.Sep.Tactic
import WordRAM.Sep.Bridge
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The child cylinder from the words of the drawing: `l107ChildCylWords`

The core `l107ChildCylCore` writes the child cylinder of opening `o` of a drawing `d`, for any kind
of band. It reads each part of the drawing at a pointer of its own (`l107ChildCylCoreSpec`). The
children step of Lemma 10.7 has the drawing as one list, its words `d.words`. The wrapper
`l107ChildCylWords` finds in the header of `d.words` the six parts that the core reads (the
indices `cut` and `join` of the gap radial paths of `o`, the words of sphere `o`, the masks of its
vortex, and the words `rev`), reads the word `rev` of `o`, and calls the core.

The proof of the program keeps the words of the drawing cut into pieces around these parts
(`BandSphereData.words_split`, `l107ChildCylWordsPiecesSpec`). The pieces are joined again after
that proof, by weakening its spec (`l107ChildCylWords_meets`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Find the parts that the core reads in the words of the drawing at `drP`, and call the core
(`core`) at opening `o` of a band with `k` openings and `F` families. -/
wram_def l107ChildCylWords (core : ℕ)
    (n, m, o, k, F, cylP, cylLen, gapP, nG, drP, regVP, regEP, z2P, sideP, hp) {
  kL := k * (3 * n + 2)
  iCut := 4 + o
  iJoin := 4 + k + o
  iSph := 4 + 3 * k + F + o
  iCV := 4 + 4 * k + F + 2 * kL + o
  iCE := 4 + 5 * k + F + 2 * kL + o
  iRev := 6 + 6 * k + F + 2 * kL
  aCut := mem[drP + iCut + 1]
  aJoin := mem[drP + iJoin + 1]
  aSph := mem[drP + iSph + 1]
  bSph := mem[drP + iSph + 2]
  aCV := mem[drP + iCV + 1]
  aCE := mem[drP + iCE + 1]
  aRev := mem[drP + iRev + 1]
  rev := mem[drP + aRev + o]
  sphP := drP + aSph
  sphLen := bSph - aSph
  coreVP := drP + aCV
  coreEP := drP + aCE
  cutP := drP + aCut
  joinP := drP + aJoin
  r := core(n, m, o, rev, cylP, cylLen, sphP, sphLen, coreVP, coreEP, regVP, regEP, z2P, sideP,
    gapP, cutP, joinP, nG, hp)
  return r
}

/-- The cost of the wrapper: the cost of the core, and a constant. -/
def l107ChildCylWordsCost (n cylLen sphLen nG : ℕ) : ℕ :=
  l107ChildCylCoreCost n cylLen sphLen nG + 200

/-- **The spec of `l107ChildCylWords`**, for any kind of band, any level `m` and any opening `o`.

* **Arguments (15):** `[n, m, o, k, F, cylP, cylLen, gapP, nG, drP, regVP, regEP, z2P, sideP,
  hp]`, where `k` and `F` are the numbers of openings and families of the kind.
* **Precondition:** the cylinder at `cylP`, the words of the drawing at `drP`, the masks of the
  inner region, of `Z₂` and the opening words at `regVP`, `regEP`, `z2P`, `sideP`, the gap radial
  paths of `o` at `gapP`, and the free memory of the core at `hp`.
* **Postcondition:** the post of the core (`l107ChildCylCoreSpec`), with the words of the drawing
  kept. -/
noncomputable def l107ChildCylWordsSpec (w : ℕ) : Spec L107CylCoreInput where
  pre := fun s args =>
    let B := s.d.sph s.o
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let cylEnc := encodeCylinder s.T s.hR s.arcChoice s.hN s.P
    let nG := s.nG s.o
    let space := l107ChildCylCoreSpace s.n cylEnc.length B.words.length nG
    ⨆ (cylP : ℕ) (gapP : ℕ) (drP : ℕ) (regVP : ℕ) (regEP : ℕ) (z2P : ℕ) (sideP : ℕ) (hp : ℕ),
      ⌜args = [s.n, s.m, s.o.1, s.κ.openings, s.κ.families, cylP, cylEnc.length, gapP, nG, drP,
          regVP, regEP, z2P, sideP, hp] ∧
        s.S.graph.IsValid ∧ cylP + cylEnc.length < 2 ^ w ∧ drP + s.d.words.length < 2 ^ w ∧
        regVP + nV < 2 ^ w ∧ regEP + nE < 2 ^ w ∧ z2P + nV < 2 ^ w ∧ sideP + nV < 2 ^ w ∧
        gapP + nG < 2 ^ w ∧ hp + space < 2 ^ w⌝ *
      Assn.list cylP cylEnc *
      Assn.list drP s.d.words *
      Assn.list regVP (setMask nV (s.d.regV s.m)) *
      Assn.list regEP (setMask nE (s.d.regE s.m)) *
      Assn.list z2P (setMask nV (s.Z₂ : Set ℕ)) *
      Assn.list sideP (sideWords nV s.side) *
      Assn.list gapP (List.ofFn fun k => (s.gap s.o k).1) *
      Assn.free hp space *
      $ (l107ChildCylWordsCost s.n cylEnc.length B.words.length nG : ℤ)
  post := fun s args ret =>
    let B := s.d.sph s.o
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let cylEnc := encodeCylinder s.T s.hR s.arcChoice s.hN s.P
    let nG := s.nG s.o
    let space := l107ChildCylCoreSpace s.n cylEnc.length B.words.length nG
    let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
    let V_ctr := setList nV (s.d.ctrV s.m s.Z₂ s.side s.o)
    let E_ctr := setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)
    let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
    let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
    let rayEnds := List.ofFn fun k => s.d.rayEnd (m := s.m) s.hP hm s.o k
    let M_tr := l107ChildTracedMap vList eList (B.l107PeelMap s.m hm) (B.l107PeelOuterF s.m hm).1
      ⟨B.l107PeelCtrPorts s.m hm, V_ctr, E_ctr, (B.l107PeelCenterF s.m hm).1⟩
      (B.l107PeelOrdCells s.m hm) (B.l107PeelIsInt s.m hm) (B.l107PeelOrdCells_face_lt s.m hm)
    ⨆ (cylP : ℕ) (gapP : ℕ) (drP : ℕ) (regVP : ℕ) (regEP : ℕ) (z2P : ℕ) (sideP : ℕ) (hp : ℕ)
      (chData : B.L107SphereChildData s.m s.q (by have := s.hmq; wr_omega)
        V_ctr E_ctr (s.d.rev s.o) vList eList M_tr),
      let out := encodeCylinder chData.ch.T_c chData.ch.hR_c (fun _ => false)
        chData.ch.hN_c (s.d.childRay s.hP s.hmq chData.ch)
      let vListP := hp + 8
      let eListP := vListP + vList.length
      let rayEndP := eListP + eList.length
      let outP := rayEndP + nG
      let used := 8 + vList.length + eList.length + nG + out.length
      ⌜args = [s.n, s.m, s.o.1, s.κ.openings, s.κ.families, cylP, cylEnc.length, gapP, nG, drP,
          regVP, regEP, z2P, sideP, hp] ∧
        used ≤ space ∧ ret = hp + used⌝ *
      Assn.list cylP cylEnc *
      Assn.list drP s.d.words *
      Assn.list regVP (setMask nV (s.d.regV s.m)) *
      Assn.list regEP (setMask nE (s.d.regE s.m)) *
      Assn.list z2P (setMask nV (s.Z₂ : Set ℕ)) *
      Assn.list sideP (sideWords nV s.side) *
      Assn.list gapP (List.ofFn fun k => (s.gap s.o k).1) *
      Assn.list hp [outP, out.length, rayEndP, nG, vListP, vList.length, eListP, eList.length] *
      Assn.list vListP vList *
      Assn.list eListP eList *
      Assn.list rayEndP rayEnds *
      Assn.list outP out *
      Assn.block (hp + used) (space - used)

end

/-! ### The proof of the program -/

/-- The spec that the proof of the program gives: the post of `l107ChildCylWordsSpec`, with the
words of the drawing cut into pieces (`BandSphereData.words_split`). -/
private noncomputable def l107ChildCylWordsPiecesSpec (w : ℕ) : Spec L107CylCoreInput where
  pre := (l107ChildCylWordsSpec w).pre
  post := fun s args ret =>
    let B := s.d.sph s.o
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let cylEnc := encodeCylinder s.T s.hR s.arcChoice s.hN s.P
    let nG := s.nG s.o
    let space := l107ChildCylCoreSpace s.n cylEnc.length B.words.length nG
    let hm : s.m ≤ 3 * s.n := by have := s.hmq; wr_omega
    let V_ctr := setList nV (s.d.ctrV s.m s.Z₂ s.side s.o)
    let E_ctr := setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)
    let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
    let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
    let rayEnds := List.ofFn fun k => s.d.rayEnd (m := s.m) s.hP hm s.o k
    let M_tr := l107ChildTracedMap vList eList (B.l107PeelMap s.m hm) (B.l107PeelOuterF s.m hm).1
      ⟨B.l107PeelCtrPorts s.m hm, V_ctr, E_ctr, (B.l107PeelCenterF s.m hm).1⟩
      (B.l107PeelOrdCells s.m hm) (B.l107PeelIsInt s.m hm) (B.l107PeelOrdCells_face_lt s.m hm)
    let k := s.κ.openings
    let F := s.κ.families
    let ps := partStart s.d.parts
    ⨆ (cylP : ℕ) (gapP : ℕ) (drP : ℕ) (regVP : ℕ) (regEP : ℕ) (z2P : ℕ) (sideP : ℕ) (hp : ℕ)
      (chData : B.L107SphereChildData s.m s.q (by have := s.hmq; wr_omega)
        V_ctr E_ctr (s.d.rev s.o) vList eList M_tr),
      let out := encodeCylinder chData.ch.T_c chData.ch.hR_c (fun _ => false)
        chData.ch.hN_c (s.d.childRay s.hP s.hmq chData.ch)
      let vListP := hp + 8
      let eListP := vListP + vList.length
      let rayEndP := eListP + eList.length
      let outP := rayEndP + nG
      let used := 8 + vList.length + eList.length + nG + out.length
      ⌜args = [s.n, s.m, s.o.1, k, F, cylP, cylEnc.length, gapP, nG, drP,
          regVP, regEP, z2P, sideP, hp] ∧
        used ≤ space ∧ ret = hp + used⌝ *
      Assn.list cylP cylEnc *
      Assn.list drP (wordSeg s.d.words 0 (ps (l107wCutIdx s.o.1))) *
      Assn.list (drP + ps (l107wCutIdx s.o.1)) (List.ofFn fun k => s.d.cut s.o k) *
      Assn.list (drP + ps (l107wJoinIdx k s.o.1)) (List.ofFn fun k => s.d.join s.o k) *
      Assn.list (drP + ps (l107wSphIdx k F s.o.1)) B.words *
      Assn.list (drP + ps (l107wCoreVIdx s.n k F s.o.1)) (setMask nV B.coreV) *
      Assn.list (drP + ps (l107wCoreEIdx s.n k F s.o.1)) (setMask nE B.coreE) *
      Assn.list (drP + ps (l107wRevIdx s.n k F)) (List.ofFn fun o => (s.d.rev o).toNat) *
      s.d.coreGaps drP s.o *
      Assn.list regVP (setMask nV (s.d.regV s.m)) *
      Assn.list regEP (setMask nE (s.d.regE s.m)) *
      Assn.list z2P (setMask nV (s.Z₂ : Set ℕ)) *
      Assn.list sideP (sideWords nV s.side) *
      Assn.list gapP (List.ofFn fun k => (s.gap s.o k).1) *
      Assn.list hp [outP, out.length, rayEndP, nG, vListP, vList.length, eListP, eList.length] *
      Assn.list vListP vList *
      Assn.list eListP eList *
      Assn.list rayEndP rayEnds *
      Assn.list outP out *
      Assn.block (hp + used) (space - used)

/-- A word of the header of the drawing, read in the words before part `cut o`. -/
private theorem hdr_get {s : L107CylCoreInput} {A i j : ℕ} (hA : A ≤ s.d.words.length)
    (hi : i ≤ s.d.parts.length) (hj : j = i + 1) (h : j < (wordSeg s.d.words 0 A).length) :
    (wordSeg s.d.words 0 A)[j] = partStart s.d.parts i :=
  l107w_header_getElem s.d.parts hA hi hj h

private theorem words_len (s : L107CylCoreInput) :
    s.d.words.length = partStart s.d.parts s.d.parts.length :=
  (partStart_length _).symm

private theorem idx_lt (s : L107CylCoreInput) {i : ℕ}
    (hi : i ≤ l107wRevIdx s.n s.κ.openings s.κ.families) : i < s.d.parts.length := by
  rw [s.d.parts_length_eq]; simp only [l107wRevIdx] at hi; wr_omega

/-- Part `i` of the drawing lies inside its words. -/
private theorem part_fit (s : L107CylCoreInput) {i : ℕ} {l : List ℕ}
    (hi : i ≤ l107wRevIdx s.n s.κ.openings s.κ.families) (hl : s.d.parts.getD i [] = l) :
    partStart s.d.parts i + l.length ≤ s.d.words.length := by
  rw [← hl]; exact partStart_add_le s.d.parts (idx_lt s hi)

/-- The words of sphere `o` end where the next part starts. -/
private theorem sph_len (s : L107CylCoreInput) :
    partStart s.d.parts (l107wSphIdx s.κ.openings s.κ.families s.o.1 + 1) -
      partStart s.d.parts (l107wSphIdx s.κ.openings s.κ.families s.o.1) =
      (s.d.sph s.o).words.length := by
  obtain ⟨-, -, h3, h4, h5⟩ := BandSphereData.idx_order (n := s.n) s.κ s.o
  rw [encParts_partStart_sub _ (idx_lt s (by wr_omega)), ← s.d.parts_getD_sph s.o]
  rfl

private theorem setMask_len (N : ℕ) (X : Set ℕ) : (setMask N X).length = N := by
  simp [setMask]

private theorem fits (s : L107CylCoreInput) :
    partStart s.d.parts (l107wCutIdx s.o.1) + s.nG s.o ≤ s.d.words.length ∧
    partStart s.d.parts (l107wJoinIdx s.κ.openings s.o.1) + s.nG s.o ≤ s.d.words.length ∧
    partStart s.d.parts (l107wSphIdx s.κ.openings s.κ.families s.o.1) +
      (s.d.sph s.o).words.length ≤ s.d.words.length ∧
    partStart s.d.parts (l107wCoreVIdx s.n s.κ.openings s.κ.families s.o.1) + s.S.graph.n ≤
      s.d.words.length ∧
    partStart s.d.parts (l107wCoreEIdx s.n s.κ.openings s.κ.families s.o.1) + s.S.graph.m ≤
      s.d.words.length := by
  have ho := s.o.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := part_fit s (by simp only [l107wRevIdx]; wr_omega) (s.d.parts_getD_cut s.o)
    rw [List.length_ofFn] at this; exact this
  · have := part_fit s (by simp only [l107wRevIdx]; wr_omega) (s.d.parts_getD_join s.o)
    rw [List.length_ofFn] at this; exact this
  · exact part_fit s (by simp only [l107wRevIdx, l107wSphIdx]; wr_omega) (s.d.parts_getD_sph s.o)
  · have := part_fit s (by simp only [l107wRevIdx]; wr_omega) (s.d.parts_getD_coreV s.o)
    rw [setMask_len] at this; exact this
  · have := part_fit s (by simp only [l107wRevIdx]; wr_omega) (s.d.parts_getD_coreE s.o)
    rw [setMask_len] at this; exact this

-- The proof below never unfolds these definitions. Lean would try to unfold them when it
-- compares two facts that differ, which is slow, so they are irreducible here.
attribute [local irreducible] encodeCylinder BandSphereData.words BandSphereData.parts setMask
  sideWords l107ChildCylCoreSpace l107ChildCylCoreCost wordSeg BandSphere.words l107wCutIdx l107wJoinIdx l107wSphIdx l107wCoreVIdx l107wCoreEIdx l107wRevIdx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
private theorem l107ChildCylWords_meets_pieces {w : ℕ} {p : Program} {fn core : ℕ}
    (hproc : p.procs[fn]? = some (l107ChildCylWords core))
    (hC : Meets w p core (l107ChildCylCoreSpec w)) :
    Meets w p fn (l107ChildCylWordsPiecesSpec w) := by
  sep_enter s with hval hcyl hdr hrv hre hz2 hsd hgp hhp
  dsimp only [l107ChildCylWordsCost] at *
  -- The facts about the six parts.
  have ho := s.o.2
  have hpl := s.d.parts_length_eq
  obtain ⟨o1, o2, o3, o4, o5⟩ := BandSphereData.idx_order (n := s.n) s.κ s.o
  have hWl := words_len s
  have hsl := sph_len s
  obtain ⟨f1, f2, f3, f4, f5⟩ := fits s
  have hrl : (List.ofFn fun o => (s.d.rev o).toNat).length = s.κ.openings := List.length_ofFn
  have hkn : 3 * s.n + 2 ≤ s.κ.openings * (3 * s.n + 2) := Nat.le_mul_of_pos_left _ (by wr_omega)
  have hpw : s.d.parts.length ≤ s.d.words.length := by rw [hWl]; unfold partStart; wr_omega
  have hmono := fun a b (h : a ≤ b) => l107w_partStart_mono s.d.parts h
  have hA : partStart s.d.parts (l107wCutIdx s.o.1) ≤ s.d.words.length := by
    rw [hWl]; exact hmono _ _ (by simp only [l107wCutIdx]; wr_omega)
  have hAlen := wordSeg_length (W := s.d.words) (Nat.zero_le _) hA
  have hAge : s.d.parts.length + 2 ≤ partStart s.d.parts (l107wCutIdx s.o.1) := by
    unfold partStart; wr_omega
  sep_apply (s.d.words_split drP s.o)
  -- The indices of the six parts.
  iterate 7 sep_step
  subst hkL hiCut hiJoin hiSph hiCV hiCE hiRev
  -- The starts of the six parts, read in the header.
  sep_step
  obtain rfl : aCut = partStart s.d.parts (l107wCutIdx s.o.1) := by
    rw [haCut]; exact hdr_get hA (by simp only [l107wCutIdx]; wr_omega)
      (by simp only [l107wCutIdx]; wr_omega) _
  sep_step
  obtain rfl : aJoin = partStart s.d.parts (l107wJoinIdx s.κ.openings s.o.1) := by
    rw [haJoin]; exact hdr_get hA (by simp only [l107wJoinIdx]; wr_omega)
      (by simp only [l107wJoinIdx]; wr_omega) _
  sep_step
  obtain rfl : aSph = partStart s.d.parts (l107wSphIdx s.κ.openings s.κ.families s.o.1) := by
    rw [haSph]; exact hdr_get hA (by simp only [l107wSphIdx]; wr_omega)
      (by simp only [l107wSphIdx]; wr_omega) _
  sep_step
  obtain rfl : bSph = partStart s.d.parts (l107wSphIdx s.κ.openings s.κ.families s.o.1 + 1) := by
    rw [hbSph]; exact hdr_get hA (by simp only [l107wSphIdx]; wr_omega)
      (by simp only [l107wSphIdx]; wr_omega) _
  sep_step
  obtain rfl : aCV = partStart s.d.parts (l107wCoreVIdx s.n s.κ.openings s.κ.families s.o.1) := by
    rw [haCV]; exact hdr_get hA (by simp only [l107wCoreVIdx]; wr_omega)
      (by simp only [l107wCoreVIdx]; wr_omega) _
  sep_step
  obtain rfl : aCE = partStart s.d.parts (l107wCoreEIdx s.n s.κ.openings s.κ.families s.o.1) := by
    rw [haCE]; exact hdr_get hA (by simp only [l107wCoreEIdx]; wr_omega)
      (by simp only [l107wCoreEIdx]; wr_omega) _
  sep_step
  obtain rfl : aRev = partStart s.d.parts (l107wRevIdx s.n s.κ.openings s.κ.families) := by
    rw [haRev]; exact hdr_get hA (by simp only [l107wRevIdx]; wr_omega)
      (by simp only [l107wRevIdx]; wr_omega) _
  -- The word `rev` of opening `o`.
  sep_step
  simp only [List.getElem_ofFn, Fin.eta] at hrev
  subst hrev
  -- The pointers of the parts, and the call of the core.
  iterate 6 sep_step
  subst hsphP hsphLen hcoreVP hcoreEP hcutP hjoinP
  sep_step from s
  sep_run

/-- **`l107ChildCylWords` meets its spec** when the core meets its spec: the words of the drawing,
cut into pieces in the proof of the program, are joined again (`BandSphereData.words_split`). -/
public theorem l107ChildCylWords_meets {w : ℕ} {p : Program} {fn core : ℕ}
    (hproc : p.procs[fn]? = some (l107ChildCylWords core))
    (hC : Meets w p core (l107ChildCylCoreSpec w)) :
    Meets w p fn (l107ChildCylWordsSpec w) := by
  refine Meets.weaken (l107ChildCylWords_meets_pieces hproc hC)
    fun s args _ _ _ _ hpre => ⟨s, hpre, fun v => ?_⟩
  refine le_trans ?_ (Assn.le_mul_gc _)
  dsimp only [l107ChildCylWordsPiecesSpec, l107ChildCylWordsSpec]
  refine iSup_le fun cylP => iSup_le fun gapP => iSup_le fun drP => iSup_le fun regVP =>
    iSup_le fun regEP => iSup_le fun z2P => iSup_le fun sideP => iSup_le fun hp =>
    iSup_le fun chData => ?_
  refine le_iSup_of_le cylP (le_iSup_of_le gapP (le_iSup_of_le drP (le_iSup_of_le regVP
    (le_iSup_of_le regEP (le_iSup_of_le z2P (le_iSup_of_le sideP (le_iSup_of_le hp
    (le_iSup_of_le chData (le_of_eq ?_)))))))))
  rw [s.d.words_split drP s.o]
  simp only [mul_assoc]

end MinorDecomp

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunCropMath
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereHelpers
public import MinorDecomp.Nest.BandAlgoPasteTwo
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Exchange-Cycle, Radial path, and Path Slicer (`BandAlgoLetterCrossRunSphereChordsCopy`)

Copies the 10 cylinder slices needed by `lcBuildChordPieces` (the exchange cycle `C_{g+1+ex}` and
the four exchange radial paths `radXa, radYa, radXb, radYb`, vertices and edges) and the 4 path
slices (`railA, railB`, vertices and edges) from `idx.cylEnc = encParts ls` and
`(Transaction.mk rails_S).encode` into 14 contiguous scratch slots of `S` words each starting at
`pBuf + 24`, while recording their lengths in `pBuf[10..19]` and `pBuf[22..23]`.

Copying each slice one at a time via `lcRun_encParts_split1` and `bandCopy` avoids any aliasing
or distinctness requirements between the 14 parts, preserves `idx.cylEnc` and `rails_S.encode`
untouched, and runs in `O(S + 1)` time with three calls to `bandCopy`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Input, Layout, Procedure, and Spec -/

@[expose] public section

/-- Plain data input for `lcRunSphereChordsCopy`. -/
structure LcRunSphereChordsCopyInput where
  ls : List (List ℕ)
  rails_S : List Path
  selAll : List ℕ
  s : ℕ
  K : ℕ
  r : ℕ
  g : ℕ
  n : ℕ
  S : ℕ

/-- The 10 cylinder part indices copied for the exchange cycle and four exchange radial paths. -/
def lcRunChordsPartIdxs (x : LcRunSphereChordsCopyInput) : List ℕ :=
  let ex := 3 * x.n + 2
  let rEx := x.g + 1 + ex
  let aS := 2 + ex
  let bS := 8 * x.n - 3 - ex
  let jA := x.selAll.getD aS 0
  let jB := x.selAll.getD bS 0
  [9 + rEx, 9 + x.s + rEx,
   9 + 2 * x.s + jA, 9 + 2 * x.s + x.K + jA,
   9 + 2 * x.s + x.r + jA, 9 + 2 * x.s + x.K + x.r + jA,
   9 + 2 * x.s + jB, 9 + 2 * x.s + x.K + jB,
   9 + 2 * x.s + x.r + jB, 9 + 2 * x.s + x.K + x.r + jB]

/-- Total buffer footprint (words from `pBuf`) of `lcRunSphereChordsCopy`. -/
def lcRunSphereChordsCopySpace (S : ℕ) : ℕ := 24 + 14 * S

/-- Explicit linear time bound of `lcRunSphereChordsCopy`. -/
def lcRunSphereChordsCopyCost (S : ℕ) : ℕ := 900 * S + 1600

/-- Copy the 10 exchange cylinder slices and 4 exchange path slices into 14 `S`-word slots
starting at `pBuf + 24`, storing the 24-word header at `pBuf[0..23]`. -/
wram_def lcRunSphereChordsCopy (copyP : ℕ)
    (pCyl, pRailsS, pRailOffs, pSelAll, s, K, r, g, n, S, pBuf) {
  ex := 3 * n + 2
  rEx := g + 1 + ex
  aS := 2 + ex
  bS := 8 * n - 3 - ex
  jA := mem[pSelAll + aS]
  jB := mem[pSelAll + bS]
  baseR := 9 + 2 * s
  mem[pBuf + 0] := 9 + rEx
  mem[pBuf + 1] := 9 + s + rEx
  mem[pBuf + 2] := baseR + jA
  mem[pBuf + 3] := baseR + K + jA
  mem[pBuf + 4] := baseR + r + jA
  mem[pBuf + 5] := baseR + K + r + jA
  mem[pBuf + 6] := baseR + jB
  mem[pBuf + 7] := baseR + K + jB
  mem[pBuf + 8] := baseR + r + jB
  mem[pBuf + 9] := baseR + K + r + jB
  for t in 0 .. 10 {
    pIdx := mem[pBuf + t]
    off := mem[pCyl + 1 + pIdx]
    nxt := mem[pCyl + 2 + pIdx]
    len := nxt - off
    mem[pBuf + 10 + t] := len
    u := copyP(pCyl + off, pBuf + 24 + t * S, len)
    nop := 0
  }
  mem[pBuf + 20] := aS
  mem[pBuf + 21] := bS
  for t in 0 .. 2 {
    k := mem[pBuf + 20 + t]
    rOff := mem[pRailOffs + k]
    nv := mem[pRailsS + rOff]
    ne := mem[pRailsS + rOff + 1 + nv]
    mem[pBuf + 22 + t] := nv
    u := copyP(pRailsS + rOff + 1, pBuf + 24 + (10 + 2 * t) * S, nv)
    u := copyP(pRailsS + rOff + 2 + nv, pBuf + 24 + (11 + 2 * t) * S, ne)
    nop := 0
  }
  return 0
}

/-- Separating conjunction of the first `k` copied cylinder slices in slots `0 .. k - 1`. -/
def lcRunCopyCylSlots (ls : List (List ℕ)) (idxs : List ℕ) (base S : ℕ) : ℕ → Assn
  | 0 => Assn.emp
  | k + 1 =>
    let P := ls.getD (idxs.getD k 0) []
    lcRunCopyCylSlots ls idxs base S k *
    Assn.list (base + k * S) (P ++ List.replicate (S - P.length) 0)

/-- The 24-word header written at `pBuf[0..23]` by `lcRunSphereChordsCopy`. -/
def lcRunChordsCopyMeta (x : LcRunSphereChordsCopyInput) : List ℕ :=
  let idxs := lcRunChordsPartIdxs x
  let ex := 3 * x.n + 2
  let aS := 2 + ex
  let bS := 8 * x.n - 3 - ex
  let rA := x.rails_S.getD aS ⟨[], []⟩
  let rB := x.rails_S.getD bS ⟨[], []⟩
  idxs ++ (idxs.map fun p => (x.ls.getD p []).length) ++ [aS, bS, rA.verts.length, rB.verts.length]

/-- Full output ownership of `lcRunSphereChordsCopy` at `pBuf`. -/
def lcRunSphereChordsCopyOut (x : LcRunSphereChordsCopyInput) (pBuf : ℕ) : Assn :=
  let idxs := lcRunChordsPartIdxs x
  let ex := 3 * x.n + 2
  let aS := 2 + ex
  let bS := 8 * x.n - 3 - ex
  let rA := x.rails_S.getD aS ⟨[], []⟩
  let rB := x.rails_S.getD bS ⟨[], []⟩
  Assn.list pBuf (lcRunChordsCopyMeta x) *
  lcRunCopyCylSlots x.ls idxs (pBuf + 24) x.S 10 *
  Assn.list (pBuf + 24 + 10 * x.S) (rA.verts ++ List.replicate (x.S - rA.verts.length) 0) *
  Assn.list (pBuf + 24 + 11 * x.S) (rA.edges ++ List.replicate (x.S - rA.edges.length) 0) *
  Assn.list (pBuf + 24 + 12 * x.S) (rB.verts ++ List.replicate (x.S - rB.verts.length) 0) *
  Assn.list (pBuf + 24 + 13 * x.S) (rB.edges ++ List.replicate (x.S - rB.edges.length) 0)

/-- Specification of `lcRunSphereChordsCopy`. -/
def lcRunSphereChordsCopySpec (w : ℕ) : Spec LcRunSphereChordsCopyInput where
  pre := fun x args =>
    let ex := 3 * x.n + 2
    let aS := 2 + ex
    let bS := 8 * x.n - 3 - ex
    let rA := x.rails_S.getD aS ⟨[], []⟩
    let rB := x.rails_S.getD bS ⟨[], []⟩
    ⨆ (pCyl : ℕ) (pRailsS : ℕ) (pRailOffs : ℕ) (pSelAll : ℕ) (pBuf : ℕ),
      ⌜args = [pCyl, pRailsS, pRailOffs, pSelAll, x.s, x.K, x.r, x.g, x.n, x.S, pBuf] ∧
        10 ≤ x.n ∧ x.selAll.length = 8 * x.n ∧ x.rails_S.length = 8 * x.n ∧
        (∀ p ∈ lcRunChordsPartIdxs x, p < x.ls.length ∧ (x.ls.getD p []).length ≤ x.S) ∧
        rA.verts.length ≤ x.S ∧ rA.edges.length ≤ x.S ∧
        rB.verts.length ≤ x.S ∧ rB.edges.length ≤ x.S ∧
        pCyl + (encParts x.ls).length < 2 ^ w ∧
        pRailsS + (Transaction.mk x.rails_S).encode.length < 2 ^ w ∧
        pRailOffs + x.rails_S.length < 2 ^ w ∧
        pSelAll + x.selAll.length < 2 ^ w ∧
        pBuf + lcRunSphereChordsCopySpace x.S < 2 ^ w ∧
        8 * x.n < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pCyl (encParts x.ls) *
      Assn.list pRailsS (Transaction.mk x.rails_S).encode *
      Assn.list pRailOffs (lcRunTxPathOffs x.rails_S) *
      Assn.list pSelAll x.selAll *
      Assn.free pBuf (lcRunSphereChordsCopySpace x.S)
  post := fun x args ret =>
    ⨆ (pCyl : ℕ) (pRailsS : ℕ) (pRailOffs : ℕ) (pSelAll : ℕ) (pBuf : ℕ),
      ⌜args = [pCyl, pRailsS, pRailOffs, pSelAll, x.s, x.K, x.r, x.g, x.n, x.S, pBuf] ∧ ret = 0⌝ *
      Assn.list pCyl (encParts x.ls) *
      Assn.list pRailsS (Transaction.mk x.rails_S).encode *
      Assn.list pRailOffs (lcRunTxPathOffs x.rails_S) *
      Assn.list pSelAll x.selAll *
      lcRunSphereChordsCopyOut x pBuf

end

/-! ## 2. Pure Split Helpers & Proof of `lcRunSphereChordsCopy_meets` -/

private lemma lcRun_free_slots_step (base S k n : ℕ) (hk : k < n) :
    Assn.free (base + k * S) ((n - k) * S) =
      Assn.free (base + k * S) S * Assn.free (base + (k + 1) * S) ((n - (k + 1)) * S) := by
  have hpeel : ∀ q a b, Assn.free q (a + b) = Assn.free q a * Assn.free (q + a) b := fun q a b => by
    unfold Assn.free; rw [List.replicate_add, Assn.list_append, List.length_replicate]
  have h1 : (n - k) * S = S + (n - (k + 1)) * S := by
    have : n - k = 1 + (n - (k + 1)) := by wr_omega
    rw [this, Nat.add_mul, Nat.one_mul]
  rw [h1, hpeel, show base + k * S + S = base + (k + 1) * S by
    rw [Nat.add_mul, Nat.one_mul]; wr_omega]

private lemma lcRun_tx_split_path (p : ℕ) (Ps : List Path) {k : ℕ} (hk : k < Ps.length) :
    let off := 1 + ((Ps.take k).flatMap Path.encode).length
    let P := Ps.getD k ⟨[], []⟩
    Assn.list p (Transaction.mk Ps).encode =
      Assn.list p (Ps.length :: (Ps.take k).flatMap Path.encode) *
      (p + off ↦ P.verts.length) *
      Assn.list (p + off + 1) P.verts *
      (p + off + 1 + P.verts.length ↦ P.edges.length) *
      Assn.list (p + off + 2 + P.verts.length) P.edges *
      Assn.list (p + off + 2 + P.verts.length + P.edges.length)
        ((Ps.drop (k + 1)).flatMap Path.encode) := by
  intro off P
  have hP : P = Ps[k]'hk := by
    dsimp only [P]; rw [List.getD_eq_getElem _ _ hk]
  have hPs : Ps = Ps.take k ++ Ps[k]'hk :: Ps.drop (k + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have hflat : Ps.flatMap Path.encode =
      (Ps.take k).flatMap Path.encode ++ P.encode ++ (Ps.drop (k + 1)).flatMap Path.encode := by
    conv_lhs => rw [hPs]
    rw [List.flatMap_append, List.flatMap_cons, ← hP, List.append_assoc]
  have henc : (Transaction.mk Ps).encode =
      (Ps.length :: (Ps.take k).flatMap Path.encode) ++
      (P.verts.length :: P.verts) ++
      (P.edges.length :: P.edges) ++
      (Ps.drop (k + 1)).flatMap Path.encode := by
    unfold Transaction.encode
    rw [hflat, Path.encode]
    simp [encList, List.append_assoc]
  rw [henc, Assn.list_append, Assn.list_append, Assn.list_append]
  simp only [List.length_append, List.length_cons, Assn.list_cons]
  have h1 : ((Ps.take k).flatMap Path.encode).length + 1 = off := by dsimp only [off]; wr_omega
  rw [h1]
  simp only [show p + (off + (P.verts.length + 1)) = p + off + 1 + P.verts.length by wr_omega,
    show p + off + 1 + P.verts.length + 1 = p + off + 2 + P.verts.length by wr_omega,
    show p + (off + (P.verts.length + 1) + (P.edges.length + 1)) =
      p + off + 2 + P.verts.length + P.edges.length by wr_omega, mul_assoc]

private lemma lcRun_tx_path_off_le (Ps : List Path) {k : ℕ} (hk : k < Ps.length) :
    let off := 1 + ((Ps.take k).flatMap Path.encode).length
    let P := Ps.getD k ⟨[], []⟩
    off + 2 + P.verts.length + P.edges.length ≤ (Transaction.mk Ps).encode.length := by
  intro off P
  have hP : P = Ps[k]'hk := by dsimp only [P]; rw [List.getD_eq_getElem _ _ hk]
  have hPs : Ps = Ps.take k ++ Ps[k]'hk :: Ps.drop (k + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have hflat : Ps.flatMap Path.encode =
      (Ps.take k).flatMap Path.encode ++ P.encode ++ (Ps.drop (k + 1)).flatMap Path.encode := by
    conv_lhs => rw [hPs]
    rw [List.flatMap_append, List.flatMap_cons, ← hP, List.append_assoc]
  have henc : (Transaction.mk Ps).encode =
      (Ps.length :: (Ps.take k).flatMap Path.encode) ++
      P.encode ++ (Ps.drop (k + 1)).flatMap Path.encode := by
    unfold Transaction.encode
    rw [hflat]; simp [List.append_assoc]
  rw [henc]
  simp only [List.length_append, List.length_cons, Path.encode, encList, off]
  wr_omega

private lemma lcRun_txPathOffs_getElem (Ps : List Path) {k : ℕ} (hk : k < Ps.length) :
    (lcRunTxPathOffs Ps)[k]'(by simp [lcRunTxPathOffs, hk]) =
      1 + ((Ps.take k).flatMap Path.encode).length := by
  simp [lcRunTxPathOffs]

private lemma lcRun_free24_split (p S : ℕ) :
    Assn.free p (lcRunSphereChordsCopySpace S) =
      Assn.free p 24 * Assn.free (p + 24) (14 * S) := by
  unfold lcRunSphereChordsCopySpace Assn.free
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

private lemma lcRun_free14_split (p S : ℕ) :
    Assn.free p (14 * S) = Assn.free p (10 * S) * Assn.free (p + 10 * S) (4 * S) := by
  have h : 14 * S = 10 * S + 4 * S := by wr_omega
  rw [h]; unfold Assn.free
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

private lemma lcRun_free_rail2_step (base S t : ℕ) (ht : t < 2) :
    Assn.free (base + (10 + 2 * t) * S) ((4 - 2 * t) * S) =
      Assn.free (base + (10 + 2 * t) * S) S *
      Assn.free (base + (11 + 2 * t) * S) S *
      Assn.free (base + (10 + 2 * (t + 1)) * S) ((4 - 2 * (t + 1)) * S) := by
  have hpeel : ∀ q a b, Assn.free q (a + b) = Assn.free q a * Assn.free (q + a) b := fun q a b => by
    unfold Assn.free; rw [List.replicate_add, Assn.list_append, List.length_replicate]
  have h1 : (4 - 2 * t) * S = S + (S + (4 - 2 * (t + 1)) * S) := by
    have : t = 0 ∨ t = 1 := by wr_omega
    rcases this with rfl | rfl <;> simp <;> wr_omega
  rw [h1, hpeel, hpeel]
  have ha1 : base + (10 + 2 * t) * S + S = base + (11 + 2 * t) * S := by
    have : t = 0 ∨ t = 1 := by wr_omega
    rcases this with rfl | rfl <;> wr_omega
  have ha2 : base + (11 + 2 * t) * S + S = base + (10 + 2 * (t + 1)) * S := by
    have : t = 0 ∨ t = 1 := by wr_omega
    rcases this with rfl | rfl <;> wr_omega
  rw [ha1, ha2, mul_assoc]

set_option maxHeartbeats 800000 in
public theorem lcRunSphereChordsCopy_meets {w : ℕ} {p : Program} {fn copyP : ℕ}
    (hp : p.procs[fn]? = some (lcRunSphereChordsCopy copyP))
    (hCopy : Meets w p copyP ((bandCopySpec w).withCost fun x _ => 40 * x.1.length + 20)) :
    Meets w p fn ((lcRunSphereChordsCopySpec w).withCost fun x _ => lcRunSphereChordsCopyCost x.S) := by
  sep_enter x with hn10 hSelL hRlL hParts hAv hAe hBv hBe hpCyl hpRlS hpRlO hpSel hpBuf h8n hw10
  dsimp only [lcRunSphereChordsCopyCost]
  dsimp only [lcRunSphereChordsCopySpace] at hpBuf
  wr_set exV := 3 * x.n + 2
  wr_set rExV := x.g + 1 + exV
  wr_set aSV := 2 + exV
  wr_set bSV := 8 * x.n - 3 - exV
  wr_set jAV := x.selAll.getD aSV 0
  wr_set jBV := x.selAll.getD bSV 0
  wr_set idxs := lcRunChordsPartIdxs x
  have hIdxsL : idxs.length = 10 := rfl
  have haS_lt : aSV < x.selAll.length := by wr_omega
  have hbS_lt : bSV < x.selAll.length := by wr_omega
  have hjA_eq : x.selAll[aSV]'haS_lt = jAV := by dsimp only [jAV]; rw [List.getD_eq_getElem _ _ haS_lt]
  have hjB_eq : x.selAll[bSV]'hbS_lt = jBV := by dsimp only [jBV]; rw [List.getD_eq_getElem _ _ hbS_lt]
  have hEncLen := encParts_length x.ls
  have hls_len_lt : x.ls.length < (encParts x.ls).length := by wr_omega
  -- Every part index in `idxs` is `< x.ls.length`, hence `< 2 ^ w`
  have hp_lt : ∀ t (ht : t < 10), idxs[t]'(by wr_omega) < x.ls.length ∧
      (x.ls.getD (idxs[t]'(by wr_omega)) []).length ≤ x.S := fun t ht =>
    hParts (idxs[t]'(by wr_omega)) (List.getElem_mem _)
  have hp0 : 9 + rExV < x.ls.length := by simpa [idxs, lcRunChordsPartIdxs, rExV, exV] using (hp_lt 0 (by wr_omega)).1
  have hp1 : 9 + x.s + rExV < x.ls.length := by simpa [idxs, lcRunChordsPartIdxs, rExV, exV] using (hp_lt 1 (by wr_omega)).1
  have hp2 : 9 + 2 * x.s + jAV < x.ls.length := by simpa [idxs, lcRunChordsPartIdxs, jAV, aSV, exV] using (hp_lt 2 (by wr_omega)).1
  have hp3 : 9 + 2 * x.s + x.K + jAV < x.ls.length := by simpa [idxs, lcRunChordsPartIdxs, jAV, aSV, exV] using (hp_lt 3 (by wr_omega)).1
  have hp4 : 9 + 2 * x.s + x.r + jAV < x.ls.length := by simpa [idxs, lcRunChordsPartIdxs, jAV, aSV, exV] using (hp_lt 4 (by wr_omega)).1
  have hp5 : 9 + 2 * x.s + x.K + x.r + jAV < x.ls.length := by simpa [idxs, lcRunChordsPartIdxs, jAV, aSV, exV] using (hp_lt 5 (by wr_omega)).1
  have hp6 : 9 + 2 * x.s + jBV < x.ls.length := by simpa [idxs, lcRunChordsPartIdxs, jBV, bSV, exV] using (hp_lt 6 (by wr_omega)).1
  have hp7 : 9 + 2 * x.s + x.K + jBV < x.ls.length := by simpa [idxs, lcRunChordsPartIdxs, jBV, bSV, exV] using (hp_lt 7 (by wr_omega)).1
  have hp8 : 9 + 2 * x.s + x.r + jBV < x.ls.length := by simpa [idxs, lcRunChordsPartIdxs, jBV, bSV, exV] using (hp_lt 8 (by wr_omega)).1
  have hp9 : 9 + 2 * x.s + x.K + x.r + jBV < x.ls.length := by simpa [idxs, lcRunChordsPartIdxs, jBV, bSV, exV] using (hp_lt 9 (by wr_omega)).1
  -- Split pBuf into 24-word metadata + 10*S cyl slots + 4*S path slots
  sep_apply lcRun_free24_split pBuf x.S
  sep_apply lcRun_free14_split (pBuf + 24) x.S
  -- Write the 10 part indices into pBuf[0..9]
  sep_step; subst ex
  sep_step; subst rEx
  sep_step; subst aS
  sep_step; subst bS
  sep_step; rw [hjA_eq] at hjA; subst jA
  sep_step; rw [hjB_eq] at hjB; subst jB
  sep_step; subst baseR
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  -- Simplify the 24-word header list to `idxs ++ List.replicate 14 0`
  have hMeta0 :
      ((((((((((List.replicate 24 0).set 0 (9 + rExV)).set 1 (9 + x.s + rExV)).set 2 (9 + 2 * x.s + jAV)).set
        3 (9 + 2 * x.s + x.K + jAV)).set 4 (9 + 2 * x.s + x.r + jAV)).set
        5 (9 + 2 * x.s + x.K + x.r + jAV)).set 6 (9 + 2 * x.s + jBV)).set
        7 (9 + 2 * x.s + x.K + jBV)).set 8 (9 + 2 * x.s + x.r + jBV)).set
        9 (9 + 2 * x.s + x.K + x.r + jBV) =
      idxs ++ List.replicate 14 0 := rfl
  sep_apply (show Assn.list pBuf _ = Assn.list pBuf (idxs ++ List.replicate 14 0) by rw [hMeta0])
  -- Loop 1: copy the 10 cylinder parts
  let lensPref (t : ℕ) : List ℕ :=
    idxs ++ ((idxs.take t).map fun q => (x.ls.getD q []).length) ++ List.replicate (14 - t) 0
  sep_apply (show Assn.list pBuf (idxs ++ List.replicate 14 0) = Assn.list pBuf (lensPref 0) by
    simp [lensPref])
  sep_apply (show Assn.free (pBuf + 24) (10 * x.S) =
      lcRunCopyCylSlots x.ls idxs (pBuf + 24) x.S 0 *
      Assn.free (pBuf + 24 + 0 * x.S) ((10 - 0) * x.S) by
    simp only [lcRunCopyCylSlots, Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
    exact (one_mul _).symm)
  sep_for (fun t (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pCyl, pRailsS, pRailOffs, pSelAll, x.s, x.K, x.r, x.g, x.n, x.S, pBuf,
      exV, rExV, aSV, bSV, jAV, jBV, 9 + 2 * x.s, t, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2,
      0, 0, 0, 0, 0],
     t ≤ 10, (10 - t) * (40 * x.S + 90) + (2 * (80 * x.S + 145) + 120),
     [Assn.list pCyl (encParts x.ls),
      Assn.list pBuf (lensPref t),
      lcRunCopyCylSlots x.ls idxs (pBuf + 24) x.S t,
      Assn.free (pBuf + 24 + t * x.S) ((10 - t) * x.S),
      Assn.list pRailsS (Transaction.mk x.rails_S).encode,
      Assn.list pRailOffs (lcRunTxPathOffs x.rails_S),
      Assn.list pSelAll x.selAll,
      Assn.free (pBuf + 24 + 10 * x.S) (4 * x.S)]⟩) with ⟨pIdx0, off0, nxt0, len0, u0⟩
  · have ht : t < 10 := by wr_omega
    have hMetaL : (lensPref t).length = 24 := by
      simp [lensPref, hIdxsL]; wr_omega
    have hgIdx : (lensPref t)[t]'(by wr_omega) = idxs[t]'(by wr_omega) := by
      dsimp only [lensPref]
      rw [List.getElem_append_left (by simp [hIdxsL]; wr_omega),
          List.getElem_append_left (by wr_omega)]
    have hPinfo := hp_lt t ht
    wr_set pIdxV := idxs[t]'(by wr_omega)
    have hP_lt_ls : pIdxV < x.ls.length := hPinfo.1
    have hP_le_S : (x.ls.getD pIdxV []).length ≤ x.S := hPinfo.2
    have hOffEq : (encParts x.ls)[pIdxV + 1]'(by wr_omega) = partStart x.ls pIdxV := by
      rw [← List.getD_eq_getElem _ 0]
      exact encParts_getD_start x.ls (Nat.le_of_lt hP_lt_ls)
    have hNxtEq : (encParts x.ls)[pIdxV + 2]'(by wr_omega) = partStart x.ls (pIdxV + 1) := by
      rw [← List.getD_eq_getElem _ 0]
      exact encParts_getD_start x.ls (Nat.succ_le_of_lt hP_lt_ls)
    have hSub : partStart x.ls (pIdxV + 1) - partStart x.ls pIdxV = (x.ls.getD pIdxV []).length := by
      rw [partStart_succ x.ls hP_lt_ls]; wr_omega
    have hPartAdd : partStart x.ls pIdxV + (x.ls.getD pIdxV []).length ≤ (encParts x.ls).length :=
      partStart_add_le x.ls hP_lt_ls
    sep_step; rw [hgIdx] at hpIdx; subst pIdx
    sep_step; rw [hOffEq] at hoff; subst off
    sep_step; rw [hNxtEq] at hnxt; subst nxt
    sep_step; rw [hSub] at hlen; subst len
    sep_step
    have hSetMeta : (lensPref t).set (t + 10) (x.ls.getD pIdxV []).length = lensPref (t + 1) := by
      refine List.ext_getElem (by simp [lensPref, hIdxsL]; wr_omega) fun q hq _ => ?_
      have hq24 : q < 24 := by simp [lensPref, hIdxsL] at hq; wr_omega
      by_cases hqt : q = t + 10
      · subst hqt
        rw [List.getElem_set_self]
        dsimp only [lensPref]
        rw [List.getElem_append_left (by simp [hIdxsL]; wr_omega),
            List.getElem_append_right (by simp [hIdxsL])]
        simp [hIdxsL, pIdxV]
      · rw [List.getElem_set_ne (Ne.symm hqt)]
        dsimp only [lensPref]
        by_cases hq10 : q < 10
        · rw [List.getElem_append_left (by simp [hIdxsL]; wr_omega),
              List.getElem_append_left (by wr_omega),
              List.getElem_append_left (by simp [hIdxsL]; wr_omega),
              List.getElem_append_left (by wr_omega)]
        · by_cases hq10t : q < 10 + t
          · rw [List.getElem_append_left (by simp [hIdxsL]; wr_omega),
                List.getElem_append_right (by simp [hIdxsL]; wr_omega),
                List.getElem_append_left (by simp [hIdxsL]; wr_omega),
                List.getElem_append_right (by simp [hIdxsL]; wr_omega)]
            simp [hIdxsL]
          · rw [List.getElem_append_right (by simp [hIdxsL]; wr_omega),
                List.getElem_append_right (by simp [hIdxsL]; wr_omega)]
            simp [hIdxsL]
    rw [hSetMeta]
    -- Peel slot `t` from `Assn.free (pBuf + 24 + t * S) ((10 - t) * S)`
    sep_apply lcRun_free_slots_step (pBuf + 24) x.S t 10 ht
    -- Split `encParts x.ls` at part `pIdxV`
    have hSplit := lcRun_encParts_split1 pCyl x.ls hP_lt_ls
    sep_apply hSplit
    have hSlotBound : pBuf + 24 + t * x.S + x.S < 2 ^ w := by
      have : (t + 1) * x.S ≤ 10 * x.S := Nat.mul_le_mul_right x.S (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have hCredStep : ((10 : ℤ) - (t : ℤ)) * (40 * (x.S : ℤ) + 90) =
        ((10 : ℤ) - ((t + 1 : ℕ) : ℤ)) * (40 * (x.S : ℤ) + 90) + (40 * (x.S : ℤ) + 90) := by
      push_cast; ring
    have hCredStepN : (10 - t) * (40 * x.S + 90) =
        (10 - (t + 1)) * (40 * x.S + 90) + (40 * x.S + 90) := by
      have : 10 - t = (10 - (t + 1)) + 1 := by wr_omega
      rw [this, Nat.add_mul, Nat.one_mul]
    sep_step from (x.ls.getD pIdxV [], ([] : List ℕ), x.S)
    -- Reassemble `encParts x.ls` and fold slot `t` before `nop := 0`
    sep_apply hSplit.symm
    have hSlotEq : lcRunCopyCylSlots x.ls idxs (pBuf + 24) x.S (t + 1) =
        lcRunCopyCylSlots x.ls idxs (pBuf + 24) x.S t *
        Assn.list (pBuf + 24 + t * x.S)
          (x.ls.getD pIdxV [] ++ List.replicate (x.S - (x.ls.getD pIdxV []).length) 0) := by
      dsimp only [lcRunCopyCylSlots]
      rw [List.getD_eq_getElem _ _ (show t < idxs.length by wr_omega)]
    sep_apply hSlotEq.symm
    sep_step
  -- After Loop 1: write aS, bS at pBuf[20..21] and run Loop 2 (2 iterations: railA and railB)
  have hL10 : lensPref 10 =
      idxs ++ (idxs.map fun q => (x.ls.getD q []).length) ++ [0, 0, 0, 0] := by
    simp [lensPref, hIdxsL]
  sep_apply (show Assn.list pBuf (lensPref 10) =
      Assn.list pBuf (idxs ++ (idxs.map fun q => (x.ls.getD q []).length) ++ [0, 0, 0, 0]) by
    rw [hL10])
  have hPref20L : (idxs ++ (idxs.map fun q => (x.ls.getD q []).length)).length = 20 := by
    simp [hIdxsL]
  sep_step
  sep_step
  have hSet2021 :
      ((idxs ++ (idxs.map fun q => (x.ls.getD q []).length) ++ [0, 0, 0, 0]).set 20 aSV).set 21 bSV =
      idxs ++ (idxs.map fun q => (x.ls.getD q []).length) ++ [aSV, bSV, 0, 0] := by
    have h1 := List.set_append_right (s := idxs ++ (idxs.map fun q => (x.ls.getD q []).length))
      (t := [0, 0, 0, 0]) (i := 20) (x := aSV) (by wr_omega)
    simp only [hPref20L, Nat.sub_self, List.set_cons_zero] at h1
    rw [h1]
    have h2 := List.set_append_right (s := idxs ++ (idxs.map fun q => (x.ls.getD q []).length))
      (t := [aSV, 0, 0, 0]) (i := 21) (x := bSV) (by wr_omega)
    simp only [hPref20L, show 21 - 20 = 1 from rfl, List.set_cons_succ, List.set_cons_zero] at h2
    exact h2
  rw [hSet2021]
  -- Drop empty tail of Loop 1 (`(10 - 10) * x.S = 0`)
  sep_apply (show Assn.free (pBuf + 24 + 10 * x.S) ((10 - 10) * x.S) = 1 by
    simp [Assn.free])
  -- Unroll Loop 2 via `sep_for` (t = 0, 1)
  let rKs : List ℕ := [aSV, bSV]
  let rMeta (t : ℕ) : List ℕ :=
    idxs ++ (idxs.map fun q => (x.ls.getD q []).length) ++ [aSV, bSV] ++
    (rKs.take t).map (fun k => (x.rails_S.getD k ⟨[], []⟩).verts.length) ++
    List.replicate (2 - t) 0
  let rDone (t : ℕ) : Assn :=
    match t with
    | 0 => 1
    | 1 =>
      let rA := x.rails_S.getD aSV ⟨[], []⟩
      Assn.list (pBuf + 24 + 10 * x.S) (rA.verts ++ List.replicate (x.S - rA.verts.length) 0) *
      Assn.list (pBuf + 24 + 11 * x.S) (rA.edges ++ List.replicate (x.S - rA.edges.length) 0)
    | _ =>
      let rA := x.rails_S.getD aSV ⟨[], []⟩
      let rB := x.rails_S.getD bSV ⟨[], []⟩
      Assn.list (pBuf + 24 + 10 * x.S) (rA.verts ++ List.replicate (x.S - rA.verts.length) 0) *
      Assn.list (pBuf + 24 + 11 * x.S) (rA.edges ++ List.replicate (x.S - rA.edges.length) 0) *
      Assn.list (pBuf + 24 + 12 * x.S) (rB.verts ++ List.replicate (x.S - rB.verts.length) 0) *
      Assn.list (pBuf + 24 + 13 * x.S) (rB.edges ++ List.replicate (x.S - rB.edges.length) 0)
  sep_apply (show Assn.list pBuf (idxs ++ (idxs.map fun q => (x.ls.getD q []).length) ++ [aSV, bSV, 0, 0]) =
      Assn.list pBuf (rMeta 0) by simp [rMeta, List.append_assoc])
  sep_for (fun t (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pCyl, pRailsS, pRailOffs, pSelAll, x.s, x.K, x.r, x.g, x.n, x.S, pBuf,
      exV, rExV, aSV, bSV, jAV, jBV, 9 + 2 * x.s, t, pIdx0, off0, nxt0, len0, st.2.2.2.2,
      0, st.1, st.2.1, st.2.2.1, st.2.2.2.1],
     t ≤ 2, (2 - t) * (80 * x.S + 145) + 10,
     [Assn.list pCyl (encParts x.ls),
      Assn.list pSelAll x.selAll,
      lcRunCopyCylSlots x.ls idxs (pBuf + 24) x.S 10,
      Assn.list pRailsS (Transaction.mk x.rails_S).encode,
      Assn.list pRailOffs (lcRunTxPathOffs x.rails_S),
      Assn.list pBuf (rMeta t),
      rDone t,
      Assn.free (pBuf + 24 + (10 + 2 * t) * x.S) ((4 - 2 * t) * x.S)]⟩) with ⟨k0, rOff0, nv0, ne0, u1⟩
  · have ht2 : t = 0 ∨ t = 1 := by wr_omega
    have hrMetaL : (rMeta t).length = 24 := by
      rcases ht2 with rfl | rfl <;> simp [rMeta, rKs, hIdxsL]
    have hOffsL : (lcRunTxPathOffs x.rails_S).length = x.rails_S.length := by
      simp [lcRunTxPathOffs]
    rcases ht2 with rfl | rfl
    · -- t = 0 (railA)
      wr_set P := x.rails_S.getD aSV ⟨[], []⟩
      have hka : aSV < x.rails_S.length := by wr_omega
      wr_set offA := 1 + ((x.rails_S.take aSV).flatMap Path.encode).length
      have hOffLe : offA + 2 + P.verts.length + P.edges.length ≤ (Transaction.mk x.rails_S).encode.length :=
        lcRun_tx_path_off_le x.rails_S hka
      have hOffLe' : offA + 2 + (x.rails_S.getD aSV ⟨[], []⟩).verts.length + P.edges.length ≤
          (Transaction.mk x.rails_S).encode.length := hOffLe
      have hOffEq : (lcRunTxPathOffs x.rails_S)[aSV]'(by simp [lcRunTxPathOffs, hka]) = offA :=
        lcRun_txPathOffs_getElem x.rails_S hka
      have hgk : (rMeta 0)[20]'(by wr_omega) = aSV := by
        dsimp only [rMeta]
        rw [List.getElem_append_left (by simp [hIdxsL]),
            List.getElem_append_left (by simp [hIdxsL]),
            List.getElem_append_right (by simp [hIdxsL])]
        simp [hIdxsL]
      sep_step; rw [hgk] at hk; subst k
      sep_step; rw [hOffEq] at hrOff; subst rOff
      have hSplitTx := lcRun_tx_split_path pRailsS x.rails_S hka
      sep_apply hSplitTx
      sep_step; subst nv
      sep_step; subst ne
      sep_step
      have hSet22 : (rMeta 0).set 22 P.verts.length = rMeta 1 := by
        dsimp only [rMeta, rKs]
        have h1 := List.set_append_right
          (s := idxs ++ (idxs.map fun q => (x.ls.getD q []).length) ++ [aSV, bSV])
          (t := [0, 0]) (i := 22) (x := P.verts.length) (by simp [hIdxsL])
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
          hIdxsL, show 10 + 10 + 2 = 22 from rfl, Nat.sub_self, List.set_cons_zero] at h1
        simpa [List.append_assoc, P] using h1
      rw [hSet22]
      sep_apply lcRun_free_rail2_step (pBuf + 24) x.S 0 (by wr_omega)
      sep_apply (show Assn.list (pRailsS + offA + 1) P.verts =
          Assn.list (pRailsS + offA + 1) (P.verts ++ []) by simp)
      sep_step from (P.verts, ([] : List ℕ), x.S)
      sep_apply (show Assn.list (pRailsS + offA + 1) (P.verts ++ []) =
          Assn.list (pRailsS + offA + 1) P.verts by simp)
      sep_apply (show Assn.list (pRailsS + offA + 2 + P.verts.length) P.edges =
          Assn.list (pRailsS + offA + 2 + P.verts.length) (P.edges ++ []) by simp)
      sep_step from (P.edges, ([] : List ℕ), x.S)
      sep_apply (show Assn.list (pRailsS + offA + 2 + P.verts.length) (P.edges ++ []) =
          Assn.list (pRailsS + offA + 2 + P.verts.length) P.edges by simp)
      sep_apply hSplitTx.symm
      sep_step
      dsimp only [rDone, P]
      dsimp only [P] at hAv hAe
      simp only [Nat.mul_zero, Nat.add_zero, mul_assoc]
      sep_entail
    · -- t = 1 (railB)
      wr_set P := x.rails_S.getD bSV ⟨[], []⟩
      have hkb : bSV < x.rails_S.length := by wr_omega
      wr_set offB := 1 + ((x.rails_S.take bSV).flatMap Path.encode).length
      have hOffLe : offB + 2 + P.verts.length + P.edges.length ≤ (Transaction.mk x.rails_S).encode.length :=
        lcRun_tx_path_off_le x.rails_S hkb
      have hOffLe' : offB + 2 + (x.rails_S.getD bSV ⟨[], []⟩).verts.length + P.edges.length ≤
          (Transaction.mk x.rails_S).encode.length := hOffLe
      have hOffEq : (lcRunTxPathOffs x.rails_S)[bSV]'(by simp [lcRunTxPathOffs, hkb]) = offB :=
        lcRun_txPathOffs_getElem x.rails_S hkb
      have hgk : (rMeta 1)[21]'(by wr_omega) = bSV := by
        dsimp only [rMeta, rKs]
        rw [List.getElem_append_left (by simp [hIdxsL]),
            List.getElem_append_left (by simp [hIdxsL]),
            List.getElem_append_right (by simp [hIdxsL])]
        simp [hIdxsL]
      sep_step; rw [hgk] at hk; subst k
      sep_step; rw [hOffEq] at hrOff; subst rOff
      have hSplitTx := lcRun_tx_split_path pRailsS x.rails_S hkb
      sep_apply hSplitTx
      sep_step; subst nv
      sep_step; subst ne
      sep_step
      have hSet23 : (rMeta 1).set 23 P.verts.length = rMeta 2 := by
        dsimp only [rMeta, rKs]
        have h1 := List.set_append_right
          (s := idxs ++ (idxs.map fun q => (x.ls.getD q []).length) ++ [aSV, bSV] ++
            [(x.rails_S.getD aSV ⟨[], []⟩).verts.length])
          (t := [0]) (i := 23) (x := P.verts.length) (by simp [hIdxsL])
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
          hIdxsL, show 10 + 10 + 2 + 1 = 23 from rfl, Nat.sub_self, List.set_cons_zero] at h1
        simpa [List.append_assoc, P] using h1
      rw [hSet23]
      sep_apply lcRun_free_rail2_step (pBuf + 24) x.S 1 (by wr_omega)
      sep_apply (show Assn.list (pRailsS + offB + 1) P.verts =
          Assn.list (pRailsS + offB + 1) (P.verts ++ []) by simp)
      sep_step from (P.verts, ([] : List ℕ), x.S)
      sep_apply (show Assn.list (pRailsS + offB + 1) (P.verts ++ []) =
          Assn.list (pRailsS + offB + 1) P.verts by simp)
      sep_apply (show Assn.list (pRailsS + offB + 2 + P.verts.length) P.edges =
          Assn.list (pRailsS + offB + 2 + P.verts.length) (P.edges ++ []) by simp)
      sep_step from (P.edges, ([] : List ℕ), x.S)
      sep_apply (show Assn.list (pRailsS + offB + 2 + P.verts.length) (P.edges ++ []) =
          Assn.list (pRailsS + offB + 2 + P.verts.length) P.edges by simp)
      sep_apply hSplitTx.symm
      sep_step
      dsimp only [rDone, P]
      dsimp only [P] at hBv hBe
      simp only [show 10 + 2 = 12 from rfl, show 11 + 2 = 13 from rfl, mul_assoc]
      sep_entail
  -- Finish and return 0
  · sep_step
    have hMetaFinal : rMeta 2 = lcRunChordsCopyMeta x := by
      simp [rMeta, rKs, lcRunChordsCopyMeta, List.append_assoc, idxs, aSV, bSV, exV]
    unfold lcRunSphereChordsCopyOut
    dsimp only [rDone, aSV, bSV, exV]
    rw [hMetaFinal]
    simp only [mul_assoc]
    sep_entail
  · dsimp only [rDone]
    simp only [one_mul]
    sep_entail

end MinorDecomp

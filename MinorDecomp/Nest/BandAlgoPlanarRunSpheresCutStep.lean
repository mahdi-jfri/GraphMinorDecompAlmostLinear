/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresCyl
public import MinorDecomp.Nest.BandAlgoLayersOutProcs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Cut and the Join of One Gap Radial Path (`lpRunSpheresCutStep`)

For a gap radial path `k` of opening `o`, stage (e) writes the first place `cut` where the radial
path meets the terminals of the opening (`bandCutDet`) and the last place `join` before it where the
radial path meets both the top cycle of the opening and a node of the opening sphere
(`bandJoinDet`).

The radial path is read where it lies in the input. The number of the radial path is word `k` of
part `5 + o` of the input, and the vertices of radial path `g` are part `9 + 2 s + g` of the
cylinder (`lpRunCyl_rayV`). `lpRunSpheresCutStep` reads the two ends of that part, runs
`layerFindCut` and `layerFindJoin` on it, and stores the two numbers at place `k` of the tables of
cuts and joins.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Radial path `g` of a planar input, or the empty path if there is no such radial path. -/
def lpRunRay (I : Lemma107PlanarInput) (g : ℕ) : Path :=
  if h : g < I.K then I.P ⟨g, h⟩ else ⟨[], []⟩

/-- The data of one cut step: the input, the opening `o`, the place `k`, the three masks, and the
tables of cuts and joins before the step. -/
structure LpRunCutIn where
  I : Lemma107PlanarInput
  o : ℕ
  k : ℕ
  portsM : List ℕ
  dM : List ℕ
  nodeM : List ℕ
  cuts : List ℕ
  joins : List ℕ

namespace LpRunCutIn

variable (x : LpRunCutIn)

/-- The number of gap radial path `k` of opening `o`, as a word of the input. -/
noncomputable def gIdx : ℕ := (x.I.parts.getD (5 + x.o) []).getD x.k 0

/-- The gap radial path. -/
noncomputable def ray : Path := lpRunRay x.I x.gIdx

/-- The cut of the gap radial path. -/
noncomputable def cut : ℕ := bandCutDet x.ray x.portsM

/-- The join of the gap radial path. -/
noncomputable def join : ℕ := bandJoinDet x.ray x.cut x.dM x.nodeM

/-- The facts that one cut step needs. -/
structure Ok : Prop where
  ho : x.o < 2
  hk : x.k < (x.I.parts.getD (5 + x.o) []).length
  hg : x.gIdx < x.I.K
  hV : ∀ v ∈ x.ray.verts, v < x.portsM.length ∧ v < x.dM.length ∧ v < x.nodeM.length
  hcL : x.k < x.cuts.length
  hjL : x.k < x.joins.length

end LpRunCutIn

/-- Store the cut and the join of gap radial path `k` of opening `o`. -/
wram_def lpRunSpheresCutStep (cutP joinP : ℕ) (pIn, s, o, k, pPM, pDM, pNM, pCut, pJoin) {
  gs := mem[pIn + 6 + o]
  g := mem[pIn + gs + k]
  st := mem[pIn + 10 + (9 + 2 * s + g)]
  en := mem[pIn + 11 + (9 + 2 * s + g)]
  c := cutP(pIn + 9 + st, en - st, pPM)
  jn := joinP(pIn + 9 + st, c, pDM, pNM)
  mem[pCut + k] := c
  mem[pJoin + k] := jn
  return 0
}

/-- Spec of `lpRunSpheresCutStep`. -/
noncomputable def lpRunSpheresCutStepSpec (w : ℕ) : Spec LpRunCutIn where
  pre := fun x args =>
    ⨆ (pIn : ℕ) (pPM : ℕ) (pDM : ℕ) (pNM : ℕ) (pCut : ℕ) (pJoin : ℕ),
      ⌜args = [pIn, x.I.s, x.o, x.k, pPM, pDM, pNM, pCut, pJoin] ∧ x.Ok ∧
        pIn + x.I.enc.length < 2 ^ w ∧ pPM + x.portsM.length < 2 ^ w ∧
        pDM + x.dM.length < 2 ^ w ∧ pNM + x.nodeM.length < 2 ^ w ∧
        pCut + x.cuts.length < 2 ^ w ∧ pJoin + x.joins.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pIn x.I.enc * Assn.list pPM x.portsM * Assn.list pDM x.dM *
      Assn.list pNM x.nodeM * Assn.list pCut x.cuts * Assn.list pJoin x.joins
  post := fun x args ret =>
    ⨆ (pIn : ℕ) (pPM : ℕ) (pDM : ℕ) (pNM : ℕ) (pCut : ℕ) (pJoin : ℕ),
      ⌜args = [pIn, x.I.s, x.o, x.k, pPM, pDM, pNM, pCut, pJoin] ∧ ret = 0⌝ *
      Assn.list pIn x.I.enc * Assn.list pPM x.portsM * Assn.list pDM x.dM *
      Assn.list pNM x.nodeM * Assn.list pCut (x.cuts.set x.k x.cut) *
      Assn.list pJoin (x.joins.set x.k x.join)

/-- Time of `lpRunSpheresCutStep`. -/
def lpRunSpheresCutStepCost (L : ℕ) : ℕ := 160 * L + 250

end

/-- The parts of the cylinder of a planar input. -/
public theorem lpRunCyl_cylParts_length (I : Lemma107PlanarInput) :
    (lpRunCylParts I).length = 9 + 3 * I.s + 2 * I.K + I.R.cells.length := by
  unfold lpRunCylParts cylParts
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn]
  wr_omega

/-- Part `9 + 2 s + k` of the cylinder is the list of vertices of radial path `k`. -/
public theorem lpRunCyl_rayV (I : Lemma107PlanarInput) {k : ℕ} (hk : k < I.K) :
    (lpRunCylParts I).getD (9 + 2 * I.s + k) [] = (I.P ⟨k, hk⟩).verts := by
  unfold lpRunCylParts cylParts
  wr_set hdr : List (List ℕ) :=
    [[I.s, I.K, I.R.cells.length], I.S.graph.encode, I.S.sites, I.R.encode,
     I.T.map.encode, [I.T.outerFlag.1, I.T.centerFlag.1],
     List.ofFn (fun i => (I.T.shrunkFace (fun _ => false) i).1),
     List.ofFn (fun i => (I.T.shrunkFace (fun _ => true) i).1),
     List.ofFn (fun i => (I.arcChoice i).toNat)]
  have hhdr : hdr.length = 9 := rfl
  have hlen : 9 + 2 * I.s + k <
      (hdr ++ List.ofFn (fun i => (I.C i).verts) ++ List.ofFn (fun i => (I.C i).edges) ++
        List.ofFn (fun k => (I.P k).verts) ++ List.ofFn (fun k => (I.P k).edges) ++
        List.ofFn (fun i => I.T.innerMask I.arcChoice
          (I.T.fullTrace I.hR (I.hN.grounded i) (I.hN.avoids_center i))) ++
        List.ofFn I.T.chordWords).length := by
    simp [hhdr]; wr_omega
  rw [List.getD_eq_getElem _ _ hlen]
  simp only [List.append_assoc]
  rw [List.getElem_append_right (by wr_omega),
    List.getElem_append_right (by simp [hhdr]; wr_omega),
    List.getElem_append_right (by simp [hhdr]; wr_omega),
    List.getElem_append_left (by simp [hhdr]; wr_omega)]
  simp only [List.getElem_ofFn]
  congr 2; exact Fin.ext (by simp [hhdr]; wr_omega)

/-- A list cut into the words before a slice, the slice, and the words after it. -/
public theorem lpRunCut_split (p : ℕ) (L : List ℕ) (a : ℕ) (P : List ℕ)
    (h : (L.drop a).take P.length = P) (hle : a + P.length ≤ L.length) :
    Assn.list p L = Assn.list p (L.take a) * Assn.list (p + a) P *
      Assn.list (p + a + P.length) (L.drop (a + P.length)) := by
  have hE : L = L.take a ++ P ++ L.drop (a + P.length) := by
    conv_lhs => rw [← List.take_append_drop a L]
    rw [List.append_assoc]
    congr 1
    conv_lhs => rw [← List.take_append_drop P.length (L.drop a)]
    rw [h, List.drop_drop]
  conv_lhs => rw [hE]
  rw [Assn.list_append, Assn.list_append, List.length_append,
    List.length_take_of_le (by wr_omega), Nat.add_assoc]

/-- The cut lies on the radial path or just after it. -/
public theorem lpRunCut_cut_le (P : Path) (mask : List ℕ) :
    bandCutDet P mask ≤ P.verts.length := by
  unfold bandCutDet
  cases h : (List.range P.verts.length).find? fun j => mask.getD (P.verts.getD j 0) 0 == 1 with
  | none => simp
  | some j =>
    have := List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp only [Option.getD_some]
    wr_omega

set_option maxHeartbeats 1000000 in
public theorem lpRunSpheresCutStep_meets {w : ℕ} {p : Program} {fn cutP joinP : ℕ}
    (hp : p.procs[fn]? = some (lpRunSpheresCutStep cutP joinP))
    (hcu : Meets w p cutP ((layerFindCutSpec w).withCost fun x _ => 80 * x.1.verts.length + 50))
    (hjo : Meets w p joinP ((layerFindJoinSpec w).withCost fun x _ => 80 * x.2.1 + 50)) :
    Meets w p fn ((lpRunSpheresCutStepSpec w).withCost fun x _ =>
      lpRunSpheresCutStepCost x.ray.verts.length) := by
  sep_enter x with hok hpI hpP hpD hpN hpC hpJ hw
  obtain ⟨ho, hk, hg, hV, hcL, hjL⟩ := hok
  dsimp only [lpRunSpheresCutStepCost]
  have hpl := lpRunCyl_parts_length x.I
  have hcpl := lpRunCyl_cylParts_length x.I
  have hidx : 9 + 2 * x.I.s + x.gIdx < (lpRunCylParts x.I).length := by wr_omega
  have hray : (lpRunCylParts x.I).getD (9 + 2 * x.I.s + x.gIdx) [] = x.ray.verts := by
    rw [lpRunCyl_rayV x.I hg]; simp [LpRunCutIn.ray, lpRunRay, hg]
  have hle := partStart_add_le (lpRunCylParts x.I) hidx
  have hsucc := partStart_succ (lpRunCylParts x.I) hidx
  have hstart := encParts_getD_start (lpRunCylParts x.I) (i := 9 + 2 * x.I.s + x.gIdx) (by wr_omega)
  have hend := encParts_getD_start (lpRunCylParts x.I) (i := 9 + 2 * x.I.s + x.gIdx + 1)
    (by wr_omega)
  have hEL : (encParts (lpRunCylParts x.I)).length + 9 ≤ x.I.enc.length := by
    have h := partStart_add_le x.I.parts (i := 0) (by wr_omega)
    rw [lpRunCyl_start, lpRunCyl_parts_zero] at h
    change 9 + _ ≤ (encParts x.I.parts).length at h
    change _ ≤ (encParts x.I.parts).length
    wr_omega
  have hlenE := encParts_length (lpRunCylParts x.I)
  have hw1 : 9 + (9 + 2 * x.I.s + x.gIdx + 1 + 1) < x.I.enc.length := by wr_omega
  have hgs := encParts_getD_start x.I.parts (i := 5 + x.o) (by wr_omega)
  have hgle := partStart_add_le x.I.parts (i := 5 + x.o) (by wr_omega)
  have hgw := encParts_getD_part x.I.parts (i := 5 + x.o) (j := x.k) (by wr_omega) hk
  have hcut := lpRunCut_cut_le x.ray x.portsM
  have hgk : partStart x.I.parts (5 + x.o) + x.k < x.I.enc.length := by
    show _ < (encParts x.I.parts).length
    wr_omega
  sep_step
  have hgs' : gs = partStart x.I.parts (5 + x.o) := by
    rw [hgs_1, ← List.getD_eq_getElem _ 0, show x.o + 6 = 5 + x.o + 1 by wr_omega]; exact hgs
  subst hgs'
  sep_step
  have hg' : g = x.gIdx := by
    rw [hg_1, ← List.getD_eq_getElem _ 0]; exact hgw
  subst hg'
  sep_step
  have hst' : st = partStart (lpRunCylParts x.I) (9 + 2 * x.I.s + x.gIdx) := by
    rw [hst, ← List.getD_eq_getElem _ 0]
    convert (lpRunCyl_getD x.I (a := 9 + 2 * x.I.s + x.gIdx + 1) (by wr_omega)).trans hstart
      using 2
    wr_omega
  subst hst'
  sep_step
  have hen' : en = partStart (lpRunCylParts x.I) (9 + 2 * x.I.s + x.gIdx + 1) := by
    rw [hen, ← List.getD_eq_getElem _ 0]
    convert (lpRunCyl_getD x.I (a := 9 + 2 * x.I.s + x.gIdx + 1 + 1) (by wr_omega)).trans hend
      using 2
    wr_omega
  subst hen'
  have hsl := lpRunCyl_slice x.I hidx
  rw [hray] at hsl hsucc hle
  sep_apply (lpRunCut_split pIn x.I.enc (9 + partStart (lpRunCylParts x.I)
    (9 + 2 * x.I.s + x.gIdx)) x.ray.verts hsl (by wr_omega))
  sep_step from (x.ray, x.portsM)
  sep_step from (x.ray, x.cut, x.dM, x.nodeM)
  sep_step
  sep_step
  sep_apply (lpRunCut_split pIn x.I.enc (9 + partStart (lpRunCylParts x.I)
    (9 + 2 * x.I.s + x.gIdx)) x.ray.verts hsl (by wr_omega)).symm
  sep_run

end MinorDecomp

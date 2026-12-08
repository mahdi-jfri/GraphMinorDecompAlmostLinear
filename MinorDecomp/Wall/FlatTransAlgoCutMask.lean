module

public import MinorDecomp.Wall.FlatTransAlgoDegree
public import MinorDecomp.Wall.FlatTransAlgoMaskPrefix
public import MinorDecomp.Wall.GallaiJumps
public import MinorDecomp.Wram.ComponentsOff
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Marking the forest cut vertices

The Gallai pass used by GSW Lemma 7.1 returns the leaves and
degree-three vertices of its final forest as its cut. This file reads the
verified parent/child degree encoding and writes precisely that vertex
mask in one pass. Its meaning is proved from agreement with the forest.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep MinorDecomp.Wram

@[expose] public section

/-- A forest cut vertex is active and has degree one or three. -/
def flatCutVertexBit (n : ℕ) (parents kids active : List ℕ) (v : ℕ) : ℕ :=
  if active.getD v 0 ≠ 0 ∧
      (flatForestDegree n parents kids v = 1 ∨ flatForestDegree n parents kids v = 3)
    then 1 else 0

/-- Read one encoded forest degree and mark whether the vertex belongs to the cut. -/
wram_def flatPrepareCutVertex (degreeP : ℕ) (fp, kp, ap, mp, n, v) {
  degree := degreeP(fp, kp, n, v)
  av := mem[ap + v]
  if av {
    if degree == 1 { bit := 1 }
    else { if degree == 3 { bit := 1 } }
  }
  mem[mp + v] := bit
  return 0
}

/-- The one-vertex cut test changes exactly its own mask entry. -/
def flatPrepareCutVertexSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (parents, kids, active, mask, v) args =>
    ⨆ (fp : ℕ) (kp : ℕ) (ap : ℕ) (mp : ℕ),
    ⌜args = [fp, kp, ap, mp, active.length, v] ∧
      parents.length = active.length ∧ kids.length = active.length ∧ mask.length = active.length ∧
      v < active.length ∧ flatForestDegree active.length parents kids v < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list fp parents * Assn.list kp kids * Assn.list ap active * Assn.list mp mask
  post := fun (parents, kids, active, mask, v) args ret =>
    ⨆ (fp : ℕ) (kp : ℕ) (ap : ℕ) (mp : ℕ),
    ⌜args = [fp, kp, ap, mp, active.length, v] ∧ ret = 0⌝ *
    Assn.list fp parents * Assn.list kp kids * Assn.list ap active *
    Assn.list mp (mask.set v (flatCutVertexBit active.length parents kids active v))

/-- Reading and marking one cut vertex takes at most 100 steps. -/
theorem flatPrepareCutVertex_meets {w : ℕ} {p : Program} {f degreeP : ℕ}
    (hproc : p.procs[f]? = some (flatPrepareCutVertex degreeP))
    (hdegree : Meets w p degreeP ((flatReadForestDegreeSpec w).withCost fun _ _ => 30)) :
    Meets w p f ((flatPrepareCutVertexSpec w).withCost fun _ _ => 100) := by
  sep_enter ⟨parents, kids, active, mask, v⟩ with hp hk hm hv hfit hw
  have hpk : parents.length = kids.length := hp.trans hk.symm
  have hvk : v < kids.length := hk ▸ hv
  have hfit' : flatForestDegree kids.length parents kids v < 2 ^ w := by
    simpa only [hk] using hfit
  have hget := List.getD_eq_getElem active 0 hv
  sep_step from (parents, kids, v)
  subst degree
  sep_run
  all_goals
    simp only [flatCutVertexBit, hk, hget] at *
    split_ifs <;> first | rfl | wr_omega

/-- Scan all forest vertices and write the complete cut mask. -/
wram_def flatPrepareCutMask (oneP : ℕ) (fp, kp, ap, mp, n) {
  for v in 0 .. n {
    unused := oneP(fp, kp, ap, mp, n, v)
    unused := 0
  }
  return 0
}

/-- The full scan writes the cut bit at every vertex and preserves its input arrays. -/
def flatPrepareCutMaskSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (parents, kids, active, mask) args => ⨆ (fp : ℕ) (kp : ℕ) (ap : ℕ) (mp : ℕ),
    ⌜args = [fp, kp, ap, mp, active.length] ∧
      parents.length = active.length ∧ kids.length = active.length ∧ mask.length = active.length ∧
      (∀ v < active.length, flatForestDegree active.length parents kids v < 2 ^ w) ∧ 3 < 2 ^ w⌝ *
    Assn.list fp parents * Assn.list kp kids * Assn.list ap active * Assn.list mp mask
  post := fun (parents, kids, active, mask) args ret => ⨆ (fp : ℕ) (kp : ℕ) (ap : ℕ) (mp : ℕ),
    ⌜args = [fp, kp, ap, mp, active.length] ∧ ret = 0⌝ *
    Assn.list fp parents * Assn.list kp kids * Assn.list ap active *
    Assn.list mp (flatWriteMaskPrefix (flatCutVertexBit active.length parents kids active) mask active.length)

/-- The complete cut-mask scan costs at most `150n + 50` steps. -/
theorem flatPrepareCutMask_meets {w : ℕ} {p : Program} {f oneP : ℕ}
    (hproc : p.procs[f]? = some (flatPrepareCutMask oneP))
    (hone : Meets w p oneP ((flatPrepareCutVertexSpec w).withCost fun _ _ => 100)) :
    Meets w p f ((flatPrepareCutMaskSpec w).withCost fun x _ => 150 * x.2.2.1.length + 50) := by
  sep_enter ⟨parents, kids, active, mask⟩ with hp hk hm hfit hw
  sep_for fun v => ⟨[fp, kp, ap, mp, active.length, v, 0], v ≤ active.length,
    130 * (active.length - v) + 10,
    [Assn.list fp parents, Assn.list kp kids, Assn.list ap active,
      Assn.list mp (flatWriteMaskPrefix (flatCutVertexBit active.length parents kids active) mask v)]⟩
  · have hlen := (flatWriteMaskPrefix_length (flatCutVertexBit active.length parents kids active) mask v).trans hm
    have hvfit := hfit v hhi
    sep_step from (parents, kids, active,
      flatWriteMaskPrefix (flatCutVertexBit active.length parents kids active) mask v, v)
    simp only [flatWriteMaskPrefix]
    sep_run
  · sep_run

/-- The cut bit is nonzero exactly at active vertices of degree one or three. -/
theorem flatCutVertexBit_ne_zero_iff (n : ℕ) (parents kids active : List ℕ) (v : ℕ) :
    flatCutVertexBit n parents kids active v ≠ 0 ↔ active.getD v 0 ≠ 0 ∧
      (flatForestDegree n parents kids v = 1 ∨ flatForestDegree n parents kids v = 3) := by
  unfold flatCutVertexBit
  split <;> simp_all

/-- Under agreement of the arrays with a bounded forest, the computed mask is
exactly the leaf and degree-three cut of the Gallai argument. -/
theorem flatPrepareCutMask_set {G : SimpleGraph ℕ} (F : FinSubgraph G)
    (parents kids active mask : List ℕ) (hm : mask.length = active.length)
    (hdegree : ∀ v < active.length,
      flatForestDegree active.length parents kids v = F.deg v)
    (hactive : ∀ v < active.length, active.getD v 0 ≠ 0 ↔ v ∈ F.verts)
    (hbound : ∀ v ∈ F.verts, v < active.length) :
    markSet (flatWriteMaskPrefix (flatCutVertexBit active.length parents kids active) mask active.length) =
      (↑(F.leaves ∪ F.deg3Verts) : Set ℕ) := by
  classical
  have hbit (v : ℕ) (hv : v < active.length) :
      (flatWriteMaskPrefix (flatCutVertexBit active.length parents kids active) mask active.length).getD v 0 ≠ 0 ↔
        v ∈ F.leaves ∪ F.deg3Verts := by
    rw [flatWriteMaskPrefix_getD _ _ hv (by wr_omega), flatCutVertexBit_ne_zero_iff,
      hactive v hv, hdegree v hv]
    simp only [Finset.mem_union, FinSubgraph.leaves, FinSubgraph.deg3Verts, Finset.mem_filter]
    exact and_or_left
  ext v
  constructor
  · intro hv
    have hvn : v < active.length := by
      have := hv.1
      rw [flatWriteMaskPrefix_length, hm] at this
      exact this
    exact (hbit v hvn).mp hv.2
  · intro hv
    have hvF : v ∈ F.verts := by
      rcases Finset.mem_union.mp hv with hv | hv
      · exact (Finset.mem_filter.mp hv).1
      · exact (Finset.mem_filter.mp hv).1
    have hvn := hbound v hvF
    exact ⟨by rw [flatWriteMaskPrefix_length, hm]; exact hvn, (hbit v hvn).mpr hv⟩

/-- One uniform module computes the final forest cut mask. -/
def flatCutMaskMod : Module String :=
  ⟨[("flat_prepare_cut_mask", fun idx => flatPrepareCutMask (idx "flat_prepare_cut_vertex")),
    ("flat_prepare_cut_vertex", fun idx => flatPrepareCutVertex (idx "flat_cut_degree")),
    ("flat_cut_degree", fun _ => flatReadForestDegree)]⟩

/-- Every placing program computes the cut mask in `150n + 50` steps. -/
theorem flatCutMaskMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flatCutMaskMod.Placed p idx) :
    Meets w p (idx "flat_prepare_cut_mask")
      ((flatPrepareCutMaskSpec w).withCost fun x _ => 150 * x.2.2.1.length + 50) := by
  apply flatPrepareCutMask_meets
  · exact hp.get (n := "flat_prepare_cut_mask")
      (b := fun idx => flatPrepareCutMask (idx "flat_prepare_cut_vertex")) (by first | mem_step | simp [flatCutMaskMod])
  · apply flatPrepareCutVertex_meets
    · exact hp.get (n := "flat_prepare_cut_vertex")
        (b := fun idx => flatPrepareCutVertex (idx "flat_cut_degree")) (by first | mem_step | simp [flatCutMaskMod])
    · exact flatReadForestDegree_meets (hp.get (n := "flat_cut_degree")
        (b := fun _ => flatReadForestDegree) (by first | mem_step | simp [flatCutMaskMod]))

/-- Cut-mask preparation is deterministic and has distinct procedure names. -/
theorem flatCutMaskMod_deterministic : flatCutMaskMod.NoRand ∧ flatCutMaskMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [flatCutMaskMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · simp [flatPrepareCutMask, forRange, forUp, Stmt.NoRand]
    · simp [flatPrepareCutVertex, Stmt.NoRand]
    · exact flatReadForestDegree_noRand
  · decide

end

end MinorDecomp.Wall

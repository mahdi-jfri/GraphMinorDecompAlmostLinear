module

public import MinorDecomp.Wall.FlatTransAlgoMaskPrefix
public import MinorDecomp.Wall.FlatTransAlgoDegree
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Preparing the forest-extension search masks

A pass of GSW Lemma 7.1 searches from available terminals to
degree-two forest vertices, with internal vertices outside both the forest
and the terminal columns. This procedure prepares the source, target, and
barrier masks in one pass through the vertex arrays. The degree calculation
uses the verified reader. All input arrays are preserved.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Input and reusable output arrays for preparing one extension search. -/
structure FlatSearchMarksData where
  parents : List ℕ
  kids : List ℕ
  active : List ℕ
  labels : List ℕ
  columns : List ℕ
  source : List ℕ
  target : List ℕ
  barrier : List ℕ

/-- An available terminal has a nonzero column label and a zero conflict mark. -/
def flatAvailableVertexBit (labels columns : List ℕ) (v : ℕ) : ℕ :=
  if labels.getD v 0 ≠ 0 ∧ columns.getD (labels.getD v 0 - 1) 0 = 0 then 1 else 0

/-- An attachment society vertex is an active forest vertex of degree two. -/
def flatAttachmentVertexBit (n : ℕ) (parents kids active : List ℕ) (v : ℕ) : ℕ :=
  Nat.land (if 0 < active.getD v 0 then 1 else 0)
    (if flatForestDegree n parents kids v = 2 then 1 else 0)

/-- Internal search vertices avoid the forest and all terminal columns. -/
def flatBarrierVertexBit (active labels : List ℕ) (v : ℕ) : ℕ :=
  Nat.lor (if 0 < active.getD v 0 then 1 else 0) (if 0 < labels.getD v 0 then 1 else 0)

private theorem mask_and (a degree : ℕ) :
    Nat.land (if 0 < a then 1 else 0) (if degree = 2 then 1 else 0) =
      if a ≠ 0 ∧ degree = 2 then 1 else 0 := by
  by_cases ha : a = 0 <;> by_cases hd : degree = 2 <;> simp_all [Nat.pos_iff_ne_zero]

private theorem mask_or (a b : ℕ) :
    Nat.lor (if 0 < a then 1 else 0) (if 0 < b then 1 else 0) =
      if a ≠ 0 ∨ b ≠ 0 then 1 else 0 := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp_all [Nat.pos_iff_ne_zero]

/-- The source bit is nonzero precisely for an available terminal. -/
theorem flatAvailableVertexBit_ne_zero_iff (labels columns : List ℕ) (v : ℕ) :
    flatAvailableVertexBit labels columns v ≠ 0 ↔
      labels.getD v 0 ≠ 0 ∧ columns.getD (labels.getD v 0 - 1) 0 = 0 := by
  simp [flatAvailableVertexBit]

/-- The target bit is nonzero precisely for an active degree-two vertex. -/
theorem flatAttachmentVertexBit_ne_zero_iff (n : ℕ) (parents kids active : List ℕ) (v : ℕ) :
    flatAttachmentVertexBit n parents kids active v ≠ 0 ↔
      active.getD v 0 ≠ 0 ∧ flatForestDegree n parents kids v = 2 := by
  dsimp only [flatAttachmentVertexBit]
  rw [mask_and]
  simp

/-- The barrier bit is nonzero precisely on the forest and the terminal columns. -/
theorem flatBarrierVertexBit_ne_zero_iff (active labels : List ℕ) (v : ℕ) :
    flatBarrierVertexBit active labels v ≠ 0 ↔ active.getD v 0 ≠ 0 ∨ labels.getD v 0 ≠ 0 := by
  dsimp only [flatBarrierVertexBit]
  rw [mask_or]
  by_cases h : active.getD v 0 ≠ 0 ∨ labels.getD v 0 ≠ 0
  · rw [ite_eq_left h]
    exact iff_of_true (by decide) h
  · rw [ite_eq_right h]
    exact iff_of_false (by decide) h

/-- Prepare the three mask entries for one vertex. -/
wram_def flatPrepareVertexMarks (degreeP : ℕ) (fp, kp, ap, lp, bp, sp, tp, xp, n, v) {
  av := mem[ap + v]
  lab := mem[lp + v]
  degree := degreeP(fp, kp, n, v)
  target := (0 < av) &&& (degree == 2)
  barrier := (0 < av) ||| (0 < lab)
  if lab {
    col := lab - 1
    if mem[bp + col] { skip } else { source := 1 }
  }
  mem[sp + v] := source
  mem[tp + v] := target
  mem[xp + v] := barrier
  return 0
}

/-- Prepare the three vertex masks used by an extension pass. -/
wram_def flatPrepareSearchMarks (oneP : ℕ) (fp, kp, ap, lp, bp, sp, tp, xp, n) {
  for v in 0 .. n {
    unused := oneP(fp, kp, ap, lp, bp, sp, tp, xp, n, v)
    unused := 0
  }
  return 0
}

/-- The three workspace arrays are overwritten by the source, target, and
barrier bits. The five input arrays are preserved. -/
def flatPrepareSearchMarksSpec (w : ℕ) : Spec FlatSearchMarksData where
  pre := fun x args => ⨆ (fp : ℕ) (kp : ℕ) (ap : ℕ) (lp : ℕ) (bp : ℕ)
      (sp : ℕ) (tp : ℕ) (xp : ℕ),
    ⌜args = [fp, kp, ap, lp, bp, sp, tp, xp, x.active.length] ∧
      x.parents.length = x.active.length ∧ x.kids.length = x.active.length ∧
      x.labels.length = x.active.length ∧ x.source.length = x.active.length ∧
      x.target.length = x.active.length ∧ x.barrier.length = x.active.length ∧
      (∀ v < x.active.length, x.labels.getD v 0 ≤ x.columns.length) ∧
      (∀ v < x.active.length, flatForestDegree x.active.length x.parents x.kids v < 2 ^ w) ∧
      2 < 2 ^ w⌝ *
    Assn.list fp x.parents * Assn.list kp x.kids * Assn.list ap x.active * Assn.list lp x.labels *
    Assn.list bp x.columns * Assn.list sp x.source * Assn.list tp x.target * Assn.list xp x.barrier
  post := fun x args ret => ⨆ (fp : ℕ) (kp : ℕ) (ap : ℕ) (lp : ℕ) (bp : ℕ)
      (sp : ℕ) (tp : ℕ) (xp : ℕ),
    ⌜args = [fp, kp, ap, lp, bp, sp, tp, xp, x.active.length] ∧ ret = 0⌝ *
    Assn.list fp x.parents * Assn.list kp x.kids * Assn.list ap x.active * Assn.list lp x.labels *
    Assn.list bp x.columns *
    Assn.list sp (flatWriteMaskPrefix (flatAvailableVertexBit x.labels x.columns) x.source x.active.length) *
    Assn.list tp (flatWriteMaskPrefix
      (flatAttachmentVertexBit x.active.length x.parents x.kids x.active) x.target x.active.length) *
    Assn.list xp (flatWriteMaskPrefix (flatBarrierVertexBit x.active x.labels) x.barrier x.active.length)

/-- The one-vertex call overwrites only the three mask entries at that vertex. -/
def flatPrepareVertexMarksSpec (w : ℕ) : Spec (FlatSearchMarksData × ℕ) where
  pre := fun (x, v) args => ⨆ (fp : ℕ) (kp : ℕ) (ap : ℕ) (lp : ℕ) (bp : ℕ)
      (sp : ℕ) (tp : ℕ) (xp : ℕ),
    ⌜args = [fp, kp, ap, lp, bp, sp, tp, xp, x.active.length, v] ∧
      x.parents.length = x.active.length ∧ x.kids.length = x.active.length ∧
      x.labels.length = x.active.length ∧ x.source.length = x.active.length ∧
      x.target.length = x.active.length ∧ x.barrier.length = x.active.length ∧
      v < x.active.length ∧ x.labels.getD v 0 ≤ x.columns.length ∧
      flatForestDegree x.active.length x.parents x.kids v < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list fp x.parents * Assn.list kp x.kids * Assn.list ap x.active * Assn.list lp x.labels *
    Assn.list bp x.columns * Assn.list sp x.source * Assn.list tp x.target * Assn.list xp x.barrier
  post := fun (x, v) args ret => ⨆ (fp : ℕ) (kp : ℕ) (ap : ℕ) (lp : ℕ) (bp : ℕ)
      (sp : ℕ) (tp : ℕ) (xp : ℕ),
    ⌜args = [fp, kp, ap, lp, bp, sp, tp, xp, x.active.length, v] ∧ ret = 0⌝ *
    Assn.list fp x.parents * Assn.list kp x.kids * Assn.list ap x.active * Assn.list lp x.labels *
    Assn.list bp x.columns *
    Assn.list sp (x.source.set v (flatAvailableVertexBit x.labels x.columns v)) *
    Assn.list tp (x.target.set v (flatAttachmentVertexBit x.active.length x.parents x.kids x.active v)) *
    Assn.list xp (x.barrier.set v (flatBarrierVertexBit x.active x.labels v))

set_option maxHeartbeats 600000 in
/-- Preparing one vertex's three mask entries costs at most 150 steps. -/
theorem flatPrepareVertexMarks_meets {w : ℕ} {p : Program} {f degreeP : ℕ}
    (hproc : p.procs[f]? = some (flatPrepareVertexMarks degreeP))
    (hdegree : Meets w p degreeP ((flatReadForestDegreeSpec w).withCost fun _ _ => 30)) :
    Meets w p f ((flatPrepareVertexMarksSpec w).withCost fun _ _ => 150) := by
  sep_enter ⟨⟨parents, kids, active, labels, columns, source, target, barrier⟩, v⟩ with
    hparents hkids hlabels hsource htarget hbarrier hv hcols hfit hw
  have hvK : v < kids.length := hkids ▸ hv
  have hvP : v < parents.length := hparents ▸ hv
  have hvL : v < labels.length := hlabels ▸ hv
  have hpk : parents.length = kids.length := hparents.trans hkids.symm
  have hfitv : flatForestDegree kids.length parents kids v < 2 ^ w := by
    rw [hkids]; exact hfit
  have hgetA := List.getD_eq_getElem active 0 hv
  have hgetL := List.getD_eq_getElem labels 0 hvL
  rw [hgetL] at hcols
  dsimp only [Spec.withCost, flatPrepareVertexMarksSpec, flatAvailableVertexBit,
    flatAttachmentVertexBit, flatBarrierVertexBit]
  simp only [hgetA, hgetL]
  sep_step
  sep_step
  sep_step from (parents, kids, v)
  subst degree
  sep_run
  all_goals
    subst_vars
    simp only [hkids] at *
    try rfl
    try wr_omega
  all_goals
    try have hc : labels[v] - 1 < columns.length := by wr_omega
    try rw [List.getD_eq_getElem columns 0 hc]
    split_ifs <;> first | rfl | wr_omega

/-- Preparing all three masks costs at most `220 * active.length + 50` steps. -/
theorem flatPrepareSearchMarks_meets {w : ℕ} {p : Program} {f oneP : ℕ}
    (hproc : p.procs[f]? = some (flatPrepareSearchMarks oneP))
    (hone : Meets w p oneP ((flatPrepareVertexMarksSpec w).withCost fun _ _ => 150)) :
    Meets w p f ((flatPrepareSearchMarksSpec w).withCost fun x _ => 220 * x.active.length + 50) := by
  sep_enter ⟨parents, kids, active, labels, columns, source, target, barrier⟩ with
    hparents hkids hlabels hsource htarget hbarrier hcols hfit hw
  sep_for fun v => ⟨[fp, kp, ap, lp, bp, sp, tp, xp, active.length, v, 0],
    v ≤ active.length, 200 * (active.length - v) + 10,
    [Assn.list fp parents, Assn.list kp kids, Assn.list ap active, Assn.list lp labels,
     Assn.list bp columns,
     Assn.list sp (flatWriteMaskPrefix (flatAvailableVertexBit labels columns) source v),
     Assn.list tp (flatWriteMaskPrefix (flatAttachmentVertexBit active.length parents kids active) target v),
     Assn.list xp (flatWriteMaskPrefix (flatBarrierVertexBit active labels) barrier v)]⟩
  · let d : FlatSearchMarksData := ⟨parents, kids, active, labels, columns,
      flatWriteMaskPrefix (flatAvailableVertexBit labels columns) source v,
      flatWriteMaskPrefix (flatAttachmentVertexBit active.length parents kids active) target v,
      flatWriteMaskPrefix (flatBarrierVertexBit active labels) barrier v⟩
    have hSL : d.source.length = active.length :=
      (flatWriteMaskPrefix_length _ source v).trans hsource
    have hTL : d.target.length = active.length :=
      (flatWriteMaskPrefix_length _ target v).trans htarget
    have hXL : d.barrier.length = active.length :=
      (flatWriteMaskPrefix_length _ barrier v).trans hbarrier
    have hcol := hcols v hhi
    have hfitv := hfit v hhi
    sep_step from (d, v)
    simp only [flatWriteMaskPrefix]
    sep_run
  · sep_run

/-- A uniform module prepares all extension-search masks. -/
def flatSearchMarksMod : Module String :=
  ⟨[("flat_prepare_search_marks", fun idx => flatPrepareSearchMarks (idx "flat_prepare_vertex_marks")),
    ("flat_prepare_vertex_marks", fun idx => flatPrepareVertexMarks (idx "flat_read_forest_degree")),
    ("flat_read_forest_degree", fun _ => flatReadForestDegree)]⟩

/-- Every placing program has the verified linear mask-preparation pass. -/
theorem flatSearchMarksMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flatSearchMarksMod.Placed p idx) :
    Meets w p (idx "flat_prepare_search_marks")
      ((flatPrepareSearchMarksSpec w).withCost fun x _ => 220 * x.active.length + 50) := by
  apply flatPrepareSearchMarks_meets
  · exact hp.get (n := "flat_prepare_search_marks")
      (b := fun idx => flatPrepareSearchMarks (idx "flat_prepare_vertex_marks"))
      (by first | mem_step | simp [flatSearchMarksMod])
  · apply flatPrepareVertexMarks_meets
    · exact hp.get (n := "flat_prepare_vertex_marks")
        (b := fun idx => flatPrepareVertexMarks (idx "flat_read_forest_degree"))
        (by first | mem_step | simp [flatSearchMarksMod])
    · exact flatReadForestDegree_meets (hp.get (n := "flat_read_forest_degree")
        (b := fun _ => flatReadForestDegree) (by first | mem_step | simp [flatSearchMarksMod]))

/-- The mask module has no random instructions and has distinct procedure names. -/
theorem flatSearchMarksMod_deterministic :
    flatSearchMarksMod.NoRand ∧ flatSearchMarksMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [flatSearchMarksMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · simp [flatPrepareSearchMarks, forRange, forUp, Stmt.NoRand]
    · simp [flatPrepareVertexMarks, Stmt.NoRand]
    · exact flatReadForestDegree_noRand
  · decide

end

end MinorDecomp.Wall

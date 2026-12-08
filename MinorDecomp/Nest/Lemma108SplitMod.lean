module

public import MinorDecomp.Nest.Lemma108SplitEntry
public import MinorDecomp.Flow.L108FlowX
public import MinorDecomp.Flow.MainProof
public import MinorDecomp.Wram.Incidence
public import MinorDecomp.Wram.Components
public import MinorDecomp.Surface.LetterAlgo
public import MinorDecomp.Drivers.Contracts
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# The module of the split step of Lemma 10.8

This file puts the procedures of `splitEntry` in one module and proves that the split step meets
its specification.

* `l108SplitOwnMod`: the procedures of the split step, with names that start with `s:`.
* `l108LibMod`: the shared procedures they call (arrays, queues, the flow, the incidence arrays,
  the components and the search), with names that start with `lib:`.
* the modules of S3 (`l108CylRaysMod`) and of S8 (`l108OutMod`), with names that start with `cr:`
  and `out:`.
* the given module of Lemma 10.7, with names that start with `m107:`.

* `l108SplitMod_meets`: the split step meets `splitEntrySpec`, in time and memory `l108TSplit c`,
  when the module of Lemma 10.7 meets its two specifications.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The shared procedures that the split calls. -/
def l108LibMod : Module String :=
  ⟨linkProcs [arrayMod, stackMod, Flow.flowMod, Wram.incMod, Wram.compMod, searchMod]⟩

/-- The procedures of the split step. `picE` and `chE` are the picture and children entries of
the module of Lemma 10.7. -/
def l108SplitOwnMod (picE chE : String) : Module String :=
  ⟨[("s:split", fun i => l108Split (i "s:A") (i "s:BC")),
    ("s:BC", fun i => l108SplitBC (i "s:B") (i "s:CM")),
    ("s:CM", fun i => l108SplitCM (i "s:C2") (i "s:mv")),
    ("s:mv", fun i => l108SplitMv (i "s:moveDown")),
    ("s:moveDown", fun _ => l108MoveDown),
    ("s:A", fun i => l108SplitA (i "s:pi") (i "s:choice") (i "s:rotW") (i ("cr:" ++ "l108cr:entry"))
      (i "s:A2")),
    ("s:pi", fun i => l108Pi (i "s:writeEnds") (i "s:lasts") (i "s:piW")),
    ("s:writeEnds", fun _ => writeEnds),
    ("s:lasts", fun _ => l108Lasts),
    ("s:piW", fun i => l108PiW (i ("lib:" ++ "find"))),
    ("s:choice", fun i => l108Choice (i "s:greedy") (i "s:collect") (i ("lib:" ++ "find"))
      (i "s:pickC") (i "s:pickM") (i ("lib:" ++ "copySlice"))),
    ("s:greedy", fun i => l108Greedy (i "s:grRow")),
    ("s:grRow", fun _ => l108GrRow),
    ("s:collect", fun _ => l108Collect),
    ("s:pickC", fun i => l108PickC (i "s:goodT")),
    ("s:goodT", fun i => l108GoodT (i "s:missT")),
    ("s:missT", fun _ => l108MissT),
    ("s:pickM", fun i => l108PickM (i "s:soleT")),
    ("s:soleT", fun _ => l108SoleT),
    ("s:rotW", fun _ => l108RotW),
    ("s:A2", fun i => l108SplitA2 (i "s:in107W") (i ("m107:" ++ picE))),
    ("s:in107W", fun i => l108In107W (i ("lib:" ++ "copy")) (i "s:offs") (i "s:subTx") (i "s:gpair")
      (i "s:blk") (i "s:gap")),
    ("s:offs", fun _ => l108Offs),
    ("s:subTx", fun i => l108SubTx (i ("lib:" ++ "copySlice"))),
    ("s:gpair", fun _ => l108GPairP),
    ("s:blk", fun _ => l108BlkP),
    ("s:gap", fun i => l108GapP (i ("lib:" ++ "fill")) (i "s:markR") (i "s:markA") (i "s:collect")),
    ("s:markR", fun _ => l108MarkR),
    ("s:markA", fun _ => l108MarkA),
    ("s:B", fun i => l108SplitB (i "s:slice") (i "s:sep") (i "s:B2")),
    ("s:slice", fun i => l108Slice (i ("lib:" ++ "copySlice"))),
    ("s:sep", fun i => l108Sep (i "s:netM") (i "s:cut") (i "s:preSide")),
    ("s:netM", fun i => l108NetM (i "s:partsOr3") (i "s:legs")),
    ("s:partsOr3", fun i => l108PartsOr3 (i "s:or3")),
    ("s:or3", fun _ => l108Or3),
    ("s:legs", fun i => l108Legs (i "s:markSeg")),
    ("s:markSeg", fun _ => l108MarkSeg),
    ("s:cut", fun i => l108Cut (i "s:keepG") (i ("lib:" ++ "incBuild")) (i "s:markEnds")
      (i ("lib:" ++ "disjointPaths")) (i "s:partsOr3") (i "s:rimSeg") (i "s:filtL")),
    ("s:keepG", fun _ => l108KeepG),
    ("s:markEnds", fun _ => l108MarkEnds),
    ("s:rimSeg", fun i => l108RimSeg (i "s:markSeg")),
    ("s:filtL", fun _ => l108FiltL),
    ("s:preSide", fun i => l108PreSide (i "s:markSeg") (i "s:partsOr3") (i "s:edgeOff")
      (i "s:keepG") (i ("lib:" ++ "incBuild")) (i ("lib:" ++ "components")) (i "s:rimLab")
      (i "s:sideWP")),
    ("s:edgeOff", fun _ => l108EdgeOff),
    ("s:rimLab", fun i => l108RimLab (i "s:markLab")),
    ("s:markLab", fun _ => l108MarkLab),
    ("s:sideWP", fun i => l108SideWP (i "s:sideOne")),
    ("s:sideOne", fun _ => l108SideOne),
    ("s:B2", fun i => l108SplitB2 (i "s:sideCut") (i "s:asg")),
    ("s:sideCut", fun i => l108SideCut (i "s:partsOr3") (i "s:guardHit") (i "s:sideArm")),
    ("s:guardHit", fun i => l108GuardHit (i "s:pathOff") (i "s:scan")),
    ("s:pathOff", fun _ => l108PathOff),
    ("s:scan", fun _ => l108Scan),
    ("s:sideArm", fun i => l108SideArm (i "s:fanNet") (i "s:minSide")),
    ("s:fanNet", fun i => l108FanNet (i "s:partsOr3") (i "s:redLegs") (i "s:markSeg") (i "s:nhv")
      (i "s:edgeOff") (i "s:keepG") (i ("lib:" ++ "incBuild")) (i ("lib:" ++ "components"))
      (i "s:vhm")),
    ("s:redLegs", fun i => l108RedLegs (i "s:markSeg") (i "s:scan1")),
    ("s:scan1", fun _ => l108Scan1),
    ("s:nhv", fun _ => l108NHV),
    ("s:vhm", fun _ => l108VHM),
    ("s:minSide", fun i => l108MinSide (i ("lib:" ++ "incBuild")) (i ("lib:" ++ "fill"))
      (i "s:minStep")),
    ("s:minStep", fun i => l108MinStep (i ("lib:" ++ "disjointPaths")) (i ("lib:" ++ "copy"))
      (i "s:markSeg") (i "s:ext")),
    ("s:ext", fun _ => l108Ext),
    ("s:asg", fun i => l108Asg (i ("lib:" ++ "copy")) (i "s:asgSide")),
    ("s:asgSide", fun _ => l108AsgSide),
    ("s:C2", fun i => l108SplitC2 (i "s:C")),
    ("s:C", fun i => l108SplitC (i ("m107:" ++ chE)) (i ("out:" ++ "l108o:entry")))]⟩

/-- **The module of the split step**: the procedures of the split, the shared procedures, the
modules of S3 and S8, and the module `m107` of Lemma 10.7. -/
def l108SplitMod (m107 : Module String) (picE chE : String) : Module String :=
  ⟨linkProcs [l108SplitOwnMod picE chE, renameModule ("lib:" ++ ·) l108LibMod,
    renameModule ("cr:" ++ ·) l108CylRaysMod, renameModule ("out:" ++ ·) l108OutMod,
    renameModule ("m107:" ++ ·) m107]⟩

section Names

/-- Two lists of names without repeats whose names start with different letters. -/
private theorem l108_nodup_head {l₁ l₂ : List String} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (c : Char)
    (hc₁ : ∀ y ∈ l₁, y.toList.head? = some c) (hc₂ : ∀ y ∈ l₂, y.toList.head? ≠ some c) :
    (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h₁, h₂, fun x hx y hy hxy => hc₂ y hy (hxy ▸ hc₁ x hx)⟩

/-- The names with a prefix start with the first letter of the prefix. -/
private theorem l108_pfx_head {pfx : String} {c : Char} (hc : pfx.toList.head? = some c)
    (L : List String) : ∀ y ∈ L.map (pfx ++ ·), y.toList.head? = some c := by
  intro y hy
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy
  rw [String.toList_append, List.head?_append, hc]
  rfl

private theorem l108_prefix_inj (pfx : String) : Function.Injective (pfx ++ ·) := by
  intro x y h
  have hl := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  exact String.toList_inj.mp (List.append_cancel_left hl)

theorem l108LibMod_names_nodup : l108LibMod.names.Nodup := by
  fast_names_nodup

/-- The names of the procedures of the split. They do not depend on the entries of Lemma 10.7. -/
def l108SplitOwnNames : List String := (l108SplitOwnMod "" "").names

theorem l108SplitOwnMod_names (picE chE : String) :
    (l108SplitOwnMod picE chE).names = l108SplitOwnNames := rfl

theorem l108SplitOwnMod_names_nodup (picE chE : String) : (l108SplitOwnMod picE chE).names.Nodup := by
  rw [l108SplitOwnMod_names]; fast_names_nodup

private theorem l108SplitOwnMod_head (picE chE : String) :
    ∀ y ∈ (l108SplitOwnMod picE chE).names, y.toList.head? = some 's' := by
  rw [l108SplitOwnMod_names]; decide

theorem l108SplitMod_names (m107 : Module String) (picE chE : String) :
    (l108SplitMod m107 picE chE).names = (l108SplitOwnMod picE chE).names ++
      (l108LibMod.names.map ("lib:" ++ ·) ++ (l108CylRaysMod.names.map ("cr:" ++ ·) ++
        (l108OutMod.names.map ("out:" ++ ·) ++ m107.names.map ("m107:" ++ ·)))) := by
  simp only [l108SplitMod, Module.names, linkProcs, renameModule, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_append, List.map_map]
  rfl

theorem l108SplitMod_names_nodup {m107 : Module String} (picE chE : String)
    (hnd : m107.names.Nodup) : (l108SplitMod m107 picE chE).names.Nodup := by
  rw [l108SplitMod_names]
  have hl := l108_pfx_head (pfx := "lib:") (c := 'l') (by decide)
  have hc := l108_pfx_head (pfx := "cr:") (c := 'c') (by decide)
  have ho := l108_pfx_head (pfx := "out:") (c := 'o') (by decide)
  have hm := l108_pfx_head (pfx := "m107:") (c := 'm') (by decide)
  refine l108_nodup_head (l108SplitOwnMod_names_nodup picE chE) ?_ 's'
    (l108SplitOwnMod_head picE chE) ?_
  · refine l108_nodup_head (l108LibMod_names_nodup.map (l108_prefix_inj _)) ?_ 'l' (hl _) ?_
    · refine l108_nodup_head (l108CylRaysMod_names_nodup.map (l108_prefix_inj _)) ?_ 'c' (hc _) ?_
      · refine l108_nodup_head (l108OutMod_names_nodup.map (l108_prefix_inj _))
          (hnd.map (l108_prefix_inj _)) 'o' (ho _) ?_
        intro y hy; rw [hm _ y hy]; decide
      · intro y hy
        rcases List.mem_append.mp hy with h | h
        · rw [ho _ y h]; decide
        · rw [hm _ y h]; decide
    · intro y hy
      rcases List.mem_append.mp hy with h | h
      · rw [hc _ y h]; decide
      rcases List.mem_append.mp h with h | h
      · rw [ho _ y h]; decide
      · rw [hm _ y h]; decide
  · intro y hy
    rcases List.mem_append.mp hy with h | h
    · rw [hl _ y h]; decide
    rcases List.mem_append.mp h with h | h
    · rw [hc _ y h]; decide
    rcases List.mem_append.mp h with h | h
    · rw [ho _ y h]; decide
    · rw [hm _ y h]; decide

end Names

section Meets

open Flow in
/-- The disjoint paths of the flow module, in the form `l108Cut` calls them. -/
private theorem l108_flowMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (harr : arrayMod.Placed p idx) (hstk : stackMod.Placed p idx)
    (hfl : flowMod.Placed p idx) :
    Meets w p (idx "disjointPaths") ((disjointPathsSpec w).withCost fun x _ =>
      disjointPathsCost x.G.n x.G.m x.k) := by
  have hfill := fill_meets (w := w) (arrayMod_get harr (n := "fill") (by first | mem_step | simp [arrayMod]))
  have hqnew := queueNew_meets (w := w)
    (hstk.get (n := "queueNew") (b := fun _ => queueNew) (by first | mem_step | simp [stackMod]))
  have henq := enqueue_meets (w := w)
    (hstk.get (n := "enqueue") (b := fun _ => enqueue) (by first | mem_step | simp [stackMod]))
  have hdeq := dequeue_meets (w := w)
    (hstk.get (n := "dequeue") (b := fun _ => dequeue) (by first | mem_step | simp [stackMod]))
  have hqsz := queueSize_meets (w := w)
    (hstk.get (n := "queueSize") (b := fun _ => queueSize) (by first | mem_step | simp [stackMod]))
  have hscan := flowBfsScanOut_meets (w := w)
    (hfl.get (n := "flowBfsScanOut") (b := fun idx => flowBfsScanOut (idx "enqueue"))
      (by first | mem_step | simp [flowMod]))
    henq
  have hbfs := flowBfsRound_meets (w := w)
    (hfl.get (n := "flowBfsRound")
      (b := fun idx => flowBfsRound (idx "fill") (idx "enqueue") (idx "dequeue")
        (idx "queueSize") (idx "flowBfsScanOut")) (by first | mem_step | simp [flowMod]))
    hfill henq hdeq hqsz hscan
  have hrem := flowAugRemove_meets (w := w)
    (hfl.get (n := "flowAugRemove") (b := fun _ => flowAugRemove) (by first | mem_step | simp [flowMod]))
  have hadd := flowAugAdd_meets (w := w)
    (hfl.get (n := "flowAugAdd") (b := fun _ => flowAugAdd) (by first | mem_step | simp [flowMod]))
  have hwo := flowWriteOnePath_meets (w := w)
    (hfl.get (n := "flowWriteOnePath") (b := fun _ => flowWriteOnePath) (by first | mem_step | simp [flowMod]))
  have hwP := flowWritePaths_meets (w := w)
    (hfl.get (n := "flowWritePaths") (b := fun idx => flowWritePaths (idx "flowWriteOnePath"))
      (by first | mem_step | simp [flowMod]))
    hwo
  have hwS := flowWriteSep_meets (w := w)
    (hfl.get (n := "flowWriteSep") (b := fun _ => flowWriteSep) (by first | mem_step | simp [flowMod]))
  have hdp := hfl.get (n := "disjointPaths")
    (b := fun idx => disjointPaths (idx "fill") (idx "queueNew") (idx "flowBfsRound")
      (idx "flowAugRemove") (idx "flowAugAdd") (idx "flowWritePaths") (idx "flowWriteSep"))
    (by first | mem_step | simp [flowMod])
  exact disjointPaths_meets hdp hfill hqnew hbfs hrem hadd hwP hwS

set_option maxHeartbeats 2000000 in
/-- **The split step meets `splitEntrySpec`** in every program that places its module, when the
module of Lemma 10.7 meets its two specifications. -/
theorem l108SplitMod_meets {w : ℕ} {D : ℕ → ℕ} {c : ℕ × ℕ → ℕ} {m107 : Module String}
    {picE chE : String} {p : Program} {idx : String → ℕ} (hw : 6 < 2 ^ w)
    (h107 : ∀ (p : Program) (idx : String → ℕ), m107.Placed p idx →
      Meets w p (idx picE) (planarPictureSpec w D c) ∧
        Meets w p (idx chE) (planarChildrenSpec w D c))
    (hpl : (l108SplitMod m107 picE chE).Placed p idx) :
    Meets w p (idx "s:split")
      (splitEntrySpec w (lemma108M D) (l108TSplit c) l108State.rep l108GlueRep) := by
  have hpart : ∀ m ∈ [l108SplitOwnMod picE chE, renameModule ("lib:" ++ ·) l108LibMod,
      renameModule ("cr:" ++ ·) l108CylRaysMod, renameModule ("out:" ++ ·) l108OutMod,
      renameModule ("m107:" ++ ·) m107], m.Placed p idx :=
    fun m hm n b hq => hpl n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)
  have hown : (l108SplitOwnMod picE chE).Placed p idx := hpart _ (by simp)
  have hlib := placed_of_renameModule
    (hpart (renameModule ("lib:" ++ ·) l108LibMod) (by simp))
  have hlibp : ∀ m ∈ [arrayMod, stackMod, Flow.flowMod, Wram.incMod, Wram.compMod, searchMod],
      m.Placed p (idx ∘ ("lib:" ++ ·)) :=
    fun m hm n b hq => hlib n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)
  have harr := hlibp arrayMod (by simp)
  have hstk := hlibp stackMod (by simp)
  have hfl := hlibp Flow.flowMod (by simp)
  have hincm := hlibp Wram.incMod (by simp)
  have hcmpm := hlibp Wram.compMod (by simp)
  have hsrch := hlibp searchMod (by simp)
  obtain ⟨hpic, hch⟩ := h107 p _ (placed_of_renameModule
    (hpart (renameModule ("m107:" ++ ·) m107) (by simp)))
  have hcr := l108CylRaysMod_meets (w := w) (placed_of_renameModule
    (hpart (renameModule ("cr:" ++ ·) l108CylRaysMod) (by simp)))
  have hout := l108OutMod_meets (w := w) (D := D) (placed_of_renameModule
    (hpart (renameModule ("out:" ++ ·) l108OutMod) (by simp)))
  -- the shared procedures
  have hcopy := copy_meets (w := w) (arrayMod_get harr (n := "copy") (by first | mem_step | simp [arrayMod]))
  have hcopyS := copySlice_meets (w := w)
    (arrayMod_get harr (n := "copySlice") (by first | mem_step | simp [arrayMod]))
  have hfill := fill_meets (w := w) (arrayMod_get harr (n := "fill") (by first | mem_step | simp [arrayMod]))
  have hfind := find_meets (w := w)
    (hsrch.get (n := "find") (b := fun _ => find) (by first | mem_step | simp [searchMod]))
  have hflow := l108_flowMod_meets (w := w) harr hstk hfl
  have hflowX := Flow.l108FlowMod_meetsX (w := w) harr hstk hfl
  have hinc := Wram.incBuild_meets (w := w) (by wr_omega)
    (hincm.get (n := "incBuild")
      (b := fun idx => Wram.incBuild (idx "incCount") (idx "prefixSums") (idx "incFill"))
      (by first | mem_step | simp [Wram.incMod]))
    (Wram.incCount_meets (by wr_omega)
      (hincm.get (n := "incCount") (b := fun _ => Wram.incCount) (by first | mem_step | simp [Wram.incMod])))
    (prefixSums_meets (arrayMod_get harr (n := "prefixSums") (by first | mem_step | simp [arrayMod])))
    (Wram.incFill_meets (by wr_omega)
      (hincm.get (n := "incFill") (b := fun _ => Wram.incFill) (by first | mem_step | simp [Wram.incMod])))
  have hcomp := Wram.components_meets (w := w) (by wr_omega)
    (hcmpm.get (n := "components") (b := fun idx => Wram.components (idx "compScan"))
      (by first | mem_step | simp [Wram.compMod]))
    (Wram.compScan_meets
      (hcmpm.get (n := "compScan") (b := fun _ => Wram.compScan) (by first | mem_step | simp [Wram.compMod])))
  -- the end of the split
  have hmd := l108MoveDown_meets (w := w)
    (hown.get (n := "s:moveDown") (b := fun _ => l108MoveDown) (by first | mem_step | simp [l108SplitOwnMod]))
  have hmv := l108SplitMv_meets
    (hown.get (n := "s:mv") (b := fun i => l108SplitMv (i "s:moveDown"))
      (by first | mem_step | simp [l108SplitOwnMod])) hmd
  -- phase A
  have hwe := writeEnds_meets (w := w)
    (hown.get (n := "s:writeEnds") (b := fun _ => writeEnds) (by first | mem_step | simp [l108SplitOwnMod]))
  have hlasts := l108Lasts_meets (w := w)
    (hown.get (n := "s:lasts") (b := fun _ => l108Lasts) (by first | mem_step | simp [l108SplitOwnMod]))
  have hpiw := l108PiW_meets
    (hown.get (n := "s:piW") (b := fun i => l108PiW (i ("lib:" ++ "find")))
      (by first | mem_step | simp [l108SplitOwnMod])) hfind
  have hpi := l108Pi_meets
    (hown.get (n := "s:pi") (b := fun i => l108Pi (i "s:writeEnds") (i "s:lasts") (i "s:piW"))
      (by first | mem_step | simp [l108SplitOwnMod])) hwe hlasts hpiw
  have hgrrow := l108GrRow_meets (w := w)
    (hown.get (n := "s:grRow") (b := fun _ => l108GrRow) (by first | mem_step | simp [l108SplitOwnMod]))
  have hgreedy := l108Greedy_meets
    (hown.get (n := "s:greedy") (b := fun i => l108Greedy (i "s:grRow"))
      (by first | mem_step | simp [l108SplitOwnMod])) hgrrow
  have hcoll := l108Collect_meets (w := w)
    (hown.get (n := "s:collect") (b := fun _ => l108Collect) (by first | mem_step | simp [l108SplitOwnMod]))
  have hmiss := l108MissT_meets (w := w)
    (hown.get (n := "s:missT") (b := fun _ => l108MissT) (by first | mem_step | simp [l108SplitOwnMod]))
  have hgood := l108GoodT_meets
    (hown.get (n := "s:goodT") (b := fun i => l108GoodT (i "s:missT"))
      (by first | mem_step | simp [l108SplitOwnMod])) hmiss
  have hpickc := l108PickC_meets
    (hown.get (n := "s:pickC") (b := fun i => l108PickC (i "s:goodT"))
      (by first | mem_step | simp [l108SplitOwnMod])) hgood
  have hsole := l108SoleT_meets (w := w)
    (hown.get (n := "s:soleT") (b := fun _ => l108SoleT) (by first | mem_step | simp [l108SplitOwnMod]))
  have hpickm := l108PickM_meets
    (hown.get (n := "s:pickM") (b := fun i => l108PickM (i "s:soleT"))
      (by first | mem_step | simp [l108SplitOwnMod])) hsole
  have hchoice := l108Choice_meets
    (hown.get (n := "s:choice") (b := fun i => l108Choice (i "s:greedy") (i "s:collect")
      (i ("lib:" ++ "find")) (i "s:pickC") (i "s:pickM") (i ("lib:" ++ "copySlice")))
      (by first | mem_step | simp [l108SplitOwnMod])) hgreedy hcoll hfind hpickc hpickm hcopyS
  have hrot := l108RotW_meets (w := w)
    (hown.get (n := "s:rotW") (b := fun _ => l108RotW) (by first | mem_step | simp [l108SplitOwnMod]))
  have hoffs := l108Offs_meets (w := w)
    (hown.get (n := "s:offs") (b := fun _ => l108Offs) (by first | mem_step | simp [l108SplitOwnMod]))
  have hsub := l108SubTx_meets
    (hown.get (n := "s:subTx") (b := fun i => l108SubTx (i ("lib:" ++ "copySlice")))
      (by first | mem_step | simp [l108SplitOwnMod])) hcopyS
  have hgpair := l108GPairP_meets (w := w)
    (hown.get (n := "s:gpair") (b := fun _ => l108GPairP) (by first | mem_step | simp [l108SplitOwnMod]))
  have hblk := l108BlkP_meets (w := w)
    (hown.get (n := "s:blk") (b := fun _ => l108BlkP) (by first | mem_step | simp [l108SplitOwnMod]))
  have hmarkR := l108MarkR_meets (w := w)
    (hown.get (n := "s:markR") (b := fun _ => l108MarkR) (by first | mem_step | simp [l108SplitOwnMod]))
  have hmarkA := l108MarkA_meets (w := w)
    (hown.get (n := "s:markA") (b := fun _ => l108MarkA) (by first | mem_step | simp [l108SplitOwnMod]))
  have hgap := l108GapP_meets
    (hown.get (n := "s:gap") (b := fun i => l108GapP (i ("lib:" ++ "fill")) (i "s:markR")
      (i "s:markA") (i "s:collect")) (by first | mem_step | simp [l108SplitOwnMod])) hfill hmarkR hmarkA hcoll
  have hin107 := l108In107W_meets
    (hown.get (n := "s:in107W") (b := fun i => l108In107W (i ("lib:" ++ "copy")) (i "s:offs")
      (i "s:subTx") (i "s:gpair") (i "s:blk") (i "s:gap")) (by first | mem_step | simp [l108SplitOwnMod]))
    hcopy hoffs hsub hgpair hblk hgap
  have hA2 := l108SplitA2_meets (D := D) (c := c)
    (hown.get (n := "s:A2") (b := fun i => l108SplitA2 (i "s:in107W") (i ("m107:" ++ picE)))
      (by first | mem_step | simp [l108SplitOwnMod])) hin107 hpic
  have hA := l108SplitA_meets
    (hown.get (n := "s:A") (b := fun i => l108SplitA (i "s:pi") (i "s:choice") (i "s:rotW")
      (i ("cr:" ++ "l108cr:entry")) (i "s:A2")) (by first | mem_step | simp [l108SplitOwnMod]))
    hpi hchoice hrot hcr hA2
  -- phase B
  have hslice := l108Slice_meets
    (hown.get (n := "s:slice") (b := fun i => l108Slice (i ("lib:" ++ "copySlice")))
      (by first | mem_step | simp [l108SplitOwnMod])) hcopyS
  have hor3 := l108Or3_meets (w := w)
    (hown.get (n := "s:or3") (b := fun _ => l108Or3) (by first | mem_step | simp [l108SplitOwnMod]))
  have hpor3 := l108PartsOr3_meets
    (hown.get (n := "s:partsOr3") (b := fun i => l108PartsOr3 (i "s:or3"))
      (by first | mem_step | simp [l108SplitOwnMod])) hor3
  have hseg := l108MarkSeg_meets (w := w)
    (hown.get (n := "s:markSeg") (b := fun _ => l108MarkSeg) (by first | mem_step | simp [l108SplitOwnMod]))
  have hlegs := l108Legs_meets
    (hown.get (n := "s:legs") (b := fun i => l108Legs (i "s:markSeg"))
      (by first | mem_step | simp [l108SplitOwnMod])) hseg
  have hnetm := l108NetM_meets
    (hown.get (n := "s:netM") (b := fun i => l108NetM (i "s:partsOr3") (i "s:legs"))
      (by first | mem_step | simp [l108SplitOwnMod])) hpor3 hlegs
  have hkeep := l108KeepG_meets (w := w)
    (hown.get (n := "s:keepG") (b := fun _ => l108KeepG) (by first | mem_step | simp [l108SplitOwnMod]))
  have hends := l108MarkEnds_meets (w := w)
    (hown.get (n := "s:markEnds") (b := fun _ => l108MarkEnds) (by first | mem_step | simp [l108SplitOwnMod]))
  have hrimseg := l108RimSeg_meets
    (hown.get (n := "s:rimSeg") (b := fun i => l108RimSeg (i "s:markSeg"))
      (by first | mem_step | simp [l108SplitOwnMod])) hseg
  have hfilt := l108FiltL_meets (w := w)
    (hown.get (n := "s:filtL") (b := fun _ => l108FiltL) (by first | mem_step | simp [l108SplitOwnMod]))
  have hcut := l108Cut_meets
    (hown.get (n := "s:cut") (b := fun i => l108Cut (i "s:keepG") (i ("lib:" ++ "incBuild"))
      (i "s:markEnds") (i ("lib:" ++ "disjointPaths")) (i "s:partsOr3") (i "s:rimSeg")
      (i "s:filtL")) (by first | mem_step | simp [l108SplitOwnMod]))
    hkeep hinc hends hflow hpor3 hrimseg hfilt
  have hoff := l108EdgeOff_meets (w := w)
    (hown.get (n := "s:edgeOff") (b := fun _ => l108EdgeOff) (by first | mem_step | simp [l108SplitOwnMod]))
  have hlab := l108MarkLab_meets (w := w)
    (hown.get (n := "s:markLab") (b := fun _ => l108MarkLab) (by first | mem_step | simp [l108SplitOwnMod]))
  have hrimlab := l108RimLab_meets
    (hown.get (n := "s:rimLab") (b := fun i => l108RimLab (i "s:markLab"))
      (by first | mem_step | simp [l108SplitOwnMod])) hlab
  have hone := l108SideOne_meets (w := w)
    (hown.get (n := "s:sideOne") (b := fun _ => l108SideOne) (by first | mem_step | simp [l108SplitOwnMod]))
  have hsidewp := l108SideWP_meets
    (hown.get (n := "s:sideWP") (b := fun i => l108SideWP (i "s:sideOne"))
      (by first | mem_step | simp [l108SplitOwnMod])) hone
  have hpre := l108PreSide_meets
    (hown.get (n := "s:preSide") (b := fun i => l108PreSide (i "s:markSeg") (i "s:partsOr3")
      (i "s:edgeOff") (i "s:keepG") (i ("lib:" ++ "incBuild")) (i ("lib:" ++ "components"))
      (i "s:rimLab") (i "s:sideWP")) (by first | mem_step | simp [l108SplitOwnMod]))
    hseg hpor3 hoff hkeep hinc hcomp hrimlab hsidewp
  have hsep := l108Sep_meets
    (hown.get (n := "s:sep") (b := fun i => l108Sep (i "s:netM") (i "s:cut") (i "s:preSide"))
      (by first | mem_step | simp [l108SplitOwnMod])) hnetm hcut hpre
  have hpathoff := l108PathOff_meets (w := w)
    (hown.get (n := "s:pathOff") (b := fun _ => l108PathOff) (by first | mem_step | simp [l108SplitOwnMod]))
  have hscan := l108Scan_meets (w := w)
    (hown.get (n := "s:scan") (b := fun _ => l108Scan) (by first | mem_step | simp [l108SplitOwnMod]))
  have hguard := l108GuardHit_meets
    (hown.get (n := "s:guardHit") (b := fun i => l108GuardHit (i "s:pathOff") (i "s:scan"))
      (by first | mem_step | simp [l108SplitOwnMod])) hpathoff hscan
  have hscan1 := l108Scan1_meets (w := w)
    (hown.get (n := "s:scan1") (b := fun _ => l108Scan1) (by first | mem_step | simp [l108SplitOwnMod]))
  have hred := l108RedLegs_meets
    (hown.get (n := "s:redLegs") (b := fun i => l108RedLegs (i "s:markSeg") (i "s:scan1"))
      (by first | mem_step | simp [l108SplitOwnMod])) hseg hscan1
  have hnhv := l108NHV_meets (w := w)
    (hown.get (n := "s:nhv") (b := fun _ => l108NHV) (by first | mem_step | simp [l108SplitOwnMod]))
  have hvhm := l108VHM_meets (w := w)
    (hown.get (n := "s:vhm") (b := fun _ => l108VHM) (by first | mem_step | simp [l108SplitOwnMod]))
  have hfan := l108FanNet_meets
    (hown.get (n := "s:fanNet") (b := fun i => l108FanNet (i "s:partsOr3") (i "s:redLegs")
      (i "s:markSeg") (i "s:nhv") (i "s:edgeOff") (i "s:keepG") (i ("lib:" ++ "incBuild"))
      (i ("lib:" ++ "components")) (i "s:vhm")) (by first | mem_step | simp [l108SplitOwnMod]))
    hpor3 hred hseg hnhv hoff hkeep hinc hcomp hvhm
  have hext := l108Ext_meets (w := w)
    (hown.get (n := "s:ext") (b := fun _ => l108Ext) (by first | mem_step | simp [l108SplitOwnMod]))
  have hstep := l108MinStep_meets
    (hown.get (n := "s:minStep") (b := fun i => l108MinStep (i ("lib:" ++ "disjointPaths"))
      (i ("lib:" ++ "copy")) (i "s:markSeg") (i "s:ext")) (by first | mem_step | simp [l108SplitOwnMod]))
    hflowX hcopy hseg hext
  have hmin := l108MinSide_meets
    (hown.get (n := "s:minSide") (b := fun i => l108MinSide (i ("lib:" ++ "incBuild"))
      (i ("lib:" ++ "fill")) (i "s:minStep")) (by first | mem_step | simp [l108SplitOwnMod])) hinc hfill hstep
  have harm := l108SideArm_meets
    (hown.get (n := "s:sideArm") (b := fun i => l108SideArm (i "s:fanNet") (i "s:minSide"))
      (by first | mem_step | simp [l108SplitOwnMod])) hfan hmin
  have hsidecut := l108SideCut_meets
    (hown.get (n := "s:sideCut") (b := fun i => l108SideCut (i "s:partsOr3") (i "s:guardHit")
      (i "s:sideArm")) (by first | mem_step | simp [l108SplitOwnMod])) hpor3 hguard harm
  have hasgside := l108AsgSide_meets (w := w)
    (hown.get (n := "s:asgSide") (b := fun _ => l108AsgSide) (by first | mem_step | simp [l108SplitOwnMod]))
  have hasg := l108Asg_meets
    (hown.get (n := "s:asg") (b := fun i => l108Asg (i ("lib:" ++ "copy")) (i "s:asgSide"))
      (by first | mem_step | simp [l108SplitOwnMod])) hcopy hasgside
  have hB2 := l108SplitB2_meets (D := D)
    (hown.get (n := "s:B2") (b := fun i => l108SplitB2 (i "s:sideCut") (i "s:asg"))
      (by first | mem_step | simp [l108SplitOwnMod])) hsidecut hasg
  have hB := l108SplitB_meets (D := D)
    (hown.get (n := "s:B") (b := fun i => l108SplitB (i "s:slice") (i "s:sep") (i "s:B2"))
      (by first | mem_step | simp [l108SplitOwnMod])) hslice hsep hB2
  -- phase C and the split
  have hC := l108SplitC_meets (D := D) (c := c)
    (hown.get (n := "s:C") (b := fun i => l108SplitC (i ("m107:" ++ chE))
      (i ("out:" ++ "l108o:entry"))) (by first | mem_step | simp [l108SplitOwnMod])) hch hout
  have hC2 := l108SplitC2_meets
    (hown.get (n := "s:C2") (b := fun i => l108SplitC2 (i "s:C")) (by first | mem_step | simp [l108SplitOwnMod])) hC
  have hCM := l108SplitCM_meets hw
    (hown.get (n := "s:CM") (b := fun i => l108SplitCM (i "s:C2") (i "s:mv"))
      (by first | mem_step | simp [l108SplitOwnMod])) hC2 hmv
  have hBC := l108SplitBC_meets hw
    (hown.get (n := "s:BC") (b := fun i => l108SplitBC (i "s:B") (i "s:CM"))
      (by first | mem_step | simp [l108SplitOwnMod])) hB hCM
  exact l108Split_meets hw
    (hown.get (n := "s:split") (b := fun i => l108Split (i "s:A") (i "s:BC"))
      (by first | mem_step | simp [l108SplitOwnMod])) hA hBC

end Meets

theorem l108LibMod_noRand : l108LibMod.NoRand := by
  simp only [l108LibMod, linkProcs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    arrayMod, stackMod, Flow.flowMod, Wram.incMod, Wram.compMod, searchMod,
    List.cons_append, List.nil_append]
  wram_no_rand

theorem l108SplitOwnMod_noRand (picE chE : String) : (l108SplitOwnMod picE chE).NoRand := by
  unfold l108SplitOwnMod; wram_no_rand

theorem l108SplitMod_noRand {m107 : Module String} (picE chE : String) (h107 : m107.NoRand) :
    (l108SplitMod m107 picE chE).NoRand := by
  intro q hq idx
  simp only [l108SplitMod, linkProcs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append] at hq
  rcases hq with h | h | h | h | h
  · exact l108SplitOwnMod_noRand picE chE q h idx
  · exact renameModule_noRand _ l108LibMod_noRand q h idx
  · exact renameModule_noRand _ l108CylRaysMod_noRand q h idx
  · exact renameModule_noRand _ l108OutMod_noRand q h idx
  · exact renameModule_noRand _ h107 q h idx

end

end MinorDecomp

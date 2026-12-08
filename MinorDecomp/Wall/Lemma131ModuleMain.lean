module

public import MinorDecomp.Wall.Lemma131AlgoEntry
public import MinorDecomp.Wall.Lemma131Module
public import MinorDecomp.Wall.Lemma131ModuleHeight
public import MinorDecomp.Wall.L131CollapseAlgo
public import MinorDecomp.Drivers.Contracts
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# The contract of Lemma 13.1

This file puts the program of Lemma 13.1 (`lem:wall-state`, Section 13) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026) in one module, and proves `Lemma131Contract` from `DiskContract` (for
Claim 13.A) and a module that writes the cylinder words (`l131CylSpec`).

The module has these parts. Each part other than the first has its own prefix, so the names do
not repeat.

* `c1eOwnMod` (names `"C1e.*"`): the entry `c1eMain` and the procedures it calls, other than
  the parts below: the six numbers (`c1eConsts`, `wramPair`), the reader of the wall words
  (`c1rRead` and its helpers, `copySlice`) and the last steps (`c1eOut`, `c1eEmit`,
  `c1eStarts`);
* the top from `l131Top_algo` (prefix `"C1t."`);
* the evaluator of the six numbers from `exists_bandConst_of_computable` (prefix `"C1k."`);
* the collapse `l131CollapseMod` (prefix `"C1o."`);
* the module of the cylinder words (prefix `"C1y."`);
* the height from `l131Height_algo` (prefix `"C1h."`).

The entry meets `lemma131Spec` by `c1eMain_meets` and `c1eEntry_meets`. The main result is
`lemma131Contract_of`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The entry of the program of Lemma 13.1 and the procedures it calls, other than the top, the
evaluator, the collapse and the cylinder words. The entries of these are `"C1t." ++ eT`,
`"C1k." ++ eK`, `"C1o.l131Collapse"` and `"C1y." ++ eY`. -/
def c1eOwnMod (eT eK eY : String) : Module String :=
  ⟨[("C1e.main", fun idx => c1eMain (idx "C1e.consts") (idx "C1e.read") (idx ("C1t." ++ eT))
      (idx "C1e.out")),
    ("C1e.consts", fun idx => c1eConsts (idx "C1e.pair") (idx ("C1k." ++ eK))),
    ("C1e.pair", fun _ => wramPair),
    ("C1e.read", fun idx => c1rRead (idx "C1e.first") (idx "C1e.second") (idx "C1e.gather")),
    ("C1e.first", fun _ => c1rFirst),
    ("C1e.slot", fun _ => c1rSlot),
    ("C1e.second", fun idx => c1rSecond (idx "C1e.slot")),
    ("C1e.gather", fun idx => c1rGather (idx "C1e.copy")),
    ("C1e.copy", fun _ => WordRAM.Std.copySlice),
    ("C1e.out", fun idx => c1eOut (idx ("C1o." ++ "l131Collapse")) (idx ("C1y." ++ eY))
      (idx "C1e.emit")),
    ("C1e.emit", fun idx => c1eEmit (idx "C1e.starts") (idx "C1e.copy")),
    ("C1e.starts", fun _ => c1eStarts)]⟩

/-- The names of `c1eOwnMod`. -/
def c1eOwnNames : List String :=
  ["C1e.main", "C1e.consts", "C1e.pair", "C1e.read", "C1e.first", "C1e.slot", "C1e.second",
    "C1e.gather", "C1e.copy", "C1e.out", "C1e.emit", "C1e.starts"]

/-- The program of Lemma 13.1 as one module: `c1eOwnMod`, the top `mT`, the evaluator `mK`, the
collapse, the cylinder words `mY` and the height `mH`, each with its own prefix. -/
def c1eAllMod (eT eK eY : String) (mT mK mY mH : Module String) : Module String :=
  ⟨(c1eOwnMod eT eK eY).procs ++ (renameModule ("C1t." ++ ·) mT).procs ++
    (renameModule ("C1k." ++ ·) mK).procs ++ (renameModule ("C1o." ++ ·) l131CollapseMod).procs ++
    (renameModule ("C1y." ++ ·) mY).procs ++ (renameModule ("C1h." ++ ·) mH).procs⟩

end

/-! ## The names do not repeat -/

public theorem c1eOwnMod_noRand (eT eK eY : String) : (c1eOwnMod eT eK eY).NoRand :=
  Module.noRand_of_check fun _ => rfl

public theorem c1eOwnMod_names (eT eK eY : String) :
    (c1eOwnMod eT eK eY).names = c1eOwnNames := rfl

private theorem c1eOwnNames_nodup : c1eOwnNames.Nodup := by
  decide

private theorem c1eOwnNames_pref : ∀ y ∈ c1eOwnNames, y.toList.take 4 = "C1e.".toList := by
  decide

/-- The names of a module renamed with a prefix of four letters start with the prefix. -/
private theorem c1m_rename_pref {a : String} (ha : a.toList.length = 4) (m : Module String) :
    ∀ y ∈ (renameModule (a ++ ·) m).names, y.toList.take 4 = a.toList := by
  intro y hy
  rw [renameModule_names, List.mem_map] at hy
  obtain ⟨s, -, rfl⟩ := hy
  rw [String.toList_append]
  exact List.take_left' ha

/-- Two lists of names with no repeats, where the names of the first start with `a` and the
names of the second do not, have no repeats together. -/
private theorem c1m_nodup_append {a : String} {l r : List String} (hl : l.Nodup) (hr : r.Nodup)
    (hla : ∀ y ∈ l, y.toList.take 4 = a.toList) (hra : ∀ y ∈ r, y.toList.take 4 ≠ a.toList) :
    (l ++ r).Nodup := by
  rw [List.nodup_append]
  refine ⟨hl, hr, fun x hx y hy hxy => ?_⟩
  subst hxy
  exact hra x hy (hla x hx)

private theorem c1m_ne_of_pref {a b : String} {l : List String}
    (hl : ∀ y ∈ l, y.toList.take 4 = b.toList) (hab : b.toList ≠ a.toList) :
    ∀ y ∈ l, y.toList.take 4 ≠ a.toList :=
  fun y hy h => hab ((hl y hy).symm.trans h)

private theorem c1m_ne_append {a : String} {l r : List String}
    (hl : ∀ y ∈ l, y.toList.take 4 ≠ a.toList) (hr : ∀ y ∈ r, y.toList.take 4 ≠ a.toList) :
    ∀ y ∈ l ++ r, y.toList.take 4 ≠ a.toList := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact hl y hy
  · exact hr y hy

public theorem c1eAllMod_names (eT eK eY : String) (mT mK mY mH : Module String) :
    (c1eAllMod eT eK eY mT mK mY mH).names = c1eOwnNames ++
      ((renameModule ("C1t." ++ ·) mT).names ++ ((renameModule ("C1k." ++ ·) mK).names ++
      ((renameModule ("C1o." ++ ·) l131CollapseMod).names ++
      ((renameModule ("C1y." ++ ·) mY).names ++ (renameModule ("C1h." ++ ·) mH).names)))) := by
  rw [← c1eOwnMod_names eT eK eY]
  simp [c1eAllMod, Module.names, List.map_append]

public theorem c1eAllMod_nodup (eT eK eY : String) {mT mK mY mH : Module String}
    (hT : mT.names.Nodup) (hK : mK.names.Nodup) (hY : mY.names.Nodup) (hH : mH.names.Nodup) :
    (c1eAllMod eT eK eY mT mK mY mH).names.Nodup := by
  have inj : ∀ a : String, Function.Injective (a ++ ·) := fun a x y h => by simpa using h
  have pT := c1m_rename_pref (a := "C1t.") (by decide) mT
  have pK := c1m_rename_pref (a := "C1k.") (by decide) mK
  have pO := c1m_rename_pref (a := "C1o.") (by decide) l131CollapseMod
  have pY := c1m_rename_pref (a := "C1y.") (by decide) mY
  have pH := c1m_rename_pref (a := "C1h.") (by decide) mH
  have nT := renameModule_names_nodup (inj "C1t.") hT
  have nK := renameModule_names_nodup (inj "C1k.") hK
  have nO := renameModule_names_nodup (inj "C1o.") l131CollapseMod_names_nodup
  have nY := renameModule_names_nodup (inj "C1y.") hY
  have nH := renameModule_names_nodup (inj "C1h.") hH
  rw [c1eAllMod_names]
  refine c1m_nodup_append c1eOwnNames_nodup ?_ c1eOwnNames_pref ?_
  · refine c1m_nodup_append nT ?_ pT ?_
    · refine c1m_nodup_append nK ?_ pK ?_
      · refine c1m_nodup_append nO ?_ pO ?_
        · exact c1m_nodup_append nY nH pY (c1m_ne_of_pref pH (by decide))
        · exact c1m_ne_append (c1m_ne_of_pref pY (by decide)) (c1m_ne_of_pref pH (by decide))
      · exact c1m_ne_append (c1m_ne_of_pref pO (by decide)) (c1m_ne_append
          (c1m_ne_of_pref pY (by decide)) (c1m_ne_of_pref pH (by decide)))
    · exact c1m_ne_append (c1m_ne_of_pref pK (by decide)) (c1m_ne_append
        (c1m_ne_of_pref pO (by decide)) (c1m_ne_append (c1m_ne_of_pref pY (by decide))
          (c1m_ne_of_pref pH (by decide))))
  · exact c1m_ne_append (c1m_ne_of_pref pT (by decide)) (c1m_ne_append
      (c1m_ne_of_pref pK (by decide)) (c1m_ne_append (c1m_ne_of_pref pO (by decide))
        (c1m_ne_append (c1m_ne_of_pref pY (by decide)) (c1m_ne_of_pref pH (by decide)))))

public theorem c1eAllMod_noRand (eT eK eY : String) {mT mK mY mH : Module String}
    (hT : mT.NoRand) (hK : mK.NoRand) (hY : mY.NoRand) (hH : mH.NoRand) :
    (c1eAllMod eT eK eY mT mK mY mH).NoRand := by
  intro q hq idx
  simp only [c1eAllMod, List.mem_append] at hq
  rcases hq with ((((hq | hq) | hq) | hq) | hq) | hq
  · exact c1eOwnMod_noRand eT eK eY q hq idx
  · exact renameModule_noRand _ hT q hq idx
  · exact renameModule_noRand _ hK q hq idx
  · exact renameModule_noRand _ l131CollapseMod_noRand q hq idx
  · exact renameModule_noRand _ hY q hq idx
  · exact renameModule_noRand _ hH q hq idx

/-! ## The entry meets `lemma131Spec` -/

/-- **The entry `"C1e.main"` of `c1eAllMod` meets `lemma131Spec`**, given the top, the evaluator
of the six numbers and the cylinder words at their entries. -/
public theorem c1eAllMod_meets {w C_disk : ℕ} {T_D : ℕ → ℕ} {p : Program} {idx : String → ℕ}
    {eT eK eY : String} {mT mK mY mH : Module String}
    (hpl : (c1eAllMod eT eK eY mT mK mY mH).Placed p idx)
    (hT : ∀ idx, mT.Placed p idx → Meets w p (idx eT) (l131TopSpec w C_disk))
    (hK : ∀ idx, mK.Placed p idx → Meets w p (idx eK) (bandConstSpec w c1eConstOf T_D))
    (hY : ∀ idx, mY.Placed p idx → Meets w p (idx eY) (l131CylSpec w)) :
    Meets w p (idx "C1e.main") (MinorDecomp.lemma131Spec w (c1eC C_disk T_D)) := by
  have hpE : (c1eOwnMod eT eK eY).Placed p idx := fun n b hq => hpl n b (by first | mem_step | simp [c1eAllMod, hq])
  have hpT : (renameModule ("C1t." ++ ·) mT).Placed p idx :=
    fun n b hq => hpl n b (by first | mem_step | simp [c1eAllMod, hq])
  have hpK : (renameModule ("C1k." ++ ·) mK).Placed p idx :=
    fun n b hq => hpl n b (by first | mem_step | simp [c1eAllMod, hq])
  have hpO : (renameModule ("C1o." ++ ·) l131CollapseMod).Placed p idx :=
    fun n b hq => hpl n b (by first | mem_step | simp [c1eAllMod, hq])
  have hpY : (renameModule ("C1y." ++ ·) mY).Placed p idx :=
    fun n b hq => hpl n b (by first | mem_step | simp [c1eAllMod, hq])
  have hcopy := WordRAM.Std.copySlice_meets (w := w) (hpE.get (n := "C1e.copy")
    (b := fun _ => WordRAM.Std.copySlice) (by first | mem_step | simp [c1eOwnMod]))
  have hconsts := c1eConsts_meets (w := w) (hpE.get (n := "C1e.consts")
    (b := fun idx => c1eConsts (idx "C1e.pair") (idx ("C1k." ++ eK))) (by first | mem_step | simp [c1eOwnMod]))
    (wramPair_meets (hpE.get (n := "C1e.pair") (b := fun _ => wramPair) (by first | mem_step | simp [c1eOwnMod])))
    (hK _ (placed_of_renameModule hpK))
  have hread := c1rRead_meets (w := w) (hpE.get (n := "C1e.read")
    (b := fun idx => c1rRead (idx "C1e.first") (idx "C1e.second") (idx "C1e.gather"))
      (by first | mem_step | simp [c1eOwnMod]))
    (c1rFirst_meets (hpE.get (n := "C1e.first") (b := fun _ => c1rFirst) (by first | mem_step | simp [c1eOwnMod])))
    (c1rSecond_meets (hpE.get (n := "C1e.second") (b := fun idx => c1rSecond (idx "C1e.slot"))
      (by first | mem_step | simp [c1eOwnMod]))
      (c1rSlot_meets (hpE.get (n := "C1e.slot") (b := fun _ => c1rSlot) (by first | mem_step | simp [c1eOwnMod]))))
    (c1rGather_meets (hpE.get (n := "C1e.gather") (b := fun idx => c1rGather (idx "C1e.copy"))
      (by first | mem_step | simp [c1eOwnMod])) hcopy)
  have hemit := c1eEmit_meets (w := w) (hpE.get (n := "C1e.emit")
    (b := fun idx => c1eEmit (idx "C1e.starts") (idx "C1e.copy")) (by first | mem_step | simp [c1eOwnMod]))
    (c1eStarts_meets (hpE.get (n := "C1e.starts") (b := fun _ => c1eStarts)
      (by first | mem_step | simp [c1eOwnMod]))) hcopy
  have hout := c1eOut_meets (w := w) (hpE.get (n := "C1e.out")
    (b := fun idx => c1eOut (idx ("C1o." ++ "l131Collapse")) (idx ("C1y." ++ eY))
      (idx "C1e.emit")) (by first | mem_step | simp [c1eOwnMod]))
    (l131CollapseMod_meets (placed_of_renameModule hpO)) (hY _ (placed_of_renameModule hpY)) hemit
  have htop := l131TopB_of_meets (hT _ (placed_of_renameModule hpT))
  exact c1eEntry_meets (c1eMain_meets (hpE.get (n := "C1e.main")
    (b := fun idx => c1eMain (idx "C1e.consts") (idx "C1e.read") (idx ("C1t." ++ eT))
      (idx "C1e.out")) (by first | mem_step | simp [c1eOwnMod])) hconsts hread htop hout)

/-! ## The contract -/

/-- **`Lemma131Contract` from Claim 13.A and the cylinder words.** Given `DiskContract` (for Claim
13.A, through `l131Top_algo`) and a deterministic module whose entry writes the cylinder words
(`l131CylSpec`), the program of Lemma 13.1 meets `lemma131Spec` with the constant
`c1eC C_disk T_D`, and its height meets `wallHeightSpec` (`l131Height_algo`). -/
public theorem lemma131Contract_of (hDisk : DiskContract)
    (hCyl : ∃ (m : Module String) (entry : String), m.NoRand ∧ m.names.Nodup ∧
      entry ∈ m.names ∧ ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx entry) (l131CylSpec w)) :
    Lemma131Contract := by
  obtain ⟨C_disk, mT, eT, hTR, hTN, -, hTM⟩ := l131Top_algo hDisk
  obtain ⟨T_D, hT_D, mK, eK, hKR, hKN, -, hKM⟩ :=
    exists_bandConst_of_computable c1eConstOf_computable
  obtain ⟨mY, eY, hYR, hYN, -, hYM⟩ := hCyl
  obtain ⟨T_Q, hT_Q, mH, eH, hHR, hHN, heH, hHM⟩ := l131Height_algo
  refine ⟨c1eC C_disk T_D, T_Q, c1eC_computable C_disk hT_D, hT_Q,
    c1eAllMod eT eK eY mT mK mY mH, "C1e.main", "C1h." ++ eH,
    c1eAllMod_noRand eT eK eY hTR hKR hYR hHR, c1eAllMod_nodup eT eK eY hTN hKN hYN hHN, ?_, ?_,
    fun w p idx hpl => ⟨c1eAllMod_meets hpl (fun idx h => hTM w p idx h)
      (fun idx h => hKM w p idx h) (fun idx h => hYM w p idx h), ?_⟩⟩
  · rw [c1eAllMod_names]
    simp [c1eOwnNames]
  · rw [c1eAllMod_names]
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ ?_))))
    rw [renameModule_names]
    exact List.mem_map_of_mem heH
  · have hpH : (renameModule ("C1h." ++ ·) mH).Placed p idx :=
      fun n b hq => hpl n b (by first | mem_step | simp [c1eAllMod, hq])
    exact hHM w p _ (placed_of_renameModule hpH)

end MinorDecomp.Wall

module

public import MinorDecomp.Drivers.SmallSocietyFaceDistinct
public import MinorDecomp.Drivers.SmallSocietyPackedCells
public import MinorDecomp.Drivers.SmallSocietyOwnershipScan
public import MinorDecomp.Drivers.SmallSocietyCellLocal
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- The remaining acceptance tests after validating the node map. -/
def decodedRenditionOK (S : Society) (R : Rendition) (depth : ℕ) : Prop :=
  (∃ ho : R.outer < R.map.F, R.map.AppearsAround ⟨R.outer, ho⟩ S.sites) ∧
  packedCellsOK S.graph R.map R.cells R.center depth ∧
  (∀ (ho : R.outer < R.map.F) (hc : ∀ c ∈ R.cells, c.face < R.map.F),
    (R.markedFaces ho hc).Pairwise (fun t s => ¬ R.map.SameFace s t)) ∧
  (∀ v < S.graph.n, renditionOwnerOK R.map R.cells v 0) ∧
  (∀ e < S.graph.m, renditionOwnerOK R.map R.cells e 1)

private theorem cell_forall_of_indices {cs : List Cell} {P : Cell → Prop}
    (h : ∀ (i : ℕ) (hi : i < cs.length), P cs[i]) : ∀ c ∈ cs, P c := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  exact h i hi

/-- Validating all packed cells gives a flag index in range for every cell. -/
theorem packedCellsOK_face_bounds {G : Graph} {M : NodeMap} {cs : List Cell} {center d : ℕ}
    (h : packedCellsOK G M cs center d) : ∀ c ∈ cs, c.face < M.F :=
  cell_forall_of_indices fun i hi => ((h.2 i hi).1.2.2.2.1).choose

/-- The complete conditions for a checked map give the cylindrical rendition
alternative in Theorem 2.2, with its requested depth bound. -/
theorem decodedRenditionOK_iff {S : Society} {R : Rendition} {d : ℕ}
    (hM : R.map.IsValid) (hEuler : R.map.eulerChar = 2)
    (hLabels : ∀ v, R.map.IsNode v → v < S.graph.n) :
    decodedRenditionOK S R d ↔ R.IsRendition S ∧ R.IsCylindrical ∧ R.DepthAtMost S d := by
  classical
  constructor
  · rintro ⟨⟨ho, hOuter⟩, hPacked, hDistinct, hV, hE⟩
    have hFaceBound := packedCellsOK_face_bounds hPacked
    have hFaceSep := (R.markedFaces_pairwise_iff ho hFaceBound).mp (hDistinct ho hFaceBound)
    have hLocal : ∀ c ∈ R.cells, ValidRenditionCell S.graph R.map c :=
      cell_forall_of_indices fun i hi => (hPacked.2 i hi).1
    have hVert := (R.vertexCoverage_iff S (fun c hc => (hLocal c hc).2.2.1)).mp
      (fun v hv hn => (hV v hv).resolve_left (fun h => hn h.2))
    have hEdge : ∀ e < S.graph.m, ∃ i : Fin R.cells.length, e ∈ R.cells[i].edges ∧
        ∀ j : Fin R.cells.length, e ∈ R.cells[j].edges → j = i := by
      intro e he
      have h := (hE e he).resolve_left (by simp)
      simpa [cellMemberWords] using (cellOwners_eq_one_iff _ _ _).mp h
    refine ⟨⟨hM, hEuler, hLabels, ⟨ho, hOuter⟩, ?_, ?_, hFaceSep.2, ?_,
        hEdge, hVert.1, ?_, hVert.2⟩, ⟨hPacked.1, ?_⟩, ?_⟩
    · intro c hc
      have h := hLocal c hc
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · intro c hc h₁ _
      exact hFaceSep.1 c hc h₁
    · exact fun c hc => (hLocal c hc).2.2.2.2
    · exact cell_forall_of_indices (fun i hi => (hPacked.2 i hi).2.2.2)
    · intro i hne
      exact (hPacked.2 i i.isLt).2.1 (by simp [nonCenterBit, hne])
    · exact cell_forall_of_indices (fun i hi => (hPacked.2 i hi).2.2.1)
  · rintro ⟨hR, hCyl, hDepth⟩
    obtain ⟨_, _, _, hOuter, hLocal, hOuterSep, hCellsSep, hEs, hEOwn, hVCov, hVPort, hVShared⟩ := hR
    refine ⟨hOuter, ⟨hCyl.1, ?_⟩, ?_, ?_, ?_⟩
    · intro i hi
      have hm : R.cells[i] ∈ R.cells := List.getElem_mem hi
      have h := hLocal _ hm
      refine ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hEs _ hm⟩, ?_, hDepth _ hm, hVPort _ hm⟩
      intro hOrd
      apply hCyl.2 ⟨i, hi⟩
      intro hEq
      change i = R.center at hEq
      simp [nonCenterBit, hEq] at hOrd
    · intro ho hc
      exact (R.markedFaces_pairwise_iff ho hc).mpr ⟨fun c hc' h => hOuterSep c hc' h ho, hCellsSep⟩
    · intro v hv
      by_cases hn : R.map.IsNode v
      · exact Or.inl ⟨rfl, hn⟩
      · exact Or.inr ((R.vertexCoverage_iff S (fun c hc => (hLocal c hc).2.2.1)).mpr
          ⟨hVCov, hVShared⟩ v hv hn)
    · intro e he
      refine Or.inr ((cellOwners_eq_one_iff _ _ _).mpr ?_)
      simpa [cellMemberWords] using hEOwn e he

def renditionCellsAndFacesOK (G : Graph) (R : Rendition) (d : ℕ) : Prop :=
  packedCellsOK G R.map R.cells R.center d ∧
  ∀ (ho : R.outer < R.map.F) (hc : ∀ c ∈ R.cells, c.face < R.map.F),
    (R.markedFaces ho hc).Pairwise fun t s => ¬ R.map.SameFace s t

def renditionCellsAndFacesCost (G : Graph) (R : Rendition) (d : ℕ) : ℕ :=
  let n := (R.cells.flatMap Cell.encode).length
  let k := R.cells.length
  (packedCellBudget G R.map n d + 450) * k + 120 +
    (((95 * R.map.F + 170) * (k + 1) + 150) * (k + 1) + 60) + 170

/-- Test the cell conditions and check face separation once the flags are in range. -/
wram_def checkedRenditionCellsAndFaces (checkCells distinct : ℕ)
    (ea, m, cap, a, b, lab, F, cells, n, k, center, bound, outer, h, faceArr) {
  mem[faceArr] := outer
  localGood := checkCells(ea, m, cap, a, b, lab, F, cells, n, k, center, bound, h, faceArr + 1)
  if localGood == 0 { return 0 }
  separated := distinct(a, b, F, faceArr, k + 1)
  return separated
}

def checkedRenditionCellsAndFacesSpec (w : ℕ) : Spec (Graph × Rendition × ℕ × ℕ) where
  pre := fun (G, R, d, old) args =>
    ⨆ (ea : ℕ) (a : ℕ) (b : ℕ) (lab : ℕ) (cells : ℕ) (h : ℕ) (faceArr : ℕ),
    let words := R.cells.flatMap Cell.encode
    let M := R.map
    ⌜args = [ea, G.m, G.n, a, b, lab, M.F, cells, words.length, R.cells.length,
        R.center, d, R.outer, h, faceArr] ∧
      ea + G.m + G.m < 2 ^ w ∧ a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧ lab + M.F < 2 ^ w ∧
      cells + words.length < 2 ^ w ∧ faceArr + 1 + R.cells.length < 2 ^ w ∧
      h + words.length + cellDepthSpace G < 2 ^ w ∧
      G.n < 2 ^ w ∧ d + 1 < 2 ^ w ∧ words.length + words.length + 1 < 2 ^ w ∧ 3 < 2 ^ w ∧
      Function.Involutive M.t0 ∧ Function.Involutive M.t1 ∧ R.outer < M.F⌝ *
    Assn.list ea (edgeCells G.edges) * Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) * Assn.list lab (List.ofFn fun i => labCode (M.lab i)) *
    Assn.list cells words * Assn.block h (words.length + cellDepthSpace G) *
    (faceArr ↦ old) * Assn.block (faceArr + 1) R.cells.length * $ (renditionCellsAndFacesCost G R d : ℤ)
  post := fun (G, R, d, _) args r =>
    ⨆ (ea : ℕ) (a : ℕ) (b : ℕ) (lab : ℕ) (cells : ℕ) (h : ℕ) (faceArr : ℕ),
    let words := R.cells.flatMap Cell.encode
    let M := R.map
    ⌜args = [ea, G.m, G.n, a, b, lab, M.F, cells, words.length, R.cells.length,
        R.center, d, R.outer, h, faceArr] ∧
      r ≤ 1 ∧ (r = 1 ↔ renditionCellsAndFacesOK G R d)⌝ *
    Assn.list ea (edgeCells G.edges) * Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) * Assn.list lab (List.ofFn fun i => labCode (M.lab i)) *
    Assn.list cells words * Assn.block h (words.length + cellDepthSpace G) *
    (faceArr ↦ R.outer) * Assn.block (faceArr + 1) R.cells.length

/-- The face array keeps the outside flag at index zero, followed by the cells in order. -/
theorem Rendition.markedFaces_words (R : Rendition) (ho : R.outer < R.map.F)
    (hc : ∀ c ∈ R.cells, c.face < R.map.F) :
    (R.markedFaces ho hc).map Fin.val = R.outer :: R.cells.map Cell.face := by
  simp only [Rendition.markedFaces, List.map_cons, List.map_ofFn, Function.comp_def]
  congr 1
  apply List.ext_getElem
  · simp
  · simp

/-- Both the local cell checks and global face separation are necessary and sufficient. -/
theorem checkedRenditionCellsAndFaces_meets {w : ℕ} {p : Program} {f checkCells distinct : ℕ}
    (hp : p.procs[f]? = some (checkedRenditionCellsAndFaces checkCells distinct))
    (hCells : Meets w p checkCells (checkedPackedCellsSpec w))
    (hDistinct : Meets w p distinct (checkedDistinctFacesSpec w)) :
    Meets w p f (checkedRenditionCellsAndFacesSpec w) := by
  sep_enter ⟨G, R, d, old⟩ with he ha hb hl hcs hFaces hWork hG hd hsum hw ht0 ht1 ho
  simp only [renditionCellsAndFacesCost]
  sep_step
  sep_step from (G, R.map, R.cells, R.center, d)
  have hLocal : localGood = 1 ↔ packedCellsOK G R.map R.cells R.center d := by assumption
  have hBit : localGood ≤ 1 := by assumption
  sep_step
  · have hBad : (0 : ℕ) = 1 ↔ renditionCellsAndFacesOK G R d := by
      refine ⟨fun hh => by wr_omega, fun hh => ?_⟩
      have := hLocal.mpr hh.1
      wr_omega
    simp only [Nat.cast_add]
    sep_run
    simp only [hcond, Nat.zero_ne_one, ↓reduceIte]
    sep_entail
  · have hPacked : packedCellsOK G R.map R.cells R.center d := hLocal.mp (by wr_omega)
    have hOne : localGood = 1 := by wr_omega
    let hc := packedCellsOK_face_bounds hPacked
    let fs := R.markedFaces ho hc
    have hLen : fs.length = R.cells.length + 1 := by simp [fs, Rendition.markedFaces]
    have hList : (faceArr ↦ R.outer) * Assn.list (faceArr + 1) (R.cells.map Cell.face) =
        Assn.list faceArr (fs.map Fin.val) := by
      rw [R.markedFaces_words ho hc, Assn.list_cons]
    sep_step
    sep_apply (show (if localGood = 1 then Assn.list (faceArr + 1) (R.cells.map Cell.face)
      else Assn.block (faceArr + 1) R.cells.length) =
      Assn.list (faceArr + 1) (R.cells.map Cell.face) from ite_eq_left hOne)
    sep_apply hList
    sep_step from ⟨R.map.toMap, fs⟩
    have hSep : separated = 1 ↔ fs.Pairwise (fun t s => ¬ R.map.SameFace s t) := by assumption
    have hGood : separated = 1 ↔ renditionCellsAndFacesOK G R d := by
      refine ⟨fun h => ⟨hPacked, fun _ _ => hSep.mp h⟩, fun h => hSep.mpr (h.2 ho hc)⟩
    sep_apply hList.symm
    sep_apply Assn.list_le_block (a := faceArr + 1) (List.length_map _)
    simp only [hLen, Nat.cast_add]
    sep_run

/-- Pack the input society vertices to match the labels and check their order. -/
wram_def checkedOuterFace (pack around : ℕ) (a, b, lab, F, sites, n, face, h) {
  if face < F { skip } else { return 0 }
  packed := pack(sites, h, n)
  good := around(a, b, lab, h, F, n, face)
  return good
}

def outerFaceCost (M : NodeMap) (sites : List ℕ) : ℕ :=
  40 * sites.length + ((270 * M.F + 290) * M.F + 50) + 150

def checkedOuterFaceSpec (w : ℕ) : Spec (NodeMap × List ℕ × ℕ) where
  pre := fun (M, sites, face) args =>
    ⨆ (a : ℕ) (b : ℕ) (lab : ℕ) (s : ℕ) (h : ℕ),
    ⌜args = [a, b, lab, M.F, s, sites.length, face, h] ∧
      a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧ lab + M.F < 2 ^ w ∧
      s + sites.length < 2 ^ w ∧ h + sites.length < 2 ^ w ∧ 1 < 2 ^ w ∧
      Function.Involutive M.t0 ∧ Function.Involutive M.t1 ∧ (∀ v ∈ sites, v + 1 < 2 ^ w)⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) * Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list lab (List.ofFn fun i => labCode (M.lab i)) *
    Assn.list s sites * Assn.block h sites.length * $ (outerFaceCost M sites : ℤ)
  post := fun (M, sites, face) args r =>
    ⨆ (a : ℕ) (b : ℕ) (lab : ℕ) (s : ℕ) (h : ℕ),
    ⌜args = [a, b, lab, M.F, s, sites.length, face, h] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∃ hf : face < M.F, M.AppearsAround ⟨face, hf⟩ sites)⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) * Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list lab (List.ofFn fun i => labCode (M.lab i)) * Assn.list s sites * Assn.block h sites.length

/-- The face range and the order test together give the outer-face clause of Section 4. -/
theorem checkedOuterFace_meets {w : ℕ} {p : Program} {f pack around : ℕ}
    (hp : p.procs[f]? = some (checkedOuterFace pack around))
    (hPack : Meets w p pack (writePortCodesSpec w))
    (hAround : Meets w p around (checkedAppearsAroundSpec w)) :
    Meets w p f (checkedOuterFaceSpec w) := by
  sep_enter ⟨M, sites, face⟩
  simp only [outerFaceCost]
  sep_step
  · sep_step
    sep_apply (show Assn.block h sites.length = ⨆ ys : List ℕ,
      ⌜ys.length = sites.length⌝ * Assn.list h ys from rfl)
    sep_step from (sites, ys)
    sep_step from ⟨M, ⟨face, hcond⟩, sites⟩
    have hgood : good = 1 ↔ M.AppearsAround ⟨face, hcond⟩ sites := by assumption
    have hh : good = 1 ↔ ∃ hf : face < M.F, M.AppearsAround ⟨face, hf⟩ sites :=
      hgood.trans ⟨fun hm => ⟨hcond, hm⟩, fun ⟨_, hm⟩ => hm⟩
    sep_apply Assn.list_le_block (a := h) (List.length_map _)
    sep_run
  · have hh : (0 : ℕ) = 1 ↔ ∃ hf : face < M.F, M.AppearsAround ⟨face, hf⟩ sites :=
      ⟨fun h => (Nat.zero_ne_one h).elim, fun ⟨ht, _⟩ => (Nat.not_lt.mpr hcond ht).elim⟩
    sep_run

def decodedRenditionCost (S : Society) (R : Rendition) (d : ℕ) : ℕ :=
  outerFaceCost R.map S.sites + renditionCellsAndFacesCost S.graph R d +
    ((renditionOwnerCost R.map R.cells + 50) * S.graph.n + 65) +
    ((renditionOwnerCost R.map R.cells + 50) * S.graph.m + 65) + 400

/-- Decide the rendition and depth conditions using the checked node map. -/
wram_def checkedDecodedRendition (checkOuter checkCells owners : ℕ)
    (ea, m, cap, sites, ns, a, b, lab, F, outer, cells, n, k, center, bound, h, siteScratch, faces) {
  outerGood := checkOuter(a, b, lab, F, sites, ns, outer, siteScratch)
  if outerGood == 0 { return 0 }
  cellsGood := checkCells(ea, m, cap, a, b, lab, F, cells, n, k, center, bound, outer, h, faces)
  if cellsGood == 0 { return 0 }
  vGood := owners(lab, F, cells, n, k, cap, 0)
  eGood := owners(lab, F, cells, n, k, m, 1)
  return vGood * eGood
}

def checkedDecodedRenditionSpec (w : ℕ) : Spec (Society × Rendition × ℕ) where
  pre := fun (S, R, d) args =>
    ⨆ (ea : ℕ) (sites : ℕ) (a : ℕ) (b : ℕ) (lab : ℕ) (cells : ℕ)
    (h : ℕ) (siteScratch : ℕ) (faces : ℕ),
    let words := R.cells.flatMap Cell.encode
    let M := R.map
    ⌜args = [ea, S.graph.m, S.graph.n, sites, S.sites.length, a, b, lab, M.F, R.outer, cells, words.length,
        R.cells.length, R.center, d, h, siteScratch, faces] ∧
      ea + S.graph.m + S.graph.m < 2 ^ w ∧ sites + S.sites.length < 2 ^ w ∧
      a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧ lab + M.F < 2 ^ w ∧
      cells + words.length < 2 ^ w ∧ faces + 1 + R.cells.length < 2 ^ w ∧
      h + words.length + cellDepthSpace S.graph < 2 ^ w ∧ siteScratch + S.sites.length < 2 ^ w ∧
      S.graph.n < 2 ^ w ∧ d + 1 < 2 ^ w ∧ words.length + words.length + 1 < 2 ^ w ∧ 3 < 2 ^ w ∧
      S.IsValid ∧ M.IsValid ∧ M.eulerChar = 2 ∧ (∀ v, M.IsNode v → v < S.graph.n)⌝ *
    Assn.list ea (edgeCells S.graph.edges) * Assn.list sites S.sites *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) * Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list lab (List.ofFn fun i => labCode (M.lab i)) * Assn.list cells words *
    Assn.block h (words.length + cellDepthSpace S.graph) * Assn.block siteScratch S.sites.length *
    Assn.block faces (1 + R.cells.length) * $ (decodedRenditionCost S R d : ℤ)
  post := fun (S, R, d) args r =>
    ⨆ (ea : ℕ) (sites : ℕ) (a : ℕ) (b : ℕ) (lab : ℕ) (cells : ℕ)
    (h : ℕ) (siteScratch : ℕ) (faces : ℕ),
    let words := R.cells.flatMap Cell.encode
    let M := R.map
    ⌜args = [ea, S.graph.m, S.graph.n, sites, S.sites.length, a, b, lab, M.F, R.outer, cells, words.length,
        R.cells.length, R.center, d, h, siteScratch, faces] ∧
      r ≤ 1 ∧ (r = 1 ↔ R.IsRendition S ∧ R.IsCylindrical ∧ R.DepthAtMost S d)⌝ *
    Assn.list ea (edgeCells S.graph.edges) * Assn.list sites S.sites *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) * Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list lab (List.ofFn fun i => labCode (M.lab i)) * Assn.list cells words *
    Assn.block h (words.length + cellDepthSpace S.graph) * Assn.block siteScratch S.sites.length *
    Assn.block faces (1 + R.cells.length)

private theorem block_head_le (a n x : ℕ) :
    (a ↦ x) * Assn.block (a + 1) n ≤ Assn.block a (1 + n) :=
  (le_iSup (fun x => (a ↦ x) * Assn.block (a + 1) n) x).trans
    (by rw [Nat.add_comm 1 n, Assn.block_succ])

private theorem two_bits_correct {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) :
    u * v = 1 ↔ u = 1 ∧ v = 1 := by
  have hu' : u = 0 ∨ u = 1 := by wr_omega
  have hv' : v = 0 ∨ v = 1 := by wr_omega
  rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> decide

/-- The composed Boolean answer agrees with all three rendition predicates. -/
theorem checkedDecodedRendition_meets {w : ℕ} {p : Program} {f checkOuter checkCells owners : ℕ}
    (hp : p.procs[f]? = some (checkedDecodedRendition checkOuter checkCells owners))
    (hOuter : Meets w p checkOuter (checkedOuterFaceSpec w))
    (hCells : Meets w p checkCells (checkedRenditionCellsAndFacesSpec w))
    (hOwners : Meets w p owners (checkedRenditionOwnersSpec w)) :
    Meets w p f (checkedDecodedRenditionSpec w) := by
  sep_enter ⟨S, R, d⟩ with he hs ha hb hl hc hf hh hsites hcap hd hsum hw hS hM hEuler hLabels
  have ht0 : Function.Involutive R.map.t0 := fun t => (hM.1.2.1 t).1
  have ht1 : Function.Involutive R.map.t1 := fun t => (hM.1.2.1 t).2.1
  have hrange : ∀ v ∈ S.sites, v + 1 < 2 ^ w := fun v hv =>
    lt_of_le_of_lt (Nat.succ_le_of_lt (hS.2.2 v hv)) hcap
  have hEq := decodedRenditionOK_iff (S := S) (R := R) (d := d) hM hEuler hLabels
  simp only [decodedRenditionCost]
  sep_step from (R.map, S.sites, R.outer)
  have hOut : outerGood = 1 ↔ ∃ ho : R.outer < R.map.F,
      R.map.AppearsAround ⟨R.outer, ho⟩ S.sites := by assumption
  have hOutBit : outerGood ≤ 1 := by assumption
  sep_step
  · have hbad : (0 : ℕ) = 1 ↔ R.IsRendition S ∧ R.IsCylindrical ∧ R.DepthAtMost S d := by
      refine ⟨fun h => by wr_omega, fun h => ?_⟩
      have := hOut.mpr (hEq.mpr h).1
      wr_omega
    simp only [Nat.cast_add]
    sep_run
  · obtain ⟨ho, hoOrder⟩ := hOut.mp (by wr_omega)
    sep_step
    sep_apply (show Assn.block faces (1 + R.cells.length) =
      ⨆ x, (faces ↦ x) * Assn.block (faces + 1) R.cells.length by
        rw [Nat.add_comm, Assn.block_succ])
    sep_step from (S.graph, R, d, x)
    have hCell : cellsGood = 1 ↔ renditionCellsAndFacesOK S.graph R d := by assumption
    have hCellBit : cellsGood ≤ 1 := by assumption
    sep_apply block_head_le faces R.cells.length R.outer
    sep_step
    · have hbad : (0 : ℕ) = 1 ↔ R.IsRendition S ∧ R.IsCylindrical ∧ R.DepthAtMost S d := by
        refine ⟨fun h => by wr_omega, fun h => ?_⟩
        have hh := hEq.mpr h
        have := hCell.mpr ⟨hh.2.1, hh.2.2.1⟩
        wr_omega
      simp only [Nat.cast_add]
      sep_run
    · have hCF := hCell.mp (by wr_omega)
      sep_step
      sep_step from (R.map, R.cells, S.graph.n, (0 : ℕ))
      sep_step from (R.map, R.cells, S.graph.m, (1 : ℕ))
      have hv : vGood = 1 ↔ ∀ v < S.graph.n, renditionOwnerOK R.map R.cells v 0 := by assumption
      have hed : eGood = 1 ↔ ∀ e < S.graph.m, renditionOwnerOK R.map R.cells e 1 := by assumption
      have hvb : vGood ≤ 1 := by assumption
      have heb : eGood ≤ 1 := by assumption
      have hm : vGood * eGood ≤ 1 := Nat.mul_le_mul hvb heb
      have hGood : vGood * eGood = 1 ↔ R.IsRendition S ∧ R.IsCylindrical ∧ R.DepthAtMost S d := by
        rw [two_bits_correct hvb heb, hv, hed, ← hEq]
        exact ⟨fun h => ⟨⟨ho, hoOrder⟩, hCF.1, hCF.2, h.1, h.2⟩, fun h => h.2.2.2⟩
      simp only [Nat.cast_add]
      sep_run

end MinorDecomp

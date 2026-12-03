module

public import MinorDecomp.Nest.L107ChildCylCoreDom

/-!
# Fixed Scratch Memory Layout and Split/Merge Lemmas (`L107ChildCylLayout`)

Defines the deterministic fixed-stride scratch layout for `l107ChildCylCore` as pure functions
of `(n, m, cylLen, sphLen, nG, nV, nE, hp)`, proves that the total output + scratch footprint
fits inside `l107ChildCylCoreSpace n cylLen sphLen nG`, proves `S.graph.n ≤ cylEnc.length`, and
provides exact `Assn.free` split and `Assn.block` collapse lemmas for every stage.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

def l107CylOutCap (n cylLen sphLen nG : ℕ) : ℕ :=
  40 * (n + 1) * (cylLen + sphLen + nG + 1)

def l107CylCap (sphLen : ℕ) : ℕ :=
  3 * sphLen + 4

def l107CylSzLoad (sphLen : ℕ) : ℕ :=
  6 * sphLen + 6

def l107CylSzPeel (sphLen : ℕ) : ℕ :=
  17 * sphLen + 3

def l107CylSzSets (sphLen nV nE : ℕ) : ℕ :=
  4 * nV + 4 * nE + 2 * sphLen + 5 + l107ChildBuildSetsScratch nV nE sphLen

def l107CylSzRay (n m sphLen nE : ℕ) : ℕ :=
  (3 * n - m) * nE + l107ChildRayInnerScratch sphLen nE

def l107CylSzMaps (sphLen : ℕ) : ℕ :=
  6 * sphLen + 4 * l107CylCap sphLen + 2

def l107CylScrTotal (n m sphLen nV nE : ℕ) : ℕ :=
  l107CylSzLoad sphLen + l107CylSzPeel sphLen + l107CylSzSets sphLen nV nE +
  l107CylSzRay n m sphLen nE + l107CylSzMaps sphLen

end

public section

lemma l107CylCore_graph_n_le {S : Society} {R : Rendition} {T : TracedMap S R}
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {s : ℕ}
    {C : Fin s → Cycle} (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) :
    S.graph.n ≤ (encodeCylinder T hR arcChoice hN P).length := by
  let labs : Finset ℕ := Finset.univ.image fun z : Fin R.map.F => (R.map.lab z).getD 0
  let cverts : Finset ℕ := (R.cells.flatMap Cell.verts).toFinset
  have hsub : Finset.range S.graph.n ⊆ labs ∪ cverts := by
    intro v hv
    rw [Finset.mem_range] at hv
    rw [Finset.mem_union]
    rcases hR.2.2.2.2.2.2.2.2.2.1 v hv with ⟨z, hz⟩ | ⟨c, hc, hvc⟩
    · left; rw [Finset.mem_image]; exact ⟨z, Finset.mem_univ z, by simp [hz]⟩
    · right; rw [List.mem_toFinset, List.mem_flatMap]; exact ⟨c, hc, hvc⟩
  have hcard : S.graph.n ≤ R.map.F + (R.cells.flatMap Cell.verts).length := by
    calc S.graph.n = (Finset.range S.graph.n).card := (Finset.card_range _).symm
      _ ≤ (labs ∪ cverts).card := Finset.card_le_card hsub
      _ ≤ labs.card + cverts.card := Finset.card_union_le _ _
      _ ≤ R.map.F + (R.cells.flatMap Cell.verts).length := by
        have h1 : labs.card ≤ R.map.F := (Finset.card_image_le).trans (by simp)
        have h2 : cverts.card ≤ (R.cells.flatMap Cell.verts).length := List.toFinset_card_le _
        wr_omega
  have hcells_le : (R.cells.flatMap Cell.verts).length ≤ (R.cells.flatMap Cell.encode).length := by
    induction R.cells with
    | nil => simp
    | cons c cs ih =>
      simp only [List.flatMap_cons, List.length_append, Cell.encode, encList, List.length_cons]
      wr_omega
  have hmap_le : R.map.F ≤ R.map.encode.length := by
    rw [nodeMap_encode_eq_tables]; simp [mapT0Table_length]; wr_omega
  have hR_le : R.map.F + (R.cells.flatMap Cell.verts).length ≤ R.encode.length := by
    unfold Rendition.encode; simp only [List.length_append, List.length_cons]; wr_omega
  have h3 : 3 < (cylParts T hR arcChoice hN P).length := by rw [cylParts_length]; wr_omega
  have hpart := partStart_add_le (cylParts T hR arcChoice hN P) h3
  rw [cylParts_getD_rendition] at hpart
  change _ ≤ (encParts (cylParts T hR arcChoice hN P)).length
  wr_omega

lemma l107CylCore_space_le {n m cylLen sphLen nG nV nE : ℕ}
    (hnV : nV ≤ cylLen) (hnE : nE ≤ cylLen) :
    8 + nV + nE + nG + l107CylOutCap n cylLen sphLen nG + l107CylScrTotal n m sphLen nV nE ≤
      l107ChildCylCoreSpace n cylLen sphLen nG := by
  unfold l107CylOutCap l107CylScrTotal l107CylSzLoad l107CylSzPeel l107CylSzSets l107CylSzRay
    l107CylSzMaps l107CylCap l107ChildBuildSetsScratch l107ChildRayInnerScratch l107ChildCylCoreSpace
  have hq : 3 * n - m ≤ 3 * n := Nat.sub_le _ _
  have hqnE : (3 * n - m) * nE ≤ 3 * n * cylLen := Nat.mul_le_mul hq hnE
  have hL : cylLen + sphLen + nG + 1 ≤ (n + 1) * (cylLen + sphLen + nG + 1) :=
    Nat.le_mul_of_pos_left _ (by wr_omega)
  have hnc : n * cylLen ≤ (n + 1) * (cylLen + sphLen + nG + 1) := by wr_nlinarith
  wr_nlinarith

/-! ## Basic free/block combinators -/

lemma l107_list_free_le_block {a n : ℕ} {L : List ℕ} (h : L.length ≤ n) :
    Assn.list a L * Assn.free (a + L.length) (n - L.length) ≤ Assn.block a n := by
  calc _ ≤ Assn.block a L.length * Assn.block (a + L.length) (n - L.length) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.free_le_block _ _)
    _ = Assn.block a n := by rw [← Assn.block_add]; congr 1; wr_omega

lemma l107_block_free_le_block {a k n : ℕ} (h : k ≤ n) :
    Assn.block a k * Assn.free (a + k) (n - k) ≤ Assn.block a n := by
  calc _ ≤ Assn.block a k * Assn.block (a + k) (n - k) :=
        Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block _ _)
    _ = Assn.block a n := by rw [← Assn.block_add]; congr 1; wr_omega

/-! ## Top-level core split and merge -/

lemma l107_split_core_top (hp n m cylLen sphLen nG nV nE : ℕ)
    (hsp : 8 + nV + nE + nG + l107CylOutCap n cylLen sphLen nG +
        l107CylScrTotal n m sphLen nV nE ≤ l107ChildCylCoreSpace n cylLen sphLen nG) :
    let outCap := l107CylOutCap n cylLen sphLen nG
    let outReg := nV + nE + nG + outCap
    let bLoad := hp + 8 + outReg
    let bPeel := bLoad + l107CylSzLoad sphLen
    let bSets := bPeel + l107CylSzPeel sphLen
    let bRay := bSets + l107CylSzSets sphLen nV nE
    let bMaps := bRay + l107CylSzRay n m sphLen nE
    let tail := bMaps + l107CylSzMaps sphLen
    Assn.free hp (l107ChildCylCoreSpace n cylLen sphLen nG) =
      Assn.free hp 8 *
      Assn.free (hp + 8) outReg *
      Assn.free bLoad (l107CylSzLoad sphLen) *
      Assn.free bPeel (l107CylSzPeel sphLen) *
      Assn.free bSets (l107CylSzSets sphLen nV nE) *
      Assn.free bRay (l107CylSzRay n m sphLen nE) *
      Assn.free bMaps (l107CylSzMaps sphLen) *
      Assn.free tail (l107ChildCylCoreSpace n cylLen sphLen nG -
        (8 + outReg + l107CylScrTotal n m sphLen nV nE)) := by
  intro outCap outReg bLoad bPeel bSets bRay bMaps tail
  have hsum : l107ChildCylCoreSpace n cylLen sphLen nG =
      8 + (outReg + (l107CylSzLoad sphLen + (l107CylSzPeel sphLen +
        (l107CylSzSets sphLen nV nE + (l107CylSzRay n m sphLen nE +
          (l107CylSzMaps sphLen + (l107ChildCylCoreSpace n cylLen sphLen nG -
            (8 + outReg + l107CylScrTotal n m sphLen nV nE)))))))) := by
    dsimp only [outReg, l107CylScrTotal] at *; wr_omega
  conv_lhs => rw [hsum]
  rw [l107_free_split hp 8, l107_free_split (hp + 8) outReg,
      l107_free_split bLoad (l107CylSzLoad sphLen),
      l107_free_split bPeel (l107CylSzPeel sphLen),
      l107_free_split bSets (l107CylSzSets sphLen nV nE),
      l107_free_split bRay (l107CylSzRay n m sphLen nE),
      l107_free_split bMaps (l107CylSzMaps sphLen)]
  simp only [mul_assoc]; rfl

lemma l107_merge_core_top (hp n m cylLen sphLen nG nV nE used : ℕ)
    (hused : used ≤ 8 + nV + nE + nG + l107CylOutCap n cylLen sphLen nG)
    (hsp : 8 + nV + nE + nG + l107CylOutCap n cylLen sphLen nG +
        l107CylScrTotal n m sphLen nV nE ≤ l107ChildCylCoreSpace n cylLen sphLen nG) :
    let outCap := l107CylOutCap n cylLen sphLen nG
    let outReg := nV + nE + nG + outCap
    let bLoad := hp + 8 + outReg
    let bPeel := bLoad + l107CylSzLoad sphLen
    let bSets := bPeel + l107CylSzPeel sphLen
    let bRay := bSets + l107CylSzSets sphLen nV nE
    let bMaps := bRay + l107CylSzRay n m sphLen nE
    let tail := bMaps + l107CylSzMaps sphLen
    Assn.free (hp + used) (8 + outReg - used) *
    Assn.block bLoad (l107CylSzLoad sphLen) *
    Assn.block bPeel (l107CylSzPeel sphLen) *
    Assn.block bSets (l107CylSzSets sphLen nV nE) *
    Assn.block bRay (l107CylSzRay n m sphLen nE) *
    Assn.block bMaps (l107CylSzMaps sphLen) *
    Assn.free tail (l107ChildCylCoreSpace n cylLen sphLen nG -
      (8 + outReg + l107CylScrTotal n m sphLen nV nE)) ≤
    Assn.block (hp + used) (l107ChildCylCoreSpace n cylLen sphLen nG - used) := by
  intro outCap outReg bLoad bPeel bSets bRay bMaps tail
  have h1 : Assn.free (hp + used) (8 + outReg - used) ≤ Assn.block (hp + used) (8 + outReg - used) :=
    Assn.free_le_block _ _
  have h2 : Assn.free tail (l107ChildCylCoreSpace n cylLen sphLen nG -
        (8 + outReg + l107CylScrTotal n m sphLen nV nE)) ≤
      Assn.block tail (l107ChildCylCoreSpace n cylLen sphLen nG -
        (8 + outReg + l107CylScrTotal n m sphLen nV nE)) :=
    Assn.free_le_block _ _
  calc _ ≤ Assn.block (hp + used) (8 + outReg - used) *
        Assn.block bLoad (l107CylSzLoad sphLen) *
        Assn.block bPeel (l107CylSzPeel sphLen) *
        Assn.block bSets (l107CylSzSets sphLen nV nE) *
        Assn.block bRay (l107CylSzRay n m sphLen nE) *
        Assn.block bMaps (l107CylSzMaps sphLen) *
        Assn.block tail (l107ChildCylCoreSpace n cylLen sphLen nG -
          (8 + outReg + l107CylScrTotal n m sphLen nV nE)) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 le_rfl) le_rfl)
          le_rfl) le_rfl) le_rfl) h2
    _ = Assn.block (hp + used) (l107ChildCylCoreSpace n cylLen sphLen nG - used) := by
      have ha1 : bLoad = hp + used + (8 + outReg - used) := by dsimp only [bLoad, outReg] at *; wr_omega
      rw [ha1, l107_block_merge,
        show bPeel = hp + used + ((8 + outReg - used) + l107CylSzLoad sphLen) by dsimp only [bPeel, bLoad, outReg] at *; wr_omega,
        l107_block_merge,
        show bSets = hp + used + ((8 + outReg - used) + l107CylSzLoad sphLen + l107CylSzPeel sphLen) by dsimp only [bSets, bPeel, bLoad, outReg] at *; wr_omega,
        l107_block_merge,
        show bRay = hp + used + ((8 + outReg - used) + l107CylSzLoad sphLen + l107CylSzPeel sphLen + l107CylSzSets sphLen nV nE) by dsimp only [bRay, bSets, bPeel, bLoad, outReg] at *; wr_omega,
        l107_block_merge,
        show bMaps = hp + used + ((8 + outReg - used) + l107CylSzLoad sphLen + l107CylSzPeel sphLen + l107CylSzSets sphLen nV nE + l107CylSzRay n m sphLen nE) by dsimp only [bMaps, bRay, bSets, bPeel, bLoad, outReg] at *; wr_omega,
        l107_block_merge,
        show tail = hp + used + ((8 + outReg - used) + l107CylSzLoad sphLen + l107CylSzPeel sphLen + l107CylSzSets sphLen nV nE + l107CylSzRay n m sphLen nE + l107CylSzMaps sphLen) by dsimp only [tail, bMaps, bRay, bSets, bPeel, bLoad, outReg] at *; wr_omega,
        l107_block_merge]
      congr 1; dsimp only [outReg, l107CylScrTotal] at *; wr_omega

/-! ## Per-phase `Assn.free` splits and `Assn.block` merges -/

lemma l107_split_load (b sphLen : ℕ) :
    Assn.free b (l107CylSzLoad sphLen) =
      Assn.free b sphLen * Assn.free (b + sphLen) sphLen *
      Assn.free (b + 2 * sphLen) sphLen * Assn.free (b + 3 * sphLen) sphLen *
      Assn.free (b + 4 * sphLen) sphLen * Assn.free (b + 5 * sphLen) sphLen *
      Assn.free (b + 6 * sphLen) 6 := by
  have h : l107CylSzLoad sphLen = sphLen + (sphLen + (sphLen + (sphLen + (sphLen + (sphLen + 6))))) := by
    unfold l107CylSzLoad; wr_omega
  rw [h, l107_free_split b sphLen, l107_free_split (b + sphLen) sphLen,
      l107_free_split (b + sphLen + sphLen) sphLen,
      l107_free_split (b + sphLen + sphLen + sphLen) sphLen,
      l107_free_split (b + sphLen + sphLen + sphLen + sphLen) sphLen,
      l107_free_split (b + sphLen + sphLen + sphLen + sphLen + sphLen) sphLen]
  have h2 : b + sphLen + sphLen = b + 2 * sphLen := by wr_omega
  have h3 : b + 2 * sphLen + sphLen = b + 3 * sphLen := by wr_omega
  have h4 : b + 3 * sphLen + sphLen = b + 4 * sphLen := by wr_omega
  have h5 : b + 4 * sphLen + sphLen = b + 5 * sphLen := by wr_omega
  have h6 : b + 5 * sphLen + sphLen = b + 6 * sphLen := by wr_omega
  rw [h2, h3, h4, h5, h6]; simp only [mul_assoc]

lemma l107_merge_load (b sphLen : ℕ) :
    Assn.block b sphLen * Assn.block (b + sphLen) sphLen *
    Assn.block (b + 2 * sphLen) sphLen * Assn.block (b + 3 * sphLen) sphLen *
    Assn.block (b + 4 * sphLen) sphLen * Assn.block (b + 5 * sphLen) sphLen *
    Assn.block (b + 6 * sphLen) 6 = Assn.block b (l107CylSzLoad sphLen) := by
  rw [l107_block_merge,
      show b + 2 * sphLen = b + (sphLen + sphLen) by wr_omega, l107_block_merge,
      show b + 3 * sphLen = b + (sphLen + sphLen + sphLen) by wr_omega, l107_block_merge,
      show b + 4 * sphLen = b + (sphLen + sphLen + sphLen + sphLen) by wr_omega, l107_block_merge,
      show b + 5 * sphLen = b + (sphLen + sphLen + sphLen + sphLen + sphLen) by wr_omega, l107_block_merge,
      show b + 6 * sphLen = b + (sphLen + sphLen + sphLen + sphLen + sphLen + sphLen) by wr_omega, l107_block_merge]
  congr 1; unfold l107CylSzLoad; wr_omega

lemma l107_split_peel (b sphLen : ℕ) :
    Assn.free b (l107CylSzPeel sphLen) =
      Assn.free b sphLen * Assn.free (b + sphLen) sphLen *
      Assn.free (b + 2 * sphLen) sphLen * Assn.free (b + 3 * sphLen) sphLen *
      Assn.free (b + 4 * sphLen) sphLen * Assn.free (b + 5 * sphLen) sphLen *
      Assn.free (b + 6 * sphLen) sphLen * Assn.free (b + 7 * sphLen) 3 *
      Assn.free (b + 7 * sphLen + 3) (10 * sphLen) := by
  have h : l107CylSzPeel sphLen = sphLen + (sphLen + (sphLen + (sphLen + (sphLen + (sphLen + (sphLen + (3 + 10 * sphLen))))))) := by
    unfold l107CylSzPeel; wr_omega
  rw [h, l107_free_split b sphLen, l107_free_split (b + sphLen) sphLen,
      l107_free_split (b + sphLen + sphLen) sphLen,
      l107_free_split (b + sphLen + sphLen + sphLen) sphLen,
      l107_free_split (b + sphLen + sphLen + sphLen + sphLen) sphLen,
      l107_free_split (b + sphLen + sphLen + sphLen + sphLen + sphLen) sphLen,
      l107_free_split (b + sphLen + sphLen + sphLen + sphLen + sphLen + sphLen) sphLen,
      l107_free_split (b + sphLen + sphLen + sphLen + sphLen + sphLen + sphLen + sphLen) 3]
  have h2 : b + sphLen + sphLen = b + 2 * sphLen := by wr_omega
  have h3 : b + 2 * sphLen + sphLen = b + 3 * sphLen := by wr_omega
  have h4 : b + 3 * sphLen + sphLen = b + 4 * sphLen := by wr_omega
  have h5 : b + 4 * sphLen + sphLen = b + 5 * sphLen := by wr_omega
  have h6 : b + 5 * sphLen + sphLen = b + 6 * sphLen := by wr_omega
  have h7 : b + 6 * sphLen + sphLen = b + 7 * sphLen := by wr_omega
  rw [h2, h3, h4, h5, h6, h7]; simp only [mul_assoc]

lemma l107_merge_peel (b sphLen : ℕ) :
    Assn.block b sphLen * Assn.block (b + sphLen) sphLen *
    Assn.block (b + 2 * sphLen) sphLen * Assn.block (b + 3 * sphLen) sphLen *
    Assn.block (b + 4 * sphLen) sphLen * Assn.block (b + 5 * sphLen) sphLen *
    Assn.block (b + 6 * sphLen) sphLen * Assn.block (b + 7 * sphLen) 3 *
    Assn.block (b + 7 * sphLen + 3) (10 * sphLen) = Assn.block b (l107CylSzPeel sphLen) := by
  have m1 : Assn.block b sphLen * Assn.block (b + sphLen) sphLen = Assn.block b (2 * sphLen) := by
    rw [l107_block_merge]; congr 1; wr_omega
  have m2 : Assn.block b (2 * sphLen) * Assn.block (b + 2 * sphLen) sphLen = Assn.block b (3 * sphLen) := by
    rw [l107_block_merge]; congr 1; wr_omega
  have m3 : Assn.block b (3 * sphLen) * Assn.block (b + 3 * sphLen) sphLen = Assn.block b (4 * sphLen) := by
    rw [l107_block_merge]; congr 1; wr_omega
  have m4 : Assn.block b (4 * sphLen) * Assn.block (b + 4 * sphLen) sphLen = Assn.block b (5 * sphLen) := by
    rw [l107_block_merge]; congr 1; wr_omega
  have m5 : Assn.block b (5 * sphLen) * Assn.block (b + 5 * sphLen) sphLen = Assn.block b (6 * sphLen) := by
    rw [l107_block_merge]; congr 1; wr_omega
  have m6 : Assn.block b (6 * sphLen) * Assn.block (b + 6 * sphLen) sphLen = Assn.block b (7 * sphLen) := by
    rw [l107_block_merge]; congr 1; wr_omega
  have m7 : Assn.block b (7 * sphLen) * Assn.block (b + 7 * sphLen) 3 = Assn.block b (7 * sphLen + 3) := by
    rw [l107_block_merge]
  rw [m1, m2, m3, m4, m5, m6, m7,
      show b + 7 * sphLen + 3 = b + (7 * sphLen + 3) by wr_omega, l107_block_merge]
  congr 1; unfold l107CylSzPeel; wr_omega

lemma l107_split_sets (b sphLen nV nE : ℕ) :
    Assn.free b (l107CylSzSets sphLen nV nE) =
      Assn.free b nV * Assn.free (b + nV) nE *
      Assn.free (b + nV + nE) nV * Assn.free (b + 2 * nV + nE) nE *
      Assn.free (b + 2 * nV + 2 * nE) nV * Assn.free (b + 3 * nV + 2 * nE) nE *
      Assn.free (b + 3 * nV + 3 * nE) nE * Assn.free (b + 3 * nV + 4 * nE) nV *
      Assn.free (b + 4 * nV + 4 * nE) sphLen * Assn.free (b + 4 * nV + 4 * nE + sphLen) sphLen *
      Assn.free (b + 4 * nV + 4 * nE + 2 * sphLen) 5 *
      Assn.free (b + 4 * nV + 4 * nE + 2 * sphLen + 5) (l107ChildBuildSetsScratch nV nE sphLen) := by
  have h : l107CylSzSets sphLen nV nE =
      nV + (nE + (nV + (nE + (nV + (nE + (nE + (nV + (sphLen + (sphLen + (5 + l107ChildBuildSetsScratch nV nE sphLen)))))))))) := by
    unfold l107CylSzSets; wr_omega
  rw [h, l107_free_split b nV, l107_free_split (b + nV) nE,
      l107_free_split (b + nV + nE) nV,
      l107_free_split (b + nV + nE + nV) nE,
      l107_free_split (b + nV + nE + nV + nE) nV,
      l107_free_split (b + nV + nE + nV + nE + nV) nE,
      l107_free_split (b + nV + nE + nV + nE + nV + nE) nE,
      l107_free_split (b + nV + nE + nV + nE + nV + nE + nE) nV,
      l107_free_split (b + nV + nE + nV + nE + nV + nE + nE + nV) sphLen,
      l107_free_split (b + nV + nE + nV + nE + nV + nE + nE + nV + sphLen) sphLen,
      l107_free_split (b + nV + nE + nV + nE + nV + nE + nE + nV + sphLen + sphLen) 5]
  have e1 : b + nV + nE + nV = b + 2 * nV + nE := by wr_omega
  have e2 : b + 2 * nV + nE + nE = b + 2 * nV + 2 * nE := by wr_omega
  have e3 : b + 2 * nV + 2 * nE + nV = b + 3 * nV + 2 * nE := by wr_omega
  have e4 : b + 3 * nV + 2 * nE + nE = b + 3 * nV + 3 * nE := by wr_omega
  have e5 : b + 3 * nV + 3 * nE + nE = b + 3 * nV + 4 * nE := by wr_omega
  have e6 : b + 3 * nV + 4 * nE + nV = b + 4 * nV + 4 * nE := by wr_omega
  have e7 : b + 4 * nV + 4 * nE + sphLen + sphLen = b + 4 * nV + 4 * nE + 2 * sphLen := by wr_omega
  rw [e1, e2, e3, e4, e5, e6, e7]; simp only [mul_assoc]

lemma l107_merge_sets (b sphLen nV nE : ℕ) :
    Assn.block b nV * Assn.block (b + nV) nE *
    Assn.block (b + nV + nE) nV * Assn.block (b + 2 * nV + nE) nE *
    Assn.block (b + 2 * nV + 2 * nE) nV * Assn.block (b + 3 * nV + 2 * nE) nE *
    Assn.block (b + 3 * nV + 3 * nE) nE * Assn.block (b + 3 * nV + 4 * nE) nV *
    Assn.block (b + 4 * nV + 4 * nE) sphLen * Assn.block (b + 4 * nV + 4 * nE + sphLen) sphLen *
    Assn.block (b + 4 * nV + 4 * nE + 2 * sphLen) 5 *
    Assn.block (b + 4 * nV + 4 * nE + 2 * sphLen + 5) (l107ChildBuildSetsScratch nV nE sphLen) =
      Assn.block b (l107CylSzSets sphLen nV nE) := by
  have m1 : Assn.block b nV * Assn.block (b + nV) nE = Assn.block b (nV + nE) := l107_block_merge
  have m2 : Assn.block b (nV + nE) * Assn.block (b + nV + nE) nV = Assn.block b (2 * nV + nE) := by
    rw [show b + nV + nE = b + (nV + nE) by wr_omega, l107_block_merge]; congr 1; wr_omega
  have m3 : Assn.block b (2 * nV + nE) * Assn.block (b + 2 * nV + nE) nE = Assn.block b (2 * nV + 2 * nE) := by
    rw [show b + 2 * nV + nE = b + (2 * nV + nE) by wr_omega, l107_block_merge]; congr 1; wr_omega
  have m4 : Assn.block b (2 * nV + 2 * nE) * Assn.block (b + 2 * nV + 2 * nE) nV = Assn.block b (3 * nV + 2 * nE) := by
    rw [show b + 2 * nV + 2 * nE = b + (2 * nV + 2 * nE) by wr_omega, l107_block_merge]; congr 1; wr_omega
  have m5 : Assn.block b (3 * nV + 2 * nE) * Assn.block (b + 3 * nV + 2 * nE) nE = Assn.block b (3 * nV + 3 * nE) := by
    rw [show b + 3 * nV + 2 * nE = b + (3 * nV + 2 * nE) by wr_omega, l107_block_merge]; congr 1; wr_omega
  have m6 : Assn.block b (3 * nV + 3 * nE) * Assn.block (b + 3 * nV + 3 * nE) nE = Assn.block b (3 * nV + 4 * nE) := by
    rw [show b + 3 * nV + 3 * nE = b + (3 * nV + 3 * nE) by wr_omega, l107_block_merge]; congr 1; wr_omega
  have m7 : Assn.block b (3 * nV + 4 * nE) * Assn.block (b + 3 * nV + 4 * nE) nV = Assn.block b (4 * nV + 4 * nE) := by
    rw [show b + 3 * nV + 4 * nE = b + (3 * nV + 4 * nE) by wr_omega, l107_block_merge]; congr 1; wr_omega
  have m8 : Assn.block b (4 * nV + 4 * nE) * Assn.block (b + 4 * nV + 4 * nE) sphLen = Assn.block b (4 * nV + 4 * nE + sphLen) := by
    rw [show b + 4 * nV + 4 * nE = b + (4 * nV + 4 * nE) by wr_omega, l107_block_merge]
  have m9 : Assn.block b (4 * nV + 4 * nE + sphLen) * Assn.block (b + 4 * nV + 4 * nE + sphLen) sphLen = Assn.block b (4 * nV + 4 * nE + 2 * sphLen) := by
    rw [show b + 4 * nV + 4 * nE + sphLen = b + (4 * nV + 4 * nE + sphLen) by wr_omega, l107_block_merge]; congr 1; wr_omega
  have m10 : Assn.block b (4 * nV + 4 * nE + 2 * sphLen) * Assn.block (b + 4 * nV + 4 * nE + 2 * sphLen) 5 = Assn.block b (4 * nV + 4 * nE + 2 * sphLen + 5) := by
    rw [show b + 4 * nV + 4 * nE + 2 * sphLen = b + (4 * nV + 4 * nE + 2 * sphLen) by wr_omega, l107_block_merge]
  rw [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10,
      show b + 4 * nV + 4 * nE + 2 * sphLen + 5 = b + (4 * nV + 4 * nE + 2 * sphLen + 5) by wr_omega, l107_block_merge]
  rfl

lemma l107_split_ray (b n m sphLen nE : ℕ) :
    Assn.free b (l107CylSzRay n m sphLen nE) =
      Assn.free b ((3 * n - m) * nE) *
      Assn.free (b + (3 * n - m) * nE) (l107ChildRayInnerScratch sphLen nE) :=
  l107_free_split b ((3 * n - m) * nE) (l107ChildRayInnerScratch sphLen nE)

lemma l107_merge_ray (b n m sphLen nE : ℕ) :
    Assn.block b ((3 * n - m) * nE) *
    Assn.block (b + (3 * n - m) * nE) (l107ChildRayInnerScratch sphLen nE) =
      Assn.block b (l107CylSzRay n m sphLen nE) :=
  l107_block_merge

lemma l107_split_maps (b sphLen : ℕ) :
    let cap := l107CylCap sphLen
    Assn.free b (l107CylSzMaps sphLen) =
      Assn.free b sphLen * Assn.free (b + sphLen) sphLen *
      Assn.free (b + 2 * sphLen) sphLen *
      Assn.free (b + 3 * sphLen) cap * Assn.free (b + 3 * sphLen + cap) cap *
      Assn.free (b + 3 * sphLen + 2 * cap) cap * Assn.free (b + 3 * sphLen + 3 * cap) cap *
      Assn.free (b + 3 * sphLen + 4 * cap) sphLen *
      Assn.free (b + 4 * sphLen + 4 * cap) sphLen *
      Assn.free (b + 5 * sphLen + 4 * cap) sphLen *
      Assn.free (b + 6 * sphLen + 4 * cap) 2 := by
  intro cap
  have h : l107CylSzMaps sphLen =
      sphLen + (sphLen + (sphLen + (cap + (cap + (cap + (cap + (sphLen + (sphLen + (sphLen + 2))))))))) := by
    unfold l107CylSzMaps; dsimp only [cap]; wr_omega
  rw [h, l107_free_split b sphLen, l107_free_split (b + sphLen) sphLen,
      l107_free_split (b + sphLen + sphLen) sphLen,
      l107_free_split (b + sphLen + sphLen + sphLen) cap,
      l107_free_split (b + sphLen + sphLen + sphLen + cap) cap,
      l107_free_split (b + sphLen + sphLen + sphLen + cap + cap) cap,
      l107_free_split (b + sphLen + sphLen + sphLen + cap + cap + cap) cap,
      l107_free_split (b + sphLen + sphLen + sphLen + cap + cap + cap + cap) sphLen,
      l107_free_split (b + sphLen + sphLen + sphLen + cap + cap + cap + cap + sphLen) sphLen,
      l107_free_split (b + sphLen + sphLen + sphLen + cap + cap + cap + cap + sphLen + sphLen) sphLen]
  have e1 : b + sphLen + sphLen = b + 2 * sphLen := by wr_omega
  have e2 : b + sphLen + sphLen + sphLen = b + 3 * sphLen := by wr_omega
  have e3 : b + 3 * sphLen + cap + cap = b + 3 * sphLen + 2 * cap := by wr_omega
  have e4 : b + 3 * sphLen + 2 * cap + cap = b + 3 * sphLen + 3 * cap := by wr_omega
  have e5 : b + 3 * sphLen + 3 * cap + cap = b + 3 * sphLen + 4 * cap := by wr_omega
  have e6 : b + 3 * sphLen + 4 * cap + sphLen = b + 4 * sphLen + 4 * cap := by wr_omega
  have e7 : b + 4 * sphLen + 4 * cap + sphLen = b + 5 * sphLen + 4 * cap := by wr_omega
  have e8 : b + 5 * sphLen + 4 * cap + sphLen = b + 6 * sphLen + 4 * cap := by wr_omega
  rw [e2, e1, e3, e4, e5, e6, e7, e8]; simp only [mul_assoc]

lemma l107_merge_maps (b sphLen : ℕ) :
    let cap := l107CylCap sphLen
    Assn.block b sphLen * Assn.block (b + sphLen) sphLen *
    Assn.block (b + 2 * sphLen) sphLen *
    Assn.block (b + 3 * sphLen) cap * Assn.block (b + 3 * sphLen + cap) cap *
    Assn.block (b + 3 * sphLen + 2 * cap) cap * Assn.block (b + 3 * sphLen + 3 * cap) cap *
    Assn.block (b + 3 * sphLen + 4 * cap) sphLen *
    Assn.block (b + 4 * sphLen + 4 * cap) sphLen *
    Assn.block (b + 5 * sphLen + 4 * cap) sphLen *
    Assn.block (b + 6 * sphLen + 4 * cap) 2 = Assn.block b (l107CylSzMaps sphLen) := by
  intro cap
  have m1 : Assn.block b sphLen * Assn.block (b + sphLen) sphLen = Assn.block b (2 * sphLen) := by
    rw [l107_block_merge]; congr 1; wr_omega
  have m2 : Assn.block b (2 * sphLen) * Assn.block (b + 2 * sphLen) sphLen = Assn.block b (3 * sphLen) := by
    rw [l107_block_merge]; congr 1; wr_omega
  have m3 : Assn.block b (3 * sphLen) * Assn.block (b + 3 * sphLen) cap = Assn.block b (3 * sphLen + cap) := by
    rw [l107_block_merge]
  have m4 : Assn.block b (3 * sphLen + cap) * Assn.block (b + 3 * sphLen + cap) cap = Assn.block b (3 * sphLen + 2 * cap) := by
    rw [show b + 3 * sphLen + cap = b + (3 * sphLen + cap) by wr_omega, l107_block_merge]; congr 1; wr_omega
  have m5 : Assn.block b (3 * sphLen + 2 * cap) * Assn.block (b + 3 * sphLen + 2 * cap) cap = Assn.block b (3 * sphLen + 3 * cap) := by
    rw [show b + 3 * sphLen + 2 * cap = b + (3 * sphLen + 2 * cap) by wr_omega, l107_block_merge]; congr 1; wr_omega
  have m6 : Assn.block b (3 * sphLen + 3 * cap) * Assn.block (b + 3 * sphLen + 3 * cap) cap = Assn.block b (3 * sphLen + 4 * cap) := by
    rw [show b + 3 * sphLen + 3 * cap = b + (3 * sphLen + 3 * cap) by wr_omega, l107_block_merge]; congr 1; wr_omega
  have m7 : Assn.block b (3 * sphLen + 4 * cap) * Assn.block (b + 3 * sphLen + 4 * cap) sphLen = Assn.block b (4 * sphLen + 4 * cap) := by
    rw [show b + 3 * sphLen + 4 * cap = b + (3 * sphLen + 4 * cap) by wr_omega, l107_block_merge]; congr 1; wr_omega
  have m8 : Assn.block b (4 * sphLen + 4 * cap) * Assn.block (b + 4 * sphLen + 4 * cap) sphLen = Assn.block b (5 * sphLen + 4 * cap) := by
    rw [show b + 4 * sphLen + 4 * cap = b + (4 * sphLen + 4 * cap) by wr_omega, l107_block_merge]; congr 1; wr_omega
  have m9 : Assn.block b (5 * sphLen + 4 * cap) * Assn.block (b + 5 * sphLen + 4 * cap) sphLen = Assn.block b (6 * sphLen + 4 * cap) := by
    rw [show b + 5 * sphLen + 4 * cap = b + (5 * sphLen + 4 * cap) by wr_omega, l107_block_merge]; congr 1; wr_omega
  rw [m1, m2, m3, m4, m5, m6, m7, m8, m9,
      show b + 6 * sphLen + 4 * cap = b + (6 * sphLen + 4 * cap) by wr_omega, l107_block_merge]
  rfl

end

end MinorDecomp

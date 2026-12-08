module

public import MinorDecomp.Nest.L107ChildCylCoreDom
import MinorDecomp.Wram.BlockLayout
import MinorDecomp.Wram.FastArithHook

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
    Assn.list a L * Assn.free (a + L.length) (n - L.length) ≤ Assn.block a n :=
  Wram.list_free_le_block h

lemma l107_block_free_le_block {a k n : ℕ} (h : k ≤ n) :
    Assn.block a k * Assn.free (a + k) (n - k) ≤ Assn.block a n :=
  Wram.block_free_le_block h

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
  dsimp only [outReg, l107CylScrTotal] at hsp ⊢
  free_split_chain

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
  calc _ ≤ Assn.block (hp + used) (8 + outReg - used) *
        Assn.block bLoad (l107CylSzLoad sphLen) *
        Assn.block bPeel (l107CylSzPeel sphLen) *
        Assn.block bSets (l107CylSzSets sphLen nV nE) *
        Assn.block bRay (l107CylSzRay n m sphLen nE) *
        Assn.block bMaps (l107CylSzMaps sphLen) *
        Assn.block tail (l107ChildCylCoreSpace n cylLen sphLen nG -
          (8 + outReg + l107CylScrTotal n m sphLen nV nE)) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.free_le_block _ _) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) (Assn.free_le_block _ _)
    _ = Assn.block (hp + used) (l107ChildCylCoreSpace n cylLen sphLen nG - used) := by
      dsimp only [outReg, l107CylScrTotal] at hused hsp ⊢
      block_merge_chain

/-! ## Per-phase `Assn.free` splits and `Assn.block` merges -/

lemma l107_split_load (b sphLen : ℕ) :
    Assn.free b (l107CylSzLoad sphLen) =
      Assn.free b sphLen * Assn.free (b + sphLen) sphLen *
      Assn.free (b + 2 * sphLen) sphLen * Assn.free (b + 3 * sphLen) sphLen *
      Assn.free (b + 4 * sphLen) sphLen * Assn.free (b + 5 * sphLen) sphLen *
      Assn.free (b + 6 * sphLen) 6 := by
  unfold l107CylSzLoad; free_split_chain

lemma l107_merge_load (b sphLen : ℕ) :
    Assn.block b sphLen * Assn.block (b + sphLen) sphLen *
    Assn.block (b + 2 * sphLen) sphLen * Assn.block (b + 3 * sphLen) sphLen *
    Assn.block (b + 4 * sphLen) sphLen * Assn.block (b + 5 * sphLen) sphLen *
    Assn.block (b + 6 * sphLen) 6 = Assn.block b (l107CylSzLoad sphLen) := by
  unfold l107CylSzLoad; block_merge_chain

lemma l107_split_peel (b sphLen : ℕ) :
    Assn.free b (l107CylSzPeel sphLen) =
      Assn.free b sphLen * Assn.free (b + sphLen) sphLen *
      Assn.free (b + 2 * sphLen) sphLen * Assn.free (b + 3 * sphLen) sphLen *
      Assn.free (b + 4 * sphLen) sphLen * Assn.free (b + 5 * sphLen) sphLen *
      Assn.free (b + 6 * sphLen) sphLen * Assn.free (b + 7 * sphLen) 3 *
      Assn.free (b + 7 * sphLen + 3) (10 * sphLen) := by
  unfold l107CylSzPeel; free_split_chain

lemma l107_merge_peel (b sphLen : ℕ) :
    Assn.block b sphLen * Assn.block (b + sphLen) sphLen *
    Assn.block (b + 2 * sphLen) sphLen * Assn.block (b + 3 * sphLen) sphLen *
    Assn.block (b + 4 * sphLen) sphLen * Assn.block (b + 5 * sphLen) sphLen *
    Assn.block (b + 6 * sphLen) sphLen * Assn.block (b + 7 * sphLen) 3 *
    Assn.block (b + 7 * sphLen + 3) (10 * sphLen) = Assn.block b (l107CylSzPeel sphLen) := by
  unfold l107CylSzPeel; block_merge_chain

lemma l107_split_sets (b sphLen nV nE : ℕ) :
    Assn.free b (l107CylSzSets sphLen nV nE) =
      Assn.free b nV * Assn.free (b + nV) nE *
      Assn.free (b + nV + nE) nV * Assn.free (b + 2 * nV + nE) nE *
      Assn.free (b + 2 * nV + 2 * nE) nV * Assn.free (b + 3 * nV + 2 * nE) nE *
      Assn.free (b + 3 * nV + 3 * nE) nE * Assn.free (b + 3 * nV + 4 * nE) nV *
      Assn.free (b + 4 * nV + 4 * nE) sphLen * Assn.free (b + 4 * nV + 4 * nE + sphLen) sphLen *
      Assn.free (b + 4 * nV + 4 * nE + 2 * sphLen) 5 *
      Assn.free (b + 4 * nV + 4 * nE + 2 * sphLen + 5) (l107ChildBuildSetsScratch nV nE sphLen) := by
  unfold l107CylSzSets; free_split_chain

lemma l107_merge_sets (b sphLen nV nE : ℕ) :
    Assn.block b nV * Assn.block (b + nV) nE *
    Assn.block (b + nV + nE) nV * Assn.block (b + 2 * nV + nE) nE *
    Assn.block (b + 2 * nV + 2 * nE) nV * Assn.block (b + 3 * nV + 2 * nE) nE *
    Assn.block (b + 3 * nV + 3 * nE) nE * Assn.block (b + 3 * nV + 4 * nE) nV *
    Assn.block (b + 4 * nV + 4 * nE) sphLen * Assn.block (b + 4 * nV + 4 * nE + sphLen) sphLen *
    Assn.block (b + 4 * nV + 4 * nE + 2 * sphLen) 5 *
    Assn.block (b + 4 * nV + 4 * nE + 2 * sphLen + 5) (l107ChildBuildSetsScratch nV nE sphLen) =
      Assn.block b (l107CylSzSets sphLen nV nE) := by
  unfold l107CylSzSets; block_merge_chain

lemma l107_split_ray (b n m sphLen nE : ℕ) :
    Assn.free b (l107CylSzRay n m sphLen nE) =
      Assn.free b ((3 * n - m) * nE) *
      Assn.free (b + (3 * n - m) * nE) (l107ChildRayInnerScratch sphLen nE) := by
  unfold l107CylSzRay; free_split_chain

lemma l107_merge_ray (b n m sphLen nE : ℕ) :
    Assn.block b ((3 * n - m) * nE) *
    Assn.block (b + (3 * n - m) * nE) (l107ChildRayInnerScratch sphLen nE) =
      Assn.block b (l107CylSzRay n m sphLen nE) := by
  unfold l107CylSzRay; block_merge_chain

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
  intro cap; unfold l107CylSzMaps; free_split_chain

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
  intro cap; unfold l107CylSzMaps; block_merge_chain

end

end MinorDecomp

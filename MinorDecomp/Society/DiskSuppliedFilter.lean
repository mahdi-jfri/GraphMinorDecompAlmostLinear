module

public import MinorDecomp.Society.DiskSuppliedDefs
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.3 (`Disk`, supplied `B`) — `Option`-indexed view of `planarityAndFilterSpec`

This file lifts the branch existential `⨆ P_0 R_rot kept eIdx` out of the `if` in
`planarityAndFilterSpec` into an `Option PlanFiltData` postcondition (`planarityAndFilterOptSpec`)
and proves `planarityAndFilter_to_opt`, allowing callers to unpack both branches via `sep_step`
without manual `SE` list-index manipulation.
-/

@[expose] public section

open WordRAM WordRAM.Sep MinorDecomp.Planarity

namespace MinorDecomp

/-- Planar-branch data returned by `planarityAndFilter` when `ok ≠ 0`. -/
abbrev PlanFiltData := PosRot × RotationSystem × List ℕ × (ℕ → Option ℕ)

/-- Pure predicate relating `v` and `res : Option PlanFiltData` in `planarityAndFilterOptSpec`. -/
def PlanFiltRel (S : Society) (nB : ℕ) (H_test : Graph) (v : ℕ) : Option PlanFiltData → Prop
  | none => v = 0 ∧ S.HasProperCross
  | some (P_0, R_rot, kept, eIdx) =>
      v = P_0.m + 1 ∧ R_rot.Contains H_test ∧ R_rot.IsSphereEmbedding ∧ kept.Nodup ∧
      (∀ e, e ∈ kept ↔
        e < H_test.m ∧ (R_rot.ends.getD e (0, 0)).1 < nB ∧ (R_rot.ends.getD e (0, 0)).2 < nB) ∧
      (∀ e j, eIdx e = some j ↔ ∃ hj : j < kept.length, kept[j]'hj = e) ∧
      P_0 = R_rot.toPosRot.filterEdges nB id id kept eIdx ∧
      P_0.IsValid ∧ P_0.toMap.IsClosed ∧ P_0.toMap.eulerChar = 2

/-- Heap assertion for `p0Buf` after `planarityAndFilter`, indexed by `Option PlanFiltData`. -/
def planFiltBufAssn (p0Buf nB mH : ℕ) : Option PlanFiltData → Assn
  | none => Assn.block p0Buf (p0BufSpace nB mH)
  | some (P_0, _, _, _) => posRotBufAssn p0Buf nB mH P_0

/-- Equivalent `Option`-indexed postcondition for `planarityAndFilterSpec`. -/
def planarityAndFilterOptSpec (w : ℕ) :
    Spec (Society × Finset ℕ × ℕ × (ℕ → ℕ) × (ℕ → ℕ) × Graph) where
  pre := (planarityAndFilterSpec w).pre
  post := fun (S, _B, nB, _vOld, _vNew, H_test) args v =>
    ⨆ (o : ℕ) (nb : ℕ) (ed : ℕ) (hPl : ℕ) (p0Buf : ℕ) (res : Option PlanFiltData),
    ⌜args = [o, nb, ed, nB, H_test.m, hPl, p0Buf] ∧ PlanFiltRel S nB H_test v res⌝ *
    Wram.incAssn o nb ed H_test *
    Assn.block hPl (planaritySpace (nB + 1) H_test.m) *
    planFiltBufAssn p0Buf nB H_test.m res

theorem planarityAndFilter_to_opt {w : ℕ} {p : Program} {f : ℕ}
    (h : Meets w p f ((planarityAndFilterSpec w).withCost fun x _ =>
      8200 * (x.2.2.1 + x.2.2.2.2.2.m + 2))) :
    Meets w p f ((planarityAndFilterOptSpec w).withCost fun x _ =>
      8200 * (x.2.2.1 + x.2.2.2.2.2.m + 2)) := by
  refine h.conseq (fun _ _ => Assn.le_mul_gc _) fun ⟨S, B, nB, vOld, vNew, H_test⟩ args v =>
    le_trans ?_ (Assn.le_mul_gc _)
  intro hp c hh
  dsimp only [planarityAndFilterSpec, planarityAndFilterOptSpec, Spec.withCost] at hh ⊢
  simp only [Assn.iSup_apply] at hh ⊢
  obtain ⟨o, nb, ed, hPl, p0Buf, hh⟩ := hh
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hpre, hif⟩ := hh
  by_cases hv : v = 0
  · simp only [hv, ↓reduceIte] at hif
    obtain ⟨ha, hb, ca, cb, hdab, rfl, rfl, ⟨hcross, rfl, rfl⟩, hblk⟩ := hif
    refine ⟨o, nb, ed, hPl, p0Buf, none, ?_⟩
    obtain ⟨h1a, h1b, c1a, c1b, hd1ab, rfl, rfl, hpre1, hblkp⟩ := hpre
    obtain ⟨h2a, h2b, c2a, c2b, hd2ab, rfl, rfl, ⟨hargs, rfl, rfl⟩, hinc⟩ := hpre1
    simp only [Heap.empty_union, Int.zero_add] at hd12 hdab hd1ab hd2ab ⊢
    exact ⟨_, hb, _, cb, hd12, rfl, rfl,
      ⟨_, h1b, _, c1b, hd1ab, rfl, rfl,
        ⟨Heap.empty, h2b, 0, c2b, Heap.disjoint_empty_left _, (Heap.empty_union _).symm, (Int.zero_add _).symm,
          ⟨⟨hargs, hv, hcross⟩, rfl, rfl⟩, hinc⟩, hblkp⟩, hblk⟩
  · simp only [hv, ↓reduceIte] at hif
    simp only [Assn.iSup_apply] at hif
    obtain ⟨P_0, R_rot, kept, eIdx, ha, hb, ca, cb, hdab, rfl, rfl, ⟨hrel, rfl, rfl⟩, hbuf⟩ := hif
    refine ⟨o, nb, ed, hPl, p0Buf, some (P_0, R_rot, kept, eIdx), ?_⟩
    obtain ⟨h1a, h1b, c1a, c1b, hd1ab, rfl, rfl, hpre1, hblkp⟩ := hpre
    obtain ⟨h2a, h2b, c2a, c2b, hd2ab, rfl, rfl, ⟨hargs, rfl, rfl⟩, hinc⟩ := hpre1
    simp only [Heap.empty_union, Int.zero_add] at hd12 hdab hd1ab hd2ab ⊢
    exact ⟨_, hb, _, cb, hd12, rfl, rfl,
      ⟨_, h1b, _, c1b, hd1ab, rfl, rfl,
        ⟨Heap.empty, h2b, 0, c2b, Heap.disjoint_empty_left _, (Heap.empty_union _).symm, (Int.zero_add _).symm,
          ⟨⟨hargs, hrel⟩, rfl, rfl⟩, hinc⟩, hblkp⟩, hbuf⟩

end MinorDecomp

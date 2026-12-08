module

public import MinorDecomp.Lean.LocalSearchCore
import MinorDecomp.Wram.FastArithHook

/-!
# The numbers of the boundary vertices (for Korhonen, Lemma 7.1)

The search of Lemma 7.1 (`lem:algffwlpre`) works with the numbers that
the primal graph `G*` gives to the vertices of `bd(A)`. After `lsPrimal`, vertex `v` of `V(A)` has
number `vMark[v] - 1`. The program `lsBdIdx` writes these numbers for the list of `bd(A)` that
`lsPrimal` returns.

`lsSetting_of_primal` shows that the output of `lsPrimal`, with these numbers, is the setting
`LsSetting` that `lsBipCore` needs.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Write `vMark[bd[j]] - 1` at `idxP + j` for each `j < bdLen`. -/
wram_def lsBdIdx (descP, bdP, bdLen, idxP) {
  vMarkP := mem[descP + 3]
  for j in 0 .. bdLen {
    v := mem[bdP + j]
    i := mem[vMarkP + v] - 1
    mem[idxP + j] := i
  }
  return 0
}

/-- The numbers of the vertices of `bd.take bdLen`. -/
def lsBdNums (vMark bd : List ℕ) (bdLen : ℕ) : List ℕ :=
  (bd.take bdLen).map fun v => vMark.getD v 0 - 1

def lsBdIdxSpec (w : ℕ) : Spec (HGLayout × HGState × List ℕ × List ℕ × ℕ × List ℕ) where
  pre := fun (L, S, vMark, bd, bdLen, X) args =>
    ⨆ (bdP : ℕ) (idxP : ℕ),
      ⌜args = [L.descP, bdP, bdLen, idxP] ∧ bdLen ≤ bd.length ∧ X.length = bdLen ∧
        vMark.length = S.capV ∧ (∀ v ∈ bd.take bdLen, v < S.capV) ∧
        L.descP + 13 < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w⌝ *
      hgAssn L { S with vMark := vMark } * Assn.list bdP bd * Assn.list idxP X
  post := fun (L, S, vMark, bd, bdLen, _X) args r =>
    ⨆ (bdP : ℕ) (idxP : ℕ),
      ⌜args = [L.descP, bdP, bdLen, idxP] ∧ r = 0⌝ *
      hgAssn L { S with vMark := vMark } * Assn.list bdP bd *
      Assn.list idxP (lsBdNums vMark bd bdLen)

theorem lsBdIdx_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some lsBdIdx) :
    Meets w p f ((lsBdIdxSpec w).withCost fun x _ => 40 * x.2.2.2.2.1 + 30) := by
  sep_enter ⟨L, S, vMark, bd, bdLen, X⟩ with hle hX hlenM hlt hdesc hvM
  have hlenN : (lsBdNums vMark bd bdLen).length = bdLen := by
    simp [lsBdNums]; wr_omega
  sep_apply (hgOps_assn_unfold L { S with vMark := vMark })
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP)
  sep_step
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  sep_apply (hgOps_assn_unfold L { S with vMark := vMark }).symm
  sep_for (fun j (st : ℕ × ℕ) => ⟨[L.descP, bdP, bdLen, idxP, L.vMarkP, j, st.1, st.2],
      j ≤ bdLen, 30 * (bdLen - j) + 10,
      [hgAssn L { S with vMark := vMark }, Assn.list bdP bd,
        Assn.list idxP ((lsBdNums vMark bd bdLen).take j ++ X.drop j)]⟩) with ⟨v0, i0⟩
  · have hjb : j < bd.length := by wr_omega
    have hmem : bd[j] ∈ bd.take bdLen := List.mem_iff_getElem.mpr
      ⟨j, by simp; wr_omega, by simp⟩
    have hv := hlt _ hmem
    have hvM_lt : bd[j] < vMark.length := by wr_omega
    have hvM_g : vMark[bd[j]]'hvM_lt = vMark.getD bd[j] 0 := (List.getD_eq_getElem _ _ _).symm
    have hP : (lsBdNums vMark bd bdLen)[j]'(by wr_omega) = vMark.getD bd[j] 0 - 1 := by
      simp [lsBdNums]
    have hset := WordRAM.Std.set_take_append_drop (P := lsBdNums vMark bd bdLen) (Y := X)
      (i := j) (by wr_omega) (by wr_omega) hP
    sep_step
    sep_apply (hgOps_assn_unfold L { S with vMark := vMark })
    sep_step
    rw [hvM_g] at hi
    subst hi
    sep_apply (hgOps_assn_unfold L { S with vMark := vMark }).symm
    sep_step
  · rw [List.take_of_length_le (by wr_omega), List.drop_of_length_le (by wr_omega), List.append_nil]
    sep_run

/-! ## The setting from the output of `lsPrimal` -/

/-- The output of `lsPrimal`, with the boundary numbers of `lsBdIdx`, is the setting of the
search. -/
lemma lsSetting_of_primal {S : HGState} {A vOut vOut' bdOut bdOut' vMark : List ℕ}
    {vLen bdLen : ℕ} (hV : S.Valid) (hA : ∀ e ∈ A, e ∈ S.toHGraph.edges)
    (hout : LsPrimalOut S A vOut vOut' bdOut bdOut' vMark vLen bdLen) :
    LsSetting S vMark A (lsPrimalGraph S vMark A vLen) (lsBdNums vMark bdOut' bdLen) := by
  have hP := hout.primal
  have hbd_sub : ∀ v ∈ bdOut'.take bdLen, v ∈ S.toHGraph.edgeVerts A.toFinset := by
    intro v hv
    have hv' : v ∈ S.toHGraph.bd A.toFinset := by
      rw [← hout.bd_set]; exact List.mem_toFinset.mpr hv
    unfold HGraph.bd at hv'
    have h1 := (Finset.mem_inter.mp hv').1
    obtain ⟨e, he, hve⟩ := HGraph.mem_edgeVerts.mp h1
    exact HGraph.mem_edgeVerts.mpr ⟨e, (Finset.mem_inter.mp he).1, hve⟩
  refine ⟨hV, hA, hout.len_vMark, ⟨_, hP⟩, ?_, ?_, ?_⟩
  · refine hout.bd_nodup.map_on fun u hu v hv huv => ?_
    have hu' := hbd_sub u hu
    have hv' := hbd_sub v hv
    rw [← hP.vert_idx u hu', ← hP.vert_idx v hv']
    exact congrArg (fun i => vOut'.getD i 0) huv
  · ext x
    simp only [lsBdNums, List.mem_toFinset, List.mem_map, Finset.mem_image]
    rw [← hout.bd_set]
    simp only [List.mem_toFinset]
  · intro t ht
    simp only [lsBdNums, List.length_map] at ht
    rw [lsBdNums, List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map]
    exact hP.idx_lt _ (hbd_sub _ (List.getElem_mem _))

end MinorDecomp

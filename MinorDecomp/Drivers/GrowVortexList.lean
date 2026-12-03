module

public import MinorDecomp.Drivers.GrowVortexWords
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Restoring a list of vortices

The end pointer of each restored record gives the start of the next one.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

def Vortex.labelsFit (W : Vortex) (n : ℕ) : Prop :=
  (∀ v ∈ W.sites, v < n) ∧ (∀ v ∈ W.verts, v < n) ∧
  (∀ e ∈ W.edges, e.1 < n ∧ e.2 < n) ∧ (∀ bag ∈ W.bags, ∀ v ∈ bag, v < n)

wram_def restoreGrowVortexList (vortexP self : ℕ) (table, a, num) {
  if num {
    next := vortexP(table, a)
    finish := self(table, next, num - 1)
    return finish
  } else {
    return a
  }
}

def restoreGrowVortexListSpec (w : ℕ) : Spec (List ℕ × List Vortex) where
  pre := fun (labels, vs) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, vs.length] ∧ 2 < 2 ^ w ∧ a + labels.length < 2 ^ w ∧
      b + (vs.flatMap Vortex.encode).length < 2 ^ w ∧
      (∀ W ∈ vs, W.labelsFit labels.length)⌝ *
    Assn.list a labels * Assn.list b (vs.flatMap Vortex.encode)
  post := fun (labels, vs) args finish => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, vs.length] ∧ finish = b + (vs.flatMap Vortex.encode).length⌝ *
    Assn.list a labels *
      Assn.list b ((vs.map fun W => W.relabel fun v => labels.getD v 0).flatMap Vortex.encode)

private theorem vortex_encode_nonempty (W : Vortex) : 0 < W.encode.length := by
  simp only [Vortex.encode, List.length_append, List.length_cons, List.length_nil]
  wr_omega

/-- Restore each vortex in the block, using linear credits in the number of words. -/
theorem restoreGrowVortexList_meets {w : ℕ} {p : Program} {f vortexP : ℕ}
    (hp : p.procs[f]? = some (restoreGrowVortexList vortexP f))
    (hv : Meets w p vortexP ((restoreGrowVortexSpec w).withCost
      fun x _ => 110 * x.2.encode.length + 270)) :
    Meets w p f ((restoreGrowVortexListSpec w).withCost
      fun x _ => 410 * (x.2.flatMap Vortex.encode).length + 20) := by
  refine meets_of_below (fun x _ => x.2.length) hp fun N hN => ?_
  sep_enter ⟨labels, vs⟩ with hmeasure hw ha hb hverts
  cases vs with
  | nil =>
    simp only [List.length_nil, List.flatMap_nil] at *
    sep_run
  | cons W rest =>
    have hblock : (W :: rest).flatMap Vortex.encode = W.encode ++ rest.flatMap Vortex.encode := rfl
    have hlen := vortex_encode_nonempty W
    rw [hblock, List.length_append] at hb
    have hfit : b + W.encode.length < 2 ^ w := by wr_omega
    have hrest : b + W.encode.length + (rest.flatMap Vortex.encode).length < 2 ^ w := by wr_omega
    obtain ⟨hs, hv', he, hbag⟩ := hverts W List.mem_cons_self
    have hVr : ∀ U ∈ rest, U.labelsFit labels.length :=
      fun U hU => hverts U (List.mem_cons_of_mem W hU)
    have hmr : rest.length < N := by simpa using hmeasure
    have hne : (W :: rest).length ≠ 0 := by simp
    rw [hblock]
    sep_apply Assn.list_append b W.encode (rest.flatMap Vortex.encode)
    sep_step
    sep_step from (labels, W)
    rw [hnext]
    sep_step from (labels, rest)
    have hf : finish < 2 ^ w := by wr_omega
    let g := fun v => labels.getD v 0
    have hmerge :
        Assn.list b (((W :: rest).map fun U => U.relabel g).flatMap Vortex.encode) =
          Assn.list b (W.relabel g).encode *
            Assn.list (b + W.encode.length)
              ((rest.map fun U => U.relabel g).flatMap Vortex.encode) := by
      change Assn.list b ((W.relabel g).encode ++
        (rest.map fun U => U.relabel g).flatMap Vortex.encode) = _
      rw [Assn.list_append, vortex_relabel_length]
    sep_apply hmerge.symm
    have hfinal : finish = b + ((W :: rest).flatMap Vortex.encode).length := by
      rw [hblock, List.length_append]
      wr_omega
    sep_run

end MinorDecomp

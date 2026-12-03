module

public import MinorDecomp.Drivers.SmallSocietyDecodeMap
import WordRAM.Sep.Tactic

/-!
# Reusing map-checking workspace

Clear the arrays used by the graph connectivity check and return them
as a reusable block.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

def mapCheckSpace (n : ℕ) : ℕ := n + 1 + 3 * n + (n + n)

def mapCheckBudget (n : ℕ) : ℕ :=
  renditionMapCheckCost n + 210 * n + 330 + (n + n) + 14 * mapCheckSpace n + 190

wram_def checkedMapInBlock (fill checkMap : ℕ) (a, b, c, lab, n, cap, h) {
  span := n + 1 + 3 * n + (n + n)
  cleared := fill(h, span, 0)
  adj := h + (n + 1)
  bfs := adj + 3 * n
  good := checkMap(a, b, c, lab, n, cap, h, adj, bfs)
  return good
}

def checkedMapInBlockSpec (w : ℕ) :
    Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (n, cap, as, bs, cs, ds) args => ⨆ (a : ℕ) (b : ℕ) (c : ℕ) (lab : ℕ) (h : ℕ),
    ⌜args = [a, b, c, lab, n, cap, h] ∧
      as.length = n ∧ bs.length = n ∧ cs.length = n ∧ ds.length = n ∧
      a + n < 2 ^ w ∧ b + n < 2 ^ w ∧ c + n < 2 ^ w ∧ lab + n < 2 ^ w ∧
      h + mapCheckSpace n + 3 < 2 ^ w⌝ *
    Assn.list a as * Assn.list b bs * Assn.list c cs * Assn.list lab ds *
    Assn.block h (mapCheckSpace n) * $ (mapCheckBudget n : ℤ)
  post := fun (n, cap, as, bs, cs, ds) args r =>
    ⨆ (a : ℕ) (b : ℕ) (c : ℕ) (lab : ℕ) (h : ℕ),
    ⌜args = [a, b, c, lab, n, cap, h] ∧ r ≤ 1 ∧
      (r = 1 ↔ rawRenditionMapValid n cap as bs cs ds)⌝ *
    Assn.list a as * Assn.list b bs * Assn.list c cs * Assn.list lab ds * Assn.block h (mapCheckSpace n)

private theorem mapWorkspace_zeros (h n : ℕ) :
    Assn.list h (List.replicate (mapCheckSpace n) 0) =
      Assn.list h (List.replicate (n + 1) 0) *
      Assn.list (h + (n + 1)) (List.replicate (3 * n) 0) *
      Assn.free (h + (n + 1) + 3 * n) (n + n) := by
  conv_lhs => rw [mapCheckSpace, List.replicate_add, Assn.list_append, List.length_replicate,
    List.replicate_add (n + 1) (3 * n), Assn.list_append, List.length_replicate]
  simp only [Assn.free, Nat.add_assoc]

private theorem mapWorkspace_join (h n : ℕ) :
    Assn.block h (n + 1) * Assn.block (h + (n + 1)) (3 * n) *
      Assn.block (h + (n + 1) + 3 * n) n * Assn.block (h + (n + 1) + 3 * n + n) n =
      Assn.block h (mapCheckSpace n) := by
  rw [mapCheckSpace, Assn.block_add h (n + 1 + 3 * n), Assn.block_add h (n + 1),
    Assn.block_add (h + (n + 1 + 3 * n)) n, ← Nat.add_assoc h (n + 1) (3 * n)]
  ac_rfl

/-- Clearing the scratch leaves exactly the zeroed arrays required by the raw map check. -/
theorem checkedMapInBlock_meets {w : ℕ} {p : Program} {f fill checkMap : ℕ}
    (hp : p.procs[f]? = some (checkedMapInBlock fill checkMap))
    (hFill : p.procs[fill]? = some WordRAM.Std.fill)
    (hMap : Meets w p checkMap (checkedRawRenditionMapSpec w)) :
    Meets w p f (checkedMapInBlockSpec w) := by
  have hClear := fill_meets (w := w) hFill
  simp only [checkedRawRenditionMapSpec, Assn.tank, Nat.add_zero] at hMap
  sep_enter ⟨n, cap, as, bs, cs, ds⟩ with hal hbl hcl hdl ha hb hc hl hh
  have hh' := hh
  unfold mapCheckSpace at hh'
  have hw : 1 < 2 ^ w := by wr_omega
  simp only [mapCheckBudget]
  sep_step
  sep_apply (show Assn.block h (mapCheckSpace n) = ⨆ zs : List ℕ,
    ⌜zs.length = mapCheckSpace n⌝ * Assn.list h zs from rfl)
  have hz : zs.length = mapCheckSpace n := by assumption
  have hsz : span = zs.length := hspan.trans hz.symm
  sep_step from (zs, 0)
  sep_apply congrArg (fun len => Assn.list h (List.replicate len 0)) hz
  sep_apply mapWorkspace_zeros h n
  sep_step
  sep_step
  sep_step from (n, cap, as, bs, cs, ds)
  sep_apply mapWorkspace_join h n
  simp only [hz, Nat.cast_add]
  sep_run

end MinorDecomp

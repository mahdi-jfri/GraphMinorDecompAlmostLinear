module

public import MinorDecomp.Drivers.GrowTraversalAt
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Workspace for the children of a Grow node

One block holds the local renumbering array, the reusable child input,
and three words passed to each child. The shared state points past
this block before the first child call.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Capacity of the child input buffer for a graph of order `n` and size `m` in edges. -/
def growChildBufferCapacity (n m : ℕ) : ℕ := 3 * (n + m) + 2

/-- Every child is a subgraph after relabeling, so one buffer of this
capacity suffices even when the sum of the child boundary sizes is larger. -/
theorem growChildInputWords_le_capacity {J : Graph} {P : Finset ℕ} {L : List ℕ}
    {N : ℕ → List ℕ} {count c : ℕ} (h : Wram.IsCompOff J (P : Set ℕ) count L N)
    (hc : c < count) :
    growChildInputWords (N c).length (pieceVerts L J.n count c).length
      (pieceEdgeIds J L count c).length ≤ growChildBufferCapacity J.n J.m := by
  let V := pieceVerts L J.n count c
  have hN := h.2.2.2.2.2.2.2 c hc
  have hV (u : ℕ) (hu : u ∈ V) : u < J.n ∧ u ∉ P := by
    obtain ⟨hun, hlu⟩ := (mem_pieceVerts_iff L J.n count hc).mp hu
    refine ⟨hun, fun huP => ?_⟩
    have hl := h.2.2.1 u hun huP
    have hcount := h.2.1
    wr_omega
  have hn : (N c ++ V).Nodup :=
    List.nodup_append.mpr ⟨hN.1, pieceVerts_nodup L J.n count hc, by
      intro u hu v hv huv
      subst v
      exact (hV u hv).2 ((hN.2 u).mp hu).2.1⟩
  have hsub : (N c ++ V).toFinset ⊆ Finset.range J.n := by
    intro u hu
    have hum := List.mem_toFinset.mp hu
    exact Finset.mem_range.mpr
      ((List.mem_append.mp hum).elim (fun hu => ((hN.2 u).mp hu).1) (fun hu => (hV u hu).1))
  have hverts : (N c).length + V.length ≤ J.n := by
    have hcard := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hn, List.length_append, Finset.card_range] at hcard
  have he : (pieceEdgeIds J L count c).length ≤ J.m := by
    rw [pieceEdgeIds_eq_filter J L count hc]
    exact (List.length_filter_le ..).trans (List.length_range.le)
  unfold growChildInputWords growChildBufferCapacity
  change 2 + ((pieceEdgeIds J L count c).length + (pieceEdgeIds J L count c).length) +
    ((N c).length + V.length) + (N c).length + ((N c).length + V.length) ≤ _
  wr_omega

/-- Set up the child context and advance the shared free-space cursor. -/
wram_def openGrowFrame (h, n, m, cfg, state, parent) {
  context := h + n + (3 * (n + m) + 2)
  mem[context] := cfg
  mem[context + 1] := state
  mem[context + 2] := parent
  mem[state] := context + 3
  return context
}

def openGrowFrameSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (n, m, r) args => ⨆ (h : ℕ) (cfg : ℕ) (state : ℕ) (parent : ℕ) (old : ℕ),
    let cap := growChildBufferCapacity n m
    ⌜args = [h, n, m, cfg, state, parent] ∧ h + n + cap + 3 < 2 ^ w ∧
      cfg < 2 ^ w ∧ state < 2 ^ w ∧ parent < 2 ^ w⌝ *
    (state ↦ old) * Assn.free h (n + (cap + (3 + r)))
  post := fun (n, m, r) args ret => ⨆ (h : ℕ) (cfg : ℕ) (state : ℕ) (parent : ℕ),
    let cap := growChildBufferCapacity n m
    let context := h + n + cap
    ⌜args = [h, n, m, cfg, state, parent] ∧ ret = context⌝ *
    (state ↦ (context + 3)) * Assn.list h (List.replicate n 0) *
    Assn.free (h + n) cap * Assn.list context [cfg, state, parent] *
    Assn.free (context + 3) r

/-- Opening a frame writes its three words in constant time. -/
theorem openGrowFrame_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some openGrowFrame) :
    Meets w p f ((openGrowFrameSpec w).withCost fun _ _ => 70) := by
  sep_enter ⟨n, m, r⟩ with hfit hcfg hstate hparent
  let cap := growChildBufferCapacity n m
  let c := h + n + cap
  have hcap : cap = 3 * (n + m) + 2 := rfl
  have hlim : c + 3 < 2 ^ w := hfit
  have hsz : h + n + (3 * (n + m) + 2) + 3 < 2 ^ w := by
    simpa only [c, hcap] using hlim
  sep_apply Assn.free_add h n (cap + (3 + r))
  sep_apply Assn.free_add' (h + n) cap (3 + r)
  sep_apply Assn.free_add' c 3 r
  sep_apply (show Assn.free c 3 = (c ↦ 0) * (c + 1 ↦ 0) * (c + 2 ↦ 0) by
    simp [Assn.free_succ, mul_assoc])
  sep_step
  have hcontext' : context = c := hcontext
  rw [hcontext']
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply (show Assn.list c [cfg, state, parent] =
      (c ↦ cfg) * (c + 1 ↦ state) * (c + 2 ↦ parent) by
        simp [Assn.list_cons, mul_assoc]).symm
  sep_run

end MinorDecomp

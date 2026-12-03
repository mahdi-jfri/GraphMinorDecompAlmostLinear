module

public import MinorDecomp.Drivers.GrowChildPrepare
import MinorDecomp.Drivers.Contracts
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Passing prepared inputs to Grow

The child graph starts at the workspace cursor. Its two header words and
the private count locate the other three inputs and the next free address.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

wram_def callPreparedGrowChild (growP : ℕ) (h, privateCount, context) {
  n := mem[h]
  m := mem[h + 1]
  boundaryCount := n - privateCount
  len := 2 + m + m
  labels := h + len
  boundary := labels + n
  marks := boundary + boundaryCount
  tail := marks + n
  result := growP(h, len, labels, boundary, boundaryCount, marks, privateCount, context, tail)
  return result
}

def preparedGrowChildArgs (J : Graph) (h b u context : ℕ) : List ℕ :=
  let len := 2 + (J.m + J.m)
  let d := h + len
  let x := d + (b + u)
  let z := x + b
  [h, len, d, x, b, z, u, context, z + (b + u)]

def preparedGrowChildMemory (J : Graph) (labels : List ℕ) (h b u : ℕ) : Assn :=
  let d := h + (2 + (J.m + J.m))
  let x := d + (b + u)
  Assn.list h J.encode * Assn.list d labels *
    Assn.list x (List.range b) * Assn.list (x + b) (growChildBits b u)

abbrev GrowChildInput := Graph × List ℕ × ℕ × ℕ

def preparedGrowChildCallSpec (w : ℕ)
    (before : GrowChildInput → ℕ → ℕ → Assn) (after : GrowChildInput → ℕ → ℕ → ℕ → Assn) :
    Spec (Graph × List ℕ × ℕ × ℕ) where
  pre := fun (J, labels, b, u) args => ⨆ (h : ℕ) (context : ℕ),
    ⌜args = preparedGrowChildArgs J h b u context ∧ J.n = b + u ∧ 2 < 2 ^ w ∧
      h + growChildInputWords b u J.m < 2 ^ w⌝ *
    preparedGrowChildMemory J labels h b u * before (J, labels, b, u) h context
  post := fun (J, labels, b, u) args ret => ⨆ (h : ℕ) (context : ℕ),
    ⌜args = preparedGrowChildArgs J h b u context ∧ ret < 2 ^ w⌝ *
    preparedGrowChildMemory J labels h b u * after (J, labels, b, u) h context ret

def callPreparedGrowChildSpec (w : ℕ)
    (before : GrowChildInput → ℕ → ℕ → Assn) (after : GrowChildInput → ℕ → ℕ → ℕ → Assn) :
    Spec (Graph × List ℕ × ℕ × ℕ) where
  pre := fun (J, labels, b, u) args => ⨆ (h : ℕ) (context : ℕ),
    ⌜args = [h, u, context] ∧ J.n = b + u ∧ 2 < 2 ^ w ∧
      h + growChildInputWords b u J.m < 2 ^ w⌝ *
    preparedGrowChildMemory J labels h b u * before (J, labels, b, u) h context
  post := fun (J, labels, b, u) args ret => ⨆ (h : ℕ) (context : ℕ),
    ⌜args = [h, u, context] ∧ ret < 2 ^ w⌝ *
    preparedGrowChildMemory J labels h b u * after (J, labels, b, u) h context ret


/-- Decoding a child's input layout adds constant cost to its Grow call. -/
theorem callPreparedGrowChild_meets {w : ℕ} {p : Program} {f growP : ℕ}
    {before : GrowChildInput → ℕ → ℕ → Assn} {after : GrowChildInput → ℕ → ℕ → ℕ → Assn}
    {cost : Graph × List ℕ × ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (callPreparedGrowChild growP))
    (hg : Meets w p growP ((preparedGrowChildCallSpec w before after).withCost fun x _ => cost x)) :
    Meets w p f ((callPreparedGrowChildSpec w before after).withCost fun x _ => cost x + 150) := by
  sep_enter ⟨J, labels, b, u⟩ with hn hw hfit
  let k := 2 + (J.m + J.m)
  let d := h + k
  let x := d + (b + u)
  let z := x + b
  -- keep the original input-size bound for the child call
  have hfit0 : h + growChildInputWords b u J.m < 2 ^ w := hfit
  change h + (k + (b + u) + b + (b + u)) < 2 ^ w at hfit
  have h₀ : 0 < J.encode.length := by rw [graph_encode_length]; wr_omega
  have h₁ : 1 < J.encode.length := by rw [graph_encode_length]; wr_omega
  have hfirst : J.encode[0]'h₀ = J.n := rfl
  have hsecond : J.encode[1]'h₁ = J.m := rfl
  unfold preparedGrowChildMemory
  sep_step
  rw [hfirst, hn] at hn_1
  rw [hn_1]
  sep_step
  rw [hsecond] at hm
  rw [hm]
  sep_step
  rw [Nat.add_sub_cancel] at hboundaryCount
  rw [hboundaryCount]
  sep_step
  have hk : len = k := by dsimp [k]; wr_omega
  rw [hk]
  sep_step
  sep_step
  sep_step
  sep_step
  have hpack : preparedGrowChildMemory J labels h b u =
      Assn.list h J.encode * Assn.list (h + (2 + (J.m + J.m))) labels *
      Assn.list (h + (2 + (J.m + J.m)) + (b + u)) (List.range b) *
      Assn.list (h + (2 + (J.m + J.m)) + (b + u) + b) (growChildBits b u) := by
    unfold preparedGrowChildMemory
    rfl
  sep_apply hpack.symm
  sep_step from (J, labels, b, u)
  have hh : h = h_1 := congrArg (fun xs : List ℕ => xs.getD 0 0) h_2
  have hc : context = context_1 := congrArg (fun xs : List ℕ => xs.getD 7 0) h_2
  subst h_1
  subst context_1
  sep_run

end MinorDecomp

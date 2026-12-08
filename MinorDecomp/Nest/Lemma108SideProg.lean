module

public import MinorDecomp.Nest.Lemma108SideW
public import WordRAM.Std.ListFacts
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The side words, as a program (a step of `splitEntry`)

`l108SideWP` writes the side word of each vertex (`l108SideWs`). The masks of the two annuli are
read in place from the words of the drawing, at two offsets; the mask of the region, the mask of
`Z₂`, the component labels and the side of each label are lists of their own.
`Drawn.sideWords_eq` says that the words are `sideWords n (preSide sp)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

theorem l108_getD_drop (W : List ℕ) (a v : ℕ) : (W.drop a).getD v 0 = W.getD (a + v) 0 := by
  simp [List.getD_eq_getElem?_getD]

/-- The side word of one vertex `v`. -/
wram_def l108SideOne (wP, a0, a1, mV, mZ, lab, sl, v) {
  q := mem[mV + v]
  if 0 < q {
    z := mem[mZ + v]
    if z < 1 {
      l := mem[lab + v]
      s := mem[sl + l]
      return s
    }
    return 0
  }
  p0 := mem[wP + a0 + v]
  if 0 < p0 {
    return 1
  }
  p1 := mem[wP + a1 + v]
  if 0 < p1 {
    return 2
  }
  return 0
}

/-- `l108SideOne` returns `l108SideWord (W.drop a0) (W.drop a1) V Zm Lab SL v`. -/
def l108SideOneSpec (w : ℕ) :
    Spec (ℕ × List ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (n, W, a0, a1, V, Zm, Lab, SL, v) args =>
    ⨆ (wP : ℕ) (mV : ℕ) (mZ : ℕ) (lab : ℕ) (sl : ℕ),
    ⌜args = [wP, a0, a1, mV, mZ, lab, sl, v] ∧ 3 < 2 ^ w ∧ v < n ∧ a0 + n ≤ W.length ∧
      a1 + n ≤ W.length ∧ V.length = n ∧ Zm.length = n ∧ Lab.length = n ∧
      (∀ v < n, Lab.getD v 0 < SL.length) ∧ wP + W.length < 2 ^ w ∧ mV + n < 2 ^ w ∧
      mZ + n < 2 ^ w ∧ lab + n < 2 ^ w ∧ sl + SL.length < 2 ^ w⌝ *
    Assn.list wP W * Assn.list mV V * Assn.list mZ Zm * Assn.list lab Lab * Assn.list sl SL
  post := fun (_, W, a0, a1, V, Zm, Lab, SL, v) args r =>
    ⨆ (wP : ℕ) (mV : ℕ) (mZ : ℕ) (lab : ℕ) (sl : ℕ),
    ⌜args = [wP, a0, a1, mV, mZ, lab, sl, v] ∧
      r = l108SideWord (W.drop a0) (W.drop a1) V Zm Lab SL v⌝ *
    Assn.list wP W * Assn.list mV V * Assn.list mZ Zm * Assn.list lab Lab * Assn.list sl SL

/-- `l108SideOne` meets `l108SideOneSpec` in time `50`. -/
theorem l108SideOne_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108SideOne) :
    Meets w p f ((l108SideOneSpec w).withCost fun _ _ => 50) := by
  sep_enter ⟨n, W, a0, a1, V, Zm, Lab, SL, v⟩ with hw hv ha0 ha1 hV hZm hLab hSL hwP hmV hmZ
    hlab hsl
  have hlv := hSL v hv
  have hlg : Lab.getD v 0 = Lab[v]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
  rw [hlg] at hlv
  have hd0 : (W.drop a0).getD v 0 = W[a0 + v]'(by wr_omega) := by
    rw [l108_getD_drop, List.getD_eq_getElem _ _ (by wr_omega)]
  have hd1 : (W.drop a1).getD v 0 = W[a1 + v]'(by wr_omega) := by
    rw [l108_getD_drop, List.getD_eq_getElem _ _ (by wr_omega)]
  have hVg : V.getD v 0 = V[v]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
  have hZg : Zm.getD v 0 = Zm[v]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
  have hSg : SL.getD Lab[v] 0 = SL[Lab[v]]'hlv := List.getD_eq_getElem _ _ hlv
  sep_run
  all_goals first
    | wr_omega
    | (simp only [l108SideWord, hVg, hZg, hlg, hSg, hd0, hd1]; split_ifs <;> wr_omega)

/-- Write the side word of each vertex `v < n`. -/
wram_def l108SideWP (oneP : ℕ) (n, wP, a0, a1, mV, mZ, lab, sl, dst) {
  for v in 0 .. n {
    r := oneP(wP, a0, a1, mV, mZ, lab, sl, v)
    mem[dst + v] := r
  }
  return 0
}

/-- `l108SideWP` writes `l108SideWs n (W.drop a0) (W.drop a1) V Zm Lab SL` in a free block of `n`
words. -/
def l108SideWPSpec (w : ℕ) :
    Spec (ℕ × List ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (n, W, a0, a1, V, Zm, Lab, SL) args =>
    ⨆ (wP : ℕ) (mV : ℕ) (mZ : ℕ) (lab : ℕ) (sl : ℕ) (dst : ℕ),
    ⌜args = [n, wP, a0, a1, mV, mZ, lab, sl, dst] ∧ 3 < 2 ^ w ∧ a0 + n ≤ W.length ∧
      a1 + n ≤ W.length ∧ V.length = n ∧ Zm.length = n ∧ Lab.length = n ∧
      (∀ v < n, Lab.getD v 0 < SL.length) ∧ wP + W.length < 2 ^ w ∧ mV + n < 2 ^ w ∧
      mZ + n < 2 ^ w ∧ lab + n < 2 ^ w ∧ sl + SL.length < 2 ^ w ∧ dst + n < 2 ^ w⌝ *
    Assn.list wP W * Assn.list mV V * Assn.list mZ Zm * Assn.list lab Lab * Assn.list sl SL *
    Assn.free dst n
  post := fun (n, W, a0, a1, V, Zm, Lab, SL) args r =>
    ⨆ (wP : ℕ) (mV : ℕ) (mZ : ℕ) (lab : ℕ) (sl : ℕ) (dst : ℕ),
    ⌜args = [n, wP, a0, a1, mV, mZ, lab, sl, dst] ∧ r = 0⌝ *
    Assn.list wP W * Assn.list mV V * Assn.list mZ Zm * Assn.list lab Lab * Assn.list sl SL *
    Assn.list dst (l108SideWs n (W.drop a0) (W.drop a1) V Zm Lab SL)

theorem l108SideWs_getElem (n : ℕ) (A0 A1 V Zm Lab SL : List ℕ) {v : ℕ}
    (hv : v < (l108SideWs n A0 A1 V Zm Lab SL).length) :
    (l108SideWs n A0 A1 V Zm Lab SL)[v] = l108SideWord A0 A1 V Zm Lab SL v := by
  simp [l108SideWs]

/-- `l108SideWP` meets `l108SideWPSpec` in time `80 n + 20`, when `oneP` is `l108SideOne`. -/
theorem l108SideWP_meets {w : ℕ} {p : Program} {f oneP : ℕ}
    (hp : p.procs[f]? = some (l108SideWP oneP))
    (hone : Meets w p oneP ((l108SideOneSpec w).withCost fun _ _ => 50)) :
    Meets w p f ((l108SideWPSpec w).withCost fun x _ => 80 * x.1 + 20) := by
  sep_enter ⟨n, W, a0, a1, V, Zm, Lab, SL⟩ with hw ha0 ha1 hV hZm hLab hSL hwP hmV hmZ hlab hsl
    hdst
  sep_apply (show Assn.free dst n = Assn.list dst
      ((l108SideWs n (W.drop a0) (W.drop a1) V Zm Lab SL).take 0 ++ (List.replicate n 0).drop 0)
    by simp [Assn.free])
  sep_for (fun v (r0 : ℕ) =>
    ⟨[n, wP, a0, a1, mV, mZ, lab, sl, dst, v, r0], v ≤ n, 70 * (n - v) + 3,
    [Assn.list wP W, Assn.list mV V, Assn.list mZ Zm, Assn.list lab Lab, Assn.list sl SL,
      Assn.list dst ((l108SideWs n (W.drop a0) (W.drop a1) V Zm Lab SL).take v ++
        (List.replicate n 0).drop v)]⟩) with r0
  · sep_step from (n, W, a0, a1, V, Zm, Lab, SL, v)
    sep_step
    · exact set_take_append_drop (by rw [l108SideWs_length]; wr_omega)
        (by rw [l108SideWs_length]; simp) (by rw [l108SideWs_getElem, hr])
  · have h1 : (l108SideWs n (W.drop a0) (W.drop a1) V Zm Lab SL).take n =
        l108SideWs n (W.drop a0) (W.drop a1) V Zm Lab SL :=
      List.take_of_length_le (by rw [l108SideWs_length])
    have h2 : (List.replicate n 0).drop n = [] := List.drop_eq_nil_of_le (by simp)
    rw [h1, h2, List.append_nil]
    sep_run

end

end MinorDecomp

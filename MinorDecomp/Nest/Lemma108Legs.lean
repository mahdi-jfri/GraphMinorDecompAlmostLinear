module

public import MinorDecomp.Nest.Lemma108MarkOps
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The legs of the gap radial paths in the masks (a step of `splitEntry`, the program)

The network of the separation step is the inner region at level `x` with the
legs of the chosen gap radial paths adjoined, up to their first opening node (`Drawn.netV`, `netE`).
The program puts the legs into the masks of the region. Each gap radial path `a` of the opening has
its vertices and its edges as two parts of the words of the cylinder, and the drawing gives its cut
`c`: the leg is the first `c + 1` vertices and the first `c` edges.

`l108Legs` reads everything by offsets into two lists of words `IW` (the input of Lemma 10.7) and
`DW` (the drawing). The caller reads the offsets from the headers. The words of leg `k` are the
slices `l108LegV`, `l108LegE`, and the procedure puts `1` at all of them (`l108Legs_meets`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

theorem l108Put_put (M vs ws : List ℕ) (a : ℕ) :
    l108Put (l108Put M vs a) ws a = l108Put M (vs ++ ws) a := by
  apply List.ext_getElem
  · simp [l108Put]
  · intro v h1 h2
    simp only [l108Put, List.getElem_ofFn, List.mem_append, List.length_ofFn]
    rw [List.getD_eq_getElem _ _ (by simpa [l108Put] using h1)]
    simp only [List.getElem_ofFn]
    by_cases hw : v ∈ ws <;> by_cases hv : v ∈ vs <;> simp [hw, hv]

/-- The vertices of leg `k`: the radial path whose number is word `g0 + k` of `IW` has its vertices
from word `cy + IW[bv + a]` of `IW` on, and the cut is word `c0 + k` of `DW`. -/
def l108LegV (IW DW : List ℕ) (g0 c0 cy bv k : ℕ) : List ℕ :=
  (IW.drop (cy + IW.getD (bv + IW.getD (g0 + k) 0) 0)).take (DW.getD (c0 + k) 0 + 1)

/-- The edges of leg `k`, from word `cy + IW[be + a]` of `IW` on. -/
def l108LegE (IW DW : List ℕ) (g0 c0 cy be k : ℕ) : List ℕ :=
  (IW.drop (cy + IW.getD (be + IW.getD (g0 + k) 0) 0)).take (DW.getD (c0 + k) 0)

/-- Put `1` in the masks at `mkV` and `mkE` at the vertices and the edges of the `nk` legs. -/
wram_def l108Legs (segP : ℕ) (iw, dw, g0, c0, cy, bv, be, nk, mkV, mkE) {
  for k in 0 .. nk {
    a := mem[iw + g0 + k]
    c := mem[dw + c0 + k]
    vs := mem[iw + bv + a]
    es := mem[iw + be + a]
    z := segP(iw, cy + vs, c + 1, mkV, 1)
    z := segP(iw, cy + es, c, mkE, 1)
  }
  return 0
}

/-- The facts that `l108Legs` needs about leg `k`. -/
def L108LegOk (IW DW : List ℕ) (g0 c0 cy bv be : ℕ) (MV ME : List ℕ) (k : ℕ) : Prop :=
  g0 + k < IW.length ∧ c0 + k < DW.length ∧ bv + IW.getD (g0 + k) 0 < IW.length ∧
    be + IW.getD (g0 + k) 0 < IW.length ∧
    cy + IW.getD (bv + IW.getD (g0 + k) 0) 0 + (DW.getD (c0 + k) 0 + 1) ≤ IW.length ∧
    cy + IW.getD (be + IW.getD (g0 + k) 0) 0 + DW.getD (c0 + k) 0 ≤ IW.length ∧
    (∀ i < DW.getD (c0 + k) 0 + 1,
      IW.getD (cy + IW.getD (bv + IW.getD (g0 + k) 0) 0 + i) 0 < MV.length) ∧
    ∀ i < DW.getD (c0 + k) 0,
      IW.getD (cy + IW.getD (be + IW.getD (g0 + k) 0) 0 + i) 0 < ME.length

/-- `l108Legs` puts `1` at the vertices and edges of the `nk` legs. -/
def l108LegsSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (IW, DW, g0, c0, cy, bv, be, nk, MV, ME) args =>
    ⨆ (iw : ℕ) (dw : ℕ) (mkV : ℕ) (mkE : ℕ),
    ⌜args = [iw, dw, g0, c0, cy, bv, be, nk, mkV, mkE] ∧ 1 < 2 ^ w ∧
      iw + IW.length < 2 ^ w ∧ dw + DW.length < 2 ^ w ∧ mkV + MV.length < 2 ^ w ∧
      mkE + ME.length < 2 ^ w ∧ (∀ k < nk, L108LegOk IW DW g0 c0 cy bv be MV ME k)⌝ *
    Assn.list iw IW * Assn.list dw DW * Assn.list mkV MV * Assn.list mkE ME
  post := fun (IW, DW, g0, c0, cy, bv, be, nk, MV, ME) args r =>
    ⨆ (iw : ℕ) (dw : ℕ) (mkV : ℕ) (mkE : ℕ),
    ⌜args = [iw, dw, g0, c0, cy, bv, be, nk, mkV, mkE] ∧ r = 0⌝ *
    Assn.list iw IW * Assn.list dw DW *
    Assn.list mkV (l108Put MV ((List.range nk).flatMap (l108LegV IW DW g0 c0 cy bv)) 1) *
    Assn.list mkE (l108Put ME ((List.range nk).flatMap (l108LegE IW DW g0 c0 cy be)) 1)

/-- The time of the first `k` legs. -/
def l108LegsS (DW : List ℕ) (c0 k : ℕ) : ℕ :=
  ((List.range k).map fun k => 60 * DW.getD (c0 + k) 0 + 141).sum

/-- The time of `l108Legs`: the lengths of the legs, plus a constant for each leg. -/
def l108LegsCost (DW : List ℕ) (c0 nk : ℕ) : ℕ :=
  l108LegsS DW c0 nk + 9 * nk + 20

theorem l108LegsS_succ (DW : List ℕ) (c0 k : ℕ) :
    l108LegsS DW c0 (k + 1) = l108LegsS DW c0 k + (60 * DW.getD (c0 + k) 0 + 141) := by
  unfold l108LegsS
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem l108LegsS_mono (DW : List ℕ) (c0 : ℕ) {k l : ℕ} (h : k ≤ l) :
    l108LegsS DW c0 k ≤ l108LegsS DW c0 l := by
  induction l with
  | zero => rw [Nat.le_zero.mp h]
  | succ l ih =>
    rcases Nat.lt_or_ge k (l + 1) with hk | hk
    · rw [l108LegsS_succ]; have := ih (by wr_omega); wr_omega
    · rw [show k = l + 1 by wr_omega]

/-- `l108Legs` meets `l108LegsSpec` in time `l108LegsCost`, when `segP` is `l108MarkSeg`. -/
theorem l108Legs_meets {w : ℕ} {p : Program} {f segP : ℕ} (hp : p.procs[f]? = some (l108Legs segP))
    (hseg : Meets w p segP ((l108MarkSegSpec w).withCost fun x _ => 30 * x.2.2.1 + 20)) :
    Meets w p f ((l108LegsSpec w).withCost fun x _ =>
      l108LegsCost x.2.1 x.2.2.2.1 x.2.2.2.2.2.2.2.1) := by
  sep_enter ⟨IW, DW, g0, c0, cy, bv, be, nk, MV, ME⟩ with hw hiw hdw hmkV hmkE hok
  unfold l108LegsCost
  sep_apply (show Assn.list mkV MV = Assn.list mkV
      (l108Put MV ((List.range 0).flatMap (l108LegV IW DW g0 c0 cy bv)) 1) by simp [l108Put_nil])
  sep_apply (show Assn.list mkE ME = Assn.list mkE
      (l108Put ME ((List.range 0).flatMap (l108LegE IW DW g0 c0 cy be)) 1) by simp [l108Put_nil])
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[iw, dw, g0, c0, cy, bv, be, nk, mkV, mkE, k, st.1, st.2.1, st.2.2.1, st.2.2.2.1,
      st.2.2.2.2],
    k ≤ nk, (l108LegsS DW c0 nk : ℤ) - l108LegsS DW c0 k + 2,
    [Assn.list iw IW, Assn.list dw DW,
      Assn.list mkV (l108Put MV ((List.range k).flatMap (l108LegV IW DW g0 c0 cy bv)) 1),
      Assn.list mkE (l108Put ME ((List.range k).flatMap (l108LegE IW DW g0 c0 cy be)) 1)]⟩)
    with ⟨a0, cc0, vs0, es0, z0⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hok k hhi
    have hcs := l108LegsS_succ DW c0 k
    have hmo := l108LegsS_mono DW c0 (show k + 1 ≤ nk by wr_omega)
    have hV : l108Put (l108Put MV ((List.range k).flatMap (l108LegV IW DW g0 c0 cy bv)) 1)
        (l108LegV IW DW g0 c0 cy bv k) 1 =
        l108Put MV ((List.range (k + 1)).flatMap (l108LegV IW DW g0 c0 cy bv)) 1 := by
      rw [l108Put_put, List.range_succ, List.flatMap_append]; simp
    have hE : l108Put (l108Put ME ((List.range k).flatMap (l108LegE IW DW g0 c0 cy be)) 1)
        (l108LegE IW DW g0 c0 cy be k) 1 =
        l108Put ME ((List.range (k + 1)).flatMap (l108LegE IW DW g0 c0 cy be)) 1 := by
      rw [l108Put_put, List.range_succ, List.flatMap_append]; simp
    sep_step
    sep_step
    simp only [← List.getD_eq_getElem _ 0] at ha hc
    sep_step
    sep_step
    simp only [← List.getD_eq_getElem _ 0] at hvs hes
    subst_vars
    sep_step from (IW, cy + IW.getD (bv + IW.getD (g0 + k) 0) 0, DW.getD (c0 + k) 0 + 1,
      l108Put MV ((List.range k).flatMap (l108LegV IW DW g0 c0 cy bv)) 1, 1)
    sep_step from (IW, cy + IW.getD (be + IW.getD (g0 + k) 0) 0, DW.getD (c0 + k) 0,
      l108Put ME ((List.range k).flatMap (l108LegE IW DW g0 c0 cy be)) 1, 1)
  · sep_run

end

end MinorDecomp

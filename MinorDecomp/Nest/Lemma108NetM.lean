module

public import MinorDecomp.Nest.Lemma108Legs
public import MinorDecomp.Nest.Lemma108SepMask
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The masks of the network (for `splitEntry`)

`l108NetM` writes the mask of the vertices and the mask of the edges of the network of the
separation step. It takes the words `encParts lsD` of the drawing of Lemma 10.7
and the words `encParts lsJ` of its input. First it writes the masks of the inner region at level
`x` (`l108PartsOr3`, parts `2`, `12 + x`, `14 + 4x` for the vertices and `3`, `16 + 7x`, `18 + 10x`
for the edges). Then it puts `1` at the legs of the gap radial paths of both openings (`l108Legs`).
The offsets of the legs are read from the headers: parts `5`, `6` of the input are the gap radial
paths, parts `4`, `5` of the drawing are their cuts, and part `0` of the input is the cylinder,
whose radial path vertices start at word `10 + 2s` and radial path edges at word `10 + 2s + K` of
its header.

`Lemma108LegsMath.lean` shows that for the input and the drawing of the split the masks are those
of `netV` and `netE`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The masks of the vertices (at `mV`) and of the edges (at `mE`) of the network. -/
wram_def l108NetM (or3P legsP : ℕ) (dw, iw, n, m, x, s, K, mV, mE) {
  z := or3P(dw, 2, 12 + x, 14 + 4 * x, n, mV)
  z := or3P(dw, 3, 16 + 7 * x, 18 + 10 * x, m, mE)
  cy := mem[iw + 1]
  g0 := mem[iw + 6]
  g1 := mem[iw + 7]
  g2 := mem[iw + 8]
  c0 := mem[dw + 5]
  c1 := mem[dw + 6]
  z := legsP(iw, dw, g0, c0, cy, cy + 10 + 2 * s, cy + 10 + 2 * s + K, g1 - g0, mV, mE)
  z := legsP(iw, dw, g1, c1, cy, cy + 10 + 2 * s, cy + 10 + 2 * s + K, g2 - g1, mV, mE)
  return 0
}

/-- The mask of the vertices of the inner region at level `x`, from the words of the drawing. -/
def l108RegVW (lsD : List (List ℕ)) (n x : ℕ) : List ℕ :=
  l108Or3W (encParts lsD) (partStart lsD 2) (partStart lsD (12 + x)) (partStart lsD (14 + 4 * x)) n

/-- The mask of the edges of the inner region at level `x`, from the words of the drawing. -/
def l108RegEW (lsD : List (List ℕ)) (m x : ℕ) : List ℕ :=
  l108Or3W (encParts lsD) (partStart lsD 3) (partStart lsD (16 + 7 * x))
    (partStart lsD (18 + 10 * x)) m

/-- The words of the leg vertices of opening `o`. -/
def l108LegsVW (lsD lsJ : List (List ℕ)) (s o : ℕ) : List ℕ :=
  (List.range (partStart lsJ (6 + o) - partStart lsJ (5 + o))).flatMap
    (l108LegV (encParts lsJ) (encParts lsD) (partStart lsJ (5 + o)) (partStart lsD (4 + o))
      (partStart lsJ 0) (partStart lsJ 0 + 10 + 2 * s))

/-- The words of the leg edges of opening `o`. -/
def l108LegsEW (lsD lsJ : List (List ℕ)) (s K o : ℕ) : List ℕ :=
  (List.range (partStart lsJ (6 + o) - partStart lsJ (5 + o))).flatMap
    (l108LegE (encParts lsJ) (encParts lsD) (partStart lsJ (5 + o)) (partStart lsD (4 + o))
      (partStart lsJ 0) (partStart lsJ 0 + 10 + 2 * s + K))

/-- The facts that the legs of opening `o` need, for masks of `n` and `m` words. -/
def L108NetLegs (lsD lsJ : List (List ℕ)) (n m s K o : ℕ) : Prop :=
  ∀ k < partStart lsJ (6 + o) - partStart lsJ (5 + o),
    L108LegOk (encParts lsJ) (encParts lsD) (partStart lsJ (5 + o)) (partStart lsD (4 + o))
      (partStart lsJ 0) (partStart lsJ 0 + 10 + 2 * s) (partStart lsJ 0 + 10 + 2 * s + K)
      (List.replicate n 0) (List.replicate m 0) k

theorem l108LegOk_len {IW DW : List ℕ} {g0 c0 cy bv be k : ℕ} {MV ME MV' ME' : List ℕ}
    (hV : MV.length = MV'.length) (hE : ME.length = ME'.length)
    (h : L108LegOk IW DW g0 c0 cy bv be MV ME k) : L108LegOk IW DW g0 c0 cy bv be MV' ME' k := by
  unfold L108LegOk at h ⊢
  rw [← hV, ← hE]
  exact h

/-- `l108NetM` writes the masks of the region at level `x` with `1` at the legs of both
openings. -/
def l108NetMSpec (w : ℕ) : Spec (List (List ℕ) × List (List ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (lsD, lsJ, n, m, x, s, K) args => ⨆ (dw : ℕ) (iw : ℕ) (mV : ℕ) (mE : ℕ),
    ⌜args = [dw, iw, n, m, x, s, K, mV, mE] ∧ 3 < 2 ^ w ∧ 19 + 10 * x ≤ lsD.length ∧
      lsJ.length = 7 ∧ n ≤ (lsD.getD 2 []).length ∧ n ≤ (lsD.getD (12 + x) []).length ∧
      n ≤ (lsD.getD (14 + 4 * x) []).length ∧ m ≤ (lsD.getD 3 []).length ∧
      m ≤ (lsD.getD (16 + 7 * x) []).length ∧ m ≤ (lsD.getD (18 + 10 * x) []).length ∧
      L108NetLegs lsD lsJ n m s K 0 ∧ L108NetLegs lsD lsJ n m s K 1 ∧
      dw + (encParts lsD).length < 2 ^ w ∧ iw + (encParts lsJ).length < 2 ^ w ∧
      mV + n < 2 ^ w ∧ mE + m < 2 ^ w ∧ partStart lsJ 0 + 10 + 2 * s + K < 2 ^ w⌝ *
    Assn.list dw (encParts lsD) * Assn.list iw (encParts lsJ) * Assn.free mV n * Assn.free mE m
  post := fun (lsD, lsJ, n, m, x, s, K) args r => ⨆ (dw : ℕ) (iw : ℕ) (mV : ℕ) (mE : ℕ),
    ⌜args = [dw, iw, n, m, x, s, K, mV, mE] ∧ r = 0⌝ *
    Assn.list dw (encParts lsD) * Assn.list iw (encParts lsJ) *
    Assn.list mV (l108Put (l108RegVW lsD n x) (l108LegsVW lsD lsJ s 0 ++ l108LegsVW lsD lsJ s 1) 1) *
    Assn.list mE
      (l108Put (l108RegEW lsD m x) (l108LegsEW lsD lsJ s K 0 ++ l108LegsEW lsD lsJ s K 1) 1)

/-- The time of `l108NetM`. -/
def l108NetMCost (x : List (List ℕ) × List (List ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ) (_ : List ℕ) : ℕ :=
  80 * x.2.2.1 + 80 * x.2.2.2.1 +
    l108LegsCost (encParts x.1) (partStart x.1 4)
      (partStart x.2.1 6 - partStart x.2.1 5) +
    l108LegsCost (encParts x.1) (partStart x.1 5)
      (partStart x.2.1 7 - partStart x.2.1 6) + 300

/-- `l108NetM` meets `l108NetMSpec` in time `l108NetMCost`. -/
theorem l108NetM_meets {w : ℕ} {p : Program} {f or3P legsP : ℕ}
    (hp : p.procs[f]? = some (l108NetM or3P legsP))
    (hor : Meets w p or3P ((l108PartsOr3Spec w).withCost fun x _ => 80 * x.2.2.2.2 + 60))
    (hlegs : Meets w p legsP ((l108LegsSpec w).withCost fun x _ =>
      l108LegsCost x.2.1 x.2.2.2.1 x.2.2.2.2.2.2.2.1)) :
    Meets w p f ((l108NetMSpec w).withCost l108NetMCost) := by
  sep_enter ⟨lsD, lsJ, n, m, x, s, K⟩ with hw hD hJ hn2 hnA hnB hm3 hmA hmB hleg0 hleg1 hdw hiw
    hmV hmE hsK
  unfold l108NetMCost
  have hDl := encParts_length lsD
  have hJl := encParts_length lsJ
  have hcy := encParts_getD_start lsJ (i := 0) (by wr_omega)
  have hg0 := encParts_getD_start lsJ (i := 5) (by wr_omega)
  have hg1 := encParts_getD_start lsJ (i := 6) (by wr_omega)
  have hg2 := encParts_getD_start lsJ (i := 7) (by wr_omega)
  have hc0 := encParts_getD_start lsD (i := 4) (by wr_omega)
  have hc1 := encParts_getD_start lsD (i := 5) (by wr_omega)
  sep_step from (lsD, 2, 12 + x, 14 + 4 * x, n)
  sep_step from (lsD, 3, 16 + 7 * x, 18 + 10 * x, m)
  sep_step
  obtain rfl : cy = partStart lsJ 0 := by rw [hcy_1, ← List.getD_eq_getElem _ 0, hcy]
  sep_step
  obtain rfl : g0 = partStart lsJ 5 := by rw [hg0_1, ← List.getD_eq_getElem _ 0, hg0]
  sep_step
  obtain rfl : g1 = partStart lsJ 6 := by rw [hg1_1, ← List.getD_eq_getElem _ 0, hg1]
  sep_step
  obtain rfl : g2 = partStart lsJ 7 := by rw [hg2_1, ← List.getD_eq_getElem _ 0, hg2]
  sep_step
  obtain rfl : c0 = partStart lsD 4 := by rw [hc0_1, ← List.getD_eq_getElem _ 0, hc0]
  sep_step
  obtain rfl : c1 = partStart lsD 5 := by rw [hc1_1, ← List.getD_eq_getElem _ 0, hc1]
  sep_step from (encParts lsJ, encParts lsD, partStart lsJ 5, partStart lsD 4, partStart lsJ 0,
    partStart lsJ 0 + 10 + 2 * s, partStart lsJ 0 + 10 + 2 * s + K,
    partStart lsJ 6 - partStart lsJ 5, l108RegVW lsD n x, l108RegEW lsD m x)
  all_goals try first
    | (simp only [l108RegVW, l108RegEW, l108Or3W_length]; wr_omega)
    | exact fun k hk => l108LegOk_len
        (by simp [l108RegVW, l108Or3W_length])
        (by simp [l108RegEW, l108Or3W_length]) (hleg0 k hk)
  sep_step from (encParts lsJ, encParts lsD, partStart lsJ 6, partStart lsD 5, partStart lsJ 0,
    partStart lsJ 0 + 10 + 2 * s, partStart lsJ 0 + 10 + 2 * s + K,
    partStart lsJ 7 - partStart lsJ 6, l108Put (l108RegVW lsD n x) (l108LegsVW lsD lsJ s 0) 1,
    l108Put (l108RegEW lsD m x) (l108LegsEW lsD lsJ s K 0) 1)
  all_goals try first
    | (simp only [l108Put_length, l108RegVW, l108RegEW, l108Or3W_length]; wr_omega)
    | exact fun k hk => l108LegOk_len
        (by simp [l108RegVW, l108Or3W_length, l108Put_length])
        (by simp [l108RegEW, l108Or3W_length, l108Put_length]) (hleg1 k hk)
  rw [l108Put_put, l108Put_put]
  sep_run

end

end MinorDecomp

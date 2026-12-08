module

public import MinorDecomp.Lean.TDToSBDStarFin
import MinorDecomp.Lean.TDToSBDStar
import MinorDecomp.Wram.FastArithHook

/-!
# The star and the table of arena edges

The builder of Main Lemma 4.2 starts from the star: one internal node, the center, with one leaf
for each hyperedge of `H(G)`. `tdsStore` writes the table of which vertices are boundary
vertices of hyperedges (`tdsHasE`), builds the star in the empty store (`tdsStar`), and fills
the table of arena edges with the identity (`affWrite`): at first, the arena edge at the center
for hyperedge `e` is `e`. All three steps take `O(N + k)` steps.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Writing `i` at place `i` of a list of length `n`, for each `i < n`, gives `range n`. -/
private lemma affList_range {xs : List ℕ} {n : ℕ} (h : xs.length = n) :
    affList xs 1 0 1 0 n = List.range n := by
  apply List.ext_getElem (by rw [length_affList, h, List.length_range])
  intro i h1 h2
  rw [List.getElem_range, ← List.getD_eq_getElem _ 0 h1]
  rw [length_affList] at h1
  rw [getD_affList_hit (i := i) Nat.one_pos (by rw [List.length_range] at h2; exact h2)
    (by wr_omega) h1]
  wr_omega

wram_def tdsStore (hasEP starP affP : ℕ) (descP, eP, hasP, wP, arP, n, m, nn, len) {
  x := hasEP(eP, m, n, hasP)
  x := starP(descP, eP, n, nn, hasP, wP)
  x := affP(arP, len, 1, 0, 1, 0)
  return 0
}

/-- `tdsStore` makes no random choice. -/
theorem tdsStore_noRand (hasEP starP affP : ℕ) :
    (tdsStore hasEP starP affP).NoRand := by
  wram_no_rand

/-- Input of `tdsStore`. -/
structure StoreIn where
  G : Graph
  L : SBDLayout
  capN : ℕ
  capTE : ℕ
  capA : ℕ
  capV : ℕ
  capE : ℕ
  capI : ℕ
  capVG : ℕ
  buf : List ℕ
  hs : List ℕ
  ar : List ℕ

/-- **The star.** `tdsStore` leaves the star in the store, with all the facts of `StarFacts`,
and the identity as the table of arena edges. -/
@[expose] def tdsStoreSpec (w : ℕ) : Spec StoreIn where
  pre := fun x args => ⨆ (eP : ℕ) (hasP : ℕ) (wP : ℕ) (arP : ℕ),
    ⌜args = [x.L.descP, eP, hasP, wP, arP, x.G.n, x.G.m, x.G.n + x.G.m, x.ar.length] ∧
      x.G.IsValid ∧ x.G.IsSimple ∧
      1 ≤ x.G.n + x.G.m ∧ x.G.n + x.G.m + 1 ≤ x.capN ∧ x.G.n + x.G.m + 2 ≤ x.capTE ∧
      2 * (x.G.n + x.G.m) + 1 ≤ x.capA ∧ x.G.n ≤ x.capV ∧ x.G.n + x.G.m ≤ x.capE ∧
      1 + 2 * (x.G.n + x.G.m) ≤ x.capI ∧ x.G.n ≤ x.capVG ∧
      (emptySBDState x.capN x.capTE x.capA x.capV x.capE x.capI x.capVG).StructValid ∧
      x.L.AddrsOk (emptySBDState x.capN x.capTE x.capA x.capV x.capE x.capI x.capVG) w ∧
      x.buf.length = 2 ∧ x.hs.length = x.G.n ∧
      eP + 2 * x.G.m < 2 ^ w ∧ hasP + x.G.n < 2 ^ w ∧ wP + 2 < 2 ^ w ∧
      x.capE + x.capI + 3 < 2 ^ w ∧ 2 * (x.G.n + x.G.m) + 5 < 2 ^ w ∧
      arP + x.ar.length < 2 ^ w⌝ *
    sbdAssn x.L (emptySBDState x.capN x.capTE x.capA x.capV x.capE x.capI x.capVG) *
    Assn.list eP (edgeWords x.G) * Assn.list hasP x.hs *
    Assn.list wP x.buf * Assn.list arP x.ar
  post := fun x args r => ⨆ (eP : ℕ) (hasP : ℕ) (wP : ℕ) (arP : ℕ) (hg : HGState) (aH : List ℕ)
      (aL : List ℕ) (aV : List ℕ) (aN : List ℕ) (buf' : List ℕ),
    ⌜args = [x.L.descP, eP, hasP, wP, arP, x.G.n, x.G.m, x.G.n + x.G.m, x.ar.length] ∧ r = 0 ∧
      StarFacts x.G (starFin (emptySBDState x.capN x.capTE x.capA x.capV x.capE x.capI x.capVG)
        x.G hg aH aL aV aN) ∧
      StarHGOut x.G (emptySBDState x.capN x.capTE x.capA x.capV x.capE x.capI x.capVG).hg hg
        aH aL aV aN
        (1 + bdSum x.G (x.G.n + x.G.m)) ∧
      x.L.AddrsOk (starFin (emptySBDState x.capN x.capTE x.capA x.capV x.capE x.capI x.capVG)
        x.G hg aH aL aV aN) w⌝ *
    sbdAssn x.L (starFin (emptySBDState x.capN x.capTE x.capA x.capV x.capE x.capI x.capVG)
      x.G hg aH aL aV aN) * Assn.list eP (edgeWords x.G) *
    Assn.list hasP (hasEL x.G x.G.m) * Assn.list wP buf' * Assn.list arP (List.range x.ar.length)

theorem tdsStore_meets {w : ℕ} {p : Program} {f hasEP starP affP : ℕ}
    (hp : p.procs[f]? = some (tdsStore hasEP starP affP))
    (hhas : Meets w p hasEP ((tdsHasESpec w).withCost fun x _ => 14 * x.1.n + 40 * x.1.m + 40))
    (hstar : Meets w p starP ((tdsStarSpec w).withCost fun x _ => 1600 * (x.G.n + x.G.m) + 700))
    (haff : Meets w p affP ((affWriteSpec w).withCost fun x _ => 25 * x.2.1 + 12)) :
    Meets w p f ((tdsStoreSpec w).withCost fun x _ =>
      1640 * (x.G.n + x.G.m) + 25 * x.ar.length + 800) := by
  sep_enter ⟨G, L, capN, capTE, capA, capV, capE, capI, capVG, buf, hs, ar⟩ with hGv hGs hN1
    hcN hcTE hcA hcV hcE hcI hcVG hsv hA hbuf hhs heP hhasP hwP hw hw2 harP
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step from (G, hs)
  sep_step from (StarIn.mk G L capN capTE capA capV capE capI capVG buf)
  simp only [StarIn.S0] at *
  have hF : StarFacts G (starFin (emptySBDState capN capTE capA capV capE capI capVG) G hg aH aL
      aV aN) :=
    starFacts_starFin (capI := capI) hGs hN1 hcN hcTE hcA hcV hcE hcVG h_5 h_1 h_2 h_3 h_4
  have hA' : L.AddrsOk (starFin (emptySBDState capN capTE capA capV capE capI capVG) G hg aH aL
      aV aN) w :=
    hA.of_same_caps rfl rfl rfl rfl h_5.capV h_5.capE h_5.capI
  have hrng := affList_range (xs := ar) rfl
  sep_step from (ar, ar.length, 1, 0, 1, 0)
  rw [hrng]
  sep_run

end MinorDecomp

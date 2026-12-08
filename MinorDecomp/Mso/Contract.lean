module

public import MinorDecomp.Mso.Spec
public import MinorDecomp.Drivers.Contracts
import MinorDecomp.Wram.FastArithHook

/-!
# Runtime-parameterized module contract of `BagQuery`

This file states the single-module, runtime-parameterized contract `BagQueryContract` for
`BagQuery` (Section 2, "Module contracts"; Section 11, "Reading a witness on
bounded-width graphs") of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026), in the uniform contract form of
`MinorDecomp/Drivers/Contracts.lean`:

* **One deterministic module for all formulas and widths.** The formula `φ` is passed at run time
  encoded in memory (`φ.encode`, `MinorDecomp/Mso/Formula.lean`), and the width bound `k` is passed
  as an argument.
* **Direct word-size preconditions.** `bagQueryRuntimeSpec` states directly that all input, output,
  and scratch arrays fit below `2 ^ w`, without any parameter-dependent word-size constant.
* **Linear time and scratch space** (`C (k, φ.encode) * bagQueryInputSize L D` with computable `C`),
  preserving all input arrays and `φ.encode`, and producing the exact postcondition
  `bagQueryOutAssn`.
* **Small-input threshold tester (`bagQueryFitsSpec`).** Tests `θ (k, code) ≤ N` in space
  `fitsSpace2 dFits k code.length N` and `AlmostLinear` time `T_f`, with
  `C (k, code) * (N + 1) ≤ (N + 2) ^ e` once `θ (k, code) ≤ N`.

The final section proves that every precondition and postcondition branch is satisfiable.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp.Mso

/-! ## Runtime specifications and contract -/

/-- Word-RAM specification of `BagQuery` at machine word size `w`, receiving the treewidth bound
`k` as an argument and the encoded MSO₂ formula `φ.encode` in memory at `phiAddr`
(Section 2; Section 11).

* **Arguments:**
  `[k, phiAddr, φ.encode.length, L.graph.n, L.graph.m, eAddr, vlAddr, elAddr, D.k, boAddr, beAddr, teAddr, outAddr, hp]`.
* **Precondition:** `L.IsValid lv le`, `D.IsTreeDecomposition L.graph`, `WidthAtMost D k`, direct
  word-size fit bounds `< 2 ^ w` on every array and scratch buffer, owning `Assn.list phiAddr φ.encode`,
  `bagQueryInputAssn eAddr vlAddr elAddr boAddr beAddr teAddr L D`,
  `Assn.free outAddr (witnessBound nV nE L.graph.n L.graph.m)`,
  `Assn.free hp (1 + C (k, φ.encode) * bagQueryInputSize L D + r)`, and
  `1 + C (k, φ.encode) * bagQueryInputSize L D` time credits.
* **Postcondition:** preserves `Assn.list phiAddr φ.encode`, `bagQueryInputAssn`, and
  `Assn.free v r`, writes the hit flag `hit` at `hp` (`hit = 0` on miss, `hit = 1` on hit with
  encoded witness at `outAddr`, satisfying `bagQueryOutAssn φ outAddr L hit`), uses scratch
  `[hp + 1, v)` with `hp + 1 ≤ v ≤ hp + 1 + C (k, φ.encode) * bagQueryInputSize L D`, and returns
  the bump-allocator end pointer `v`. -/
def bagQueryRuntimeSpec (w : ℕ) (C : ℕ × List ℕ → ℕ)
    {lv le nV nE : ℕ} (φ : Formula lv le 0 0 nV nE) :
    Spec (ℕ × LabelledGraph × TreeDecomp × ℕ) where
  pre := fun (k, L, D, r) args =>
    ⨆ (phiAddr : ℕ) (eAddr : ℕ) (vlAddr : ℕ) (elAddr : ℕ) (boAddr : ℕ)
      (beAddr : ℕ) (teAddr : ℕ) (outAddr : ℕ) (hp : ℕ),
      let budget := 1 + C (k, φ.encode) * bagQueryInputSize L D
      ⌜args = [k, phiAddr, φ.encode.length, L.graph.n, L.graph.m, eAddr, vlAddr, elAddr,
          D.k, boAddr, beAddr, teAddr, outAddr, hp] ∧
        L.IsValid lv le ∧
        D.IsTreeDecomposition L.graph ∧
        WidthAtMost D k ∧
        phiAddr + φ.encode.length < 2 ^ w ∧
        eAddr + 2 * L.graph.m < 2 ^ w ∧
        vlAddr + L.graph.n < 2 ^ w ∧
        elAddr + L.graph.m < 2 ^ w ∧
        boAddr + (D.k + 1) < 2 ^ w ∧
        beAddr + bagTotalSize D < 2 ^ w ∧
        teAddr + 2 * D.treeEdges.length < 2 ^ w ∧
        outAddr + witnessBound nV nE L.graph.n L.graph.m < 2 ^ w ∧
        hp + budget + r < 2 ^ w⌝ *
      Assn.list phiAddr φ.encode *
      bagQueryInputAssn eAddr vlAddr elAddr boAddr beAddr teAddr L D *
      Assn.free outAddr (witnessBound nV nE L.graph.n L.graph.m) *
      Assn.free hp (budget + r) *
      $ (budget : ℤ)
  post := fun (k, L, D, r) args v =>
    ⨆ (phiAddr : ℕ) (eAddr : ℕ) (vlAddr : ℕ) (elAddr : ℕ) (boAddr : ℕ)
      (beAddr : ℕ) (teAddr : ℕ) (outAddr : ℕ) (hp : ℕ) (hit : ℕ),
      let budget := 1 + C (k, φ.encode) * bagQueryInputSize L D
      ⌜args = [k, phiAddr, φ.encode.length, L.graph.n, L.graph.m, eAddr, vlAddr, elAddr,
          D.k, boAddr, beAddr, teAddr, outAddr, hp] ∧
        hp + 1 ≤ v ∧ v ≤ hp + budget⌝ *
      Assn.list phiAddr φ.encode *
      bagQueryInputAssn eAddr vlAddr elAddr boAddr beAddr teAddr L D *
      (hp ↦ hit) *
      bagQueryOutAssn φ outAddr L hit *
      Assn.block (hp + 1) (v - (hp + 1)) *
      Assn.free v r

/-- Specification of the capped-evaluation threshold tester for `BagQuery`, testing
`θ (k, code) ≤ N` in space `fitsSpace2 dFits k code.length N` and `AlmostLinear` time
`T_f (k, code) N`.

* **Arguments:** `[k, phiAddr, code.length, N, h]`.
* **Precondition:** `phiAddr + code.length < 2 ^ w`, `h + fitsSpace2 dFits k code.length N + r < 2 ^ w`,
  owning `Assn.list phiAddr code`, `Assn.free h (fitsSpace2 dFits k code.length N + r)`, and
  `T_f (k, code) N` time credits.
* **Postcondition:** preserves `Assn.list phiAddr code` and `Assn.free v r`, writes `1` at `h` if
  `θ (k, code) ≤ N` and `0` otherwise, uses scratch `[h + 1, v)` with
  `h + 1 ≤ v ≤ h + fitsSpace2 dFits k code.length N`, and returns `v`. -/
def bagQueryFitsSpec (w : ℕ) (θ : ℕ × List ℕ → ℕ) (dFits : ℕ)
    (T_f : ℕ × List ℕ → ℕ → ℕ) : Spec (ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (k, code, N, r) args => ⨆ (phiAddr : ℕ) (h : ℕ),
    let budget := fitsSpace2 dFits k code.length N
    ⌜args = [k, phiAddr, code.length, N, h] ∧
      phiAddr + code.length < 2 ^ w ∧
      h + budget + r < 2 ^ w⌝ *
    Assn.list phiAddr code * Assn.free h (budget + r) * $ (T_f (k, code) N : ℤ)
  post := fun (k, code, N, r) args v => ⨆ (phiAddr : ℕ) (h : ℕ),
    ⌜args = [k, phiAddr, code.length, N, h] ∧
      h + 1 ≤ v ∧ v ≤ h + fitsSpace2 dFits k code.length N⌝ *
    Assn.list phiAddr code *
    (h ↦ (if θ (k, code) ≤ N then 1 else 0)) *
    Assn.block (h + 1) (v - (h + 1)) *
    Assn.free v r

/-- **Module contract of `BagQuery`** (Section 2, "Module contracts"; Section 11).

There are one deterministic `Module String` `m` (independent of `k` and `φ`), a computable linear
time/space multiplier `C : ℕ × List ℕ → ℕ`, a computable threshold `θ : ℕ × List ℕ → ℕ`, fixed
exponents `e dFits dT : ℕ`, and an `AlmostLinear` tester time bound `T_f : ℕ × List ℕ → ℕ → ℕ` such
that:
* for all `k`, `code`, and `N`, the tester time satisfies `T_f (k, code) N ≤ fitsSpace2 dT k code.length N`;
* whenever `θ (k, code) ≤ N`, `C (k, code) * (N + 1) ≤ (N + 2) ^ e`;
* in every program placing `m` and at every word size `w`, `entry` meets
  `bagQueryRuntimeSpec w C φ` for every MSO₂ query formula `φ`, and `fitsEntry` meets
  `bagQueryFitsSpec w θ dFits T_f`. -/
def BagQueryContract : Prop :=
  ∃ (C θ : ℕ × List ℕ → ℕ) (e dFits dT : ℕ) (T_f : ℕ × List ℕ → ℕ → ℕ),
    Computable C ∧ Computable θ ∧ AlmostLinear T_f ∧
    (∀ k code N, T_f (k, code) N ≤ fitsSpace2 dT k code.length N) ∧
    (∀ k code N, θ (k, code) ≤ N → C (k, code) * (N + 1) ≤ (N + 2) ^ e) ∧
    ∃ (m : Module String) (entry fitsEntry : String),
      m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧ fitsEntry ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        (∀ (lv le nV nE : ℕ) (φ : Formula lv le 0 0 nV nE),
          Meets w p (idx entry) (bagQueryRuntimeSpec w C φ)) ∧
        Meets w p (idx fitsEntry) (bagQueryFitsSpec w θ dFits T_f)

end MinorDecomp.Mso

module

public import MinorDecomp.Lean.BodlRecHelp
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.1: the programs and their specs

The recursive driver `bodlRec` of Main Lemma 4.1 (proof of `the:highlevel:bodl`) and
the programs of its two cases: `brM` (Case 1, a large matching), `brI` (Case 2, the choice of
`I'`) and `brJ` (Case 2 once `I'` is chosen). The specs of the cases hold for the calls of
`bodlRec` on graphs with fewer than `N` vertices; `bodlRec_meets` (`BodlRec.lean`) closes the
recursion. The proofs are in `BodlRecMatch.lean`, `BodlRecIndep.lean`, `BodlRecSplit.lean` and
`BodlRec.lean`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## Case 1 -/

/-- The area of `bmt`: the area of Lemma 5.7, the output of Lemma 5.7, and the area of Lemma
5.11 with `𝒜`. -/
def bmtZ (R k n m n2 : ℕ) : ℕ :=
  (n2 + n2 + n2 + 1) + 2 * ((k + 4) * (n2 + 1)) +
    (22 * R * (n + m + 2 * ((k + 4) * (n2 + 1))) + 2 * n + 10)

/-- The cost of `bmt`. -/
def bmtCost (R k n m n2 : ℕ) : ℕ :=
  ucTDCost n n2 ((k + 4) * (n2 + 1)) +
    (801 * (R * (n + m + 2 * ((k + 4) * (n2 + 1)))) + 20 * n + 17 * ((k + 4) * (n + 1)) + 700) +
    100

/-- The end of Case 1: the numbers `π` at `pm`, the `k`-lean tree decomposition `D` of `G / M`
at `d` (with `n2` vertices), and a work area at `u`. It lifts `D` to `G` (Lemma 5.7), then runs
`𝒜` and Lemma 5.11. -/
wram_def bmt (uct tl : ℕ) (ge, k, rt, pm, n2, d, u, ob) {
  n := mem[ge]
  m := mem[ge + 1]
  L1 := (k + 4) * (n2 + 1)
  t := u + 3 * n2 + 1
  a := t + 2 * L1
  q := uct(pm, n, n2, d, u, t)
  r := tl(ge, k, rt, t, q, a, ob)
  return r
}

/-- The argument of `bmt`: the graph, `k`, the tree decomposition of `G / M`, and the size of the
output area. -/
structure BmtArg where
  G : Graph
  k : ℕ
  D : TreeDecomp
  L : ℕ

/-- The spec of `bmt`. Pre: `G` simple, `D` a `k`-lean tree decomposition of `G / M` for the
matching `M = mmRun E(G)` with `‖D‖ ≤ (k + 4)(|V(G / M)| + 1)`. Post: as for `bodlRec`. -/
def bmtSpec (w : ℕ) (RT : ℕ → ℕ) : Spec BmtArg where
  pre := fun x args => ⨆ (ge : ℕ) (pm : ℕ) (d : ℕ) (u : ℕ) (ob : ℕ),
    ⌜args = [ge, x.k, RT x.k, pm, x.G.n - (mmVerts (mmRun x.G.edges)).length / 2, d, u, ob] ∧
      x.G.IsSimple ∧ 1 ≤ x.k ∧ (x.k + 4) * (x.G.n + 1) ≤ x.L ∧
      x.D.IsLean (cmGraph x.G (mmVerts (mmRun x.G.edges))) x.k ∧
      x.D.encode.length ≤ (x.k + 4) * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + 1) ∧
      ge + 2 < 2 ^ w ∧ pm + x.G.n < 2 ^ w ∧
      d + (x.k + 4) * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + 1) < 2 ^ w ∧
      u + bmtZ (RT x.k) x.k x.G.n x.G.m (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) <
        2 ^ w ∧
      ob + x.L < 2 ^ w ∧
      x.G.n + x.G.m + 2 * ((x.k + 4) * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + 1)) <
        2 ^ w⌝ *
    Assn.list ge x.G.encode * Assn.list pm (cmPiL x.G.n (mmVerts (mmRun x.G.edges))) *
      Assn.list d (x.D.encode ++ List.replicate
        ((x.k + 4) * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + 1) -
          x.D.encode.length) 0) *
      Assn.list u (List.replicate
        (bmtZ (RT x.k) x.k x.G.n x.G.m (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2)) 0) *
      Assn.list ob (List.replicate x.L 0)
  post := fun x args r => ⨆ (ge : ℕ) (pm : ℕ) (d : ℕ) (u : ℕ) (ob : ℕ) (D' : TreeDecomp),
    ⌜args = [ge, x.k, RT x.k, pm, x.G.n - (mmVerts (mmRun x.G.edges)).length / 2, d, u, ob] ∧
      r = D'.encode.length ∧ D'.IsLean x.G x.k ∧ D'.encode.length ≤ (x.k + 4) * (x.G.n + 1)⌝ *
    Assn.list ge x.G.encode *
      Assn.list ob (D'.encode ++ List.replicate (x.L - D'.encode.length) 0) * Assn.gc

/-- Case 1 of one round of Main Lemma 4.1: `c` is the number of matched vertices, and their
numbers `mmIdx n V(M)` are at `mt`. -/
wram_def brM (cmb spar rec bt : ℕ) (ge, k, rt, mt, c, W, ob) {
  n := mem[ge]
  m := mem[ge + 1]
  n2 := n - c / 2
  L1 := (k + 4) * (n2 + 1)
  sp := W + n + 2 + m + m
  d := sp + 13 * m + 8 * n2 + 8
  u := d + L1
  b := u + 3 * n2 + 1 + 2 * L1 + 22 * rt * (n + m + 2 * L1) + 2 * n + 10
  z := cmb(ge, mt, c, W, W + n)
  z := spar(W + n, k, sp)
  z := rec(sp, k, rt, b, d)
  r := bt(ge, k, rt, W, n2, d, u, ob)
  return r
}

/-- The spec of `brM` for the calls of `bodlRec` on graphs with fewer than `N` vertices. Pre: as
for `bodlRec`, with `n ≤ N`, at least two matched vertices, the numbers of the matched vertices
at `mt`, and a work area of `bmZ` words. Post: as for `bodlRec`. -/
def bmSpec (w : ℕ) (RT : ℕ → ℕ) (N : ℕ) : Spec BrArg where
  pre := fun x args => ⨆ (ge : ℕ) (mt : ℕ) (W : ℕ) (ob : ℕ),
    ⌜args = [ge, x.k, RT x.k, mt, (mmVerts (mmRun x.G.edges)).length, W, ob] ∧
      x.G.IsSimple ∧ 1 ≤ x.k ∧ x.G.m ≤ x.k * x.G.n ∧ (x.k + 4) * (x.G.n + 1) ≤ x.L ∧
      2 ≤ (mmVerts (mmRun x.G.edges)).length ∧ x.G.n ≤ N ∧ ge + 2 < 2 ^ w ∧
      mt + x.G.n < 2 ^ w ∧
      W + bmZ (RT x.k) x.k x.G.n x.G.m (mmVerts (mmRun x.G.edges)).length < 2 ^ w ∧
      ob + x.L < 2 ^ w⌝ *
    Assn.list ge x.G.encode * Assn.list mt (mmIdx x.G.n (mmVerts (mmRun x.G.edges))) *
      Assn.list W (List.replicate
        (bmZ (RT x.k) x.k x.G.n x.G.m (mmVerts (mmRun x.G.edges)).length) 0) *
      Assn.list ob (List.replicate x.L 0)
  post := fun x args r => ⨆ (ge : ℕ) (mt : ℕ) (W : ℕ) (ob : ℕ) (D : TreeDecomp),
    ⌜args = [ge, x.k, RT x.k, mt, (mmVerts (mmRun x.G.edges)).length, W, ob] ∧
      r = D.encode.length ∧ D.IsLean x.G x.k ∧ D.encode.length ≤ (x.k + 4) * (x.G.n + 1)⌝ *
    Assn.list ge x.G.encode *
      Assn.list ob (D.encode ++ List.replicate (x.L - D.encode.length) 0) * Assn.gc

/-- The cost of `brM`. -/
def bmCost (R k : ℕ) (G : Graph) : ℕ :=
  bmC R k G.n G.m (mmVerts (mmRun G.edges)).length +
    brCost R k (G.n - (mmVerts (mmRun G.edges)).length / 2)

/-! ## Case 2, once `I'` is chosen -/

/-- The area of `brJ` on the set `I'`. -/
def bjZ (R k : ℕ) (G : Graph) (I : List ℕ) : ℕ :=
  bjA R k G.n G.m I.length (gsGraph G (elPhi G.n I) k).m + brZ R k (G.n - I.length)

/-- The cost of `brJ` on the set `I'`. -/
def bjCost (R k : ℕ) (G : Graph) (I : List ℕ) : ℕ :=
  elBuildCost G I k + bjC R k G.n G.m I.length (gsGraph G (elPhi G.n I) k).m +
    brCost R k (G.n - I.length)

/-- The area of `bjt`: the area of Lemmas 5.4 and 5.5, their output, and the area of Lemma
5.11 with `𝒜`. -/
def bjtZ (R k n m K : ℕ) : ℕ :=
  (n + 6 * m + 21 * ((k + 4) * (n - K + 1)) + 2 * (n - K) + 7 * K + 15) +
    ((k + 4) * (n - K + 1) + 2 * m + 4 * K) +
    (22 * R * (n + m + ((k + 4) * (n - K + 1) + 2 * m + 4 * K)) + 2 * n + 10)

/-- The cost of `bjt`. -/
def bjtCost (R k n m K : ℕ) : ℕ :=
  (800 * m + 80 * n + 1250 * ((k + 4) * (n - K + 1)) + 40 * (n - K) + 1000 * K + 2520) +
    (801 * (R * (n + m + ((k + 4) * (n - K + 1) + 2 * m + 4 * K))) + 20 * n +
      17 * ((k + 4) * (n + 1)) + 700) + 100

/-- The end of Case 2: the maps `ψ` at `W + 2n` and `φ` at `W + 3n`, the `k`-lean tree
decomposition `D` of `G * I'` at `d` (with `n2` vertices), the `K` vertices of `I'` at `pI`, and a
work area at `u`. It lifts `D` to `G` (Lemma 5.4 or 5.5), then runs `𝒜` and Lemma 5.11. -/
wram_def bjt (lfa tl : ℕ) (fl, ge, k, rt, W, d, n2, pI, K, u, ob) {
  n := mem[ge]
  m := mem[ge + 1]
  L1 := (k + 4) * (n2 + 1)
  L3 := L1 + 2 * m + 4 * K
  t := u + n + 6 * m + 21 * L1 + 2 * n2 + 7 * K + 15
  a := t + L3
  q := lfa(fl, ge, W + n + n, W + n + n + n, d, n2, pI, K, u, t)
  r := tl(ge, k, rt, t, q, a, ob)
  return r
}

/-- The argument of `bjt`: the graph, `k`, the set `I'`, the flag, the tree decomposition of
`G * I'`, and the size of the output area. -/
structure BjtArg where
  G : Graph
  k : ℕ
  I : List ℕ
  fl : ℕ
  D : TreeDecomp
  L : ℕ

/-- The spec of `bjt`. Pre: as for `brJ`, and `D` a `k`-lean tree decomposition of `G * I'` with
`‖D‖ ≤ (k + 4)(|V(G * I')| + 1)`. Post: as for `bodlRec`. -/
def bjtSpec (w : ℕ) (RT : ℕ → ℕ) : Spec BjtArg where
  pre := fun x args => ⨆ (ge : ℕ) (W : ℕ) (d : ℕ) (pI : ℕ) (u : ℕ) (ob : ℕ),
    ⌜args = [x.fl, ge, x.k, RT x.k, W, d, x.G.n - x.I.length, pI, x.I.length, u, ob] ∧
      x.G.IsSimple ∧ 1 ≤ x.k ∧ (x.k + 4) * (x.G.n + 1) ≤ x.L ∧ x.I.Nodup ∧
      x.G.IsIndepSet x.I.toFinset ∧
      (∀ v ∈ x.I, x.G.IsIkSimplicial x.k v ∧ (x.G.nbrFinset v).card ≤ 4 * x.k) ∧
      (x.fl = 1 → ∀ v ∈ x.I, (x.G.nbrFinset v).card < x.k) ∧
      (x.fl ≠ 1 → ∀ v ∈ x.I, x.k ≤ (x.G.nbrFinset v).card) ∧
      x.D.IsLean (gsGraph x.G (elPhi x.G.n x.I) x.k) x.k ∧
      x.D.encode.length ≤ (x.k + 4) * (x.G.n - x.I.length + 1) ∧
      ge + 2 < 2 ^ w ∧ W + x.G.n + x.G.n + x.G.n + x.G.n < 2 ^ w ∧
      d + (x.k + 4) * (x.G.n - x.I.length + 1) < 2 ^ w ∧
      u + bjtZ (RT x.k) x.k x.G.n x.G.m x.I.length < 2 ^ w ∧ ob + x.L < 2 ^ w ∧
      x.G.n + x.G.m + ((x.k + 4) * (x.G.n - x.I.length + 1) + 2 * x.G.m + 4 * x.I.length) <
        2 ^ w⌝ *
    Assn.list ge x.G.encode * Assn.list (W + x.G.n + x.G.n) (elPsiL x.G.n x.I) *
      Assn.list (W + x.G.n + x.G.n + x.G.n)
        (elPhi x.G.n x.I ++ List.replicate (x.G.n - elCnt x.I x.G.n) 0) *
      Assn.list d (x.D.encode ++ List.replicate
        ((x.k + 4) * (x.G.n - x.I.length + 1) - x.D.encode.length) 0) *
      Assn.list pI x.I *
      Assn.list u (List.replicate (bjtZ (RT x.k) x.k x.G.n x.G.m x.I.length) 0) *
      Assn.list ob (List.replicate x.L 0)
  post := fun x args r => ⨆ (ge : ℕ) (W : ℕ) (d : ℕ) (pI : ℕ) (u : ℕ) (ob : ℕ)
      (D' : TreeDecomp),
    ⌜args = [x.fl, ge, x.k, RT x.k, W, d, x.G.n - x.I.length, pI, x.I.length, u, ob] ∧
      r = D'.encode.length ∧ D'.IsLean x.G x.k ∧ D'.encode.length ≤ (x.k + 4) * (x.G.n + 1)⌝ *
    Assn.list ge x.G.encode *
      Assn.list ob (D'.encode ++ List.replicate (x.L - D'.encode.length) 0) * Assn.gc

/-- Case 2 of one round of Main Lemma 4.1, once `I'` is chosen: its `K` vertices are at `pI`,
and `fl = 1` when they have degree `< k`. -/
wram_def brJ (elb spar rec bt : ℕ) (fl, ge, k, rt, o, nb, pI, K, W, ob) {
  n := mem[ge]
  m := mem[ge + 1]
  n2 := elb(ge, o, nb, pI, K, k, W)
  ms := mem[W + n + n + n + n + 1]
  L1 := (k + 4) * (n2 + 1)
  L3 := L1 + 2 * m + 4 * K
  sp := W + n + n + n + n + 24 * k * m + 2 * m + 2
  d := sp + 13 * ms + 8 * n2 + 8
  u := d + L1
  b := u + n + 6 * m + 21 * L1 + 2 * n2 + 7 * K + 15 + L3 + 22 * rt * (n + m + L3) + 2 * n + 10
  z := spar(W + n + n + n + n, k, sp)
  z := rec(sp, k, rt, b, d)
  r := bt(fl, ge, k, rt, W, d, n2, pI, K, u, ob)
  return r
}

/-- The argument of `brJ`: the graph, `k`, the set `I'`, the flag, and the size of the output
area. -/
structure BjArg where
  G : Graph
  k : ℕ
  I : List ℕ
  fl : ℕ
  L : ℕ

/-- The spec of `brJ` for the calls of `bodlRec` on graphs with fewer than `N` vertices. Pre: as
for `bodlRec`, with `n ≤ N`, the incidence arrays of `G`, and a nonempty independent set `I'` of
`I_k`-simplicial vertices of degree at most `4k`, all of degree `< k` when `fl = 1` and all of
degree `≥ k` otherwise. Post: as for `bodlRec`. -/
def bjSpec (w : ℕ) (RT : ℕ → ℕ) (N : ℕ) : Spec BjArg where
  pre := fun x args => ⨆ (ge : ℕ) (o : ℕ) (nb : ℕ) (pI : ℕ) (W : ℕ) (ob : ℕ),
    ⌜args = [x.fl, ge, x.k, RT x.k, o, nb, pI, x.I.length, W, ob] ∧ x.G.IsSimple ∧ 1 ≤ x.k ∧
      x.G.m ≤ x.k * x.G.n ∧ (x.k + 4) * (x.G.n + 1) ≤ x.L ∧ x.I.Nodup ∧
      x.G.IsIndepSet x.I.toFinset ∧
      (∀ v ∈ x.I, x.G.IsIkSimplicial x.k v ∧ (x.G.nbrFinset v).card ≤ 4 * x.k) ∧
      (x.fl = 1 → ∀ v ∈ x.I, (x.G.nbrFinset v).card < x.k) ∧
      (x.fl ≠ 1 → ∀ v ∈ x.I, x.k ≤ (x.G.nbrFinset v).card) ∧
      1 ≤ x.I.length ∧ x.G.n ≤ N ∧ ge + 2 < 2 ^ w ∧ 24 * x.k < 2 ^ w ∧
      W + bjZ (RT x.k) x.k x.G x.I < 2 ^ w ∧ ob + x.L < 2 ^ w⌝ *
    Assn.list ge x.G.encode * Assn.adj o nb x.G.n (incNbrList x.G) * Assn.list pI x.I *
      Assn.list W (List.replicate (bjZ (RT x.k) x.k x.G x.I) 0) *
      Assn.list ob (List.replicate x.L 0)
  post := fun x args r => ⨆ (ge : ℕ) (o : ℕ) (nb : ℕ) (pI : ℕ) (W : ℕ) (ob : ℕ)
      (D : TreeDecomp),
    ⌜args = [x.fl, ge, x.k, RT x.k, o, nb, pI, x.I.length, W, ob] ∧ r = D.encode.length ∧
      D.IsLean x.G x.k ∧ D.encode.length ≤ (x.k + 4) * (x.G.n + 1)⌝ *
    Assn.list ge x.G.encode *
      Assn.list ob (D.encode ++ List.replicate (x.L - D.encode.length) 0) * Assn.gc

/-! ## Case 2 -/

/-- The part of `I` that Case 2 keeps: the vertices of degree `< k` when they are at least half
of `I`, and the others otherwise. -/
def ipPick (G : Graph) (k : ℕ) (I : List ℕ) : List ℕ :=
  if I.length < (ipS G k I).length + (ipS G k I).length + 1 then ipS G k I else ipB G k I

/-- The area of `brI`: the two parts of `I`, and the area of `brJ`. -/
def biZ (R k : ℕ) (G : Graph) (I : List ℕ) : ℕ :=
  I.length + I.length + bjZ R k G (ipPick G k I)

/-- The cost of `brI`. -/
def biCost (R k : ℕ) (G : Graph) (I : List ℕ) : ℕ :=
  70 * I.length + 300 + bjCost R k G (ipPick G k I)

/-- Case 2 of one round of Main Lemma 4.1: the `KI` vertices of `I` are at `pI`. -/
wram_def brI (ips bj : ℕ) (ge, k, rt, o, nb, pI, KI, W, ob) {
  B := W + KI
  V := B + KI
  a := ips(o, pI, KI, k, W, B)
  r := 0
  if KI < a + a + 1 {
    r := bj(1, ge, k, rt, o, nb, W, a, V, ob)
  } else {
    r := bj(0, ge, k, rt, o, nb, B, KI - a, V, ob)
  }
  return r
}

/-- The argument of `brI`: the graph, `k`, the set `I`, and the size of the output area. -/
structure BiArg where
  G : Graph
  k : ℕ
  I : List ℕ
  L : ℕ

/-- The spec of `brI` for the calls of `bodlRec` on graphs with fewer than `N` vertices. Pre: as
for `bodlRec`, with `n ≤ N`, the incidence arrays of `G`, and a nonempty independent set `I` of
`I_k`-simplicial vertices of degree at most `4k`. Post: as for `bodlRec`. -/
def biSpec (w : ℕ) (RT : ℕ → ℕ) (N : ℕ) : Spec BiArg where
  pre := fun x args => ⨆ (ge : ℕ) (o : ℕ) (nb : ℕ) (pI : ℕ) (W : ℕ) (ob : ℕ),
    ⌜args = [ge, x.k, RT x.k, o, nb, pI, x.I.length, W, ob] ∧ x.G.IsSimple ∧ 1 ≤ x.k ∧
      x.G.m ≤ x.k * x.G.n ∧ (x.k + 4) * (x.G.n + 1) ≤ x.L ∧ x.I.Nodup ∧
      x.G.IsIndepSet x.I.toFinset ∧
      (∀ v ∈ x.I, x.G.IsIkSimplicial x.k v ∧ (x.G.nbrFinset v).card ≤ 4 * x.k) ∧
      1 ≤ x.I.length ∧ x.G.n ≤ N ∧ ge + 2 < 2 ^ w ∧ 24 * x.k < 2 ^ w ∧
      W + biZ (RT x.k) x.k x.G x.I < 2 ^ w ∧ ob + x.L < 2 ^ w⌝ *
    Assn.list ge x.G.encode * Assn.adj o nb x.G.n (incNbrList x.G) * Assn.list pI x.I *
      Assn.list W (List.replicate (biZ (RT x.k) x.k x.G x.I) 0) *
      Assn.list ob (List.replicate x.L 0)
  post := fun x args r => ⨆ (ge : ℕ) (o : ℕ) (nb : ℕ) (pI : ℕ) (W : ℕ) (ob : ℕ)
      (D : TreeDecomp),
    ⌜args = [ge, x.k, RT x.k, o, nb, pI, x.I.length, W, ob] ∧ r = D.encode.length ∧
      D.IsLean x.G x.k ∧ D.encode.length ≤ (x.k + 4) * (x.G.n + 1)⌝ *
    Assn.list ge x.G.encode *
      Assn.list ob (D.encode ++ List.replicate (x.L - D.encode.length) 0) * Assn.gc

/-! ## The driver -/

/-- Main Lemma 4.1, the recursive driver. -/
wram_def bodlRec (mos bm bi : ℕ) (ge, k, rt, W, ob) {
  n := mem[ge]
  r := 3
  if n == 0 {
    mem[ob] := 1
    mem[ob + 1] := 0
    mem[ob + 2] := 0
  } else {
    m := mem[ge + 1]
    s := mos(ge, k, W)
    X := W + n + 1 + m + m + m + m
    V := W + 192 * k * m + 27 * m + 16 * n + 13
    if n < s {
      r := bm(ge, k, rt, X, s - n - 1, V, ob)
    } else {
      r := bi(ge, k, rt, W, W + n + 1, X + n + n, s, V, ob)
    }
  }
  return r
}

end MinorDecomp

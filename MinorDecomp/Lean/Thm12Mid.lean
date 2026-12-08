module

public import MinorDecomp.Lean.Thm12Core
public import MinorDecomp.Lean.Thm12StripG
public import MinorDecomp.Lean.BodlSmallOut
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 1.2: from `G * I` back to `G`

`thMid` is the step `𝒜` once the sizes of `thPar` are known. It removes the vertices without
edges (`thStripG`), finds a `k`-lean tree decomposition `D₀` of `G * I` (`thCore`), and puts the
vertices without edges back as leaves (`smOut`, Lemma 5.4 with empty neighbour lists). The
result is `liftTD G D₀`, which is `k`-lean for `G` (`liftTD_isLean`). The work area at `W` holds,
in this order: the output (`Lout` words), the area of `thStripG`, the answers of `smOut` (`n`
words), its array `E` (`R48 + 1` words), and the area of `thCore`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The input of `thMid`: the graph, the tree decomposition and the sizes. -/
structure MidIn where
  G : Graph
  T : TreeDecomp
  P : ThPar

namespace MidIn

variable (x : MidIn)

/-- The input of `thCore`. -/
abbrev Co : CoreIn := ⟨x.G, x.T, x.P⟩

/-- The words of `thMid`. It is a `def`, so that it stays one atom in the proofs. -/
def Z : ℕ := x.P.Lout + thStripZ x.G.n x.G.m + x.G.n + (x.P.R48 + 1) + x.Co.Z

lemma Z_eq : x.Z = x.P.Lout + thStripZ x.G.n x.G.m + x.G.n + (x.P.R48 + 1) + x.Co.Z := rfl

end MidIn

/-- **The step `𝒜` with the sizes known.** -/
wram_def thMid (stripP coreP outP : ℕ) (ge, dd, W, k, nb, dwB, s45, s47, Q, C, M, Rst, TT, R48,
    room, Lout, n, m, K) {
  h := W + Lout
  n2 := stripP(ge, h)
  Zs := h + (n + 1 + (m + m) + (m + m)) + n
  tw := Zs + (n + n + n + n + (m + m + 2))
  E := tw + n
  X := E + R48 + 1
  d0 := coreP(Zs + n + n + n + n, dd, h, Zs + n + n, k, nb, dwB, s45, s47, Q, C, M, Rst, TT,
    R48, room, n2, m, K, X)
  r := outP(Zs + n + n + n, d0, h + (n + 1 + (m + m) + (m + m)), n - n2, h, h + n + 1, tw, E, W)
  return r
}

/-- The spec of `thMid`. Post: a `k`-lean tree decomposition `D` of `G` at `W`, with
`‖D‖ ≤ Lout`; the result is `‖D‖`. -/
def thMidSpec (w c44 c45 c47 c48 : ℕ) : Spec MidIn where
  pre := fun x args => ⨆ (ge : ℕ) (dd : ℕ) (W : ℕ),
    ⌜args = [ge, dd, W, x.P.k, x.P.nb, x.P.dwB, x.P.s45, x.P.s47, x.P.Q, x.P.C, x.P.M, x.P.Rst,
        x.P.TT, x.P.R48, x.P.room, x.P.Lout, x.G.n, x.G.m, x.T.k] ∧
      x.G.IsSimple ∧ 1 ≤ x.P.k ∧ x.T.IsTreeDecomposition x.G ∧
      x.T.IsUnbreakable x.G (2 * x.P.k) x.P.k ∧
      (∀ s t : Fin x.T.k, x.T.tree.Adj s t → (x.T.bag s ∩ x.T.bag t).card ≤ 2 * x.P.k) ∧
      x.P.c44 = c44 ∧ x.P.c45 = c45 ∧ x.P.c47 = c47 ∧ x.P.c48 = c48 ∧ x.P.n = x.G.n ∧
      x.P.m = x.G.m ∧ x.P.K = x.T.k ∧ x.P.top < 2 ^ w ∧ ge + 2 < 2 ^ w ∧
      dd + x.T.encode.length < 2 ^ w ∧ W + x.Z < 2 ^ w⌝ *
    Assn.list ge x.G.encode * Assn.list dd x.T.encode * Assn.free W x.Z
  post := fun x args r => ⨆ (ge : ℕ) (dd : ℕ) (W : ℕ) (D : TreeDecomp),
    ⌜args = [ge, dd, W, x.P.k, x.P.nb, x.P.dwB, x.P.s45, x.P.s47, x.P.Q, x.P.C, x.P.M, x.P.Rst,
        x.P.TT, x.P.R48, x.P.room, x.P.Lout, x.G.n, x.G.m, x.T.k] ∧ r = D.encode.length ∧
      D.IsLean x.G x.P.k ∧ D.encode.length ≤ x.P.Lout⌝ *
    Assn.list ge x.G.encode * Assn.list dd x.T.encode * Assn.list W D.encode * Assn.gc

/-- The cost of `thMid`. -/
def thMidCost (c44 c45 c47 c48 : ℕ) (x : MidIn) : ℕ :=
  thStripCost x.G.n x.G.m + thCoreCost c44 c45 c47 c48 x.Co + 160 * x.P.R48 + 190 * x.G.n + 300

/-- The number of vertices without edges is `n - |V(G * I)|`. -/
lemma length_isoList (G : Graph) : (isoList G).length = G.n - stripN G := by
  have h1 := length_elPhi (n := G.n) (nodup_isoList G) (fun v hv => (mem_isoList.mp hv).1)
  have h2 : (isoList G).length ≤ G.n := by
    unfold isoList
    exact (List.length_filter_le _ _).trans (List.length_range).le
  unfold stripN
  wr_omega

/-- The length of the encoding of a tree decomposition. -/
lemma td_encode_length (T : TreeDecomp) :
    T.encode.length = start (bagFn T.bags) T.k + T.k + T.treeEdges.length +
      T.treeEdges.length + 2 := by
  have h1 := start_bagFn_take T.bags (le_refl T.bags.length)
  rw [List.take_length] at h1
  have h2 := length_encLists T.bags
  have h3 := length_encPairs T.treeEdges
  have h4 : T.encode.length = (encLists T.bags).length + (encPairs T.treeEdges).length := by
    simp [TreeDecomp.encode]
  unfold TreeDecomp.k
  wr_omega

/-- The vertices without edges add two cells each to the neighbour lists that `smOut` reads. -/
lemma length_smCells_isoList (G : Graph) :
    (smCells (incNbrList G) (isoList G)).length = 2 * (isoList G).length := by
  have hN : ∀ v ∈ isoList G, incNbrList G v = [] := fun v hv => (mem_isoList.mp hv).2
  have hc : smCells (incNbrList G) (isoList G) = smCells (fun _ => []) (isoList G) := by
    unfold smCells
    congr 1
    exact List.map_congr_left fun u hu => by rw [hN u hu]
  rw [hc]
  exact length_smCells_nil (isoList G)

private lemma mid_free_eq (W a b c d e : ℕ) :
    Assn.free W (a + b + c + d + e) = Assn.free W a * Assn.free (W + a) b *
      Assn.free (W + a + b) c * Assn.free (W + a + b + c) d * Assn.free (W + a + b + c + d) e := by
  rw [Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
  simp only [Nat.add_assoc]

private lemma free_cut' (a n N : ℕ) (h : n ≤ N) :
    Assn.free a N = Assn.free a n * Assn.free (a + n) (N - n) := by
  rw [← Assn.free_add']; congr 1; wr_omega

-- The sizes of `ThPar` are values of registers. They are irreducible in this proof, since
-- otherwise the side conditions of the steps try to compute them (they have powers such as
-- `2 ^ (c (k + 1)²)`), which took minutes.
attribute [local irreducible] ThPar.N ThPar.M ThPar.e44 ThPar.s45 ThPar.e45 ThPar.s47 ThPar.e47
  ThPar.eS ThPar.N3 ThPar.SR ThPar.room ThPar.C ThPar.Q ThPar.tX ThPar.TT ThPar.R48 ThPar.Rst
  ThPar.Lout ThPar.nb ThPar.dwB ThPar.list ThPar.top in
theorem thMid_meets {w c44 c45 c47 c48 : ℕ} {p : Program} {f stripP coreP outP : ℕ}
    (hp : p.procs[f]? = some (thMid stripP coreP outP))
    (hstrip : Meets w p stripP ((thStripSpec w).withCost fun G _ => thStripCost G.n G.m))
    (hcore : Meets w p coreP ((thCoreSpec w c44 c45 c47 c48).withCost fun x _ =>
      thCoreCost c44 c45 c47 c48 x))
    (hout : Meets w p outP ((smOutSpec w).withCost fun x _ => smOutCost x)) :
    Meets w p f ((thMidSpec w c44 c45 c47 c48).withCost fun x _ =>
      thMidCost c44 c45 c47 c48 x) := by
  sep_enter ⟨G, T, P⟩ with hG hk hT hU hadh h44 h45 h47 h48 hPn hPm hPK htop hge hdd hW
  have hEZ : elZ G.n G.m 0 = G.n + G.n + G.n + G.n + (G.m + G.m + 2) := by unfold elZ; wr_omega
  have hSZ : thStripZ G.n G.m = G.n + 1 + (G.m + G.m) + (G.m + G.m) + G.n +
      (G.n + G.n + G.n + G.n + (G.m + G.m + 2)) := by
    simp only [thStripZ, thStripA, thIncZ]; rw [hEZ]
  have h8 : 8 < 2 ^ w := by
    have h4 : 4 ≤ 2 ^ (2 * P.k) :=
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (2 * P.k) := Nat.pow_le_pow_right (by norm_num) (by wr_omega)
    have := P.top_eq
    have := P.nb_eq
    wr_omega
  have hLout : P.Lout = G.n * 4 + P.R48 + 3 := by unfold ThPar.Lout; rw [hPn]
  obtain ⟨CZ, hCZ⟩ : ∃ CZ, CoreIn.Z ⟨G, T, P⟩ = CZ := ⟨_, rfl⟩
  have hZ : MidIn.Z ⟨G, T, P⟩ = P.Lout + thStripZ G.n G.m + G.n + (P.R48 + 1) + CZ := by
    rw [← hCZ]; rfl
  rw [hZ] at hW
  sep_apply (show Assn.free W (MidIn.Z ⟨G, T, P⟩) = Assn.free W P.Lout *
      Assn.free (W + P.Lout) (thStripZ G.n G.m) * Assn.free (W + P.Lout + thStripZ G.n G.m) G.n *
      Assn.free (W + P.Lout + thStripZ G.n G.m + G.n) (P.R48 + 1) *
      Assn.free (W + P.Lout + thStripZ G.n G.m + G.n + (P.R48 + 1)) CZ by
    rw [hZ]; exact mid_free_eq W P.Lout (thStripZ G.n G.m) G.n (P.R48 + 1) CZ)
  sep_apply (show Assn.free (W + P.Lout) (thStripZ G.n G.m) =
    Assn.list (W + P.Lout) (List.replicate (thStripZ G.n G.m) 0) from rfl)
  sep_step
  rw [← hh]
  -- the vertices without edges
  have hs1 : h + thStripZ G.n G.m < 2 ^ w := by wr_linarith only [hW, hh]
  sep_step from G
  have hn2 := stripN_le G
  have hIl := length_isoList G
  sep_step
  sep_step
  sep_step
  sep_step
  have hZs' : h + thStripA G.n G.m = Zs := by rw [hZs]; simp only [thStripA, thIncZ]; ring
  have htw' : h + thStripZ G.n G.m = tw := by rw [htw, hZs, hSZ]; ring
  have hE' : tw + G.n = E := hE.symm
  have hX' : E + (P.R48 + 1) = X := by rw [hX]; ring
  rw [hZs', htw', hE', hX']
  -- a lean decomposition `D₀` of `G * I`
  sep_apply (show Assn.adj h (h + G.n + 1) G.n (incNbrList G) =
    Assn.list h (offsets G.n (incNbrList G)) * Assn.list (h + G.n + 1) (targets G.n (incNbrList G))
    from rfl)
  subst hCZ
  have hg2 : Zs + G.n + G.n + G.n + G.n + 2 + 2 * G.m < 2 ^ w := by
    wr_linarith only [hW, hh, htw', htw]
  have hoff : h + G.n + 1 < 2 ^ w := by wr_linarith only [hW, hh, hSZ]
  have hps : Zs + G.n + G.n + G.n < 2 ^ w := by wr_linarith only [hW, hh, htw', htw]
  have hXb : X + CoreIn.Z ⟨G, T, P⟩ < 2 ^ w := by wr_linarith only [hW, hh, htw', hE, hX]
  sep_step from (⟨G, T, P⟩ : CoreIn)
  -- put the vertices without edges back as leaves
  have hD0 := h_1
  have hDR := h_2
  have hd0 := h_3
  have hKD : D0.k ≤ D0.encode.length := by have := td_encode_length D0; wr_omega
  have hphl : (elPhi G.n (isoList G)).length = stripN G := by
    rw [length_elPhi (nodup_isoList G) (fun v hv => (mem_isoList.mp hv).1), hIl]; wr_omega
  have hbl0 : ∀ b ∈ D0.bags, ∀ y ∈ b, y < (elPhi G.n (isoList G)).length := by
    intro b hb y hy
    rw [hphl]
    exact TreeDecomp.bags_lt hD0.1 b hb y hy
  have hbl : ∀ b ∈ D0.bags, ∀ y ∈ b,
      y < (elPhi G.n (isoList G) ++ List.replicate (G.n - stripN G) 0).length := by
    intro b hb y hy
    rw [List.length_append]
    exact Nat.lt_of_lt_of_le (hbl0 b hb y hy) (Nat.le_add_right _ _)
  have hIn : ∀ u ∈ isoList G, u < G.n := fun u hu => (mem_isoList.mp hu).1
  have hlift : smallLiftTD (elPhi G.n (isoList G) ++ List.replicate (G.n - stripN G) 0)
      (incNbrList G) (isoList G) (List.replicate (isoList G).length 0) D0 = liftTD G D0 :=
    smallLiftTD_append_zeros _ _ _ _ _ _ hbl0
  have hlenL := liftTD_encode_length G D0
  have hIl' : (isoList G).length ≤ G.n := by wr_omega
  have hlen : (smallLiftTD (elPhi G.n (isoList G) ++ List.replicate (G.n - stripN G) 0)
      (incNbrList G) (isoList G) (List.replicate (isoList G).length 0) D0).encode.length ≤
      P.Lout := by
    rw [hlift, hlenL, hLout]; wr_omega
  have hlenE : (smallLiftTD (elPhi G.n (isoList G) ++ List.replicate (G.n - stripN G) 0)
      (incNbrList G) (isoList G) (List.replicate (isoList G).length 0) D0).encode.length =
      (liftTD G D0).encode.length := by rw [hlift]
  have hLean : (liftTD G D0).IsLean G P.k := liftTD_isLean hG hk hD0
  have hLL : (liftTD G D0).encode.length ≤ P.Lout := hlenE ▸ hlen
  have hWL : W + P.Lout < 2 ^ w := by wr_linarith only [hW]
  have hdd0 : d0 + D0.encode.length < 2 ^ w := by wr_linarith only [hd0, hXb]
  have hnbS : h + G.n + 1 + start (incNbrList G) G.n < 2 ^ w := by
    rw [start_incNbrList_eq hG.1]; wr_linarith only [hW, hh, hSZ]
  have hKI : D0.k + (isoList G).length < 2 ^ w := by
    wr_linarith only [hKD, hDR, hIl', hW, hLout]
  have h1w : 1 < 2 ^ w := by wr_omega
  have hIl2 : G.n - stripN G = (isoList G).length := hIl.symm
  have hKE : D0.k + 1 ≤ P.R48 + 1 := by wr_omega
  sep_apply free_cut' E (D0.k + 1) (P.R48 + 1) hKE
  sep_apply (show Assn.free E (D0.k + 1) = Assn.list E (List.replicate (D0.k + 1) 0) from rfl)
  sep_apply free_cut' tw (isoList G).length G.n hIl'
  sep_apply (show Assn.free tw (isoList G).length =
    Assn.list tw (List.replicate (isoList G).length 0) from rfl)
  sep_apply (show Assn.free W P.Lout = Assn.list W (List.replicate P.Lout 0) from rfl)
  sep_apply (show Assn.list h (offsets G.n (incNbrList G)) *
    Assn.list (h + G.n + 1) (targets G.n (incNbrList G)) =
    Assn.adj h (h + G.n + 1) G.n (incNbrList G) from rfl)
  have hso : smOutCost ⟨elPhi G.n (isoList G) ++ List.replicate (G.n - stripN G) 0, isoList G,
      D0, G.n, incNbrList G, List.replicate (isoList G).length 0, P.Lout⟩ ≤
      160 * P.R48 + 190 * G.n + 150 := by
    have e : smOutCost ⟨elPhi G.n (isoList G) ++ List.replicate (G.n - stripN G) 0, isoList G,
        D0, G.n, incNbrList G, List.replicate (isoList G).length 0, P.Lout⟩ =
        160 * D0.encode.length + 30 * (smCells (incNbrList G) (isoList G)).length +
          130 * (isoList G).length + 150 := rfl
    rw [e, length_smCells_isoList]
    wr_omega
  have hso' : ((smOutCost ⟨elPhi G.n (isoList G) ++ List.replicate (G.n - stripN G) 0,
      isoList G, D0, G.n, incNbrList G, List.replicate (isoList G).length 0, P.Lout⟩ : ℕ) : ℤ) ≤
      160 * P.R48 + 190 * G.n + 150 := by exact_mod_cast hso
  sep_step from (⟨elPhi G.n (isoList G) ++ List.replicate (G.n - stripN G) 0, isoList G, D0, G.n,
    incNbrList G, List.replicate (isoList G).length 0, P.Lout⟩ : SmOutArg)
  sep_apply (show Assn.list W ((smallLiftTD (elPhi G.n (isoList G) ++
      List.replicate (G.n - stripN G) 0) (incNbrList G) (isoList G)
      (List.replicate (isoList G).length 0) D0).encode ++ List.replicate (P.Lout -
      (smallLiftTD (elPhi G.n (isoList G) ++ List.replicate (G.n - stripN G) 0) (incNbrList G)
      (isoList G) (List.replicate (isoList G).length 0) D0).encode.length) 0) =
      Assn.list W (liftTD G D0).encode * Assn.list (W + (liftTD G D0).encode.length)
        (List.replicate (P.Lout - (liftTD G D0).encode.length) 0) by
    rw [hlift, Assn.list_append])
  sep_step
  -- the time
  have hc : thMidCost c44 c45 c47 c48 ⟨G, T, P⟩ = thStripCost G.n G.m +
      thCoreCost c44 c45 c47 c48 ⟨G, T, P⟩ + 160 * P.R48 + 190 * G.n + 300 := rfl
  rw [hc]
  push_cast
  wr_linarith only [hso']

end MinorDecomp

module

public import MinorDecomp.Nest.DiskSplitHyp
public import MinorDecomp.Nest.Lemma107Full
import Mathlib.Computability.Primrec.Basic
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 10.8 as the paper states it

This file states **Lemma 10.8** (`lem:disk-split`, Section 10, *Two child
cylinders*) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026), as `Lemma108Statement`. The input is that of `DiskSplitHyp.split`.
The output `Lemma108Out` has these parts.

* The deletions, the two-hole disk, and the two child cylinders with `x` cycles and `x/2` radial
  paths per colour.
* The gaps: the transaction contains a planar family `F`, and its two gaps are
  what remains of the society after removing the two minimal boundary intervals of `F`. The
  boundaries of child `c` continue into the matching colours of gap `c`, both in increasing order or
  both in decreasing order ("in its induced order up to a common reversal").
* The legs: each child radial path continues its parent radial path after a leg, which is a
  prefix of the parent radial path. Supported subgraphs of both children extend jointly by the legs:
  the extensions are subgraphs of the parent, meet the society only at the ends of their legs,
  agree with their radial paths on `O_{t-1}` (index `t - 2`), and extensions of disjoint subgraphs
  are disjoint, also across the two children.
* The witness for each child `c`: a red–blue cross in the opposite gap that
  misses the child and its continuations, or a fan whose blue end is in the opposite gap. The
  paths of the fan are planar, separate the two gaps, and miss both children and their
  continuations. "The child" is the vertex set of
  its hole, and its continuations are the legs of its radial paths.

`Lemma108Statement.toDiskSplitHyp` (in `Lemma108ToDiskSplit.lean`) derives `DiskSplitHyp`.

**Indexing.** Gap `0` follows the red boundary in the boundary order: it holds the red radial paths
after all red ends of `F` and the blue radial paths before all blue ends of `F`. Gap `1` holds the
blue radial paths after all blue ends of `F` and the red radial paths before all red ends of `F`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Gaps of a planar family -/

/-- A planar family of a transaction whose path `i` joins red radial path `x + i` to blue radial
path `x + π i`: a nonempty set of paths, no two of which cross. Two paths `i < i'` do not cross when
`π i' < π i`. -/
def IsPlanarFamily {u : ℕ} (π : Equiv.Perm (Fin u)) (F : Finset (Fin u)) : Prop :=
  F.Nonempty ∧ ∀ f ∈ F, ∀ f' ∈ F, f < f' → π f' < π f

/-- Red radial path `i` lies in gap `g` of the planar family `F`. Gap `0` holds the
red radial paths after all red ends `x + f` of `F`, and gap `1` the red radial paths before them. -/
def RedInGap {u : ℕ} (x : ℕ) (F : Finset (Fin u)) (g : Fin 2) (i : ℕ) : Prop :=
  if g = 0 then ∀ f ∈ F, x + f.1 < i else ∀ f ∈ F, i < x + f.1

/-- Blue radial path `j` lies in gap `g` of the planar family `F`. Gap `0` holds the
blue radial paths before all blue ends `x + π f` of `F`, and gap `1` the blue radial paths after
them. -/
def BlueInGap {u : ℕ} (x : ℕ) (π : Equiv.Perm (Fin u)) (F : Finset (Fin u)) (g : Fin 2)
    (j : ℕ) : Prop :=
  if g = 0 then ∀ f ∈ F, j < x + (π f).1 else ∀ f ∈ F, x + (π f).1 < j

/-- Society vertex `w` is the end of a radial path in gap `g` of the planar family `F`: a red radial
path or a blue radial path of the gap. -/
def SiteInGap {S : Society} {t : ℕ} (cyl : BankedCylinder S t) {u : ℕ} (x : ℕ)
    (π : Equiv.Perm (Fin u)) (F : Finset (Fin u)) (g : Fin 2) (w : ℕ) : Prop :=
  (∃ r : Fin (t / 2), (cyl.red r).first = w ∧ RedInGap x F g r.1) ∨
  (∃ j : Fin (t / 2), (cyl.blue j).first = w ∧ BlueInGap x π F g j.1)

/-! ## The parent radial paths of the child radial paths -/

/-- The parent radial path of child radial path `idx`: the red radial path `rMap idx` for the first
`x/2` radial paths, and then the blue radial path `bMap (idx - x/2)`. The same map as `allMap` in
`DiskSplitChildWitness`.
-/
def bankMap {t x : ℕ} (ht : 2 ∣ t) (hx : 2 ∣ x) (rMap bMap : Fin (x / 2) → Fin (t / 2))
    (idx : Fin x) : Fin t :=
  if h : idx.1 < x / 2 then ⟨(rMap ⟨idx.1, h⟩).1, by have := (rMap ⟨idx.1, h⟩).2; wr_omega⟩
  else ⟨t / 2 + (bMap ⟨idx.1 - x / 2, by have := idx.2; wr_omega⟩).1,
    by have := (bMap ⟨idx.1 - x / 2, by have := idx.2; wr_omega⟩).2; wr_omega⟩

/-! ## The witness for one child -/

/-- **The witness for child `c`**, with `contC` the child and its
continuations, and `contAll` both children and their continuations. Either a red–blue cross in
the opposite gap that misses `contC`, or a fan of `x` paths whose blue end is in the opposite gap:
its paths miss `contAll`, its set misses `contC`, and the boundaries of the child are on its
continuing side and are not path ends. The paths are planar: no two of them cross on the society.
They separate the gaps: each path crosses every pair of society vertices with one society vertex in
each gap. -/
def Lemma108Witness (B x : ℕ) {S : Society} {t u : ℕ} (cyl : BankedCylinder S t)
    (π : Equiv.Perm (Fin u)) (F : Finset (Fin u)) (c : Fin 2)
    (rMap bMap : Fin (x / 2) → Fin (t / 2)) (contC contAll : Set ℕ) : Prop :=
  (∃ cw : CrossWitness S cyl,
    RedInGap x F c.rev cw.r₁.1 ∧ RedInGap x F c.rev cw.r₂.1 ∧
      BlueInGap x π F c.rev cw.b₁.1 ∧ BlueInGap x π F c.rev cw.b₂.1 ∧
      Disjoint {v | v ∈ cw.P₁.verts} contC ∧ Disjoint {v | v ∈ cw.P₂.verts} contC) ∨
  (∃ fw : FanWitness S cyl B x,
    BlueInGap x π F c.rev fw.blueIdx.1 ∧
      (∀ i : Fin x, Disjoint {v | v ∈ (fw.rails i).verts} contAll) ∧
      Disjoint (fw.srcSet : Set ℕ) contC ∧
      (∀ idx : Fin (x / 2), ¬ fw.onDiscarded (cyl.red (rMap idx)).first) ∧
      (∀ idx : Fin (x / 2), ¬ fw.onDiscarded (cyl.blue (bMap idx)).first) ∧
      (∀ idx : Fin (x / 2), ∀ i : Fin x, bMap idx ≠ fw.railBlue i) ∧
      (∀ idx : Fin (x / 2), ∀ i : Fin x, rMap idx ≠ fw.railRed i) ∧
      (∀ i₁ i₂ : Fin x, ¬ Crosses S.sites (fw.rails i₁).first (fw.rails i₁).last
        (fw.rails i₂).first (fw.rails i₂).last) ∧
      (∀ i : Fin x, ∀ a b, SiteInGap cyl x π F 0 a → SiteInGap cyl x π F 1 b →
        Crosses S.sites a b (fw.rails i).first (fw.rails i).last))

/-! ## The output -/

/-- **The output of Lemma 10.8** for the parent cylinder `cyl` with `t` cycles,
the matching `π` of the transaction, and the deletion bound `M`. -/
structure Lemma108Out (B x : ℕ) {S : Society} {t : ℕ} (cyl : BankedCylinder S t) (ht : 2 ≤ t)
    (hx : 1 ≤ x) {u : ℕ} (π : Equiv.Perm (Fin u)) (M : ℕ) where
  /-- The deletions. -/
  Z : Finset ℕ
  Z_card : Z.card ≤ M
  Z_nonsociety : ∀ z ∈ Z, z < S.graph.n ∧ z ∉ S.sites
  /-- The planar family whose gaps the children use. -/
  F : Finset (Fin u)
  F_planar : IsPlanarFamily π F
  /-- The child societies, embedded in the two holes. -/
  Sc : Fin 2 → Society
  V : Fin 2 → Set ℕ
  E : Fin 2 → Set ℕ
  Ω : Fin 2 → List ℕ
  emb : (c : Fin 2) → SocietyEmbed (Sc c) S.graph (V c) (E c) (Ω c)
  /-- The disk with two disjoint closed holes. -/
  disk : TwoHoleDisk S.graph
    {v | v < S.graph.n ∧ v ∉ Z}
    {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
      (S.graph.edge ⟨j, h⟩).1 ∉ Z ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z}
    S.sites (V 0) (E 0) (Ω 0) (V 1) (E 1) (Ω 1)
  valid : ∀ c, (Sc c).IsValid
  /-- The child cylinders with `x` cycles and `x/2` radial paths per colour. -/
  cylc : (c : Fin 2) → BankedCylinder (Sc c) x
  /-- The parent radial paths of the boundaries of each child. -/
  rMap : Fin 2 → Fin (x / 2) → Fin (t / 2)
  bMap : Fin 2 → Fin (x / 2) → Fin (t / 2)
  /-- The boundaries of child `c` continue into the matching colours of gap `c`. -/
  red_gap : ∀ c i, RedInGap x F c (rMap c i).1
  blue_gap : ∀ c j, BlueInGap x π F c (bMap c j).1
  /-- In the induced order of the gap, up to a common reversal. -/
  bank_order : ∀ c, (StrictMono (rMap c) ∧ StrictMono (bMap c)) ∨
    (StrictAnti (rMap c) ∧ StrictAnti (bMap c))
  /-- The legs: child radial path `idx` of child `c` continues its parent radial path after the
  leg, a prefix of the parent radial path. -/
  legs : (c : Fin 2) → Fin x → Path
  leg_ray : ∀ c idx, ∃ j j', j < j' ∧ j' <
      (cyl.allRadials (bankMap cyl.ht_even (cylc c).ht_even (rMap c) (bMap c) idx)).verts.length ∧
    legs c idx =
      (cyl.allRadials (bankMap cyl.ht_even (cylc c).ht_even (rMap c) (bMap c) idx)).subpath 0 j ∧
    ((cylc c).allRadials idx).embed (emb c).vEmb (emb c).eEmb =
      (cyl.allRadials (bankMap cyl.ht_even (cylc c).ht_even (rMap c) (bMap c) idx)).subpath j j'
  /-- Child linkages supported at the last child cycle, extended jointly by the legs, form a radial
  path linkage of the parent that agrees with its radial paths on `O_{t-1}`. -/
  extend_paths : ∀ (pairs : Fin 2 → List (ℕ × ℕ)) (Fp : Fin 2 → List Path),
    (∀ c, IsPartialMatching x (pairs c) ∧
      RealizesMatching (Sc c).graph (List.ofFn fun idx => ((cylc c).allRadials idx).first)
        (pairs c) (Fp c) ∧
      (∀ j < (pairs c).length, ∀ v ∈ ((Fp c).getD j ⟨[], []⟩).inner, v ∉ (Sc c).sites) ∧
      IsSupportedAt (Fp c) (selectedRays (cylc c).allRadials (pairs c))
        ((cylc c).closedInnerAt ⟨x - 1, by wr_omega⟩) ((cylc c).C ⟨x - 1, by wr_omega⟩)) →
    IsRayLinkage S cyl.allRadials
      (List.ofFn fun c => (pairs c).map fun q =>
        (gapIndex (bankMap cyl.ht_even (cylc c).ht_even (rMap c) (bMap c)) q.1,
          gapIndex (bankMap cyl.ht_even (cylc c).ht_even (rMap c) (bMap c)) q.2)).flatten
      (List.ofFn fun c => List.zipWith
        (legExtend (legAt (legs c)) (emb c).vEmb (emb c).eEmb) (Fp c) (pairs c)).flatten
      (cyl.outerAt ⟨t - 2, by wr_omega⟩)
  /-- A supported child subgraph extended by the legs of its selected radial paths: a subgraph of
  the parent that meets the society only at the ends of its legs and agrees with its radial paths on
  `O_{t-1}`.
  -/
  extend_sub : ∀ c (H : Subgraph) (Sel : Finset (Fin x)), H.IsSubgraphOf (Sc c).graph →
    SubgraphSupportedAt H (cylc c).allRadials Sel
      ((cylc c).closedInnerAt ⟨x - 1, by wr_omega⟩) ((cylc c).C ⟨x - 1, by wr_omega⟩) →
    (H.extendByLegs (emb c).vEmb (emb c).eEmb (legs c) Sel).IsSubgraphOf S.graph ∧
    (∀ v ∈ (H.extendByLegs (emb c).vEmb (emb c).eEmb (legs c) Sel).verts, v ∈ S.sites →
      ∃ idx ∈ Sel,
        v = (cyl.allRadials (bankMap cyl.ht_even (cylc c).ht_even (rMap c) (bMap c) idx)).first) ∧
    (H.extendByLegs (emb c).vEmb (emb c).eEmb (legs c) Sel).AgreesOn
      (raysOn (fun idx => cyl.allRadials (bankMap cyl.ht_even (cylc c).ht_even (rMap c) (bMap c)
        idx)) Sel)
      (cyl.outerAt ⟨t - 2, by wr_omega⟩)
  /-- Extensions of disjoint supported child subgraphs are disjoint, also across the two children
  ("jointly, preserving disjointness"). -/
  extend_disjoint : ∀ c₁ c₂ (H₁ H₂ : Subgraph) (Sel₁ Sel₂ : Finset (Fin x)),
    H₁.IsSubgraphOf (Sc c₁).graph → H₂.IsSubgraphOf (Sc c₂).graph →
    SubgraphSupportedAt H₁ (cylc c₁).allRadials Sel₁
      ((cylc c₁).closedInnerAt ⟨x - 1, by wr_omega⟩) ((cylc c₁).C ⟨x - 1, by wr_omega⟩) →
    SubgraphSupportedAt H₂ (cylc c₂).allRadials Sel₂
      ((cylc c₂).closedInnerAt ⟨x - 1, by wr_omega⟩) ((cylc c₂).C ⟨x - 1, by wr_omega⟩) →
    (c₁ = c₂ → Disjoint H₁.verts H₂.verts) →
    Disjoint (H₁.extendByLegs (emb c₁).vEmb (emb c₁).eEmb (legs c₁) Sel₁).verts
      (H₂.extendByLegs (emb c₂).vEmb (emb c₂).eEmb (legs c₂) Sel₂).verts
  /-- The witness for each continuing child. -/
  witness : ∀ c, Lemma108Witness B x cyl π F c (rMap c) (bMap c)
    (V c ∪ {v | ∃ idx, v ∈ (legs c idx).verts})
    ((V 0 ∪ {v | ∃ idx, v ∈ (legs 0 idx).verts}) ∪ (V 1 ∪ {v | ∃ idx, v ∈ (legs 1 idx).verts}))

/-- `2 ≤ M x` and `1 ≤ x` for `128 ≤ M ≤ x`. -/
theorem lemma108_two_le {M x : ℕ} (hM : 128 ≤ M) (hx : M ≤ x) : 2 ≤ M * x := by
  have := Nat.mul_le_mul hM hx
  wr_omega

theorem lemma108_one_le {M x : ℕ} (hM : 128 ≤ M) (hx : M ≤ x) : 1 ≤ x := by wr_omega

/-! ## The statement -/

/-- **Lemma 10.8** (`lem:disk-split`), as the paper states it. Given `p ≥ 5` and
`B ≥ 2`, a computable multiple `m p B` of `32` with `m ≥ max {128, p, 2(k² + B)}` (`k = 2B - 1`).
For an even `x ≥ m`, put `t = m x` and `u = t/32`. The input is a `K_p`-minor-free banked
cylinder `cyl` with `t` cycles and no transaction following its radial paths outside the last cycle
with `B` crossing pairs, and a crooked transaction `Q` of order `u` on the radial paths
`x, …, x + u - 1` of each colour, matched by `π`, that agrees with its radial paths outside cycle
`6u + 12` (the restriction at `C_{6u+13}`). The output is a `Lemma108Out`. The running time is the
subject of the program of Lemma 10.8, not of this statement. -/
structure Lemma108Statement where
  m : ℕ → ℕ → ℕ
  hm_comp : Computable₂ m
  hm_div32 : ∀ p B, 5 ≤ p → 2 ≤ B → 32 ∣ m p B
  hm_ge : ∀ p B, 5 ≤ p → 2 ≤ B →
    max 128 (max p (2 * ((2 * B - 1) ^ 2 + B))) ≤ m p B
  split : ∀ {p B x : ℕ} (hp : 5 ≤ p) (hB : 2 ≤ B)
    (_hx_even : 2 ∣ x) (hx_ge : m p B ≤ x)
    {S : Society},
    S.IsValid →
    ¬ (completeGraph p).HasMinor S.graph →
    ∀ (cyl : BankedCylinder S (m p B * x)),
    ¬ HasDisjointCrossingPairs S cyl.allRadials
      (cyl.outerAt ⟨m p B * x - 1, by
        have hm128 : 128 ≤ m p B := le_trans (le_max_left _ _) (hm_ge p B hp hB)
        have : 128 * x ≤ m p B * x := Nat.mul_le_mul_right x hm128
        wr_omega⟩) B →
    ∀ (Q : Transaction) (π : Equiv.Perm (Fin (m p B * x / 32))),
    let u := m p B * x / 32
    Q.IsTransaction S → Q.IsCrooked S.sites → Q.paths.length = u →
    π ⟨0, by
        have hm128 : 128 ≤ m p B := le_trans (le_max_left _ _) (hm_ge p B hp hB)
        have : 128 * x ≤ m p B * x := Nat.mul_le_mul_right x hm128
        wr_omega⟩ ≠
      ⟨u - 1, by
        have hm128 : 128 ≤ m p B := le_trans (le_max_left _ _) (hm_ge p B hp hB)
        have : 128 * x ≤ m p B * x := Nat.mul_le_mul_right x hm128
        wr_omega⟩ →
    (Q.paths.map fun P => (P.first, P.last)) =
      bijectionPairs
        (fun i : Fin u => (cyl.red ⟨x + i.1, by
          have hm128 : 128 ≤ m p B := le_trans (le_max_left _ _) (hm_ge p B hp hB)
          have : 128 * x ≤ m p B * x := Nat.mul_le_mul_right x hm128
          wr_omega⟩).first)
        (fun j : Fin u => (cyl.blue ⟨x + j.1, by
          have hm128 : 128 ≤ m p B := le_trans (le_max_left _ _) (hm_ge p B hp hB)
          have : 128 * x ≤ m p B * x := Nat.mul_le_mul_right x hm128
          wr_omega⟩).first) π →
    IsCoterminal Q.paths
      (List.ofFn (fun i : Fin u => cyl.red ⟨x + i.1, by
          have hm128 : 128 ≤ m p B := le_trans (le_max_left _ _) (hm_ge p B hp hB)
          have : 128 * x ≤ m p B * x := Nat.mul_le_mul_right x hm128
          wr_omega⟩) ++
       List.ofFn (fun j : Fin u => cyl.blue ⟨x + j.1, by
          have hm128 : 128 ≤ m p B := le_trans (le_max_left _ _) (hm_ge p B hp hB)
          have : 128 * x ≤ m p B * x := Nat.mul_le_mul_right x hm128
          wr_omega⟩))
      (cyl.outerAt ⟨6 * u + 12, by
          have hm128 : 128 ≤ m p B := le_trans (le_max_left _ _) (hm_ge p B hp hB)
          have : 128 * x ≤ m p B * x := Nat.mul_le_mul_right x hm128
          wr_omega⟩) →
    Nonempty (Lemma108Out B x cyl
      (lemma108_two_le (le_trans (le_max_left _ _) (hm_ge p B hp hB)) hx_ge)
      (lemma108_one_le (le_trans (le_max_left _ _) (hm_ge p B hp hB)) hx_ge) π (m p B))

end

end MinorDecomp

module

public import MinorDecomp.Nest.DiskSplitHyp
public import MinorDecomp.Nest.DiskSplitPrep
public import MinorDecomp.Nest.Lemma107Full
public import MinorDecomp.Nest.Lemma108Sites
public import MinorDecomp.Surface.Support
import Mathlib.Computability.Primrec.Basic
import MinorDecomp.Wram.FastArithHook

/-!
# The input of Lemma 10.8

Lemma 10.8 (`lem:disk-split`, Section 10) starts from a cylinder with `t = mx`
cycles and a crooked transaction `Q` of order `u = t/32` on two boundaries of radial paths (skip `x`
radial paths of each colour, then take `u`). This file collects the hypotheses of
`DiskSplitHyp.split` in one structure `SplitInput`, and proves the first facts the proof uses.

* `lemma108M`: the constant `m = 512 (D + k² + B)` of Lemma 10.8, with `D = max (D(p), p)` so that
  `D ≥ p` as the paper asks.
* `SplitInput.linkage`: `Q` is a linkage on its `2u` radial paths that agrees with them outside
  cycle `6u + 12` (the restriction at `C_{6u+13}`).
* `SplitInput.path_agrees`: so each path of `Q` agrees with its own two radial paths outside every
  cycle beyond the restricted graph (Lemma 10.3, part 3, through `IsRayLinkage.sub`).
* `SplitInput.pi_last_ne`: the last red end of `Q` is not matched to the first blue end, by
  crookedness.
* `SplitInput.no_perm_crosses`: the matching has no `B` disjoint crossing pairs, by the exclusion.
-/

namespace MinorDecomp

@[expose] public section

/-! ## The constant -/

/-- The constant `m` of Lemma 10.8: `m = 512 (D + k² + B)` with `k = 2B - 1`, where
`D = max (D(p), p)` is the constant of Lemma 10.7 made at least `p`. -/
def lemma108M (D : ℕ → ℕ) (p B : ℕ) : ℕ :=
  512 * (max (D p) p + (2 * B - 1) * (2 * B - 1) + B)

/-- `m` is computable when `D` is. -/
theorem lemma108M_computable {D : ℕ → ℕ} (hD : Computable D) : Computable₂ (lemma108M D) := by
  have h1 : Computable (fun q : ℕ × ℕ => max (D q.1) q.1) :=
    Primrec.nat_max.to_comp.comp (hD.comp Computable.fst) Computable.fst
  have hk : Computable (fun q : ℕ × ℕ => 2 * q.2 - 1) :=
    Primrec.nat_sub.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd) (Computable.const 1)
  have hk2 : Computable (fun q : ℕ × ℕ => (2 * q.2 - 1) * (2 * q.2 - 1)) :=
    Primrec.nat_mul.to_comp.comp hk hk
  have hs : Computable (fun q : ℕ × ℕ =>
      max (D q.1) q.1 + (2 * q.2 - 1) * (2 * q.2 - 1) + q.2) :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp h1 hk2) Computable.snd
  exact Primrec.nat_mul.to_comp.comp (Computable.const 512) hs

/-- `m` is a multiple of `32`. -/
theorem lemma108M_div32 (D : ℕ → ℕ) (p B : ℕ) : 32 ∣ lemma108M D p B :=
  ⟨16 * (max (D p) p + (2 * B - 1) * (2 * B - 1) + B), by unfold lemma108M; ring⟩

/-- `m ≥ max {128, p, 2(k² + B)}`. -/
theorem lemma108M_ge (D : ℕ → ℕ) {p B : ℕ} (hp : 5 ≤ p) :
    max 128 (max p (2 * ((2 * B - 1) ^ 2 + B))) ≤ lemma108M D p B := by
  unfold lemma108M
  rw [sq]
  have hDp : p ≤ max (D p) p := le_max_right _ _
  generalize (2 * B - 1) * (2 * B - 1) = q
  generalize max (D p) p = d at *
  simp only [max_le_iff]
  wr_omega

/-! ## Unions of paths that agree with their radial paths -/

/-- Paths `Ls`, each agreeing on `W` with some of the paths `Rs`, where every path of `Rs` is one
of these, agree on `W` with `Rs` as unions. -/
theorem agreesOn_unionPaths_of_each {Ls Rs : List Path} {W : Subgraph}
    (h : ∀ P ∈ Ls, ∃ l : List Path, P.toSubgraph.AgreesOn (unionPaths l) W ∧ ∀ R ∈ l, R ∈ Rs)
    (hRs : ∀ R ∈ Rs, ∃ P ∈ Ls, ∃ l : List Path,
      P.toSubgraph.AgreesOn (unionPaths l) W ∧ R ∈ l) :
    (unionPaths Ls).AgreesOn (unionPaths Rs) W := by
  constructor
  · ext v
    simp only [unionPaths, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨P, hP, hvP⟩, hvW⟩
      obtain ⟨l, hl, hlR⟩ := h P hP
      have hmem : v ∈ P.toSubgraph.verts ∩ W.verts := ⟨hvP, hvW⟩
      rw [hl.1] at hmem
      obtain ⟨⟨R, hR, hvR⟩, _⟩ := hmem
      exact ⟨⟨R, hlR R hR, hvR⟩, hvW⟩
    · rintro ⟨⟨R, hR, hvR⟩, hvW⟩
      obtain ⟨P, hP, l, hl, hRl⟩ := hRs R hR
      have hmem : v ∈ (unionPaths l).verts ∩ W.verts := ⟨⟨R, hRl, hvR⟩, hvW⟩
      rw [← hl.1] at hmem
      exact ⟨⟨P, hP, hmem.1⟩, hvW⟩
  · ext e
    simp only [unionPaths, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨P, hP, heP⟩, heW⟩
      obtain ⟨l, hl, hlR⟩ := h P hP
      have hmem : e ∈ P.toSubgraph.edges ∩ W.edges := ⟨heP, heW⟩
      rw [hl.2] at hmem
      obtain ⟨⟨R, hR, heR⟩, _⟩ := hmem
      exact ⟨⟨R, hlR R hR, heR⟩, heW⟩
    · rintro ⟨⟨R, hR, heR⟩, heW⟩
      obtain ⟨P, hP, l, hl, hRl⟩ := hRs R hR
      have hmem : e ∈ (unionPaths l).edges ∩ W.edges := ⟨⟨R, hRl, heR⟩, heW⟩
      rw [← hl.2] at hmem
      exact ⟨⟨P, hP, hmem.1⟩, heW⟩

/-- Paths `L i`, each agreeing on `W` with its two radial paths `P (ρ (i, 0))` and `P (ρ (i, 1))`,
are coterminal on `W` with these `2n` radial paths. -/
theorem isCoterminal_ofFn_of_pairs {n K : ℕ} (L : Fin n → Path) (P : Fin K → Path)
    (ρ : Fin n × Fin 2 → Fin K) {W : Subgraph}
    (hagree : ∀ i, (L i).toSubgraph.AgreesOn (unionPaths [P (ρ (i, 0)), P (ρ (i, 1))]) W) :
    IsCoterminal (List.ofFn L)
      (List.ofFn fun k : Fin (n * 2) => P (ρ (finProdFinEquiv.symm k))) W := by
  apply agreesOn_unionPaths_of_each
  · intro Q hQ
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hQ
    refine ⟨_, hagree i, fun R hR => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · exact List.mem_ofFn.mpr ⟨finProdFinEquiv (i, 0), by simp⟩
    · exact List.mem_ofFn.mpr ⟨finProdFinEquiv (i, 1), by simp⟩
  · intro R hR
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hR
    refine ⟨L (finProdFinEquiv.symm k).1, List.mem_ofFn.mpr ⟨_, rfl⟩, _, hagree _, ?_⟩
    have hc : (finProdFinEquiv.symm k).2 = 0 ∨ (finProdFinEquiv.symm k).2 = 1 := by
      rcases h : (finProdFinEquiv.symm k).2 with ⟨c, hc⟩
      interval_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hc with hc | hc
    · have e : finProdFinEquiv.symm k = ((finProdFinEquiv.symm k).1, 0) := Prod.ext rfl hc
      rw [e]; simp
    · have e : finProdFinEquiv.symm k = ((finProdFinEquiv.symm k).1, 1) := Prod.ext rfl hc
      rw [e]; simp

/-! ## The hypotheses of the split -/

/-- `128 x ≤ M x`. -/
theorem lemma108_mul_ge {M x : ℕ} (hM : 128 ≤ M) : 128 * x ≤ M * x := Nat.mul_le_mul_right x hM

/-- The hypotheses of `DiskSplitHyp.split` (Lemma 10.8) for the constant `M`:
a `K_p`-minor-free cylinder `cyl` with `t = Mx` cycles and no `B` crossing pairs outside its last
cycle, and a crooked transaction `Q` of order `u = t/32` on the radial paths `x, …, x + u - 1` of
each colour, matched by `π`, that agrees with its radial paths outside cycle `6u + 12`. -/
structure SplitInput (p B x M : ℕ) where
  hp : 5 ≤ p
  hB : 2 ≤ B
  hx_even : 2 ∣ x
  hM128 : 128 ≤ M
  hM32 : 32 ∣ M
  hxM : M ≤ x
  S : Society
  hS : S.IsValid
  hKp : ¬ (completeGraph p).HasMinor S.graph
  cyl : BankedCylinder S (M * x)
  hnoB : ¬ HasDisjointCrossingPairs S cyl.allRadials
    (cyl.outerAt ⟨M * x - 1, by have := lemma108_mul_ge (x := x) hM128; wr_omega⟩) B
  Q : Transaction
  π : Equiv.Perm (Fin (M * x / 32))
  hQ : Q.IsTransaction S
  hcrook : Q.IsCrooked S.sites
  hlen : Q.paths.length = M * x / 32
  hπ0 : π ⟨0, by have := lemma108_mul_ge (x := x) hM128; wr_omega⟩ ≠
    ⟨M * x / 32 - 1, by have := lemma108_mul_ge (x := x) hM128; wr_omega⟩
  hpairs : (Q.paths.map fun P => (P.first, P.last)) =
    bijectionPairs
      (fun i : Fin (M * x / 32) => (cyl.red ⟨x + i.1, by
        have := lemma108_mul_ge (x := x) hM128; wr_omega⟩).first)
      (fun j : Fin (M * x / 32) => (cyl.blue ⟨x + j.1, by
        have := lemma108_mul_ge (x := x) hM128; wr_omega⟩).first) π
  hcot : IsCoterminal Q.paths
    (List.ofFn (fun i : Fin (M * x / 32) => cyl.red ⟨x + i.1, by
        have := lemma108_mul_ge (x := x) hM128; wr_omega⟩) ++
     List.ofFn (fun j : Fin (M * x / 32) => cyl.blue ⟨x + j.1, by
        have := lemma108_mul_ge (x := x) hM128; wr_omega⟩))
    (cyl.outerAt ⟨6 * (M * x / 32) + 12, by have := lemma108_mul_ge (x := x) hM128; wr_omega⟩)

namespace SplitInput

variable {p B x M : ℕ} (I : SplitInput p B x M)

/-- The number of cycles `t = Mx`. -/
abbrev t (_I : SplitInput p B x M) : ℕ := M * x

/-- The order `u = t/32` of the transaction. -/
abbrev u (_I : SplitInput p B x M) : ℕ := M * x / 32

theorem t_def : I.t = M * x := rfl

theorem u_def : I.u = M * x / 32 := rfl

theorem t_ge : 128 * x ≤ I.t := lemma108_mul_ge I.hM128

theorem x_ge (I : SplitInput p B x M) : 128 ≤ x := le_trans I.hM128 I.hxM

theorem u_ge : 4 * x ≤ I.u := by have := I.t_ge; simp only [SplitInput.t, SplitInput.u] at *; wr_omega

theorem t_eq : I.t = 32 * I.u := by
  obtain ⟨c, hc⟩ := I.hM32
  simp only [SplitInput.t, SplitInput.u, hc]
  rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]

theorem half_eq : I.t / 2 = 16 * I.u := by rw [I.t_eq]; wr_omega

theorem bank_lt (i : ℕ) (hi : i < I.u) : x + i < I.t / 2 := by
  have := I.u_ge; rw [I.half_eq]; wr_omega

/-- The red radial path `x + i` of the red boundary. -/
def bankRed (i : Fin I.u) : Path := I.cyl.red ⟨x + i.1, I.bank_lt i.1 i.2⟩

/-- The blue radial path `x + j` of the blue boundary. -/
def bankBlue (j : Fin I.u) : Path := I.cyl.blue ⟨x + j.1, I.bank_lt j.1 j.2⟩

theorem path_lt (i : Fin I.u) : i.1 < I.Q.paths.length := by rw [I.hlen]; exact i.2

/-- The path of `Q` at the red boundary position `i`. -/
def qPath (i : Fin I.u) : Path := I.Q.paths[i.1]'(I.path_lt i)

theorem qPath_ends (i : Fin I.u) :
    (I.qPath i).first = (I.bankRed i).first ∧ (I.qPath i).last = (I.bankBlue (I.π i)).first := by
  have h := List.getElem_of_eq I.hpairs (by simpa using I.path_lt i)
  simp only [List.getElem_map, bijectionPairs, List.getElem_ofFn, Prod.mk.injEq] at h
  exact h

/-! ### `Q` as a linkage on its radial paths -/

/-- The radial paths of the cylinder are radial paths. -/
theorem allRadials_isRays :
    I.cyl.T.IsRays I.cyl.hR I.cyl.arcChoice I.cyl.hN I.cyl.ht_pos I.cyl.allRadials :=
  ⟨I.cyl.allRadials_orth, I.cyl.allRadials_disj, I.cyl.allRadials_order⟩

/-- The index in `allRadials` of the `k`th radial path of `Q`: the red radial path `x + k` for
`k < u`, then the blue radial path `x + k - u`. -/
def qRayIdx (k : Fin (I.u + I.u)) : Fin I.t :=
  if h : k.1 < I.u then ⟨x + k.1, by have := I.bank_lt k.1 h; have := I.t_def; wr_omega⟩
  else ⟨I.t / 2 + x + (k.1 - I.u), by
    have := I.bank_lt (k.1 - I.u) (by wr_omega); have := I.t_def; wr_omega⟩

theorem qRayIdx_strictMono : StrictMono I.qRayIdx := by
  intro a b hab
  have hab' : a.1 < b.1 := hab
  have h1 := I.bank_lt 0 (by have := I.u_ge; have := I.x_ge; wr_omega)
  have h3 := I.half_eq
  unfold qRayIdx
  split_ifs with ha hb hb <;> simp only [Fin.mk_lt_mk] <;> wr_omega

/-- The `k`th radial path of `Q`. -/
def qRay (k : Fin (I.u + I.u)) : Path := I.cyl.allRadials (I.qRayIdx k)

theorem qRay_def (k : Fin (I.u + I.u)) : I.qRay k = I.cyl.allRadials (I.qRayIdx k) := by
  unfold qRay; rfl

theorem qRayIdx_castAdd (i : Fin I.u) : (I.qRayIdx (Fin.castAdd I.u i)).1 = x + i.1 := by
  have hi : (i : ℕ) < I.u := i.2
  unfold qRayIdx
  simp [hi]

theorem qRayIdx_natAdd (j : Fin I.u) :
    (I.qRayIdx (Fin.natAdd I.u j)).1 = I.t / 2 + x + j.1 := by
  unfold qRayIdx
  simp

theorem qRay_red (i : Fin I.u) : I.qRay (Fin.castAdd I.u i) = I.bankRed i := by
  have hi : (i : ℕ) < I.u := i.2
  have hlt : x + i.1 < M * x / 2 := I.bank_lt i.1 i.2
  have hidx : I.qRayIdx (Fin.castAdd I.u i) = ⟨x + i.1, by have := I.t_def; wr_omega⟩ := by
    unfold qRayIdx; simp [hi]
  rw [qRay, hidx]
  unfold BankedCylinder.allRadials bankRed
  rw [dite_eq_left hlt]

theorem qRay_blue (j : Fin I.u) : I.qRay (Fin.natAdd I.u j) = I.bankBlue j := by
  have hlt : x + j.1 < M * x / 2 := I.bank_lt j.1 j.2
  have hidx : I.qRayIdx (Fin.natAdd I.u j) = ⟨M * x / 2 + x + j.1, by have := I.t_def; wr_omega⟩ := by
    unfold qRayIdx; simp
  rw [qRay, hidx]
  unfold BankedCylinder.allRadials bankBlue
  rw [dite_eq_right (show ¬ (M * x / 2 + x + j.1 < M * x / 2) by wr_omega)]
  congr 1
  apply Fin.ext
  show M * x / 2 + x + j.1 - M * x / 2 = x + j.1
  wr_omega

theorem ofFn_qRay : List.ofFn I.qRay =
    (List.ofFn fun i : Fin I.u => I.bankRed i) ++ List.ofFn fun j : Fin I.u => I.bankBlue j := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.length_ofFn] at h1
  rw [List.getElem_ofFn, List.getElem_append]
  by_cases hk : k < I.u
  · rw [dite_eq_left (by simpa using hk), List.getElem_ofFn]
    exact I.qRay_red ⟨k, hk⟩
  · rw [dite_eq_right (by simpa using hk), List.getElem_ofFn]
    have := I.qRay_blue ⟨k - I.u, by wr_omega⟩
    convert this using 2 <;> apply Fin.ext <;> simp
    wr_omega

theorem qRay_isRays :
    I.cyl.T.IsRays I.cyl.hR I.cyl.arcChoice I.cyl.hN I.cyl.ht_pos I.qRay :=
  I.allRadials_isRays.comp I.qRayIdx I.qRayIdx_strictMono

/-- The pairs of `Q` among its radial paths: red `i` with blue `π i`. -/
def qPairs : List (ℕ × ℕ) := List.ofFn fun i : Fin I.u => (i.1, I.u + (I.π i).1)

theorem qPairs_length : I.qPairs.length = I.u := by simp [qPairs]

theorem qPairs_getElem (i : ℕ) (hi : i < I.qPairs.length) :
    I.qPairs[i] = (i, I.u + (I.π ⟨i, by simpa [qPairs] using hi⟩).1) := by
  simp [qPairs]

theorem qPairs_matching : IsPartialMatching (I.u + I.u) I.qPairs := by
  refine ⟨fun q hq => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    have := (I.π i).2
    have hu : I.u = M * x / 32 := rfl
    have := i.2
    refine ⟨by wr_omega, by wr_omega, by wr_omega⟩
  · rw [qPairs, List.nodup_flatMap]
    refine ⟨fun q hq => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
      have hu : I.u = M * x / 32 := rfl
      have := i.2
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      wr_omega
    · rw [List.pairwise_ofFn]
      intro i j hij a ha hb
      have hne : I.π i ≠ I.π j := fun h => (ne_of_lt hij) (I.π.injective h)
      have hne' : (I.π i).1 ≠ (I.π j).1 := fun h => hne (Fin.ext h)
      have hij' : i.1 < j.1 := hij
      have hu : I.u = M * x / 32 := rfl
      have := i.2
      have := j.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      wr_omega

theorem qPairs_cover : ∀ k < I.u + I.u, ∃ q ∈ I.qPairs, q.1 = k ∨ q.2 = k := by
  intro k hk
  by_cases hku : k < I.u
  · exact ⟨_, List.mem_ofFn.mpr ⟨⟨k, hku⟩, rfl⟩, Or.inl rfl⟩
  · have hu : I.u = M * x / 32 := rfl
    refine ⟨_, List.mem_ofFn.mpr ⟨I.π.symm ⟨k - I.u, by wr_omega⟩, rfl⟩, Or.inr ?_⟩
    simp only [Equiv.apply_symm_apply]
    wr_omega

theorem qPairs_lt : ∀ q ∈ I.qPairs, q.1 < I.u + I.u ∧ q.2 < I.u + I.u := fun q hq =>
  ⟨(I.qPairs_matching.1 q hq).1, (I.qPairs_matching.1 q hq).2.1⟩

/-- The restriction cycle `6u + 12` of the input (`C_{6u+13}`). -/
def crop0 : Fin I.t :=
  ⟨6 * I.u + 12, by have := I.t_eq; have := I.u_ge; have := I.x_ge; wr_omega⟩

/-- **`Q` is a linkage on its radial paths** that agrees with them outside the restriction cycle
`6u + 12`. -/
theorem linkage : IsRayLinkage I.S I.qRay I.qPairs I.Q.paths
    (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN I.crop0) := by
  have hX : ∀ a (ha : a < I.u + I.u), (List.ofFn fun k => (I.qRay k).first).getD a 0 =
      (I.qRay ⟨a, ha⟩).first := fun a ha => by
    rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_ofFn]
  have hXsites : ∀ w ∈ (List.ofFn fun k => (I.qRay k).first), w ∈ I.S.sites := by
    intro w hw
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hw
    exact I.qRay_isRays.first_mem_sites k
  have hQget : ∀ k (hk : k < I.u), I.Q.paths.getD k ⟨[], []⟩ = I.qPath ⟨k, hk⟩ := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by rw [I.hlen]; exact hk)]; rfl
  have hQmem : ∀ k (hk : k < I.u), I.qPath ⟨k, hk⟩ ∈ I.Q.paths := fun k hk =>
    List.getElem_mem _
  refine ⟨I.qPairs_matching, ⟨by rw [I.hlen, I.qPairs_length], fun k hk => ?_,
    fun k₁ hk₁ k₂ hk₂ hne => ?_⟩, fun k hk => ?_, ?_⟩
  · rw [I.qPairs_length] at hk
    rw [I.qPairs_getElem k (by rw [I.qPairs_length]; exact hk), hQget k hk]
    obtain ⟨hpath, hprop⟩ := I.hQ.1 _ (hQmem k hk)
    obtain ⟨hf, hl⟩ := I.qPath_ends ⟨k, hk⟩
    refine ⟨hpath, ?_, ?_, fun w hw hwX => hprop w hw (hXsites w hwX)⟩
    · rw [hX k (by wr_omega), hf]
      exact congrArg Path.first (I.qRay_red ⟨k, hk⟩).symm
    · rw [hX _ (by have := (I.π ⟨k, hk⟩).2; have := I.u_def; wr_omega), hl]
      exact congrArg Path.first (I.qRay_blue (I.π ⟨k, hk⟩)).symm
  · rw [I.qPairs_length] at hk₁ hk₂
    rw [hQget k₁ hk₁, hQget k₂ hk₂, Set.disjoint_left]
    intro v hv1 hv2
    have h := I.hQ.2.1 ⟨k₁, by rw [I.hlen]; exact hk₁⟩ ⟨k₂, by rw [I.hlen]; exact hk₂⟩
      (fun h => hne (Fin.mk.inj h)) v hv1
    exact h hv2
  · rw [I.qPairs_length] at hk
    rw [hQget k hk]
    exact (I.hQ.1 _ (hQmem k hk)).2
  · unfold IsCoterminal
    rw [TracedMap.unionPaths_selectedRays_of_cover I.qPairs_lt I.qPairs_cover, I.ofFn_qRay]
    exact I.hcot

/-- **Each path of `Q` agrees with its own two radial paths** outside every cycle `j` beyond the
restriction cycle (Lemma 10.3, part 3). -/
theorem path_linkage (j : Fin I.t) (hj : I.crop0 < j) (i : Fin I.u) :
    IsRayLinkage I.S I.qRay [(i.1, I.u + (I.π i).1)] [I.qPath i]
      (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN j) := by
  have h := TracedMap.IsRayLinkage.sub I.cyl.hCyl I.qRay_isRays I.linkage hj I.qPairs_cover
    (idx := [i.1]) (List.nodup_singleton _) (by simp [I.qPairs_length])
  simp only [List.map_cons, List.map_nil] at h
  rw [List.getD_eq_getElem _ _ (by rw [I.qPairs_length]; exact i.2),
    I.qPairs_getElem, List.getD_eq_getElem _ _ (by rw [I.hlen]; exact i.2)] at h
  exact h

/-! ### Two consequences of the hypotheses -/

theorem sites_nodup : I.S.sites.Nodup := I.hS.2.1

/-- The ends of `Q` lie in the society in the order of its radial paths. -/
theorem qRay_order : CyclicSublist (List.ofFn fun k => (I.qRay k).first) I.S.sites :=
  I.qRay_isRays.2.2

theorem ofFn_qRay_first : (List.ofFn fun k => (I.qRay k).first) =
    (List.ofFn fun i : Fin I.u => (I.bankRed i).first) ++
      List.ofFn fun j : Fin I.u => (I.bankBlue j).first := by
  have h := congrArg (List.map Path.first) I.ofFn_qRay
  simp only [List.map_append, List.map_ofFn] at h
  exact h

/-- The two boundaries lie in the society in order: the red boundary, then the blue boundary. -/
theorem banks_order : CyclicSublist ((List.ofFn fun i : Fin I.u => (I.bankRed i).first) ++
    List.ofFn fun j : Fin I.u => (I.bankBlue j).first) I.S.sites := by
  rw [← I.ofFn_qRay_first]; exact I.qRay_order

theorem qPath_mem (i : Fin I.u) : I.qPath i ∈ I.Q.paths := List.getElem_mem _

theorem qRay_castAdd (k : Fin (I.u + I.u)) (hk : k.1 < I.u) :
    I.qRay k = I.bankRed ⟨k.1, hk⟩ := by
  rw [← I.qRay_red ⟨k.1, hk⟩]; rfl

theorem qRay_natAdd (k : Fin (I.u + I.u)) (hk : I.u ≤ k.1) :
    I.qRay k = I.bankBlue ⟨k.1 - I.u, by have := k.2; wr_omega⟩ := by
  rw [← I.qRay_blue ⟨k.1 - I.u, by have := k.2; wr_omega⟩]
  congr 1; apply Fin.ext; simp; wr_omega

/-- The ends of the paths of `Q` are the society ends of its radial paths. -/
theorem mem_ends_iff (z : ℕ) : z ∈ I.Q.ends ↔ z ∈ List.ofFn fun k => (I.qRay k).first := by
  unfold Transaction.ends
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_ofFn]
  constructor
  · rintro ⟨P, hP, hz⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hP
    have hi' : i < I.u := by rw [I.hlen] at hi; exact hi
    obtain ⟨hf, hl⟩ := I.qPath_ends ⟨i, hi'⟩
    rcases hz with rfl | rfl
    · exact ⟨Fin.castAdd I.u ⟨i, hi'⟩, by rw [I.qRay_red]; exact hf.symm⟩
    · exact ⟨Fin.natAdd I.u (I.π ⟨i, hi'⟩), by rw [I.qRay_blue]; exact hl.symm⟩
  · rintro ⟨k, rfl⟩
    by_cases hk : k.1 < I.u
    · refine ⟨I.qPath ⟨k.1, hk⟩, I.qPath_mem _, Or.inl ?_⟩
      rw [(I.qPath_ends ⟨k.1, hk⟩).1, I.qRay_castAdd k hk]
    · have hk' : k.1 - I.u < I.u := by wr_omega
      refine ⟨I.qPath (I.π.symm ⟨k.1 - I.u, hk'⟩), I.qPath_mem _, Or.inr ?_⟩
      rw [(I.qPath_ends _).2, Equiv.apply_symm_apply, I.qRay_natAdd k (by wr_omega)]

/-- **The last red end is not matched to the first blue end** (crookedness): else
these two ends would be consecutive among the ends of `Q`. -/
theorem pi_last_ne :
    I.π ⟨I.u - 1, by have := I.u_ge; have := I.x_ge; have := I.u_def; wr_omega⟩ ≠
      ⟨0, by have := I.u_ge; have := I.x_ge; have := I.u_def; wr_omega⟩ := by
  intro h
  have hu : 2 ≤ I.u := by have := I.u_ge; have := I.x_ge; wr_omega
  wr_set xs := List.ofFn fun k => (I.qRay k).first with hxs_def
  have hxs : xs.Nodup := I.qRay_order.nodup I.sites_nodup
  let i₀ : Fin I.u := ⟨I.u - 1, by wr_omega⟩
  apply I.hcrook (I.qPath i₀) (I.qPath_mem i₀)
  obtain ⟨hf, hl⟩ := I.qPath_ends i₀
  have hlen : xs.length = I.u + I.u := by simp [xs]
  have ha : (I.qPath i₀).first = xs[I.u - 1]'(by wr_omega) := by
    rw [hf]; simp only [xs, List.getElem_ofFn]
    rw [I.qRay_castAdd _ (by simp; wr_omega)]
  have hb : (I.qPath i₀).last = xs[I.u]'(by wr_omega) := by
    rw [hl, h]; simp only [xs, List.getElem_ofFn]
    rw [I.qRay_natAdd _ (by simp)]
    congr 2; apply Fin.ext; simp
  rw [ha, hb, CyclicSublist.consecutiveIn_iff I.sites_nodup I.qRay_order I.mem_ends_iff
    (List.getElem_mem _) (List.getElem_mem _),
    consecutiveIn_self_iff hxs (List.getElem_mem _) (List.getElem_mem _)
      (fun e => by have := (List.Nodup.getElem_inj_iff hxs).mp e; wr_omega)]
  left
  rw [List.Nodup.idxOf_getElem hxs, List.Nodup.idxOf_getElem hxs, hlen]
  rw [Nat.sub_add_cancel (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)]

/-- The index of the `k`th radial path of the paths at the boundary positions `idx`: the red radial
path of `idx i` for `c = 0`, and its blue mate for `c = 1`. -/
def pairRay {n : ℕ} (idx : Fin n → Fin I.u) (ic : Fin n × Fin 2) : Fin I.t :=
  I.qRayIdx (if ic.2 = 0 then Fin.castAdd I.u (idx ic.1) else Fin.natAdd I.u (I.π (idx ic.1)))

theorem pairRay_injective {n : ℕ} {idx : Fin n → Fin I.u} (hidx : Function.Injective idx) :
    Function.Injective (I.pairRay idx) := by
  rintro ⟨i, c⟩ ⟨i', c'⟩ h
  have h' := I.qRayIdx_strictMono.injective h
  have hc : c = 0 ∨ c = 1 := by
    rcases c with ⟨c, hc⟩; interval_cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hc' : c' = 0 ∨ c' = 1 := by
    rcases c' with ⟨c', hc'⟩; interval_cases c'
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hv := congrArg Fin.val h'
  rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;>
    simp only [Fin.isValue, ↓reduceIte, Fin.val_castAdd, Fin.val_natAdd, one_ne_zero] at hv
  · rw [hidx (Fin.ext hv)]
  · have := (I.π (idx i')).2; wr_omega
  · have := (I.π (idx i)).2; wr_omega
  · have := I.π.injective (Fin.ext (show (I.π (idx i)).1 = (I.π (idx i')).1 by wr_omega))
    rw [hidx this]

/-- A path of `Q` agrees with its two radial paths outside every cycle beyond the restricted graph.
-/
theorem qPath_agrees (j : Fin I.t) (hj : I.crop0 < j) (i : Fin I.u) :
    (I.qPath i).toSubgraph.AgreesOn
      (unionPaths [I.cyl.allRadials (I.qRayIdx (Fin.castAdd I.u i)),
        I.cyl.allRadials (I.qRayIdx (Fin.natAdd I.u (I.π i)))])
      (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN j) := by
  have h := (I.path_linkage j hj i).2.2.2
  unfold IsCoterminal selectedRays at h
  have hlt : i.1 < I.u + I.u ∧ I.u + (I.π i).1 < I.u + I.u := by
    have := i.2; have := (I.π i).2; have := I.u_def; wr_omega
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dite_eq_left hlt] at h
  have e : unionPaths [I.qPath i] = (I.qPath i).toSubgraph := by
    unfold unionPaths Path.toSubgraph; simp
  rw [e] at h
  exact h

/-- **The matching has no `B` disjoint crossing pairs**: their paths would form a
transaction with `B` crossing pairs that agrees with its radial paths outside the last cycle. -/
theorem no_perm_crosses : ¬ PermHasDisjointCrosses I.π B := by
  rintro ⟨a, b, hcr, hdj⟩
  apply I.hnoB
  let idx : Fin (B + B) → Fin I.u := Fin.append a b
  have hidx : Function.Injective idx := by
    intro k k' hk
    induction k using Fin.addCases with
    | left i =>
      induction k' using Fin.addCases with
      | left i' =>
        simp only [idx, Fin.append_left] at hk
        by_contra hne
        exact (hdj i i' (fun e => hne (by rw [e]))).1 hk
      | right i' =>
        simp only [idx, Fin.append_left, Fin.append_right] at hk
        by_cases he : i = i'
        · subst he; exact absurd hk (ne_of_lt (hcr i).1)
        · exact absurd hk (hdj i i' he).2.1
    | right i =>
      induction k' using Fin.addCases with
      | left i' =>
        simp only [idx, Fin.append_left, Fin.append_right] at hk
        by_cases he : i = i'
        · subst he; exact absurd hk (ne_of_lt (hcr i).1).symm
        · exact absurd hk (hdj i i' he).2.2.1
      | right i' =>
        simp only [idx, Fin.append_right] at hk
        by_contra hne
        exact (hdj i i' (fun e => hne (by rw [e]))).2.2.2 hk
  let L : Fin (B + B) → Path := fun k => I.qPath (idx k)
  have hL : List.ofFn (fun j => I.qPath (a j)) ++ List.ofFn (fun j => I.qPath (b j)) =
      List.ofFn L := by
    rw [← List.ofFn_fin_append]
    congr 1; funext k
    induction k using Fin.addCases with
    | left i => simp only [L, idx, Fin.append_left]
    | right i => simp only [L, idx, Fin.append_right]
  have hB4 : (B + B) * 2 = 4 * B := by ring
  let sel : Fin (4 * B) → Fin I.t := fun k =>
    I.pairRay idx (finProdFinEquiv.symm (Fin.cast hB4.symm k))
  have hjlt : M * x - 1 < M * x := by have := I.t_ge; have := I.x_ge; have := I.t_def; wr_omega
  have hcrop : I.crop0 < ⟨M * x - 1, hjlt⟩ := by
    show 6 * I.u + 12 < M * x - 1
    have := I.t_eq; have := I.u_ge; have := I.x_ge; simp only [SplitInput.t] at *; wr_omega
  refine ⟨fun j => I.qPath (a j), fun j => I.qPath (b j), sel, ?_, ?_, ?_, ?_⟩
  · intro k k' h
    have := I.pairRay_injective hidx h
    exact Fin.cast_injective _ (finProdFinEquiv.symm.injective this)
  · rw [hL]
    refine ⟨fun P hP => ?_, fun i j hij v hv hv' => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hP
      exact I.hQ.1 _ (I.qPath_mem _)
    · simp only [Fin.getElem_fin, List.getElem_ofFn] at hv hv'
      have hne : idx ⟨i.1, by simpa using i.2⟩ ≠ idx ⟨j.1, by simpa using j.2⟩ :=
        fun e => hij (Fin.ext (by simpa using congrArg Fin.val (hidx e)))
      have := I.hQ.2.1 ⟨(idx ⟨i.1, by simpa using i.2⟩).1, I.path_lt _⟩
        ⟨(idx ⟨j.1, by simpa using j.2⟩).1, I.path_lt _⟩
        (fun e => hne (Fin.ext (Fin.mk.inj e))) v hv
      exact this hv'
    · obtain ⟨A, B', hA, hB', hAB, hends⟩ := I.hQ.2.2
      exact ⟨A, B', hA, hB', hAB, fun P hP => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hP
        exact hends _ (I.qPath_mem _)⟩
  · intro j
    obtain ⟨ha1, ha2⟩ := I.qPath_ends (a j)
    obtain ⟨hb1, hb2⟩ := I.qPath_ends (b j)
    rw [ha1, ha2, hb1, hb2]
    have hne : a j ≠ b j := ne_of_lt (hcr j).1
    have hne' : I.π (a j) ≠ I.π (b j) := fun e => hne (I.π.injective e)
    exact (Crosses.two_banks_iff I.sites_nodup (fun i => (I.bankRed i).first)
      (fun j => (I.bankBlue j).first) I.banks_order hne hne').mpr (Or.inl (hcr j))
  · have hcot := isCoterminal_ofFn_of_pairs L I.cyl.allRadials (I.pairRay idx)
      (W := I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN ⟨M * x - 1, hjlt⟩) (fun k => by
        have h := I.qPath_agrees ⟨M * x - 1, hjlt⟩ hcrop (idx k)
        have e0 : I.pairRay idx (k, 0) = I.qRayIdx (Fin.castAdd I.u (idx k)) := by
          simp [pairRay]
        have e1 : I.pairRay idx (k, 1) = I.qRayIdx (Fin.natAdd I.u (I.π (idx k))) := by
          simp [pairRay]
        rw [e0, e1]; exact h)
    rw [List.ofFn_congr hB4] at hcot
    rw [hL]
    exact hcot

end SplitInput

end

end MinorDecomp

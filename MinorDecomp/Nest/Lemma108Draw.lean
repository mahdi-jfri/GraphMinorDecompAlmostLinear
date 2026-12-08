module

public import MinorDecomp.Nest.Lemma108Band
import MinorDecomp.Wram.FastArithHook

/-!
# The input of Lemma 10.7 in the proof of Lemma 10.8

Lemma 10.8 (`lem:disk-split`) draws the planar group of `PlanarChoice` and its
guards with Lemma 10.7. This file builds the input of `Lemma107KindStatement` for the planar kind.

* The radial paths: Lemma 10.7 wants the radial paths indexed so that no gap wraps around the end of
  the index range (`BandKind.InGap`). So the radial paths of the parent are read from the first red
  end of the group on (`rotRay`).
* The band: the block radial paths `blk` are the red ends of the group and then its blue ends, and
  the linkage is the group, followed by the guards (`linkage107`).
* The chosen gap radial paths of each gap: `x` red and `x` blue legs from the unused radial paths at
  the ends of the boundaries, and the guard ends in the gap (`gapSet`).
-/

namespace MinorDecomp

@[expose] public section

namespace SplitInput

variable {p B x M : ℕ} (I : SplitInput p B x M)

/-! ## Rotated radial paths -/

/-- The parent radial path `k + a` (modulo `t`). -/
def rotBack (a : ℕ) (k : Fin I.t) : Fin I.t := ⟨(k.1 + a) % I.t, Nat.mod_lt _ I.cyl.ht_pos⟩

/-- The radial paths of the parent read from radial path `a` on. -/
def rotRay (a : ℕ) (k : Fin I.t) : Path := I.cyl.allRadials (I.rotBack a k)

/-- The index among the rotated radial paths of the parent radial path `i`. -/
def rotIdx (a : ℕ) (i : Fin I.t) : Fin I.t := ⟨(i.1 + I.t - a) % I.t, Nat.mod_lt _ I.cyl.ht_pos⟩

theorem rotIdx_val_of_le {a : ℕ} {i : Fin I.t} (h : a ≤ i.1) : (I.rotIdx a i).1 = i.1 - a := by
  have := i.2
  unfold rotIdx
  simp only
  rw [show i.1 + I.t - a = (i.1 - a) + I.t by wr_omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by wr_omega)]

theorem rotIdx_val_of_lt {a : ℕ} (ha : a ≤ I.t) {i : Fin I.t} (h : i.1 < a) :
    (I.rotIdx a i).1 = i.1 + I.t - a := by
  unfold rotIdx
  exact Nat.mod_eq_of_lt (by wr_omega)

theorem rotBack_rotIdx {a : ℕ} (ha : a ≤ I.t) (i : Fin I.t) : I.rotBack a (I.rotIdx a i) = i := by
  apply Fin.ext
  show ((I.rotIdx a i).1 + a) % I.t = i.1
  have := i.2
  by_cases h : a ≤ i.1
  · rw [I.rotIdx_val_of_le h, Nat.sub_add_cancel h, Nat.mod_eq_of_lt i.2]
  · rw [I.rotIdx_val_of_lt ha (by wr_omega), show i.1 + I.t - a + a = i.1 + I.t by wr_omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

theorem rotIdx_injective {a : ℕ} (ha : a ≤ I.t) : Function.Injective (I.rotIdx a) := by
  intro i j h
  rw [← I.rotBack_rotIdx ha i, ← I.rotBack_rotIdx ha j, h]

theorem rotBack_injective (a : ℕ) : Function.Injective (I.rotBack a) := by
  intro k₁ k₂ h
  have h' : (k₁.1 + a) % I.t = (k₂.1 + a) % I.t := congrArg Fin.val h
  have h'' : k₁.1 % I.t = k₂.1 % I.t := Nat.ModEq.add_right_cancel' a h'
  rw [Nat.mod_eq_of_lt k₁.2, Nat.mod_eq_of_lt k₂.2] at h''
  exact Fin.ext h''

theorem rotRay_rotIdx {a : ℕ} (ha : a ≤ I.t) (i : Fin I.t) :
    I.rotRay a (I.rotIdx a i) = I.cyl.allRadials i := by
  rw [rotRay, I.rotBack_rotIdx ha]

/-- The rotated radial paths are radial paths. -/
theorem rotRay_isRays (a : ℕ) :
    I.cyl.T.IsRays I.cyl.hR I.cyl.arcChoice I.cyl.hN I.cyl.ht_pos (I.rotRay a) := by
  refine ⟨fun k => I.cyl.allRadials_orth _, fun i j hij =>
    I.cyl.allRadials_disj _ _ (fun h => hij (I.rotBack_injective a h)), ?_⟩
  have e : (List.ofFn fun k => (I.rotRay a k).first) =
      (List.ofFn fun i => (I.cyl.allRadials i).first).rotate a := by
    apply List.ext_getElem (by simp)
    intro k h1 h2
    rw [List.getElem_rotate]
    simp [rotRay, rotBack]
  rw [e]
  exact I.cyl.allRadials_order.rotate a

/-! ## The radial paths of `Q` among the rotated radial paths -/

/-- The index among the radial paths rotated by `a` of radial path `k` of `Q`. -/
def qRot (a : ℕ) (k : Fin (I.u + I.u)) : Fin I.t := I.rotIdx a (I.qRayIdx k)

theorem qRot_injective {a : ℕ} (ha : a ≤ I.t) : Function.Injective (I.qRot a) :=
  (I.rotIdx_injective ha).comp I.qRayIdx_strictMono.injective

theorem qRay_eq_rot {a : ℕ} (ha : a ≤ I.t) : I.qRay = fun k => I.rotRay a (I.qRot a k) := by
  funext k
  rw [qRot, I.rotRay_rotIdx ha, I.qRay_def]

theorem qRot_castAdd {a : ℕ} (i : Fin I.u) (h : a ≤ x + i.1) :
    (I.qRot a (Fin.castAdd I.u i)).1 = x + i.1 - a := by
  rw [qRot, I.rotIdx_val_of_le (by rw [I.qRayIdx_castAdd]; exact h), I.qRayIdx_castAdd]

theorem qRot_castAdd_of_lt {a : ℕ} (ha : a ≤ I.t) (i : Fin I.u) (h : x + i.1 < a) :
    (I.qRot a (Fin.castAdd I.u i)).1 = x + i.1 + I.t - a := by
  rw [qRot, I.rotIdx_val_of_lt ha (by rw [I.qRayIdx_castAdd]; exact h), I.qRayIdx_castAdd]

theorem qRot_natAdd {a : ℕ} (j : Fin I.u) (h : a ≤ I.t / 2 + x) :
    (I.qRot a (Fin.natAdd I.u j)).1 = I.t / 2 + x + j.1 - a := by
  rw [qRot, I.rotIdx_val_of_le (by rw [I.qRayIdx_natAdd]; wr_omega), I.qRayIdx_natAdd]

/-! ## Red and blue radial paths and the legs -/

/-- The parent radial path index of the red radial path `i`. -/
def redRay (i : Fin (I.t / 2)) : Fin I.t := ⟨i.1, by have := i.2; have := I.cyl.ht_pos; wr_omega⟩

/-- The parent radial path index of the blue radial path `j`. -/
def blueRay (j : Fin (I.t / 2)) : Fin I.t :=
  ⟨I.t / 2 + j.1, by have := j.2; have := I.cyl.ht_even; wr_omega⟩

/-- The red legs of gap `o` as red radial path indices: the last `x` red radial paths for gap `0`,
and the first `x` red radial paths for gap `1`. -/
def redLeg (o : ℕ) (i : Fin x) : Fin (I.t / 2) :=
  if o = 0 then ⟨I.t / 2 - x + i.1, by have := i.2; have := I.half_eq; have := I.u_ge; wr_omega⟩
  else ⟨i.1, by have := i.2; have := I.half_eq; have := I.u_ge; wr_omega⟩

/-- The blue legs of gap `o` as blue radial path indices: the first `x` blue radial paths for gap
`0`, and the last `x` blue radial paths for gap `1`. -/
def blueLeg (o : ℕ) (j : Fin x) : Fin (I.t / 2) :=
  if o = 0 then ⟨j.1, by have := j.2; have := I.half_eq; have := I.u_ge; wr_omega⟩
  else ⟨I.t / 2 - x + j.1, by have := j.2; have := I.half_eq; have := I.u_ge; wr_omega⟩

theorem allRadials_redRay (i : Fin (I.t / 2)) : I.cyl.allRadials (I.redRay i) = I.cyl.red i := by
  unfold BankedCylinder.allRadials SplitInput.redRay
  simp only [i.2, ↓reduceDIte]

theorem allRadials_blueRay (j : Fin (I.t / 2)) :
    I.cyl.allRadials (I.blueRay j) = I.cyl.blue j := by
  unfold BankedCylinder.allRadials SplitInput.blueRay
  simp only [show ¬ I.t / 2 + j.1 < I.t / 2 by wr_omega, ↓reduceDIte]
  congr 1
  apply Fin.ext
  simp

/-! ## The band -/

variable {I} {r : ℕ} (pc : I.PlanarChoice r)

namespace PlanarChoice

/-- The red boundary position of the first path of the group. -/
def sel0 : ℕ := (pc.sel ⟨0, pc.hr⟩).1

/-- The radial paths are read from the red end of the first path of the group on. -/
def shift : ℕ := x + pc.sel0

theorem sel_lt (j : Fin r) : (pc.sel j).1 < I.u := (pc.sel j).2

theorem sel0_le (j : Fin r) : pc.sel0 ≤ (pc.sel j).1 :=
  pc.sel_mono.monotone (show (⟨0, pc.hr⟩ : Fin r) ≤ j from Nat.zero_le _)

theorem sel_le_last (j : Fin r) : (pc.sel j).1 ≤ (pc.sel ⟨r - 1, by have := pc.hr; wr_omega⟩).1 :=
  pc.sel_mono.monotone (show j.1 ≤ r - 1 by have := j.2; wr_omega)

theorem pi_last_le (j : Fin r) :
    (I.π (pc.sel ⟨r - 1, by have := pc.hr; wr_omega⟩)).1 ≤ (I.π (pc.sel j)).1 :=
  pc.sel_anti.antitone (show j.1 ≤ r - 1 by have := j.2; wr_omega)

theorem pi_le_first (j : Fin r) : (I.π (pc.sel j)).1 ≤ (I.π (pc.sel ⟨0, pc.hr⟩)).1 :=
  pc.sel_anti.antitone (show (0 : ℕ) ≤ j.1 from Nat.zero_le _)

theorem sel0_lt : pc.sel0 < I.u := pc.sel_lt ⟨0, pc.hr⟩

theorem shift_le : pc.shift ≤ I.t := by
  have := pc.sel0_lt
  have := I.u_ge; have := I.t_eq
  unfold shift
  wr_omega

theorem two_r (i : Fin (BandKind.planar.blocks * r)) : i.1 < 2 * r := i.2

/-- The block radial paths: the red ends of the group in order, then its blue ends in order. -/
def blk : Fin (BandKind.planar.blocks * r) → Fin I.t := fun i =>
  if h : i.1 < r then I.qRot pc.shift (Fin.castAdd I.u (pc.sel ⟨i.1, h⟩))
  else I.qRot pc.shift (Fin.natAdd I.u (I.π (pc.sel ⟨2 * r - 1 - i.1, by
    have := two_r i; wr_omega⟩)))

theorem blk_of_lt (i : Fin (BandKind.planar.blocks * r)) (h : i.1 < r) :
    pc.blk i = I.qRot pc.shift (Fin.castAdd I.u (pc.sel ⟨i.1, h⟩)) := by
  unfold blk; simp only [h, ↓reduceDIte]

theorem blk_of_ge (i : Fin (BandKind.planar.blocks * r)) (h : r ≤ i.1) :
    pc.blk i = I.qRot pc.shift (Fin.natAdd I.u (I.π (pc.sel ⟨2 * r - 1 - i.1, by
      have := two_r i; wr_omega⟩))) := by
  unfold blk; simp only [show ¬ i.1 < r by wr_omega, ↓reduceDIte]

theorem blk_val_of_lt (i : Fin (BandKind.planar.blocks * r)) (h : i.1 < r) :
    (pc.blk i).1 = (pc.sel ⟨i.1, h⟩).1 - pc.sel0 := by
  have := pc.sel0_le ⟨i.1, h⟩
  rw [pc.blk_of_lt i h, I.qRot_castAdd _ (by unfold shift; wr_omega)]
  unfold shift
  wr_omega

theorem blk_val_of_ge (i : Fin (BandKind.planar.blocks * r)) (h : r ≤ i.1) :
    (pc.blk i).1 = I.t / 2 + (I.π (pc.sel ⟨2 * r - 1 - i.1, by
      have := two_r i; wr_omega⟩)).1 - pc.sel0 := by
  have := pc.sel0_lt
  have := I.half_eq
  have := I.u_ge
  rw [pc.blk_of_ge i h, I.qRot_natAdd _ (by unfold shift; wr_omega)]
  unfold shift
  wr_omega

theorem blk_strictMono : StrictMono pc.blk := by
  intro i j hij
  have hij' : i.1 < j.1 := hij
  have hi2 := two_r i
  have hj2 := two_r j
  have hu := I.u_ge
  have ht := I.half_eq
  have := pc.sel0_lt
  show (pc.blk i).1 < (pc.blk j).1
  by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
  · rw [pc.blk_val_of_lt i hi, pc.blk_val_of_lt j hj]
    have := pc.sel0_le ⟨i.1, hi⟩
    have : (pc.sel ⟨i.1, hi⟩) < pc.sel ⟨j.1, hj⟩ := pc.sel_mono (show i.1 < j.1 from hij')
    have : (pc.sel ⟨i.1, hi⟩).1 < (pc.sel ⟨j.1, hj⟩).1 := this
    wr_omega
  · rw [pc.blk_val_of_lt i hi, pc.blk_val_of_ge j (by wr_omega)]
    have := pc.sel_lt ⟨i.1, hi⟩
    wr_omega
  · wr_omega
  · rw [pc.blk_val_of_ge i (by wr_omega), pc.blk_val_of_ge j (by wr_omega)]
    have h1 : I.π (pc.sel ⟨2 * r - 1 - i.1, by wr_omega⟩) <
        I.π (pc.sel ⟨2 * r - 1 - j.1, by wr_omega⟩) :=
      pc.sel_anti (show 2 * r - 1 - j.1 < 2 * r - 1 - i.1 by wr_omega)
    have h1' : (I.π (pc.sel ⟨2 * r - 1 - i.1, by wr_omega⟩)).1 <
        (I.π (pc.sel ⟨2 * r - 1 - j.1, by wr_omega⟩)).1 := h1
    wr_omega

/-- A radial path index in gap `0`: beyond the red boundary and before the blue boundary. -/
theorem inGap0_of {j : ℕ}
    (h1 : (pc.sel ⟨r - 1, by have := pc.hr; wr_omega⟩).1 - pc.sel0 < j)
    (h2 : j < I.t / 2 + (I.π (pc.sel ⟨r - 1, by have := pc.hr; wr_omega⟩)).1 - pc.sel0) :
    BandKind.planar.InGap r pc.blk 0 j := by
  have hu := I.u_ge
  have ht := I.half_eq
  have := pc.sel0_lt
  simp only [BandKind.InGap, ite_true]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [pc.blk_val_of_lt i hi]
    have := pc.sel_le_last ⟨i.1, hi⟩
    wr_omega
  · have hi2 := two_r i
    rw [pc.blk_val_of_ge i hi]
    have := pc.pi_last_le ⟨2 * r - 1 - i.1, by wr_omega⟩
    wr_omega

/-- A radial path index in gap `1`: beyond the blue boundary. -/
theorem inGap1_of {j : ℕ} (h : I.t / 2 + (I.π (pc.sel ⟨0, pc.hr⟩)).1 - pc.sel0 < j) :
    BandKind.planar.InGap r pc.blk 1 j := by
  have hu := I.u_ge
  have ht := I.half_eq
  have := pc.sel0_lt
  simp only [BandKind.InGap, one_ne_zero, ite_false]
  intro i
  have hi2 := two_r i
  by_cases hi : i.1 < r
  · rw [pc.blk_val_of_lt i hi]
    have := pc.sel_lt ⟨i.1, hi⟩
    wr_omega
  · rw [pc.blk_val_of_ge i (by wr_omega)]
    have := pc.pi_le_first ⟨2 * r - 1 - i.1, by wr_omega⟩
    wr_omega

/-! ## The guards -/

theorem guards_out : ∀ g ∈ pc.guards, g.1 < pc.sel0 ∨
    (pc.sel ⟨r - 1, by have := pc.hr; wr_omega⟩).1 < g.1 := by
  intro g hg
  have hlast := pc.sel_le_last ⟨0, pc.hr⟩
  rcases pc.guards_spec with ⟨m, hm, hm'⟩ | ⟨gL1, gL2, gR1, gR2, hg4, h1, h2, h3, h4, h5, h6, h7,
    h8⟩
  · rw [hm, List.mem_singleton] at hg
    subst hg
    rcases hm' with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  · rw [hg4] at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    have e1 : gL1.1 < gL2.1 := h1
    have e2 : gL2.1 < (pc.sel ⟨0, pc.hr⟩).1 := h2
    have e6 : (pc.sel ⟨r - 1, by have := pc.hr; wr_omega⟩).1 < gR1.1 := h5
    have e7 : gR1.1 < gR2.1 := h6
    unfold sel0
    rcases hg with rfl | rfl | rfl | rfl <;> wr_omega

theorem guards_pi_out : ∀ g ∈ pc.guards,
    (I.π g).1 < (I.π (pc.sel ⟨r - 1, by have := pc.hr; wr_omega⟩)).1 ∨
      (I.π (pc.sel ⟨0, pc.hr⟩)).1 < (I.π g).1 := by
  intro g hg
  rcases pc.guards_spec with ⟨m, hm, hm'⟩ | ⟨gL1, gL2, gR1, gR2, hg4, h1, h2, h3, h4, h5, h6, h7,
    h8⟩
  · rw [hm, List.mem_singleton] at hg
    subst hg
    rcases hm' with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rw [hg4] at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    have e3 : (I.π (pc.sel ⟨0, pc.hr⟩)).1 < (I.π gL1).1 := h3
    have e4 : (I.π gL1).1 < (I.π gL2).1 := h4
    have e8 : (I.π gR1).1 < (I.π gR2).1 := h7
    have e9 : (I.π gR2).1 < (I.π (pc.sel ⟨r - 1, by have := pc.hr; wr_omega⟩)).1 := h8
    rcases hg with rfl | rfl | rfl | rfl <;> wr_omega

theorem guards_nodup : pc.guards.Nodup := by
  rcases pc.guards_spec with ⟨m, hm, _⟩ | ⟨gL1, gL2, gR1, gR2, hg4, h1, h2, h3, h4, h5, h6, h7,
    h8⟩
  · rw [hm]; exact List.nodup_singleton m
  · rw [hg4]
    have e1 : gL1.1 < gL2.1 := h1
    have e2 : gL2.1 < (pc.sel ⟨0, pc.hr⟩).1 := h2
    have e6 : (pc.sel ⟨r - 1, by have := pc.hr; wr_omega⟩).1 < gR1.1 := h5
    have e7 : gR1.1 < gR2.1 := h6
    have hlast := pc.sel_le_last ⟨0, pc.hr⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;> wr_omega

/-! ## The linkage of the band and the guards -/

/-- The positions in `Q` of the group. -/
def selIdx : List ℕ := List.ofFn fun j : Fin r => (pc.sel j).1

/-- The positions in `Q` of the group, then of the guards. -/
def idx : List ℕ := pc.selIdx ++ pc.guards.map Fin.val

theorem idx_nodup : pc.idx.Nodup := by
  unfold idx selIdx
  rw [List.nodup_append]
  refine ⟨List.nodup_ofFn.mpr fun a b h => pc.sel_mono.injective (Fin.ext h),
    (List.nodup_map_iff Fin.val_injective).mpr pc.guards_nodup, ?_⟩
  intro a ha b hb hab
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hb
  have := pc.sel0_le j
  have := pc.sel_le_last j
  rcases pc.guards_out g hg with h | h <;> wr_omega

theorem idx_lt : ∀ a ∈ pc.idx, a < I.qPairs.length := by
  intro a ha
  rw [I.qPairs_length]
  unfold idx selIdx at ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact (pc.sel j).2
  · obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
    exact g.2

/-- The linkage of the band: the paths of the group. -/
def bandL : List Path := pc.selIdx.map fun a => I.Q.paths.getD a ⟨[], []⟩

/-- The specified additional paths. -/
def guardPaths : List Path := (pc.guards.map Fin.val).map fun a => I.Q.paths.getD a ⟨[], []⟩

/-- The radial path pairs of the guards. -/
def guardPairs : List (ℕ × ℕ) :=
  ((pc.guards.map Fin.val).map fun a => I.qPairs.getD a (0, 0)).map fun q =>
    (gapIndex (I.qRot pc.shift) q.1, gapIndex (I.qRot pc.shift) q.2)

theorem bandL_length : pc.bandL.length = (BandKind.planar.pairs r).length := by
  simp [bandL, selIdx, BandKind.pairs]

theorem bandRayPairs_eq : bandRayPairs .planar r pc.blk =
    (pc.selIdx.map fun a => I.qPairs.getD a (0, 0)).map fun q =>
      (gapIndex (I.qRot pc.shift) q.1, gapIndex (I.qRot pc.shift) q.2) := by
  unfold bandRayPairs BandKind.pairs selIdx
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have hs := (pc.sel ⟨j, h1⟩).2
  have hp := (I.π (pc.sel ⟨j, h1⟩)).2
  rw [List.getD_eq_getElem _ _ (by rw [I.qPairs_length]; exact hs), I.qPairs_getElem]
  have hu : I.u = M * x / 32 := rfl
  rw [gapIndex_of_lt _ (by wr_omega), gapIndex_of_lt _ (by wr_omega)]
  have hb1 : j < BandKind.planar.blocks * r := by show j < 2 * r; wr_omega
  have hb2 : 2 * r - 1 - j < BandKind.planar.blocks * r := by show 2 * r - 1 - j < 2 * r; wr_omega
  unfold blkIdx
  rw [dite_eq_left hb1, dite_eq_left hb2, pc.blk_of_lt ⟨j, hb1⟩ h1,
    pc.blk_of_ge ⟨2 * r - 1 - j, hb2⟩ (by show r ≤ 2 * r - 1 - j; wr_omega)]
  have e : pc.sel ⟨2 * r - 1 - (2 * r - 1 - j), by wr_omega⟩ = pc.sel ⟨j, h1⟩ :=
    congrArg pc.sel (Fin.ext (by simp only; wr_omega))
  simp only [e]
  rfl

/-- **The input linkage of Lemma 10.7**: the group and the guards, on the rotated radial paths,
agree with their radial paths outside every cycle `c` beyond the restriction cycle of `Q`. -/
theorem linkage107 (c : Fin I.t) (hc : I.crop0 < c) :
    IsRayLinkage I.S (I.rotRay pc.shift) (bandRayPairs .planar r pc.blk ++ pc.guardPairs)
      (pc.bandL ++ pc.guardPaths) (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN c) := by
  have h := TracedMap.IsRayLinkage.sub I.cyl.hCyl I.qRay_isRays I.linkage hc I.qPairs_cover
    pc.idx_nodup pc.idx_lt
  rw [I.qRay_eq_rot pc.shift_le] at h
  have h2 := IsRayLinkage.reindex (I.qRot_injective pc.shift_le)
    (fun i => (I.rotRay_isRays pc.shift).first_mem_sites i) h
  unfold idx at h2
  simp only [List.map_append] at h2
  rw [pc.bandRayPairs_eq]
  exact h2

theorem guardPairs_mem {q : ℕ × ℕ} (hq : q ∈ pc.guardPairs) : ∃ g ∈ pc.guards,
    q = ((I.qRot pc.shift (Fin.castAdd I.u g)).1,
      (I.qRot pc.shift (Fin.natAdd I.u (I.π g))).1) := by
  unfold guardPairs at hq
  simp only [List.map_map, List.mem_map, Function.comp_apply] at hq
  obtain ⟨g, hg, rfl⟩ := hq
  refine ⟨g, hg, ?_⟩
  have hu : I.u = M * x / 32 := rfl
  have := (I.π g).2
  rw [List.getD_eq_getElem _ _ (by rw [I.qPairs_length]; exact g.2), I.qPairs_getElem,
    gapIndex_of_lt _ (by wr_omega), gapIndex_of_lt _ (by wr_omega)]
  rfl

/-- The red end of a guard, among the rotated radial paths. -/
theorem guard_red_val (g : Fin I.u) :
    (g.1 < pc.sel0 ∧ (I.qRot pc.shift (Fin.castAdd I.u g)).1 = g.1 + I.t - pc.sel0) ∨
    (pc.sel0 ≤ g.1 ∧ (I.qRot pc.shift (Fin.castAdd I.u g)).1 = g.1 - pc.sel0) := by
  have := I.u_ge; have := I.t_eq; have := pc.sel0_lt
  by_cases h : g.1 < pc.sel0
  · left
    refine ⟨h, ?_⟩
    rw [I.qRot_castAdd_of_lt pc.shift_le g (by unfold shift; wr_omega)]
    unfold shift; wr_omega
  · right
    refine ⟨by wr_omega, ?_⟩
    rw [I.qRot_castAdd g (by unfold shift; wr_omega)]
    unfold shift; wr_omega

/-- The blue end of a path of `Q`, among the rotated radial paths. -/
theorem blue_val (g : Fin I.u) :
    (I.qRot pc.shift (Fin.natAdd I.u (I.π g))).1 = I.t / 2 + (I.π g).1 - pc.sel0 := by
  have := I.u_ge; have := I.half_eq; have := pc.sel0_lt
  rw [I.qRot_natAdd _ (by unfold shift; wr_omega)]
  unfold shift; wr_omega

/-- A radial path index outside both boundaries: beyond the red boundary, and before or beyond the
blue boundary. -/
theorem outsideBanks_of {j : ℕ}
    (h1 : (pc.sel ⟨r - 1, by have := pc.hr; wr_omega⟩).1 - pc.sel0 < j)
    (h2 : j < I.t / 2 + (I.π (pc.sel ⟨r - 1, by have := pc.hr; wr_omega⟩)).1 - pc.sel0 ∨
      I.t / 2 + (I.π (pc.sel ⟨0, pc.hr⟩)).1 - pc.sel0 < j) :
    OutsideBanks r pc.blk j := by
  rcases h2 with h2 | h2
  · exact outsideBanks_iff.mpr ⟨0, pc.inGap0_of h1 h2⟩
  · exact outsideBanks_iff.mpr ⟨1, pc.inGap1_of h2⟩

/-- The guard ends lie outside both boundaries. -/
theorem guardPairs_outside : ∀ q ∈ pc.guardPairs,
    OutsideBanks r pc.blk q.1 ∧ OutsideBanks r pc.blk q.2 := by
  intro q hq
  obtain ⟨g, hg, rfl⟩ := pc.guardPairs_mem hq
  dsimp only
  have := I.u_ge; have := I.t_eq; have := I.half_eq; have := pc.sel0_lt; have := I.u_def
  have hgu := g.2
  have hπ := (I.π g).2
  have hs0 := (I.π (pc.sel ⟨0, pc.hr⟩)).2
  have hlast := pc.sel_le_last ⟨0, pc.hr⟩
  have hfirst := pc.sel0_le ⟨r - 1, by have := pc.hr; wr_omega⟩
  have hsl := pc.sel_lt ⟨r - 1, by have := pc.hr; wr_omega⟩
  refine ⟨?_, ?_⟩
  · apply pc.outsideBanks_of
    · rcases pc.guard_red_val g with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
      · wr_omega
      · rcases pc.guards_out g hg with h' | h' <;> wr_omega
    · rcases pc.guard_red_val g with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
      · right; wr_omega
      · left
        have := (I.π (pc.sel ⟨r - 1, by have := pc.hr; wr_omega⟩)).2
        wr_omega
  · rw [pc.blue_val g]
    apply pc.outsideBanks_of
    · wr_omega
    · rcases pc.guards_pi_out g hg with h | h
      · left; wr_omega
      · right; wr_omega

/-! ## The chosen gap radial paths -/

/-- The chosen gap radial paths of gap `o`, among the rotated radial paths: its red and blue legs
and the guard ends in the gap. -/
noncomputable def gapSet (o : Fin BandKind.planar.openings) : Finset (Fin I.t) := by
  classical
  exact Finset.univ.filter fun k =>
    ((∃ i : Fin x, k = I.rotIdx pc.shift (I.redRay (I.redLeg o.1 i))) ∨
      (∃ j : Fin x, k = I.rotIdx pc.shift (I.blueRay (I.blueLeg o.1 j))) ∨
      (∃ g ∈ pc.guards, k = I.qRot pc.shift (Fin.castAdd I.u g) ∨
        k = I.qRot pc.shift (Fin.natAdd I.u (I.π g)))) ∧
    BandKind.planar.InGap r pc.blk o.1 k.1

/-- The number of chosen gap radial paths of gap `o`. -/
noncomputable def nG (o : Fin BandKind.planar.openings) : ℕ := (pc.gapSet o).card

/-- The chosen gap radial paths of gap `o` in order. -/
noncomputable def gap (o : Fin BandKind.planar.openings) : Fin (pc.nG o) → Fin I.t :=
  fun k => (pc.gapSet o).orderEmbOfFin rfl k

theorem gap_strictMono (o : Fin BandKind.planar.openings) : StrictMono (pc.gap o) :=
  ((pc.gapSet o).orderEmbOfFin rfl).strictMono

theorem gap_mem (o : Fin BandKind.planar.openings) (k : Fin (pc.nG o)) :
    pc.gap o k ∈ pc.gapSet o :=
  (pc.gapSet o).orderEmbOfFin_mem rfl k

theorem mem_gapSet {o : Fin BandKind.planar.openings} {k : Fin I.t} :
    k ∈ pc.gapSet o ↔
      ((∃ i : Fin x, k = I.rotIdx pc.shift (I.redRay (I.redLeg o.1 i))) ∨
        (∃ j : Fin x, k = I.rotIdx pc.shift (I.blueRay (I.blueLeg o.1 j))) ∨
        (∃ g ∈ pc.guards, k = I.qRot pc.shift (Fin.castAdd I.u g) ∨
          k = I.qRot pc.shift (Fin.natAdd I.u (I.π g)))) ∧
      BandKind.planar.InGap r pc.blk o.1 k.1 := by
  classical
  unfold gapSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem gap_inGap (o : Fin BandKind.planar.openings) (k : Fin (pc.nG o)) :
    BandKind.planar.InGap r pc.blk o.1 (pc.gap o k).1 :=
  (pc.mem_gapSet.mp (pc.gap_mem o k)).2

/-- Every element of the gap set is a chosen gap radial path. -/
theorem exists_gap_of_mem {o : Fin BandKind.planar.openings} {a : Fin I.t}
    (ha : a ∈ pc.gapSet o) : ∃ k, pc.gap o k = a := by
  have := (pc.gapSet o).range_orderEmbOfFin rfl
  have ha' : a ∈ Set.range ((pc.gapSet o).orderEmbOfFin rfl) := by rw [this]; exact ha
  obtain ⟨k, hk⟩ := ha'
  exact ⟨k, hk⟩

theorem redLeg_rot_val0 (i : Fin x) :
    (I.rotIdx pc.shift (I.redRay (I.redLeg 0 i))).1 = I.t / 2 - x + i.1 - pc.shift := by
  have := I.u_ge; have := I.half_eq; have := pc.sel0_lt; have := i.2
  rw [I.rotIdx_val_of_le (by unfold redRay redLeg shift; simp only [ite_true]; wr_omega)]
  unfold redRay redLeg
  simp only [ite_true]

theorem redLeg_rot_val1 (i : Fin x) :
    (I.rotIdx pc.shift (I.redRay (I.redLeg 1 i))).1 = i.1 + I.t - pc.shift := by
  have := i.2
  have h : (I.redRay (I.redLeg 1 i)).1 = i.1 := by
    unfold redRay redLeg; simp only [one_ne_zero, ite_false]
  rw [I.rotIdx_val_of_lt pc.shift_le (by rw [h]; unfold shift; wr_omega), h]

theorem blueLeg_rot_val0 (j : Fin x) :
    (I.rotIdx pc.shift (I.blueRay (I.blueLeg 0 j))).1 = I.t / 2 + j.1 - pc.shift := by
  have := I.u_ge; have := I.half_eq; have := pc.sel0_lt
  rw [I.rotIdx_val_of_le (by unfold blueRay blueLeg shift; simp only [ite_true]; wr_omega)]
  unfold blueRay blueLeg
  simp only [ite_true]

theorem blueLeg_rot_val1 (j : Fin x) :
    (I.rotIdx pc.shift (I.blueRay (I.blueLeg 1 j))).1 =
      I.t / 2 + (I.t / 2 - x + j.1) - pc.shift := by
  have := I.u_ge; have := I.half_eq; have := pc.sel0_lt
  have h : (I.blueRay (I.blueLeg 1 j)).1 = I.t / 2 + (I.t / 2 - x + j.1) := by
    unfold blueRay blueLeg; simp only [one_ne_zero, ite_false]
  rw [I.rotIdx_val_of_le (by rw [h]; unfold shift; wr_omega), h]

/-- The red legs of a gap are chosen gap radial paths of it. -/
theorem redLeg_mem (o : Fin BandKind.planar.openings) (i : Fin x) :
    I.rotIdx pc.shift (I.redRay (I.redLeg o.1 i)) ∈ pc.gapSet o := by
  have := I.u_ge; have := I.half_eq; have := I.t_eq; have := pc.sel0_lt; have := i.2
  have := I.u_def
  have hsl := pc.sel_lt ⟨r - 1, by have := pc.hr; wr_omega⟩
  have hπl := (I.π (pc.sel ⟨r - 1, by have := pc.hr; wr_omega⟩)).2
  have hπ0 := (I.π (pc.sel ⟨0, pc.hr⟩)).2
  refine pc.mem_gapSet.mpr ⟨Or.inl ⟨i, rfl⟩, ?_⟩
  match o with
  | ⟨0, _⟩ =>
    rw [pc.redLeg_rot_val0 i]
    apply pc.inGap0_of <;> unfold shift <;> wr_omega
  | ⟨1, _⟩ =>
    rw [pc.redLeg_rot_val1 i]
    apply pc.inGap1_of
    unfold shift
    wr_omega

/-- The blue legs of a gap are chosen gap radial paths of it. -/
theorem blueLeg_mem (o : Fin BandKind.planar.openings) (j : Fin x) :
    I.rotIdx pc.shift (I.blueRay (I.blueLeg o.1 j)) ∈ pc.gapSet o := by
  have := I.u_ge; have := I.half_eq; have := I.t_eq; have := pc.sel0_lt; have := j.2
  have := I.u_def
  have hsl := pc.sel_lt ⟨r - 1, by have := pc.hr; wr_omega⟩
  have hπl := (I.π (pc.sel ⟨r - 1, by have := pc.hr; wr_omega⟩)).2
  have hπ0 := (I.π (pc.sel ⟨0, pc.hr⟩)).2
  refine pc.mem_gapSet.mpr ⟨Or.inr (Or.inl ⟨j, rfl⟩), ?_⟩
  match o with
  | ⟨0, _⟩ =>
    rw [pc.blueLeg_rot_val0 j]
    apply pc.inGap0_of <;> unfold shift <;> wr_omega
  | ⟨1, _⟩ =>
    rw [pc.blueLeg_rot_val1 j]
    apply pc.inGap1_of
    unfold shift
    wr_omega

end PlanarChoice

/-! ## Drawing the band with Lemma 10.7 -/

variable (I)

/-- `u = 16 (D + k² + B) x` for `M = m(p, B)`. -/
theorem u_eq {D : ℕ → ℕ} (hM : M = lemma108M D p B) :
    I.u = 16 * (max (D p) p + (2 * B - 1) * (2 * B - 1) + B) * x := by
  show M * x / 32 = _
  rw [hM, lemma108M, show 512 * (max (D p) p + (2 * B - 1) * (2 * B - 1) + B) * x =
    32 * (16 * (max (D p) p + (2 * B - 1) * (2 * B - 1) + B) * x) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]

/-- `u ≥ 16 D x + 16 B x`. -/
theorem u_ge_band {D : ℕ → ℕ} (hM : M = lemma108M D p B) :
    16 * (max (D p) p * x) + 16 * (B * x) ≤ I.u := by
  rw [I.u_eq hM]
  wr_nlinarith [Nat.zero_le ((2 * B - 1) * (2 * B - 1) * x)]

/-- The restriction cycle of Lemma 10.7: one cycle beyond the restriction cycle of `Q`. -/
def cropC : Fin I.t :=
  ⟨6 * I.u + 13, by have := I.t_eq; have := I.u_ge; have := I.x_ge; wr_omega⟩

theorem crop0_lt_cropC : I.crop0 < I.cropC := by
  rw [Fin.lt_def]
  show 6 * I.u + 12 < 6 * I.u + 13
  wr_omega

/-- The picture of Lemma 10.7 for the planar group and its guards, with the children for every
assignment. -/
structure Drawn (D : ℕ → ℕ) where
  /-- The planar group of width `D x` and its guards. -/
  pc : I.PlanarChoice (max (D p) p * x)
  /-- The picture of Lemma 10.7. -/
  pic : BandPicture D p x I.cyl.T I.cyl.hR I.cyl.arcChoice I.cyl.hN (I.rotRay pc.shift)
    I.cropC.1 .planar (max (D p) p * x) pc.blk pc.bandL pc.guardPaths pc.guardPairs pc.nG pc.gap
  /-- The children of every assignment. -/
  children : ∀ (m q : ℕ) (hmq : m + q = 3 * x) (hq : 0 < q) (Z₂ : Finset ℕ)
    (side : ℕ → Option (Fin BandKind.planar.openings)),
    pic.IsAssignment m Z₂ side → Nonempty (BandChildren pic m q hmq hq Z₂ side)

/-- **Draw the rectangle**: choose the planar group of width `D x` and its
guards, and draw them with Lemma 10.7. -/
theorem exists_drawn (h107 : Lemma107KindHyp .planar) (hM : M = lemma108M h107.D p B) :
    Nonempty (I.Drawn h107.D) := by
  have hu := I.u_ge_band hM
  have hx := I.x_ge
  have hD : p ≤ max (h107.D p) p := le_max_right _ _
  have hp := I.hp
  have hr1 : 1 ≤ max (h107.D p) p * x := by
    have : 5 * 1 ≤ max (h107.D p) p * x := Nat.mul_le_mul (by wr_omega) (by wr_omega)
    wr_omega
  have hBx : B ≤ B * x := Nat.le_mul_of_pos_right B (by wr_omega)
  obtain ⟨pc⟩ := I.exists_planarChoice (r := max (h107.D p) p * x) hr1 (by wr_omega)
  have hDx : h107.D p * x ≤ max (h107.D p) p * x := Nat.mul_le_mul_right x (le_max_left _ _)
  have hc : I.cropC.1 + h107.D p * x < I.t := by
    have := I.t_eq
    show 6 * I.u + 13 + h107.D p * x < I.t
    wr_omega
  obtain ⟨pic, hch⟩ := h107.holds I.hp (n := x) (by wr_omega) I.hS I.hKp I.cyl.T I.cyl.hR
    I.cyl.hCyl I.cyl.arcChoice I.cyl.ht_pos I.cyl.hN (I.rotRay pc.shift)
    (I.rotRay_isRays pc.shift) I.cropC hc (max (h107.D p) p * x) hDx pc.blk
    pc.blk_strictMono pc.bandL pc.guardPaths pc.guardPairs pc.bandL_length
    (pc.linkage107 I.cropC I.crop0_lt_cropC) (Or.inl rfl) pc.guardPairs_outside pc.nG pc.gap
    pc.gap_strictMono pc.gap_inGap
  exact ⟨⟨pc, pic, hch⟩⟩

end SplitInput

end

end MinorDecomp

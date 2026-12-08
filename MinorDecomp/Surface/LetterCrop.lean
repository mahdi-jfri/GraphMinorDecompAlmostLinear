module

public import MinorDecomp.Surface.Miss
public import MinorDecomp.Surface.CylEncode
public import MinorDecomp.Nest.CropMath
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The restriction test of one letter

Step 2 of the program of Lemma 10.1 (`lem:r5g-local`, Section 10) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026), tests the two letters at one cycle `c` of the current disk:
"On the first `2r` of these radial paths test `AA`; on the first `4r` test `ABA^RB^R`. Use the one
graph at `C_c`." The test is the restriction of Section 10 (`par:surface-crop`), proved correct in
`Nest/CropMath.lean` (`crop_test_soundness`, `crop_test_completeness`) and run by `cropTest` of
`Nest/CropAlgo.lean`.

This file says what the restriction computes. The restriction at cycle `c` keeps the inner graph of
cycle `c - 2`, the edges of the first `k` radial paths (`letterRayEdges`) and the society ends of
these radial paths (`letterX`). It deletes the other society vertices (`letterDelV`). For a letter
`ℓ` of width `r` it looks for disjoint paths joining the ends with the pairing
`surfaceWordPairs [ℓ] r` of the letter. In the program `k = 4r`, so one restriction serves both
letters, as in the paper.

* A hit gives a letter linkage on the radial paths that agrees with them outside cycle `c`
  (`letterCrop_hit`). This is the linkage that step 4 hands to Lemma 10.7.
* A miss shows that no letter linkage agrees with the radial paths outside cycle `c - 2`
  (`letterCrop_miss`).
* If both letters miss at a cycle `c ≥ t + 8r + 3`, then the first `t` radial paths carry no `B`
  disjoint crossing pairs (`miss_letter`). This is what the fill of Lemma 10.2 needs in step 3.
-/

namespace MinorDecomp

@[expose] public section

/-- The society ends of the first `k` radial paths: the society vertices `X` of the restricted
graph. -/
def letterX {K : ℕ} (P : Fin K → Path) (k : ℕ) : List ℕ :=
  (List.ofFn fun j => (P j).first).take k

/-- The edges of the first `k` radial paths, one radial path after another: the radial path edges
kept by the restricted graph. -/
def letterRayEdges {K : ℕ} (P : Fin K → Path) (k : ℕ) : List ℕ :=
  ((List.ofFn fun j => (P j).edges).take k).flatten

/-- The first `k` entries of a list given by a function on `Fin K`. -/
theorem take_ofFn {α : Type*} {K k : ℕ} (f : Fin K → α) (hk : k ≤ K) :
    (List.ofFn f).take k = List.ofFn fun j : Fin k => f ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ := by
  apply List.ext_getElem
  · simp; wr_omega
  · intro i h1 h2
    simp

/-- With `k ≤ K`, the ends of the first `k` radial paths, as a function on `Fin k`. -/
theorem letterX_eq {K : ℕ} {P : Fin K → Path} {k : ℕ} (hk : k ≤ K) :
    letterX P k = List.ofFn fun j : Fin k => (P ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩).first :=
  take_ofFn _ hk

open Classical in
/-- One word per vertex of `S`: `1` for a society vertex not in `X`, and `0` otherwise. The
restriction deletes the vertices marked `1`. -/
noncomputable def letterDelV (S : Society) (X : List ℕ) : List ℕ :=
  List.ofFn fun v : Fin S.graph.n => if v.1 ∈ S.sites ∧ v.1 ∉ X then 1 else 0

/-- The restriction deletes exactly the society vertices outside `X`. -/
theorem letterDelV_getD_ne_zero {S : Society} {X : List ℕ} {v : ℕ} (hv : v < S.graph.n) :
    (letterDelV S X).getD v 0 ≠ 0 ↔ v ∈ S.sites ∧ v ∉ X := by
  unfold letterDelV
  rw [List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_ofFn]
  split_ifs with h <;> simp [h]

/-- The kept radial path edges are the edges of the first `k` radial paths. -/
theorem mem_letterRayEdges {K : ℕ} {P : Fin K → Path} {k : ℕ} (hk : k ≤ K) {e : ℕ} :
    e ∈ letterRayEdges P k ↔ ∃ j : Fin k, e ∈ (P ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩).edges := by
  unfold letterRayEdges
  rw [take_ofFn _ hk]
  simp only [List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro ⟨l, ⟨j, rfl⟩, he⟩; exact ⟨j, he⟩
  · rintro ⟨j, he⟩; exact ⟨_, ⟨j, rfl⟩, he⟩

/-- The first `k` ends agree with the list of all ends. -/
theorem letterX_getD {K : ℕ} {P : Fin K → Path} {k : ℕ} {j : ℕ} (hj : j < k) :
    (letterX P k).getD j 0 = (List.ofFn fun i : Fin K => (P i).first).getD j 0 := by
  unfold letterX
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ↓reduceIte]

/-- The first `k` ends are ends of radial paths. -/
theorem letterX_sub {K : ℕ} {P : Fin K → Path} {k : ℕ} {x : ℕ}
    (hx : x ∈ letterX P k) : x ∈ List.ofFn fun i : Fin K => (P i).first :=
  List.mem_of_mem_take hx

private theorem realizes_of_getD {G : Graph} {X Y : List ℕ} {pairs : List (ℕ × ℕ)}
    {Ps : List Path} (h : RealizesMatching G X pairs Ps)
    (hget : ∀ p ∈ pairs, X.getD p.1 0 = Y.getD p.1 0 ∧ X.getD p.2 0 = Y.getD p.2 0)
    (hinner : ∀ k < pairs.length, ∀ w ∈ (Ps.getD k ⟨[], []⟩).inner, w ∉ Y) :
    RealizesMatching G Y pairs Ps := by
  refine ⟨h.1, fun k hk => ?_, h.2.2⟩
  obtain ⟨h1, h2, h3, -⟩ := h.2.1 k hk
  have hp := hget _ (List.getElem_mem hk)
  exact ⟨h1, h2.trans hp.1, h3.trans hp.2, hinner k hk⟩

private theorem selectedRays_eq {K : ℕ} {P : Fin K → Path} {k : ℕ} (hk : k ≤ K)
    {pairs : List (ℕ × ℕ)} (hm : IsPartialMatching k pairs) :
    (pairs.flatMap fun p => if h : p.1 < k ∧ p.2 < k then
      [P ⟨p.1, Nat.lt_of_lt_of_le h.1 hk⟩, P ⟨p.2, Nat.lt_of_lt_of_le h.2 hk⟩] else []) =
      selectedRays P pairs := by
  unfold selectedRays
  apply List.flatMap_congr
  intro q hq
  have h := hm.1 q hq
  rw [dite_eq_left ⟨h.1, h.2.1⟩, dite_eq_left ⟨by wr_omega, by wr_omega⟩]

variable {S : Society} {R : Rendition} (T : TracedMap S R)

/-- **A hit of the restricted graph** (Lemma 10.1, step 4). Let the restriction at cycle `c ≥ 2` on
the first `k` radial paths find paths `Ps_J` for a partial matching `pairs` of these radial paths.
Lifted to `S`, they form a linkage on the radial paths with this pairing that agrees with the radial
paths outside cycle `c`. This is `crop_test_soundness` on the first `k` radial paths. The paths
avoid all society vertices inside, so they avoid the ends of the other radial paths too. -/
theorem letterCrop_hit (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool) {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle}
    (hN : T.IsNest hR C) (c : Fin s) (hc : 2 ≤ c.1) {K : ℕ} {P : Fin K → Path}
    (hP : T.IsRays hR arcChoice hN hs P) {k : ℕ} (hk : k ≤ K) {pairs : List (ℕ × ℕ)}
    (hm : IsPartialMatching k pairs) {Ps_J : List Path}
    (h : RealizesMatching (cropGraph S.graph
      (T.innerMask arcChoice (T.fullTrace hR (hN.grounded ⟨c.1 - 2, by wr_omega⟩)
        (hN.avoids_center ⟨c.1 - 2, by wr_omega⟩)))
      (letterRayEdges P k) (letterDelV S (letterX P k))) (letterX P k) pairs Ps_J) :
    IsRayLinkage S P pairs (Ps_J.map (liftPath (cropOrigE S.graph
      (T.innerMask arcChoice (T.fullTrace hR (hN.grounded ⟨c.1 - 2, by wr_omega⟩)
        (hN.avoids_center ⟨c.1 - 2, by wr_omega⟩)))
      (letterRayEdges P k) (letterDelV S (letterX P k)))))
      (T.ringOuter hR arcChoice hN c) := by
  rw [letterX_eq hk] at h ⊢
  have hsound := crop_test_soundness T hS hR hCyl arcChoice hs hN c hc
    (fun j : Fin k => P ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩) (fun _ => hP.1 _)
    (fun i j hij => hP.2.1 _ _ (fun h => hij (Fin.ext (Fin.mk.inj h))))
    (fun e he hne => (T.innerMask_getD_ne_zero arcChoice _ he).mp hne)
    (fun e he => (mem_letterRayEdges hk).mp he)
    (fun v hv hnot => (letterDelV_getD_ne_zero (hS.2.2 v hv)).mpr ⟨hv, hnot⟩) hm h
  obtain ⟨hreal, hprop, -, hcot⟩ := hsound
  refine ⟨⟨fun p hp => ?_, hm.2⟩, realizes_of_getD hreal (fun p hp => ?_) ?_, hprop, ?_⟩
  · have := hm.1 p hp
    exact ⟨by wr_omega, by wr_omega, this.2.2⟩
  · have := hm.1 p hp
    rw [← letterX_eq hk]
    exact ⟨letterX_getD this.1, letterX_getD this.2.1⟩
  · intro j hj w hw hwX
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hwX
    exact hprop j hj _ hw (hP.first_mem_sites i)
  · rw [← selectedRays_eq hk hm]
    exact hcot

/-- **A miss of the restricted graph** (Lemma 10.1, step 3). Let the restriction at cycle `c ≥ 2` on
the first `k` radial paths find no paths for a partial matching `pairs` of these radial paths. Then
no linkage on the radial paths with this pairing agrees with the radial paths outside cycle `c - 2`.
Such a linkage would lie in the restriction by `crop_test_completeness`: each of its edges outside
cycle `c - 2` is an edge of one of its radial paths, since it agrees with them there. -/
theorem letterCrop_miss (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool) {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle}
    (hN : T.IsNest hR C) (c : Fin s) (hc : 2 ≤ c.1) {K : ℕ} {P : Fin K → Path}
    (hP : T.IsRays hR arcChoice hN hs P) {k : ℕ} (hk : k ≤ K) {pairs : List (ℕ × ℕ)}
    (hm : IsPartialMatching k pairs)
    (h : ¬ ∃ Ps_J, RealizesMatching (cropGraph S.graph
      (T.innerMask arcChoice (T.fullTrace hR (hN.grounded ⟨c.1 - 2, by wr_omega⟩)
        (hN.avoids_center ⟨c.1 - 2, by wr_omega⟩)))
      (letterRayEdges P k) (letterDelV S (letterX P k))) (letterX P k) pairs Ps_J) :
    ¬ ∃ L, IsRayLinkage S P pairs L (T.ringOuter hR arcChoice hN ⟨c.1 - 2, by wr_omega⟩) := by
  rintro ⟨L, -, hL2, hL3, hL4⟩
  have hlen : (letterX P k).length = k := by simp [letterX]; wr_omega
  have hPs : RealizesMatching S.graph (letterX P k) pairs L := by
    refine realizes_of_getD hL2 (fun p hp => ?_) ?_
    · have := hm.1 p hp
      exact ⟨(letterX_getD this.1).symm, (letterX_getD this.2.1).symm⟩
    · intro j hj w hw hwX
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (letterX_sub hwX)
      exact hL3 j hj _ hw (hP.first_mem_sites i)
  refine h (crop_test_completeness T hR hCyl arcChoice hN c hc
    (fun e he hin => (T.innerMask_getD_ne_zero arcChoice _ he).mpr hin)
    (fun v hv hne => (letterDelV_getD_ne_zero hv).mp hne) (by rw [hlen]; exact hm) hPs hL3 ?_)
  intro j hj e he heO
  have hjL : j < L.length := hL2.1 ▸ hj
  have hin : e ∈ (unionPaths L).edges ∩ (T.ringOuter hR arcChoice hN ⟨c.1 - 2, by wr_omega⟩).edges :=
    ⟨⟨_, by rw [List.getD_eq_getElem _ _ hjL]; exact List.getElem_mem hjL, he⟩, heO⟩
  rw [hL4.2] at hin
  obtain ⟨Q, hQ, heQ⟩ := hin.1
  unfold selectedRays at hQ
  obtain ⟨q, hq, hQq⟩ := List.mem_flatMap.mp hQ
  have hqm := hm.1 q hq
  rw [dite_eq_left ⟨by wr_omega, by wr_omega⟩] at hQq
  rcases List.mem_pair.mp hQq with rfl | rfl
  · exact (mem_letterRayEdges hk).mpr ⟨⟨q.1, hqm.1⟩, heQ⟩
  · exact (mem_letterRayEdges hk).mpr ⟨⟨q.2, hqm.2.1⟩, heQ⟩

/-- A partial matching on `a` positions is one on `b ≥ a` positions. -/
theorem IsPartialMatching.mono {a b : ℕ} {pairs : List (ℕ × ℕ)} (h : IsPartialMatching a pairs)
    (hab : a ≤ b) : IsPartialMatching b pairs :=
  ⟨fun p hp => ⟨by have := h.1 p hp; wr_omega, by have := h.1 p hp; wr_omega, (h.1 p hp).2.2⟩, h.2⟩

/-- The pairing of a letter of width `r` is a partial matching on the first `4r` radial paths. -/
theorem isPartialMatching_letter (ℓ : SurfaceLetter) (r : ℕ) :
    IsPartialMatching (4 * r) (surfaceWordPairs [ℓ] r) := by
  refine (isPartialMatching_surfaceWordPairs [ℓ] r).mono ?_
  rw [SurfaceWord.blockCount_singleton]
  cases ℓ <;> simp only [letterFamilies] <;> wr_omega

end

end MinorDecomp

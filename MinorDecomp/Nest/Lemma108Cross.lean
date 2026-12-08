module

public import MinorDecomp.Nest.Lemma108Draw
import MinorDecomp.Wram.FastArithHook

/-!
# A flow between the blue gaps gives crossing pairs

The separation step of Lemma 10.8 (`lem:disk-split`) bounds the cut between the
two sets of blue gap ends. A flow of value `k` between them would pair with `k` middle paths into
`k` crossing pairs: in the order of the radial paths, the four blocks are the red path ends, the
first blue gap, the blue path ends and the second blue gap, so the ends of every flow path alternate
with the ends of every path. This file proves that such flow paths and paths give `B` crossing pairs
outside the last cycle, which the input excludes.

* `rayEnds`: the society ends of all radial paths, in order.
* `flow_rail_cross`: a path between the two blue gaps crosses a path of `Q`.
* `crossPairs_of_flows`: `B` flow paths and `B` paths of `Q`, disjoint and agreeing with their
  radial paths outside the last cycle, give `B` disjoint crossing pairs.
-/

namespace MinorDecomp

@[expose] public section

namespace SplitInput

variable {p B x M : ℕ} (I : SplitInput p B x M)

/-! ## The ends of the radial paths -/

/-- The society ends of all radial paths, in order. -/
def rayEnds : List ℕ := List.ofFn fun i : Fin I.t => (I.cyl.allRadials i).first

theorem rayEnds_length : I.rayEnds.length = I.t := by simp [rayEnds]

theorem rayEnds_order : CyclicSublist I.rayEnds I.S.sites := I.allRadials_isRays.2.2

theorem rayEnds_nodup : I.rayEnds.Nodup := I.rayEnds_order.nodup I.sites_nodup

theorem rayEnds_getElem (i : ℕ) (hi : i < I.rayEnds.length) :
    I.rayEnds[i] = (I.cyl.allRadials ⟨i, by rw [I.rayEnds_length] at hi; exact hi⟩).first := by
  simp [rayEnds]

theorem red_first (i : Fin (I.t / 2)) :
    (I.cyl.red i).first = I.rayEnds[i.1]'(by rw [I.rayEnds_length]; wr_omega) := by
  rw [I.rayEnds_getElem, ← I.allRadials_redRay]
  rfl

theorem blue_first (j : Fin (I.t / 2)) :
    (I.cyl.blue j).first = I.rayEnds[I.t / 2 + j.1]'(by rw [I.rayEnds_length]; wr_omega) := by
  rw [I.rayEnds_getElem, ← I.allRadials_blueRay]
  rfl

/-! ## Crossings and segments -/

/-- Four positions in increasing order: the pair at the second and fourth crosses the pair at the
first and third. -/
theorem crosses_of_lt {xs : List ℕ} (hxs : xs.Nodup) {a1 a2 a3 a4 : ℕ} (h12 : a1 < a2)
    (h23 : a2 < a3) (h34 : a3 < a4) (h4 : a4 < xs.length) :
    Crosses xs (xs[a2]'(by wr_omega)) xs[a4] (xs[a1]'(by wr_omega)) (xs[a3]'(by wr_omega)) := by
  unfold Crosses
  rw [List.Nodup.idxOf_getElem hxs, List.Nodup.idxOf_getElem hxs, List.Nodup.idxOf_getElem hxs,
    List.Nodup.idxOf_getElem hxs]
  right
  unfold CyclicBetween
  simp only [show a2 < a4 by wr_omega, ite_true, show ¬ a4 < a2 by wr_omega, ite_false]
  wr_omega

/-- **A path between the two blue gaps crosses a path of `Q`**: in the order of the radial paths,
the red end of the `Q` path comes first, then the blue end in the first gap, then the blue end of
the `Q` path, then the blue end in the second gap. -/
theorem flow_rail_cross (jL jR : Fin x) (g : Fin I.u) :
    Crosses I.S.sites (I.cyl.blue (I.blueLeg 0 jL)).first (I.cyl.blue (I.blueLeg 1 jR)).first
      (I.bankRed g).first (I.bankBlue (I.π g)).first := by
  have hu := I.u_ge
  have hh := I.half_eq
  have ht := I.t_eq
  have hj := jL.2
  have hj' := jR.2
  have hg := g.2
  have hπ := (I.π g).2
  have hlen := I.rayEnds_length
  have := I.u_def
  have := I.t_def
  unfold bankRed bankBlue
  rw [I.blue_first, I.blue_first, I.red_first, I.blue_first]
  have e0 : (I.blueLeg 0 jL).1 = jL.1 := by unfold blueLeg; simp
  have e1 : (I.blueLeg 1 jR).1 + x = I.t / 2 + jR.1 := by unfold blueLeg; simp; wr_omega
  have p1 : x + g.1 < I.t / 2 + (I.blueLeg 0 jL).1 := by rw [e0]; wr_omega
  have p2 : I.t / 2 + (I.blueLeg 0 jL).1 < I.t / 2 + (x + (I.π g).1) := by rw [e0]; wr_omega
  have p3 : I.t / 2 + (x + (I.π g).1) < I.t / 2 + (I.blueLeg 1 jR).1 := by wr_omega
  have p4 : I.t / 2 + (I.blueLeg 1 jR).1 < I.rayEnds.length := by rw [hlen]; wr_omega
  rw [← Crosses.cyclicSublist_iff I.sites_nodup I.rayEnds_order (List.getElem_mem _)
    (List.getElem_mem _) (List.getElem_mem _) (List.getElem_mem _)]
  exact crosses_of_lt I.rayEnds_nodup p1 p2 p3 p4

/-- The ends of the radial paths `x, …, t/2 + x - 1` and of the radial paths `t/2 + x, …, t - 1` lie
in two disjoint segments of the society. -/
theorem flow_segments : ∃ A B', IsSegment I.S.sites A ∧ IsSegment I.S.sites B' ∧ Disjoint A B' ∧
    (∀ i (hi : i < I.rayEnds.length), x ≤ i → i < I.t / 2 + x → I.rayEnds[i] ∈ A) ∧
    (∀ i (hi : i < I.rayEnds.length), I.t / 2 + x ≤ i → I.rayEnds[i] ∈ B') := by
  have hsub : CyclicSublist (I.rayEnds.drop x) I.S.sites :=
    CyclicSublist.of_sublist_left (List.drop_sublist _ _) I.rayEnds_order
  rw [← List.take_append_drop (I.t / 2) (I.rayEnds.drop x)] at hsub
  obtain ⟨A, B', hA, hB, hAB, hasA, hbsB⟩ := hsub.exists_disjoint_segments I.sites_nodup
  refine ⟨A, B', hA, hB, hAB, fun i hi h1 h2 => hasA _ ?_, fun i hi h1 => hbsB _ ?_⟩
  · refine List.mem_iff_getElem.mpr ⟨i - x, by simp; wr_omega, ?_⟩
    simp only [List.getElem_take, List.getElem_drop]
    congr 1; wr_omega
  · refine List.mem_iff_getElem.mpr ⟨i - x - I.t / 2, by simp; wr_omega, ?_⟩
    simp only [List.getElem_drop]
    congr 1; wr_omega

/-! ## Flow paths and paths -/

/-- The radial paths of `B` flow paths and `B` paths of `Q`: flow path `i` uses the blue legs `jL i`
of the first gap and `jR i` of the second, and path `i` of `Q` is the one at boundary position
`g i`.
-/
def flowRailRay (jL jR : Fin B → Fin x) (g : Fin B → Fin I.u) (ic : Fin (B + B) × Fin 2) :
    Fin I.t :=
  if h : ic.1.1 < B then
    (if ic.2 = 0 then I.blueRay (I.blueLeg 0 (jL ⟨ic.1.1, h⟩))
      else I.blueRay (I.blueLeg 1 (jR ⟨ic.1.1, h⟩)))
  else I.pairRay g (⟨ic.1.1 - B, by have := ic.1.2; wr_omega⟩, ic.2)

theorem flowRailRay_flow0 {jL jR : Fin B → Fin x} {g : Fin B → Fin I.u} (k : Fin (B + B))
    (hk : k.1 < B) :
    (I.flowRailRay jL jR g (k, 0)).1 = I.t / 2 + (jL ⟨k.1, hk⟩).1 := by
  unfold flowRailRay blueRay blueLeg
  simp [hk]

theorem flowRailRay_flow1 {jL jR : Fin B → Fin x} {g : Fin B → Fin I.u} (k : Fin (B + B))
    (hk : k.1 < B) :
    (I.flowRailRay jL jR g (k, 1)).1 = I.t / 2 + (I.t / 2 - x + (jR ⟨k.1, hk⟩).1) := by
  unfold flowRailRay blueRay blueLeg
  simp [hk]

theorem flowRailRay_rail0 {jL jR : Fin B → Fin x} {g : Fin B → Fin I.u} (k : Fin (B + B))
    (hk : ¬ k.1 < B) :
    (I.flowRailRay jL jR g (k, 0)).1 = x + (g ⟨k.1 - B, by have := k.2; wr_omega⟩).1 := by
  unfold flowRailRay pairRay
  simp only [hk, dite_false, ite_true]
  exact I.qRayIdx_castAdd _

theorem flowRailRay_rail1 {jL jR : Fin B → Fin x} {g : Fin B → Fin I.u} (k : Fin (B + B))
    (hk : ¬ k.1 < B) :
    (I.flowRailRay jL jR g (k, 1)).1 =
      I.t / 2 + x + (I.π (g ⟨k.1 - B, by have := k.2; wr_omega⟩)).1 := by
  unfold flowRailRay pairRay
  simp only [hk, dite_false, one_ne_zero, ite_false]
  exact I.qRayIdx_natAdd _

theorem fin2_cases (c : Fin 2) : c = 0 ∨ c = 1 := by
  rcases c with ⟨c, hc⟩
  interval_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The four kinds of radial paths lie in four disjoint ranges. -/
theorem flowRailRay_range (jL jR : Fin B → Fin x) (g : Fin B → Fin I.u) (k : Fin (B + B))
    (c : Fin 2) :
    (∀ _hk : k.1 < B, c = 0 → I.t / 2 ≤ (I.flowRailRay jL jR g (k, c)).1 ∧
      (I.flowRailRay jL jR g (k, c)).1 < I.t / 2 + x) ∧
    (∀ _hk : k.1 < B, c = 1 → I.t - x ≤ (I.flowRailRay jL jR g (k, c)).1 ∧
      (I.flowRailRay jL jR g (k, c)).1 < I.t) ∧
    (∀ _hk : ¬ k.1 < B, c = 0 → x ≤ (I.flowRailRay jL jR g (k, c)).1 ∧
      (I.flowRailRay jL jR g (k, c)).1 < x + I.u) ∧
    (∀ _hk : ¬ k.1 < B, c = 1 → I.t / 2 + x ≤ (I.flowRailRay jL jR g (k, c)).1 ∧
      (I.flowRailRay jL jR g (k, c)).1 < I.t / 2 + x + I.u) := by
  have hu := I.u_ge
  have hh := I.half_eq
  have ht := I.t_eq
  refine ⟨fun hk hc => ?_, fun hk hc => ?_, fun hk hc => ?_, fun hk hc => ?_⟩ <;> subst hc
  · rw [I.flowRailRay_flow0 k hk]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (jL _).2 _⟩
  · rw [I.flowRailRay_flow1 k hk]
    have := (jR ⟨k.1, hk⟩).2
    wr_omega
  · rw [I.flowRailRay_rail0 k hk]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (g _).2 _⟩
  · rw [I.flowRailRay_rail1 k hk]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (I.π _).2 _⟩

theorem flowRailRay_injective {jL jR : Fin B → Fin x} {g : Fin B → Fin I.u}
    (hjL : Function.Injective jL) (hjR : Function.Injective jR) (hg : Function.Injective g) :
    Function.Injective (I.flowRailRay jL jR g) := by
  rintro ⟨k, c⟩ ⟨k', c'⟩ h
  have hv := congrArg Fin.val h
  have hu := I.u_ge
  have hh := I.half_eq
  have ht := I.t_eq
  have := I.u_def
  have := I.t_def
  have r := I.flowRailRay_range jL jR g k c
  have r' := I.flowRailRay_range jL jR g k' c'
  rcases fin2_cases c with rfl | rfl <;> rcases fin2_cases c' with rfl | rfl <;>
    by_cases hk : k.1 < B <;> by_cases hk' : k'.1 < B
  · rw [I.flowRailRay_flow0 k hk, I.flowRailRay_flow0 k' hk'] at hv
    have e := hjL (Fin.ext (Nat.add_left_cancel hv))
    have e2 : k = k' := Fin.ext (by simpa using congrArg Fin.val e)
    subst e2; rfl
  · exfalso; have := r.1 hk rfl; have := r'.2.2.1 hk' rfl; wr_omega
  · exfalso; have := r.2.2.1 hk rfl; have := r'.1 hk' rfl; wr_omega
  · rw [I.flowRailRay_rail0 k hk, I.flowRailRay_rail0 k' hk'] at hv
    have e := congrArg Fin.val (hg (Fin.ext (Nat.add_left_cancel hv)))
    simp only at e
    have e2 : k = k' := Fin.ext (by wr_omega)
    subst e2; rfl
  · exfalso; have := r.1 hk rfl; have := r'.2.1 hk' rfl; wr_omega
  · exfalso; have := r.1 hk rfl; have := r'.2.2.2 hk' rfl; wr_omega
  · exfalso; have := r.2.2.1 hk rfl; have := r'.2.1 hk' rfl; wr_omega
  · exfalso; have := r.2.2.1 hk rfl; have := r'.2.2.2 hk' rfl; wr_omega
  · exfalso; have := r.2.1 hk rfl; have := r'.1 hk' rfl; wr_omega
  · exfalso; have := r.2.1 hk rfl; have := r'.2.2.1 hk' rfl; wr_omega
  · exfalso; have := r.2.2.2 hk rfl; have := r'.1 hk' rfl; wr_omega
  · exfalso; have := r.2.2.2 hk rfl; have := r'.2.2.1 hk' rfl; wr_omega
  · rw [I.flowRailRay_flow1 k hk, I.flowRailRay_flow1 k' hk'] at hv
    have e := hjR (Fin.ext (Nat.add_left_cancel (Nat.add_left_cancel hv)))
    have e2 : k = k' := Fin.ext (by simpa using congrArg Fin.val e)
    subst e2; rfl
  · exfalso; have := r.2.1 hk rfl; have := r'.2.2.2 hk' rfl; wr_omega
  · exfalso; have := r.2.2.2 hk rfl; have := r'.2.1 hk' rfl; wr_omega
  · rw [I.flowRailRay_rail1 k hk, I.flowRailRay_rail1 k' hk'] at hv
    have e := congrArg Fin.val (hg (I.π.injective (Fin.ext (Nat.add_left_cancel hv))))
    simp only at e
    have e2 : k = k' := Fin.ext (by wr_omega)
    subst e2; rfl

/-- **Flow paths between the blue gaps and paths of `Q` give `B` crossing pairs**: flow path `i` and
path `g i` of `Q` cross by `flow_rail_cross`, all `2B` paths are disjoint and meet the society only
at their ends, and each agrees with its two radial paths outside the last cycle. -/
theorem crossPairs_of_flows (hlast : M * x - 1 < M * x) (F : Fin B → Path)
    (jL jR : Fin B → Fin x) (hjL : Function.Injective jL) (hjR : Function.Injective jR)
    (g : Fin B → Fin I.u) (hg : Function.Injective g)
    (hF : ∀ i, (F i).IsPathIn I.S.graph {v | v < I.S.graph.n} {e | e < I.S.graph.m} ∧
      ∀ v ∈ (F i).inner, v ∉ I.S.sites)
    (hFfirst : ∀ i, (F i).first = (I.cyl.blue (I.blueLeg 0 (jL i))).first)
    (hFlast : ∀ i, (F i).last = (I.cyl.blue (I.blueLeg 1 (jR i))).first)
    (hFdisj : ∀ i i', i ≠ i' → ∀ v ∈ (F i).verts, v ∉ (F i').verts)
    (hFQ : ∀ i i', ∀ v ∈ (F i).verts, v ∉ (I.qPath (g i')).verts)
    (hFagree : ∀ i, (F i).toSubgraph.AgreesOn
      (unionPaths [I.cyl.blue (I.blueLeg 0 (jL i)), I.cyl.blue (I.blueLeg 1 (jR i))])
      (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN ⟨M * x - 1, hlast⟩)) :
    HasDisjointCrossingPairs I.S I.cyl.allRadials (I.cyl.outerAt ⟨M * x - 1, hlast⟩) B := by
  have hu := I.u_ge
  have hh := I.half_eq
  have ht := I.t_eq
  have := I.u_def
  have := I.t_def
  let L : Fin (B + B) → Path := fun k =>
    if h : k.1 < B then F ⟨k.1, h⟩ else I.qPath (g ⟨k.1 - B, by have := k.2; wr_omega⟩)
  have hL : List.ofFn F ++ List.ofFn (fun j => I.qPath (g j)) = List.ofFn L := by
    apply List.ext_getElem (by simp)
    intro k h1 h2
    rw [List.getElem_append, List.getElem_ofFn]
    by_cases hk : k < B
    · simp [L, hk]
    · simp [L, hk]
  have hB4 : (B + B) * 2 = 4 * B := by ring
  have hcrop : I.crop0 < ⟨M * x - 1, hlast⟩ := by
    show 6 * I.u + 12 < M * x - 1
    wr_omega
  have hagree : ∀ k, (L k).toSubgraph.AgreesOn
      (unionPaths [I.cyl.allRadials (I.flowRailRay jL jR g (k, 0)),
        I.cyl.allRadials (I.flowRailRay jL jR g (k, 1))])
      (I.cyl.T.ringOuter I.cyl.hR I.cyl.arcChoice I.cyl.hN ⟨M * x - 1, hlast⟩) := by
    intro k
    by_cases hk : k.1 < B
    · have e0 : I.cyl.allRadials (I.flowRailRay jL jR g (k, 0)) =
          I.cyl.blue (I.blueLeg 0 (jL ⟨k.1, hk⟩)) := by
        rw [← I.allRadials_blueRay]; congr 1; simp [flowRailRay, hk]
      have e1 : I.cyl.allRadials (I.flowRailRay jL jR g (k, 1)) =
          I.cyl.blue (I.blueLeg 1 (jR ⟨k.1, hk⟩)) := by
        rw [← I.allRadials_blueRay]; congr 1; simp [flowRailRay, hk]
      have eL : L k = F ⟨k.1, hk⟩ := by simp [L, hk]
      rw [e0, e1, eL]
      exact hFagree _
    · have e0 : I.flowRailRay jL jR g (k, 0) =
          I.qRayIdx (Fin.castAdd I.u (g ⟨k.1 - B, by have := k.2; wr_omega⟩)) := by
        simp [flowRailRay, hk, pairRay]
      have e1 : I.flowRailRay jL jR g (k, 1) =
          I.qRayIdx (Fin.natAdd I.u (I.π (g ⟨k.1 - B, by have := k.2; wr_omega⟩))) := by
        simp [flowRailRay, hk, pairRay]
      have eL : L k = I.qPath (g ⟨k.1 - B, by have := k.2; wr_omega⟩) := by simp [L, hk]
      rw [e0, e1, eL]
      exact I.qPath_agrees ⟨M * x - 1, hlast⟩ hcrop _
  have hcot := isCoterminal_ofFn_of_pairs L I.cyl.allRadials (I.flowRailRay jL jR g) hagree
  let sel : Fin (4 * B) → Fin I.t := fun k =>
    I.flowRailRay jL jR g (finProdFinEquiv.symm (Fin.cast hB4.symm k))
  obtain ⟨A, B', hA, hB', hAB, hAm, hBm⟩ := I.flow_segments
  have hlen := I.rayEnds_length
  refine ⟨F, fun j => I.qPath (g j), sel, ?_, ?_, ?_, ?_⟩
  · intro k k' h
    have := I.flowRailRay_injective hjL hjR hg h
    exact Fin.cast_injective _ (finProdFinEquiv.symm.injective this)
  · rw [hL]
    refine ⟨fun P hP => ?_, fun i j hij v hv hv' => ?_, A, B', hA, hB', hAB, fun P hP => ?_⟩
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hP
      by_cases hk : k.1 < B
      · simp only [L, hk, dite_true]; exact hF _
      · simp only [L, hk, dite_false]; exact I.hQ.1 _ (I.qPath_mem _)
    · simp only [Fin.getElem_fin, List.getElem_ofFn] at hv hv'
      have hij' : i.1 ≠ j.1 := fun e => hij (Fin.ext e)
      have hi2 : i.1 < B + B := by simpa using i.2
      have hj2 : j.1 < B + B := by simpa using j.2
      by_cases hi : i.1 < B <;> by_cases hj : j.1 < B <;>
        simp only [L, hi, hj, dite_true, dite_false] at hv hv'
      · exact hFdisj _ _ (fun e => hij' (by simpa using congrArg Fin.val e)) v hv hv'
      · exact hFQ _ _ v hv hv'
      · exact hFQ _ _ v hv' hv
      · have hne : g ⟨i.1 - B, by wr_omega⟩ ≠ g ⟨j.1 - B, by wr_omega⟩ := fun e =>
          hij' (by have := congrArg Fin.val (hg e); simp only at this; wr_omega)
        exact I.hQ.2.1 ⟨(g ⟨i.1 - B, by wr_omega⟩).1, I.path_lt _⟩
          ⟨(g ⟨j.1 - B, by wr_omega⟩).1, I.path_lt _⟩
          (fun e => hne (Fin.ext (Fin.mk.inj e))) v hv hv'
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hP
      left
      by_cases hk : k.1 < B
      · simp only [L, hk, dite_true]
        rw [hFfirst, hFlast, I.blue_first, I.blue_first]
        have := (jL ⟨k.1, hk⟩).2
        have := (jR ⟨k.1, hk⟩).2
        have e0 : (I.blueLeg 0 (jL ⟨k.1, hk⟩)).1 = (jL ⟨k.1, hk⟩).1 := by unfold blueLeg; simp
        have e1 : (I.blueLeg 1 (jR ⟨k.1, hk⟩)).1 + x = I.t / 2 + (jR ⟨k.1, hk⟩).1 := by
          unfold blueLeg; simp; wr_omega
        exact ⟨hAm _ _ (by wr_omega) (by wr_omega), hBm _ _ (by wr_omega)⟩
      · simp only [L, hk, dite_false]
        rw [(I.qPath_ends _).1, (I.qPath_ends _).2]
        unfold bankRed bankBlue
        rw [I.red_first, I.blue_first]
        have := (g ⟨k.1 - B, by have := k.2; wr_omega⟩).2
        have := (I.π (g ⟨k.1 - B, by have := k.2; wr_omega⟩)).2
        exact ⟨hAm _ _ (by simp only; wr_omega) (by simp only; wr_omega), hBm _ _ (by simp only; wr_omega)⟩
  · intro j
    rw [hFfirst, hFlast, (I.qPath_ends _).1, (I.qPath_ends _).2]
    exact I.flow_rail_cross _ _ _
  · rw [List.ofFn_congr hB4] at hcot
    rw [hL]
    exact hcot

end SplitInput

end

end MinorDecomp

module

public import MinorDecomp.Nest.Lemma107PlanarCore
public import MinorDecomp.Nest.SwitchVerts
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Multi-Switch Band Cycle Homology Coloring (`paste (paste M₁ B) M₂`, Lemma 10.7)

Decomposes any simple cycle `Γ` on a double-pasted band surface `P = paste (paste M₁ B) M₂`
that alternates arbitrarily often between `M₁` and `M₂` into maximal runs via
`SwitchVerts.splitCyclicRuns_switchVerts_perm`, and produces matching mod-2 boundary colorings
`col₁` and `col₂` via `sphere_multiPath_telescoping_color`.

Main exports:
1. `sameFaceSide_of_onCycle_imp`: monotonicity of `SameFaceSide` under `OnCycle` inclusion.
2. `doublePaste_multiRun_color`: builds `col₁` on `M₁` and `col₂` on `M₂` with exact `xorParity`
   boundary formulas over `switchVerts Γ side P.lab`.
-/

namespace MinorDecomp

public section

/-- `SameFaceSide` is preserved whenever every edge on `Γ₂` is also on `Γ₁`. -/
theorem sameFaceSide_of_onCycle_imp {M : Map} {Γ₁ Γ₂ : List (Fin M.F)}
    (himp : ∀ z, M.OnCycle Γ₂ z → M.OnCycle Γ₁ z) {a b : Fin M.F}
    (h : M.SameFaceSide Γ₁ a b) : M.SameFaceSide Γ₂ a b := by
  induction h with
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  | rel x y hstep =>
    rcases hstep with hf | ⟨ht2, hno⟩
    · exact Relation.EqvGen.rel _ _ (Or.inl hf)
    · exact Relation.EqvGen.rel _ _ (Or.inr ⟨ht2, fun hc => hno (himp x hc)⟩)

/-- Rotating a valid cycle in a closed map yields a valid cycle. -/
theorem isCycle_rotate {P : Map} {Γ : List (Fin P.F)} (hΓ : P.IsCycle Γ) {rot : ℕ} (hrot : rot < Γ.length) :
    P.IsCycle (Γ.rotate rot) := by
  have hpos : 0 < Γ.length := hΓ.1
  have hlen : (Γ.rotate rot).length = Γ.length := List.length_rotate Γ rot
  have hget : ∀ k : Fin (Γ.rotate rot).length, (Γ.rotate rot)[k] = Γ[(k.1 + rot) % Γ.length]'(Nat.mod_lt _ hpos) := fun k => by
    simp only [Fin.getElem_fin, List.getElem_rotate]
  refine ⟨hlen ▸ hpos, ?_, ?_, ?_⟩
  · intro i j hij; rw [hget i, hget j]
    exact hΓ.2.1 ⟨(i.1 + rot) % Γ.length, Nat.mod_lt _ hpos⟩ ⟨(j.1 + rot) % Γ.length, Nat.mod_lt _ hpos⟩
      (fun heq => hij (Fin.ext (rot_mod_cancel hrot (hlen ▸ i.2) (hlen ▸ j.2) (Fin.mk.inj heq))))
  · intro i j hij; rw [hget i, hget j]
    exact hΓ.2.2.1 ⟨(i.1 + rot) % Γ.length, Nat.mod_lt _ hpos⟩ ⟨(j.1 + rot) % Γ.length, Nat.mod_lt _ hpos⟩
      (fun heq => hij (Fin.ext (rot_mod_cancel hrot (hlen ▸ i.2) (hlen ▸ j.2) (Fin.mk.inj heq))))
  · intro i
    have hget' : ∀ k (hk : k < (Γ.rotate rot).length), (Γ.rotate rot)[k]'hk = Γ[(k + rot) % Γ.length]'(Nat.mod_lt _ hpos) := fun k hk => by
      simp only [List.getElem_rotate]
    rw [Fin.getElem_fin, hget' i.1 i.2, hget' ((i.1 + 1) % (Γ.rotate rot).length) (Nat.mod_lt _ (hlen ▸ hpos))]
    have hmod : ((i.1 + 1) % (Γ.rotate rot).length + rot) % Γ.length = ((i.1 + rot) % Γ.length + 1) % Γ.length := by
      rw [congrArg ((i.1 + 1) % ·) hlen,
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((i.1 + rot) % Γ.length) 1, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    have heq : Γ[((i.1 + 1) % (Γ.rotate rot).length + rot) % Γ.length]'(Nat.mod_lt _ hpos) =
        Γ[((i.1 + rot) % Γ.length + 1) % Γ.length]'(Nat.mod_lt _ hpos) := by congr 1
    rw [heq]; exact hΓ.2.2.2 ⟨(i.1 + rot) % Γ.length, Nat.mod_lt _ hpos⟩

end

section MultiRun

/-- One lifted chord run `[intervals[i].1, intervals[i].2)` in `M` together with its two
boundary positions on `x`. -/
private def liftedRun {M P : NodeMap} {x : Fin M.F} (Γ' : List (Fin P.F))
    (intervals : List (ℕ × ℕ))
    (pull : ∀ (i : Fin intervals.length) (d : ℕ), d < intervals[i].2 - intervals[i].1 → Fin M.F)
    (pos : ℕ → Fin (M.faceLength x)) (i : Fin intervals.length) :
    List (Fin M.F) × Fin (M.faceLength x) × Fin (M.faceLength x) :=
  let vOf' : ℕ → ℕ := fun q => if hq : q < Γ'.length then (P.lab (Γ'[q]'hq)).getD 0 else 0
  (List.ofFn (fun d : Fin (intervals[i].2 - intervals[i].1) => pull i d.1 d.2),
   pos (vOf' intervals[i].1), pos (vOf' (intervals[i].2 % Γ'.length)))

private theorem liftedRun_length {M P : NodeMap} {x : Fin M.F} (Γ' : List (Fin P.F))
    (intervals : List (ℕ × ℕ))
    (pull : ∀ (i : Fin intervals.length) (d : ℕ), d < intervals[i].2 - intervals[i].1 → Fin M.F)
    (pos : ℕ → Fin (M.faceLength x)) (i : Fin intervals.length) :
    (liftedRun Γ' intervals pull pos i).1.length = intervals[i].2 - intervals[i].1 :=
  List.length_ofFn

private theorem liftedRun_getElem {M P : NodeMap} {x : Fin M.F} (Γ' : List (Fin P.F))
    (intervals : List (ℕ × ℕ))
    (pull : ∀ (i : Fin intervals.length) (d : ℕ), d < intervals[i].2 - intervals[i].1 → Fin M.F)
    (pos : ℕ → Fin (M.faceLength x)) (i : Fin intervals.length)
    (d : ℕ) (hd : d < (liftedRun Γ' intervals pull pos i).1.length)
    (hd' : d < intervals[i].2 - intervals[i].1) :
    (liftedRun Γ' intervals pull pos i).1[d]'hd = pull i d hd' := by
  simp only [liftedRun, List.getElem_ofFn]

private theorem getElem_idx_eq {α : Type*} {l : List α} {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) (h : a = b) : l[a]'ha = l[b]'hb := by
  subst h; rfl

/-- Boundary-endpoint vertex matching for `liftedRun Γ' intervals pull pos i`. -/
private theorem liftedRun_endpoints {M P : NodeMap} (hM : M.IsValid) (hP : P.IsValid)
    {x : Fin M.F} (inF : ∀ z : Fin M.F, ¬ M.SameFace x z → Fin P.F)
    (hlab_F : ∀ (z : Fin M.F) (hz : ¬ M.SameFace x z), P.lab (inF z hz) = M.lab z)
    (hlab_F_t0 : ∀ (z : Fin M.F) (hz : ¬ M.SameFace x z), P.lab (P.t0 (inF z hz)) = M.lab (M.t0 z))
    {Γ' : List (Fin P.F)} (hΓ'_cyc : P.IsCycle Γ')
    (hΓ'_lab : ∀ c ∈ Γ', ∃ v, P.lab c = some v)
    (intervals : List (ℕ × ℕ))
    (hint_valid : ∀ i : Fin intervals.length,
      intervals[i].1 < intervals[i].2 ∧ intervals[i].2 ≤ Γ'.length)
    (pull : ∀ (i : Fin intervals.length) (d : ℕ), d < intervals[i].2 - intervals[i].1 → Fin M.F)
    (hpull_spec : ∀ (i : Fin intervals.length) (d : ℕ) (hd : d < intervals[i].2 - intervals[i].1)
      (hdl : intervals[i].1 + d < Γ'.length),
      ∃ (ho : ¬ M.SameFace x (pull i d hd)),
        ¬ M.SameFace x (M.t2 (pull i d hd)) ∧
        Γ'[intervals[i].1 + d]'hdl = inF (pull i d hd) ho)
    (pos : ℕ → Fin (M.faceLength x))
    (hpos_end : ∀ (i : Fin intervals.length) (h1 : intervals[i].1 < Γ'.length)
      (h2 : intervals[i].2 % Γ'.length < Γ'.length),
      M.lab (M.faceStep^[(pos ((P.lab (Γ'[intervals[i].1]'h1)).getD 0)).1] x) =
        some ((P.lab (Γ'[intervals[i].1]'h1)).getD 0) ∧
      M.lab (M.faceStep^[(pos ((P.lab (Γ'[intervals[i].2 % Γ'.length]'h2)).getD 0)).1] x) =
        some ((P.lab (Γ'[intervals[i].2 % Γ'.length]'h2)).getD 0))
    (i : Fin intervals.length) (hne : 0 < (liftedRun Γ' intervals pull pos i).1.length) :
    let p := liftedRun Γ' intervals pull pos i
    M.SameVertex (p.1[0]'hne) (M.faceStep^[p.2.1.1] x) ∧
    M.SameVertex (M.t0 (p.1[p.1.length - 1]'(Nat.sub_lt hne Nat.one_pos))) (M.faceStep^[p.2.2.1] x) := by
  intro p
  have hpos_Γ : 0 < Γ'.length := hΓ'_cyc.1
  have hvi := hint_valid i
  have hlen : p.1.length = intervals[i].2 - intervals[i].1 := liftedRun_length Γ' intervals pull pos i
  have hget : ∀ d (hd : d < p.1.length) (hd' : d < intervals[i].2 - intervals[i].1),
      p.1[d]'hd = pull i d hd' := liftedRun_getElem Γ' intervals pull pos i
  constructor
  · have h0' : 0 < intervals[i].2 - intervals[i].1 := by omega
    rw [hget 0 hne h0']
    have hlt0 : intervals[i].1 < Γ'.length := by omega
    have hlt0' : intervals[i].1 + 0 < Γ'.length := by omega
    obtain ⟨ho0, _, hf0⟩ := hpull_spec i 0 h0' hlt0'
    obtain ⟨v0, hv0⟩ := hΓ'_lab _ (List.getElem_mem hlt0)
    have hp1 : p.2.1 = pos v0 := by
      dsimp only [p, liftedRun]; simp only [hlt0, ↓reduceDIte, hv0, Option.getD_some]
    rw [hp1]
    have hlab_x : M.lab (M.faceStep^[(pos v0).1] x) = some v0 := by
      have := (hpos_end i hlt0 (Nat.mod_lt _ hpos_Γ)).1; rwa [hv0, Option.getD_some] at this
    have hlab_c0 : M.lab (pull i 0 h0') = some v0 := by
      rw [← hlab_F _ ho0, ← hf0]
      have heq : Γ'[intervals[i].1 + 0]'hlt0' = Γ'[intervals[i].1]'hlt0 := by congr 1
      rw [heq]; exact hv0
    exact hM.2.2 _ _ _ hlab_c0 hlab_x
  · have hlast' : p.1.length - 1 < intervals[i].2 - intervals[i].1 := by rw [hlen]; omega
    rw [hget (p.1.length - 1) (by omega) hlast']
    have hll : intervals[i].1 + (p.1.length - 1) < Γ'.length := by omega
    obtain ⟨hol, _, hfl⟩ := hpull_spec i (p.1.length - 1) hlast' hll
    have hlt0 : intervals[i].1 < Γ'.length := by omega
    have hltl : intervals[i].2 % Γ'.length < Γ'.length := Nat.mod_lt _ hpos_Γ
    obtain ⟨vl, hvl⟩ := hΓ'_lab _ (List.getElem_mem hltl)
    have hp2 : p.2.2 = pos vl := by
      dsimp only [p, liftedRun]; simp only [hltl, ↓reduceDIte, hvl, Option.getD_some]
    rw [hp2]
    have hlab_x : M.lab (M.faceStep^[(pos vl).1] x) = some vl := by
      have := (hpos_end i hlt0 hltl).2; rwa [hvl, Option.getD_some] at this
    have hsv_next := hΓ'_cyc.2.2.2 ⟨intervals[i].1 + (p.1.length - 1), hll⟩
    rw [Fin.getElem_fin] at hsv_next
    have hnext_idx : (intervals[i].1 + (p.1.length - 1) + 1) % Γ'.length = intervals[i].2 % Γ'.length := by
      rw [hlen]; congr 1; omega
    have heq_next : Γ'[(intervals[i].1 + (p.1.length - 1) + 1) % Γ'.length]'(Nat.mod_lt _ hpos_Γ) =
        Γ'[intervals[i].2 % Γ'.length]'hltl := getElem_idx_eq _ _ hnext_idx
    rw [heq_next] at hsv_next
    have hlab_cl : M.lab (M.t0 (pull i (p.1.length - 1) hlast')) = some vl := by
      rw [← hlab_F_t0 _ hol, ← hfl, hP.lab_eq_of_sameVertex hsv_next]; exact hvl
    exact hM.2.2 _ _ _ hlab_cl hlab_x

/-- Single-run validity for `liftedRun Γ' intervals pull pos i`. -/
private theorem liftedRun_valid {M P : NodeMap} (hM : M.IsValid) (hP : P.IsValid)
    {x : Fin M.F} (inF : ∀ z : Fin M.F, ¬ M.SameFace x z → Fin P.F)
    (hlab_F : ∀ (z : Fin M.F) (hz : ¬ M.SameFace x z), P.lab (inF z hz) = M.lab z)
    (hlab_F_t0 : ∀ (z : Fin M.F) (hz : ¬ M.SameFace x z), P.lab (P.t0 (inF z hz)) = M.lab (M.t0 z))
    (hse_F : ∀ (a b : Fin M.F) (ha : ¬ M.SameFace x a) (_ha2 : ¬ M.SameFace x (M.t2 a))
      (hb : ¬ M.SameFace x b), M.SameEdge a b → P.SameEdge (inF a ha) (inF b hb))
    {Γ' : List (Fin P.F)} (hΓ'_cyc : P.IsCycle Γ')
    (hΓ'_lab : ∀ c ∈ Γ', ∃ v, P.lab c = some v)
    (intervals : List (ℕ × ℕ))
    (hint_valid : ∀ i : Fin intervals.length,
      intervals[i].1 < intervals[i].2 ∧ intervals[i].2 ≤ Γ'.length)
    (hint_strict_or_wrap : ∀ i : Fin intervals.length,
      intervals[i].2 < Γ'.length ∨ 0 < intervals[i].1)
    (pull : ∀ (i : Fin intervals.length) (d : ℕ), d < intervals[i].2 - intervals[i].1 → Fin M.F)
    (hpull_spec : ∀ (i : Fin intervals.length) (d : ℕ) (hd : d < intervals[i].2 - intervals[i].1)
      (hdl : intervals[i].1 + d < Γ'.length),
      ∃ (ho : ¬ M.SameFace x (pull i d hd)),
        ¬ M.SameFace x (M.t2 (pull i d hd)) ∧
        Γ'[intervals[i].1 + d]'hdl = inF (pull i d hd) ho)
    (pos : ℕ → Fin (M.faceLength x))
    (hpos_end : ∀ (i : Fin intervals.length) (h1 : intervals[i].1 < Γ'.length)
      (h2 : intervals[i].2 % Γ'.length < Γ'.length),
      M.lab (M.faceStep^[(pos ((P.lab (Γ'[intervals[i].1]'h1)).getD 0)).1] x) =
        some ((P.lab (Γ'[intervals[i].1]'h1)).getD 0) ∧
      M.lab (M.faceStep^[(pos ((P.lab (Γ'[intervals[i].2 % Γ'.length]'h2)).getD 0)).1] x) =
        some ((P.lab (Γ'[intervals[i].2 % Γ'.length]'h2)).getD 0))
    (i : Fin intervals.length) :
    let p := liftedRun Γ' intervals pull pos i
    ∃ hne : 0 < p.1.length,
      (∀ c ∈ p.1, ¬ M.SameFace x c ∧ ¬ M.SameFace x (M.t2 c)) ∧
      (∀ a b : Fin p.1.length, a ≠ b → ¬ M.SameVertex p.1[a] p.1[b]) ∧
      (∀ a : Fin p.1.length, ¬ M.SameVertex p.1[a] (M.t0 (p.1[p.1.length - 1]'(by omega)))) ∧
      (∀ a b : Fin p.1.length, a ≠ b → ¬ M.SameEdge p.1[a] p.1[b]) ∧
      (∀ a : Fin p.1.length, ∀ ha : a.1 + 1 < p.1.length, M.SameVertex (M.t0 p.1[a]) (p.1[a.1 + 1]'ha)) ∧
      M.SameVertex (p.1[0]'hne) (M.faceStep^[p.2.1.1] x) ∧
      M.SameVertex (M.t0 (p.1[p.1.length - 1]'(by omega))) (M.faceStep^[p.2.2.1] x) := by
  intro p
  have hpos_Γ : 0 < Γ'.length := hΓ'_cyc.1
  have hvi := hint_valid i
  have hlen : p.1.length = intervals[i].2 - intervals[i].1 := liftedRun_length Γ' intervals pull pos i
  have hget : ∀ d (hd : d < p.1.length) (hd' : d < intervals[i].2 - intervals[i].1),
      p.1[d]'hd = pull i d hd' := liftedRun_getElem Γ' intervals pull pos i
  have hne : 0 < p.1.length := by rw [hlen]; omega
  refine ⟨hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hc
    have hd' : d < intervals[i].2 - intervals[i].1 := by rw [← hlen]; exact hd
    rw [hget d hd hd']
    obtain ⟨ho1, ho2, _⟩ := hpull_spec i d hd' (by omega); exact ⟨ho1, ho2⟩
  · intro a b hab hsv
    have ha' : a.1 < intervals[i].2 - intervals[i].1 := by rw [← hlen]; exact a.2
    have hb' : b.1 < intervals[i].2 - intervals[i].1 := by rw [← hlen]; exact b.2
    rw [Fin.getElem_fin, hget a.1 a.2 ha', Fin.getElem_fin, hget b.1 b.2 hb'] at hsv
    have hla : intervals[i].1 + a.1 < Γ'.length := by omega
    have hlb : intervals[i].1 + b.1 < Γ'.length := by omega
    obtain ⟨hoa, _, hfa⟩ := hpull_spec i a.1 ha' hla
    obtain ⟨hob, _, hfb⟩ := hpull_spec i b.1 hb' hlb
    have hlabP : P.lab (Γ'[intervals[i].1 + a.1]'hla) = P.lab (Γ'[intervals[i].1 + b.1]'hlb) := by
      rw [hfa, hfb, hlab_F, hlab_F]; exact hM.lab_eq_of_sameVertex hsv
    obtain ⟨v, hv⟩ := hΓ'_lab _ (List.getElem_mem hla)
    exact hΓ'_cyc.2.1 ⟨intervals[i].1 + a.1, hla⟩ ⟨intervals[i].1 + b.1, hlb⟩
      (fun h => hab (Fin.ext (by have := Fin.mk.inj h; omega)))
      (hP.2.2 _ _ v hv (hlabP.symm.trans hv))
  · intro a hsv
    have ha' : a.1 < intervals[i].2 - intervals[i].1 := by rw [← hlen]; exact a.2
    have hlast' : p.1.length - 1 < intervals[i].2 - intervals[i].1 := by rw [hlen]; omega
    rw [Fin.getElem_fin, hget a.1 a.2 ha', hget (p.1.length - 1) (by omega) hlast'] at hsv
    have hla : intervals[i].1 + a.1 < Γ'.length := by omega
    have hll : intervals[i].1 + (p.1.length - 1) < Γ'.length := by omega
    obtain ⟨hoa, _, hfa⟩ := hpull_spec i a.1 ha' hla
    obtain ⟨hol, _, hfl⟩ := hpull_spec i (p.1.length - 1) hlast' hll
    have hlabP : P.lab (Γ'[intervals[i].1 + a.1]'hla) =
        P.lab (P.t0 (Γ'[intervals[i].1 + (p.1.length - 1)]'hll)) := by
      rw [hfa, hfl, hlab_F, hlab_F_t0]; exact hM.lab_eq_of_sameVertex hsv
    have hnext_idx : (intervals[i].1 + (p.1.length - 1) + 1) % Γ'.length = intervals[i].2 % Γ'.length := by
      rw [hlen]; congr 1; omega
    have hsv_next := hΓ'_cyc.2.2.2 ⟨intervals[i].1 + (p.1.length - 1), hll⟩
    rw [Fin.getElem_fin] at hsv_next
    have hlab_next := hP.lab_eq_of_sameVertex hsv_next
    have heq_next : Γ'[(intervals[i].1 + (p.1.length - 1) + 1) % Γ'.length]'(Nat.mod_lt _ hpos_Γ) =
        Γ'[intervals[i].2 % Γ'.length]'(Nat.mod_lt _ hpos_Γ) := getElem_idx_eq _ _ hnext_idx
    rw [heq_next] at hlab_next
    obtain ⟨v, hv⟩ := hΓ'_lab _ (List.getElem_mem hla)
    have hne_idx : intervals[i].1 + a.1 ≠ intervals[i].2 % Γ'.length := by
      rcases lt_or_eq_of_le hvi.2 with hlt | heq_c
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have := hint_strict_or_wrap i; rw [heq_c, Nat.mod_self]; omega
    exact hΓ'_cyc.2.1 ⟨intervals[i].1 + a.1, hla⟩ ⟨intervals[i].2 % Γ'.length, Nat.mod_lt _ hpos_Γ⟩
      (fun h => hne_idx (Fin.mk.inj h))
      (hP.2.2 _ _ v hv ((hlabP.trans hlab_next).symm.trans hv))
  · intro a b hab hse
    have ha' : a.1 < intervals[i].2 - intervals[i].1 := by rw [← hlen]; exact a.2
    have hb' : b.1 < intervals[i].2 - intervals[i].1 := by rw [← hlen]; exact b.2
    rw [Fin.getElem_fin, hget a.1 a.2 ha', Fin.getElem_fin, hget b.1 b.2 hb'] at hse
    have hla : intervals[i].1 + a.1 < Γ'.length := by omega
    have hlb : intervals[i].1 + b.1 < Γ'.length := by omega
    obtain ⟨hoa, hoa2, hfa⟩ := hpull_spec i a.1 ha' hla
    obtain ⟨hob, _, hfb⟩ := hpull_spec i b.1 hb' hlb
    exact hΓ'_cyc.2.2.1 ⟨intervals[i].1 + a.1, hla⟩ ⟨intervals[i].1 + b.1, hlb⟩
      (fun h => hab (Fin.ext (by have := Fin.mk.inj h; omega)))
      (hfa.symm ▸ hfb.symm ▸ hse_F _ _ hoa hoa2 hob hse)
  · intro a ha
    have ha' : a.1 < intervals[i].2 - intervals[i].1 := by rw [← hlen]; exact a.2
    have ha1' : a.1 + 1 < intervals[i].2 - intervals[i].1 := by rw [← hlen]; exact ha
    rw [Fin.getElem_fin, hget a.1 a.2 ha', hget (a.1 + 1) ha ha1']
    have hla : intervals[i].1 + a.1 < Γ'.length := by omega
    have hla1 : intervals[i].1 + (a.1 + 1) < Γ'.length := by omega
    obtain ⟨hoa, _, hfa⟩ := hpull_spec i a.1 ha' hla
    obtain ⟨hob, _, hfb⟩ := hpull_spec i (a.1 + 1) ha1' hla1
    have hsv := hΓ'_cyc.2.2.2 ⟨intervals[i].1 + a.1, hla⟩
    rw [Fin.getElem_fin] at hsv
    have hmod : (intervals[i].1 + a.1 + 1) % Γ'.length = intervals[i].1 + (a.1 + 1) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have heq_n : Γ'[(intervals[i].1 + a.1 + 1) % Γ'.length]'(Nat.mod_lt _ hpos_Γ) =
        Γ'[intervals[i].1 + (a.1 + 1)]'hla1 := getElem_idx_eq _ _ hmod
    rw [heq_n] at hsv
    have hlabP := hP.lab_eq_of_sameVertex hsv
    rw [hfa, hfb, hlab_F_t0, hlab_F] at hlabP
    obtain ⟨v, hv⟩ := hΓ'_lab _ (List.getElem_mem hla1)
    rw [hfb, hlab_F] at hv
    exact hM.2.2 _ _ v (hlabP.trans hv) hv
  · exact (liftedRun_endpoints hM hP inF hlab_F hlab_F_t0 hΓ'_cyc hΓ'_lab
      intervals hint_valid pull hpull_spec pos hpos_end i hne).1
  · exact (liftedRun_endpoints hM hP inF hlab_F hlab_F_t0 hΓ'_cyc hΓ'_lab
      intervals hint_valid pull hpull_spec pos hpos_end i hne).2

/-- Pairwise edge-disjointness and inclusion in `Γ'` for `liftedRun`s. -/
private theorem liftedRuns_disj_and_mem {M P : NodeMap}
    {x : Fin M.F} (inF : ∀ z : Fin M.F, ¬ M.SameFace x z → Fin P.F)
    (hse_F : ∀ (a b : Fin M.F) (ha : ¬ M.SameFace x a) (_ha2 : ¬ M.SameFace x (M.t2 a))
      (hb : ¬ M.SameFace x b), M.SameEdge a b → P.SameEdge (inF a ha) (inF b hb))
    {Γ' : List (Fin P.F)} (hΓ'_cyc : P.IsCycle Γ')
    (intervals : List (ℕ × ℕ))
    (hint_valid : ∀ i : Fin intervals.length,
      intervals[i].1 < intervals[i].2 ∧ intervals[i].2 ≤ Γ'.length)
    (hint_disj : ∀ i j : Fin intervals.length, i.1 < j.1 → intervals[i].2 ≤ intervals[j].1)
    (pull : ∀ (i : Fin intervals.length) (d : ℕ), d < intervals[i].2 - intervals[i].1 → Fin M.F)
    (hpull_spec : ∀ (i : Fin intervals.length) (d : ℕ) (hd : d < intervals[i].2 - intervals[i].1)
      (hdl : intervals[i].1 + d < Γ'.length),
      ∃ (ho : ¬ M.SameFace x (pull i d hd)),
        ¬ M.SameFace x (M.t2 (pull i d hd)) ∧
        Γ'[intervals[i].1 + d]'hdl = inF (pull i d hd) ho)
    (pos : ℕ → Fin (M.faceLength x)) :
    let Ps := (List.finRange intervals.length).map (liftedRun Γ' intervals pull pos)
    (∀ a b : Fin Ps.length, a ≠ b → ∀ c₁ ∈ Ps[a].1, ∀ c₂ ∈ Ps[b].1, ¬ M.SameEdge c₁ c₂) ∧
    (∀ p ∈ Ps, ∀ c ∈ p.1, ∃ (ho : ¬ M.SameFace x c), inF c ho ∈ Γ') := by
  intro Ps
  refine ⟨?_, ?_⟩
  · intro a b hab c₁ hc₁ c₂ hc₂ hse
    have ha_lt : a.1 < intervals.length := by simpa [Ps] using a.2
    have hb_lt : b.1 < intervals.length := by simpa [Ps] using b.2
    let ia : Fin intervals.length := ⟨a.1, ha_lt⟩
    let ib : Fin intervals.length := ⟨b.1, hb_lt⟩
    have hgetA : Ps[a] = liftedRun Γ' intervals pull pos ia := by simp [Ps, ia]
    have hgetB : Ps[b] = liftedRun Γ' intervals pull pos ib := by simp [Ps, ib]
    rw [hgetA] at hc₁; rw [hgetB] at hc₂
    obtain ⟨d1, hd1, rfl⟩ := List.mem_iff_getElem.mp hc₁
    obtain ⟨d2, hd2, rfl⟩ := List.mem_iff_getElem.mp hc₂
    have hda : d1 < intervals[ia].2 - intervals[ia].1 := by
      rw [← liftedRun_length Γ' intervals pull pos ia]; exact hd1
    have hdb : d2 < intervals[ib].2 - intervals[ib].1 := by
      rw [← liftedRun_length Γ' intervals pull pos ib]; exact hd2
    rw [liftedRun_getElem Γ' intervals pull pos ia d1 hd1 hda,
        liftedRun_getElem Γ' intervals pull pos ib d2 hd2 hdb] at hse
    have hva := hint_valid ia
    have hvb := hint_valid ib
    have hla : intervals[ia].1 + d1 < Γ'.length := by omega
    have hlb : intervals[ib].1 + d2 < Γ'.length := by omega
    obtain ⟨ho1, ho12, hf1⟩ := hpull_spec ia d1 hda hla
    obtain ⟨ho2, _, hf2⟩ := hpull_spec ib d2 hdb hlb
    have hne_ab : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    have hne_idx : intervals[ia].1 + d1 ≠ intervals[ib].1 + d2 := by
      rcases lt_or_gt_of_ne hne_ab with hlt | hgt
      · have hm := hint_disj ia ib hlt; omega
      · have hm := hint_disj ib ia hgt; omega
    exact hΓ'_cyc.2.2.1 ⟨intervals[ia].1 + d1, hla⟩ ⟨intervals[ib].1 + d2, hlb⟩
      (fun h => hne_idx (Fin.mk.inj h)) (hf1.symm ▸ hf2.symm ▸ hse_F _ _ ho1 ho12 ho2 hse)
  · intro p hp c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hc
    have hd' : d < intervals[i].2 - intervals[i].1 := by
      rw [← liftedRun_length Γ' intervals pull pos i]; exact hd
    rw [liftedRun_getElem Γ' intervals pull pos i d hd hd']
    have hvi := hint_valid i
    obtain ⟨ho, _, hfg⟩ := hpull_spec i d hd' (by omega)
    exact ⟨ho, hfg ▸ List.getElem_mem _⟩

/-- Single-side multi-run coloring on one sphere component `M` embedded into `P` via `inF`.
Shared between `M₁` and `M₂` in `abstract_twoSphere_multiRun_color`. -/
private theorem singleSide_multiRun_color
    {M P : NodeMap} (hM : M.IsValid) (hP : P.IsValid) (hM_chi : M.eulerChar = 2)
    {x : Fin M.F} (hS : M.IsSimpleFace x)
    (inF : ∀ a : Fin M.F, ¬ M.SameFace x a → Fin P.F)
    (hlab_F : ∀ (z : Fin M.F) (hz : ¬ M.SameFace x z), P.lab (inF z hz) = M.lab z)
    (hlab_F_t0 : ∀ (z : Fin M.F) (hz : ¬ M.SameFace x z), P.lab (P.t0 (inF z hz)) = M.lab (M.t0 z))
    (hse_F : ∀ (a b : Fin M.F) (ha : ¬ M.SameFace x a) (_ha2 : ¬ M.SameFace x (M.t2 a))
      (hb : ¬ M.SameFace x b), M.SameEdge a b → P.SameEdge (inF a ha) (inF b hb))
    {Γ' : List (Fin P.F)} (hΓ'_cyc : P.IsCycle Γ') (hΓ'_lab : ∀ c ∈ Γ', ∃ v, P.lab c = some v)
    (intervals : List (ℕ × ℕ))
    (hint_valid : ∀ i : Fin intervals.length, intervals[i].1 < intervals[i].2 ∧ intervals[i].2 ≤ Γ'.length)
    (hint_disj : ∀ i j : Fin intervals.length, i.1 < j.1 → intervals[i].2 ≤ intervals[j].1)
    (hint_strict_or_wrap : ∀ i : Fin intervals.length, intervals[i].2 < Γ'.length ∨ 0 < intervals[i].1)
    (hsplit : ∀ (i : Fin intervals.length) (d : ℕ) (_hd : d < intervals[i].2 - intervals[i].1)
      (hdl : intervals[i].1 + d < Γ'.length),
      ∃ (c : Fin M.F) (ho : ¬ M.SameFace x c), ¬ M.SameFace x (M.t2 c) ∧ Γ'[intervals[i].1 + d]'hdl = inF c ho)
    (pos : ℕ → Fin (M.faceLength x))
    (SW : List ℕ)
    (hSW_perm : ((intervals.flatMap fun p => [p.1, p.2 % Γ'.length]).map
      (fun q => if hq : q < Γ'.length then (P.lab (Γ'[q]'hq)).getD 0 else 0)).Perm SW)
    (hsw_pos : ∀ v ∈ SW, M.lab (M.faceStep^[(pos v).1] x) = some v) :
    ∃ (Γ_M : List (Fin M.F)) (_hΓ_off : ∀ c ∈ Γ_M, ¬ M.SameFace x c) (col : Fin M.F → Bool),
      (∀ c ∈ Γ_M, ∃ ho : ¬ M.SameFace x c, inF c ho ∈ Γ') ∧
      (∀ z, col (M.t0 z) = col z) ∧ (∀ z, col (M.t1 z) = col z) ∧
      (∀ z, ¬ M.SameFace x z → ¬ M.SameFace x (M.t2 z) → (∀ c ∈ Γ_M, ¬ M.SameEdge z c) → col (M.t2 z) = col z) ∧
      (∀ k : Fin (M.faceLength x),
        col (M.t2 (M.faceStep^[k.1] x)) = xorParity (fun v => decide ((pos v).1 ≤ k.1)) SW) := by
  classical
  let vOf' : ℕ → ℕ := fun q => if hq : q < Γ'.length then (P.lab (Γ'[q]'hq)).getD 0 else 0
  let pull : ∀ (i : Fin intervals.length) (d : ℕ), d < intervals[i].2 - intervals[i].1 → Fin M.F := fun i d hd =>
    have hdl : intervals[i].1 + d < Γ'.length := by have := hint_valid i; omega
    (hsplit i d hd hdl).choose
  have hpull_spec : ∀ (i : Fin intervals.length) (d : ℕ) (hd : d < intervals[i].2 - intervals[i].1)
      (hdl : intervals[i].1 + d < Γ'.length),
      ∃ (ho : ¬ M.SameFace x (pull i d hd)), ¬ M.SameFace x (M.t2 (pull i d hd)) ∧
        Γ'[intervals[i].1 + d]'hdl = inF (pull i d hd) ho := fun i d hd hdl =>
    (hsplit i d hd hdl).choose_spec
  let Ps := (List.finRange intervals.length).map (liftedRun Γ' intervals pull pos)
  have hpos_end : ∀ (i : Fin intervals.length) (h1 : intervals[i].1 < Γ'.length)
      (h2 : intervals[i].2 % Γ'.length < Γ'.length),
      M.lab (M.faceStep^[(pos ((P.lab (Γ'[intervals[i].1]'h1)).getD 0)).1] x) =
        some ((P.lab (Γ'[intervals[i].1]'h1)).getD 0) ∧
      M.lab (M.faceStep^[(pos ((P.lab (Γ'[intervals[i].2 % Γ'.length]'h2)).getD 0)).1] x) =
        some ((P.lab (Γ'[intervals[i].2 % Γ'.length]'h2)).getD 0) := fun i h1 h2 => by
    have hm1 : vOf' intervals[i].1 ∈ SW :=
      hSW_perm.subset (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨intervals[i], List.getElem_mem i.2, by simp⟩))
    have hm2 : vOf' (intervals[i].2 % Γ'.length) ∈ SW :=
      hSW_perm.subset (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨intervals[i], List.getElem_mem i.2, by simp⟩))
    have heq1 : vOf' intervals[i].1 = (P.lab (Γ'[intervals[i].1]'h1)).getD 0 := by simp only [vOf', h1, ↓reduceDIte]
    have heq2 : vOf' (intervals[i].2 % Γ'.length) = (P.lab (Γ'[intervals[i].2 % Γ'.length]'h2)).getD 0 := by
      simp only [vOf', h2, ↓reduceDIte]
    exact ⟨heq1 ▸ hsw_pos _ hm1, heq2 ▸ hsw_pos _ hm2⟩
  have hPs_valid : ∀ p ∈ Ps,
      ∃ hne : 0 < p.1.length,
        (∀ c ∈ p.1, ¬ M.SameFace x c ∧ ¬ M.SameFace x (M.t2 c)) ∧
        (∀ a b : Fin p.1.length, a ≠ b → ¬ M.SameVertex p.1[a] p.1[b]) ∧
        (∀ a : Fin p.1.length, ¬ M.SameVertex p.1[a] (M.t0 (p.1[p.1.length - 1]'(by omega)))) ∧
        (∀ a b : Fin p.1.length, a ≠ b → ¬ M.SameEdge p.1[a] p.1[b]) ∧
        (∀ a : Fin p.1.length, ∀ ha : a.1 + 1 < p.1.length, M.SameVertex (M.t0 p.1[a]) (p.1[a.1 + 1]'ha)) ∧
        M.SameVertex (p.1[0]'hne) (M.faceStep^[p.2.1.1] x) ∧
        M.SameVertex (M.t0 (p.1[p.1.length - 1]'(by omega))) (M.faceStep^[p.2.2.1] x) := by
    intro p hp; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact liftedRun_valid hM hP inF hlab_F hlab_F_t0 hse_F hΓ'_cyc hΓ'_lab
      intervals hint_valid hint_strict_or_wrap pull hpull_spec pos hpos_end i
  obtain ⟨hPs_disj, hPs_inΓ⟩ := liftedRuns_disj_and_mem inF hse_F hΓ'_cyc
    intervals hint_valid hint_disj pull hpull_spec pos
  let k_ref : Fin (M.faceLength x) := ⟨M.faceLength x - 1, by have := hM.1.faceLength_pos x; omega⟩
  obtain ⟨col, ht0, ht1, ht2, _, hbdry⟩ :=
    sphere_multiPath_telescoping_color hM.1 hM_chi hS k_ref Ps hPs_valid hPs_disj
  let Γ_M : List (Fin M.F) := Ps.flatMap Prod.fst
  have hΓ_off : ∀ c ∈ Γ_M, ¬ M.SameFace x c := fun c hc => by
    obtain ⟨p, hp, hcp⟩ := List.mem_flatMap.mp hc; exact ((hPs_valid p hp).choose_spec.1 c hcp).1
  have hpos_id : ∀ (L y : ℕ), y < L → (y + L - (L - 1 + 1) % L) % L = y := fun L y hy => by
    rw [show L - 1 + 1 = L by omega, Nat.mod_self, Nat.sub_zero,
        Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  have heps_eq : (Ps.flatMap fun p => [p.2.1, p.2.2]) =
      ((intervals.flatMap fun p => [p.1, p.2 % Γ'.length]).map vOf').map pos := by
    have h1' : (Ps.flatMap fun p => [p.2.1, p.2.2]) =
        intervals.flatMap fun p => [pos (vOf' p.1), pos (vOf' (p.2 % Γ'.length))] := by
      conv_rhs => rw [← List.map_getElem_finRange intervals]
      simp only [Ps, liftedRun, vOf', List.flatMap_map]; rfl
    rw [h1']; simp [List.map_flatMap]
  refine ⟨Γ_M, hΓ_off, col, fun c hc => ?_, ht0, ht1,
    fun z hz1 hz2 hmiss => ht2 z hz1 hz2 fun p hp c hc => hmiss c (List.mem_flatMap.mpr ⟨p, hp, hc⟩),
    fun k => ?_⟩
  · obtain ⟨p, hp, hcp⟩ := List.mem_flatMap.mp hc; exact hPs_inΓ p hp c hcp
  · rw [hbdry k, heps_eq, xorParity_map, ← xorParity_perm _ hSW_perm]
    apply xorParity_congr; intro v _
    simp only [k_ref, hpos_id _ _ (pos v).2, hpos_id _ _ k.2]

/-- Abstract core of `doublePaste_multiRun_color`, parametric in an opaque host map `P` and
two embeddings `inF1`, `inR2` from sphere maps `M₁`, `M₂`. Keeping `P` opaque prevents Lean's
unifier from unfolding nested `pasteSimpleFace` applications during list/index combinatorics. -/
private theorem abstract_twoSphere_multiRun_color
    {M₁ M₂ P : NodeMap} (h1 : M₁.IsValid) (h2 : M₂.IsValid) (hP : P.IsValid)
    (h1_chi : M₁.eulerChar = 2) (h2_chi : M₂.eulerChar = 2)
    {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (hS₁ : M₁.IsSimpleFace x₁) (hS₂ : M₂.IsSimpleFace x₂)
    (inF1 : ∀ a : Fin M₁.F, ¬ M₁.SameFace x₁ a → Fin P.F)
    (hlab_F1 : ∀ (z : Fin M₁.F) (hz : ¬ M₁.SameFace x₁ z), P.lab (inF1 z hz) = M₁.lab z)
    (hlab_F1_t0 : ∀ (z : Fin M₁.F) (hz : ¬ M₁.SameFace x₁ z), P.lab (P.t0 (inF1 z hz)) = M₁.lab (M₁.t0 z))
    (hse_F1 : ∀ (a b : Fin M₁.F) (ha : ¬ M₁.SameFace x₁ a) (_ha2 : ¬ M₁.SameFace x₁ (M₁.t2 a))
      (hb : ¬ M₁.SameFace x₁ b), M₁.SameEdge a b → P.SameEdge (inF1 a ha) (inF1 b hb))
    (inR2 : ∀ a : Fin M₂.F, ¬ M₂.SameFace x₂ a → Fin P.F)
    (hlab_R2 : ∀ (z : Fin M₂.F) (hz : ¬ M₂.SameFace x₂ z), P.lab (inR2 z hz) = M₂.lab z)
    (hlab_R2_t0 : ∀ (z : Fin M₂.F) (hz : ¬ M₂.SameFace x₂ z), P.lab (P.t0 (inR2 z hz)) = M₂.lab (M₂.t0 z))
    (hse_R2 : ∀ (a b : Fin M₂.F) (ha : ¬ M₂.SameFace x₂ a) (_ha2 : ¬ M₂.SameFace x₂ (M₂.t2 a))
      (hb : ¬ M₂.SameFace x₂ b), M₂.SameEdge a b → P.SameEdge (inR2 a ha) (inR2 b hb))
    {Γ : List (Fin P.F)} (hΓ_cyc : P.IsCycle Γ) (side : Fin P.F → Bool)
    (hT : ∃ c ∈ Γ, side c = true) (hF : ∃ c ∈ Γ, side c = false)
    (hsplit_L : ∀ c ∈ Γ, side c = true →
      ∃ (c₁ : Fin M₁.F) (h1o : ¬ M₁.SameFace x₁ c₁), ¬ M₁.SameFace x₁ (M₁.t2 c₁) ∧ c = inF1 c₁ h1o)
    (hsplit_R : ∀ c ∈ Γ, side c = false →
      ∃ (c₂ : Fin M₂.F) (h2o : ¬ M₂.SameFace x₂ c₂), ¬ M₂.SameFace x₂ (M₂.t2 c₂) ∧ c = inR2 c₂ h2o)
    (hΓ_lab : ∀ c ∈ Γ, ∃ v, P.lab c = some v)
    (pos1 : ℕ → Fin (M₁.faceLength x₁)) (pos2 : ℕ → Fin (M₂.faceLength x₂))
    (hsw_pos : ∀ v ∈ switchVerts Γ side P.lab,
      M₁.lab (M₁.faceStep^[(pos1 v).1] x₁) = some v ∧ M₂.lab (M₂.faceStep^[(pos2 v).1] x₂) = some v) :
    let SW := switchVerts Γ side P.lab
    ∃ (Γ₁ : List (Fin M₁.F)) (Γ₂ : List (Fin M₂.F))
      (hΓ₁_off : ∀ c ∈ Γ₁, ¬ M₁.SameFace x₁ c)
      (hΓ₂_off : ∀ c ∈ Γ₂, ¬ M₂.SameFace x₂ c)
      (col₁ : Fin M₁.F → Bool) (col₂ : Fin M₂.F → Bool),
      SW.length % 2 = 0 ∧
      (∀ z, P.OnCycle (Γ₁.attach.map (fun ⟨c, hc⟩ => inF1 c (hΓ₁_off c hc)) ++
        Γ₂.attach.map (fun ⟨c, hc⟩ => inR2 c (hΓ₂_off c hc))) z → P.OnCycle Γ z) ∧
      (∀ z, col₁ (M₁.t0 z) = col₁ z) ∧ (∀ z, col₁ (M₁.t1 z) = col₁ z) ∧
      (∀ z, ¬ M₁.SameFace x₁ z → ¬ M₁.SameFace x₁ (M₁.t2 z) → (∀ c ∈ Γ₁, ¬ M₁.SameEdge z c) → col₁ (M₁.t2 z) = col₁ z) ∧
      (∀ z, col₂ (M₂.t0 z) = col₂ z) ∧ (∀ z, col₂ (M₂.t1 z) = col₂ z) ∧
      (∀ z, ¬ M₂.SameFace x₂ z → ¬ M₂.SameFace x₂ (M₂.t2 z) → (∀ c ∈ Γ₂, ¬ M₂.SameEdge z c) → col₂ (M₂.t2 z) = col₂ z) ∧
      (∀ k : Fin (M₁.faceLength x₁),
        col₁ (M₁.t2 (M₁.faceStep^[k.1] x₁)) = xorParity (fun v => decide ((pos1 v).1 ≤ k.1)) SW) ∧
      (∀ k' : Fin (M₂.faceLength x₂),
        col₂ (M₂.t2 (M₂.faceStep^[k'.1] x₂)) = xorParity (fun v => decide ((pos2 v).1 ≤ k'.1)) SW) := by
  intro SW
  obtain ⟨rot, hrot, pairs, _, _, _, hp_props, _, hp_mono, hSW_perm_T, hSW_perm_F, hSW_even⟩ :=
    splitCyclicRuns_switchVerts_perm Γ side P.lab hT hF
  let Γ' := Γ.rotate rot
  have hΓ'_len : Γ'.length = Γ.length := List.length_rotate Γ rot
  have hΓ'_mem : ∀ c ∈ Γ', c ∈ Γ := fun c hc => (List.mem_rotate (l := Γ) (n := rot)).mp hc
  have hΓ'_cyc : P.IsCycle Γ' := isCycle_rotate hΓ_cyc hrot
  let ints₁ : List (ℕ × ℕ) := pairs.map Prod.fst
  let ints₂ : List (ℕ × ℕ) := pairs.map Prod.snd
  have hint1_v : ∀ i : Fin ints₁.length, ints₁[i].1 < ints₁[i].2 ∧ ints₁[i].2 ≤ Γ'.length := fun i => by
    have hi : i.1 < pairs.length := by simpa [ints₁] using i.2
    have hpi := hp_props ⟨i.1, hi⟩; simp only [Fin.getElem_fin, ints₁, List.getElem_map] at hpi ⊢; omega
  have hint2_v : ∀ i : Fin ints₂.length, ints₂[i].1 < ints₂[i].2 ∧ ints₂[i].2 ≤ Γ'.length := fun i => by
    have hi : i.1 < pairs.length := by simpa [ints₂] using i.2
    have hpi := hp_props ⟨i.1, hi⟩; simp only [Fin.getElem_fin, ints₂, List.getElem_map] at hpi ⊢; omega
  have hperm1 : ((ints₁.flatMap fun p => [p.1, p.2 % Γ'.length]).map
      (fun q => if hq : q < Γ'.length then (P.lab (Γ'[q]'hq)).getD 0 else 0)).Perm SW := by
    have h1 : (ints₁.flatMap fun p => [p.1, p.2 % Γ'.length]) =
        pairs.flatMap fun p => [p.1.1, p.1.2 % Γ.length] := by simp [ints₁, List.flatMap_map, hΓ'_len]
    rw [h1]; exact hSW_perm_T
  have hperm2 : ((ints₂.flatMap fun p => [p.1, p.2 % Γ'.length]).map
      (fun q => if hq : q < Γ'.length then (P.lab (Γ'[q]'hq)).getD 0 else 0)).Perm SW := by
    have h2 : (ints₂.flatMap fun p => [p.1, p.2 % Γ'.length]) =
        pairs.flatMap fun p => [p.2.1, p.2.2 % Γ.length] := by simp [ints₂, List.flatMap_map, hΓ'_len]
    rw [h2]; exact hSW_perm_F
  obtain ⟨Γ₁, hΓ₁_off, col₁, hΓ₁_in, h1_t0, h1_t1, h1_t2, h1_bdry⟩ :=
    singleSide_multiRun_color h1 hP h1_chi hS₁ inF1 hlab_F1 hlab_F1_t0 hse_F1 hΓ'_cyc
      (fun c hc => hΓ_lab c (hΓ'_mem c hc)) ints₁ hint1_v
      (fun i j hij => by
        have hi : i.1 < pairs.length := by simpa [ints₁] using i.2
        have hj : j.1 < pairs.length := by simpa [ints₁] using j.2
        have hm := hp_mono ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij; have hpi := hp_props ⟨i.1, hi⟩
        simp only [Fin.getElem_fin, ints₁, List.getElem_map] at hm hpi ⊢; omega)
      (fun i => Or.inl (by
        have hi : i.1 < pairs.length := by simpa [ints₁] using i.2
        have hpi := hp_props ⟨i.1, hi⟩; simp only [Fin.getElem_fin, ints₁, List.getElem_map] at hpi ⊢; omega))
      (fun i d hd hdl => by
        have hi : i.1 < pairs.length := by simpa [ints₁] using i.2
        have hpi := hp_props ⟨i.1, hi⟩
        have heq1 : ints₁[i].1 = pairs[i.1].1.1 := by simp [ints₁]
        have heq2 : ints₁[i].2 = pairs[i.1].1.2 := by simp [ints₁]
        have htr : side (Γ'[ints₁[i].1 + d]'hdl) = true := by
          simp only [Fin.getElem_fin] at hpi heq1 heq2 hd hdl ⊢
          exact hpi.2.2.2.2.1 (ints₁[i.1].1 + d) hdl (by omega) (by omega)
        exact hsplit_L _ (hΓ'_mem _ (List.getElem_mem hdl)) htr)
      pos1 SW hperm1 (fun v hv => (hsw_pos v hv).1)
  obtain ⟨Γ₂, hΓ₂_off, col₂, hΓ₂_in, h2_t0, h2_t1, h2_t2, h2_bdry⟩ :=
    singleSide_multiRun_color h2 hP h2_chi hS₂ inR2 hlab_R2 hlab_R2_t0 hse_R2 hΓ'_cyc
      (fun c hc => hΓ_lab c (hΓ'_mem c hc)) ints₂ hint2_v
      (fun i j hij => by
        have hi : i.1 < pairs.length := by simpa [ints₂] using i.2
        have hj : j.1 < pairs.length := by simpa [ints₂] using j.2
        have hm := hp_mono ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij; have hpj := hp_props ⟨j.1, hj⟩
        simp only [Fin.getElem_fin, ints₂, List.getElem_map] at hm hpj ⊢; omega)
      (fun i => Or.inr (by
        have hi : i.1 < pairs.length := by simpa [ints₂] using i.2
        have hpi := hp_props ⟨i.1, hi⟩; simp only [Fin.getElem_fin, ints₂, List.getElem_map] at hpi ⊢; omega))
      (fun i d hd hdl => by
        have hi : i.1 < pairs.length := by simpa [ints₂] using i.2
        have hpi := hp_props ⟨i.1, hi⟩
        have heq1 : ints₂[i].1 = pairs[i.1].2.1 := by simp [ints₂]
        have heq2 : ints₂[i].2 = pairs[i.1].2.2 := by simp [ints₂]
        have hfl : side (Γ'[ints₂[i].1 + d]'hdl) = false := by
          simp only [Fin.getElem_fin] at hpi heq1 heq2 hd hdl ⊢
          exact hpi.2.2.2.2.2 (ints₂[i.1].1 + d) hdl (by omega) (by omega)
        exact hsplit_R _ (hΓ'_mem _ (List.getElem_mem hdl)) hfl)
      pos2 SW hperm2 (fun v hv => (hsw_pos v hv).2)
  refine ⟨Γ₁, Γ₂, hΓ₁_off, hΓ₂_off, col₁, col₂, hSW_even, ?_,
    h1_t0, h1_t1, h1_t2, h2_t0, h2_t1, h2_t2, h1_bdry, h2_bdry⟩
  rintro z ⟨c, hc, hse⟩
  rcases List.mem_append.mp hc with hL | hR
  · obtain ⟨⟨c₁, hc₁⟩, _, rfl⟩ := List.mem_map.mp hL
    obtain ⟨ho, hmem⟩ := hΓ₁_in c₁ hc₁
    exact ⟨inF1 c₁ ho, hΓ'_mem _ hmem, hse⟩
  · obtain ⟨⟨c₂, hc₂⟩, _, rfl⟩ := List.mem_map.mp hR
    obtain ⟨ho, hmem⟩ := hΓ₂_in c₂ hc₂
    exact ⟨inR2 c₂ ho, hΓ'_mem _ hmem, hse⟩

/-- **Multi-run boundary coloring on `P = paste (paste M₁ B) M₂`:**
Decomposes any simple mixed `M₁`/`M₂` cycle `Γ` on `P` via `splitCyclicRuns_switchVerts_perm`,
extracts the disjoint internal chord paths in `M₁` and `M₂`, and builds `col₁` and `col₂` via
`sphere_multiPath_telescoping_color` whose boundary values on `x₁` and `x₂` are exact `xorParity`
formulas over `switchVerts Γ side P.lab`. -/
public theorem doublePaste_multiRun_color
    {M₁ B M₂ : NodeMap} (h1 : M₁.IsValid) (hB : B.IsValid) (h2 : M₂.IsValid)
    (h1_chi : M₁.eulerChar = 2) (h2_chi : M₂.eulerChar = 2)
    {x₁ : Fin M₁.F} {b₁ b₂ : Fin B.F} {x₂ : Fin M₂.F}
    (hS₁ : M₁.IsSimpleFace x₁) (hSb₁ : B.IsSimpleFace b₁) (hS₂ : M₂.IsSimpleFace x₂)
    (hb12 : ¬ B.SameFace b₁ b₂)
    (hL₁ : M₁.faceLength x₁ = B.faceLength b₁)
    (hP1_val : (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).IsValid)
    (hL₂ : (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).faceLength
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) = M₂.faceLength x₂)
    (hP2_val : ((M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂).IsValid)
    {Γ : List (Fin ((M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂).F)}
    (hΓ_cyc : ((M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂).IsCycle Γ)
    (side : Fin ((M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂).F → Bool)
    (hT : ∃ c ∈ Γ, side c = true) (hF : ∃ c ∈ Γ, side c = false)
    (hsplit_L : ∀ c ∈ Γ, side c = true →
      ∃ (c₁ : Fin M₁.F) (h1o : ¬ M₁.SameFace x₁ c₁),
        ¬ M₁.SameFace x₁ (M₁.t2 c₁) ∧
        c = Map.pasteInL (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).toMap M₂.toMap
          (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂
          (Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ c₁ h1o)
          (fun h => (pasteFace_sameFace_characterization h1.1 hB.1 hL₁ hSb₁).2.2 c₁ h1o b₂ hb12 h.symm))
    (hsplit_R : ∀ c ∈ Γ, side c = false →
      ∃ (c₂ : Fin M₂.F) (h2o : ¬ M₂.SameFace x₂ c₂),
        ¬ M₂.SameFace x₂ (M₂.t2 c₂) ∧
        c = Map.pasteInR (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).toMap M₂.toMap
          (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂ c₂ h2o)
    (hΓ_lab : ∀ c ∈ Γ, ∃ v, ((M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂).lab c = some v)
    (pos1 : ℕ → Fin (M₁.faceLength x₁)) (pos2 : ℕ → Fin (M₂.faceLength x₂))
    (hsw_pos : ∀ v ∈ switchVerts Γ side ((M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂).lab,
      M₁.lab (M₁.faceStep^[(pos1 v).1] x₁) = some v ∧ M₂.lab (M₂.faceStep^[(pos2 v).1] x₂) = some v) :
    let P₁ := M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁
    let inL1 := Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁
    let inR1 := Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁
    let b₂' := inR1 b₂ hb12
    let P := P₁.pasteSimpleFace M₂ b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
    let inL2 := Map.pasteInL P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
    let inR2 := Map.pasteInR P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
    let SW := switchVerts Γ side P.lab
    ∃ (Γ₁ : List (Fin M₁.F)) (Γ₂ : List (Fin M₂.F))
      (hΓ₁_off : ∀ c ∈ Γ₁, ¬ M₁.SameFace x₁ c)
      (hΓ₂_off : ∀ c ∈ Γ₂, ¬ M₂.SameFace x₂ c)
      (col₁ : Fin M₁.F → Bool) (col₂ : Fin M₂.F → Bool),
      SW.length % 2 = 0 ∧
      (∀ z, P.OnCycle (Γ₁.attach.map (fun ⟨c, hc⟩ =>
          inL2 (inL1 c (hΓ₁_off c hc))
            (fun h => (pasteFace_sameFace_characterization h1.1 hB.1 hL₁ hSb₁).2.2 c (hΓ₁_off c hc) b₂ hb12 h.symm)) ++
        Γ₂.attach.map (fun ⟨c, hc⟩ => inR2 c (hΓ₂_off c hc))) z → P.OnCycle Γ z) ∧
      (∀ z, col₁ (M₁.t0 z) = col₁ z) ∧ (∀ z, col₁ (M₁.t1 z) = col₁ z) ∧
      (∀ z, ¬ M₁.SameFace x₁ z → ¬ M₁.SameFace x₁ (M₁.t2 z) → (∀ c ∈ Γ₁, ¬ M₁.SameEdge z c) → col₁ (M₁.t2 z) = col₁ z) ∧
      (∀ z, col₂ (M₂.t0 z) = col₂ z) ∧ (∀ z, col₂ (M₂.t1 z) = col₂ z) ∧
      (∀ z, ¬ M₂.SameFace x₂ z → ¬ M₂.SameFace x₂ (M₂.t2 z) → (∀ c ∈ Γ₂, ¬ M₂.SameEdge z c) → col₂ (M₂.t2 z) = col₂ z) ∧
      (∀ k : Fin (M₁.faceLength x₁),
        col₁ (M₁.t2 (M₁.faceStep^[k.1] x₁)) = xorParity (fun v => decide ((pos1 v).1 ≤ k.1)) SW) ∧
      (∀ k' : Fin (M₂.faceLength x₂),
        col₂ (M₂.t2 (M₂.faceStep^[k'.1] x₂)) = xorParity (fun v => decide ((pos2 v).1 ≤ k'.1)) SW) := by
  intro P₁ inL1 inR1 b₂' P inL2 inR2 SW
  let inF1 : ∀ z : Fin M₁.F, ¬ M₁.SameFace x₁ z → Fin P.F := fun z hz =>
    inL2 (inL1 z hz) (fun h => (pasteFace_sameFace_characterization h1.1 hB.1 hL₁ hSb₁).2.2 z hz b₂ hb12 h.symm)
  have hinL2_eq : ∀ {u v : Fin P₁.F} (hu : ¬ P₁.SameFace b₂' u) (hv : ¬ P₁.SameFace b₂' v),
      u = v → inL2 u hu = inL2 v hv := by rintro u _ hu hv rfl; rfl
  have hlab_F1 : ∀ (z : Fin M₁.F) (hz : ¬ M₁.SameFace x₁ z), P.lab (inF1 z hz) = M₁.lab z := fun z hz => by
    have hL1 : P₁.lab (inL1 z hz) = M₁.lab z := by
      dsimp only [inL1, P₁, NodeMap.pasteSimpleFace]; rw [Map.pasteInL_eq]; simp
    have hL2 : P.lab (inF1 z hz) = P₁.lab (inL1 z hz) := by
      dsimp only [inF1, inL2, P, NodeMap.pasteSimpleFace]; rw [Map.pasteInL_eq]; simp
    exact hL2.trans hL1
  have hlab_F1_t0 : ∀ (z : Fin M₁.F) (hz : ¬ M₁.SameFace x₁ z), P.lab (P.t0 (inF1 z hz)) = M₁.lab (M₁.t0 z) := fun z hz => by
    have hzt0 : ¬ M₁.SameFace x₁ (M₁.t0 z) := fun h => hz (h.trans (M₁.toMap.sameFace_t0 z).symm)
    have ht0_1 : P₁.t0 (inL1 z hz) = inL1 (M₁.t0 z) hzt0 := Map.pasteFace_t0_L h1.1 hB.1 hL₁ hSb₁ z hz
    have ht0_2 : P.t0 (inF1 z hz) = inF1 (M₁.t0 z) hzt0 := by
      dsimp only [inF1]; rw [Map.pasteFace_t0_L hP1_val.1 h2.1 hL₂ hS₂]
      exact hinL2_eq _ _ ht0_1
    rw [ht0_2, hlab_F1]
  have hlab_R2 : ∀ (z : Fin M₂.F) (hz : ¬ M₂.SameFace x₂ z), P.lab (inR2 z hz) = M₂.lab z := fun z hz => by
    dsimp only [inR2, P, NodeMap.pasteSimpleFace]; rw [Map.pasteInR_eq]; simp
  have hlab_R2_t0 : ∀ (z : Fin M₂.F) (hz : ¬ M₂.SameFace x₂ z), P.lab (P.t0 (inR2 z hz)) = M₂.lab (M₂.t0 z) := fun z hz => by
    rw [Map.pasteFace_t0_R hP1_val.1 h2.1 hL₂ hS₂ z hz, hlab_R2]
  have hse_F1 : ∀ (a b : Fin M₁.F) (ha : ¬ M₁.SameFace x₁ a) (ha2 : ¬ M₁.SameFace x₁ (M₁.t2 a))
      (hb : ¬ M₁.SameFace x₁ b), M₁.SameEdge a b → P.SameEdge (inF1 a ha) (inF1 b hb) := by
    intro a b ha ha2 hb hse
    have ht0a : ¬ M₁.SameFace x₁ (M₁.t0 a) := fun h => ha (h.trans (M₁.toMap.sameFace_t0 a).symm)
    have ht0a2 : ¬ M₁.SameFace x₁ (M₁.t0 (M₁.t2 a)) := fun h => ha2 (h.trans (M₁.toMap.sameFace_t0 _).symm)
    have hF1_t0 : P.t0 (inF1 a ha) = inF1 (M₁.t0 a) ht0a := by
      dsimp only [inF1]; rw [Map.pasteFace_t0_L hP1_val.1 h2.1 hL₂ hS₂]
      exact hinL2_eq _ _ (Map.pasteFace_t0_L h1.1 hB.1 hL₁ hSb₁ a ha)
    have hF1_t2 : P.t2 (inF1 a ha) = inF1 (M₁.t2 a) ha2 := by
      have ht2_1 : P₁.t2 (inL1 a ha) = inL1 (M₁.t2 a) ha2 := Map.pasteFace_t2_L_out h1.1 hB.1 hL₁ hSb₁ a ha ha2
      have hnb2 : ¬ P₁.SameFace b₂' (P₁.t2 (inL1 a ha)) := by
        rw [ht2_1]; exact fun h => (pasteFace_sameFace_characterization h1.1 hB.1 hL₁ hSb₁).2.2 _ ha2 b₂ hb12 h.symm
      dsimp only [inF1]; rw [Map.pasteFace_t2_L_out hP1_val.1 h2.1 hL₂ hS₂ _ _ hnb2]
      exact hinL2_eq _ _ ht2_1
    rcases (M₁.toMap.sameEdge_iff h1.1).mp hse with rfl | rfl | rfl | rfl
    · exact P.toMap.sameEdge_refl _
    · rw [← hF1_t0]; exact P.toMap.sameEdge_t0 _
    · rw [← hF1_t2]; exact P.toMap.sameEdge_t2 _
    · have hF1_t02 : P.t0 (P.t2 (inF1 a ha)) = inF1 (M₁.t0 (M₁.t2 a)) ht0a2 := by
        rw [hF1_t2]; dsimp only [inF1]; rw [Map.pasteFace_t0_L hP1_val.1 h2.1 hL₂ hS₂]
        exact hinL2_eq _ _ (Map.pasteFace_t0_L h1.1 hB.1 hL₁ hSb₁ _ ha2)
      rw [← hF1_t02]; exact (P.toMap.sameEdge_t2 _).trans (P.toMap.sameEdge_t0 _)
  have hse_R2 : ∀ (a b : Fin M₂.F) (ha : ¬ M₂.SameFace x₂ a) (ha2 : ¬ M₂.SameFace x₂ (M₂.t2 a))
      (hb : ¬ M₂.SameFace x₂ b), M₂.SameEdge a b → P.SameEdge (inR2 a ha) (inR2 b hb) :=
    fun a b ha ha2 hb hse => (pasteFace_sameEdge_R hP1_val.1 h2.1 hL₂ hS₂ (a := a) ha ha2 (b := b) hb).mpr hse
  exact abstract_twoSphere_multiRun_color h1 h2 hP2_val h1_chi h2_chi hS₁ hS₂
    inF1 hlab_F1 hlab_F1_t0 hse_F1 inR2 hlab_R2 hlab_R2_t0 hse_R2
    hΓ_cyc side hT hF hsplit_L hsplit_R hΓ_lab pos1 pos2 hsw_pos

end MultiRun

end MinorDecomp

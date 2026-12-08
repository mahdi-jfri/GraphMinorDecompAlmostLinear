module

public import MinorDecomp.Nest.MultiChordColor
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Cyclic Switch Vertices and Alternating-Run Endpoint Permutations (Lemma 10.7)

Pure list-combinatorics layer on top of `MultiChordColor.splitCyclicRuns`:
1. `switchVerts` and `mem_switchVerts_iff`: extracts the list of vertex labels at positions
   `s < Γ.length` where a Boolean predicate `side` changes across `(s - 1) → s` cyclically.
2. `switchVerts_arc_parity`: computes `xorParity P (switchVerts Γ side lab)` over any cyclic arc
   `(s₁ .. s₂]` via `xorParity_bool_transitions`.
3. `splitCyclicRuns_switchVerts_perm`: upgrades `splitCyclicRuns` with monotonicity `hp_mono`,
   evenness `SW.length % 2 = 0`, and `List.Perm` equating both endpoint label lists (`epsT.map vOf'`
   and `epsF.map vOf'`) to `switchVerts Γ side lab`.
-/

namespace MinorDecomp

@[expose] public section

/-- The list of vertex labels at switch positions `s < Γ.length` where `side Γ[s] ≠ side Γ[s - 1]`
(indices taken cyclically modulo `Γ.length`). -/
def switchVerts {α : Type*} (Γ : List α) (side : α → Bool) (lab : α → Option ℕ) : List ℕ :=
  if h : 0 < Γ.length then
    ((List.range Γ.length).filter fun s =>
      if hs : s < Γ.length then
        decide (side (Γ[s]'hs) ≠ side (Γ[(s + Γ.length - 1) % Γ.length]'(Nat.mod_lt _ h)))
      else false).map fun s =>
        if hs : s < Γ.length then (lab (Γ[s]'hs)).getD 0 else 0
  else []

end

public section

/-- Cancellation of modular rotation shifts. -/
theorem rot_mod_cancel {L rot a b : ℕ} (hrot : rot < L) (ha : a < L) (hb : b < L)
    (heq : (a + rot) % L = (b + rot) % L) : a = b := by
  have h1 : ((a + rot) % L + (L - rot)) % L = a := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show a + rot + (L - rot) = a + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  have h2 : ((b + rot) % L + (L - rot)) % L = b := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show b + rot + (L - rot) = b + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  rw [← h1, heq, h2]

/-- Membership characterization of `switchVerts`. -/
theorem mem_switchVerts_iff {α : Type*} {Γ : List α} (hpos : 0 < Γ.length)
    (side : α → Bool) (lab : α → Option ℕ) (v : ℕ) :
    v ∈ switchVerts Γ side lab ↔
      ∃ (s : ℕ) (hs : s < Γ.length),
        side (Γ[s]'hs) ≠ side (Γ[(s + Γ.length - 1) % Γ.length]'(Nat.mod_lt _ hpos)) ∧
        (lab (Γ[s]'hs)).getD 0 = v := by
  simp only [switchVerts, hpos, ↓reduceDIte, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨s, ⟨hs, hsw⟩, hv⟩
    simp only [hs, ↓reduceDIte, decide_eq_true_eq] at hsw hv
    exact ⟨s, hs, hsw, hv⟩
  · rintro ⟨s, hs, hsw, hv⟩
    refine ⟨s, ⟨hs, ?_⟩, ?_⟩
    · simp only [hs, ↓reduceDIte, decide_eq_true_eq]; exact hsw
    · simp only [hs, ↓reduceDIte]; exact hv

/-- **Cyclic arc parity of `switchVerts`:**
Given `s₁, s₂ < Γ.length`, let `dist := (s₂ + Γ.length - s₁) % Γ.length`. If `P : ℕ → Bool` is
`true` on every switch vertex strictly inside `(s₁ .. s₂]` and `false` on every switch vertex
outside `(s₁ .. s₂]`, then `xorParity P (switchVerts Γ side lab) = xor (side Γ[s₁]) (side Γ[s₂])`. -/
theorem switchVerts_arc_parity {α : Type*} {Γ : List α} (hpos : 0 < Γ.length)
    (side : α → Bool) (lab : α → Option ℕ) (P : ℕ → Bool)
    {s₁ s₂ : ℕ} (hs₁ : s₁ < Γ.length) (hs₂ : s₂ < Γ.length)
    (h_in : ∀ d : ℕ, d < (s₂ + Γ.length - s₁) % Γ.length →
      let s := (s₁ + d + 1) % Γ.length
      let sp := (s₁ + d) % Γ.length
      side (Γ[s]'(Nat.mod_lt _ hpos)) ≠ side (Γ[sp]'(Nat.mod_lt _ hpos)) →
      P ((lab (Γ[s]'(Nat.mod_lt _ hpos))).getD 0) = true)
    (h_out : ∀ d : ℕ, (s₂ + Γ.length - s₁) % Γ.length ≤ d → d < Γ.length →
      let s := (s₁ + d + 1) % Γ.length
      let sp := (s₁ + d) % Γ.length
      side (Γ[s]'(Nat.mod_lt _ hpos)) ≠ side (Γ[sp]'(Nat.mod_lt _ hpos)) →
      P ((lab (Γ[s]'(Nat.mod_lt _ hpos))).getD 0) = false) :
    xorParity P (switchVerts Γ side lab) = xor (side (Γ[s₁]'hs₁)) (side (Γ[s₂]'hs₂)) := by
  let L := Γ.length
  let dist := (s₂ + L - s₁) % L
  have hdist_lt : dist < L := Nat.mod_lt _ hpos
  let f : ℕ → Bool := fun k => side (Γ[(s₁ + k) % L]'(Nat.mod_lt _ hpos))
  let g : ℕ → ℕ := fun d => (s₁ + d + 1) % L
  have hg_perm : ((List.range L).map g).Perm (List.range L) := by
    refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr ?_
    · rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb hab
      rw [List.mem_range] at ha hb
      have hsub : ∀ x < L, ((s₁ + x + 1) % L + (L - (s₁ + 1) % L)) % L = x := fun x hx => by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show s₁ + x + 1 + (L - (s₁ + 1) % L) = x + ((s₁ + 1) + (L - (s₁ + 1) % L)) by omega]
        have hlt : (s₁ + 1) % L < L := Nat.mod_lt (s₁ + 1) hpos
        have hdiv : (s₁ + 1 + (L - (s₁ + 1) % L)) % L = 0 := by
          rw [Nat.add_mod, Nat.add_mod_mod,
              show (s₁ + 1) % L + (L - (s₁ + 1) % L) = L by omega, Nat.mod_self]
        rw [Nat.add_mod, hdiv, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hx]
      rw [← hsub a ha, ← hsub b hb]; dsimp only [g] at hab; rw [hab]
    · intro x; simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨d, _, rfl⟩; exact Nat.mod_lt _ hpos
      · intro hx
        refine ⟨(x + L - (s₁ + 1) % L) % L, Nat.mod_lt _ hpos, ?_⟩
        dsimp only [g]
        have hlt : (s₁ + 1) % L < L := Nat.mod_lt (s₁ + 1) hpos
        rw [show s₁ + (x + L - (s₁ + 1) % L) % L + 1 = (s₁ + 1) + (x + L - (s₁ + 1) % L) % L by omega,
            Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod,
            show (s₁ + 1) % L + (x + L - (s₁ + 1) % L) = x + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  let swPred : ℕ → Bool := fun s =>
    if hs : s < L then decide (side (Γ[s]'hs) ≠ side (Γ[(s + L - 1) % L]'(Nat.mod_lt _ hpos))) else false
  let vOf : ℕ → ℕ := fun s => if hs : s < L then (lab (Γ[s]'hs)).getD 0 else 0
  have hstep1 : xorParity P (switchVerts Γ side lab) =
      xorParity (fun s => if swPred s then P (vOf s) else false) (List.range L) := by
    simp only [switchVerts, hpos, ↓reduceDIte, xorParity_map]
    have haux : ∀ (xs : List ℕ),
        xorParity (fun s => P (vOf s)) (xs.filter swPred) =
        xorParity (fun s => if swPred s then P (vOf s) else false) xs := by
      intro xs; induction xs with
      | nil => simp [xorParity_nil]
      | cons a tl ih =>
        simp only [List.filter_cons]
        cases hpa : swPred a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [xorParity_cons, hpa]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]; exact ih
        · simp only [↓reduceIte]
          rw [xorParity_cons, xorParity_cons, hpa]; simp only [↓reduceIte]; rw [ih]
    exact haux (List.range L)
  rw [hstep1, ← xorParity_perm _ hg_perm, xorParity_map]
  have hprev : ∀ d : ℕ, (g d + L - 1) % L = (s₁ + d) % L := fun d => by
    dsimp only [g]
    have hlt : (s₁ + d + 1) % L < L := Nat.mod_lt _ hpos
    rw [show (s₁ + d + 1) % L + L - 1 = (s₁ + d + 1) % L + (L - 1) by omega,
        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show s₁ + d + 1 + (L - 1) = (s₁ + d) + L by omega, Nat.add_mod_right]
  have hsplit : List.range L = List.range dist ++ (List.range (L - dist)).map (dist + ·) := by
    have h := List.range_add (n := dist) (m := L - dist); rwa [show dist + (L - dist) = L by omega] at h
  rw [hsplit, xorParity_append, xorParity_map]
  have htail_false : xorParity (fun x =>
      if swPred (g (dist + x)) then P (vOf (g (dist + x))) else false) (List.range (L - dist)) = false := by
    apply xorParity_false; intro x hx; rw [List.mem_range] at hx
    have hgd_lt : g (dist + x) < L := Nat.mod_lt _ hpos
    have hpr := hprev (dist + x)
    cases hsw : swPred (g (dist + x)) with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      simp only [swPred, hgd_lt, ↓reduceDIte, decide_eq_true_eq] at hsw
      have hne' : side (Γ[(s₁ + (dist + x) + 1) % L]'(Nat.mod_lt _ hpos)) ≠
          side (Γ[(s₁ + (dist + x)) % L]'(Nat.mod_lt _ hpos)) := by
        have heq : Γ[(g (dist + x) + L - 1) % L]'(Nat.mod_lt _ hpos) =
            Γ[(s₁ + (dist + x)) % L]'(Nat.mod_lt _ hpos) := by congr 1
        rwa [heq] at hsw
      simpa only [vOf, hgd_lt, ↓reduceDIte, g] using
        h_out (dist + x) (show (s₂ + Γ.length - s₁) % Γ.length ≤ dist + x by dsimp only [dist, L]; omega)
          (show dist + x < Γ.length by dsimp only [L] at hx ⊢; omega) hne'
  rw [htail_false, Bool.xor_false]
  have hhead : xorParity (fun d => if swPred (g d) then P (vOf (g d)) else false) (List.range dist) =
      xorParity (fun d => xor (f d) (f (d + 1))) (List.range dist) := by
    apply xorParity_congr; intro d hd; rw [List.mem_range] at hd
    have hgd_lt : g d < L := Nat.mod_lt _ hpos
    have hpr := hprev d
    have hsw_iff : swPred (g d) = xor (f d) (f (d + 1)) := by
      simp only [swPred, hgd_lt, ↓reduceDIte, f, g]
      have heq1 : Γ[(s₁ + d + 1) % L]'(Nat.mod_lt _ hpos) = Γ[(s₁ + (d + 1)) % L]'(Nat.mod_lt _ hpos) := rfl
      have heq2 : Γ[((s₁ + d + 1) % L + L - 1) % L]'(Nat.mod_lt _ hpos) = Γ[(s₁ + d) % L]'(Nat.mod_lt _ hpos) := by
        congr 1
      rw [heq1, heq2]
      cases side (Γ[(s₁ + d) % L]'(Nat.mod_lt _ hpos)) <;>
        cases side (Γ[(s₁ + (d + 1)) % L]'(Nat.mod_lt _ hpos)) <;> rfl
    rw [hsw_iff]
    cases hxor : xor (f d) (f (d + 1))
    · rfl
    · simp only [↓reduceIte]
      have hne' : side (Γ[(s₁ + d + 1) % L]'(Nat.mod_lt _ hpos)) ≠
          side (Γ[(s₁ + d) % L]'(Nat.mod_lt _ hpos)) := by
        intro heq
        have heq1 : f (d + 1) = f d := heq
        rw [heq1, Bool.xor_self] at hxor; exact Bool.noConfusion hxor
      simpa only [vOf, hgd_lt, ↓reduceDIte, g] using h_in d hd hne'
  rw [hhead]
  have htel := xorParity_bool_transitions f 0 dist (Nat.zero_le dist)
  simp only [Nat.sub_zero, Nat.zero_add] at htel
  rw [htel]
  have hf0 : f 0 = side (Γ[s₁]'hs₁) := by
    dsimp only [f]; congr 1
    exact show Γ[(s₁ + 0) % L]'(Nat.mod_lt _ hpos) = Γ[s₁]'hs₁ by
      congr 1; dsimp only [L]; rw [Nat.add_zero, Nat.mod_eq_of_lt hs₁]
  have hfd : f dist = side (Γ[s₂]'hs₂) := by
    dsimp only [f, dist]; congr 1
    have hmod : (s₁ + (s₂ + L - s₁) % L) % L = s₂ := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show s₁ + (s₂ + L - s₁) = s₂ + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs₂]
    exact show Γ[(s₁ + (s₂ + L - s₁) % L) % L]'(Nat.mod_lt _ hpos) = Γ[s₂]'hs₂ by congr 1
  rw [hf0, hfd]

/-- **Upgraded cyclic run decomposition:** extends `splitCyclicRuns` with monotonicity of intervals
and `List.Perm` equating both endpoint label lists (`epsT.map vOf'` and `epsF.map vOf'`) to
`switchVerts Γ side lab`, plus `SW.length % 2 = 0`. -/
theorem splitCyclicRuns_switchVerts_perm {α : Type*} (Γ : List α)
    (side : α → Bool) (lab : α → Option ℕ)
    (hT : ∃ c ∈ Γ, side c = true) (hF : ∃ c ∈ Γ, side c = false) :
    ∃ (rot : ℕ) (_hrot : rot < Γ.length) (pairs : List ((ℕ × ℕ) × (ℕ × ℕ))) (hpos_p : 0 < pairs.length),
      let Γ' := Γ.rotate rot
      let vOf' : ℕ → ℕ := fun q => if hq : q < Γ'.length then (lab (Γ'[q]'hq)).getD 0 else 0
      let epsT := pairs.flatMap fun p => [p.1.1, p.1.2 % Γ.length]
      let epsF := pairs.flatMap fun p => [p.2.1, p.2.2 % Γ.length]
      (pairs[0]'hpos_p).1.1 = 0 ∧
      (pairs[pairs.length - 1]'(by omega)).2.2 = Γ.length ∧
      (∀ i : Fin pairs.length,
        pairs[i].1.1 < pairs[i].1.2 ∧
        pairs[i].1.2 = pairs[i].2.1 ∧
        pairs[i].2.1 < pairs[i].2.2 ∧
        pairs[i].2.2 ≤ Γ.length ∧
        (∀ q (hq : q < Γ'.length), pairs[i].1.1 ≤ q → q < pairs[i].1.2 → side (Γ'[q]'hq) = true) ∧
        (∀ q (hq : q < Γ'.length), pairs[i].2.1 ≤ q → q < pairs[i].2.2 → side (Γ'[q]'hq) = false)) ∧
      (∀ i : Fin pairs.length, ∀ hi : i.1 + 1 < pairs.length,
        pairs[i].2.2 = (pairs[i.1 + 1]'hi).1.1) ∧
      (∀ i j : Fin pairs.length, i.1 < j.1 → pairs[i].2.2 ≤ pairs[j].1.1) ∧
      (epsT.map vOf').Perm (switchVerts Γ side lab) ∧
      (epsF.map vOf').Perm (switchVerts Γ side lab) ∧
      (switchVerts Γ side lab).length % 2 = 0 := by
  classical
  obtain ⟨rot, hrot, pairs, hp_pos, hp_hd, hp_last, hp_props, hp_link, hperm_idx⟩ :=
    splitCyclicRuns Γ side hT hF
  have hpos : 0 < Γ.length := by obtain ⟨c, hc, _⟩ := hT; exact List.length_pos_of_mem hc
  let Γ' := Γ.rotate rot
  have hΓ'_len : Γ'.length = Γ.length := List.length_rotate Γ rot
  let vOf' : ℕ → ℕ := fun q => if hq : q < Γ'.length then (lab (Γ'[q]'hq)).getD 0 else 0
  let epsT : List ℕ := pairs.flatMap fun p => [p.1.1, p.1.2 % Γ.length]
  let epsF : List ℕ := pairs.flatMap fun p => [p.2.1, p.2.2 % Γ.length]
  have hp_mono : ∀ i j : Fin pairs.length, i.1 < j.1 → pairs[i].2.2 ≤ pairs[j].1.1 := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i.1 + 1 ≤ j.1 by omega)
    have hwalk : ∀ k (hk : i.1 + 1 + k < pairs.length), pairs[i].2.2 ≤ (pairs[i.1 + 1 + k]'hk).1.1 := by
      intro k; induction k with
      | zero => intro hk; have := hp_link i (by omega); simp only [Nat.add_zero]; omega
      | succ k ihk =>
        intro hk
        have h1' := ihk (by omega)
        have hp' := hp_props ⟨i.1 + 1 + k, by omega⟩
        have hlk := hp_link ⟨i.1 + 1 + k, by omega⟩ (by omega)
        simp only [Fin.getElem_fin] at hp' hlk
        have : (pairs[i.1 + 1 + (k + 1)]'hk).1.1 = (pairs[i.1 + 1 + k + 1]'(by omega)).1.1 := by congr 2
        omega
    have hres := hwalk d (by omega)
    have heq : (pairs[i.1 + 1 + d]'(by omega)).1.1 = pairs[j].1.1 :=
      congrArg (fun p => p.1.1) (show pairs[i.1 + 1 + d]'(by omega) = pairs[j] by simp only [Fin.getElem_fin]; congr 1; exact hd.symm)
    exact heq ▸ hres
  have hcover_pairs : ∀ s < Γ.length, ∃ i : Fin pairs.length, pairs[i].1.1 ≤ s ∧ s < pairs[i].2.2 := by
    intro s hs
    let S_p : Finset (Fin pairs.length) := Finset.univ.filter fun i => s < pairs[i].2.2
    have hS_ne : S_p.Nonempty := ⟨⟨pairs.length - 1, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp only [Fin.getElem_fin, hp_last]; exact hs⟩⟩
    let i0 := S_p.min' hS_ne
    refine ⟨i0, ?_, (Finset.mem_filter.mp (Finset.min'_mem S_p hS_ne)).2⟩
    rcases Nat.eq_zero_or_pos i0.1 with hio | hpos0
    · have : pairs[i0].1.1 = 0 := by simp only [Fin.getElem_fin, hio]; exact hp_hd
      omega
    · have hj_lt : i0.1 - 1 < pairs.length := by have := i0.2; omega
      have hnot : ¬ (s < pairs[(⟨i0.1 - 1, hj_lt⟩ : Fin pairs.length)].2.2) := fun hlt => by
        have hle := Finset.min'_le S_p ⟨i0.1 - 1, hj_lt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        change i0.1 ≤ i0.1 - 1 at hle; omega
      have hlk := hp_link ⟨i0.1 - 1, hj_lt⟩ (show (⟨i0.1 - 1, hj_lt⟩ : Fin pairs.length).1 + 1 < pairs.length by dsimp only; have := i0.2; omega)
      simp only [Fin.getElem_fin] at hlk hnot
      have heq : pairs[i0].1.1 = (pairs[i0.1 - 1 + 1]'(by have := i0.2; omega)).1.1 :=
        congrArg (fun p => p.1.1) (show pairs[i0] = pairs[i0.1 - 1 + 1]'(by have := i0.2; omega) by simp only [Fin.getElem_fin]; congr 1; omega)
      omega
  have hepsT_sub : ∀ s ∈ epsT, ∃ hlt : s < Γ.length,
      side (Γ'[s]'(hΓ'_len.symm ▸ hlt)) ≠
      side (Γ'[(s + Γ.length - 1) % Γ.length]'(by rw [hΓ'_len]; exact Nat.mod_lt _ hpos)) := by
    intro s hs
    obtain ⟨p, hp, hsp⟩ := List.mem_flatMap.mp hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨h1, h2, h3, h4, hT_i, hF_i⟩ := hp_props ⟨i, hi⟩
    simp only [Fin.getElem_fin] at h1 h2 h3 h4 hT_i hF_i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsp
    rcases hsp with rfl | rfl
    · have hlt : pairs[i].1.1 < Γ.length := by omega
      refine ⟨hlt, ?_⟩
      have hnow : side (Γ'[pairs[i].1.1]'(hΓ'_len.symm ▸ hlt)) = true := hT_i _ _ le_rfl h1
      have hprev : side (Γ'[(pairs[i].1.1 + Γ.length - 1) % Γ.length]'(by rw [hΓ'_len]; exact Nat.mod_lt _ hpos)) = false := by
        cases i with
        | zero =>
          have hmod : (pairs[0].1.1 + Γ.length - 1) % Γ.length = Γ.length - 1 := by
            rw [hp_hd, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          have heq : Γ'[(pairs[0].1.1 + Γ.length - 1) % Γ.length]'(by rw [hΓ'_len]; exact Nat.mod_lt _ hpos) =
              Γ'[Γ.length - 1]'(by rw [hΓ'_len]; omega) := by congr 1
          rw [heq]; obtain ⟨_, _, h3', _, _, hF_l⟩ := hp_props ⟨pairs.length - 1, by omega⟩
          simp only [Fin.getElem_fin] at h3' hF_l; exact hF_l (Γ.length - 1) (by rw [List.length_rotate]; omega) (by omega) (by omega)
        | succ j =>
          have hlk := hp_link ⟨j, by omega⟩ hi
          obtain ⟨_, _, h3', h4', _, hF_j⟩ := hp_props ⟨j, by omega⟩
          simp only [Fin.getElem_fin] at hlk h3' h4' hF_j
          have hmod : (pairs[j + 1].1.1 + Γ.length - 1) % Γ.length = pairs[j].2.2 - 1 := by
            rw [← hlk, show pairs[j].2.2 + Γ.length - 1 = Γ.length + (pairs[j].2.2 - 1) by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have heq : Γ'[(pairs[j + 1].1.1 + Γ.length - 1) % Γ.length]'(by rw [hΓ'_len]; exact Nat.mod_lt _ hpos) =
              Γ'[pairs[j].2.2 - 1]'(by rw [hΓ'_len]; omega) := by congr 1
          rw [heq]; exact hF_j (pairs[j].2.2 - 1) (by rw [List.length_rotate]; omega) (by omega) (by omega)
      rw [hnow, hprev]; exact Bool.noConfusion
    · have hlt : pairs[i].1.2 < Γ.length := by omega
      have hmod_self : pairs[i].1.2 % Γ.length = pairs[i].1.2 := Nat.mod_eq_of_lt hlt
      refine ⟨Nat.mod_lt _ hpos, ?_⟩
      have hnow : side (Γ'[pairs[i].1.2 % Γ.length]'(by rw [hΓ'_len]; exact Nat.mod_lt _ hpos)) = false := by
        have heq : Γ'[pairs[i].1.2 % Γ.length]'(by rw [hΓ'_len]; exact Nat.mod_lt _ hpos) =
            Γ'[pairs[i].1.2]'(hΓ'_len.symm ▸ hlt) := by congr 1
        rw [heq]; exact hF_i _ _ (by omega) (by omega)
      have hprev : side (Γ'[(pairs[i].1.2 % Γ.length + Γ.length - 1) % Γ.length]'(by rw [hΓ'_len]; exact Nat.mod_lt _ hpos)) = true := by
        have hmod : (pairs[i].1.2 % Γ.length + Γ.length - 1) % Γ.length = pairs[i].1.2 - 1 := by
          rw [hmod_self, show pairs[i].1.2 + Γ.length - 1 = Γ.length + (pairs[i].1.2 - 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have heq : Γ'[(pairs[i].1.2 % Γ.length + Γ.length - 1) % Γ.length]'(by rw [hΓ'_len]; exact Nat.mod_lt _ hpos) =
            Γ'[pairs[i].1.2 - 1]'(by rw [hΓ'_len]; omega) := by congr 1
        rw [heq]; exact hT_i (pairs[i].1.2 - 1) (by rw [List.length_rotate]; omega) (by omega) (by omega)
      rw [hnow, hprev]; exact Bool.noConfusion
  have hflat_len : ∀ (M : List ((ℕ × ℕ) × (ℕ × ℕ))),
      (M.flatMap fun p => [p.1.1, p.1.2 % Γ.length]).length = 2 * M.length := by
    intro M; induction M with
    | nil => rfl
    | cons _ _ ih => simp [List.flatMap_cons, ih]; omega
  have hflat_get : ∀ (M : List ((ℕ × ℕ) × (ℕ × ℕ))),
      (∀ p ∈ M, p.1.2 < Γ.length) →
      ∀ k (hk : k < (M.flatMap fun p => [p.1.1, p.1.2 % Γ.length]).length),
        (M.flatMap fun p => [p.1.1, p.1.2 % Γ.length])[k]'hk =
          if k % 2 = 0 then (M[k / 2]'(by have := hflat_len M; omega)).1.1
          else (M[k / 2]'(by have := hflat_len M; omega)).1.2 := by
    intro M; induction M with
    | nil => intro _ _ hk; simp at hk
    | cons a tl ihm =>
      intro hlt k hk
      rcases k with _ | _ | k'
      · simp [List.flatMap_cons]
      · simp [List.flatMap_cons, Nat.mod_eq_of_lt (hlt a List.mem_cons_self)]
      · have hk' : k' < (tl.flatMap fun p => [p.1.1, p.1.2 % Γ.length]).length := by
          have h1 := hflat_len (a :: tl); have h2 := hflat_len tl; simp only [List.length_cons] at h1; omega
        have h1' : ((a :: tl).flatMap fun p => [p.1.1, p.1.2 % Γ.length])[k' + 2]'hk =
            (tl.flatMap fun p => [p.1.1, p.1.2 % Γ.length])[k']'hk' := by
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
        rw [h1', ihm (fun p hp => hlt p (List.mem_cons_of_mem _ hp)) k' hk']
        have hdiv : (k' + 2) / 2 = k' / 2 + 1 := by omega
        have hmod : (k' + 2) % 2 = k' % 2 := by omega
        simp only [hdiv, hmod, List.getElem_cons_succ]
  have hepsT_nd : epsT.Nodup := by
    have hget_ep := hflat_get pairs (fun p hp => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have := hp_props ⟨i, hi⟩; simp only [Fin.getElem_fin] at this; omega)
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    change epsT[a]'ha = epsT[b]'hb at heq
    rw [hget_ep a ha, hget_ep b hb] at heq
    have hlen_ep : epsT.length = 2 * pairs.length := hflat_len pairs
    have ha2 : a / 2 < pairs.length := by omega
    have hb2 : b / 2 < pairs.length := by omega
    have hp_a := hp_props ⟨a / 2, ha2⟩; have hp_b := hp_props ⟨b / 2, hb2⟩
    simp only [Fin.getElem_fin] at hp_a hp_b
    by_cases heq_div : a / 2 = b / 2
    · have h1 : pairs[a / 2] = pairs[b / 2] := by congr 1
      split_ifs at heq with ham hbm hbm
      · exact Fin.ext (show a = b by omega)
      · rw [h1] at heq; have := hp_b.1; omega
      · rw [h1] at heq; have := hp_b.1; omega
      · exact Fin.ext (show a = b by omega)
    · rcases lt_or_gt_of_ne heq_div with hlt | hgt
      · have hm := hp_mono ⟨a / 2, ha2⟩ ⟨b / 2, hb2⟩ hlt; simp only [Fin.getElem_fin] at hm; split_ifs at heq <;> omega
      · have hm := hp_mono ⟨b / 2, hb2⟩ ⟨a / 2, ha2⟩ hgt; simp only [Fin.getElem_fin] at hm; split_ifs at heq <;> omega
  have hepsT_iff : ∀ s, s ∈ epsT ↔ ∃ hs : s < Γ.length,
      side (Γ'[s]'(hΓ'_len.symm ▸ hs)) ≠ side (Γ'[(s + Γ.length - 1) % Γ.length]'(by rw [hΓ'_len]; exact Nat.mod_lt _ hpos)) := by
    intro s; constructor
    · intro hs; obtain ⟨hlt, hne⟩ := hepsT_sub s hs; exact ⟨hlt, hne⟩
    · rintro ⟨hs, hne⟩
      obtain ⟨i, hi1, hi2⟩ := hcover_pairs s hs
      obtain ⟨h1, h2, h3, h4, hT_i, hF_i⟩ := hp_props i
      by_cases hse : s = pairs[i].1.1
      · rw [hse]; exact List.mem_flatMap.mpr ⟨pairs[i], List.getElem_mem i.2, by simp⟩
      · by_cases hse2 : s = pairs[i].1.2
        · rw [hse2, ← Nat.mod_eq_of_lt (show pairs[i].1.2 < Γ.length by omega)]
          exact List.mem_flatMap.mpr ⟨pairs[i], List.getElem_mem i.2, by simp⟩
        · exfalso
          have hprev_mod : (s + Γ.length - 1) % Γ.length = s - 1 := by
            rw [show s + Γ.length - 1 = Γ.length + (s - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have heq_p : Γ'[(s + Γ.length - 1) % Γ.length]'(by rw [hΓ'_len]; exact Nat.mod_lt _ hpos) =
              Γ'[s - 1]'(by rw [hΓ'_len]; omega) := by congr 1
          rw [heq_p] at hne
          by_cases hlt_b : s < pairs[i].1.2
          · rw [hT_i s _ hi1 hlt_b, hT_i (s - 1) (by rw [List.length_rotate]; omega) (by omega) (by omega)] at hne; exact hne rfl
          · rw [hF_i s _ (by omega) hi2, hF_i (s - 1) (by rw [List.length_rotate]; omega) (by omega) (by omega)] at hne; exact hne rfl
  have hSW_perm_T : (epsT.map vOf').Perm (switchVerts Γ side lab) := by
    let swIdx' : List ℕ := (List.range Γ.length).filter fun s =>
      if hs : s < Γ.length then
        decide (side (Γ'[s]'(hΓ'_len.symm ▸ hs)) ≠ side (Γ'[(s + Γ.length - 1) % Γ.length]'(by rw [hΓ'_len]; exact Nat.mod_lt _ hpos)))
      else false
    have hperm_ep : epsT.Perm swIdx' := by
      refine (List.perm_ext_iff_of_nodup hepsT_nd (List.nodup_range.filter _)).mpr fun s => ?_
      rw [hepsT_iff s]; simp only [List.mem_filter, List.mem_range]
      constructor
      · rintro ⟨hs, hne⟩; exact ⟨hs, by simp [hs, hne]⟩
      · rintro ⟨hs, h⟩; simp only [hs, ↓reduceDIte, decide_eq_true_eq] at h; exact ⟨hs, h⟩
    let swIdx : List ℕ := (List.range Γ.length).filter fun s =>
      if hs : s < Γ.length then
        decide (side (Γ[s]'hs) ≠ side (Γ[(s + Γ.length - 1) % Γ.length]'(Nat.mod_lt _ hpos)))
      else false
    have hperm_rot : (swIdx'.map fun s => (s + rot) % Γ.length).Perm swIdx := by
      refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_range.filter _)).mpr ?_
      · rw [List.nodup_map_iff_inj_on (List.nodup_range.filter _)]
        intro a ha b hb hab
        exact rot_mod_cancel hrot (List.mem_range.mp (List.mem_filter.mp ha).1)
          (List.mem_range.mp (List.mem_filter.mp hb).1) hab
      · intro t; simp only [List.mem_map, swIdx', List.mem_filter, List.mem_range]
        constructor
        · rintro ⟨s, ⟨hs, hsw⟩, rfl⟩
          have hlt := Nat.mod_lt (s + rot) hpos
          refine ⟨hlt, ?_⟩
          simp only [hs, ↓reduceDIte, decide_eq_true_eq, Γ', List.getElem_rotate] at hsw
          simp only [hlt, ↓reduceDIte, decide_eq_true_eq]
          have hmod_p : ((s + Γ.length - 1) % Γ.length + rot) % Γ.length =
              ((s + rot) % Γ.length + Γ.length - 1) % Γ.length := by
            have hlt1 := Nat.mod_lt (s + rot) hpos
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show (s + rot) % Γ.length + Γ.length - 1 = (s + rot) % Γ.length + (Γ.length - 1) by omega,
                Nat.add_mod ((s + rot) % Γ.length) (Γ.length - 1), Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
          have heq_p : Γ[((s + Γ.length - 1) % Γ.length + rot) % Γ.length]'(Nat.mod_lt _ hpos) =
              Γ[((s + rot) % Γ.length + Γ.length - 1) % Γ.length]'(Nat.mod_lt _ hpos) := by congr 1
          rwa [heq_p] at hsw
        · rintro ⟨ht, hsw⟩
          let s := (t + Γ.length - rot) % Γ.length
          have hs : s < Γ.length := Nat.mod_lt _ hpos
          have hsr : (s + rot) % Γ.length = t := by
            dsimp only [s]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show t + Γ.length - rot + rot = t + Γ.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
          refine ⟨s, ⟨hs, ?_⟩, hsr⟩
          simp only [hs, ↓reduceDIte, decide_eq_true_eq, Γ', List.getElem_rotate, hsr]
          simp only [ht, ↓reduceDIte, decide_eq_true_eq] at hsw
          have hmod_p : ((s + Γ.length - 1) % Γ.length + rot) % Γ.length = (t + Γ.length - 1) % Γ.length := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show s + Γ.length - 1 + rot = (s + rot) + (Γ.length - 1) by omega,
                Nat.add_mod (s + rot) (Γ.length - 1), hsr, Nat.mod_eq_of_lt (by omega : Γ.length - 1 < Γ.length)]
            congr 1; omega
          have heq_p : Γ[((s + Γ.length - 1) % Γ.length + rot) % Γ.length]'(Nat.mod_lt _ hpos) =
              Γ[(t + Γ.length - 1) % Γ.length]'(Nat.mod_lt _ hpos) := by congr 1
          rw [heq_p]; exact hsw
    have hSW_eq : switchVerts Γ side lab = swIdx.map fun s => if hs : s < Γ.length then (lab (Γ[s]'hs)).getD 0 else 0 := by
      simp only [switchVerts, hpos, ↓reduceDIte, swIdx]
    rw [hSW_eq]
    have hmap_eq : swIdx'.map vOf' =
        (swIdx'.map fun s => (s + rot) % Γ.length).map fun s =>
          if hs : s < Γ.length then (lab (Γ[s]'hs)).getD 0 else 0 := by
      rw [List.map_map]; apply List.map_congr_left
      intro s hs
      have hslt : s < Γ.length := List.mem_range.mp (List.mem_filter.mp hs).1
      have hlt' : s < Γ'.length := hΓ'_len.symm ▸ hslt
      have hmod_lt : (s + rot) % Γ.length < Γ.length := Nat.mod_lt _ hpos
      simp only [Function.comp_apply, vOf', hlt', hmod_lt, ↓reduceDIte, Γ', List.getElem_rotate]
    exact (hperm_ep.map vOf').trans (hmap_eq ▸ hperm_rot.map _)
  have hSW_perm_F : (epsF.map vOf').Perm (switchVerts Γ side lab) := (hperm_idx.symm.map vOf').trans hSW_perm_T
  have hSW_even : (switchVerts Γ side lab).length % 2 = 0 := by
    rw [← hSW_perm_T.length_eq, List.length_map, hflat_len pairs]; omega
  exact ⟨rot, hrot, pairs, hp_pos, hp_hd, hp_last, hp_props, hp_link, hp_mono, hSW_perm_T, hSW_perm_F, hSW_even⟩

end

end MinorDecomp

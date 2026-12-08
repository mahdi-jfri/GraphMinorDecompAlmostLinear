module

public import MinorDecomp.Nest.StripRect
public import MinorDecomp.Nest.CropFamily
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Constants, Nested Face Cycles in the Original Graph, and Trimmed Gap Radial Paths for Lemma 10.7
(`lem:band-step`)

This file builds the layer stack in the original graph of **Lemma 10.7**
(`\label{lem:band-step}`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

1. **Computable constants (`bandStepD`, `wallBandStepD`):**
   `D(p) = max(p, L(p) + 8 * a(p) + 8)` and its unconditional `Wall.lemma106A` / `Wall.lemma106L`
   instantiation, satisfying `8 * a(p) ≤ D(p)` and `g + 3n + 3 ≤ c + D(p) * n` for `g = c + L(p) + 1`
   and `n ≥ 10`.
2. **Cycle-arc extraction and cyclic path gluing (`cycleArcPath`, `rotArcFwd`, `rotArcWrap`,
   `gluePathsToCycle`):**
   extracts simple arcs between two positions of a rotated oriented cycle and glues any cyclic
   sequence of `k ≥ 2` simple paths into a simple `Cycle`.
3. **Trimmed gap radial paths (`trimGapRadialAtCrop`):** for any orthogonal gap radial path, trims
   it at its first `rc.Ω_g`-contact so the outer portion lies in `O(C_g)` and preserves all original
   contacts on every cycle `r > g`.
4. **Nested face cycles in the original graph (`buildCrosscapFaceCycles`,
   `buildHandleFaceCycles`):**
   builds the `3n + 2` pairwise vertex-disjoint simple cycles `D_0, …, D_{3n+1}` on cycles
   `C_{g+1}, …, C_{g+3n+2}` for `AA^R` (two stacks `D1, D2`), `AA` (one stack `D`), and
   `ABA^R B^R` (one stack `D`), proving `I(C_{g+2+i})` enclosure, middle-path avoidance, edge
   containment in `O(C_g) ∪ E_rect`, and exact gap-radial orthogonality.
-/

namespace MinorDecomp

/-! ## 1. Computable constants for Lemma 10.7 (`bandStepD`, `wallBandStepD`) -/

@[expose] public section

/-- Parameter `D(p) = max(p, L(p) + 8 * a(p) + 8)` of Lemma 10.7 (`lem:band-step`). -/
def bandStepD (a L : ℕ → ℕ) (p : ℕ) : ℕ :=
  max p (L p + 8 * a p + 8)

/-- Unconditional parameter `D(p)` of Lemma 10.7 instantiated with `Wall.lemma106A` and
`Wall.lemma106L`. -/
def wallBandStepD (p : ℕ) : ℕ :=
  bandStepD Wall.lemma106A Wall.lemma106L p

end

public section

theorem bandStepD_computable {a L : ℕ → ℕ} (ha : Computable a) (hL : Computable L) :
    Computable (bandStepD a L) := by
  unfold bandStepD
  have h1 : Computable (fun p => L p + 8 * a p + 8) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp hL (Primrec.nat_mul.to_comp.comp (Computable.const 8) ha))
      (Computable.const 8)
  have hmax : Computable (fun q : ℕ × ℕ => max q.1 q.2) := by
    have hsub : Computable (fun q : ℕ × ℕ => q.2 - q.1) :=
      Primrec.nat_sub.to_comp.comp Computable.snd Computable.fst
    have heq : (fun q : ℕ × ℕ => max q.1 q.2) = (fun q : ℕ × ℕ => q.1 + (q.2 - q.1)) := by
      funext q; omega
    rw [heq]
    exact Primrec.nat_add.to_comp.comp Computable.fst hsub
  exact hmax.comp (Computable.id.pair h1)

theorem wallBandStepD_computable : Computable wallBandStepD := by
  unfold wallBandStepD
  apply bandStepD_computable
  · have hcube : Computable (fun p : ℕ => p * (p * p)) :=
      Primrec.nat_mul.to_comp.comp Computable.id
        (Primrec.nat_mul.to_comp.comp Computable.id Computable.id)
    have hB : Computable Wall.lemma106B := by
      have heq : Wall.lemma106B = fun p => 8 * (p * (p * p)) := by
        funext p; unfold Wall.lemma106B; ring
      rw [heq]
      exact Primrec.nat_mul.to_comp.comp (Computable.const 8) hcube
    have hA : Wall.lemma106A = fun p => 97 * (p * (p * p)) * (2 * (2 * Wall.lemma106B p) + 42) + 1 := by
      funext p; unfold Wall.lemma106A; ring
    rw [hA]
    have hleft : Computable (fun p => 97 * (p * (p * p))) :=
      Primrec.nat_mul.to_comp.comp (Computable.const 97) hcube
    have hright : Computable (fun p => 2 * (2 * Wall.lemma106B p) + 42) :=
      Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2)
          (Primrec.nat_mul.to_comp.comp (Computable.const 2) hB))
        (Computable.const 42)
    exact Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp hleft hright) (Computable.const 1)
  · unfold Wall.lemma106L
    exact Primrec.nat_add.to_comp.comp Computable.id (Computable.const 19)

theorem bandStepD_ge_8a (a L : ℕ → ℕ) (p : ℕ) : 8 * a p ≤ bandStepD a L p := by
  unfold bandStepD; have := le_max_right p (L p + 8 * a p + 8); omega

theorem bandStepD_ring_budget {a L : ℕ → ℕ} {p c n : ℕ} (ha : 1 ≤ a p) (hn : 10 ≤ n) :
    (c + L p + 1) + 3 * n + 3 ≤ c + bandStepD a L p * n := by
  have hD : L p + 16 ≤ bandStepD a L p := by
    unfold bandStepD; have := le_max_right p (L p + 8 * a p + 8); omega
  have hmul : (L p + 16) * n ≤ bandStepD a L p * n := Nat.mul_le_mul_right n hD
  have hLp : L p ≤ L p * n := Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.add_mul] at hmul
  omega

theorem wall_lemma106A_pos (p : ℕ) : 1 ≤ Wall.lemma106A p := by
  unfold Wall.lemma106A; omega

end

/-! ## 2. Cycle-arc extraction and cyclic path gluing -/

@[expose] public section

/-- Extract the forward simple path along a cycle `C` from index `p` to index `q`
(`p, q < C.verts.length`, `p ≠ q`), taking `steps = (q + C.verts.length - p) % C.verts.length`
consecutive edges of `C`. -/
def cycleArcPath (C : Cycle) (p q : ℕ) : Path :=
  let L := C.verts.length
  let steps := (q + L - p) % L
  { verts := (List.range (steps + 1)).map fun d => C.verts.getD ((p + d) % L) 0
    edges := (List.range steps).map fun d => C.edges.getD ((p + d) % L) 0 }

/-- Glue a cyclic list of simple paths `segs` (where each `P.last = P_next.first`) into a `Cycle`. -/
def gluePathsToCycle (segs : List Path) : Cycle where
  verts := segs.flatMap fun P => P.verts.dropLast
  edges := segs.flatMap fun P => P.edges

end

public section

theorem path_edges_nodup {G : Graph} {V E : Set ℕ} {P : Path} (hP : P.IsPathIn G V E) :
    P.edges.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  by_contra hne
  have hne_val : i ≠ j := fun h => hne (Fin.ext h)
  have hEL := hP.2.2.1
  obtain ⟨hlt_i, _, hJi⟩ := hP.2.2.2.2 ⟨i, hi⟩
  obtain ⟨hlt_j, _, hJj⟩ := hP.2.2.2.2 ⟨j, hj⟩
  simp only [Fin.getElem_fin] at hlt_i hlt_j hJi hJj
  have hedge_eq : G.edge ⟨P.edges[i]'hi, hlt_i⟩ = G.edge ⟨P.edges[j]'hj, hlt_j⟩ := by
    congr 1; exact Fin.ext heq
  rw [List.getD_eq_getElem _ _ (by omega : i < P.verts.length),
      List.getD_eq_getElem _ _ (by omega : i + 1 < P.verts.length)] at hJi
  rw [List.getD_eq_getElem _ _ (by omega : j < P.verts.length),
      List.getD_eq_getElem _ _ (by omega : j + 1 < P.verts.length)] at hJj
  rw [hedge_eq] at hJi
  rcases hJi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hJj with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact hne_val ((List.Nodup.getElem_inj_iff hP.2.1).mp (h1.symm.trans h3))
  · have ha : i = j + 1 := (List.Nodup.getElem_inj_iff hP.2.1).mp (h1.symm.trans h3)
    have hb : i + 1 = j := (List.Nodup.getElem_inj_iff hP.2.1).mp (h2.symm.trans h4)
    omega
  · have ha : i + 1 = j := (List.Nodup.getElem_inj_iff hP.2.1).mp (h1.symm.trans h3)
    have hb : i = j + 1 := (List.Nodup.getElem_inj_iff hP.2.1).mp (h2.symm.trans h4)
    omega
  · exact hne_val ((List.Nodup.getElem_inj_iff hP.2.1).mp (h2.symm.trans h4))

theorem cycleArcPath_props {G : Graph} {C : Cycle} (hC : C.IsCycleIn G)
    {p q : ℕ} (hp : p < C.verts.length) (hq : q < C.verts.length) (hpq : p ≠ q) :
    let L := C.verts.length
    let steps := (q + L - p) % L
    let P := cycleArcPath C p q
    0 < steps ∧ steps < L ∧
    P.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
    2 ≤ P.verts.length ∧
    P.first = C.verts[p]'hp ∧
    P.last = C.verts[q]'hq ∧
    (∀ v, v ∈ P.verts ↔ ∃ d ≤ steps, C.verts[(p + d) % L]'(Nat.mod_lt _ hC.1) = v) ∧
    (∀ e, e ∈ P.edges ↔ ∃ d < steps, C.edges[(p + d) % L]'(by rw [hC.2.1]; exact Nat.mod_lt _ hC.1) = e) := by
  intro L steps P
  have hL : 0 < L := hC.1
  have hElen : C.edges.length = L := hC.2.1
  have hsteps_lt : steps < L := Nat.mod_lt _ hL
  have hsteps_pos : 0 < steps := by
    by_contra h0
    have hz : (q + L - p) % L = 0 := by dsimp only [steps] at h0; omega
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · have : q + L - p = L + (q - p) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hz; omega
    · have : q + L - p < L := by omega
      rw [Nat.mod_eq_of_lt this] at hz; omega
  have hlast_mod : (p + steps) % L = q := by
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · have hs : steps = q - p := by
        dsimp only [steps]
        rw [show q + L - p = L + (q - p) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hs, show p + (q - p) = q by omega, Nat.mod_eq_of_lt hq]
    · have hs : steps = q + L - p := by dsimp only [steps]; exact Nat.mod_eq_of_lt (by omega)
      rw [hs, show p + (q + L - p) = q + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
  have hV_len : P.verts.length = steps + 1 := by simp [P, cycleArcPath, steps, L]
  have hE_len : P.edges.length = steps := by simp [P, cycleArcPath, steps, L]
  have hV_get : ∀ d (hd : d < steps + 1),
      P.verts[d]'(hV_len.symm ▸ hd) = C.verts[(p + d) % L]'(Nat.mod_lt _ hL) := fun d hd => by
    simp only [P, cycleArcPath, List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem C.verts 0 (Nat.mod_lt _ hL)
  have hE_get : ∀ d (hd : d < steps),
      P.edges[d]'(hE_len.symm ▸ hd) = C.edges[(p + d) % L]'(hElen.symm ▸ Nat.mod_lt _ hL) := fun d hd => by
    simp only [P, cycleArcPath, List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem C.edges 0 (hElen.symm ▸ Nat.mod_lt _ hL)
  have hV_nd : P.verts.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    have ha' : a < steps + 1 := hV_len ▸ ha
    have hb' : b < steps + 1 := hV_len ▸ hb
    change P.verts[a]'ha = P.verts[b]'hb at heq
    rw [hV_get a ha', hV_get b hb'] at heq
    have hmod := (List.Nodup.getElem_inj_iff hC.2.2.1).mp heq
    -- `a, b ≤ steps < L` and `(p + a) % L = (p + b) % L` implies `a = b`!
    have hcancel : ∀ x y, x < L → y < L → (p + x) % L = (p + y) % L → x = y := by
      intro x y hx hy h
      have h1 : ((p + x) % L + (L - p)) % L = x := by
        rw [Nat.mod_add_mod, show p + x + (L - p) = x + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      have h2 : ((p + y) % L + (L - p)) % L = y := by
        rw [Nat.mod_add_mod, show p + y + (L - p) = y + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
      rw [← h1, h, h2]
    exact Fin.ext (hcancel a b (by omega) (by omega) hmod)
  have hP_path : P.IsPathIn G {v | v < G.n} {e | e < G.m} := by
    refine ⟨by intro h; have := congrArg List.length h; rw [hV_len, List.length_nil] at this; omega, hV_nd, by omega, ?_, ?_⟩
    · intro v hv
      obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hv
      rw [hV_get d (hV_len ▸ hd)]
      exact hC.2.2.2.2.1 _ (List.getElem_mem _)
    · intro ⟨d, hd⟩
      have hd' : d < steps := hE_len ▸ hd
      have hget := hE_get d hd'
      obtain ⟨hlt, hJ⟩ := hC.2.2.2.2.2 ⟨(p + d) % L, hElen.symm ▸ Nat.mod_lt _ hL⟩
      simp only [Fin.getElem_fin] at hlt hJ ⊢
      refine ⟨hget ▸ hlt, hget ▸ hlt, ?_⟩
      have hfeq : (⟨P.edges[d]'hd, hget ▸ hlt⟩ : Fin G.m) = ⟨C.edges[(p + d) % L]'(hElen.symm ▸ Nat.mod_lt _ hL), hlt⟩ :=
        Fin.ext hget
      rw [hfeq, List.getD_eq_getElem _ _ (by omega : d < P.verts.length),
          List.getD_eq_getElem _ _ (by omega : d + 1 < P.verts.length),
          hV_get d (by omega), hV_get (d + 1) (by omega)]
      rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hL),
          List.getD_eq_getElem _ _ (Nat.mod_lt _ hL)] at hJ
      have hmod1 : ((p + d) % L + 1) % L = (p + (d + 1)) % L := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      have hg1 : C.verts[((p + d) % L + 1) % L]'(Nat.mod_lt _ hL) = C.verts[(p + (d + 1)) % L]'(Nat.mod_lt _ hL) := by
        congr 1
      exact hg1 ▸ hJ
  have hfirst : P.first = C.verts[p]'hp := by
    unfold Path.first
    rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < P.verts.length)]
    simp only [Option.getD_some, hV_get 0 (by omega), Nat.add_zero]
    congr 1; exact Nat.mod_eq_of_lt hp
  have hlast : P.last = C.verts[q]'hq := by
    unfold Path.last
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega : P.verts.length - 1 < P.verts.length)]
    simp only [Option.getD_some]
    have hidx : P.verts[P.verts.length - 1]'(by omega) = P.verts[steps]'(by omega) := by congr 1; omega
    rw [hidx, hV_get steps (by omega)]
    congr 1
  refine ⟨hsteps_pos, hsteps_lt, hP_path, by omega, hfirst, hlast, ?_, ?_⟩
  · intro v; constructor
    · intro hv; obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hv
      exact ⟨d, by omega, (hV_get d (by omega)).symm⟩
    · rintro ⟨d, hd, rfl⟩
      rw [← hV_get d (by omega)]; exact List.getElem_mem _
  · intro e; constructor
    · intro he; obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp he
      exact ⟨d, by omega, (hE_get d (by omega)).symm⟩
    · rintro ⟨d, hd, rfl⟩
      rw [← hE_get d hd]; exact List.getElem_mem _

/-- Helper: modular index arithmetic for a rotated cycle `ov.rotate rot` (`0 ≤ q₁ < q₂ < L`). -/
theorem rotArc_mod_fwd {L : ℕ} (hL : 0 < L) (rot : ℕ) {q₁ q₂ : ℕ} (h12 : q₁ < q₂) (h2 : q₂ < L) :
    let p := (rot + q₁) % L
    let q := (rot + q₂) % L
    p ≠ q ∧ (q + L - p) % L = q₂ - q₁ ∧
    (∀ d ≤ q₂ - q₁, (p + d) % L = (rot + (q₁ + d)) % L) := by
  intro p q
  have hp_lt : p < L := Nat.mod_lt _ hL
  have hq_lt : q < L := Nat.mod_lt _ hL
  have hstep : (q + L - p) % L = q₂ - q₁ := by
    have hadd : (p + (q₂ - q₁)) % L = q := by
      dsimp only [p, q]; rw [Nat.mod_add_mod, show rot + q₁ + (q₂ - q₁) = rot + q₂ by omega]
    by_cases hlt : p + (q₂ - q₁) < L
    · have hqeq : q = p + (q₂ - q₁) := by rw [← hadd, Nat.mod_eq_of_lt hlt]
      rw [hqeq, show p + (q₂ - q₁) + L - p = L + (q₂ - q₁) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · have hqeq : q = p + (q₂ - q₁) - L := by
        have h1 : (p + (q₂ - q₁)) % L = p + (q₂ - q₁) - L := by
          conv_lhs => rw [show p + (q₂ - q₁) = L + (p + (q₂ - q₁) - L) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [← hadd, h1]
      rw [hqeq, show p + (q₂ - q₁) - L + L - p = q₂ - q₁ by omega, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun hpq => by rw [hpq, show q + L - q = L by omega, Nat.mod_self] at hstep; omega, hstep, fun d _ => ?_⟩
  dsimp only [p]; rw [Nat.mod_add_mod, Nat.add_assoc]

theorem rotArc_mod_wrap {L : ℕ} (hL : 0 < L) (rot : ℕ) {q₁ q₂ : ℕ} (h12 : q₁ < q₂) (h2 : q₂ < L) :
    let p := (rot + q₂) % L
    let q := (rot + q₁) % L
    p ≠ q ∧ (q + L - p) % L = L - (q₂ - q₁) ∧
    (∀ d ≤ L - (q₂ - q₁), (p + d) % L = (rot + ((q₂ + d) % L)) % L) := by
  intro p q
  have hp_lt : p < L := Nat.mod_lt _ hL
  have hq_lt : q < L := Nat.mod_lt _ hL
  have hstep : (q + L - p) % L = L - (q₂ - q₁) := by
    have hadd : (p + (L - (q₂ - q₁))) % L = q := by
      dsimp only [p, q]
      rw [Nat.mod_add_mod, show rot + q₂ + (L - (q₂ - q₁)) = (rot + q₁) + L by omega, Nat.add_mod_right]
    by_cases hlt : p + (L - (q₂ - q₁)) < L
    · have hqeq : q = p + (L - (q₂ - q₁)) := by rw [← hadd, Nat.mod_eq_of_lt hlt]
      rw [hqeq, show p + (L - (q₂ - q₁)) + L - p = L + (L - (q₂ - q₁)) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
    · have hqeq : q = p + (L - (q₂ - q₁)) - L := by
        have h1 : (p + (L - (q₂ - q₁))) % L = p + (L - (q₂ - q₁)) - L := by
          conv_lhs => rw [show p + (L - (q₂ - q₁)) = L + (p + (L - (q₂ - q₁)) - L) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [← hadd, h1]
      rw [hqeq, show p + (L - (q₂ - q₁)) - L + L - p = L - (q₂ - q₁) by omega, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun hpq => by rw [hpq, show q + L - q = L by omega, Nat.mod_self] at hstep; omega, hstep, fun d _ => ?_⟩
  dsimp only [p]; rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod rot (q₂ + d), Nat.add_mod rot ((q₂ + d) % L), Nat.mod_mod]

/-- Extract the forward arc of `C` between positions `q₁ < q₂` in `C.verts.rotate rot`, covering
exactly `{(C.verts.rotate rot)[q] | q₁ ≤ q ≤ q₂}`. -/
theorem rotArcFwd_props {G : Graph} {C : Cycle} (hC : C.IsCycleIn G) (rot : ℕ)
    {q₁ q₂ : ℕ} (h12 : q₁ < q₂) (h2 : q₂ < C.verts.length) :
    let L := C.verts.length
    let P := cycleArcPath C ((rot + q₁) % L) ((rot + q₂) % L)
    P.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
    2 ≤ P.verts.length ∧
    P.first = (C.verts.rotate rot)[q₁]'(by rw [List.length_rotate]; omega) ∧
    P.last = (C.verts.rotate rot)[q₂]'(by rw [List.length_rotate]; exact h2) ∧
    (∀ v, v ∈ P.verts ↔ ∃ (q : ℕ) (hq : q < L), q₁ ≤ q ∧ q ≤ q₂ ∧
      (C.verts.rotate rot)[q]'(by rw [List.length_rotate]; exact hq) = v) ∧
    (∀ e ∈ P.edges, e ∈ C.edges) := by
  intro L P
  have hL : 0 < L := hC.1
  obtain ⟨hne, hsteps, hmod⟩ := rotArc_mod_fwd hL rot h12 h2
  obtain ⟨_, _, hpath, hlen2, hfirst, hlast, hv_iff, he_iff⟩ :=
    cycleArcPath_props hC (Nat.mod_lt _ hL) (Nat.mod_lt _ hL) hne
  have hrot_get : ∀ q (hq : q < L),
      (C.verts.rotate rot)[q]'(by rw [List.length_rotate]; exact hq) = C.verts[(rot + q) % L]'(Nat.mod_lt _ hL) := by
    intro q hq
    rw [List.getElem_rotate, Nat.add_comm q rot]
  refine ⟨hpath, hlen2, hfirst.trans (hrot_get q₁ (by omega)).symm, hlast.trans (hrot_get q₂ h2).symm, ?_, ?_⟩
  · intro v
    rw [hv_iff v, hsteps]
    constructor
    · rintro ⟨d, hd, rfl⟩
      refine ⟨q₁ + d, by omega, by omega, by omega, ?_⟩
      rw [hrot_get (q₁ + d) (by omega)]; congr 1; exact (hmod d hd).symm
    · rintro ⟨q, _, hq1, hq2, rfl⟩
      refine ⟨q - q₁, by omega, ?_⟩
      rw [hrot_get q (by omega)]; congr 1
      rw [hmod (q - q₁) (by omega), show q₁ + (q - q₁) = q by omega]
  · intro e he
    obtain ⟨d, _, rfl⟩ := (he_iff e).mp he
    exact List.getElem_mem _

/-- Extract the wrap-around arc of `C` from position `q₂` to position `q₁` in `C.verts.rotate rot`
(`q₁ < q₂`), covering exactly `{(C.verts.rotate rot)[q] | q₂ ≤ q < L ∨ q ≤ q₁}`. -/
theorem rotArcWrap_props {G : Graph} {C : Cycle} (hC : C.IsCycleIn G) (rot : ℕ)
    {q₁ q₂ : ℕ} (h12 : q₁ < q₂) (h2 : q₂ < C.verts.length) :
    let L := C.verts.length
    let P := cycleArcPath C ((rot + q₂) % L) ((rot + q₁) % L)
    P.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
    2 ≤ P.verts.length ∧
    P.first = (C.verts.rotate rot)[q₂]'(by rw [List.length_rotate]; exact h2) ∧
    P.last = (C.verts.rotate rot)[q₁]'(by rw [List.length_rotate]; omega) ∧
    (∀ v, v ∈ P.verts ↔ ∃ (q : ℕ) (hq : q < L), (q₂ ≤ q ∨ q ≤ q₁) ∧
      (C.verts.rotate rot)[q]'(by rw [List.length_rotate]; exact hq) = v) ∧
    (∀ e ∈ P.edges, e ∈ C.edges) := by
  intro L P
  have hL : 0 < L := hC.1
  obtain ⟨hne, hsteps, hmod⟩ := rotArc_mod_wrap hL rot h12 h2
  obtain ⟨_, _, hpath, hlen2, hfirst, hlast, hv_iff, he_iff⟩ :=
    cycleArcPath_props hC (Nat.mod_lt _ hL) (Nat.mod_lt _ hL) hne
  have hrot_get : ∀ q (hq : q < L),
      (C.verts.rotate rot)[q]'(by rw [List.length_rotate]; exact hq) = C.verts[(rot + q) % L]'(Nat.mod_lt _ hL) := by
    intro q hq
    rw [List.getElem_rotate, Nat.add_comm q rot]
  refine ⟨hpath, hlen2, hfirst.trans (hrot_get q₂ h2).symm, hlast.trans (hrot_get q₁ (by omega)).symm, ?_, ?_⟩
  · intro v
    rw [hv_iff v, hsteps]
    constructor
    · rintro ⟨d, hd, rfl⟩
      refine ⟨(q₂ + d) % L, Nat.mod_lt _ hL, ?_, ?_⟩
      · by_cases hlt : q₂ + d < L
        · left; rw [Nat.mod_eq_of_lt hlt]; omega
        · right
          rw [show q₂ + d = L + (q₂ + d - L) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
      · rw [hrot_get ((q₂ + d) % L) (Nat.mod_lt _ hL)]; congr 1; exact (hmod d hd).symm
    · rintro ⟨q, hq, hcase, rfl⟩
      rcases hcase with hge | hle
      · refine ⟨q - q₂, by omega, ?_⟩
        rw [hrot_get q hq]; congr 1
        rw [hmod (q - q₂) (by omega), show q₂ + (q - q₂) = q by omega, Nat.mod_eq_of_lt hq]
      · refine ⟨L - q₂ + q, by omega, ?_⟩
        rw [hrot_get q hq]; congr 1
        rw [hmod (L - q₂ + q) (by omega), show q₂ + (L - q₂ + q) = L + q by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt hq]
  · intro e he
    obtain ⟨d, _, rfl⟩ := (he_iff e).mp he
    exact List.getElem_mem _

/-- Helper: locate the segment index and local offset inside a `flatMap` of lists. -/
private lemma flatMap_getElem_decomp {α β : Type*} (l : List α) (f : α → List β)
    (k : ℕ) (hk : k < (l.flatMap f).length) :
    ∃ (s : ℕ) (hs : s < l.length) (r : ℕ) (hr : r < (f (l[s]'hs)).length),
      k = ((l.take s).map (fun x => (f x).length)).sum + r ∧
      (l.flatMap f)[k]'hk = (f (l[s]'hs))[r]'hr := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a tl ih =>
    simp only [List.flatMap_cons] at hk ⊢
    by_cases hlt : k < (f a).length
    · refine ⟨0, by simp, k, hlt, by simp, ?_⟩
      simp only [List.getElem_cons_zero]
      exact List.getElem_append_left hlt
    · have hk' : k - (f a).length < (tl.flatMap f).length := by rw [List.length_append] at hk; omega
      obtain ⟨s, hs, r, hr, hsum, hget⟩ := ih (k - (f a).length) hk'
      refine ⟨s + 1, by simp [hs], r, hr, ?_, ?_⟩
      · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega
      · rw [List.getElem_append_right (by omega)]; exact hget

/-- Gluing a cyclic list of `k ≥ 2` simple paths `segs` whose `dropLast` vertex lists are pairwise
disjoint and whose edges are pairwise disjoint yields a simple `Cycle` in `G`. -/
theorem gluePathsToCycle_isCycleIn {G : Graph} {segs : List Path}
    (hlen : 2 ≤ segs.length)
    (hpath : ∀ i : Fin segs.length, segs[i].IsPathIn G {v | v < G.n} {e | e < G.m})
    (hge2 : ∀ i : Fin segs.length, 2 ≤ segs[i].verts.length)
    (hjoin : ∀ i : Fin segs.length,
      segs[i].last = (segs[(i.1 + 1) % segs.length]'(Nat.mod_lt _ (by omega))).first)
    (hV_disj : ∀ i j : Fin segs.length, i ≠ j →
      Disjoint {v | v ∈ segs[i].verts.dropLast} {v | v ∈ segs[j].verts.dropLast})
    (hE_disj : ∀ i j : Fin segs.length, i ≠ j →
      Disjoint {e | e ∈ segs[i].edges} {e | e ∈ segs[j].edges}) :
    let C := gluePathsToCycle segs
    C.IsCycleIn G ∧
    (∀ v, v ∈ C.verts ↔ ∃ P ∈ segs, v ∈ P.verts) ∧
    (∀ e, e ∈ C.edges ↔ ∃ P ∈ segs, e ∈ P.edges) := by
  intro C
  have hseg_elen : ∀ i : Fin segs.length, segs[i].edges.length = segs[i].verts.dropLast.length := fun i => by
    rw [List.length_dropLast]; have := (hpath i).2.2.1; omega
  have hlen_eq : C.edges.length = C.verts.length := by
    dsimp only [C, gluePathsToCycle]
    rw [List.length_flatMap, List.length_flatMap]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_map]
    exact hseg_elen ⟨i, by simpa using hi1⟩
  have hV_pos : 0 < C.verts.length := by
    dsimp only [C, gluePathsToCycle]
    rw [List.length_flatMap]
    have h0 : 0 < segs.length := by omega
    have hmem : (segs[0]'h0).verts.dropLast.length ∈ segs.map (fun P => P.verts.dropLast.length) :=
      List.mem_map.mpr ⟨segs[0]'h0, List.getElem_mem h0, rfl⟩
    have hle := List.le_sum_of_mem hmem
    have h2 : 2 ≤ (segs[0]'h0).verts.length := hge2 ⟨0, h0⟩
    rw [List.length_dropLast] at hle; omega
  have hV_nd : C.verts.Nodup := by
    dsimp only [C, gluePathsToCycle]
    rw [List.nodup_flatMap]
    refine ⟨fun P hP => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hP
      exact (List.dropLast_sublist _).nodup (hpath ⟨i, hi⟩).2.1
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      exact Set.disjoint_left.mp (hV_disj ⟨i, hi⟩ ⟨j, hj⟩ (fun h => ne_of_lt hij (congrArg Fin.val h)))
  have hE_nd : C.edges.Nodup := by
    dsimp only [C, gluePathsToCycle]
    rw [List.nodup_flatMap]
    refine ⟨fun P hP => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hP
      exact path_edges_nodup (hpath ⟨i, hi⟩)
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      exact Set.disjoint_left.mp (hE_disj ⟨i, hi⟩ ⟨j, hj⟩ (fun h => ne_of_lt hij (congrArg Fin.val h)))
  have hV_iff : ∀ v, v ∈ C.verts ↔ ∃ P ∈ segs, v ∈ P.verts := by
    intro v
    dsimp only [C, gluePathsToCycle]; rw [List.mem_flatMap]
    constructor
    · rintro ⟨P, hP, hv⟩; exact ⟨P, hP, (List.dropLast_sublist _).subset hv⟩
    · rintro ⟨P, hP, hv⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hP
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      by_cases hlast : k + 1 < (segs[i]'hi).verts.length
      · refine ⟨segs[i]'hi, List.getElem_mem hi, ?_⟩
        have hdl : k < (segs[i]'hi).verts.dropLast.length := by rw [List.length_dropLast]; omega
        rw [← List.getElem_dropLast (h := hdl)]; exact List.getElem_mem hdl
      · have hkeq : k = (segs[i]'hi).verts.length - 1 := by omega
        have hl : (segs[i]'hi).verts[k]'hk = (segs[i]'hi).last := by
          unfold Path.last
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
              List.getElem?_eq_getElem (by omega : (segs[i]'hi).verts.length - 1 < (segs[i]'hi).verts.length)]
          simp [hkeq]
        let j := (i + 1) % segs.length
        have hj : j < segs.length := Nat.mod_lt _ (by omega)
        have h2j : 2 ≤ (segs[j]'hj).verts.length := hge2 ⟨j, hj⟩
        have hf : (segs[j]'hj).first = (segs[j]'hj).verts[0]'(by omega) := by
          unfold Path.first
          rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
        refine ⟨segs[j]'hj, List.getElem_mem hj, ?_⟩
        have hj_eq : (segs[i]'hi).last = (segs[j]'hj).first := hjoin ⟨i, hi⟩
        rw [hl, hj_eq, hf]
        have h0dl : 0 < (segs[j]'hj).verts.dropLast.length := by rw [List.length_dropLast]; omega
        rw [← List.getElem_dropLast (h := h0dl)]; exact List.getElem_mem h0dl
  have hE_iff : ∀ e, e ∈ C.edges ↔ ∃ P ∈ segs, e ∈ P.edges := fun e => by
    dsimp only [C, gluePathsToCycle]; exact List.mem_flatMap
  -- Prefix sum equality between `edges` and `verts.dropLast` lengths:
  have htake_sum : ∀ s (hs : s ≤ segs.length),
      ((segs.take s).map (fun P => P.edges.length)).sum =
      ((segs.take s).map (fun P => P.verts.dropLast.length)).sum := by
    intro s hs
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_take]
    have hilt : i < segs.length := by simp at hi1; omega
    exact hseg_elen ⟨i, hilt⟩
  -- Retrieve `C.verts[pref s + r]`:
  have hflat_get : ∀ (f : Path → List ℕ) (s : ℕ) (hs : s < segs.length)
      (r : ℕ) (hr : r < (f (segs[s]'hs)).length),
      ∃ hk : ((segs.take s).map (fun P => (f P).length)).sum + r < (segs.flatMap f).length,
        (segs.flatMap f)[((segs.take s).map (fun P => (f P).length)).sum + r]'hk = (f (segs[s]'hs))[r]'hr := by
    intro f s hs r hr
    have hdecomp : segs = segs.take s ++ segs[s]'hs :: segs.drop (s + 1) := by
      have h1 : segs.take s ++ segs.drop s = segs := List.take_append_drop s segs
      rw [List.drop_eq_getElem_cons hs] at h1
      exact h1.symm
    have hflat : segs.flatMap f = (segs.take s).flatMap f ++ f (segs[s]'hs) ++ (segs.drop (s + 1)).flatMap f := by
      conv_lhs => rw [hdecomp]
      rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]
    have hlen_t : ((segs.take s).flatMap f).length = ((segs.take s).map (fun P => (f P).length)).sum :=
      List.length_flatMap
    have hk : ((segs.take s).map (fun P => (f P).length)).sum + r < (segs.flatMap f).length := by
      rw [hflat, List.length_append, List.length_append, hlen_t]; omega
    refine ⟨hk, ?_⟩
    have heq : (segs.flatMap f)[((segs.take s).map (fun P => (f P).length)).sum + r]'hk =
        ((segs.take s).flatMap f ++ f (segs[s]'hs) ++ (segs.drop (s + 1)).flatMap f)[
          ((segs.take s).map (fun P => (f P).length)).sum + r]'(hflat ▸ hk) := by
      congr 1
    rw [heq, List.getElem_append_left (by rw [List.length_append, hlen_t]; omega),
        List.getElem_append_right (by rw [hlen_t]; omega)]
    congr 1; omega
  have hC_edges : ∀ k : Fin C.edges.length, ∃ h : C.edges[k] < G.m,
      Joins (G.edge ⟨C.edges[k], h⟩) (C.verts.getD k.1 0) (C.verts.getD ((k.1 + 1) % C.verts.length) 0) := by
    intro ⟨k, hk⟩
    obtain ⟨s, hs, r, hr, hk_eq, hget_e⟩ := flatMap_getElem_decomp segs Path.edges k hk
    have hEL_s : (segs[s]'hs).edges.length + 1 = (segs[s]'hs).verts.length := (hpath ⟨s, hs⟩).2.2.1
    obtain ⟨hlt_e, _, hJ⟩ := (hpath ⟨s, hs⟩).2.2.2.2 ⟨r, hr⟩
    simp only [Fin.getElem_fin] at hlt_e hJ ⊢
    rw [List.getD_eq_getElem _ _ (by omega : r < (segs[s]'hs).verts.length),
        List.getD_eq_getElem _ _ (by omega : r + 1 < (segs[s]'hs).verts.length)] at hJ
    refine ⟨hget_e ▸ hlt_e, ?_⟩
    have hfeq : (⟨C.edges[k]'hk, hget_e ▸ hlt_e⟩ : Fin G.m) = ⟨(segs[s]'hs).edges[r]'hr, hlt_e⟩ := Fin.ext hget_e
    rw [hfeq]
    have hpref_eq := htake_sum s (le_of_lt hs)
    have hr_dl : r < (segs[s]'hs).verts.dropLast.length := by rw [List.length_dropLast]; omega
    obtain ⟨hk_v, hget_v⟩ := hflat_get (fun P => P.verts.dropLast) s hs r hr_dl
    have hCV_len : C.verts.length = (segs.flatMap (fun P => P.verts.dropLast)).length := rfl
    have hvk : C.verts.getD k 0 = (segs[s]'hs).verts[r]'(by omega) := by
      rw [List.getD_eq_getElem _ _ (hlen_eq ▸ hk)]
      change (segs.flatMap (fun P => P.verts.dropLast))[k]'(hlen_eq ▸ hk) = _
      have hidx : (segs.flatMap (fun P => P.verts.dropLast))[k]'(hlen_eq ▸ hk) =
          (segs.flatMap (fun P => P.verts.dropLast))[((segs.take s).map (fun P => P.verts.dropLast.length)).sum + r]'hk_v := by
        congr 1; omega
      rw [hidx, hget_v, List.getElem_dropLast]
    have hvk1 : C.verts.getD ((k + 1) % C.verts.length) 0 = (segs[s]'hs).verts[r + 1]'(by omega) := by
      rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hV_pos)]
      by_cases hr1 : r + 1 < (segs[s]'hs).edges.length
      · have hr1_dl : r + 1 < (segs[s]'hs).verts.dropLast.length := by rw [List.length_dropLast]; omega
        obtain ⟨hk1_v, hget1_v⟩ := hflat_get (fun P => P.verts.dropLast) s hs (r + 1) hr1_dl
        have hmod : (k + 1) % C.verts.length = k + 1 := Nat.mod_eq_of_lt (by omega)
        change (segs.flatMap (fun P => P.verts.dropLast))[(k + 1) % C.verts.length]'(Nat.mod_lt _ hV_pos) = _
        have hidx : (segs.flatMap (fun P => P.verts.dropLast))[(k + 1) % C.verts.length]'(Nat.mod_lt _ hV_pos) =
            (segs.flatMap (fun P => P.verts.dropLast))[((segs.take s).map (fun P => P.verts.dropLast.length)).sum + (r + 1)]'hk1_v := by
          congr 1; omega
        rw [hidx, hget1_v, List.getElem_dropLast]
      · have hreq : r + 1 = (segs[s]'hs).edges.length := by omega
        have hlast_s : (segs[s]'hs).verts[r + 1]'(by omega) = (segs[s]'hs).last := by
          unfold Path.last
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
              List.getElem?_eq_getElem (by omega : (segs[s]'hs).verts.length - 1 < (segs[s]'hs).verts.length)]
          simp only [Option.getD_some]; congr 1; omega
        have hjoin_s : (segs[s]'hs).last = (segs[(s + 1) % segs.length]'(Nat.mod_lt _ (by omega))).first :=
          hjoin ⟨s, hs⟩
        rw [hlast_s, hjoin_s]
        by_cases hs1 : s + 1 < segs.length
        · have h0_dl : 0 < (segs[s + 1]'hs1).verts.dropLast.length := by
            have := hge2 ⟨s + 1, hs1⟩; simp only [Fin.getElem_fin] at this; rw [List.length_dropLast]; omega
          obtain ⟨hk1_v, hget1_v⟩ := hflat_get (fun P => P.verts.dropLast) (s + 1) hs1 0 h0_dl
          have hsum_succ : ((segs.take (s + 1)).map (fun P => P.verts.dropLast.length)).sum =
              ((segs.take s).map (fun P => P.verts.dropLast.length)).sum + (segs[s]'hs).verts.dropLast.length := by
            rw [List.take_add_one, List.getElem?_eq_getElem hs, Option.toList_some, List.map_append, List.sum_append]
            simp
          have hdl_eq : (segs[s]'hs).edges.length = (segs[s]'hs).verts.dropLast.length := hseg_elen ⟨s, hs⟩
          have hk1_eq : k + 1 = ((segs.take (s + 1)).map (fun P => P.verts.dropLast.length)).sum + 0 := by omega
          have hmod : (k + 1) % C.verts.length = k + 1 := Nat.mod_eq_of_lt (by omega)
          change (segs.flatMap (fun P => P.verts.dropLast))[(k + 1) % C.verts.length]'(Nat.mod_lt _ hV_pos) = _
          have hidx : (segs.flatMap (fun P => P.verts.dropLast))[(k + 1) % C.verts.length]'(Nat.mod_lt _ hV_pos) =
              (segs.flatMap (fun P => P.verts.dropLast))[((segs.take (s + 1)).map (fun P => P.verts.dropLast.length)).sum + 0]'hk1_v := by
            congr 1; omega
          rw [hidx, hget1_v, List.getElem_dropLast]
          have hs_mod : (s + 1) % segs.length = s + 1 := Nat.mod_eq_of_lt hs1
          unfold Path.first
          rw [List.headD_eq_head?, List.head?_eq_getElem?,
              List.getElem?_eq_getElem (by have := hge2 ⟨(s + 1) % segs.length, Nat.mod_lt _ (by omega)⟩; simp only [Fin.getElem_fin] at this; omega)]
          simp only [Option.getD_some]; congr 2; congr 1; exact hs_mod.symm
        · have hseq : s + 1 = segs.length := by omega
          have hsum_all : ((segs.take s).map (fun P => P.verts.dropLast.length)).sum +
              (segs[s]'hs).verts.dropLast.length = C.verts.length := by
            have h1 : segs.take (s + 1) = segs := List.take_of_length_le (by omega)
            have h2 : ((segs.take (s + 1)).map (fun P => P.verts.dropLast.length)).sum =
                ((segs.take s).map (fun P => P.verts.dropLast.length)).sum + (segs[s]'hs).verts.dropLast.length := by
              rw [List.take_add_one, List.getElem?_eq_getElem hs, Option.toList_some, List.map_append, List.sum_append]
              simp
            dsimp only [C, gluePathsToCycle]; rw [List.length_flatMap, ← h2, h1]
          have hdl_eq : (segs[s]'hs).edges.length = (segs[s]'hs).verts.dropLast.length := hseg_elen ⟨s, hs⟩
          have hk1_eq : k + 1 = C.verts.length := by omega
          have hmod : (k + 1) % C.verts.length = 0 := by rw [hk1_eq, Nat.mod_self]
          have h0_dl : 0 < (segs[0]'(by omega)).verts.dropLast.length := by
            have := hge2 ⟨0, by omega⟩; simp only [Fin.getElem_fin] at this; rw [List.length_dropLast]; omega
          obtain ⟨hk0_v, hget0_v⟩ := hflat_get (fun P => P.verts.dropLast) 0 (by omega) 0 h0_dl
          change (segs.flatMap (fun P => P.verts.dropLast))[(k + 1) % C.verts.length]'(Nat.mod_lt _ hV_pos) = _
          have hidx : (segs.flatMap (fun P => P.verts.dropLast))[(k + 1) % C.verts.length]'(Nat.mod_lt _ hV_pos) =
              (segs.flatMap (fun P => P.verts.dropLast))[((segs.take 0).map (fun P => P.verts.dropLast.length)).sum + 0]'hk0_v := by
            simp [hmod]
          rw [hidx, hget0_v, List.getElem_dropLast]
          have hs_mod : (s + 1) % segs.length = 0 := by rw [hseq, Nat.mod_self]
          unfold Path.first
          rw [List.headD_eq_head?, List.head?_eq_getElem?,
              List.getElem?_eq_getElem (by have := hge2 ⟨(s + 1) % segs.length, Nat.mod_lt _ (by omega)⟩; simp only [Fin.getElem_fin] at this; omega)]
          simp only [Option.getD_some]; congr 2; congr 1; exact hs_mod.symm
    rw [hvk, hvk1]; exact hJ
  refine ⟨⟨hV_pos, hlen_eq, hV_nd, hE_nd, fun v hv => ?_, hC_edges⟩, hV_iff, hE_iff⟩
  obtain ⟨P, hP, hvP⟩ := (hV_iff v).mp hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hP
  exact (hpath ⟨i, hi⟩).2.2.2.1 v hvP

end

/-! ## 3. Trimmed outer gap radial paths -/

public section

/-- Trim an orthogonal gap radial path `P` at its first contact `f_g` with `rc.Ω_g` (Lemma 10.7):
`P_out := P.subpath 0 f_g` lies in `O(C_g)` (vertices and edges), has
`P_out.last ∈ rc.Ω_g ∩ (C g).verts`, misses `I(C_g) \ Ω_g` completely, and for every cycle `r > g`,
`P_out` contains the entire `C r`-contact interval of `P` and agrees with `P` on `O(C_r)`. -/
theorem trimGapRadialAtCrop {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {g : Fin s} (rc : RingCropData T hR arcChoice hN g)
    {P : Path}
    (hP_orth : T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C P) :
    ∃ (fg : ℕ) (hfg : fg < P.verts.length),
      let P_out := P.subpath 0 fg
      P.verts[fg]'hfg ∈ rc.Ω_g ∧
      P.verts[fg]'hfg ∈ (C g).verts ∧
      P_out.IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
      P_out.first = P.first ∧
      P_out.last = P.verts[fg]'hfg ∧
      (∀ k (hk : k < fg), P.verts[k]'(by omega) ∉ (T.innerSubgraph arcChoice rc.Γ_g).verts) ∧
      (∀ r : Fin s, g < r →
        IsOrthogonalToCycle P_out (C r) ∧
        (∀ v, (v ∈ P_out.verts ∧ v ∈ (C r).verts) ↔ (v ∈ P.verts ∧ v ∈ (C r).verts)) ∧
        IsCoterminal [P_out] [P]
          (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)))) := by
  classical
  have hΓg_cyc : T.map.IsCycle rc.Γ_g :=
    rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  have htr_sub : T.trackNodes rc.Γ_g ⊆ {v | v ∈ (C g).verts} := by
    intro v hv
    have h1 : v ∈ T.trackNodes (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)) := by
      rw [rc.hΓ_eq] at hv
      obtain ⟨c, hc, hlc⟩ := hv
      obtain ⟨d, hd, hse⟩ := (T.posTrace_onCycle_iff _ c).mp ⟨c, hc, T.map.toMap.sameEdge_refl c⟩
      have hF := T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g)
      rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse with h | h | h | h
      · exact ⟨d, hd, h ▸ hlc⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
        exact ⟨_, List.getElem_mem _, (T.valid.lab_eq_of_sameVertex (hF.2.2.2 ⟨q, hq⟩)).symm.trans (h ▸ hlc)⟩
      · exact ⟨d, hd, (T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 d)).trans (h ▸ hlc)⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
        have h1 : T.map.lab (T.map.t0 (T.map.t2 _)) = some v := h ▸ hlc
        rw [T.valid.1.t0_t2] at h1
        exact ⟨_, List.getElem_mem _, (T.valid.lab_eq_of_sameVertex (hF.2.2.2 ⟨q, hq⟩)).symm.trans
          ((T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 _)).trans h1)⟩
    exact T.trackNodes_fullTrace_subset hR (hN.grounded g) (hN.avoids_center g) h1
  have hIg_eq : T.innerSubgraph arcChoice rc.Γ_g =
      T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)) := by
    unfold TracedMap.innerSubgraph; rw [rc.hΓ_eq]
    congr 1
    · ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, TracedMap.onDiskSide, T.posTrace_sameFaceSide_iff]
      have htr : v ∈ T.trackNodes (T.posTrace (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))) ↔
          v ∈ T.trackNodes (T.fullTrace hR (hN.grounded g) (hN.avoids_center g)) := by
        constructor
        · rintro ⟨c, hc, hlc⟩
          obtain ⟨d, hd, hse⟩ := (T.posTrace_onCycle_iff _ c).mp ⟨c, hc, T.map.toMap.sameEdge_refl c⟩
          have hF := T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g)
          rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse with h | h | h | h
          · exact ⟨d, hd, h ▸ hlc⟩
          · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
            exact ⟨_, List.getElem_mem _, (T.valid.lab_eq_of_sameVertex (hF.2.2.2 ⟨q, hq⟩)).symm.trans (h ▸ hlc)⟩
          · exact ⟨d, hd, (T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 d)).trans (h ▸ hlc)⟩
          · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
            have h1 : T.map.lab (T.map.t0 (T.map.t2 _)) = some v := h ▸ hlc
            rw [T.valid.1.t0_t2] at h1
            exact ⟨_, List.getElem_mem _, (T.valid.lab_eq_of_sameVertex (hF.2.2.2 ⟨q, hq⟩)).symm.trans
              ((T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 _)).trans h1)⟩
        · rintro ⟨c, hc, hlc⟩
          obtain ⟨d, hd, hse⟩ := (T.posTrace_onCycle_iff _ c).mpr ⟨c, hc, T.map.toMap.sameEdge_refl c⟩
          have hP := T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
          rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse with h | h | h | h
          · exact ⟨d, hd, h ▸ hlc⟩
          · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
            exact ⟨_, List.getElem_mem _, (T.valid.lab_eq_of_sameVertex (hP.2.2.2 ⟨q, hq⟩)).symm.trans (h ▸ hlc)⟩
          · exact ⟨d, hd, (T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 d)).trans (h ▸ hlc)⟩
          · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
            have h1 : T.map.lab (T.map.t0 (T.map.t2 _)) = some v := h ▸ hlc
            rw [T.valid.1.t0_t2] at h1
            exact ⟨_, List.getElem_mem _, (T.valid.lab_eq_of_sameVertex (hP.2.2.2 ⟨q, hq⟩)).symm.trans
              ((T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 _)).trans h1)⟩
      rw [htr]
    · ext e; simp only [Set.mem_ofPred_eq, TracedMap.onDiskSide, T.posTrace_sameFaceSide_iff]
  obtain ⟨hI_sub, hO_sub, hIO_g, _, hE_disj_g, hE_union_g, hsites_O, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
  have hlast_Ig : P.last ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts :=
    hIg_eq.symm ▸ (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ g from Nat.zero_le g.1)).1 hP_orth.1.2.2.1
  obtain ⟨g0, g1, hg01, hg1_lt, hg_V, _, _, hg_lt_O, hg_lt_notI, _, _, hg_lt_Oe, _, _⟩ :=
    T.orthogonal_ray_decomp hR hCyl arcChoice hΓg_cyc hΓg_sep htr_sub hP_orth.1.1 hP_orth.1.2.1 hlast_Ig (hP_orth.2 g)
  -- Take the FIRST index `fg` with `P.verts[fg] ∈ T.innerSubgraph arcChoice rc.Γ_g` (it must be in `rc.Ω_g`!):
  let S_in : Finset (Fin P.verts.length) :=
    Finset.univ.filter fun k => P.verts[k] ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts
  have hlast_mem_S : (⟨P.verts.length - 1, by have := List.length_pos_of_ne_nil hP_orth.1.1.1; omega⟩ : Fin P.verts.length) ∈ S_in := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hpos := List.length_pos_of_ne_nil hP_orth.1.1.1
    have hl : P.verts[P.verts.length - 1]'(by omega) = P.last := by
      unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
    exact hl.symm ▸ hlast_Ig
  let fgFin : Fin P.verts.length := S_in.min' ⟨_, hlast_mem_S⟩
  let fg := fgFin.1
  have hfg : fg < P.verts.length := fgFin.2
  have hfg_I : P.verts[fg]'hfg ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts :=
    (Finset.mem_filter.mp (Finset.min'_mem S_in _)).2
  have hlt_notI : ∀ k (hk : k < fg), P.verts[k]'(by omega) ∉ (T.innerSubgraph arcChoice rc.Γ_g).verts := by
    intro k hk hI
    have hle := Finset.min'_le S_in ⟨k, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩)
    change fg ≤ k at hle; omega
  have hlt_O : ∀ k (hk : k < fg), P.verts[k]'(by omega) ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts := by
    intro k hk
    have hvlt := hP_orth.1.1.2.2.2.1 _ (List.getElem_mem (by omega : k < P.verts.length))
    have hu : P.verts[k]'(by omega) ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts ∪ (T.outerSubgraph arcChoice rc.Γ_g).verts := by
      rw [(T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep).2.2.2.1]; exact hvlt
    exact hu.resolve_left (hlt_notI k hk)
  have hlt_Oe : ∀ k (hk : k < fg),
      P.edges[k]'(by have := hP_orth.1.1.2.2.1; omega) ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges := by
    intro k hk
    have hEL := hP_orth.1.1.2.2.1
    obtain ⟨helt, _, hJ⟩ := hP_orth.1.1.2.2.2.2 ⟨k, by omega⟩
    simp only [Fin.getElem_fin] at helt hJ
    rw [List.getD_eq_getElem _ _ (by omega : k < P.verts.length),
        List.getD_eq_getElem _ _ (by omega : k + 1 < P.verts.length)] at hJ
    have hu : P.edges[k]'(by omega) ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges ∪ (T.outerSubgraph arcChoice rc.Γ_g).edges := by
      rw [hE_union_g]; exact helt
    refine hu.resolve_left fun heI => hlt_notI k hk ?_
    obtain ⟨_, h1, h2⟩ := hI_sub.2 _ heI
    rcases hJ with ⟨h, _⟩ | ⟨_, h⟩
    · exact h.symm ▸ h1
    · exact h.symm ▸ h2
  have hfg_O : P.verts[fg]'hfg ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts := by
    by_cases h0 : fg = 0
    · have hf : P.verts[fg]'hfg = P.first := by
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        simp [h0]
      exact hf.symm ▸ hsites_O _ hP_orth.1.2.1
    · have heO := hlt_Oe (fg - 1) (by omega)
      have hEL := hP_orth.1.1.2.2.1
      obtain ⟨_, _, hJ⟩ := hP_orth.1.1.2.2.2.2 ⟨fg - 1, by omega⟩
      simp only [Fin.getElem_fin] at hJ
      rw [List.getD_eq_getElem _ _ (by omega : fg - 1 < P.verts.length),
          List.getD_eq_getElem _ _ (by omega : fg - 1 + 1 < P.verts.length)] at hJ
      have hidx : P.verts[fg - 1 + 1]'(by omega) = P.verts[fg]'hfg := by congr 1; omega
      rw [hidx] at hJ
      obtain ⟨_, h1, h2⟩ := hO_sub.2 _ heO
      rcases hJ with ⟨_, h⟩ | ⟨h, _⟩
      · exact h.symm ▸ h2
      · exact h.symm ▸ h1
  have hfg_Ω : P.verts[fg]'hfg ∈ rc.Ω_g := (rc.hΩ_track _).mpr (hIO_g ▸ ⟨hfg_I, hfg_O⟩)
  have hfg_Cg : P.verts[fg]'hfg ∈ (C g).verts := htr_sub ((rc.hΩ_track _).mp hfg_Ω)
  have hg0_le_fg : g0 ≤ fg := ((hg_V ⟨fg, hfg⟩).mp hfg_Cg).1
  let P_out := P.subpath 0 fg
  have hPout_path0 := Path.subpath_isPathIn hP_orth.1.1 (Nat.zero_le fg) hfg
  have hPout_O : P_out.IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts (T.outerSubgraph arcChoice rc.Γ_g).edges := by
    refine ⟨hPout_path0.1, hPout_path0.2.1, hPout_path0.2.2.1, ?_, ?_⟩
    · intro v hv
      obtain ⟨q, _, hqle, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le fg) hfg v).mp hv
      rcases eq_or_lt_of_le hqle with rfl | hlt
      · exact hfg_O
      · exact hlt_O q hlt
    · intro ⟨q, hq⟩
      have hq' : q < fg := by simpa [P_out, Path.subpath] using hq
      have hget : P_out.edges[q]'hq = P.edges[q]'(by have := hP_orth.1.1.2.2.1; omega) := by
        simpa using Path.subpath_edges_getElem (P := P) (lo := 0) (hi := fg) hq' (by have := hP_orth.1.1.2.2.1; omega)
      exact ⟨(hPout_path0.2.2.2.2 ⟨q, hq⟩).1, hget ▸ hlt_Oe q hq', (hPout_path0.2.2.2.2 ⟨q, hq⟩).2.2⟩
  have hPout_f : P_out.first = P.first := by
    rw [Path.subpath_first (Nat.zero_le fg) hfg]
    unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
  have hPout_l : P_out.last = P.verts[fg]'hfg := Path.subpath_last (Nat.zero_le fg) hfg
  refine ⟨fg, hfg, hfg_Ω, hfg_Cg, hPout_O, hPout_f, hPout_l, hlt_notI, ?_⟩
  intro r hgr
  obtain ⟨g0', g1', r0, r1, hr01, hlt_rg, hg01', hg1_lt', hg_V', hr_V, _, _⟩ :=
    T.lemma_10_3_part2_prefix hR hCyl arcChoice hs hN hP_orth hgr
  have hr1_lt : r1 < P.verts.length := by omega
  have hr1_lt_fg : r1 < fg := by
    have hge : g0' ≤ fg := ((hg_V' ⟨fg, hfg⟩).mp hfg_Cg).1
    omega
  -- `P_out` contains `[0..r1]` verbatim, so it is orthogonal to `C r` and agrees with `P` on `O(C_r)`!
  obtain ⟨r0', r1', hr01', hr1_lt', hr_V', hr_E'⟩ := hP_orth.2 r
  have hr0_eq : r0' = r0 := by
    have h1 := ((hr_V' ⟨r0, by omega⟩).mp ((hr_V ⟨r0, by omega⟩).mpr ⟨le_rfl, hr01⟩)).1
    have h2 := ((hr_V ⟨r0', by omega⟩).mp ((hr_V' ⟨r0', by omega⟩).mpr ⟨le_rfl, hr01'⟩)).1
    dsimp only at h1 h2; omega
  have hr1_eq : r1' = r1 := by
    have h1 := ((hr_V' ⟨r1, hr1_lt⟩).mp ((hr_V ⟨r1, hr1_lt⟩).mpr ⟨hr01, le_rfl⟩)).2
    have h2 := ((hr_V ⟨r1', hr1_lt'⟩).mp ((hr_V' ⟨r1', hr1_lt'⟩).mpr ⟨hr01', le_rfl⟩)).2
    dsimp only at h1 h2; omega
  rw [hr0_eq, hr1_eq] at hr_E'
  have horth_out : IsOrthogonalToCycle P_out (C r) := by
    have hlenV : P_out.verts.length = fg + 1 := Path.subpath_verts_length P 0 fg
    have hlenE : P_out.edges.length = fg := Path.subpath_edges_length P 0 fg
    refine ⟨r0, r1, hr01, by omega, fun k => ?_, fun k => ?_⟩
    · have hk' : k.1 < fg + 1 := hlenV ▸ k.2
      have hget : P_out.verts[k] = P.verts[k.1]'(by omega) := by
        simpa using Path.subpath_verts_getElem (P := P) (lo := 0) (hi := fg) hk' (by omega)
      rw [hget]; exact hr_V ⟨k.1, by omega⟩
    · have hk' : k.1 < fg := hlenE ▸ k.2
      have hget : P_out.edges[k] = P.edges[k.1]'(by have := hP_orth.1.1.2.2.1; omega) := by
        simpa using Path.subpath_edges_getElem (P := P) (lo := 0) (hi := fg) hk' (by have := hP_orth.1.1.2.2.1; omega)
      rw [hget]; exact hr_E' ⟨k.1, by have := hP_orth.1.1.2.2.1; omega⟩
  have hC_iff : ∀ v, (v ∈ P_out.verts ∧ v ∈ (C r).verts) ↔ (v ∈ P.verts ∧ v ∈ (C r).verts) := by
    intro v; constructor
    · rintro ⟨hv, hC⟩
      obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le fg) hfg v).mp hv
      exact ⟨List.getElem_mem hqlt, hC⟩
    · rintro ⟨hv, hC⟩
      obtain ⟨q, hqlt, rfl⟩ := List.mem_iff_getElem.mp hv
      have hqle : q ≤ r1 := ((hr_V ⟨q, hqlt⟩).mp hC).2
      exact ⟨(Path.mem_subpath_verts_iff (Nat.zero_le fg) hfg _).mpr ⟨q, Nat.zero_le q, by omega, hqlt, rfl⟩, hC⟩
  -- Coterminality on `O(C_r)`: after `r1`, `P` never enters `O(C_r)` (by `orthogonal_ray_decomp` on `C_r`)!
  have hΓr_cyc := T.fullTrace_isCycle hR (hN.grounded r) (hN.avoids_center r)
  have hΓr_sep := hN.separates r
  have hΓr_tr := T.trackNodes_fullTrace_subset hR (hN.grounded r) (hN.avoids_center r)
  have hlast_Ir : P.last ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts :=
    (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ r from Nat.zero_le r.1)).1 hP_orth.1.2.2.1
  obtain ⟨rr0, rr1, hrr01, hrr1_lt, hrr_V, _, _, _, _, _, hrr_ge_Ie, hrr_gt_notO, _, _⟩ :=
    T.orthogonal_ray_decomp hR hCyl arcChoice hΓr_cyc hΓr_sep hΓr_tr hP_orth.1.1 hP_orth.1.2.1 hlast_Ir (hP_orth.2 r)
  have hrr1_eq : rr1 = r1 := by
    have h1 := ((hr_V ⟨rr1, hrr1_lt⟩).mp ((hrr_V ⟨rr1, hrr1_lt⟩).mpr ⟨hrr01, le_rfl⟩)).2
    have h2 := ((hrr_V ⟨r1, hr1_lt⟩).mp ((hr_V ⟨r1, hr1_lt⟩).mpr ⟨hr01, le_rfl⟩)).2
    dsimp only at h1 h2; omega
  rw [hrr1_eq] at hrr_ge_Ie hrr_gt_notO
  obtain ⟨_, _, _, _, hEr_disj, _, _, _, _⟩ := T.inner_outer_partition hR hCyl arcChoice hΓr_cyc hΓr_sep
  have hcot : IsCoterminal [P_out] [P]
      (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))) := by
    constructor
    · ext v
      simp only [Set.mem_inter_iff, unionPaths, Set.mem_ofPred_eq, List.mem_singleton, exists_eq_left]
      constructor
      · rintro ⟨hv, hO⟩
        obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le fg) hfg v).mp hv
        exact ⟨List.getElem_mem hqlt, hO⟩
      · rintro ⟨hv, hO⟩
        obtain ⟨q, hqlt, rfl⟩ := List.mem_iff_getElem.mp hv
        have hqle : q ≤ r1 := by by_contra hgt; push Not at hgt; exact hrr_gt_notO q hqlt hgt hO
        exact ⟨(Path.mem_subpath_verts_iff (Nat.zero_le fg) hfg _).mpr ⟨q, Nat.zero_le q, by omega, hqlt, rfl⟩, hO⟩
    · ext e
      simp only [Set.mem_inter_iff, unionPaths, Set.mem_ofPred_eq, List.mem_singleton, exists_eq_left]
      constructor
      · rintro ⟨he, hO⟩
        obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_edges_iff (Nat.zero_le fg) (by have := hP_orth.1.1.2.2.1; omega) e).mp he
        exact ⟨List.getElem_mem hqlt, hO⟩
      · rintro ⟨he, hO⟩
        obtain ⟨q, hqlt, rfl⟩ := List.mem_iff_getElem.mp he
        have hqlt_rr : q < r1 := by
          by_contra hge; push Not at hge
          exact Set.disjoint_left.mp hEr_disj (hrr_ge_Ie q hqlt hge) hO
        exact ⟨(Path.mem_subpath_edges_iff (Nat.zero_le fg) (by have := hP_orth.1.1.2.2.1; omega) _).mpr
          ⟨q, Nat.zero_le q, by omega, hqlt, rfl⟩, hO⟩
  exact ⟨horth_out, hC_iff, hcot⟩

end

/-! ## 4. Nested face cycles in the original graph (`AA^R`, `AA`, `ABA^R B^R`) -/

/-- Shared helper: if a simple path `Pout` is orthogonal to `C` and meets a cycle `D` in the exact
same vertices as `C`, every edge of `D` not in `Cori` is disjoint from `Pout`, and `D` contains an
arc `cycleArcPath Cori p_start q_end` covering all `Pout ∩ C` vertices strictly before its last
vertex, then `Pout` is orthogonal to `D`. Used by `AA^R`, `AA`, and `ABA^R B^R`. -/
public theorem gapRadial_orth_to_arcCycle {G : Graph} {C Cori D : Cycle}
    (hCori : Cori.IsCycleIn G)
    (hCori_e : ∀ e, e ∈ Cori.edges ↔ e ∈ C.edges)
    {Pout : Path} {V E : Set ℕ} (hPout : Pout.IsPathIn G V E)
    (horthC : IsOrthogonalToCycle Pout C)
    (hV_iff : ∀ v, (v ∈ Pout.verts ∧ v ∈ D.verts) ↔ (v ∈ Pout.verts ∧ v ∈ C.verts))
    (hDe_or : ∀ e ∈ D.edges, e ∈ Cori.edges ∨ ∀ q : Fin Pout.edges.length, Pout.edges[q] ≠ e)
    {p_start q_end : ℕ} (hp : p_start < Cori.verts.length) (hq : q_end < Cori.verts.length)
    (hpq : p_start ≠ q_end)
    (harc_sub : ∀ e ∈ (cycleArcPath Cori p_start q_end).edges, e ∈ D.edges)
    (hcover : ∀ v, v ∈ Pout.verts → v ∈ C.verts →
      ∃ d < (q_end + Cori.verts.length - p_start) % Cori.verts.length,
        Cori.verts[(p_start + d) % Cori.verts.length]'(Nat.mod_lt _ hCori.1) = v) :
    IsOrthogonalToCycle Pout D := by
  obtain ⟨c0, c1, hc01, hc1_lt, hc_V, hc_E⟩ := horthC
  have hEL : Pout.edges.length + 1 = Pout.verts.length := hPout.2.2.1
  have hL : 0 < Cori.verts.length := hCori.1
  have hElen : Cori.edges.length = Cori.verts.length := hCori.2.1
  obtain ⟨_, _, _, _, _, _, _, he_arc_iff⟩ := cycleArcPath_props hCori hp hq hpq
  refine ⟨c0, c1, hc01, hc1_lt, fun q => ?_, fun q => ?_⟩
  · have hm : Pout.verts[q] ∈ Pout.verts := List.getElem_mem q.2
    rw [← hc_V q]
    exact ⟨fun h => ((hV_iff _).mp ⟨hm, h⟩).2, fun h => ((hV_iff _).mpr ⟨hm, h⟩).2⟩
  · rw [← hc_E q]
    constructor
    · intro heD
      rcases hDe_or _ heD with hC | hne
      · exact (hCori_e _).mp hC
      · exact (hne q rfl).elim
    · intro heC
      obtain ⟨hlt_q, _, hJq⟩ := hPout.2.2.2.2 q
      simp only [Fin.getElem_fin] at hlt_q hJq
      have hJq' : Joins (G.edge ⟨Pout.edges[q.1]'q.2, hlt_q⟩)
          (Pout.verts.getD q.1 0) (Pout.verts.getD (q.1 + 1) 0) := hJq
      rw [List.getD_eq_getElem _ _ (by omega : q.1 < Pout.verts.length),
          List.getD_eq_getElem _ _ (by omega : q.1 + 1 < Pout.verts.length)] at hJq'
      have hq_range := (hc_E q).mp heC
      have hu_C : Pout.verts[q.1]'(by omega) ∈ C.verts := by
        have h := (hc_V ⟨q.1, by omega⟩).mpr ⟨by dsimp only; exact hq_range.1, by dsimp only; omega⟩
        exact h
      have hv_C : Pout.verts[q.1 + 1]'(by omega) ∈ C.verts := by
        have h := (hc_V ⟨q.1 + 1, by omega⟩).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
        exact h
      obtain ⟨du, hdu, hdu_eq⟩ := hcover _ (List.getElem_mem _) hu_C
      obtain ⟨dv, hdv, hdv_eq⟩ := hcover _ (List.getElem_mem _) hv_C
      obtain ⟨idx_e, hidx_e, hidx_eq⟩ := List.mem_iff_getElem.mp ((hCori_e _).mpr heC)
      obtain ⟨hlt_e, hJe⟩ := hCori.2.2.2.2.2 ⟨idx_e, hidx_e⟩
      simp only [Fin.getElem_fin] at hlt_e hJe
      have hidx_L : idx_e < Cori.verts.length := hElen ▸ hidx_e
      rw [List.getD_eq_getElem _ _ hidx_L, List.getD_eq_getElem _ _ (Nat.mod_lt _ hL)] at hJe
      have hfeq : G.edge ⟨Cori.edges[idx_e]'hidx_e, hlt_e⟩ = G.edge ⟨Pout.edges[q.1]'q.2, hlt_q⟩ := by
        congr 1; exact Fin.ext hidx_eq
      rw [hfeq] at hJe
      have hndC := hCori.2.2.1
      have hmatch : ∃ d < (q_end + Cori.verts.length - p_start) % Cori.verts.length,
          (p_start + d) % Cori.verts.length = idx_e := by
        rcases hJq' with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases hJe with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
        · exact ⟨du, hdu, (List.Nodup.getElem_inj_iff hndC).mp (hdu_eq.trans (ha1.symm.trans hb1))⟩
        · exact ⟨dv, hdv, (List.Nodup.getElem_inj_iff hndC).mp (hdv_eq.trans (ha2.symm.trans hb2))⟩
        · exact ⟨dv, hdv, (List.Nodup.getElem_inj_iff hndC).mp (hdv_eq.trans (ha1.symm.trans hb1))⟩
        · exact ⟨du, hdu, (List.Nodup.getElem_inj_iff hndC).mp (hdu_eq.trans (ha2.symm.trans hb2))⟩
      obtain ⟨d, hd, hd_eq⟩ := hmatch
      refine harc_sub _ ((he_arc_iff _).mpr ⟨d, hd, ?_⟩)
      rw [← hidx_eq]; congr 1

/-- Helper: vertex-disjoint paths in `G` share no edge index. -/
public theorem disjoint_paths_no_shared_edge {G : Graph} {V1 E1 V2 E2 : Set ℕ} {P Q : Path}
    (hP : P.IsPathIn G V1 E1) (hQ : Q.IsPathIn G V2 E2)
    (hdisj : Disjoint {v | v ∈ P.verts} {v | v ∈ Q.verts})
    {e : ℕ} (heQ : e ∈ Q.edges) (q : Fin P.edges.length) (heq : P.edges[q] = e) : False := by
  obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp (heq ▸ heQ)
  obtain ⟨hlt_m, _, hJm⟩ := hQ.2.2.2.2 ⟨t, ht⟩
  obtain ⟨hlt_q, _, hJq⟩ := hP.2.2.2.2 q
  simp only [Fin.getElem_fin] at hlt_m hJm hlt_q hJq
  have hEL_q : P.edges.length + 1 = P.verts.length := hP.2.2.1
  have hEL_m : Q.edges.length + 1 = Q.verts.length := hQ.2.2.1
  have hJq' : Joins (G.edge ⟨P.edges[q.1]'q.2, hlt_q⟩) (P.verts.getD q.1 0) (P.verts.getD (q.1 + 1) 0) := hJq
  have hJm' : Joins (G.edge ⟨Q.edges[t]'ht, hlt_m⟩) (Q.verts.getD t 0) (Q.verts.getD (t + 1) 0) := hJm
  rw [List.getD_eq_getElem _ _ (by omega : q.1 < P.verts.length),
      List.getD_eq_getElem _ _ (by omega : q.1 + 1 < P.verts.length)] at hJq'
  rw [List.getD_eq_getElem _ _ (by omega : t < Q.verts.length),
      List.getD_eq_getElem _ _ (by omega : t + 1 < Q.verts.length)] at hJm'
  have hfeq : G.edge ⟨P.edges[q.1]'q.2, hlt_q⟩ = G.edge ⟨Q.edges[t]'ht, hlt_m⟩ := by congr 1; exact Fin.ext hteq.symm
  rw [hfeq] at hJq'
  rcases hJq' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hJm' with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    exact Set.disjoint_left.mp hdisj (List.getElem_mem _) (h1.symm ▸ h2 ▸ List.getElem_mem _)

end MinorDecomp

module

public import MinorDecomp.Flpsz.FourWallCycles
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

namespace MinorDecomp

namespace Workspace

private theorem walk_mem_tail_dropLast_iff_ne {V : Type*} {G : SimpleGraph V} {u v x : V}
    (w : G.Walk u v) (hp : w.IsPath) :
    x ∈ w.support.tail.dropLast ↔ x ∈ w.support ∧ x ≠ u ∧ x ≠ v := by
  have hnd := hp.support_nodup
  constructor
  · intro hx
    refine ⟨List.mem_of_mem_tail (List.dropLast_subset _ hx), ?_, ?_⟩
    · intro heq
      cases w with
      | nil => simp at hx
      | cons _ _ =>
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hx
        exact hnd.1 (heq ▸ List.dropLast_subset _ hx)
    · intro heq
      have hcat := List.dropLast_append_getLast w.support_ne_nil
      rw [← hcat, SimpleGraph.Walk.getLast_support, List.nodup_append] at hnd
      have hdl : x ∈ w.support.dropLast := by
        cases w with
        | nil => simp at hx
        | cons _ rest =>
          rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hx
          rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil rest.support_ne_nil]
          exact List.mem_cons_of_mem _ hx
      exact hnd.2.2 x hdl v (List.mem_singleton_self _) heq
  · rintro ⟨hx, hne1, hne2⟩
    cases w with
    | nil => simp at hx; exact absurd hx hne1
    | cons _ rest =>
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      have hxrest : x ∈ rest.support := hx.resolve_left hne1
      rw [SimpleGraph.Walk.support_cons, List.tail_cons]
      have hcat := List.dropLast_append_getLast rest.support_ne_nil
      rw [← hcat, SimpleGraph.Walk.getLast_support, List.mem_append, List.mem_singleton] at hxrest
      exact hxrest.resolve_right hne2

private theorem ambient_cell_disj_col {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    {r₁ r₂ c₁ c₂ : Fin (q + 4)} (hne : c₁.1 ≠ c₂.1) {z : ℕ}
    (h1 : z ∈ W.ambient.cell r₁ c₁) (h2 : z ∈ W.ambient.cell r₂ c₂) : False :=
  Finset.disjoint_left.mp (W.ambient.cell_disj r₁ c₁ r₂ c₂ (fun h => hne (congrArg (fun p => p.2.1) h))) h1 h2

private theorem walk_support_zero' {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = u := by
  cases w <;> rfl

private theorem walk_support_last' {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support[w.length]'(by rw [SimpleGraph.Walk.length_support]; omega) = v := by
  have hlast := SimpleGraph.Walk.getLast_support w
  rw [List.getLast_eq_getElem] at hlast
  simpa only [SimpleGraph.Walk.length_support, Nat.add_sub_cancel] using hlast

/-- Generic helper: if a simple chord `γ` between `va, vb ∈ C'` has all internal vertices avoiding
`C'` and hits some vertex `w_in ∈ InStrictInner C'`, then every edge of `γ` avoids `L'` and has
all flags in `InsideFlag C'`. -/
private theorem strip_chord_prep {Γ : PlaneGraph} {L' : List ℕ} {C' : List (Fin Γ.map.F)}
    (hC' : Γ.IsRealCycle C') (hC'on : ∀ v, Γ.OnCycleVert C' v ↔ v ∈ L')
    {va vb : ℕ} (γ : Γ.adj.Walk va vb) (hγp : γ.IsPath)
    (hva : Γ.OnCycleVert C' va) (hvb : Γ.OnCycleVert C' vb)
    (hγ_int : ∀ x ∈ γ.support.tail.dropLast, ¬ Γ.OnCycleVert C' x)
    (hw_in : ∃ w ∈ γ.support, Γ.InStrictInner C' w) :
    ∀ e ∈ γ.edges, ¬ PlaneGraph.vCycleHasEdge L' e ∧
      ∀ z : Fin Γ.map.F, Γ.flagOfEdge e z → Γ.InsideFlag C' z := by
  rcases hw_in with ⟨w_in, hw_γ, hw_in⟩
  have h0 := walk_support_zero' γ; have hL := walk_support_last' γ
  have hnd := List.nodup_iff_injective_getElem.mp hγp.support_nodup
  obtain ⟨kw, hkw, hw_eq⟩ := List.mem_iff_getElem.mp hw_γ
  have hkw_le : kw ≤ γ.length := by rw [SimpleGraph.Walk.length_support] at hkw; omega
  have hkw0 : 0 < kw := Nat.pos_of_ne_zero fun h => by
    subst h; exact hw_in.2.1 (by rw [← hw_eq, h0]; exact hva)
  have hkwL : kw < γ.length := Nat.lt_of_le_of_ne hkw_le fun h => by
    subst h; exact hw_in.2.1 (by rw [← hw_eq, hL]; exact hvb)
  have hγ_int_in : ∀ (k : ℕ) (hk : k ≤ γ.length), 0 < k → k < γ.length →
      Γ.InStrictInner C' (γ.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    intro k hk hk0 hkL
    let lo := min k kw; let hi := max k kw
    set sl' := walkSlice γ lo hi min_le_max (max_le hk hkw_le)
    have hsl'_av : ∀ z ∈ sl'.2.2.support, ¬ Γ.OnCycleVert C' z := by
      intro z hz
      obtain ⟨m, hm, hm1, hm2, rfl⟩ :=
        (mem_walkSlice_support_iff γ lo hi min_le_max (max_le hk hkw_le) z).mp hz
      have hne1 : γ.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠ va := fun h => by
        have := Fin.mk.inj (hnd (a₁ := ⟨m, by rw [SimpleGraph.Walk.length_support]; omega⟩)
          (a₂ := ⟨0, by rw [SimpleGraph.Walk.length_support]; omega⟩) (h.trans h0.symm)); omega
      have hne2 : γ.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠ vb := fun h => by
        have := Fin.mk.inj (hnd (a₁ := ⟨m, by rw [SimpleGraph.Walk.length_support]; omega⟩)
          (a₂ := ⟨γ.length, by rw [SimpleGraph.Walk.length_support]; omega⟩) (h.trans hL.symm)); omega
      exact hγ_int _ ((walk_mem_tail_dropLast_iff_ne γ hγp).mpr ⟨List.getElem_mem _, hne1, hne2⟩)
    have hiff := Γ.inStrictInner_iff_of_walk_avoiding hC'.1 sl'.2.2 hsl'_av
    have hfst := walkSlice_fst γ lo hi min_le_max (max_le hk hkw_le)
    have hsnd := walkSlice_snd γ lo hi min_le_max (max_le hk hkw_le)
    have hiff0 : Γ.InStrictInner C' (γ.support[lo]'(by rw [SimpleGraph.Walk.length_support]; omega)) ↔
        Γ.InStrictInner C' (γ.support[hi]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
      dsimp only [sl'] at hiff
      simpa only [hfst, hsnd] using hiff
    by_cases hle : k ≤ kw
    · have hlo : lo = k := Nat.min_eq_left hle
      have hhi : hi = kw := Nat.max_eq_right hle
      have hiff' : Γ.InStrictInner C' (γ.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) ↔
          Γ.InStrictInner C' (γ.support[kw]'hkw) := by simpa only [hlo, hhi] using hiff0
      exact hiff'.mpr (hw_eq.symm ▸ hw_in)
    · have hlo : lo = kw := Nat.min_eq_right (by omega)
      have hhi : hi = k := Nat.max_eq_left (by omega)
      have hiff' : Γ.InStrictInner C' (γ.support[kw]'hkw) ↔
          Γ.InStrictInner C' (γ.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
        simpa only [hlo, hhi] using hiff0
      exact hiff'.mp (hw_eq.symm ▸ hw_in)
  intro e he
  have hedge_idx : ∀ {u v : ℕ} (w : Γ.adj.Walk u v) (e' : Sym2 ℕ), e' ∈ w.edges →
      ∃ (k : ℕ) (hk : k < w.length),
        e' = s(w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega),
               w.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    intro u v w e'
    induction w with
    | nil => simp
    | @cons a b d hab rest ih =>
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
      rintro (rfl | hrest)
      · exact ⟨0, by simp, by simp [walk_support_zero' rest]⟩
      · obtain ⟨k, hk, rfl⟩ := ih hrest; exact ⟨k + 1, by simp; omega, rfl⟩
  obtain ⟨k, hk, rfl⟩ := hedge_idx γ e he
  have hin_pt : ∃ u v, s(γ.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega),
      γ.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) = s(u, v) ∧
      Γ.InStrictInner C' u := by
    by_cases hk0 : 0 < k
    · exact ⟨_, _, rfl, hγ_int_in k (by omega) hk0 hk⟩
    · exact ⟨_, _, Sym2.eq_swap, hγ_int_in (k + 1) (by omega) (by omega) (by omega)⟩
  obtain ⟨u, v, huv_eq, hu_in⟩ := hin_pt
  constructor
  · rintro ⟨i, hi, heL⟩
    have heq := huv_eq.symm.trans heL
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hu_in.2.1 ((hC'on _).mpr (List.getElem_mem hi))
    · exact hu_in.2.1 ((hC'on _).mpr (List.getElem_mem (Nat.mod_lt (i + 1) (by omega))))
  · rintro z ⟨hreal_z, a, b, ha, hb, hab_eq⟩
    have heq := huv_eq.symm.trans hab_eq
    rw [Sym2.eq_iff] at heq
    have hdisj_ab : (Γ.map.lab z = some u ∧ Γ.map.lab (Γ.map.t0 z) = some v) ∨
        (Γ.map.lab z = some v ∧ Γ.map.lab (Γ.map.t0 z) = some u) := by
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hb⟩
    exact (Γ.insideFlag_of_endpoint_inStrictInner hC'.1 hu_in hreal_z hdisj_ab).2

private theorem strip_rightC_in {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (hq : 3 ≤ q) (c_L : Fin q) (hcL0 : 0 < c_L.1) (hcL1 : c_L.1 + 1 < q)
    {C_amb RightC LeftC : List (Fin Γ.map.F)} {L_amb L_R L_L : List ℕ}
    {vTL vBL : ℕ} {γL : Γ.adj.Walk vTL vBL}
    {i_TL i_BL : ℕ} (hi_TL : i_TL < L_amb.length) (hi_BL : i_BL < L_amb.length)
    (hL_amb : Γ.IsVertexCycle L_amb) (hC_real : Γ.IsRealCycle C_amb)
    (hCamb_len : C_amb.length = L_amb.length)
    (hCamb_lab : ∀ (i : ℕ) (hi : i < L_amb.length), Γ.map.lab (C_amb[i]'(hCamb_len.symm ▸ hi)) = some (L_amb[i]'hi))
    (hCamb_on : ∀ v, Γ.OnCycleVert C_amb v ↔ v ∈ L_amb)
    (hRC_real : Γ.IsRealCycle RightC) (hLC_real : Γ.IsRealCycle LeftC)
    (hRC_on : ∀ v, Γ.OnCycleVert RightC v ↔ v ∈ L_R)
    (hLC_on : ∀ v, Γ.OnCycleVert LeftC v ↔ v ∈ L_L)
    (hLR_sub : ∀ v, v ∈ L_R → v ∈ L_amb ∨ v ∈ γL.support)
    (hLL_sub : ∀ v, v ∈ L_L → v ∈ L_amb ∨ v ∈ γL.support)
    (hLL_mem : ∀ v, v ∈ L_L ↔ (∃ (k : ℕ) (hk : k < L_amb.length), (k ≤ i_TL ∨ i_BL ≤ k) ∧ v = L_amb[k]'hk) ∨ v ∈ γL.support)
    (hsubL : ∀ z, Γ.InsideFlag LeftC z → Γ.InsideFlag C_amb z)
    (hcov1 : ∀ z, Γ.InsideFlag C_amb z → Γ.InsideFlag RightC z ∨ Γ.InsideFlag LeftC z)
    (hγL_col : ∀ z ∈ γL.support, ∃ r : Fin (q + 4), 1 ≤ r.1 ∧ r.1 ≤ q + 2 ∧ z ∈ W.ambient.cell r ⟨c_L.1 + 2, by omega⟩)
    (per : List (Fin (q + 4) × Fin (q + 4))) (hper_len' : per.length = 4 * (q + 1))
    (hpR_mem : (⟨3, by omega⟩, ⟨q + 2, by omega⟩) ∈ per)
    (hper_top : per[c_L.1 + 1]'(by omega) = (⟨1, by omega⟩, ⟨c_L.1 + 2, by omega⟩))
    (hper_bot : per[2 * (q + 1) + (q + 1 - (c_L.1 + 1))]'(by omega) = (⟨q + 2, by omega⟩, ⟨c_L.1 + 2, by omega⟩))
    (hpR_idx : per[(q + 1) + 2]'(by omega) = (⟨3, by omega⟩, ⟨q + 2, by omega⟩))
    (hC_hit : ∀ p ∈ per, ∃ v ∈ W.ambient.cell p.1 p.2, Γ.OnCycleVert C_amb v)
    (hC_mono : ∀ (p₁ p₂ : ℕ) (hp₁ : p₁ < per.length) (hp₂ : p₂ < per.length),
      p₁ < p₂ → ∀ (i₁ i₂ : ℕ) (hi₁ : i₁ < C_amb.length) (hi₂ : i₂ < C_amb.length) (v₁ v₂ : ℕ),
        Γ.map.lab (C_amb[i₁]'hi₁) = some v₁ → v₁ ∈ W.ambient.cell (per[p₁]'hp₁).1 (per[p₁]'hp₁).2 →
        Γ.map.lab (C_amb[i₂]'hi₂) = some v₂ → v₂ ∈ W.ambient.cell (per[p₂]'hp₂).1 (per[p₂]'hp₂).2 →
        i₁ < i₂)
    (hC_in : ∀ (r c' : Fin (q + 4)), 1 < r.1 → r.1 < q + 2 → 1 < c'.1 → c'.1 < q + 2 →
      ∀ v ∈ W.ambient.cell r c', Γ.InStrictInner C_amb v)
    (hvTL_eq : L_amb[i_TL]'hi_TL = vTL) (hvBL_eq : L_amb[i_BL]'hi_BL = vBL)
    (hvTL_cell : vTL ∈ W.ambient.cell ⟨1, by omega⟩ ⟨c_L.1 + 2, by omega⟩)
    (hvBL_cell : vBL ∈ W.ambient.cell ⟨q + 2, by omega⟩ ⟨c_L.1 + 2, by omega⟩) :
    ∀ (r c' : Fin q), 0 < r.1 → r.1 + 1 < q → c_L.1 < c'.1 →
      ∀ v ∈ W.cell r c', Γ.InStrictInner RightC v := by
  classical
  have hnot_on : ∀ (r c' : Fin q), 0 < r.1 → r.1 + 1 < q → c_L.1 < c'.1 →
      ∀ v ∈ W.cell r c', ¬ Γ.OnCycleVert LeftC v ∧ ¬ Γ.OnCycleVert RightC v ∧ Γ.InStrictInner C_amb v := by
    intro r c' hr1 hr2 hgt v hv
    have hvin := hC_in ⟨r.1 + 2, by omega⟩ ⟨c'.1 + 2, by omega⟩ (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) v hv
    have hnot_amb : v ∉ L_amb := fun h => hvin.2.1 ((hCamb_on v).mpr h)
    have hnot_γ : v ∉ γL.support := fun h => by
      obtain ⟨r', _, _, hr'⟩ := hγL_col v h
      exact ambient_cell_disj_col W (by dsimp only; omega) hv hr'
    exact ⟨fun h => (hLL_sub v ((hLC_on v).mp h)).elim hnot_amb hnot_γ,
      fun h => (hLR_sub v ((hRC_on v).mp h)).elim hnot_amb hnot_γ, hvin⟩
  obtain ⟨v_R0, hvR0⟩ := W.cell_nonempty ⟨1, by omega⟩ ⟨q - 1, by omega⟩
  have hvR0_amb : v_R0 ∈ W.ambient.cell ⟨3, by omega⟩ ⟨q + 1, by omega⟩ := by
    dsimp only [Workspace.cell] at hvR0; convert hvR0 using 2; exact Fin.ext (by dsimp only; omega)
  let p_right : Fin (q + 4) × Fin (q + 4) := (⟨3, by omega⟩, ⟨q + 2, by omega⟩)
  obtain ⟨B_R, w_R, hvR0_B, hBR_sub, hBR_av, hBR_conn, hwR_cell, hwR_C, hBR_adj⟩ :=
    W.ambient.exists_bridge_to_cycle (p₀ := p_right) (p₁ := (⟨3, by omega⟩, ⟨q + 1, by omega⟩))
      (by dsimp only [CellGridAdj, p_right]; omega) (hC_hit p_right hpR_mem)
      (fun z hz => (hC_in ⟨3, by omega⟩ ⟨q + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega) (by dsimp only; omega) z hz).2.1) hvR0_amb
  obtain ⟨i_R, hi_R, hwR_eq⟩ := List.mem_iff_getElem.mp ((hCamb_on w_R).mp hwR_C)
  have hi_TL_R : i_TL < i_R := hC_mono (c_L.1 + 1) ((q + 1) + 2) (by omega) (by omega) (by omega)
    i_TL i_R (hCamb_len.symm ▸ hi_TL) (hCamb_len.symm ▸ hi_R) vTL w_R
    (by rw [hCamb_lab i_TL hi_TL, hvTL_eq]) (by rw [hper_top]; exact hvTL_cell)
    (by rw [hCamb_lab i_R hi_R, hwR_eq]) (by rw [hpR_idx]; exact hwR_cell)
  have hi_R_BL : i_R < i_BL := hC_mono ((q + 1) + 2) (2 * (q + 1) + (q + 1 - (c_L.1 + 1))) (by omega) (by omega) (by omega)
    i_R i_BL (hCamb_len.symm ▸ hi_R) (hCamb_len.symm ▸ hi_BL) w_R vBL
    (by rw [hCamb_lab i_R hi_R, hwR_eq]) (by rw [hpR_idx]; exact hwR_cell)
    (by rw [hCamb_lab i_BL hi_BL, hvBL_eq]) (by rw [hper_bot]; exact hvBL_cell)
  have hwR_not_LL : w_R ∉ L_L := by
    intro h
    rcases (hLL_mem w_R).mp h with ⟨k, hk, hkrng, heq⟩ | hγw
    · have hnd := List.nodup_iff_injective_getElem.mp hL_amb.2.1
      have := Fin.mk.inj (hnd (a₁ := ⟨i_R, hi_R⟩) (a₂ := ⟨k, hk⟩) (hwR_eq.trans heq)); omega
    · obtain ⟨r', _, _, hr'⟩ := hγL_col w_R hγw
      exact ambient_cell_disj_col W (by dsimp only [p_right]; omega) hwR_cell hr'
  have hvR0_in : Γ.InStrictInner RightC v_R0 := by
    have hinfo := hnot_on ⟨1, by omega⟩ ⟨q - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) v_R0 hvR0
    rcases hinfo.2.2 with ⟨hv_node, _, x, hlabx, hinx⟩
    rcases hcov1 x hinx with hR | hL
    · exact ⟨hv_node, hinfo.2.1, x, hlabx, hR⟩
    · exfalso
      have hvL_in : Γ.InStrictInner LeftC v_R0 := ⟨hv_node, hinfo.1, x, hlabx, hL⟩
      rcases hBR_adj with ⟨bR, hbRB, hbR_adj⟩
      obtain ⟨wk, hwk⟩ := hBR_conn v_R0 hvR0_B bR hbRB
      have hLC_av : ∀ z ∈ B_R, ¬ Γ.OnCycleVert LeftC z := fun z hz hzC => by
        rcases hLL_sub z ((hLC_on z).mp hzC) with hzL | hzγ
        · exact hBR_av z hz ((hCamb_on z).mpr hzL)
        · obtain ⟨r', _, _, hr'⟩ := hγL_col z hzγ
          rcases hBR_sub z hz with h1 | h2
          · exact ambient_cell_disj_col W (by dsimp only; omega) h1 hr'
          · exact ambient_cell_disj_col W (by dsimp only [p_right]; omega) h2 hr'
      have hbR_in := (Γ.inStrictInner_iff_of_walk_avoiding hLC_real.1 wk (fun z hz => hLC_av z (hwk z hz))).mp hvL_in
      rcases Γ.adj_closedInner_of_strictInner hLC_real.1 hbR_in hbR_adj with hon | hstr
      · exact hwR_not_LL ((hLC_on w_R).mp hon)
      · rcases hwR_C with ⟨c0, hc0, hlc0⟩
        have htwo := Map.cycle_two_sides Γ.map_valid.1.1 Γ.map_sphere hC_real.1
        rcases htwo.2.2 c0 hc0 Γ.outerFace with hout | hout
        · exact hsubL c0 (Γ.inStrictInner_forall hLC_real.1 hstr hlc0) hout
        · exact hsubL (Γ.map.t2 c0) (Γ.inStrictInner_forall hLC_real.1 hstr ((Γ.map_valid.1.2.1 c0).2.trans hlc0)) hout
  let RBox : Fin (q + 4) × Fin (q + 4) → Prop :=
    fun p => 3 ≤ p.1.1 ∧ p.1.1 ≤ q ∧ c_L.1 + 3 ≤ p.2.1 ∧ p.2.1 ≤ q + 1
  have hRB_conn := W.ambient.cellUnion_connected RBox (gridRect_connected 3 q (c_L.1 + 3) (q + 1) RBox (fun _ => Iff.rfl))
  intro r c' hr1 hr2 hgt v hv
  obtain ⟨wk, hwk⟩ := hRB_conn v_R0 ⟨(⟨3, by omega⟩, ⟨q + 1, by omega⟩), by dsimp only [RBox]; omega, hvR0_amb⟩
    v ⟨(⟨r.1 + 2, by omega⟩, ⟨c'.1 + 2, by omega⟩), by dsimp only [RBox]; omega, hv⟩
  exact (Γ.inStrictInner_iff_of_walk_avoiding hRC_real.1 wk fun z hz => by
    obtain ⟨p, hp, hzp⟩ := hwk z hz
    exact (hnot_on ⟨p.1.1 - 2, by dsimp only [RBox] at hp; omega⟩ ⟨p.2.1 - 2, by dsimp only [RBox] at hp; omega⟩
      (by dsimp only [RBox] at hp ⊢; omega) (by dsimp only [RBox] at hp ⊢; omega) (by dsimp only [RBox] at hp ⊢; omega) z
      (by dsimp only [Workspace.cell]; convert hzp using 2 <;> exact Fin.ext (by dsimp only [RBox] at hp ⊢; omega))).2.1).mp hvR0_in

private theorem strip_D_in_strip {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (hq : 3 ≤ q) (c_L c_R : Fin q) (hLR : c_L.1 + 1 < c_R.1) (hcR1 : c_R.1 + 1 < q)
    {C_amb RightC OutR D : List (Fin Γ.map.F)} {L_amb L_R L_outR L_D : List ℕ}
    {vTL vBL vTR vBR : ℕ} {γL : Γ.adj.Walk vTL vBL} {γR : Γ.adj.Walk vTR vBR}
    {i_TL i_TR i_BR i_BL : ℕ} (hi_TL : i_TL < L_amb.length) (hi_TR : i_TR < L_amb.length)
    (hi_TL_TR : i_TL < i_TR) (hi_TR_BR : i_TR < i_BR) (hi_BR_BL : i_BR < i_BL) (hi_BL : i_BL < L_amb.length)
    (hL_amb : Γ.IsVertexCycle L_amb) (hC_real : Γ.IsRealCycle C_amb)
    (hCamb_len : C_amb.length = L_amb.length)
    (hCamb_lab : ∀ (i : ℕ) (hi : i < L_amb.length), Γ.map.lab (C_amb[i]'(hCamb_len.symm ▸ hi)) = some (L_amb[i]'hi))
    (hCamb_on : ∀ v, Γ.OnCycleVert C_amb v ↔ v ∈ L_amb)
    (hOutR_real : Γ.IsRealCycle OutR) (hD_real : Γ.IsRealCycle D)
    (hOutR_on : ∀ v, Γ.OnCycleVert OutR v ↔ v ∈ L_outR)
    (hD_on : ∀ v, Γ.OnCycleVert D v ↔ v ∈ L_D)
    (hLoutR_sub : ∀ v, v ∈ L_outR → v ∈ L_amb ∨ v ∈ γL.support ∨ v ∈ γR.support)
    (hLD_sub : ∀ v, v ∈ L_D → v ∈ L_amb ∨ v ∈ γL.support ∨ v ∈ γR.support)
    (hLR_len : L_R.length = (i_BL - i_TL) + γL.length)
    (hLoutR_mem : ∀ v, v ∈ L_outR ↔
      (∃ (k : ℕ) (_ : k ≤ i_BR - i_TL), i_TR - i_TL ≤ k ∧ v = L_R[k]'(by
        have : i_BR - i_TL < L_R.length := by omega
        omega)) ∨ v ∈ γR.support)
    (hLR_get1 : ∀ (i : ℕ) (hi : i < i_BL - i_TL), L_R[i]'(by omega) = L_amb[i_TL + i]'(by omega))
    (hsubR : ∀ z, Γ.InsideFlag RightC z → Γ.InsideFlag C_amb z)
    (hsubOutR : ∀ z, Γ.InsideFlag OutR z → Γ.InsideFlag RightC z)
    (hcov2 : ∀ z, Γ.InsideFlag RightC z → Γ.InsideFlag OutR z ∨ Γ.InsideFlag D z)
    (hγL_col : ∀ z ∈ γL.support, ∃ r : Fin (q + 4), 1 ≤ r.1 ∧ r.1 ≤ q + 2 ∧ z ∈ W.ambient.cell r ⟨c_L.1 + 2, by omega⟩)
    (hγR_col : ∀ z ∈ γR.support, ∃ r : Fin (q + 4), 1 ≤ r.1 ∧ r.1 ≤ q + 2 ∧ z ∈ W.ambient.cell r ⟨c_R.1 + 2, by omega⟩)
    (per : List (Fin (q + 4) × Fin (q + 4))) (hper_len' : per.length = 4 * (q + 1))
    (hpM_mem : (⟨1, by omega⟩, ⟨c_L.1 + 3, by omega⟩) ∈ per)
    (hper_top : ∀ (c : Fin q), per[c.1 + 1]'(by omega) = (⟨1, by omega⟩, ⟨c.1 + 2, by omega⟩))
    (hC_hit : ∀ p ∈ per, ∃ v ∈ W.ambient.cell p.1 p.2, Γ.OnCycleVert C_amb v)
    (hC_mono : ∀ (p₁ p₂ : ℕ) (hp₁ : p₁ < per.length) (hp₂ : p₂ < per.length),
      p₁ < p₂ → ∀ (i₁ i₂ : ℕ) (hi₁ : i₁ < C_amb.length) (hi₂ : i₂ < C_amb.length) (v₁ v₂ : ℕ),
        Γ.map.lab (C_amb[i₁]'hi₁) = some v₁ → v₁ ∈ W.ambient.cell (per[p₁]'hp₁).1 (per[p₁]'hp₁).2 →
        Γ.map.lab (C_amb[i₂]'hi₂) = some v₂ → v₂ ∈ W.ambient.cell (per[p₂]'hp₂).1 (per[p₂]'hp₂).2 →
        i₁ < i₂)
    (hC_in : ∀ (r c' : Fin (q + 4)), 1 < r.1 → r.1 < q + 2 → 1 < c'.1 → c'.1 < q + 2 →
      ∀ v ∈ W.ambient.cell r c', Γ.InStrictInner C_amb v)
    (hRightC_in : ∀ (r c' : Fin q), 0 < r.1 → r.1 + 1 < q → c_L.1 < c'.1 →
      ∀ v ∈ W.cell r c', Γ.InStrictInner RightC v)
    (hvTL_eq : L_amb[i_TL]'hi_TL = vTL) (hvTR_eq : L_amb[i_TR]'hi_TR = vTR)
    (hvTL_cell : vTL ∈ W.ambient.cell ⟨1, by omega⟩ ⟨c_L.1 + 2, by omega⟩)
    (hvTR_cell : vTR ∈ W.ambient.cell ⟨1, by omega⟩ ⟨c_R.1 + 2, by omega⟩) :
    ∀ (r c' : Fin q), 0 < r.1 → r.1 + 1 < q → c_L.1 < c'.1 → c'.1 < c_R.1 →
      ∀ v ∈ W.cell r c', Γ.InStrictInner D v := by
  classical
  have hnot_on_2 : ∀ (r c' : Fin q), 0 < r.1 → r.1 + 1 < q → c_L.1 < c'.1 → c'.1 < c_R.1 →
      ∀ v ∈ W.cell r c', ¬ Γ.OnCycleVert OutR v ∧ ¬ Γ.OnCycleVert D v ∧ Γ.InStrictInner RightC v := by
    intro r c' hr1 hr2 h1 h2 v hv
    have hvin := hRightC_in r c' hr1 hr2 h1 v hv
    have hvin_amb := hC_in ⟨r.1 + 2, by omega⟩ ⟨c'.1 + 2, by omega⟩ (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) v hv
    have hnot_amb : v ∉ L_amb := fun h => hvin_amb.2.1 ((hCamb_on v).mpr h)
    have hnot_γL : v ∉ γL.support := fun h => by
      obtain ⟨r', _, _, hr'⟩ := hγL_col v h
      exact ambient_cell_disj_col W (by dsimp only; omega) hv hr'
    have hnot_γR : v ∉ γR.support := fun h => by
      obtain ⟨r', _, _, hr'⟩ := hγR_col v h
      exact ambient_cell_disj_col W (by dsimp only; omega) hv hr'
    exact ⟨fun h => by rcases hLoutR_sub v ((hOutR_on v).mp h) with h' | h' | h'; exact hnot_amb h'; exact hnot_γL h'; exact hnot_γR h',
      fun h => by rcases hLD_sub v ((hD_on v).mp h) with h' | h' | h'; exact hnot_amb h'; exact hnot_γL h'; exact hnot_γR h',
      hvin⟩
  obtain ⟨v_mid, hv_mid⟩ := W.cell_nonempty ⟨1, by omega⟩ ⟨c_L.1 + 1, by omega⟩
  let c_mid : Fin q := ⟨c_L.1 + 1, by omega⟩
  let p_mid : Fin (q + 4) × Fin (q + 4) := (⟨1, by omega⟩, ⟨c_mid.1 + 2, by omega⟩)
  have hpM_mem' : p_mid ∈ per := by
    have : p_mid = (⟨1, by omega⟩, ⟨c_L.1 + 3, by omega⟩) := Prod.ext rfl (Fin.ext rfl)
    rwa [this]
  obtain ⟨v_mid2, hv_mid2⟩ := W.ambient.cell_nonempty ⟨2, by omega⟩ ⟨c_mid.1 + 2, by omega⟩
  obtain ⟨B_M, w_M, hvM2_B, hBM_sub, hBM_av, hBM_conn, hwM_cell, hwM_C, hBM_adj⟩ :=
    W.ambient.exists_bridge_to_cycle (p₀ := p_mid) (p₁ := (⟨2, by omega⟩, ⟨c_mid.1 + 2, by omega⟩))
      (by dsimp only [CellGridAdj, p_mid]; omega) (hC_hit p_mid hpM_mem')
      (fun z hz => (hC_in ⟨2, by omega⟩ ⟨c_mid.1 + 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega) (by dsimp only; omega) z hz).2.1) hv_mid2
  obtain ⟨i_M, hi_M, hwM_eq⟩ := List.mem_iff_getElem.mp ((hCamb_on w_M).mp hwM_C)
  have hi_TL_M : i_TL < i_M := hC_mono (c_L.1 + 1) (c_mid.1 + 1) (by omega) (by omega) (by dsimp only [c_mid]; omega)
    i_TL i_M (hCamb_len.symm ▸ hi_TL) (hCamb_len.symm ▸ hi_M) vTL w_M
    (by rw [hCamb_lab i_TL hi_TL, hvTL_eq]) (by rw [hper_top c_L]; exact hvTL_cell)
    (by rw [hCamb_lab i_M hi_M, hwM_eq]) (by rw [hper_top c_mid]; exact hwM_cell)
  have hi_M_TR : i_M < i_TR := hC_mono (c_mid.1 + 1) (c_R.1 + 1) (by omega) (by omega) (by dsimp only [c_mid]; omega)
    i_M i_TR (hCamb_len.symm ▸ hi_M) (hCamb_len.symm ▸ hi_TR) w_M vTR
    (by rw [hCamb_lab i_M hi_M, hwM_eq]) (by rw [hper_top c_mid]; exact hwM_cell)
    (by rw [hCamb_lab i_TR hi_TR, hvTR_eq]) (by rw [hper_top c_R]; exact hvTR_cell)
  have hwM_not_OutR : w_M ∉ L_outR := by
    intro h
    rcases (hLoutR_mem w_M).mp h with ⟨k, hk2, hk1, heq⟩ | hγw
    · have hLR_k : L_R[k]'(by omega) = L_amb[i_TL + k]'(by omega) := hLR_get1 k (by omega)
      have hnd := List.nodup_iff_injective_getElem.mp hL_amb.2.1
      have := Fin.mk.inj (hnd (a₁ := ⟨i_M, hi_M⟩) (a₂ := ⟨i_TL + k, by omega⟩) (hwM_eq.trans (heq.trans hLR_k)))
      omega
    · obtain ⟨r', _, _, hr'⟩ := hγR_col w_M hγw
      exact ambient_cell_disj_col W (by dsimp only [p_mid, c_mid]; omega) hwM_cell hr'
  have hOutR_av_col : ∀ z, (z ∈ W.ambient.cell ⟨3, by omega⟩ ⟨c_mid.1 + 2, by omega⟩ ∨
      z ∈ W.ambient.cell ⟨2, by omega⟩ ⟨c_mid.1 + 2, by omega⟩ ∨
      (z ∈ W.ambient.cell p_mid.1 p_mid.2 ∧ ¬ Γ.OnCycleVert C_amb z)) →
      ¬ Γ.OnCycleVert OutR z := by
    intro z hz hzO
    rcases hLoutR_sub z ((hOutR_on z).mp hzO) with hzL | hzγL | hzγR
    · rcases hz with h1 | h2 | ⟨_, h3⟩
      · exact (hC_in ⟨3, by omega⟩ ⟨c_mid.1 + 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only [c_mid]; omega) (by dsimp only [c_mid]; omega) z h1).2.1 ((hCamb_on z).mpr hzL)
      · exact (hC_in ⟨2, by omega⟩ ⟨c_mid.1 + 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only [c_mid]; omega) (by dsimp only [c_mid]; omega) z h2).2.1 ((hCamb_on z).mpr hzL)
      · exact h3 ((hCamb_on z).mpr hzL)
    · obtain ⟨r', _, _, hr'⟩ := hγL_col z hzγL
      have hne_cmL : c_mid.1 + 2 ≠ c_L.1 + 2 := by dsimp only [c_mid]; omega
      rcases hz with h1 | h2 | ⟨h3, _⟩
      · exact ambient_cell_disj_col W hne_cmL h1 hr'
      · exact ambient_cell_disj_col W hne_cmL h2 hr'
      · exact ambient_cell_disj_col W (by dsimp only [p_mid, c_mid]; omega) h3 hr'
    · obtain ⟨r', _, _, hr'⟩ := hγR_col z hzγR
      have hne_cmR : c_mid.1 + 2 ≠ c_R.1 + 2 := by dsimp only [c_mid]; omega
      rcases hz with h1 | h2 | ⟨h3, _⟩
      · exact ambient_cell_disj_col W hne_cmR h1 hr'
      · exact ambient_cell_disj_col W hne_cmR h2 hr'
      · exact ambient_cell_disj_col W (by dsimp only [p_mid, c_mid]; omega) h3 hr'
  have hv_mid_in_D : Γ.InStrictInner D v_mid := by
    have hinfo := hnot_on_2 ⟨1, by omega⟩ c_mid (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only [c_mid]; omega) (by dsimp only [c_mid]; omega) v_mid hv_mid
    rcases hinfo.2.2 with ⟨hv_node, _, x, hlabx, hinx⟩
    rcases hcov2 x hinx with hO | hD
    · exfalso
      have hvO : Γ.InStrictInner OutR v_mid := ⟨hv_node, hinfo.1, x, hlabx, hO⟩
      let P23 : Fin (q + 4) × Fin (q + 4) → Prop :=
        fun p => 2 ≤ p.1.1 ∧ p.1.1 ≤ 3 ∧ c_mid.1 + 2 ≤ p.2.1 ∧ p.2.1 ≤ c_mid.1 + 2
      have h23_conn := W.ambient.cellUnion_connected P23
        (gridRect_connected 2 3 (c_mid.1 + 2) (c_mid.1 + 2) P23 (fun _ => Iff.rfl))
      obtain ⟨wk1, hwk1⟩ := h23_conn v_mid ⟨(⟨3, by omega⟩, ⟨c_mid.1 + 2, by omega⟩), by dsimp only [P23]; omega, hv_mid⟩
        v_mid2 ⟨(⟨2, by omega⟩, ⟨c_mid.1 + 2, by omega⟩), by dsimp only [P23]; omega, hv_mid2⟩
      have hvM2_in : Γ.InStrictInner OutR v_mid2 :=
        (Γ.inStrictInner_iff_of_walk_avoiding hOutR_real.1 wk1 fun z hz => by
          obtain ⟨p, hp, hzp⟩ := hwk1 z hz
          apply hOutR_av_col z
          have hp2 : p.2 = ⟨c_mid.1 + 2, by omega⟩ := Fin.ext (by dsimp only [P23] at hp ⊢; omega)
          by_cases hr3 : p.1.1 = 3
          · left; convert hzp using 2; exact Fin.ext (by dsimp only; omega); exact hp2.symm
          · right; left; convert hzp using 2; exact Fin.ext (by dsimp only [P23] at hp ⊢; omega); exact hp2.symm).mp hvO
      rcases hBM_adj with ⟨bM, hbMB, hbM_adj⟩
      obtain ⟨wk2, hwk2⟩ := hBM_conn v_mid2 hvM2_B bM hbMB
      have hbM_in : Γ.InStrictInner OutR bM :=
        (Γ.inStrictInner_iff_of_walk_avoiding hOutR_real.1 wk2 fun z hz => by
          have hzB := hwk2 z hz
          apply hOutR_av_col z
          rcases hBM_sub z hzB with h1 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ⟨h2, hBM_av z hzB⟩)).mp hvM2_in
      rcases Γ.adj_closedInner_of_strictInner hOutR_real.1 hbM_in hbM_adj with hon | hstr
      · exact hwM_not_OutR ((hOutR_on w_M).mp hon)
      · rcases hwM_C with ⟨c0, hc0, hlc0⟩
        have htwo := Map.cycle_two_sides Γ.map_valid.1.1 Γ.map_sphere hC_real.1
        rcases htwo.2.2 c0 hc0 Γ.outerFace with hout | hout
        · exact hsubR c0 (hsubOutR c0 (Γ.inStrictInner_forall hOutR_real.1 hstr hlc0)) hout
        · exact hsubR (Γ.map.t2 c0) (hsubOutR (Γ.map.t2 c0) (Γ.inStrictInner_forall hOutR_real.1 hstr ((Γ.map_valid.1.2.1 c0).2.trans hlc0))) hout
    · exact ⟨hv_node, hinfo.2.1, x, hlabx, hD⟩
  let SBox : Fin (q + 4) × Fin (q + 4) → Prop :=
    fun p => 3 ≤ p.1.1 ∧ p.1.1 ≤ q ∧ c_L.1 + 3 ≤ p.2.1 ∧ p.2.1 ≤ c_R.1 + 1
  have hSB_conn := W.ambient.cellUnion_connected SBox
    (gridRect_connected 3 q (c_L.1 + 3) (c_R.1 + 1) SBox (fun _ => Iff.rfl))
  intro r c' hr1 hr2 h1 h2 v hv
  obtain ⟨wk, hwk⟩ := hSB_conn v_mid ⟨(⟨3, by omega⟩, ⟨c_mid.1 + 2, by omega⟩), by dsimp only [SBox, c_mid]; omega, hv_mid⟩
    v ⟨(⟨r.1 + 2, by omega⟩, ⟨c'.1 + 2, by omega⟩), by dsimp only [SBox]; omega, hv⟩
  exact (Γ.inStrictInner_iff_of_walk_avoiding hD_real.1 wk fun z hz => by
    obtain ⟨p, hp, hzp⟩ := hwk z hz
    exact (hnot_on_2 ⟨p.1.1 - 2, by dsimp only [SBox] at hp; omega⟩ ⟨p.2.1 - 2, by dsimp only [SBox] at hp; omega⟩
      (by dsimp only [SBox] at hp ⊢; omega) (by dsimp only [SBox] at hp ⊢; omega)
      (by dsimp only [SBox] at hp ⊢; omega) (by dsimp only [SBox] at hp ⊢; omega) z
      (by dsimp only [Workspace.cell]; convert hzp using 2 <;> exact Fin.ext (by dsimp only [SBox] at hp ⊢; omega))).2.1).mp hv_mid_in_D

/-! ## Step 4: Two-column strip cycle `exists_column_strip_cycle` -/

/-- Props for the first chord cut (`C_amb` split by `γL` into `RightC` and `LeftC`). -/
private structure StripFirstCutProps {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (c_L : Fin q) (L_amb : List ℕ) (C_amb : List (Fin Γ.map.F))
    (i_TL i_BL : ℕ) (hi_TL : i_TL < L_amb.length) (hi_BL : i_BL < L_amb.length)
    {vTL vBL : ℕ} (γL : Γ.adj.Walk vTL vBL)
    (L_R : List ℕ) (RightC : List (Fin Γ.map.F)) : Prop where
  hLR_cyc : Γ.IsVertexCycle L_R
  hRC_real : Γ.IsRealCycle RightC
  hRC_len : RightC.length = L_R.length
  hRC_lab : ∀ (i : ℕ) (hi : i < L_R.length), Γ.map.lab (RightC[i]'(hRC_len.symm ▸ hi)) = some (L_R[i]'hi)
  hRC_on : ∀ v, Γ.OnCycleVert RightC v ↔ v ∈ L_R
  hsubR : ∀ z, Γ.InsideFlag RightC z → Γ.InsideFlag C_amb z
  hLR_sub : ∀ v, v ∈ L_R → v ∈ L_amb ∨ v ∈ γL.support
  hLR_len : L_R.length = (i_BL - i_TL) + γL.length
  hLR_get1 : ∀ k (hk : k < i_BL - i_TL), L_R[k]'(by omega) = L_amb[i_TL + k]'(by omega)
  hLR_get2 : ∀ k (hk : k < γL.length),
    L_R[(i_BL - i_TL) + k]'(by omega) = γL.support[γL.length - k]'(by rw [SimpleGraph.Walk.length_support]; omega)
  hRightC_in : ∀ (r c' : Fin q), 0 < r.1 → r.1 + 1 < q → c_L.1 < c'.1 →
    ∀ v ∈ W.cell r c', Γ.InStrictInner RightC v

private theorem strip_first_cut {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (hq : 3 ≤ q) (c_L : Fin q) (hcL0 : 0 < c_L.1) (hcL1 : c_L.1 + 1 < q)
    {uL vL : ℕ} (P_L : Γ.adj.Walk uL vL) (hPL : W.IsOrientedColumn (by omega) c_L P_L)
    {L_amb : List ℕ} {C_amb : List (Fin Γ.map.F)}
    (hL_amb : Γ.IsVertexCycle L_amb) (hC_real : Γ.IsRealCycle C_amb)
    (hCamb_len : C_amb.length = L_amb.length)
    (hCamb_lab : ∀ (i : ℕ) (hi : i < L_amb.length), Γ.map.lab (C_amb[i]'(hCamb_len.symm ▸ hi)) = some (L_amb[i]'hi))
    (hCamb_on : ∀ v, Γ.OnCycleVert C_amb v ↔ v ∈ L_amb)
    (per : List (Fin (q + 4) × Fin (q + 4))) (hper_len : per.length = 4 * (q + 1))
    (hpR_mem : (⟨3, by omega⟩, ⟨q + 2, by omega⟩) ∈ per)
    (hper_top : per[c_L.1 + 1]'(by omega) = (⟨1, by omega⟩, ⟨c_L.1 + 2, by omega⟩))
    (hper_bot : per[2 * (q + 1) + (q + 1 - (c_L.1 + 1))]'(by omega) = (⟨q + 2, by omega⟩, ⟨c_L.1 + 2, by omega⟩))
    (hpR_idx : per[(q + 1) + 2]'(by omega) = (⟨3, by omega⟩, ⟨q + 2, by omega⟩))
    (hC_hit : ∀ p ∈ per, ∃ v ∈ W.ambient.cell p.1 p.2, Γ.OnCycleVert C_amb v)
    (hC_mono : ∀ (p₁ p₂ : ℕ) (hp1 : p₁ < per.length) (hp2 : p₂ < per.length), p₁ < p₂ →
      ∀ (i₁ i₂ : ℕ) (hi1 : i₁ < C_amb.length) (hi2 : i₂ < C_amb.length) (v₁ v₂ : ℕ),
        Γ.map.lab (C_amb[i₁]'hi1) = some v₁ → v₁ ∈ W.ambient.cell (per[p₁]'hp1).1 (per[p₁]'hp1).2 →
        Γ.map.lab (C_amb[i₂]'hi2) = some v₂ → v₂ ∈ W.ambient.cell (per[p₂]'hp2).1 (per[p₂]'hp2).2 → i₁ < i₂)
    (hC_in : ∀ (r c' : Fin (q + 4)), 1 < r.1 → r.1 < q + 2 → 1 < c'.1 → c'.1 < q + 2 →
      ∀ v ∈ W.ambient.cell r c', Γ.InStrictInner C_amb v)
    {vTL vBL : ℕ} (γL : Γ.adj.Walk vTL vBL)
    (hvTL_C : Γ.OnCycleVert C_amb vTL) (hvBL_C : Γ.OnCycleVert C_amb vBL)
    (hvTL_cell : vTL ∈ W.ambient.cell ⟨1, by omega⟩ ⟨c_L.1 + 2, by omega⟩)
    (hvBL_cell : vBL ∈ W.ambient.cell ⟨q + 2, by omega⟩ ⟨c_L.1 + 2, by omega⟩)
    (hγL_path : γL.IsPath)
    (hγL_int : ∀ x ∈ γL.support.tail.dropLast, ¬ Γ.OnCycleVert C_amb x)
    (hγL_col : ∀ v ∈ γL.support, ∃ (r : Fin (q + 4)), 1 ≤ r.1 ∧ r.1 ≤ q + 2 ∧ v ∈ W.ambient.cell r ⟨c_L.1 + 2, by omega⟩)
    (hPL_to_γ : ∀ v ∈ P_L.support, ∀ r : Fin q, 0 < r.1 → r.1 + 1 < q → v ∈ W.cell r c_L → v ∈ γL.support)
    {i_TL i_BL : ℕ} (hi_TL : i_TL < L_amb.length) (hi_BL : i_BL < L_amb.length) (hi_TL_BL : i_TL < i_BL)
    (hvTL_eq : L_amb[i_TL]'hi_TL = vTL) (hvBL_eq : L_amb[i_BL]'hi_BL = vBL) :
    ∃ L_R RightC, StripFirstCutProps W c_L L_amb C_amb i_TL i_BL hi_TL hi_BL γL L_R RightC := by
  have hγL_edges : ∀ e ∈ γL.edges, ¬ PlaneGraph.vCycleHasEdge L_amb e ∧
      ∀ z : Fin Γ.map.F, Γ.flagOfEdge e z → Γ.InsideFlag C_amb z := by
    obtain ⟨e', ⟨he'_mem, _, b', heq', _, hb'⟩, _⟩ := hPL.1.2.2 0 (by omega)
    have hb'_γ : b' ∈ γL.support :=
      hPL_to_γ b' (SimpleGraph.Walk.snd_mem_support_of_mem_edges P_L (heq' ▸ he'_mem))
        ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) hb'
    exact strip_chord_prep hC_real hCamb_on γL hγL_path hvTL_C hvBL_C hγL_int
      ⟨b', hb'_γ, hC_in ⟨3, by omega⟩ ⟨c_L.1 + 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega) (by dsimp only; omega) b' hb'⟩
  let γL' : Γ.adj.Walk (L_amb[i_TL]'hi_TL) (L_amb[i_BL]'hi_BL) := γL.copy hvTL_eq.symm hvBL_eq.symm
  obtain ⟨L_R, L_L, RightC, LeftC, hLR_cyc, _, hRC_real, hLC_real, ⟨hRC_len, hRC_lab⟩, _,
      hLR_mem, hLL_mem, hRC_on, hLC_on, hsubR, hsubL, hcov1, _, _, _, _, _,
      ⟨hLR_len, hLR_get1, hLR_get2⟩, _⟩ :=
    Γ.split_realCycle_by_chord hL_amb hC_real hCamb_len hCamb_lab hi_TL_BL hi_BL γL'
      (SimpleGraph.Walk.IsPath.mk' (by simpa [γL', SimpleGraph.Walk.support_copy] using hγL_path.support_nodup))
      (fun x hx => by rw [SimpleGraph.Walk.support_copy] at hx; exact fun hxL => hγL_int x hx ((hCamb_on x).mpr hxL))
      (fun e he => (hγL_edges e (by simpa [γL', SimpleGraph.Walk.edges_copy] using he)).1)
      (fun e he z hz => (hγL_edges e (by simpa [γL', SimpleGraph.Walk.edges_copy] using he)).2 z hz)
  have hγL'_supp : ∀ x, x ∈ γL'.support ↔ x ∈ γL.support := fun x => by simp [γL', SimpleGraph.Walk.support_copy]
  have hLR_sub : ∀ v, v ∈ L_R → v ∈ L_amb ∨ v ∈ γL.support := fun v hv => by
    rcases (hLR_mem v).mp hv with ⟨k, _, _, rfl⟩ | hγv
    · exact Or.inl (List.getElem_mem _)
    · exact Or.inr ((hγL'_supp v).mp hγv)
  have hLL_sub : ∀ v, v ∈ L_L → v ∈ L_amb ∨ v ∈ γL.support := fun v hv => by
    rcases (hLL_mem v).mp hv with ⟨k, hk, _, rfl⟩ | hγv
    · exact Or.inl (List.getElem_mem hk)
    · exact Or.inr ((hγL'_supp v).mp hγv)
  have hRightC_in := strip_rightC_in W hq c_L hcL0 hcL1 hi_TL hi_BL hL_amb hC_real hCamb_len hCamb_lab hCamb_on
    hRC_real hLC_real hRC_on hLC_on hLR_sub hLL_sub
    (fun v => (hLL_mem v).trans (or_congr_right (hγL'_supp v)))
    hsubL hcov1 hγL_col per hper_len hpR_mem hper_top hper_bot hpR_idx
    hC_hit hC_mono hC_in hvTL_eq hvBL_eq hvTL_cell hvBL_cell
  have hlen_eq : γL'.length = γL.length := SimpleGraph.Walk.length_copy _ _ _
  refine ⟨L_R, RightC, hLR_cyc, hRC_real, hRC_len, hRC_lab, hRC_on, hsubR, hLR_sub,
    hLR_len.trans (by rw [hlen_eq]), hLR_get1, fun k hk => ?_, hRightC_in⟩
  have h1 := hLR_get2 k (by omega)
  simp only [γL', SimpleGraph.Walk.support_copy, SimpleGraph.Walk.length_copy] at h1
  exact h1

/-- Props for the second chord cut (`RightC` split by `γR` into `OutR` and `D`). -/
private structure StripSecondCutProps {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (c_L c_R : Fin q) (L_amb : List ℕ) (i_TL i_TR i_BR i_BL : ℕ)
    {vTL vBL vTR vBR : ℕ} (γL : Γ.adj.Walk vTL vBL) (γR : Γ.adj.Walk vTR vBR)
    (L_D : List ℕ) (D : List (Fin Γ.map.F)) (M : ℕ) : Prop where
  hLD_cyc : Γ.IsVertexCycle L_D
  hD_real : Γ.IsRealCycle D
  hD_len : D.length = L_D.length
  hD_lab : ∀ (i : ℕ) (hi : i < L_D.length), Γ.map.lab (D[i]'(hD_len.symm ▸ hi)) = some (L_D[i]'hi)
  hD_on : ∀ v, Γ.OnCycleVert D v ↔ v ∈ L_D
  hM_lt : M < L_D.length
  hv00_out : ∀ v ∈ W.ambient.cell ⟨0, by omega⟩ ⟨0, by omega⟩, ¬ Γ.InClosedInner D v
  hD_in_strip : ∀ (r c' : Fin q), 0 < r.1 → r.1 + 1 < q → c_L.1 < c'.1 → c'.1 < c_R.1 →
    ∀ v ∈ W.cell r c', Γ.InStrictInner D v
  hLD_sub : ∀ v, v ∈ L_D → v ∈ L_amb ∨ v ∈ γL.support ∨ v ∈ γR.support
  hD_get_γL : ∀ (m : ℕ) (_ : 0 < m) (_ : m < γL.length),
    ∃ (hlt : (i_BL - i_TL) + (γL.length - m) - (i_BR - i_TL) < M),
      L_D[(i_BL - i_TL) + (γL.length - m) - (i_BR - i_TL)]'(lt_trans hlt hM_lt) =
      γL.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega)
  hD_get_γR : ∀ (m : ℕ) (_ : m < γR.length),
    ∃ (hlt : M + m < L_D.length),
      L_D[M + m]'hlt = γR.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega)

private theorem strip_second_cut {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (hq : 3 ≤ q) (c_L c_R : Fin q) (hLR : c_L.1 + 1 < c_R.1) (hcR1 : c_R.1 + 1 < q)
    {uR vR : ℕ} (P_R : Γ.adj.Walk uR vR) (hPR : W.IsOrientedColumn (by omega) c_R P_R)
    {L_amb : List ℕ} {C_amb : List (Fin Γ.map.F)}
    (hL_amb : Γ.IsVertexCycle L_amb) (hC_real : Γ.IsRealCycle C_amb)
    (hCamb_len : C_amb.length = L_amb.length)
    (hCamb_lab : ∀ (i : ℕ) (hi : i < L_amb.length), Γ.map.lab (C_amb[i]'(hCamb_len.symm ▸ hi)) = some (L_amb[i]'hi))
    (hCamb_on : ∀ v, Γ.OnCycleVert C_amb v ↔ v ∈ L_amb)
    (hC_out : ∀ (r c : Fin (q + 4)), r.1 < 1 ∨ q + 2 < r.1 ∨ c.1 < 1 ∨ q + 2 < c.1 →
      ∀ v ∈ W.ambient.cell r c, ¬ Γ.InClosedInner C_amb v)
    (per : List (Fin (q + 4) × Fin (q + 4))) (hper_len : per.length = 4 * (q + 1))
    (hpM_mem : (⟨1, by omega⟩, ⟨c_L.1 + 3, by omega⟩) ∈ per)
    (hper_top : ∀ c : Fin q, per[c.1 + 1]'(by omega) = (⟨1, by omega⟩, ⟨c.1 + 2, by omega⟩))
    (hC_hit : ∀ p ∈ per, ∃ v ∈ W.ambient.cell p.1 p.2, Γ.OnCycleVert C_amb v)
    (hC_mono : ∀ (p₁ p₂ : ℕ) (hp1 : p₁ < per.length) (hp2 : p₂ < per.length), p₁ < p₂ →
      ∀ (i₁ i₂ : ℕ) (hi1 : i₁ < C_amb.length) (hi2 : i₂ < C_amb.length) (v₁ v₂ : ℕ),
        Γ.map.lab (C_amb[i₁]'hi1) = some v₁ → v₁ ∈ W.ambient.cell (per[p₁]'hp1).1 (per[p₁]'hp1).2 →
        Γ.map.lab (C_amb[i₂]'hi2) = some v₂ → v₂ ∈ W.ambient.cell (per[p₂]'hp2).1 (per[p₂]'hp2).2 → i₁ < i₂)
    (hC_in : ∀ (r c' : Fin (q + 4)), 1 < r.1 → r.1 < q + 2 → 1 < c'.1 → c'.1 < q + 2 →
      ∀ v ∈ W.ambient.cell r c', Γ.InStrictInner C_amb v)
    {vTL vBL vTR vBR : ℕ} (γL : Γ.adj.Walk vTL vBL) (γR : Γ.adj.Walk vTR vBR)
    (hvTL_cell : vTL ∈ W.ambient.cell ⟨1, by omega⟩ ⟨c_L.1 + 2, by omega⟩)
    (hvTR_cell : vTR ∈ W.ambient.cell ⟨1, by omega⟩ ⟨c_R.1 + 2, by omega⟩)
    (hvBR_cell : vBR ∈ W.ambient.cell ⟨q + 2, by omega⟩ ⟨c_R.1 + 2, by omega⟩)
    (hγL_col : ∀ v ∈ γL.support, ∃ (r : Fin (q + 4)), 1 ≤ r.1 ∧ r.1 ≤ q + 2 ∧ v ∈ W.ambient.cell r ⟨c_L.1 + 2, by omega⟩)
    (hγR_path : γR.IsPath)
    (hγR_int : ∀ x ∈ γR.support.tail.dropLast, ¬ Γ.OnCycleVert C_amb x)
    (hγR_col : ∀ v ∈ γR.support, ∃ (r : Fin (q + 4)), 1 ≤ r.1 ∧ r.1 ≤ q + 2 ∧ v ∈ W.ambient.cell r ⟨c_R.1 + 2, by omega⟩)
    (hPR_to_γ : ∀ v ∈ P_R.support, ∀ r : Fin q, 0 < r.1 → r.1 + 1 < q → v ∈ W.cell r c_R → v ∈ γR.support)
    {i_TL i_TR i_BR i_BL : ℕ} (hi_TL : i_TL < L_amb.length) (hi_TR : i_TR < L_amb.length)
    (hi_BR : i_BR < L_amb.length) (hi_BL : i_BL < L_amb.length)
    (hi_TL_TR : i_TL < i_TR) (hi_TR_BR : i_TR < i_BR) (hi_BR_BL : i_BR < i_BL)
    (hvTL_eq : L_amb[i_TL]'hi_TL = vTL) (hvTR_eq : L_amb[i_TR]'hi_TR = vTR) (hvBR_eq : L_amb[i_BR]'hi_BR = vBR)
    {L_R : List ℕ} {RightC : List (Fin Γ.map.F)}
    (h1 : StripFirstCutProps W c_L L_amb C_amb i_TL i_BL hi_TL hi_BL γL L_R RightC) :
    ∃ L_D D M, StripSecondCutProps W c_L c_R L_amb i_TL i_TR i_BR i_BL γL γR L_D D M := by
  let j_TR := i_TR - i_TL
  let j_BR := i_BR - i_TL
  have hj_lt : j_TR < j_BR := by omega
  have hj_BR_lt : j_BR < L_R.length := by have := h1.hLR_len; omega
  have hvTR_LR : L_R[j_TR]'(by omega) = vTR := by
    rw [h1.hLR_get1 j_TR (by omega)]
    have : i_TL + j_TR = i_TR := by omega
    simpa only [this] using hvTR_eq
  have hvBR_LR : L_R[j_BR]'hj_BR_lt = vBR := by
    rw [h1.hLR_get1 j_BR (by omega)]
    have : i_TL + j_BR = i_BR := by omega
    simpa only [this] using hvBR_eq
  have hγR_int_RC : ∀ x ∈ γR.support.tail.dropLast, ¬ Γ.OnCycleVert RightC x := by
    intro x hx hxRC
    rcases h1.hLR_sub x ((h1.hRC_on x).mp hxRC) with hxL | hxγL
    · exact hγR_int x hx ((hCamb_on x).mpr hxL)
    · obtain ⟨rL, _, _, hrL⟩ := hγL_col x hxγL
      obtain ⟨rR, _, _, hrR⟩ := hγR_col x (List.mem_of_mem_tail (List.dropLast_subset _ hx))
      exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _
        (by intro h; have := congrArg (fun p => p.2.1) h; dsimp only at this; omega)) hrL hrR
  have hγR_edges_RC : ∀ e ∈ γR.edges, ¬ PlaneGraph.vCycleHasEdge L_R e ∧
      ∀ z : Fin Γ.map.F, Γ.flagOfEdge e z → Γ.InsideFlag RightC z := by
    obtain ⟨e', ⟨he'_mem, _, b', heq', _, hb'⟩, _⟩ := hPR.1.2.2 0 (by omega)
    have hb'_γ : b' ∈ γR.support :=
      hPR_to_γ b' (SimpleGraph.Walk.snd_mem_support_of_mem_edges P_R (heq' ▸ he'_mem))
        ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) hb'
    exact strip_chord_prep h1.hRC_real h1.hRC_on γR hγR_path
      ((h1.hRC_on vTR).mpr (hvTR_LR ▸ List.getElem_mem _))
      ((h1.hRC_on vBR).mpr (hvBR_LR ▸ List.getElem_mem _))
      hγR_int_RC
      ⟨b', hb'_γ, h1.hRightC_in ⟨1, by omega⟩ c_R (by dsimp only; omega) (by dsimp only; omega) (by omega) b' hb'⟩
  let γR' : Γ.adj.Walk (L_R[j_TR]'(by omega)) (L_R[j_BR]'hj_BR_lt) := γR.copy hvTR_LR.symm hvBR_LR.symm
  obtain ⟨L_outR, L_D, OutR, D, _, hLD_cyc, hOutR_real, hD_real, _, ⟨hD_len, hD_lab⟩,
      hLoutR_mem, hLD_mem, hOutR_on, hD_on, hsubOutR, hsubD, hcov2, _, _, _, _, _,
      _, ⟨hLD_len, hLD_get1, hLD_get2⟩⟩ :=
    Γ.split_realCycle_by_chord h1.hLR_cyc h1.hRC_real h1.hRC_len h1.hRC_lab hj_lt hj_BR_lt γR'
      (SimpleGraph.Walk.IsPath.mk' (by simpa [γR', SimpleGraph.Walk.support_copy] using hγR_path.support_nodup))
      (fun x hx => by rw [SimpleGraph.Walk.support_copy] at hx; exact fun hxL => hγR_int_RC x hx ((h1.hRC_on x).mpr hxL))
      (fun e he => (hγR_edges_RC e (by simpa [γR', SimpleGraph.Walk.edges_copy] using he)).1)
      (fun e he z hz => (hγR_edges_RC e (by simpa [γR', SimpleGraph.Walk.edges_copy] using he)).2 z hz)
  have hγR'_supp : ∀ x, x ∈ γR'.support ↔ x ∈ γR.support := fun x => by simp [γR', SimpleGraph.Walk.support_copy]
  have hLD_sub : ∀ v, v ∈ L_D → v ∈ L_amb ∨ v ∈ γL.support ∨ v ∈ γR.support := fun v hv => by
    rcases (hLD_mem v).mp hv with ⟨k, hk, _, rfl⟩ | hγv
    · rcases h1.hLR_sub _ (List.getElem_mem hk) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((hγR'_supp v).mp hγv))
  have hLoutR_sub : ∀ v, v ∈ L_outR → v ∈ L_amb ∨ v ∈ γL.support ∨ v ∈ γR.support := fun v hv => by
    rcases (hLoutR_mem v).mp hv with ⟨k, _, _, rfl⟩ | hγv
    · rcases h1.hLR_sub _ (List.getElem_mem _) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((hγR'_supp v).mp hγv))
  let M := L_R.length - (j_BR - j_TR)
  have hγR_pos : 0 < γR.length := by
    by_contra h0; have heq : γR.length = 0 := by omega
    have h0L : γR.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        γR.support[γR.length]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; exact heq.symm
    have hv_eq : vTR = vBR := (walk_support_zero' γR).symm.trans (h0L.trans (walk_support_last' γR))
    exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _
      (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only at this; omega))
      hvTR_cell (hv_eq ▸ hvBR_cell)
  have hγR_len_eq : γR'.length = γR.length := SimpleGraph.Walk.length_copy _ _ _
  have hM_lt : M < L_D.length := by omega
  have hv00_out : ∀ v ∈ W.ambient.cell ⟨0, by omega⟩ ⟨0, by omega⟩, ¬ Γ.InClosedInner D v := by
    intro v hv hcl
    have hv_out_amb := hC_out ⟨0, by omega⟩ ⟨0, by omega⟩ (Or.inl (by dsimp only; omega)) v hv
    rcases hcl with hon | ⟨_, _, x, hlabx, hinx⟩
    · rcases hLD_sub v ((hD_on v).mp hon) with hL | hγ1 | hγ2
      · exact hv_out_amb (Or.inl ((hCamb_on v).mpr hL))
      · obtain ⟨r', hr'1, _, hr'⟩ := hγL_col v hγ1
        exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _
          (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hv hr'
      · obtain ⟨r', hr'1, _, hr'⟩ := hγR_col v hγ2
        exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _
          (by intro h; have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hv hr'
    · exact Γ.not_insideFlag_of_not_inClosedInner hv_out_amb hlabx (h1.hsubR x (hsubD x hinx))
  have hD_in_strip := strip_D_in_strip W hq c_L c_R hLR hcR1 hi_TL hi_TR hi_TL_TR hi_TR_BR hi_BR_BL hi_BL
    hL_amb hC_real hCamb_len hCamb_lab hCamb_on hOutR_real hD_real hOutR_on hD_on
    hLoutR_sub hLD_sub h1.hLR_len
    (fun v => (hLoutR_mem v).trans (or_congr_right (hγR'_supp v)))
    h1.hLR_get1 h1.hsubR hsubOutR hcov2 hγL_col hγR_col
    per hper_len hpM_mem hper_top hC_hit hC_mono hC_in h1.hRightC_in hvTL_eq hvTR_eq hvTL_cell hvTR_cell
  refine ⟨L_D, D, M, hLD_cyc, hD_real, hD_len, hD_lab, hD_on, hM_lt, hv00_out, hD_in_strip, hLD_sub, ?_, ?_⟩
  · intro m hm hmL
    have hLR_l := h1.hLR_len
    have hidx_lt : (i_BL - i_TL) + (γL.length - m) - j_BR < M := by omega
    refine ⟨hidx_lt, ?_⟩
    rw [hLD_get1 _ hidx_lt]
    have hmod : (j_BR + ((i_BL - i_TL) + (γL.length - m) - j_BR)) % L_R.length =
        (i_BL - i_TL) + (γL.length - m) := by
      rw [show j_BR + ((i_BL - i_TL) + (γL.length - m) - j_BR) = (i_BL - i_TL) + (γL.length - m) by omega]
      exact Nat.mod_eq_of_lt (by omega)
    have h_eq1 : L_R[(j_BR + ((i_BL - i_TL) + (γL.length - m) - j_BR)) % L_R.length]'(Nat.mod_lt _ (by omega)) =
        L_R[(i_BL - i_TL) + (γL.length - m)]'(by omega) := by congr 1
    exact h_eq1.trans (by
      have h2 := h1.hLR_get2 (γL.length - m) (by omega)
      have hm_sub : γL.length - (γL.length - m) = m := by omega
      simpa only [hm_sub] using h2)
  · intro m hm
    refine ⟨by omega, ?_⟩
    have h2 := hLD_get2 m (by omega)
    dsimp only [M] at h2 ⊢
    rw [h2]; simp only [γR', SimpleGraph.Walk.support_copy]

private lemma strip_col_in_γ_int {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    {c : Fin q} {u v vT vB : ℕ} (P : Γ.adj.Walk u v) (γ : Γ.adj.Walk vT vB)
    (hvT_cell : vT ∈ W.ambient.cell ⟨1, by omega⟩ ⟨c.1 + 2, by omega⟩)
    (hvB_cell : vB ∈ W.ambient.cell ⟨q + 2, by omega⟩ ⟨c.1 + 2, by omega⟩)
    (hP_to_γ : ∀ x ∈ P.support, ∀ r : Fin q, 0 < r.1 → r.1 + 1 < q → x ∈ W.cell r c → x ∈ γ.support)
    {k : ℕ} (hk : k ≤ P.length) (r : Fin q) (hr1 : 0 < r.1) (hr2 : r.1 + 1 < q)
    (hcell : P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r c) :
    ∃ (m : ℕ) (_ : 0 < m) (_ : m < γ.length),
      γ.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
  obtain ⟨m, hm, hmeq⟩ := List.mem_iff_getElem.mp (hP_to_γ _ (List.getElem_mem _) r hr1 hr2 hcell)
  have hm_le : m ≤ γ.length := by rw [SimpleGraph.Walk.length_support] at hm; omega
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by
    subst h
    exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _
      (by intro h'; have := congrArg (fun p => p.1.1) h'; dsimp only at this; omega))
      hvT_cell (walk_support_zero' γ ▸ hmeq ▸ hcell)
  have hmL : m < γ.length := Nat.lt_of_le_of_ne hm_le fun h => by
    subst h
    exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _
      (by intro h'; have := congrArg (fun p => p.1.1) h'; dsimp only at this; omega))
      hvB_cell (walk_support_last' γ ▸ hmeq ▸ hcell)
  exact ⟨m, hm0, hmL, hmeq⟩

private lemma strip_col_order_L {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (hq : 3 ≤ q) {c_L : Fin q} {uL vL vTL vBL : ℕ}
    (P_L : Γ.adj.Walk uL vL) (hPL : W.IsOrientedColumn (by omega) c_L P_L)
    (γL : Γ.adj.Walk vTL vBL)
    (hγL_ord : ∀ (k₁ k₂ : ℕ) (hk1 : k₁ ≤ P_L.length) (hk2 : k₂ ≤ P_L.length), k₁ < k₂ →
      (∃ r : Fin q, 0 < r.1 ∧ r.1 + 1 < q ∧ P_L.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r c_L) →
      (∃ r : Fin q, 0 < r.1 ∧ r.1 + 1 < q ∧ P_L.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r c_L) →
      ∃ (m₁ m₂ : ℕ) (hm1 : m₁ < γL.length) (hm2 : m₂ < γL.length),
        0 < m₁ ∧ m₁ < m₂ ∧
        γL.support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) = P_L.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
        γL.support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) = P_L.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
        ∀ (m : ℕ) (hm : m ≤ γL.length), m₁ ≤ m → m ≤ m₂ →
          ∃ (k : ℕ) (hk : k ≤ P_L.length), k₁ ≤ k ∧ k ≤ k₂ ∧
            γL.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) = P_L.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))
    {L_D : List ℕ} {M i_TL i_BR i_BL : ℕ} (hM_lt : M < L_D.length) (hLD_nd : L_D.Nodup)
    (hD_get_γL : ∀ (m : ℕ) (_ : 0 < m) (_ : m < γL.length),
      ∃ (hlt : (i_BL - i_TL) + (γL.length - m) - (i_BR - i_TL) < M),
        L_D[(i_BL - i_TL) + (γL.length - m) - (i_BR - i_TL)]'(lt_trans hlt hM_lt) =
        γL.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (hBR_BL : i_BR < i_BL) (hTL_BR : i_TL < i_BR)
    {k₁ k₂ : ℕ} (hk1 : k₁ ≤ P_L.length) (hk2 : k₂ ≤ P_L.length) (r₁ r₂ : Fin q)
    (h12 : k₁ < k₂) (hr1a : 0 < r₁.1) (hr1b : r₁.1 + 1 < q) (hr2a : 0 < r₂.1) (hr2b : r₂.1 + 1 < q)
    (hc1 : P_L.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r₁ c_L)
    (hc2 : P_L.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r₂ c_L)
    {i₁ i₂ : ℕ} (hi1 : i₁ < L_D.length) (hi2 : i₂ < L_D.length)
    (hget1 : L_D[i₁]'hi1 = P_L.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (hget2 : L_D[i₂]'hi2 = P_L.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega)) :
    i₂ < i₁ ∧ i₁ < M ∧
    ∀ (idx : ℕ) (hidx : idx < L_D.length), i₂ ≤ idx → idx ≤ i₁ →
      L_D[idx]'hidx ∈ P_L.support ∧ ∃ r : Fin q, r₁.1 ≤ r.1 ∧ r.1 ≤ r₂.1 ∧ L_D[idx]'hidx ∈ W.cell r c_L := by
  have hnd := List.nodup_iff_injective_getElem.mp hLD_nd
  obtain ⟨m₁, m₂, hm1L, hm2L, hm10, hm12, hm1eq, hm2eq, hγL_bet⟩ :=
    hγL_ord k₁ k₂ hk1 hk2 h12 ⟨r₁, hr1a, hr1b, hc1⟩ ⟨r₂, hr2a, hr2b, hc2⟩
  obtain ⟨hidx1_lt, hD1⟩ := hD_get_γL m₁ hm10 hm1L
  obtain ⟨hidx2_lt, hD2⟩ := hD_get_γL m₂ (by omega) hm2L
  have hi1_eq : i₁ = (i_BL - i_TL) + (γL.length - m₁) - (i_BR - i_TL) :=
    Fin.mk.inj (hnd (a₁ := ⟨i₁, hi1⟩) (a₂ := ⟨_, lt_trans hidx1_lt hM_lt⟩) (hget1.trans (hm1eq.symm.trans hD1.symm)))
  have hi2_eq : i₂ = (i_BL - i_TL) + (γL.length - m₂) - (i_BR - i_TL) :=
    Fin.mk.inj (hnd (a₁ := ⟨i₂, hi2⟩) (a₂ := ⟨_, lt_trans hidx2_lt hM_lt⟩) (hget2.trans (hm2eq.symm.trans hD2.symm)))
  refine ⟨by omega, by omega, fun idx hidx hle1 hle2 => ?_⟩
  let m := (i_BL - i_TL) + γL.length - ((i_BR - i_TL) + idx)
  obtain ⟨_, hDm⟩ := hD_get_γL m (by omega) (by omega)
  have hidx_eq : (i_BL - i_TL) + (γL.length - m) - (i_BR - i_TL) = idx := by omega
  have hv_eq : L_D[idx]'hidx = γL.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
    simpa only [hidx_eq] using hDm
  obtain ⟨k, hk, hk1k, hkk2, hmk⟩ := hγL_bet m (by omega) (by omega) (by omega)
  rw [hv_eq, hmk]
  obtain ⟨r, hr1, hr2, hrc⟩ := hPL.subpath_rows_between W (by omega) c_L (by omega) hk2 hc1 hc2 le_rfl le_rfl hk1k hkk2
  exact ⟨List.getElem_mem _, r, hr1, hr2, hrc⟩

private lemma strip_col_order_R {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (hq : 3 ≤ q) {c_R : Fin q} {uR vR vTR vBR : ℕ}
    (P_R : Γ.adj.Walk uR vR) (hPR : W.IsOrientedColumn (by omega) c_R P_R)
    (γR : Γ.adj.Walk vTR vBR)
    (hγR_ord : ∀ (k₁ k₂ : ℕ) (hk1 : k₁ ≤ P_R.length) (hk2 : k₂ ≤ P_R.length), k₁ < k₂ →
      (∃ r : Fin q, 0 < r.1 ∧ r.1 + 1 < q ∧ P_R.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r c_R) →
      (∃ r : Fin q, 0 < r.1 ∧ r.1 + 1 < q ∧ P_R.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r c_R) →
      ∃ (m₁ m₂ : ℕ) (hm1 : m₁ < γR.length) (hm2 : m₂ < γR.length),
        0 < m₁ ∧ m₁ < m₂ ∧
        γR.support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) = P_R.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
        γR.support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) = P_R.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
        ∀ (m : ℕ) (hm : m ≤ γR.length), m₁ ≤ m → m ≤ m₂ →
          ∃ (k : ℕ) (hk : k ≤ P_R.length), k₁ ≤ k ∧ k ≤ k₂ ∧
            γR.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) = P_R.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))
    {L_D : List ℕ} {M : ℕ} (hLD_nd : L_D.Nodup)
    (hD_get_γR : ∀ (m : ℕ) (_ : m < γR.length),
      ∃ (hlt : M + m < L_D.length),
        L_D[M + m]'hlt = γR.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega))
    {k₁ k₂ : ℕ} (hk1 : k₁ ≤ P_R.length) (hk2 : k₂ ≤ P_R.length) (r₁ r₂ : Fin q)
    (h12 : k₁ < k₂) (hr1a : 0 < r₁.1) (hr1b : r₁.1 + 1 < q) (hr2a : 0 < r₂.1) (hr2b : r₂.1 + 1 < q)
    (hc1 : P_R.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r₁ c_R)
    (hc2 : P_R.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r₂ c_R)
    {j₁ j₂ : ℕ} (hj1 : j₁ < L_D.length) (hj2 : j₂ < L_D.length)
    (hget1 : L_D[j₁]'hj1 = P_R.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (hget2 : L_D[j₂]'hj2 = P_R.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega)) :
    M ≤ j₁ ∧ j₁ < j₂ ∧
    ∀ (idx : ℕ) (hidx : idx < L_D.length), j₁ ≤ idx → idx ≤ j₂ →
      L_D[idx]'hidx ∈ P_R.support ∧ ∃ r : Fin q, r₁.1 ≤ r.1 ∧ r.1 ≤ r₂.1 ∧ L_D[idx]'hidx ∈ W.cell r c_R := by
  have hnd := List.nodup_iff_injective_getElem.mp hLD_nd
  obtain ⟨m₁, m₂, hm1L, hm2L, _, hm12, hm1eq, hm2eq, hγR_bet⟩ :=
    hγR_ord k₁ k₂ hk1 hk2 h12 ⟨r₁, hr1a, hr1b, hc1⟩ ⟨r₂, hr2a, hr2b, hc2⟩
  obtain ⟨hidx1_lt, hD1⟩ := hD_get_γR m₁ hm1L
  obtain ⟨hidx2_lt, hD2⟩ := hD_get_γR m₂ hm2L
  have hj1_eq : j₁ = M + m₁ :=
    Fin.mk.inj (hnd (a₁ := ⟨j₁, hj1⟩) (a₂ := ⟨M + m₁, hidx1_lt⟩) (hget1.trans (hm1eq.symm.trans hD1.symm)))
  have hj2_eq : j₂ = M + m₂ :=
    Fin.mk.inj (hnd (a₁ := ⟨j₂, hj2⟩) (a₂ := ⟨M + m₂, hidx2_lt⟩) (hget2.trans (hm2eq.symm.trans hD2.symm)))
  refine ⟨by omega, by omega, fun idx hidx hle1 hle2 => ?_⟩
  let m := idx - M
  obtain ⟨_, hDm⟩ := hD_get_γR m (by omega)
  have hidx_eq : M + m = idx := by omega
  have hv_eq : L_D[idx]'hidx = γR.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
    simpa only [hidx_eq] using hDm
  obtain ⟨k, hk, hk1k, hkk2, hmk⟩ := hγR_bet m (by omega) (by omega) (by omega)
  rw [hv_eq, hmk]
  obtain ⟨r, hr1, hr2, hrc⟩ := hPR.subpath_rows_between W (by omega) c_R (by omega) hk2 hc1 hc2 le_rfl le_rfl hk1k hkk2
  exact ⟨List.getElem_mem _, r, hr1, hr2, hrc⟩

/-- **Two-column strip cycle**: given two oriented columns `P_L` (at `c_L`) and `P_R` (at `c_R`)
with `0 < c_L`, `c_L + 1 < c_R`, `c_R + 1 < q`, cutting `C_amb` by `γ_{P_L}` and then cutting the
right half by `γ_{P_R}` produces a simple vertex cycle `L_D` lifted to a real flag cycle `D` with:
1. Every vertex in `W.ambient.cell 0 0` lies outside `InClosedInner D`.
2. Every vertex of `W` in interior rows `0 < r < q - 1` and columns `c_L < c' < c_R` lies in
   `InStrictInner D`.
3. There is a split point `M < L_D.length` such that:
   - every interior-row vertex of `P_L` appears in `L_D[0 .. M - 1]` in **strictly decreasing**
     index order along `P_L`,
   - every interior-row vertex of `P_R` appears in `L_D[M .. L_D.length - 1]` in **strictly
     increasing** index order along `P_R`,
   - any vertex `L_D[idx]` strictly between two interior-row vertices `L_D[i₂]` and `L_D[i₁]`
     (`i₂ < idx < i₁ < M`) of `P_L` lies on `P_L` between their `P_L`-indices (hence in rows
     between their rows), and analogously for `M ≤ j₁ < idx < j₂ < L_D.length` on `P_R`. -/
public theorem exists_column_strip_cycle {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (hq : 3 ≤ q) (c_L c_R : Fin q)
    (hcL0 : 0 < c_L.1) (hLR : c_L.1 + 1 < c_R.1) (hcR1 : c_R.1 + 1 < q)
    {uL vL uR vR : ℕ}
    (P_L : Γ.adj.Walk uL vL) (hPL : W.IsOrientedColumn (by omega) c_L P_L)
    (P_R : Γ.adj.Walk uR vR) (hPR : W.IsOrientedColumn (by omega) c_R P_R) :
    ∃ (L_D : List ℕ) (D : List (Fin Γ.map.F)) (M : ℕ),
      Γ.IsVertexCycle L_D ∧ Γ.IsRealCycle D ∧
      (∃ hlen : D.length = L_D.length, ∀ (i : ℕ) (hi : i < L_D.length),
        Γ.map.lab (D[i]'(hlen.symm ▸ hi)) = some (L_D[i]'hi)) ∧
      (∀ v, Γ.OnCycleVert D v ↔ v ∈ L_D) ∧
      M < L_D.length ∧
      (∀ v ∈ W.ambient.cell ⟨0, by omega⟩ ⟨0, by omega⟩, ¬ Γ.InClosedInner D v) ∧
      (∀ (r c' : Fin q), 0 < r.1 → r.1 + 1 < q → c_L.1 < c'.1 → c'.1 < c_R.1 →
        ∀ v ∈ W.cell r c', Γ.InStrictInner D v) ∧
      (∀ v ∈ L_D, ∀ (r c' : Fin q), 0 < r.1 → r.1 + 1 < q → v ∈ W.cell r c' →
        (c' = c_L ∧ v ∈ P_L.support) ∨ (c' = c_R ∧ v ∈ P_R.support)) ∧
      (∀ (k : ℕ) (hk : k ≤ P_L.length) (r : Fin q), 0 < r.1 → r.1 + 1 < q →
        P_L.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r c_L →
        ∃ (i : ℕ) (hi : i < L_D.length), i < M ∧
          L_D[i]'hi = P_L.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∧
      (∀ (k₁ k₂ : ℕ) (hk1 : k₁ ≤ P_L.length) (hk2 : k₂ ≤ P_L.length) (r₁ r₂ : Fin q),
        k₁ < k₂ → 0 < r₁.1 → r₁.1 + 1 < q → 0 < r₂.1 → r₂.1 + 1 < q →
        P_L.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r₁ c_L →
        P_L.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r₂ c_L →
        ∀ (i₁ i₂ : ℕ) (hi1 : i₁ < L_D.length) (hi2 : i₂ < L_D.length),
          L_D[i₁]'hi1 = P_L.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) →
          L_D[i₂]'hi2 = P_L.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) →
          i₂ < i₁ ∧ i₁ < M ∧
          ∀ (idx : ℕ) (hidx : idx < L_D.length), i₂ ≤ idx → idx ≤ i₁ →
            L_D[idx]'hidx ∈ P_L.support ∧
            ∃ r : Fin q, r₁.1 ≤ r.1 ∧ r.1 ≤ r₂.1 ∧ L_D[idx]'hidx ∈ W.cell r c_L) ∧
      (∀ (k : ℕ) (hk : k ≤ P_R.length) (r : Fin q), 0 < r.1 → r.1 + 1 < q →
        P_R.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r c_R →
        ∃ (j : ℕ) (hj : j < L_D.length), M ≤ j ∧
          L_D[j]'hj = P_R.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∧
      (∀ (k₁ k₂ : ℕ) (hk1 : k₁ ≤ P_R.length) (hk2 : k₂ ≤ P_R.length) (r₁ r₂ : Fin q),
        k₁ < k₂ → 0 < r₁.1 → r₁.1 + 1 < q → 0 < r₂.1 → r₂.1 + 1 < q →
        P_R.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r₁ c_R →
        P_R.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r₂ c_R →
        ∀ (j₁ j₂ : ℕ) (hj1 : j₁ < L_D.length) (hj2 : j₂ < L_D.length),
          L_D[j₁]'hj1 = P_R.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) →
          L_D[j₂]'hj2 = P_R.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) →
          M ≤ j₁ ∧ j₁ < j₂ ∧
          ∀ (idx : ℕ) (hidx : idx < L_D.length), j₁ ≤ idx → idx ≤ j₂ →
            L_D[idx]'hidx ∈ P_R.support ∧
            ∃ r : Fin q, r₁.1 ≤ r.1 ∧ r.1 ≤ r₂.1 ∧ L_D[idx]'hidx ∈ W.cell r c_R) := by
  classical
  let ar₁ : Fin (q + 4) := ⟨1, by omega⟩
  let ar₂ : Fin (q + 4) := ⟨q + 2, by omega⟩
  let ac₁ : Fin (q + 4) := ⟨1, by omega⟩
  let ac₂ : Fin (q + 4) := ⟨q + 2, by omega⟩
  let per := rectPerim ar₁ ar₂ ac₁ ac₂ (by dsimp only [ar₁, ar₂]; omega) (by dsimp only [ac₁, ac₂]; omega)
  obtain ⟨hper_len, _, hper_mem, _, hper_get⟩ :=
    GridPartition.rectPerim_props ar₁ ar₂ ac₁ ac₂ (by dsimp only [ar₁, ar₂]; omega) (by dsimp only [ac₁, ac₂]; omega)
  have hper_len' : per.length = 4 * (q + 1) := by
    have h1 := hper_len
    change per.length = 2 * (ac₂.1 - ac₁.1) + 2 * (ar₂.1 - ar₁.1) at h1
    dsimp only [ar₁, ar₂, ac₁, ac₂] at h1; omega
  have hper_len_raw : (rectPerim ar₁ ar₂ ac₁ ac₂ (by dsimp only [ar₁, ar₂]; omega) (by dsimp only [ac₁, ac₂]; omega)).length = 4 * (q + 1) :=
    hper_len'
  obtain ⟨C_amb, hC_real, hC3, hC_sub, hC_hit, hC_mono, hC_in_raw, hC_out, _⟩ :=
    W.ambient.exists_rectCycle_separates ar₁ ar₂ ac₁ ac₂
      (by dsimp only [ar₁]; omega) (by dsimp only [ar₁, ar₂]; omega) (by dsimp only [ar₂]; omega)
      (by dsimp only [ac₁]; omega) (by dsimp only [ac₁, ac₂]; omega) (by dsimp only [ac₂]; omega)
  have hC_in : ∀ (r c' : Fin (q + 4)), 1 < r.1 → r.1 < q + 2 → 1 < c'.1 → c'.1 < q + 2 →
      ∀ v ∈ W.ambient.cell r c', Γ.InStrictInner C_amb v := fun r c' h1 h2 h3 h4 => hC_in_raw r c' h1 h2 h3 h4
  obtain ⟨L_amb, hL_amb, hCamb_len, hCamb_lab, hCamb_on⟩ := Γ.vertexCycle_of_realCycle hC_real hC3
  obtain ⟨vTL, vBL, γL, hvTL_C, hvBL_C, hvTL_cell, hvBL_cell, hγL_path, hγL_int, hγL_col,
      hγL_to_P, hPL_to_γ, _, hγL_ord⟩ :=
    W.exists_column_chord_on_ambient hq c_L P_L hPL hC_sub hC_hit hC_in
  obtain ⟨vTR, vBR, γR, hvTR_C, hvBR_C, hvTR_cell, hvBR_cell, hγR_path, hγR_int, hγR_col,
      hγR_to_P, hPR_to_γ, _, hγR_ord⟩ :=
    W.exists_column_chord_on_ambient hq c_R P_R hPR hC_sub hC_hit hC_in
  obtain ⟨i_TL, hi_TL, hvTL_eq⟩ := List.mem_iff_getElem.mp ((hCamb_on vTL).mp hvTL_C)
  obtain ⟨i_BL, hi_BL, hvBL_eq⟩ := List.mem_iff_getElem.mp ((hCamb_on vBL).mp hvBL_C)
  obtain ⟨i_TR, hi_TR, hvTR_eq⟩ := List.mem_iff_getElem.mp ((hCamb_on vTR).mp hvTR_C)
  obtain ⟨i_BR, hi_BR, hvBR_eq⟩ := List.mem_iff_getElem.mp ((hCamb_on vBR).mp hvBR_C)
  have hper_top : ∀ c : Fin q, per[c.1 + 1]'(by omega) = (ar₁, ⟨c.1 + 2, by omega⟩) := fun c => by
    have h := (hper_get (c.1 + 1) (by omega)).1 (by dsimp only [ac₁, ac₂]; omega)
    exact Prod.ext (Fin.ext (by dsimp only [per, ar₁] at h ⊢; exact h.1))
      (Fin.ext (by dsimp only [per, ac₁] at h ⊢; omega))
  have hper_bot : ∀ c : Fin q, per[2 * (q + 1) + (q + 1 - (c.1 + 1))]'(by omega) = (ar₂, ⟨c.1 + 2, by omega⟩) := fun c => by
    have h := (hper_get (2 * (q + 1) + (q + 1 - (c.1 + 1))) (by omega)).2.2.1
      (by dsimp only [ar₁, ar₂, ac₁, ac₂]; omega) (by dsimp only [ar₁, ar₂, ac₁, ac₂]; omega)
    exact Prod.ext (Fin.ext (by dsimp only [per, ar₂] at h ⊢; exact h.1))
      (Fin.ext (by dsimp only [per, ar₁, ar₂, ac₁, ac₂] at h ⊢; omega))
  have hi_TL_TR : i_TL < i_TR := hC_mono (c_L.1 + 1) (c_R.1 + 1) (by omega) (by omega) (by omega)
    i_TL i_TR (hCamb_len.symm ▸ hi_TL) (hCamb_len.symm ▸ hi_TR) vTL vTR
    (by rw [hCamb_lab i_TL hi_TL, hvTL_eq]) (by rw [hper_top c_L]; exact hvTL_cell)
    (by rw [hCamb_lab i_TR hi_TR, hvTR_eq]) (by rw [hper_top c_R]; exact hvTR_cell)
  have hi_TR_BR : i_TR < i_BR := hC_mono (c_R.1 + 1) (2 * (q + 1) + (q + 1 - (c_R.1 + 1)))
    (by omega) (by omega) (by omega)
    i_TR i_BR (hCamb_len.symm ▸ hi_TR) (hCamb_len.symm ▸ hi_BR) vTR vBR
    (by rw [hCamb_lab i_TR hi_TR, hvTR_eq]) (by rw [hper_top c_R]; exact hvTR_cell)
    (by rw [hCamb_lab i_BR hi_BR, hvBR_eq]) (by rw [hper_bot c_R]; exact hvBR_cell)
  have hi_BR_BL : i_BR < i_BL := hC_mono (2 * (q + 1) + (q + 1 - (c_R.1 + 1))) (2 * (q + 1) + (q + 1 - (c_L.1 + 1)))
    (by omega) (by omega) (by omega)
    i_BR i_BL (hCamb_len.symm ▸ hi_BR) (hCamb_len.symm ▸ hi_BL) vBR vBL
    (by rw [hCamb_lab i_BR hi_BR, hvBR_eq]) (by rw [hper_bot c_R]; exact hvBR_cell)
    (by rw [hCamb_lab i_BL hi_BL, hvBL_eq]) (by rw [hper_bot c_L]; exact hvBL_cell)
  have hpR_mem : (⟨3, by omega⟩, ⟨q + 2, by omega⟩) ∈ per :=
    (hper_mem _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp only [ar₁]; omega, by dsimp only [ar₂]; omega⟩)))
  have hpR_idx : per[(q + 1) + 2]'(by omega) = (⟨3, by omega⟩, ⟨q + 2, by omega⟩) := by
    have h := (hper_get ((q + 1) + 2) (by omega)).2.1 (by dsimp only [ac₁, ac₂]; omega) (by dsimp only [ar₁, ar₂, ac₁, ac₂]; omega)
    exact Prod.ext (Fin.ext (by dsimp only [per, ar₁, ac₁, ac₂] at h ⊢; omega))
      (Fin.ext (by dsimp only [per, ac₂] at h ⊢; omega))
  have hpM_mem : (⟨1, by omega⟩, ⟨c_L.1 + 3, by omega⟩) ∈ per :=
    (hper_mem _).mpr (Or.inl ⟨rfl, by dsimp only [ac₁]; omega, by dsimp only [ac₂]; omega⟩)
  obtain ⟨L_R, RightC, h1⟩ := strip_first_cut W hq c_L hcL0 (by omega) P_L hPL hL_amb hC_real
    hCamb_len hCamb_lab hCamb_on per hper_len' hpR_mem (hper_top c_L) (hper_bot c_L) hpR_idx
    hC_hit hC_mono hC_in γL hvTL_C hvBL_C hvTL_cell hvBL_cell hγL_path hγL_int hγL_col hPL_to_γ
    hi_TL hi_BL (hi_TL_TR.trans (hi_TR_BR.trans hi_BR_BL)) hvTL_eq hvBL_eq
  obtain ⟨L_D, D, M, h2⟩ := strip_second_cut W hq c_L c_R hLR hcR1 P_R hPR hL_amb hC_real
    hCamb_len hCamb_lab hCamb_on hC_out per hper_len' hpM_mem hper_top hC_hit hC_mono hC_in
    γL γR hvTL_cell hvTR_cell hvBR_cell hγL_col hγR_path hγR_int hγR_col hPR_to_γ
    hi_TL hi_TR hi_BR hi_BL hi_TL_TR hi_TR_BR hi_BR_BL hvTL_eq hvTR_eq hvBR_eq h1
  refine ⟨L_D, D, M, h2.hLD_cyc, h2.hD_real, ⟨h2.hD_len, h2.hD_lab⟩, h2.hD_on, h2.hM_lt,
    h2.hv00_out, h2.hD_in_strip, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv r c' hr1 hr2 hvc
    rcases h2.hLD_sub v hv with hL | hγ1 | hγ2
    · exact absurd ((hCamb_on v).mpr hL)
        (hC_in ⟨r.1 + 2, by omega⟩ ⟨c'.1 + 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega) (by dsimp only; omega) v hvc).2.1
    · obtain ⟨_, _, _, hcL⟩ := hγL_col v hγ1
      have hceq : c' = c_L := by
        by_contra hne
        exact ambient_cell_disj_col W (by dsimp only; intro heq; exact hne (Fin.ext (Nat.add_right_cancel heq))) hvc hcL
      exact Or.inl ⟨hceq, hγL_to_P v hγ1 r hr1 hr2 (hceq ▸ hvc)⟩
    · obtain ⟨_, _, _, hcR⟩ := hγR_col v hγ2
      have hceq : c' = c_R := by
        by_contra hne
        exact ambient_cell_disj_col W (by dsimp only; intro heq; exact hne (Fin.ext (Nat.add_right_cancel heq))) hvc hcR
      exact Or.inr ⟨hceq, hγR_to_P v hγ2 r hr1 hr2 (hceq ▸ hvc)⟩
  · intro k hk r hr1 hr2 hcell
    obtain ⟨m, hm0, hmL, hmeq⟩ := strip_col_in_γ_int W P_L γL hvTL_cell hvBL_cell hPL_to_γ hk r hr1 hr2 hcell
    obtain ⟨hidx_lt, hget⟩ := h2.hD_get_γL m hm0 hmL
    exact ⟨_, lt_trans hidx_lt h2.hM_lt, hidx_lt, hget.trans hmeq⟩
  · intro k₁ k₂ hk1 hk2 r₁ r₂ h12 hr1a hr1b hr2a hr2b hc1 hc2 i₁ i₂ hi1 hi2 hget1 hget2
    exact strip_col_order_L W hq P_L hPL γL hγL_ord h2.hM_lt h2.hLD_cyc.2.1 h2.hD_get_γL hi_BR_BL
      (hi_TL_TR.trans hi_TR_BR) hk1 hk2 r₁ r₂ h12 hr1a hr1b hr2a hr2b hc1 hc2 hi1 hi2 hget1 hget2
  · intro k hk r hr1 hr2 hcell
    obtain ⟨m, _, hmL, hmeq⟩ := strip_col_in_γ_int W P_R γR hvTR_cell hvBR_cell hPR_to_γ hk r hr1 hr2 hcell
    obtain ⟨hidx_lt, hget⟩ := h2.hD_get_γR m hmL
    exact ⟨M + m, hidx_lt, by omega, hget.trans hmeq⟩
  · intro k₁ k₂ hk1 hk2 r₁ r₂ h12 hr1a hr1b hr2a hr2b hc1 hc2 j₁ j₂ hj1 hj2 hget1 hget2
    exact strip_col_order_R W hq P_R hPR γR hγR_ord h2.hLD_cyc.2.1 h2.hD_get_γR
      hk1 hk2 r₁ r₂ h12 hr1a hr1b hr2a hr2b hc1 hc2 hj1 hj2 hget1 hget2


end Workspace

end MinorDecomp

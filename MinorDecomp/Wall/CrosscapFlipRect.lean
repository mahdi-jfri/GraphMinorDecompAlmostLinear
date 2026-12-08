module

public import MinorDecomp.Wall.CrosscapFlipRectBase
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Case 2 of `[GSW, Lemma 7.1]` for crosscap transactions: split rectangles `M_RecX`, `M_RecY`

Given `ctx : FlipRectsCtx` from `CrosscapFlipRectBase.lean` (with cut columns
`colCutL = sk + 16` and `colCutR = sk + 20 + w' + 2`), this file classifies non-vortex cells into
`inRecX` and `inRecY` via `T.shrunkFace arcChoice i`, proves that all interior columns and all 16
retained cycle arcs `ArcX m`, `ArcY m` (`m : Fin 16`) lie strictly inside `inRecX` / `inRecY`,
establishes the nested rung attachment ordering along `f_GapL` / `f_GapR`, and proves the terminal
and containment properties of the remaining strip edges `E_rem` (including `E_rem ⊆ I_1 ⊆ CI_{15}`).
-/

namespace MinorDecomp

namespace Wall

/-! ## 1. General shrunk-face, cycle-society vertex, and vertex-orbit helpers -/

section Helpers

public lemma cc_shrunkFace_appearsAround {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    (i : Fin R.cells.length) :
    T.map.AppearsAround (T.shrunkFace arcChoice i) R.cells[i].ports := by
  by_cases hi : i.1 = R.center
  · simp only [TracedMap.shrunkFace, dite_eq_left hi]
    have hlt : R.center < R.cells.length := hi ▸ i.2
    have hfin : i = ⟨R.center, hlt⟩ := Fin.ext hi
    rw [hfin]; exact T.center_appears hlt
  · have hnd := (hR.cell_props (List.getElem_mem i.2)).1
    have hle : R.cells[i].ports.length ≤ 3 := hCyl.2 i hi
    exact NodeMap.appearsAround_of_ports_le_three T.valid hle hnd fun p hp =>
      let ⟨z, hzf, hlz⟩ := TracedMap.port_in_shrunkFace hCyl T arcChoice i hp
      ⟨z, hzf.symm, hlz⟩

public lemma cc_shrunkFace_ne_outer {S : Society} {R : Rendition} (T : TracedMap S R)
    (arcChoice : Fin R.cells.length → Bool) (i : Fin R.cells.length) :
    ¬ T.map.SameFace (T.shrunkFace arcChoice i) T.outerFlag := by
  unfold TracedMap.shrunkFace
  split_ifs with h1 h2
  · exact fun h => T.outer_ne_center h.symm
  · exact (T.cell_ne_outer i h1).2
  · exact (T.cell_ne_outer i h1).1

public lemma cc_shrunkFace_disj {S : Society} {R : Rendition} (T : TracedMap S R)
    (arcChoice : Fin R.cells.length → Bool) {i j : Fin R.cells.length} (hij : i ≠ j) :
    ¬ T.map.SameFace (T.shrunkFace arcChoice i) (T.shrunkFace arcChoice j) := by
  unfold TracedMap.shrunkFace
  by_cases hi : i.1 = R.center <;> by_cases hj : j.1 = R.center
  · exact (hij (Fin.ext (hi.trans hj.symm))).elim
  · simp only [dite_eq_left hi, dite_eq_right hj]
    split_ifs
    · exact fun h => (T.cell_ne_center j hj).2 h.symm
    · exact fun h => (T.cell_ne_center j hj).1 h.symm
  · simp only [dite_eq_right hi, dite_eq_left hj]
    split_ifs
    · exact (T.cell_ne_center i hi).2
    · exact (T.cell_ne_center i hi).1
  · simp only [dite_eq_right hi, dite_eq_right hj]
    have hd := T.cells_face_disjoint i j hi hj hij
    split_ifs
    · exact hd.2.2.2
    · exact hd.2.2.1
    · exact hd.2.1
    · exact hd.1

/-- Every cycle `C r` with `r.1 + 1 < s` is disjoint from `S.sites`. -/
public lemma cc_ring_avoids_sites {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (r : Fin s) (hr : r.1 + 1 < s) :
    ∀ v ∈ (C r).verts, v ∉ S.sites := by
  intro v hv hvS
  let r' : Fin s := ⟨r.1 + 1, hr⟩
  let Γ' := T.fullTrace hR (hN.grounded r') (hN.avoids_center r')
  have hv_O : v ∈ (T.outerSubgraph arcChoice Γ').verts := by
    obtain ⟨f0, hsf, pos, _, _, hlab⟩ := T.outer_appears
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hvS
    right
    refine ⟨T.map.faceStep^[pos ⟨idx, hidx⟩] f0, hlab ⟨idx, hidx⟩, ?_⟩
    exact (Map.sameFace_iff_eqvGen.mp
      ((T.map.toMap.sameFace_faceStep_iterate f0 _).symm.trans hsf.symm)).mono fun _ _ h => Or.inl h
  exact Set.disjoint_left.mp
    (T.lemma_10_3_part1 hR hCyl arcChoice hN (show r < r' from Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))).1
    (Or.inr hv) (Or.inl hv_O)

/-- Helper: if `r_prev, r_next ∈ Γ` are `t1`-adjacent on a simple cycle `Γ`, and `z` is at the
shared vertex (`SameVertex z r_next`) and is `SameEdge` with some `c ∈ Γ`, then `z` is `SameEdge`
with `r_next` or `r_prev`. -/
private lemma cc_onCycle_at_t1_adj {M : Map} (hM : M.IsClosed) {Γ : List (Fin M.F)} (hΓ : M.IsCycle Γ)
    {r_prev r_next : Fin M.F} (hp : r_prev ∈ Γ) (hn : r_next ∈ Γ)
    (ht1 : M.t1 r_next = M.t0 r_prev) {z : Fin M.F}
    (hsv : M.SameVertex z r_next) (hon : M.OnCycle Γ z) :
    M.SameEdge r_next z ∨ M.SameEdge r_prev z := by
  obtain ⟨c, hc, hse⟩ := hon
  obtain ⟨ic, hic, rfl⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨inext, hinext, hrn_eq⟩ := List.mem_iff_getElem.mp hn
  obtain ⟨iprev, hiprev, hrp_eq⟩ := List.mem_iff_getElem.mp hp
  have hprev_next : (iprev + 1) % Γ.length = inext := by
    by_contra hne
    have h1 := hΓ.2.2.2 ⟨iprev, hiprev⟩
    have hsv_pn : M.SameVertex (M.t0 (Γ[iprev]'hiprev)) (Γ[inext]'hinext) := by
      rw [hrp_eq, hrn_eq, ← ht1]; exact (M.sameVertex_t1 r_next).symm
    exact hΓ.2.1 ⟨(iprev + 1) % Γ.length, Nat.mod_lt _ hΓ.1⟩ ⟨inext, hinext⟩
      (fun e => hne (congrArg Fin.val e)) (h1.symm.trans hsv_pn)
  rcases (M.sameEdge_iff hM).mp hse with rfl | rfl | rfl | rfl
  · have heq : ic = inext := by
      by_contra hne
      exact hΓ.2.1 ⟨ic, hic⟩ ⟨inext, hinext⟩ (fun e => hne (congrArg Fin.val e)) (hrn_eq ▸ hsv)
    left; exact (by subst heq; rw [hrn_eq]; exact M.sameEdge_refl _)
  · have heq_mod : (ic + 1) % Γ.length = inext := by
      by_contra hne
      exact hΓ.2.1 ⟨(ic + 1) % Γ.length, Nat.mod_lt _ hΓ.1⟩ ⟨inext, hinext⟩
        (fun e => hne (congrArg Fin.val e)) ((hΓ.2.2.2 ⟨ic, hic⟩).symm.trans (hrn_eq ▸ hsv))
    have heq : ic = iprev := by
      have h1 : ic < Γ.length := hic; have h2 : iprev < Γ.length := hiprev
      have hm : (ic + 1) % Γ.length = (iprev + 1) % Γ.length := heq_mod.trans hprev_next.symm
      by_cases ha : ic + 1 < Γ.length <;> by_cases hb : iprev + 1 < Γ.length
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hm; omega
      · rw [Nat.mod_eq_of_lt ha, show iprev + 1 = Γ.length by omega, Nat.mod_self] at hm; omega
      · rw [show ic + 1 = Γ.length by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at hm; omega
      · omega
    right; exact (by subst heq; rw [hrp_eq]; exact M.sameEdge_t0 _)
  · have heq : ic = inext := by
      by_contra hne
      exact hΓ.2.1 ⟨ic, hic⟩ ⟨inext, hinext⟩ (fun e => hne (congrArg Fin.val e))
        ((M.sameVertex_t2 _).trans (hrn_eq ▸ hsv))
    left; exact (by subst heq; rw [hrn_eq]; exact M.sameEdge_t2 _)
  · have heq_mod : (ic + 1) % Γ.length = inext := by
      by_contra hne
      have hsv' : M.SameVertex (M.t2 (M.t0 (Γ[ic]'hic))) (Γ[inext]'hinext) := by
        rw [← hM.t0_t2]; exact hrn_eq ▸ hsv
      have hsv2 : M.SameVertex (M.t0 (Γ[ic]'hic)) (Γ[inext]'hinext) :=
        (M.sameVertex_t2 (M.t0 (Γ[ic]'hic))).trans hsv'
      exact hΓ.2.1 ⟨(ic + 1) % Γ.length, Nat.mod_lt _ hΓ.1⟩ ⟨inext, hinext⟩
        (fun e => hne (congrArg Fin.val e)) ((hΓ.2.2.2 ⟨ic, hic⟩).symm.trans hsv2)
    have heq : ic = iprev := by
      have h1 : ic < Γ.length := hic; have h2 : iprev < Γ.length := hiprev
      have hm : (ic + 1) % Γ.length = (iprev + 1) % Γ.length := heq_mod.trans hprev_next.symm
      by_cases ha : ic + 1 < Γ.length <;> by_cases hb : iprev + 1 < Γ.length
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hm; omega
      · rw [Nat.mod_eq_of_lt ha, show iprev + 1 = Γ.length by omega, Nat.mod_self] at hm; omega
      · rw [show ic + 1 = Γ.length by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at hm; omega
      · omega
    right; exact (by subst heq; rw [hrp_eq]; exact (M.sameEdge_t2 _).trans (M.sameEdge_t0 _))

/-- Endpoints of edge `k` of a valid path `P` belong to the cell owning edge `k`. -/
private lemma cc_cell_of_path_edge_ports {S : Society} {R : Rendition}
    (hR : R.IsRendition S) {P : Path}
    (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    {k : ℕ} (hk : k < P.edges.length) :
    let he : P.edges[k]'hk < S.graph.m := (hP.2.2.2.2 ⟨k, hk⟩).1
    let i := Rendition.cellOfEdge hR he
    P.verts[k]'(by have := hP.2.2.1; omega) ∈ R.cells[i].verts ∧
    P.verts[k + 1]'(by have := hP.2.2.1; omega) ∈ R.cells[i].verts := by
  intro he i
  have hmem : P.edges[k]'hk ∈ R.cells[i].edges := Rendition.cellOfEdge_mem hR he
  obtain ⟨_, hu, hv⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) hmem
  have hjo := (hP.2.2.2.2 ⟨k, hk⟩).2.2
  have hlen := hP.2.2.1
  rw [List.getD_eq_getElem P.verts 0 (by omega), List.getD_eq_getElem P.verts 0 (by omega)] at hjo
  rcases hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1.symm ▸ hu, h2.symm ▸ hv⟩
  · exact ⟨h2.symm ▸ hv, h1.symm ▸ hu⟩

/-- Build a `Path` along a rotated cycle `C.verts.rotate rot` from index `lo` to `hi` (`lo ≤ hi < len`). -/
private def cycleSlicePath (C : Cycle) (rot lo hi : ℕ) (hlo : lo ≤ hi)
    (hhi : hi < C.verts.length) (heq_len : C.edges.length = C.verts.length) : Path where
  verts := List.ofFn fun d : Fin (hi - lo + 1) =>
    (C.verts.rotate rot)[lo + d.1]'(by rw [List.length_rotate]; omega)
  edges := List.ofFn fun d : Fin (hi - lo) =>
    (C.edges.rotate rot)[lo + d.1]'(by rw [List.length_rotate, heq_len]; omega)

private lemma cycleSlicePath_isPathIn {G : Graph} {C : Cycle} (hC : C.IsCycleIn G)
    (rot lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < C.verts.length) :
    let P := cycleSlicePath C rot lo hi hlo hhi hC.2.1
    P.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
    P.verts.length = hi - lo + 1 ∧
    P.first = (C.verts.rotate rot)[lo]'(by rw [List.length_rotate]; omega) ∧
    P.last = (C.verts.rotate rot)[hi]'(by rw [List.length_rotate]; omega) ∧
    (∀ k (hk : k < P.verts.length),
      P.verts[k]'hk = (C.verts.rotate rot)[lo + k]'(by rw [List.length_rotate]; simp only [P, cycleSlicePath, List.length_ofFn] at hk; omega)) ∧
    (∀ e ∈ P.edges, e ∈ C.edges) := by
  intro P
  have hL : 0 < C.verts.length := hC.1
  have hnd : (C.verts.rotate rot).Nodup := List.nodup_rotate.mpr hC.2.2.1
  have hne : P.verts ≠ [] := List.ne_nil_of_length_pos (by simp [P, cycleSlicePath])
  have hlen : P.verts.length = hi - lo + 1 := by simp [P, cycleSlicePath]
  have hElen : P.edges.length = hi - lo := by simp [P, cycleSlicePath]
  have hgetV : ∀ k (hk : k < P.verts.length),
      P.verts[k]'hk = (C.verts.rotate rot)[lo + k]'(by rw [List.length_rotate]; omega) := fun k hk => by
    simp only [P, cycleSlicePath, List.getElem_ofFn]
  have hp : P.IsPathIn G {v | v < G.n} {e | e < G.m} := by
    refine ⟨hne, ?_, by simp [P, cycleSlicePath], fun v hv => ?_, fun ⟨k, hk⟩ => ?_⟩
    · simp only [P, cycleSlicePath, List.nodup_ofFn]
      intro a b hab; exact Fin.ext (by have := (hnd.getElem_inj_iff).mp hab; omega)
    · simp only [P, cycleSlicePath, List.mem_ofFn] at hv
      obtain ⟨_, rfl⟩ := hv
      exact hC.2.2.2.2.1 _ (List.mem_rotate.mp (List.getElem_mem _))
    · have hk' : k < hi - lo := by simpa [P, cycleSlicePath] using hk
      have he_eq : P.edges[k]'hk = C.edges[(lo + k + rot) % C.verts.length]'(by rw [hC.2.1]; exact Nat.mod_lt _ hL) := by
        simp only [P, cycleSlicePath, List.getElem_ofFn]
        rw [List.getElem_rotate]; congr 1; simp [hC.2.1]
      let idx := (lo + k + rot) % C.verts.length
      have hidx_e : idx < C.edges.length := by rw [hC.2.1]; exact Nat.mod_lt _ hL
      obtain ⟨hlt, hjo⟩ := hC.2.2.2.2.2 ⟨idx, hidx_e⟩
      refine ⟨he_eq ▸ hlt, he_eq ▸ hlt, ?_⟩
      have hk1 : k < P.verts.length := by omega
      have hk2 : k + 1 < P.verts.length := by omega
      rw [List.getD_eq_getElem P.verts 0 hk1, List.getD_eq_getElem P.verts 0 hk2,
          hgetV k hk1, hgetV (k + 1) hk2,
          List.getElem_rotate, List.getElem_rotate]
      have h1 : C.verts.getD idx 0 = C.verts[idx]'(Nat.mod_lt _ hL) := List.getD_eq_getElem _ _ _
      have h2 : C.verts.getD ((idx + 1) % C.verts.length) 0 =
          C.verts[(idx + 1) % C.verts.length]'(Nat.mod_lt _ hL) := List.getD_eq_getElem _ _ _
      rw [h1, h2] at hjo
      have hnext : (idx + 1) % C.verts.length = (lo + (k + 1) + rot) % C.verts.length := by
        dsimp only [idx]; rw [Nat.mod_add_mod]; congr 1; omega
      have hge : G.edge ⟨P.edges[k]'hk, he_eq ▸ hlt⟩ = G.edge ⟨C.edges[idx]'hidx_e, hlt⟩ := by
        congr 1; exact Fin.ext he_eq
      change Joins (G.edge ⟨P.edges[k]'hk, he_eq ▸ hlt⟩) _ _
      rw [hge]; simpa only [Fin.getElem_fin, hnext] using hjo
  refine ⟨hp, hlen, ?_, ?_, hgetV, fun e he => ?_⟩
  · rw [← path_verts_zero_nf hne, hgetV 0 (by omega)]; simp only [Nat.add_zero]
  · rw [← path_verts_last_nf hne, hgetV (P.verts.length - 1) (by omega)]
    congr 1; omega
  · simp only [P, cycleSlicePath, List.mem_ofFn] at he
    obtain ⟨_, rfl⟩ := he; exact List.mem_rotate.mp (List.getElem_mem _)

end Helpers

/-! ## 2. Cell membership (`inRecX`, `inRecY`), interior columns, 16 cycle arcs, and rung order -/

section InRecMembership

/-- Cell classification for the X-side rectangle `RecX`: non-center cell `i` whose shrunk face
lies on `side_X` of `Γ_RecX` in `M_rim`. -/
@[expose] public def inRecX {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    (i : Fin R.cells.length) : Prop :=
  i.1 ≠ R.center ∧
  onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR (T.shrunkFace arcChoice i))

/-- Cell classification for the Y-side rectangle `RecY`: non-center cell `i` whose shrunk face
lies on `side_Y` of `Γ_RecY` in `M_rim`. -/
@[expose] public def inRecY {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    (i : Fin R.cells.length) : Prop :=
  i.1 ≠ R.center ∧
  onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR (T.shrunkFace arcChoice i))

public lemma inRecX_disj_inRecY {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    {i : Fin R.cells.length} (hX : inRecX ctx i) (hY : inRecY ctx i) : False :=
  ctx.hsides_disj (ctx.rim.embR (T.shrunkFace arcChoice i)) (Or.inl hX.2) (Or.inl hY.2)

/-- Any non-center cell `i` containing a society vertex `x ∈ ctx.inX` satisfies `inRecX ctx i`. -/
public lemma cc_cell_at_inX_inRecX {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    {i : Fin R.cells.length} (hi : i.1 ≠ R.center)
    {x : ℕ} (hx_in : x ∈ ctx.inX) (hx_cell : x ∈ R.cells[i].verts) :
    inRecX ctx i := by
  let r := ctx.rim
  obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hx_in
  have hj_rim : j + 1 < ctx.rimX.length := by have := ctx.hrimX_len; omega
  obtain ⟨ht1, hlab_r, hside_r, hm1, hm2⟩ := ctx.hrimX_t1_adj j hj_rim
  have hlab_x : r.M_rim.lab (r.M_rim.t0 (ctx.rimX[j]'(Nat.lt_of_succ_lt hj_rim))) = some x :=
    hlab_r.trans (congrArg some hgj)
  have hx_node : R.map.IsNode x := (T.isNode_iff x).mp ((r.hMr_node x).mp ⟨_, hlab_x⟩)
  have hx_port : x ∈ R.cells[i].ports := hR.node_in_cell_is_port (List.getElem_mem i.2) hx_cell hx_node
  obtain ⟨z, hzf, hlz⟩ := TracedMap.port_in_shrunkFace hCyl T arcChoice i hx_port
  have hlab_z : r.M_rim.lab (r.embR z) = some x := (r.hMr_lab z).trans hlz
  have hsv : r.M_rim.SameVertex (r.embR z) (r.M_rim.t0 (ctx.rimX[j]'(Nat.lt_of_succ_lt hj_rim))) :=
    r.hMr_val.2.2 _ _ x hlab_z hlab_x
  have hnot_on : ¬ r.M_rim.OnCycle ctx.Γ_RecX (r.embR z) := fun hon => by
    rcases cc_onCycle_at_t1_adj r.hMr_val.1 ctx.hΓX_cycle hm1 hm2 ht1 hsv hon with h1 | h2
    · exact ctx.hrimX_new _ (List.getElem_mem (Nat.lt_of_succ_lt hj_rim)) z ((r.M_rim.toMap.sameEdge_t0 _).trans h1)
    · exact ctx.hrimX_new _ (List.getElem_mem hj_rim) z ((r.M_rim.toMap.sameEdge_t0 _).trans h2)
  have hne_out : ¬ T.map.SameFace T.outerFlag (T.shrunkFace arcChoice i) :=
    fun h => cc_shrunkFace_ne_outer T arcChoice i h.symm
  have hsf_r : r.M_rim.SameFace (r.embR (T.shrunkFace arcChoice i)) (r.embR z) :=
    ((r.hMr_unt _ hne_out).2.2.1 z).mpr hzf.symm
  have hsfs1 : r.M_rim.SameFaceSide ctx.Γ_RecX (r.embR (T.shrunkFace arcChoice i)) (r.embR z) :=
    (Map.sameFace_iff_eqvGen.mp hsf_r).mono fun _ _ h => Or.inl h
  have hsfs2 : r.M_rim.SameFaceSide ctx.Γ_RecX (r.embR z)
      (r.M_rim.t2 (r.M_rim.t0 (ctx.rimX[j]'(Nat.lt_of_succ_lt hj_rim)))) :=
    cc_sameFaceSide_off_two_t1_adj_cycle_edges r.hMr_val.1 r.hMr_chi ctx.hΓX_cycle hm1 hm2 ht1 hsv hnot_on
  exact ⟨hi, Relation.EqvGen.trans _ _ _ hsfs1 (Relation.EqvGen.trans _ _ _ hsfs2 hside_r)⟩

/-- Any non-center cell `i` containing a society vertex `y ∈ ctx.inY` satisfies `inRecY ctx i`. -/
public lemma cc_cell_at_inY_inRecY {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    {i : Fin R.cells.length} (hi : i.1 ≠ R.center)
    {y : ℕ} (hy_in : y ∈ ctx.inY) (hy_cell : y ∈ R.cells[i].verts) :
    inRecY ctx i := by
  let r := ctx.rim
  have hy_rev : y ∈ ctx.inY.reverse := List.mem_reverse.mpr hy_in
  obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hy_rev
  have hj_rim : j + 1 < ctx.rimY_fwd.length := by
    have := ctx.hrimY_len; rw [List.length_reverse] at hj; omega
  obtain ⟨ht1, hlab_r, hside_r, hm1, hm2⟩ := ctx.hrimY_t1_adj j hj_rim
  have hlab_y : r.M_rim.lab (ctx.rimY_fwd[j + 1]'hj_rim) = some y := hlab_r.trans (congrArg some hgj)
  have hy_node : R.map.IsNode y := (T.isNode_iff y).mp ((r.hMr_node y).mp ⟨_, hlab_y⟩)
  have hy_port : y ∈ R.cells[i].ports := hR.node_in_cell_is_port (List.getElem_mem i.2) hy_cell hy_node
  obtain ⟨z, hzf, hlz⟩ := TracedMap.port_in_shrunkFace hCyl T arcChoice i hy_port
  have hlab_z : r.M_rim.lab (r.embR z) = some y := (r.hMr_lab z).trans hlz
  have hsv : r.M_rim.SameVertex (r.embR z) (ctx.rimY_fwd[j + 1]'hj_rim) :=
    r.hMr_val.2.2 _ _ y hlab_z hlab_y
  have hnot_on : ¬ r.M_rim.OnCycle ctx.Γ_RecY (r.embR z) := fun hon => by
    rcases cc_onCycle_at_t1_adj r.hMr_val.1 ctx.hΓY_cycle hm1 hm2 ht1 hsv hon with h1 | h2
    · exact ctx.hrimY_new _ (List.getElem_mem hj_rim) z h1
    · exact ctx.hrimY_new _ (List.getElem_mem (Nat.lt_of_succ_lt hj_rim)) z h2
  have hne_out : ¬ T.map.SameFace T.outerFlag (T.shrunkFace arcChoice i) :=
    fun h => cc_shrunkFace_ne_outer T arcChoice i h.symm
  have hsf_r : r.M_rim.SameFace (r.embR (T.shrunkFace arcChoice i)) (r.embR z) :=
    ((r.hMr_unt _ hne_out).2.2.1 z).mpr hzf.symm
  have hsfs1 : r.M_rim.SameFaceSide ctx.Γ_RecY (r.embR (T.shrunkFace arcChoice i)) (r.embR z) :=
    (Map.sameFace_iff_eqvGen.mp hsf_r).mono fun _ _ h => Or.inl h
  have hsfs2 : r.M_rim.SameFaceSide ctx.Γ_RecY (r.embR z) (r.M_rim.t2 (ctx.rimY_fwd[j + 1]'hj_rim)) :=
    cc_sameFaceSide_off_two_t1_adj_cycle_edges r.hMr_val.1 r.hMr_chi ctx.hΓY_cycle hm1 hm2 ht1 hsv hnot_on
  exact ⟨hi, Relation.EqvGen.trans _ _ _ hsfs1 (Relation.EqvGen.trans _ _ _ hsfs2 hside_r)⟩

/-- Helper: lift `cc_rail_cells_uniform_side` to `inRecX ctx`. -/
private lemma cc_path_inRecX_of_first_cell {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    {Q : Path} (hQp : Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hQ_no_ctr : ∀ e ∈ Q.edges, e ∉ (R.cells[R.center]'hCyl.1).edges)
    (hQ_pos : 0 < Q.edges.length)
    (hQ_in_off : ∀ v ∈ Q.inner, v ∉ ([ctx.xXL] ++ ctx.inXL ++ [ctx.vXL] ++ ctx.inG0X ++ [ctx.vXR] ++ ctx.inXR.reverse ++ [ctx.xXR] ++ ctx.inX.reverse))
    (hfirst : inRecX ctx (Rendition.cellOfEdge hR (hQp.2.2.2.2 ⟨0, hQ_pos⟩).1)) :
    ∀ k (hk : k < Q.edges.length), inRecX ctx (Rendition.cellOfEdge hR (hQp.2.2.2.2 ⟨k, hk⟩).1) := by
  let r := ctx.rim
  let bdryX := [ctx.xXL] ++ ctx.inXL ++ [ctx.vXL] ++ ctx.inG0X ++ [ctx.vXR] ++ ctx.inXR.reverse ++ [ctx.xXR] ++ ctx.inX.reverse
  have hcell_ne : ∀ k (hk : k < Q.edges.length), (Rendition.cellOfEdge hR (hQp.2.2.2.2 ⟨k, hk⟩).1).1 ≠ R.center := by
    intro k hk hctr
    have heq : R.cells[Rendition.cellOfEdge hR (hQp.2.2.2.2 ⟨k, hk⟩).1] = R.cells[R.center]'hCyl.1 := by
      simp only [Fin.getElem_fin]; congr 1
    exact hQ_no_ctr _ (List.getElem_mem hk) (heq ▸ Rendition.cellOfEdge_mem hR _)
  have hunif := cc_rail_cells_uniform_side hR (fun i => r.embR (T.shrunkFace arcChoice i))
    (fun i => (r.hMr_unt _ (fun h => cc_shrunkFace_ne_outer T arcChoice i h.symm)).2.2.2 _
      (cc_shrunkFace_appearsAround T hR hCyl arcChoice i))
    (fun u z₁ z₂ hl1 hl2 hnb => cc_node_sameSide_off_bdry r.hMr_val ctx.hΓX_step_labs u z₁ z₂ hl1 hl2 hnb)
    hQp (by have := hQp.2.2.1; omega) hQ_in_off ctx.side_X
    ⟨Rendition.cellOfEdge hR (hQp.2.2.2.2 ⟨0, hQ_pos⟩).1, Rendition.cellOfEdge_mem hR _, hfirst.2⟩
  intro k hk
  exact ⟨hcell_ne k hk, hunif _ ⟨_, List.getElem_mem hk, Rendition.cellOfEdge_mem hR _⟩⟩

/-- Helper: lift `cc_rail_cells_uniform_side` to `inRecY ctx`. -/
private lemma cc_path_inRecY_of_first_cell {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    {Q : Path} (hQp : Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hQ_no_ctr : ∀ e ∈ Q.edges, e ∉ (R.cells[R.center]'hCyl.1).edges)
    (hQ_pos : 0 < Q.edges.length)
    (hQ_in_off : ∀ v ∈ Q.inner, v ∉ ([ctx.yYR] ++ ctx.inYR ++ [ctx.vYR] ++ ctx.inG0Y ++ [ctx.vYL] ++ ctx.inYL.reverse ++ [ctx.yYL] ++ ctx.inY.reverse))
    (hfirst : inRecY ctx (Rendition.cellOfEdge hR (hQp.2.2.2.2 ⟨0, hQ_pos⟩).1)) :
    ∀ k (hk : k < Q.edges.length), inRecY ctx (Rendition.cellOfEdge hR (hQp.2.2.2.2 ⟨k, hk⟩).1) := by
  let r := ctx.rim
  have hcell_ne : ∀ k (hk : k < Q.edges.length), (Rendition.cellOfEdge hR (hQp.2.2.2.2 ⟨k, hk⟩).1).1 ≠ R.center := by
    intro k hk hctr
    have heq : R.cells[Rendition.cellOfEdge hR (hQp.2.2.2.2 ⟨k, hk⟩).1] = R.cells[R.center]'hCyl.1 := by
      simp only [Fin.getElem_fin]; congr 1
    exact hQ_no_ctr _ (List.getElem_mem hk) (heq ▸ Rendition.cellOfEdge_mem hR _)
  have hunif := cc_rail_cells_uniform_side hR (fun i => r.embR (T.shrunkFace arcChoice i))
    (fun i => (r.hMr_unt _ (fun h => cc_shrunkFace_ne_outer T arcChoice i h.symm)).2.2.2 _
      (cc_shrunkFace_appearsAround T hR hCyl arcChoice i))
    (fun u z₁ z₂ hl1 hl2 hnb => cc_node_sameSide_off_bdry r.hMr_val ctx.hΓY_step_labs u z₁ z₂ hl1 hl2 hnb)
    hQp (by have := hQp.2.2.1; omega) hQ_in_off ctx.side_Y
    ⟨Rendition.cellOfEdge hR (hQp.2.2.2.2 ⟨0, hQ_pos⟩).1, Rendition.cellOfEdge_mem hR _, hfirst.2⟩
  intro k hk
  exact ⟨hcell_ne k hk, hunif _ ⟨_, List.getElem_mem hk, Rendition.cellOfEdge_mem hR _⟩⟩

/-- For every interior column `colCutL < col < colCutR`, every cell owning an edge of the X-prefix
`pathSlice (D.pO col) 0 k_X` (`k_X = cc_firstNodeIdx_X`) satisfies `inRecX ctx`. -/
public lemma cc_col_prefix_inRecX {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs2 : 2 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    (col : Fin w) (hL : colCutL < col) (hR_lt : col < colCutR) :
    let kX := cc_firstNodeIdx_X hS hCyl hw2 hP D col
    let hkX_lt : kX < (D.pO col).verts.length := (cc_firstNodeIdx_X_spec hS hCyl hw2 hP D col).2.2.1.1
    let Q := pathSlice (D.pO col) 0 kX (Nat.zero_le _) hkX_lt
    Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
    0 < Q.edges.length ∧
    Q.first = D.xs col ∧
    Q.last = (D.pO col).verts[kX]'hkX_lt ∧
    (∀ e (he : e < S.graph.m), e ∈ Q.edges → inRecX ctx (Rendition.cellOfEdge hR he)) := by
  classical
  intro kX hkX_lt Q
  let r0 : Fin s := ⟨0, hs⟩
  obtain ⟨hk_lo, hk_hi, ⟨_, hv_nd⟩, hk_min⟩ := cc_firstNodeIdx_X_spec hS hCyl hw2 hP D col
  have hk_pos : 0 < kX := by
    by_contra h0; have hk0 : kX = 0 := by omega
    have hv0 : (D.pO col).verts[kX]'hkX_lt ∈ S.sites := by
      have hge : (D.pO col).verts[kX]'hkX_lt = (D.pO col).first := by
        rw [← path_verts_zero_nf (D.hpO_path col).1.1]; congr 1
      rw [hge, D.hpO_first col]; exact isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X col)
    exact cc_site_not_CI0 (arcChoice := arcChoice) hCyl hs2 hN hv0
      (Or.inr ((D.hxy_mem_C col r0 kX hkX_lt).mpr (Or.inl ⟨hk_lo, hk_hi⟩)))
  have hQp : Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    pathSlice_isPathIn (D.hpO_path col).1 _ _
  have hQlen : Q.verts.length = kX + 1 := by dsimp only [Q]; rw [pathSlice_length]; omega
  have hQelen : Q.edges.length = kX := by have := hQp.2.2.1; omega
  have hQf : Q.first = D.xs col := by
    rw [← path_verts_zero_nf hQp.1]; dsimp only [Q]; rw [pathSlice_getElem]
    simpa only [Nat.zero_add, path_verts_zero_nf (D.hpO_path col).1.1] using D.hpO_first col
  have hQl : Q.last = (D.pO col).verts[kX]'hkX_lt := by
    rw [← path_verts_last_nf hQp.1]; dsimp only [Q]; rw [pathSlice_getElem]
    congr 1; rw [pathSlice_length]; omega
  have hno_ctr := cc_prefixX_avoids_center hCyl D col hk_hi hkX_lt
  have hxs_inX : D.xs col ∈ ctx.inX := by
    have hsmX := D.xs_idxOf_strictMono hS hP
    have hndX : X.Nodup := isSegmentList_nodup hS.2.1 hP.2.2.1
    have h1 : X.idxOf (D.xs colCutL) < X.idxOf (D.xs col) := hsmX hL
    have h2 : X.idxOf (D.xs col) < X.idxOf (D.xs colCutR) := hsmX hR_lt
    have h3 : X.idxOf (D.xs colCutR) < X.length := List.idxOf_lt_length_iff.mpr (D.xs_mem_X colCutR)
    have hmem_sub : D.xs col ∈ D.subBankX colCutL colCutR := by
      unfold CrosscapOrthTransData.subBankX subSlice
      rw [List.mem_iff_getElem]
      refine ⟨X.idxOf (D.xs col) - X.idxOf (D.xs colCutL), by rw [List.length_take, List.length_drop]; omega, ?_⟩
      rw [List.getElem_take, List.getElem_drop]
      have hidx : X.idxOf (D.xs colCutL) + (X.idxOf (D.xs col) - X.idxOf (D.xs colCutL)) = X.idxOf (D.xs col) := by omega
      simpa only [hidx] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (D.xs_mem_X col))
    rw [← ctx.hX_cut, List.mem_append, List.mem_append, List.mem_singleton, List.mem_singleton] at hmem_sub
    rcases hmem_sub with (h | h) | h
    · exact absurd (congrArg X.idxOf (h.trans ctx.hxXL)) (ne_of_gt h1)
    · exact h
    · exact absurd (congrArg X.idxOf (h.trans ctx.hxXR)) (ne_of_lt h2)
  have hfirst_cell : inRecX ctx (Rendition.cellOfEdge hR (hQp.2.2.2.2 ⟨0, by omega⟩).1) := by
    have he_lt := (hQp.2.2.2.2 ⟨0, by omega⟩).1
    have hne_ctr : (Rendition.cellOfEdge hR he_lt).1 ≠ R.center := fun hctr => by
      have heq : R.cells[Rendition.cellOfEdge hR he_lt] = R.cells[R.center]'hCyl.1 := by
        simp only [Fin.getElem_fin]; congr 1
      exact hno_ctr _ (List.getElem_mem (by omega : 0 < Q.edges.length)) (heq ▸ Rendition.cellOfEdge_mem hR he_lt)
    have h0_in : Q.verts[0]'(by omega) ∈ R.cells[Rendition.cellOfEdge hR he_lt].verts :=
      (cc_cell_of_path_edge_ports hR hQp (by omega : 0 < Q.edges.length)).1
    have h0_eq : Q.verts[0]'(by omega) = D.xs col := (path_verts_zero_nf hQp.1).trans hQf
    exact cc_cell_at_inX_inRecX hCyl ctx hne_ctr hxs_inX (h0_eq ▸ h0_in)
  have hQ_in_off : ∀ v ∈ Q.inner,
      v ∉ ([ctx.xXL] ++ ctx.inXL ++ [ctx.vXL] ++ ctx.inG0X ++ [ctx.vXR] ++ ctx.inXR.reverse ++ [ctx.xXR] ++ ctx.inX.reverse) := by
    intro v hv hmem
    obtain ⟨hvQ, hv_nf, hv_nl⟩ := (Path.mem_inner_iff hQp.2.1 hQp.1 v).mp hv
    obtain ⟨idx, hidx, hgidx⟩ := List.mem_iff_getElem.mp hvQ
    have hg_pO : (D.pO col).verts[idx]'(by omega) = v := by
      dsimp only [Q] at hgidx; rw [pathSlice_getElem] at hgidx; simpa only [Nat.zero_add] using hgidx
    have hidx_pos : 0 < idx := Nat.pos_of_ne_zero fun h0 => hv_nf (by
      rw [hQf, ← hg_pO, ← D.hpO_first col, ← path_verts_zero_nf (D.hpO_path col).1.1]; congr 1)
    have hidx_lt : idx < kX := lt_of_le_of_ne (by omega) fun heq => hv_nl (by
      rw [hQl, ← hg_pO]; congr 1)
    have hv_in_pO : v ∈ (D.pO col).inner := by
      refine (Path.mem_inner_iff (D.hpO_path col).1.2.1 (D.hpO_path col).1.1 v).mpr ⟨hg_pO ▸ List.getElem_mem _, ?_, ?_⟩
      · intro h; rw [← path_verts_zero_nf (D.hpO_path col).1.1, ← hg_pO] at h
        have := ((D.hpO_path col).1.2.1.getElem_inj_iff).mp h; omega
      · intro h; rw [← path_verts_last_nf (D.hpO_path col).1.1, ← hg_pO] at h
        have := ((D.hpO_path col).1.2.1.getElem_inj_iff).mp h; have := D.hxy_ord col r0; omega
    have hnot_site : v ∉ S.sites := (D.hpO_path col).2 v hv_in_pO
    have hdisjL : v ∉ (D.pO colCutL).verts := fun hL' =>
      Set.disjoint_left.mp (D.hpO_disj col colCutL (ne_of_gt hL)) (hg_pO ▸ List.getElem_mem _) hL'
    have hdisjR : v ∉ (D.pO colCutR).verts := fun hR' =>
      Set.disjoint_left.mp (D.hpO_disj col colCutR (ne_of_lt hR_lt)) (hg_pO ▸ List.getElem_mem _) hR'
    simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hmem
    rcases hmem with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact hnot_site (h ▸ ctx.hxXL ▸ isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X colCutL))
    · have hPXL := ((ctx.hnds_XL_iff v).mp (by simp [h])).1
      rw [ctx.hPXL_eq] at hPXL
      obtain ⟨j, _, _, hj, hgj⟩ := (pathSlice_verts_mem _ _ v).mp hPXL
      exact hdisjL (hgj ▸ List.getElem_mem hj)
    · exact hdisjL (h ▸ ctx.hvXL_eq ▸ List.getElem_mem _)
    · obtain ⟨t, ht, _, _, rfl, hnd⟩ := (ctx.hG0X_iff v).mp (by simp [h])
      have hvC0 : ((D.ringCyc r0).verts.rotate (D.rot r0))[t]'ht ∈ (C r0).verts :=
        (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht))
      rw [← hg_pO] at hvC0 hnd
      rcases (D.hxy_mem_C col r0 idx (by omega)).mp hvC0 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hk_min idx (by omega) h1 hidx_lt hnd
      · have := D.hxy_ord col r0; change kX ≤ D.xHi col r0 at hk_hi; omega
    · exact hdisjR (h ▸ ctx.hvXR_eq ▸ List.getElem_mem _)
    · have hPXR := ((ctx.hnds_XR_iff v).mp (by simp [h])).1
      rw [ctx.hPXR_eq] at hPXR
      obtain ⟨j, _, _, hj, hgj⟩ := (pathSlice_verts_mem _ _ v).mp hPXR
      exact hdisjR (hgj ▸ List.getElem_mem hj)
    · exact hnot_site (h ▸ ctx.hxXR ▸ isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X colCutR))
    · have hXcut : v ∈ D.subBankX colCutL colCutR := by rw [← ctx.hX_cut]; simp [h]
      exact hnot_site (isSegmentList_subset hP.2.2.1 _ ((subSlice_sublist X _ _).subset hXcut))
  have hall := cc_path_inRecX_of_first_cell hCyl ctx hQp hno_ctr (by omega) hQ_in_off hfirst_cell
  refine ⟨hQp, by omega, hQf, hQl, fun e he heQ => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp heQ
  exact hall k hk

/-- For every interior column `colCutL < col < colCutR`, every cell owning an edge of the Y-suffix
`(pathSlice (D.pO col) k_Y (len - 1)).reverse` (`k_Y = cc_lastNodeIdx_Y`) satisfies `inRecY ctx`. -/
public lemma cc_col_suffix_inRecY {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs2 : 2 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    (col : Fin w) (hL : colCutL < col) (hR_lt : col < colCutR) :
    let kY := cc_lastNodeIdx_Y hS hCyl hw2 hP D col
    let hkY_lt : kY < (D.pO col).verts.length := (cc_lastNodeIdx_Y_spec hS hCyl hw2 hP D col).2.2.1.1
    let Q := (pathSlice (D.pO col) kY ((D.pO col).verts.length - 1) (Nat.le_sub_one_of_lt hkY_lt)
      (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hkY_lt) Nat.zero_lt_one)).reverse
    Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
    0 < Q.edges.length ∧
    Q.first = D.ys col ∧
    Q.last = (D.pO col).verts[kY]'hkY_lt ∧
    (∀ e (he : e < S.graph.m), e ∈ Q.edges → inRecY ctx (Rendition.cellOfEdge hR he)) := by
  classical
  intro kY hkY_lt Q
  let r0 : Fin s := ⟨0, hs⟩
  obtain ⟨hk_lo, hk_hi, ⟨_, hv_nd⟩, hk_max⟩ := cc_lastNodeIdx_Y_spec hS hCyl hw2 hP D col
  have hk_lt_last : kY < (D.pO col).verts.length - 1 := by
    by_contra hge; have hkeq : kY = (D.pO col).verts.length - 1 := by omega
    have hvl : (D.pO col).verts[kY]'hkY_lt ∈ S.sites := by
      have hge' : (D.pO col).verts[kY]'hkY_lt = (D.pO col).last := by
        rw [← path_verts_last_nf (D.hpO_path col).1.1]; congr 1
      rw [hge', D.hpO_last col]; exact isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y col)
    exact cc_site_not_CI0 (arcChoice := arcChoice) hCyl hs2 hN hvl
      (Or.inr ((D.hxy_mem_C col r0 kY hkY_lt).mpr (Or.inr ⟨hk_lo, hk_hi⟩)))
  let Qraw := pathSlice (D.pO col) kY ((D.pO col).verts.length - 1) (Nat.le_sub_one_of_lt hkY_lt)
    (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hkY_lt) Nat.zero_lt_one)
  have hQrawp : Qraw.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    pathSlice_isPathIn (D.hpO_path col).1 _ _
  have hQp : Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    Path.reverse_isPathIn hQrawp
  have hQraw_len : Qraw.verts.length = (D.pO col).verts.length - kY := by
    dsimp only [Qraw]; rw [pathSlice_length]; omega
  have hQlen : Q.verts.length = (D.pO col).verts.length - kY := by
    simp only [Q, Path.reverse, List.length_reverse]; exact hQraw_len
  have hQelen : Q.edges.length = (D.pO col).verts.length - 1 - kY := by have := hQp.2.2.1; omega
  have hQf : Q.first = D.ys col := by
    dsimp only [Q]; rw [Path.reverse_first hQrawp.1, ← path_verts_last_nf hQrawp.1]
    dsimp only [Qraw]; rw [pathSlice_getElem]
    have hidx : kY + (Qraw.verts.length - 1) = (D.pO col).verts.length - 1 := by omega
    have hge : (D.pO col).verts[kY + (Qraw.verts.length - 1)]'(by omega) =
        (D.pO col).verts[(D.pO col).verts.length - 1]'(by omega) := by congr 1
    exact hge.trans ((path_verts_last_nf (D.hpO_path col).1.1).trans (D.hpO_last col))
  have hQl : Q.last = (D.pO col).verts[kY]'hkY_lt := by
    dsimp only [Q]; rw [Path.reverse_last hQrawp.1, ← path_verts_zero_nf hQrawp.1]
    dsimp only [Qraw]; rw [pathSlice_getElem]; simp only [Nat.add_zero]
  have hno_ctr := cc_suffixY_avoids_center hCyl D col hk_lo hkY_lt
  have hys_inY : D.ys col ∈ ctx.inY := by
    have hsmY := D.ys_idxOf_strictMono hS hP
    have h1 : Y.idxOf (D.ys colCutL) < Y.idxOf (D.ys col) := hsmY hL
    have h2 : Y.idxOf (D.ys col) < Y.idxOf (D.ys colCutR) := hsmY hR_lt
    have h3 : Y.idxOf (D.ys colCutR) < Y.length := List.idxOf_lt_length_iff.mpr (D.ys_mem_Y colCutR)
    have hmem_sub : D.ys col ∈ (D.subBankY colCutL colCutR).reverse := by
      rw [List.mem_reverse]; unfold CrosscapOrthTransData.subBankY subSlice
      rw [List.mem_iff_getElem]
      refine ⟨Y.idxOf (D.ys col) - Y.idxOf (D.ys colCutL), by rw [List.length_take, List.length_drop]; omega, ?_⟩
      rw [List.getElem_take, List.getElem_drop]
      have hidx : Y.idxOf (D.ys colCutL) + (Y.idxOf (D.ys col) - Y.idxOf (D.ys colCutL)) = Y.idxOf (D.ys col) := by omega
      simpa only [hidx] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (D.ys_mem_Y col))
    rw [← ctx.hY_cut, List.mem_append, List.mem_append, List.mem_singleton, List.mem_singleton] at hmem_sub
    rcases hmem_sub with (h | h) | h
    · exact absurd (congrArg Y.idxOf (h.trans ctx.hyYR)) (ne_of_lt h2)
    · exact h
    · exact absurd (congrArg Y.idxOf (h.trans ctx.hyYL)) (ne_of_gt h1)
  have hfirst_cell : inRecY ctx (Rendition.cellOfEdge hR (hQp.2.2.2.2 ⟨0, by omega⟩).1) := by
    have he_lt := (hQp.2.2.2.2 ⟨0, by omega⟩).1
    have hne_ctr : (Rendition.cellOfEdge hR he_lt).1 ≠ R.center := fun hctr => by
      have heq : R.cells[Rendition.cellOfEdge hR he_lt] = R.cells[R.center]'hCyl.1 := by
        simp only [Fin.getElem_fin]; congr 1
      exact hno_ctr _ (List.getElem_mem (by omega : 0 < Q.edges.length)) (heq ▸ Rendition.cellOfEdge_mem hR he_lt)
    have h0_in : Q.verts[0]'(by omega) ∈ R.cells[Rendition.cellOfEdge hR he_lt].verts :=
      (cc_cell_of_path_edge_ports hR hQp (by omega : 0 < Q.edges.length)).1
    have h0_eq : Q.verts[0]'(by omega) = D.ys col := (path_verts_zero_nf hQp.1).trans hQf
    exact cc_cell_at_inY_inRecY hCyl ctx hne_ctr hys_inY (h0_eq ▸ h0_in)
  have hQ_in_off : ∀ v ∈ Q.inner,
      v ∉ ([ctx.yYR] ++ ctx.inYR ++ [ctx.vYR] ++ ctx.inG0Y ++ [ctx.vYL] ++ ctx.inYL.reverse ++ [ctx.yYL] ++ ctx.inY.reverse) := by
    intro v hv hmem
    obtain ⟨hvQ, hv_nf, hv_nl⟩ := (Path.mem_inner_iff hQp.2.1 hQp.1 v).mp hv
    have hvraw : v ∈ Qraw.verts := by simpa [Q, Path.reverse] using hvQ
    obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hvraw
    dsimp only [Qraw] at hgj; rw [pathSlice_getElem] at hgj
    let idx := kY + j
    have hidx_lt : idx < (D.pO col).verts.length := by omega
    have hg_pO : (D.pO col).verts[idx]'hidx_lt = v := hgj
    have hidx_gt : kY < idx := lt_of_le_of_ne (by dsimp only [idx]; omega) fun heq => hv_nl (by
      rw [hQl, ← hg_pO]; congr 1; exact heq.symm)
    have hidx_lt_l : idx < (D.pO col).verts.length - 1 := lt_of_le_of_ne (by omega) fun heq => hv_nf (by
      rw [hQf, ← hg_pO, ← D.hpO_last col, ← path_verts_last_nf (D.hpO_path col).1.1]; congr 1)
    have hv_in_pO : v ∈ (D.pO col).inner := by
      refine (Path.mem_inner_iff (D.hpO_path col).1.2.1 (D.hpO_path col).1.1 v).mpr ⟨hg_pO ▸ List.getElem_mem _, ?_, ?_⟩
      · intro h; rw [← path_verts_zero_nf (D.hpO_path col).1.1, ← hg_pO] at h
        have := ((D.hpO_path col).1.2.1.getElem_inj_iff).mp h; have := D.hxy_ord col r0; omega
      · intro h; rw [← path_verts_last_nf (D.hpO_path col).1.1, ← hg_pO] at h
        have := ((D.hpO_path col).1.2.1.getElem_inj_iff).mp h; omega
    have hnot_site : v ∉ S.sites := (D.hpO_path col).2 v hv_in_pO
    have hdisjL : v ∉ (D.pO colCutL).verts := fun hL' =>
      Set.disjoint_left.mp (D.hpO_disj col colCutL (ne_of_gt hL)) (hg_pO ▸ List.getElem_mem _) hL'
    have hdisjR : v ∉ (D.pO colCutR).verts := fun hR' =>
      Set.disjoint_left.mp (D.hpO_disj col colCutR (ne_of_lt hR_lt)) (hg_pO ▸ List.getElem_mem _) hR'
    simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hmem
    rcases hmem with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact hnot_site (h ▸ ctx.hyYR ▸ isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y colCutR))
    · have hPYR := ((ctx.hnds_YR_iff v).mp (by simp [h])).1
      rw [ctx.hPYR_eq] at hPYR
      have hraw : v ∈ (pathSlice (D.pO colCutR) ctx.kYR ((D.pO colCutR).verts.length - 1)
          (Nat.le_sub_one_of_lt ctx.hkYR_lt) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) ctx.hkYR_lt) Nat.zero_lt_one)).verts := by
        simpa [Path.reverse] using hPYR
      obtain ⟨j, _, _, hj, hgj⟩ := (pathSlice_verts_mem _ _ v).mp hraw
      exact hdisjR (hgj ▸ List.getElem_mem hj)
    · exact hdisjR (h ▸ ctx.hvYR_eq ▸ List.getElem_mem _)
    · obtain ⟨t, ht, _, _, rfl, hnd⟩ := (ctx.hG0Y_iff v).mp (by simp [h])
      have hvC0 : ((D.ringCyc r0).verts.rotate (D.rot r0))[t]'ht ∈ (C r0).verts :=
        (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht))
      rw [← hg_pO] at hvC0 hnd
      rcases (D.hxy_mem_C col r0 idx hidx_lt).mp hvC0 with ⟨_, h2⟩ | ⟨_, h2⟩
      · have := D.hxy_ord col r0; change D.yLo col r0 ≤ kY at hk_lo; omega
      · exact hk_max idx hidx_lt hidx_gt h2 hnd
    · exact hdisjL (h ▸ ctx.hvYL_eq ▸ List.getElem_mem _)
    · have hPYL := ((ctx.hnds_YL_iff v).mp (by simp [h])).1
      rw [ctx.hPYL_eq] at hPYL
      have hraw : v ∈ (pathSlice (D.pO colCutL) ctx.kYL ((D.pO colCutL).verts.length - 1)
          (Nat.le_sub_one_of_lt ctx.hkYL_lt) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) ctx.hkYL_lt) Nat.zero_lt_one)).verts := by
        simpa [Path.reverse] using hPYL
      obtain ⟨j, _, _, hj, hgj⟩ := (pathSlice_verts_mem _ _ v).mp hraw
      exact hdisjL (hgj ▸ List.getElem_mem hj)
    · exact hnot_site (h ▸ ctx.hyYL ▸ isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y colCutL))
    · have hYcut : v ∈ D.subBankY colCutL colCutR := by
        have : v ∈ (D.subBankY colCutL colCutR).reverse := by rw [← ctx.hY_cut]; simp [h]
        exact List.mem_reverse.mp this
      exact hnot_site (isSegmentList_subset hP.2.2.2.1 _ ((subSlice_sublist Y _ _).subset hYcut))
  have hall := cc_path_inRecY_of_first_cell hCyl ctx hQp hno_ctr (by omega) hQ_in_off hfirst_cell
  refine ⟨hQp, by omega, hQf, hQl, fun e he heQ => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp heQ
  exact hall k hk

/-- Retained X-side cycle arc `ArcX m` on `C (m+1)` from `uL m` to `uR m` (`m : Fin 16`): every cell
owning an edge of `ArcX m` satisfies `inRecX ctx`. -/
public lemma cc_ringArcX_inRecX {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w} (hCL_gap : colCutL.1 + 1 < colCutR.1)
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    (m : Fin 16) :
    let r : Fin s := ⟨m.1 + 1, by omega⟩
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    let tL := cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL
    let tR := cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR
    ∃ (htLR : tL < tR) (htR_lt : tR < (D.ringCyc r).verts.length) (A : Path),
      A.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      A.verts = List.ofFn (fun d : Fin (tR - tL + 1) => ov[tL + d.1]'(by rw [List.length_rotate]; omega)) ∧
      A.first = ov[tL]'(by rw [List.length_rotate]; omega) ∧
      A.last = ov[tR]'(by rw [List.length_rotate]; omega) ∧
      (∀ e ∈ A.edges, e ∈ (C r).edges) ∧
      (∀ e (he : e < S.graph.m), e ∈ A.edges → inRecX ctx (Rendition.cellOfEdge hR he)) := by
  classical
  intro r ov tL tR
  let r0 : Fin s := ⟨0, hs⟩
  have hr_ne0 : r ≠ r0 := fun h => by have := congrArg Fin.val h; dsimp only [r, r0] at this; omega
  obtain ⟨htL1, htL2, ⟨htL_lt, _⟩, htL_max⟩ := cc_maxNodeIdx_X_spec hS hCyl hw2 hP D r colCutL
  obtain ⟨htR1, htR2, ⟨htR_lt0, _⟩, htR_min⟩ := cc_minNodeIdx_X_spec hS hCyl hw2 hP D r colCutR
  have hcolM_lt : colCutL.1 + 1 < w := by have := colCutR.2; omega
  let colM : Fin w := ⟨colCutL.1 + 1, hcolM_lt⟩
  have hCL_M : colCutL < colM := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
  have hM_CR : colM < colCutR := Fin.mk_lt_mk.mpr hCL_gap
  have hord1 := D.hc_strict r (show (⟨colCutL.1, by omega⟩ : Fin (2 * w)) < ⟨colM.1, by omega⟩ from Fin.mk_lt_mk.mpr hCL_M)
  have hord2 := D.hc_strict r (show (⟨colM.1, by omega⟩ : Fin (2 * w)) < ⟨colCutR.1, by omega⟩ from Fin.mk_lt_mk.mpr hM_CR)
  have hbM := D.hc_bounds r ⟨colM.1, by omega⟩
  have htR_lt : tR < (D.ringCyc r).verts.length := by simpa [ov] using htR_lt0
  have htLR : tL < tR := by omega
  let A := cycleSlicePath (D.ringCyc r) (D.rot r) tL tR (le_of_lt htLR) htR_lt (D.hringCyc_isCycle r).2.1
  obtain ⟨hAp, hAlen, hAf, hAl, hAgetV, hAedges_rc⟩ :=
    cycleSlicePath_isPathIn (D.hringCyc_isCycle r) (D.rot r) tL tR (le_of_lt htLR) htR_lt
  have hAedges_C : ∀ e ∈ A.edges, e ∈ (C r).edges := fun e he => (D.hringCyc_edges r e).mp (hAedges_rc e he)
  have hA_no_ctr : ∀ e ∈ A.edges, e ∉ (R.cells[R.center]'hCyl.1).edges := fun e he =>
    hN.avoids_center r hCyl.1 e (hAedges_C e he)
  -- Every interior vertex of `A` is off `bdryX`:
  let bdryX := [ctx.xXL] ++ ctx.inXL ++ [ctx.vXL] ++ ctx.inG0X ++ [ctx.vXR] ++ ctx.inXR.reverse ++ [ctx.xXR] ++ ctx.inX.reverse
  have hA_in_off : ∀ v ∈ A.inner, v ∉ bdryX := by
    intro v hv hmem
    obtain ⟨hvA, hv_nf, hv_nl⟩ := (Path.mem_inner_iff hAp.2.1 hAp.1 v).mp hv
    obtain ⟨d, hd, hgd⟩ := List.mem_iff_getElem.mp hvA
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => hv_nf (by
      rw [← hgd, ← path_verts_zero_nf hAp.1]; congr 1)
    have hd_lt : d < tR - tL := lt_of_le_of_ne (by omega) fun heq => hv_nl (by
      rw [← hgd, ← path_verts_last_nf hAp.1]; congr 1; omega)
    have hgt : ov[tL + d]'(by rw [List.length_rotate]; omega) = v := (hAgetV d hd).symm.trans hgd
    have hvC : v ∈ (C r).verts := hgt ▸ (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem _))
    have hnot_site : v ∉ S.sites := cc_ring_avoids_sites hCyl arcChoice hN r (by dsimp only [r]; omega) v hvC
    have hnot_C0 : v ∉ (C r0).verts := fun h0 => Set.disjoint_left.mp (hN.disjoint r r0 hr_ne0) hvC h0
    have hnd_ov : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
    have hordRY := D.hc_strict r (show (⟨colCutR.1, by omega⟩ : Fin (2 * w)) < ⟨w + colCutL.1, by omega⟩ from
      Fin.mk_lt_mk.mpr (by have := colCutR.2; omega))
    have hordRY2 := D.hc_strict r (show (⟨colCutR.1, by omega⟩ : Fin (2 * w)) < ⟨w + colCutR.1, by omega⟩ from
      Fin.mk_lt_mk.mpr (by have := colCutR.2; omega))
    simp only [bdryX, List.mem_append, List.mem_reverse, List.mem_singleton] at hmem
    rcases hmem with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact hnot_site (h ▸ ctx.hxXL ▸ isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X colCutL))
    · obtain ⟨hPXL, hvnd⟩ := (ctx.hnds_XL_iff v).mp (by simp [h])
      rw [ctx.hPXL_eq] at hPXL
      obtain ⟨j, _, _, hj, hgj⟩ := (pathSlice_verts_mem _ _ v).mp hPXL
      rcases (D.hxy_mem_C colCutL r j hj).mp (hgj ▸ hvC) with hX | hY
      · obtain ⟨t', ht'1, ht'2, ht'_lt, hgt'⟩ := (D.hc_mem_X r colCutL v).mp ⟨j, hX.1, hX.2, hj, hgj⟩
        have heq : tL + d = t' := (hnd_ov.getElem_inj_iff).mp (hgt.trans hgt'.symm)
        have hle := htL_max t' ht'_lt ht'1 ht'2 (hgt'.symm ▸ hvnd); omega
      · obtain ⟨t', ht'1, _, ht'_lt, hgt'⟩ := (D.hc_mem_Y r colCutL v).mp ⟨j, hY.1, hY.2, hj, hgj⟩
        have heq : tL + d = t' := (hnd_ov.getElem_inj_iff).mp (hgt.trans hgt'.symm); omega
    · exact hnot_C0 (h ▸ ctx.hvXL_eq ▸ (D.hxy_mem_C colCutL r0 ctx.kXL ctx.hkXL_lt).mpr (Or.inl ⟨ctx.hkXL_lo, ctx.hkXL_hi⟩))
    · obtain ⟨t, ht, _, _, rfl, _⟩ := (ctx.hG0X_iff v).mp (by simp [h])
      exact hnot_C0 ((D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht)))
    · exact hnot_C0 (h ▸ ctx.hvXR_eq ▸ (D.hxy_mem_C colCutR r0 ctx.kXR ctx.hkXR_lt).mpr (Or.inl ⟨ctx.hkXR_lo, ctx.hkXR_hi⟩))
    · obtain ⟨hPXR, hvnd⟩ := (ctx.hnds_XR_iff v).mp (by simp [h])
      rw [ctx.hPXR_eq] at hPXR
      obtain ⟨j, _, _, hj, hgj⟩ := (pathSlice_verts_mem _ _ v).mp hPXR
      rcases (D.hxy_mem_C colCutR r j hj).mp (hgj ▸ hvC) with hX | hY
      · obtain ⟨t', ht'1, ht'2, ht'_lt, hgt'⟩ := (D.hc_mem_X r colCutR v).mp ⟨j, hX.1, hX.2, hj, hgj⟩
        have heq : tL + d = t' := (hnd_ov.getElem_inj_iff).mp (hgt.trans hgt'.symm)
        have hle := htR_min t' ht'_lt ht'1 ht'2 (hgt'.symm ▸ hvnd); omega
      · obtain ⟨t', ht'1, _, ht'_lt, hgt'⟩ := (D.hc_mem_Y r colCutR v).mp ⟨j, hY.1, hY.2, hj, hgj⟩
        have heq : tL + d = t' := (hnd_ov.getElem_inj_iff).mp (hgt.trans hgt'.symm); omega
    · exact hnot_site (h ▸ ctx.hxXR ▸ isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X colCutR))
    · have hXcut : v ∈ D.subBankX colCutL colCutR := by rw [← ctx.hX_cut]; simp [h]
      exact hnot_site (isSegmentList_subset hP.2.2.1 _ ((subSlice_sublist X _ _).subset hXcut))
  -- Split `A` at the middle vertex `tM = D.cLo r colM` (strictly between `tL` and `tR`), which meets `colM`'s X-prefix!
  let tM := D.cLo r ⟨colM.1, by omega⟩
  have htL_M : tL < tM := by omega
  have htM_R : tM < tR := by omega
  -- `ov[tM]` lies on `colM`'s X-prefix `QM`, hence some cell `iM` with `inRecX ctx iM` contains `ov[tM]`!
  obtain ⟨hQMp, hQMpos, _, _, hQM_inRecX⟩ := cc_col_prefix_inRecX hS hCyl (by omega) hw2 hP ctx colM hCL_M hM_CR
  let kXM := cc_firstNodeIdx_X hS hCyl hw2 hP D colM
  let hkXM_lt := (cc_firstNodeIdx_X_spec hS hCyl hw2 hP D colM).2.2.1.1
  let QM := pathSlice (D.pO colM) 0 kXM (Nat.zero_le _) hkXM_lt
  have hvM_on_QM : ov[tM]'(by rw [List.length_rotate]; omega) ∈ QM.verts := by
    obtain ⟨j, hj1, hj2, hj_lt, hgj⟩ := (D.hc_mem_X r colM _).mpr ⟨tM, le_rfl, hbM.1, by rw [List.length_rotate]; omega, rfl⟩
    have hj_le_kXM : j ≤ kXM := by
      have hro := (D.hxy_ring_ord colM (show r0 < r from Fin.mk_lt_mk.mpr (by omega))).1
      have hlo0 := (cc_firstNodeIdx_X_spec hS hCyl hw2 hP D colM).1
      change D.xLo colM r0 ≤ kXM at hlo0; omega
    exact (pathSlice_verts_mem _ _ _).mpr ⟨j, Nat.zero_le _, hj_le_kXM, hj_lt, hgj⟩
  have hex_rad_cell : ∃ i_rad : Fin R.cells.length, inRecX ctx i_rad ∧ ov[tM]'(by rw [List.length_rotate]; omega) ∈ R.cells[i_rad].verts := by
    obtain ⟨idx, hidx, hgidx⟩ := List.mem_iff_getElem.mp hvM_on_QM
    have hEL : QM.edges.length + 1 = QM.verts.length := hQMp.2.2.1
    have hpos : 0 < QM.edges.length := hQMpos
    by_cases h0 : idx < QM.edges.length
    · let i_rad := Rendition.cellOfEdge hR (hQMp.2.2.2.2 ⟨idx, h0⟩).1
      exact ⟨i_rad, hQM_inRecX _ _ (List.getElem_mem h0), hgidx ▸ (cc_cell_of_path_edge_ports hR hQMp h0).1⟩
    · have hp : idx - 1 < QM.edges.length := by omega
      let i_rad := Rendition.cellOfEdge hR (hQMp.2.2.2.2 ⟨idx - 1, hp⟩).1
      have h2 := (cc_cell_of_path_edge_ports hR hQMp hp).2
      have hge : QM.verts[idx - 1 + 1]'(by omega) = QM.verts[idx]'hidx := by congr 1; omega
      exact ⟨i_rad, hQM_inRecX _ _ (List.getElem_mem hp), hgidx ▸ hge ▸ h2⟩
  obtain ⟨i_rad, hi_rad_in, hvM_rad⟩ := hex_rad_cell
  have hvM_not_bdry : ov[tM]'(by rw [List.length_rotate]; omega) ∉ bdryX := by
    apply hA_in_off
    refine (Path.mem_inner_iff hAp.2.1 hAp.1 _).mpr ⟨?_, ?_, ?_⟩
    · have hge := hAgetV (tM - tL) (by omega)
      simp only [show tL + (tM - tL) = tM by omega] at hge
      exact hge ▸ List.getElem_mem _
    · rw [hAf]; intro h; have := ((List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1).getElem_inj_iff).mp h; omega
    · rw [hAl]; intro h; have := ((List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1).getElem_inj_iff).mp h; omega
  have htransfer_vM : ∀ j : Fin R.cells.length, j.1 ≠ R.center →
      ov[tM]'(by rw [List.length_rotate]; omega) ∈ R.cells[j].verts → inRecX ctx j := by
    intro j hj hvM_j
    by_cases hij : j = i_rad
    · exact hij ▸ hi_rad_in
    · have hvM_nd : R.map.IsNode (ov[tM]'(by rw [List.length_rotate]; omega)) :=
        hR.shared_vert_is_node hij hvM_j hvM_rad
      have hp_j := hR.node_in_cell_is_port (List.getElem_mem j.2) hvM_j hvM_nd
      have hp_r := hR.node_in_cell_is_port (List.getElem_mem i_rad.2) hvM_rad hvM_nd
      obtain ⟨zj, hzj, hlj⟩ := TracedMap.port_in_shrunkFace hCyl T arcChoice j hp_j
      obtain ⟨zr, hzr, hlr⟩ := TracedMap.port_in_shrunkFace hCyl T arcChoice i_rad hp_r
      have hne_j : ¬ T.map.SameFace T.outerFlag (T.shrunkFace arcChoice j) := fun h => cc_shrunkFace_ne_outer T arcChoice j h.symm
      have hne_r : ¬ T.map.SameFace T.outerFlag (T.shrunkFace arcChoice i_rad) := fun h => cc_shrunkFace_ne_outer T arcChoice i_rad h.symm
      have hsf_j : ctx.rim.M_rim.SameFace (ctx.rim.embR (T.shrunkFace arcChoice j)) (ctx.rim.embR zj) :=
        ((ctx.rim.hMr_unt _ hne_j).2.2.1 zj).mpr hzj.symm
      have hsf_r : ctx.rim.M_rim.SameFace (ctx.rim.embR zr) (ctx.rim.embR (T.shrunkFace arcChoice i_rad)) :=
        ((ctx.rim.hMr_unt _ hne_r).2.2.1 zr).mpr hzr.symm |>.symm
      have hconn := cc_node_sameSide_off_bdry ctx.rim.hMr_val ctx.hΓX_step_labs _ (ctx.rim.embR zj) (ctx.rim.embR zr)
        ((ctx.rim.hMr_lab zj).trans hlj) ((ctx.rim.hMr_lab zr).trans hlr) hvM_not_bdry
      exact ⟨hj, Relation.EqvGen.trans _ _ _
        ((Map.sameFace_iff_eqvGen.mp hsf_j).mono fun _ _ f => Or.inl f)
        (Relation.EqvGen.trans _ _ _ hconn
          (Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hsf_r).mono fun _ _ f => Or.inl f) hi_rad_in.2))⟩
  -- Walk forward from `tM` to `tR` and backward from `tM` to `tL`:
  let A_fwd := cycleSlicePath (D.ringCyc r) (D.rot r) tM tR (le_of_lt htM_R) htR_lt (D.hringCyc_isCycle r).2.1
  let A_bwd := (cycleSlicePath (D.ringCyc r) (D.rot r) tL tM (le_of_lt htL_M) (by omega) (D.hringCyc_isCycle r).2.1).reverse
  obtain ⟨hAf_p, hAf_len, hAf_f, _, hAf_v, hAf_e⟩ :=
    cycleSlicePath_isPathIn (D.hringCyc_isCycle r) (D.rot r) tM tR (le_of_lt htM_R) htR_lt
  change A_fwd.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} at hAf_p
  change A_fwd.verts.length = tR - tM + 1 at hAf_len
  obtain ⟨hAb0_p, hAb0_len, _, hAb0_l, hAb0_v, hAb0_e⟩ :=
    cycleSlicePath_isPathIn (D.hringCyc_isCycle r) (D.rot r) tL tM (le_of_lt htL_M) (by omega)
  have hAb_p : A_bwd.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := Path.reverse_isPathIn hAb0_p
  have hAf_in : ∀ v ∈ A_fwd.inner, v ∉ bdryX := fun v hv => by
    obtain ⟨hv1, hnf, hnl⟩ := (Path.mem_inner_iff hAf_p.2.1 hAf_p.1 v).mp hv
    obtain ⟨d, hd, hgd⟩ := List.mem_iff_getElem.mp hv1
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => hnf (by rw [← hgd, ← path_verts_zero_nf hAf_p.1]; congr 1)
    have hd_lt : d < tR - tM := lt_of_le_of_ne (by omega) fun heq => hnl (by rw [← hgd, ← path_verts_last_nf hAf_p.1]; congr 1; omega)
    have hgv : ov[tM + d]'(by rw [List.length_rotate]; omega) = v := (hAf_v d hd).symm.trans hgd
    apply hA_in_off; refine (Path.mem_inner_iff hAp.2.1 hAp.1 v).mpr ⟨?_, ?_, ?_⟩
    · have hge := hAgetV (tM - tL + d) (by omega)
      simp only [show tL + (tM - tL + d) = tM + d by omega] at hge
      exact hgv ▸ hge ▸ List.getElem_mem _
    · rw [← hgv, hAf]; intro h; have := ((List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1).getElem_inj_iff).mp h; omega
    · rw [← hgv, hAl]; intro h; have := ((List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1).getElem_inj_iff).mp h; omega
  have hAb_in : ∀ v ∈ A_bwd.inner, v ∉ bdryX := fun v hv => by
    obtain ⟨hv1, hnf, hnl⟩ := (Path.mem_inner_iff hAb_p.2.1 hAb_p.1 v).mp hv
    have hv0 : v ∈ (cycleSlicePath (D.ringCyc r) (D.rot r) tL tM (le_of_lt htL_M) (by omega) (D.hringCyc_isCycle r).2.1).verts := by
      simpa [A_bwd, Path.reverse] using hv1
    obtain ⟨d, hd, hgd⟩ := List.mem_iff_getElem.mp hv0
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => hnl (by
      dsimp only [A_bwd]; rw [Path.reverse_last hAb0_p.1, ← hgd, ← path_verts_zero_nf hAb0_p.1]; congr 1)
    have hd_lt : d < tM - tL := lt_of_le_of_ne (by omega) fun heq => hnf (by
      dsimp only [A_bwd]; rw [Path.reverse_first hAb0_p.1, ← hgd, ← path_verts_last_nf hAb0_p.1]; congr 1; omega)
    have hgv : ov[tL + d]'(by rw [List.length_rotate]; omega) = v := (hAb0_v d hd).symm.trans hgd
    apply hA_in_off; refine (Path.mem_inner_iff hAp.2.1 hAp.1 v).mpr ⟨?_, ?_, ?_⟩
    · have hge := hAgetV d (by omega); exact hgv ▸ hge ▸ List.getElem_mem _
    · rw [← hgv, hAf]; intro h; have := ((List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1).getElem_inj_iff).mp h; omega
    · rw [← hgv, hAl]; intro h; have := ((List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1).getElem_inj_iff).mp h; omega
  have hAf_elen : A_fwd.edges.length = tR - tM := by
    have h1 : A_fwd.edges.length + 1 = A_fwd.verts.length := hAf_p.2.2.1
    have h2 : A_fwd.verts.length = tR - tM + 1 := hAf_len
    omega
  have hAb_elen : A_bwd.edges.length = tM - tL := by
    have := hAb_p.2.2.1
    have hlen_rev : A_bwd.verts.length = tM - tL + 1 := by simp [A_bwd, Path.reverse, hAb0_len]
    omega
  have hAf_no_ctr : ∀ e ∈ A_fwd.edges, e ∉ (R.cells[R.center]'hCyl.1).edges := fun e he =>
    hN.avoids_center r hCyl.1 e ((D.hringCyc_edges r e).mp (hAf_e e he))
  have hAb_no_ctr : ∀ e ∈ A_bwd.edges, e ∉ (R.cells[R.center]'hCyl.1).edges := fun e he =>
    hN.avoids_center r hCyl.1 e ((D.hringCyc_edges r e).mp (hAb0_e e (by simpa [A_bwd, Path.reverse] using he)))
  have hAf_first : inRecX ctx (Rendition.cellOfEdge hR (hAf_p.2.2.2.2 ⟨0, by omega⟩).1) := by
    have he_lt := (hAf_p.2.2.2.2 ⟨0, by omega⟩).1
    have hne : (Rendition.cellOfEdge hR he_lt).1 ≠ R.center := fun hc => by
      have heq : R.cells[Rendition.cellOfEdge hR he_lt] = R.cells[R.center]'hCyl.1 := by simp only [Fin.getElem_fin]; congr 1
      exact hAf_no_ctr _ (List.getElem_mem (by omega : 0 < A_fwd.edges.length)) (heq ▸ Rendition.cellOfEdge_mem hR he_lt)
    have hv0 := (cc_cell_of_path_edge_ports hR hAf_p (by omega : 0 < A_fwd.edges.length)).1
    rw [path_verts_zero_nf hAf_p.1, hAf_f] at hv0
    exact htransfer_vM _ hne hv0
  have hAb_first : inRecX ctx (Rendition.cellOfEdge hR (hAb_p.2.2.2.2 ⟨0, by omega⟩).1) := by
    have he_lt := (hAb_p.2.2.2.2 ⟨0, by omega⟩).1
    have hne : (Rendition.cellOfEdge hR he_lt).1 ≠ R.center := fun hc => by
      have heq : R.cells[Rendition.cellOfEdge hR he_lt] = R.cells[R.center]'hCyl.1 := by simp only [Fin.getElem_fin]; congr 1
      exact hAb_no_ctr _ (List.getElem_mem (by omega : 0 < A_bwd.edges.length)) (heq ▸ Rendition.cellOfEdge_mem hR he_lt)
    have hv0 := (cc_cell_of_path_edge_ports hR hAb_p (by omega : 0 < A_bwd.edges.length)).1
    rw [path_verts_zero_nf hAb_p.1] at hv0
    have hbf : A_bwd.first = ov[tM]'(by rw [List.length_rotate]; omega) :=
      (Path.reverse_first hAb0_p.1).trans hAb0_l
    rw [hbf] at hv0
    exact htransfer_vM _ hne hv0
  have hall_fwd := cc_path_inRecX_of_first_cell hCyl ctx hAf_p hAf_no_ctr (by omega) hAf_in hAf_first
  have hall_bwd := cc_path_inRecX_of_first_cell hCyl ctx hAb_p hAb_no_ctr (by omega) hAb_in hAb_first
  refine ⟨htLR, htR_lt, A, hAp, rfl, hAf, hAl, hAedges_C, fun e he heA => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp heA
  have hk_lt : k < tR - tL := by simpa [A, cycleSlicePath] using hk
  by_cases hkm : k < tM - tL
  · have heq : A.edges[k]'hk = A_bwd.edges[tM - tL - 1 - k]'(by omega) := by
      simp only [A, A_bwd, Path.reverse, cycleSlicePath]
      rw [List.getElem_reverse]; simp only [List.length_ofFn, List.getElem_ofFn]; congr 1; omega
    have hfeq : Rendition.cellOfEdge hR he = Rendition.cellOfEdge hR (hAb_p.2.2.2.2 ⟨tM - tL - 1 - k, by omega⟩).1 := by
      congr 1
    rw [hfeq]; exact hall_bwd (tM - tL - 1 - k) (by omega)
  · have heq : A.edges[k]'hk = A_fwd.edges[k - (tM - tL)]'(by omega) := by
      simp only [A, A_fwd, cycleSlicePath, List.getElem_ofFn]; congr 1; omega
    have hfeq : Rendition.cellOfEdge hR he = Rendition.cellOfEdge hR (hAf_p.2.2.2.2 ⟨k - (tM - tL), by omega⟩).1 := by
      congr 1
    rw [hfeq]; exact hall_fwd (k - (tM - tL)) (by omega)

/-- Retained Y-side cycle arc `ArcY m` on `C (m+1)` from `vL m` to `vR m` (`m : Fin 16`): every cell
owning an edge of `ArcY m` satisfies `inRecY ctx`. -/
public lemma cc_ringArcY_inRecY {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w} (hCL_gap : colCutL.1 + 1 < colCutR.1)
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    (m : Fin 16) :
    let r : Fin s := ⟨m.1 + 1, by omega⟩
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    let tL := cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL
    let tR := cc_minNodeIdx_Y hS hCyl hw2 hP D r colCutR
    ∃ (htLR : tL < tR) (htR_lt : tR < (D.ringCyc r).verts.length) (A : Path),
      A.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      A.verts = List.ofFn (fun d : Fin (tR - tL + 1) => ov[tL + d.1]'(by rw [List.length_rotate]; omega)) ∧
      A.first = ov[tL]'(by rw [List.length_rotate]; omega) ∧
      A.last = ov[tR]'(by rw [List.length_rotate]; omega) ∧
      (∀ e ∈ A.edges, e ∈ (C r).edges) ∧
      (∀ e (he : e < S.graph.m), e ∈ A.edges → inRecY ctx (Rendition.cellOfEdge hR he)) := by
  classical
  intro r ov tL tR
  let r0 : Fin s := ⟨0, hs⟩
  have hr_ne0 : r ≠ r0 := fun h => by have := congrArg Fin.val h; dsimp only [r, r0] at this; omega
  obtain ⟨htL1, htL2, ⟨htL_lt, _⟩, htL_max⟩ := cc_maxNodeIdx_Y_spec hS hCyl hw2 hP D r colCutL
  obtain ⟨htR1, htR2, ⟨htR_lt0, _⟩, htR_min⟩ := cc_minNodeIdx_Y_spec hS hCyl hw2 hP D r colCutR
  have hcolM_lt : colCutL.1 + 1 < w := by have := colCutR.2; omega
  let colM : Fin w := ⟨colCutL.1 + 1, hcolM_lt⟩
  have hCL_M : colCutL < colM := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
  have hM_CR : colM < colCutR := Fin.mk_lt_mk.mpr hCL_gap
  have hord1 := D.hc_strict r (show (⟨w + colCutL.1, by omega⟩ : Fin (2 * w)) < ⟨w + colM.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
  have hord2 := D.hc_strict r (show (⟨w + colM.1, by omega⟩ : Fin (2 * w)) < ⟨w + colCutR.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
  have hbM := D.hc_bounds r ⟨w + colM.1, by omega⟩
  have htR_lt : tR < (D.ringCyc r).verts.length := by simpa [ov] using htR_lt0
  have htLR : tL < tR := by omega
  let A := cycleSlicePath (D.ringCyc r) (D.rot r) tL tR (le_of_lt htLR) htR_lt (D.hringCyc_isCycle r).2.1
  obtain ⟨hAp, hAlen, hAf, hAl, hAgetV, hAedges_rc⟩ :=
    cycleSlicePath_isPathIn (D.hringCyc_isCycle r) (D.rot r) tL tR (le_of_lt htLR) htR_lt
  have hAedges_C : ∀ e ∈ A.edges, e ∈ (C r).edges := fun e he => (D.hringCyc_edges r e).mp (hAedges_rc e he)
  let bdryY := [ctx.yYR] ++ ctx.inYR ++ [ctx.vYR] ++ ctx.inG0Y ++ [ctx.vYL] ++ ctx.inYL.reverse ++ [ctx.yYL] ++ ctx.inY.reverse
  have hA_in_off : ∀ v ∈ A.inner, v ∉ bdryY := by
    intro v hv hmem
    obtain ⟨hvA, hv_nf, hv_nl⟩ := (Path.mem_inner_iff hAp.2.1 hAp.1 v).mp hv
    obtain ⟨d, hd, hgd⟩ := List.mem_iff_getElem.mp hvA
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => hv_nf (by rw [← hgd, ← path_verts_zero_nf hAp.1]; congr 1)
    have hd_lt : d < tR - tL := lt_of_le_of_ne (by omega) fun heq => hv_nl (by rw [← hgd, ← path_verts_last_nf hAp.1]; congr 1; omega)
    have hgt : ov[tL + d]'(by rw [List.length_rotate]; omega) = v := (hAgetV d hd).symm.trans hgd
    have hvC : v ∈ (C r).verts := hgt ▸ (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem _))
    have hnot_site : v ∉ S.sites := cc_ring_avoids_sites hCyl arcChoice hN r (by dsimp only [r]; omega) v hvC
    have hnot_C0 : v ∉ (C r0).verts := fun h0 => Set.disjoint_left.mp (hN.disjoint r r0 hr_ne0) hvC h0
    have hnd_ov : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
    have hordXY1 := D.hc_strict r (show (⟨colCutL.1, by omega⟩ : Fin (2 * w)) < ⟨w + colCutL.1, by omega⟩ from
      Fin.mk_lt_mk.mpr (by have := colCutL.2; omega))
    have hordXY2 := D.hc_strict r (show (⟨colCutR.1, by omega⟩ : Fin (2 * w)) < ⟨w + colCutL.1, by omega⟩ from
      Fin.mk_lt_mk.mpr (by have := colCutR.2; omega))
    simp only [bdryY, List.mem_append, List.mem_reverse, List.mem_singleton] at hmem
    rcases hmem with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact hnot_site (h ▸ ctx.hyYR ▸ isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y colCutR))
    · obtain ⟨hPYR, hvnd⟩ := (ctx.hnds_YR_iff v).mp (by simp [h])
      rw [ctx.hPYR_eq] at hPYR
      have hraw : v ∈ (pathSlice (D.pO colCutR) ctx.kYR ((D.pO colCutR).verts.length - 1)
          (Nat.le_sub_one_of_lt ctx.hkYR_lt) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) ctx.hkYR_lt) Nat.zero_lt_one)).verts := by
        simpa [Path.reverse] using hPYR
      obtain ⟨j, _, _, hj, hgj⟩ := (pathSlice_verts_mem _ _ v).mp hraw
      rcases (D.hxy_mem_C colCutR r j hj).mp (hgj ▸ hvC) with hX | hY
      · obtain ⟨t', _, ht'2, ht'_lt, hgt'⟩ := (D.hc_mem_X r colCutR v).mp ⟨j, hX.1, hX.2, hj, hgj⟩
        have heq : tL + d = t' := (hnd_ov.getElem_inj_iff).mp (hgt.trans hgt'.symm); omega
      · obtain ⟨t', ht'1, ht'2, ht'_lt, hgt'⟩ := (D.hc_mem_Y r colCutR v).mp ⟨j, hY.1, hY.2, hj, hgj⟩
        have heq : tL + d = t' := (hnd_ov.getElem_inj_iff).mp (hgt.trans hgt'.symm)
        have hle := htR_min t' ht'_lt ht'1 ht'2 (hgt'.symm ▸ hvnd); omega
    · exact hnot_C0 (h ▸ ctx.hvYR_eq ▸ (D.hxy_mem_C colCutR r0 ctx.kYR ctx.hkYR_lt).mpr (Or.inr ⟨ctx.hkYR_lo, ctx.hkYR_hi⟩))
    · obtain ⟨t, ht, _, _, rfl, _⟩ := (ctx.hG0Y_iff v).mp (by simp [h])
      exact hnot_C0 ((D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht)))
    · exact hnot_C0 (h ▸ ctx.hvYL_eq ▸ (D.hxy_mem_C colCutL r0 ctx.kYL ctx.hkYL_lt).mpr (Or.inr ⟨ctx.hkYL_lo, ctx.hkYL_hi⟩))
    · obtain ⟨hPYL, hvnd⟩ := (ctx.hnds_YL_iff v).mp (by simp [h])
      rw [ctx.hPYL_eq] at hPYL
      have hraw : v ∈ (pathSlice (D.pO colCutL) ctx.kYL ((D.pO colCutL).verts.length - 1)
          (Nat.le_sub_one_of_lt ctx.hkYL_lt) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) ctx.hkYL_lt) Nat.zero_lt_one)).verts := by
        simpa [Path.reverse] using hPYL
      obtain ⟨j, _, _, hj, hgj⟩ := (pathSlice_verts_mem _ _ v).mp hraw
      rcases (D.hxy_mem_C colCutL r j hj).mp (hgj ▸ hvC) with hX | hY
      · obtain ⟨t', _, ht'2, ht'_lt, hgt'⟩ := (D.hc_mem_X r colCutL v).mp ⟨j, hX.1, hX.2, hj, hgj⟩
        have heq : tL + d = t' := (hnd_ov.getElem_inj_iff).mp (hgt.trans hgt'.symm); omega
      · obtain ⟨t', ht'1, ht'2, ht'_lt, hgt'⟩ := (D.hc_mem_Y r colCutL v).mp ⟨j, hY.1, hY.2, hj, hgj⟩
        have heq : tL + d = t' := (hnd_ov.getElem_inj_iff).mp (hgt.trans hgt'.symm)
        have hle := htL_max t' ht'_lt ht'1 ht'2 (hgt'.symm ▸ hvnd); omega
    · exact hnot_site (h ▸ ctx.hyYL ▸ isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y colCutL))
    · have hYcut : v ∈ D.subBankY colCutL colCutR := by
        have : v ∈ (D.subBankY colCutL colCutR).reverse := by rw [← ctx.hY_cut]; simp [h]
        exact List.mem_reverse.mp this
      exact hnot_site (isSegmentList_subset hP.2.2.2.1 _ ((subSlice_sublist Y _ _).subset hYcut))
  let tM := D.cLo r ⟨w + colM.1, by omega⟩
  have htL_M : tL < tM := by omega
  have htM_R : tM < tR := by omega
  obtain ⟨hQMp, hQMpos, _, _, hQM_inRecY⟩ := cc_col_suffix_inRecY hS hCyl (by omega) hw2 hP ctx colM hCL_M hM_CR
  let kYM := cc_lastNodeIdx_Y hS hCyl hw2 hP D colM
  let hkYM_lt := (cc_lastNodeIdx_Y_spec hS hCyl hw2 hP D colM).2.2.1.1
  let QM := (pathSlice (D.pO colM) kYM ((D.pO colM).verts.length - 1) (Nat.le_sub_one_of_lt hkYM_lt)
    (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hkYM_lt) Nat.zero_lt_one)).reverse
  have hvM_on_QM : ov[tM]'(by rw [List.length_rotate]; omega) ∈ QM.verts := by
    obtain ⟨j, hj1, hj2, hj_lt, hgj⟩ := (D.hc_mem_Y r colM _).mpr ⟨tM, le_rfl, hbM.1, by rw [List.length_rotate]; omega, rfl⟩
    have hj_ge_kYM : kYM ≤ j := by
      have hro := (D.hxy_ring_ord colM (show r0 < r from Fin.mk_lt_mk.mpr (by omega))).2
      have hhi0 := (cc_lastNodeIdx_Y_spec hS hCyl hw2 hP D colM).2.1
      change kYM ≤ D.yHi colM r0 at hhi0; omega
    have hmem_raw : ov[tM]'(by rw [List.length_rotate]; omega) ∈
        (pathSlice (D.pO colM) kYM ((D.pO colM).verts.length - 1)
          (Nat.le_sub_one_of_lt hkYM_lt) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hkYM_lt) Nat.zero_lt_one)).verts :=
      (pathSlice_verts_mem _ _ _).mpr ⟨j, hj_ge_kYM, Nat.le_sub_one_of_lt hj_lt, hj_lt, hgj⟩
    simpa [QM, Path.reverse] using hmem_raw
  have hex_rad_cell : ∃ i_rad : Fin R.cells.length, inRecY ctx i_rad ∧ ov[tM]'(by rw [List.length_rotate]; omega) ∈ R.cells[i_rad].verts := by
    obtain ⟨idx, hidx, hgidx⟩ := List.mem_iff_getElem.mp hvM_on_QM
    have hEL : QM.edges.length + 1 = QM.verts.length := hQMp.2.2.1
    have hpos : 0 < QM.edges.length := hQMpos
    by_cases h0 : idx < QM.edges.length
    · let i_rad := Rendition.cellOfEdge hR (hQMp.2.2.2.2 ⟨idx, h0⟩).1
      exact ⟨i_rad, hQM_inRecY _ _ (List.getElem_mem h0), hgidx ▸ (cc_cell_of_path_edge_ports hR hQMp h0).1⟩
    · have hp : idx - 1 < QM.edges.length := by omega
      let i_rad := Rendition.cellOfEdge hR (hQMp.2.2.2.2 ⟨idx - 1, hp⟩).1
      have h2 := (cc_cell_of_path_edge_ports hR hQMp hp).2
      have hge : QM.verts[idx - 1 + 1]'(by omega) = QM.verts[idx]'hidx := by congr 1; omega
      exact ⟨i_rad, hQM_inRecY _ _ (List.getElem_mem hp), hgidx ▸ hge ▸ h2⟩
  obtain ⟨i_rad, hi_rad_in, hvM_rad⟩ := hex_rad_cell
  have hvM_not_bdry : ov[tM]'(by rw [List.length_rotate]; omega) ∉ bdryY := by
    apply hA_in_off
    refine (Path.mem_inner_iff hAp.2.1 hAp.1 _).mpr ⟨?_, ?_, ?_⟩
    · have hge := hAgetV (tM - tL) (by omega)
      simp only [show tL + (tM - tL) = tM by omega] at hge
      exact hge ▸ List.getElem_mem _
    · rw [hAf]; intro h; have := ((List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1).getElem_inj_iff).mp h; omega
    · rw [hAl]; intro h; have := ((List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1).getElem_inj_iff).mp h; omega
  have htransfer_vM : ∀ j : Fin R.cells.length, j.1 ≠ R.center →
      ov[tM]'(by rw [List.length_rotate]; omega) ∈ R.cells[j].verts → inRecY ctx j := by
    intro j hj hvM_j
    by_cases hij : j = i_rad
    · exact hij ▸ hi_rad_in
    · have hvM_nd : R.map.IsNode (ov[tM]'(by rw [List.length_rotate]; omega)) :=
        hR.shared_vert_is_node hij hvM_j hvM_rad
      have hp_j := hR.node_in_cell_is_port (List.getElem_mem j.2) hvM_j hvM_nd
      have hp_r := hR.node_in_cell_is_port (List.getElem_mem i_rad.2) hvM_rad hvM_nd
      obtain ⟨zj, hzj, hlj⟩ := TracedMap.port_in_shrunkFace hCyl T arcChoice j hp_j
      obtain ⟨zr, hzr, hlr⟩ := TracedMap.port_in_shrunkFace hCyl T arcChoice i_rad hp_r
      have hne_j : ¬ T.map.SameFace T.outerFlag (T.shrunkFace arcChoice j) := fun h => cc_shrunkFace_ne_outer T arcChoice j h.symm
      have hne_r : ¬ T.map.SameFace T.outerFlag (T.shrunkFace arcChoice i_rad) := fun h => cc_shrunkFace_ne_outer T arcChoice i_rad h.symm
      have hsf_j : ctx.rim.M_rim.SameFace (ctx.rim.embR (T.shrunkFace arcChoice j)) (ctx.rim.embR zj) :=
        ((ctx.rim.hMr_unt _ hne_j).2.2.1 zj).mpr hzj.symm
      have hsf_r : ctx.rim.M_rim.SameFace (ctx.rim.embR zr) (ctx.rim.embR (T.shrunkFace arcChoice i_rad)) :=
        ((ctx.rim.hMr_unt _ hne_r).2.2.1 zr).mpr hzr.symm |>.symm
      have hconn := cc_node_sameSide_off_bdry ctx.rim.hMr_val ctx.hΓY_step_labs _ (ctx.rim.embR zj) (ctx.rim.embR zr)
        ((ctx.rim.hMr_lab zj).trans hlj) ((ctx.rim.hMr_lab zr).trans hlr) hvM_not_bdry
      exact ⟨hj, Relation.EqvGen.trans _ _ _
        ((Map.sameFace_iff_eqvGen.mp hsf_j).mono fun _ _ f => Or.inl f)
        (Relation.EqvGen.trans _ _ _ hconn
          (Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hsf_r).mono fun _ _ f => Or.inl f) hi_rad_in.2))⟩
  let A_fwd := cycleSlicePath (D.ringCyc r) (D.rot r) tM tR (le_of_lt htM_R) htR_lt (D.hringCyc_isCycle r).2.1
  let A_bwd := (cycleSlicePath (D.ringCyc r) (D.rot r) tL tM (le_of_lt htL_M) (by omega) (D.hringCyc_isCycle r).2.1).reverse
  obtain ⟨hAf_p, hAf_len, hAf_f, _, hAf_v, hAf_e⟩ :=
    cycleSlicePath_isPathIn (D.hringCyc_isCycle r) (D.rot r) tM tR (le_of_lt htM_R) htR_lt
  change A_fwd.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} at hAf_p
  change A_fwd.verts.length = tR - tM + 1 at hAf_len
  obtain ⟨hAb0_p, hAb0_len, _, hAb0_l, hAb0_v, hAb0_e⟩ :=
    cycleSlicePath_isPathIn (D.hringCyc_isCycle r) (D.rot r) tL tM (le_of_lt htL_M) (by omega)
  have hAb_p : A_bwd.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := Path.reverse_isPathIn hAb0_p
  have hAf_in : ∀ v ∈ A_fwd.inner, v ∉ bdryY := fun v hv => by
    obtain ⟨hv1, hnf, hnl⟩ := (Path.mem_inner_iff hAf_p.2.1 hAf_p.1 v).mp hv
    obtain ⟨d, hd, hgd⟩ := List.mem_iff_getElem.mp hv1
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => hnf (by rw [← hgd, ← path_verts_zero_nf hAf_p.1]; congr 1)
    have hd_lt : d < tR - tM := lt_of_le_of_ne (by omega) fun heq => hnl (by rw [← hgd, ← path_verts_last_nf hAf_p.1]; congr 1; omega)
    have hgv : ov[tM + d]'(by rw [List.length_rotate]; omega) = v := (hAf_v d hd).symm.trans hgd
    apply hA_in_off; refine (Path.mem_inner_iff hAp.2.1 hAp.1 v).mpr ⟨?_, ?_, ?_⟩
    · have hge := hAgetV (tM - tL + d) (by omega)
      simp only [show tL + (tM - tL + d) = tM + d by omega] at hge
      exact hgv ▸ hge ▸ List.getElem_mem _
    · rw [← hgv, hAf]; intro h; have := ((List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1).getElem_inj_iff).mp h; omega
    · rw [← hgv, hAl]; intro h; have := ((List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1).getElem_inj_iff).mp h; omega
  have hAb_in : ∀ v ∈ A_bwd.inner, v ∉ bdryY := fun v hv => by
    obtain ⟨hv1, hnf, hnl⟩ := (Path.mem_inner_iff hAb_p.2.1 hAb_p.1 v).mp hv
    have hv0 : v ∈ (cycleSlicePath (D.ringCyc r) (D.rot r) tL tM (le_of_lt htL_M) (by omega) (D.hringCyc_isCycle r).2.1).verts := by
      simpa [A_bwd, Path.reverse] using hv1
    obtain ⟨d, hd, hgd⟩ := List.mem_iff_getElem.mp hv0
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => hnl (by
      dsimp only [A_bwd]; rw [Path.reverse_last hAb0_p.1, ← hgd, ← path_verts_zero_nf hAb0_p.1]; congr 1)
    have hd_lt : d < tM - tL := lt_of_le_of_ne (by omega) fun heq => hnf (by
      dsimp only [A_bwd]; rw [Path.reverse_first hAb0_p.1, ← hgd, ← path_verts_last_nf hAb0_p.1]; congr 1; omega)
    have hgv : ov[tL + d]'(by rw [List.length_rotate]; omega) = v := (hAb0_v d hd).symm.trans hgd
    apply hA_in_off; refine (Path.mem_inner_iff hAp.2.1 hAp.1 v).mpr ⟨?_, ?_, ?_⟩
    · have hge := hAgetV d (by omega); exact hgv ▸ hge ▸ List.getElem_mem _
    · rw [← hgv, hAf]; intro h; have := ((List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1).getElem_inj_iff).mp h; omega
    · rw [← hgv, hAl]; intro h; have := ((List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1).getElem_inj_iff).mp h; omega
  have hAf_elen : A_fwd.edges.length = tR - tM := by
    have h1 : A_fwd.edges.length + 1 = A_fwd.verts.length := hAf_p.2.2.1
    have h2 : A_fwd.verts.length = tR - tM + 1 := hAf_len
    omega
  have hAb_elen : A_bwd.edges.length = tM - tL := by
    have := hAb_p.2.2.1
    have hlen_rev : A_bwd.verts.length = tM - tL + 1 := by simp [A_bwd, Path.reverse, hAb0_len]
    omega
  have hAf_no_ctr : ∀ e ∈ A_fwd.edges, e ∉ (R.cells[R.center]'hCyl.1).edges := fun e he =>
    hN.avoids_center r hCyl.1 e ((D.hringCyc_edges r e).mp (hAf_e e he))
  have hAb_no_ctr : ∀ e ∈ A_bwd.edges, e ∉ (R.cells[R.center]'hCyl.1).edges := fun e he =>
    hN.avoids_center r hCyl.1 e ((D.hringCyc_edges r e).mp (hAb0_e e (by simpa [A_bwd, Path.reverse] using he)))
  have hAf_first : inRecY ctx (Rendition.cellOfEdge hR (hAf_p.2.2.2.2 ⟨0, by omega⟩).1) := by
    have he_lt := (hAf_p.2.2.2.2 ⟨0, by omega⟩).1
    have hne : (Rendition.cellOfEdge hR he_lt).1 ≠ R.center := fun hc => by
      have heq : R.cells[Rendition.cellOfEdge hR he_lt] = R.cells[R.center]'hCyl.1 := by simp only [Fin.getElem_fin]; congr 1
      exact hAf_no_ctr _ (List.getElem_mem (by omega : 0 < A_fwd.edges.length)) (heq ▸ Rendition.cellOfEdge_mem hR he_lt)
    have hv0 := (cc_cell_of_path_edge_ports hR hAf_p (by omega : 0 < A_fwd.edges.length)).1
    rw [path_verts_zero_nf hAf_p.1, hAf_f] at hv0
    exact htransfer_vM _ hne hv0
  have hAb_first : inRecY ctx (Rendition.cellOfEdge hR (hAb_p.2.2.2.2 ⟨0, by omega⟩).1) := by
    have he_lt := (hAb_p.2.2.2.2 ⟨0, by omega⟩).1
    have hne : (Rendition.cellOfEdge hR he_lt).1 ≠ R.center := fun hc => by
      have heq : R.cells[Rendition.cellOfEdge hR he_lt] = R.cells[R.center]'hCyl.1 := by simp only [Fin.getElem_fin]; congr 1
      exact hAb_no_ctr _ (List.getElem_mem (by omega : 0 < A_bwd.edges.length)) (heq ▸ Rendition.cellOfEdge_mem hR he_lt)
    have hv0 := (cc_cell_of_path_edge_ports hR hAb_p (by omega : 0 < A_bwd.edges.length)).1
    rw [path_verts_zero_nf hAb_p.1] at hv0
    have hbf : A_bwd.first = ov[tM]'(by rw [List.length_rotate]; omega) :=
      (Path.reverse_first hAb0_p.1).trans hAb0_l
    rw [hbf] at hv0
    exact htransfer_vM _ hne hv0
  have hall_fwd := cc_path_inRecY_of_first_cell hCyl ctx hAf_p hAf_no_ctr (by omega) hAf_in hAf_first
  have hall_bwd := cc_path_inRecY_of_first_cell hCyl ctx hAb_p hAb_no_ctr (by omega) hAb_in hAb_first
  refine ⟨htLR, htR_lt, A, hAp, rfl, hAf, hAl, hAedges_C, fun e he heA => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp heA
  have hk_lt : k < tR - tL := by simpa [A, cycleSlicePath] using hk
  by_cases hkm : k < tM - tL
  · have heq : A.edges[k]'hk = A_bwd.edges[tM - tL - 1 - k]'(by omega) := by
      simp only [A, A_bwd, Path.reverse, cycleSlicePath]
      rw [List.getElem_reverse]; simp only [List.length_ofFn, List.getElem_ofFn]; congr 1; omega
    have hfeq : Rendition.cellOfEdge hR he = Rendition.cellOfEdge hR (hAb_p.2.2.2.2 ⟨tM - tL - 1 - k, by omega⟩).1 := by
      congr 1
    rw [hfeq]; exact hall_bwd (tM - tL - 1 - k) (by omega)
  · have heq : A.edges[k]'hk = A_fwd.edges[k - (tM - tL)]'(by omega) := by
      simp only [A, A_fwd, cycleSlicePath, List.getElem_ofFn]; congr 1; omega
    have hfeq : Rendition.cellOfEdge hR he = Rendition.cellOfEdge hR (hAf_p.2.2.2.2 ⟨k - (tM - tL), by omega⟩).1 := by
      congr 1
    rw [hfeq]; exact hall_fwd (k - (tM - tL)) (by omega)

/-- The 16 rung nodes on `colCutL` and `colCutR` lie in `inXL, inXR, inYL, inYR` in strict
outer-to-inner order (`m = 15 - j` is strictly increasing along `inXL, inXR, inYL, inYR` as
`j : Fin 16` increases from `0` to `15`). -/
public lemma cc_rung_nodes_ordered {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR) :
    let uL (m : Fin 16) : ℕ :=
      let r : Fin s := ⟨m.1 + 1, by omega⟩
      ((D.ringCyc r).verts.rotate (D.rot r))[cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL]'(
        (cc_maxNodeIdx_X_spec hS hCyl hw2 hP D r colCutL).2.2.1.choose)
    let uR (m : Fin 16) : ℕ :=
      let r : Fin s := ⟨m.1 + 1, by omega⟩
      ((D.ringCyc r).verts.rotate (D.rot r))[cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR]'(
        (cc_minNodeIdx_X_spec hS hCyl hw2 hP D r colCutR).2.2.1.choose)
    let vL (m : Fin 16) : ℕ :=
      let r : Fin s := ⟨m.1 + 1, by omega⟩
      ((D.ringCyc r).verts.rotate (D.rot r))[cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL]'(
        (cc_maxNodeIdx_Y_spec hS hCyl hw2 hP D r colCutL).2.2.1.choose)
    let vR (m : Fin 16) : ℕ :=
      let r : Fin s := ⟨m.1 + 1, by omega⟩
      ((D.ringCyc r).verts.rotate (D.rot r))[cc_minNodeIdx_Y hS hCyl hw2 hP D r colCutR]'(
        (cc_minNodeIdx_Y_spec hS hCyl hw2 hP D r colCutR).2.2.1.choose)
    (∀ m : Fin 16, uL m ∈ ctx.inXL ∧ uR m ∈ ctx.inXR ∧ vL m ∈ ctx.inYL ∧ vR m ∈ ctx.inYR) ∧
    (∀ m₁ m₂ : Fin 16, m₁ < m₂ →
      ctx.inXL.idxOf (uL m₂) < ctx.inXL.idxOf (uL m₁) ∧
      ctx.inXR.idxOf (uR m₂) < ctx.inXR.idxOf (uR m₁) ∧
      ctx.inYL.idxOf (vL m₂) < ctx.inYL.idxOf (vL m₁) ∧
      ctx.inYR.idxOf (vR m₂) < ctx.inYR.idxOf (vR m₁)) := by
  classical
  intro uL uR vL vR
  let r0 : Fin s := ⟨0, hs⟩
  -- Helper for X-side cut column `col` (`P_X` = `pathSlice (D.pO col) 0 kX`):
  have hX_side : ∀ (col : Fin w) (kX : ℕ) (hkX_lo : D.xLo col r0 ≤ kX) (hkX_lt : kX < (D.pO col).verts.length)
      (x0 v0 : ℕ) (inL : List ℕ) (P_s : Path)
      (hx0 : x0 = D.xs col) (hv0 : v0 = (D.pO col).verts[kX]'hkX_lt)
      (hPs : P_s = pathSlice (D.pO col) 0 kX (Nat.zero_le _) hkX_lt)
      (hsub : ([x0] ++ inL ++ [v0]).Sublist P_s.verts)
      (hiff : ∀ v, v ∈ [x0] ++ inL ++ [v0] ↔ v ∈ P_s.verts ∧ R.map.IsNode v)
      (f : Fin 16 → ℕ)
      (hf_spec : ∀ m : Fin 16,
        let r : Fin s := ⟨m.1 + 1, by omega⟩
        R.map.IsNode (f m) ∧ f m ∈ (C r).verts ∧
        ∃ (k : ℕ) (hk : k < (D.pO col).verts.length),
          D.xLo col r ≤ k ∧ k ≤ D.xHi col r ∧ (D.pO col).verts[k]'hk = f m),
      (∀ m : Fin 16, f m ∈ inL) ∧ (∀ m₁ m₂ : Fin 16, m₁ < m₂ → inL.idxOf (f m₂) < inL.idxOf (f m₁)) := by
    intro col kX hkX_lo hkX_lt x0 v0 inL P_s hx0 hv0 hPs hsub hiff f hf_spec
    have hPs_nd : P_s.verts.Nodup := (hPs ▸ pathSlice_isPathIn (D.hpO_path col).1 (Nat.zero_le _) hkX_lt).2.1
    have hnds_nd : ([x0] ++ inL ++ [v0]).Nodup := hPs_nd.sublist hsub
    have hmem : ∀ m : Fin 16, f m ∈ inL := fun m => by
      obtain ⟨hnd, hC, k, hk, hk1, hk2, hgk⟩ := hf_spec m
      have hro := (D.hxy_ring_ord col (show r0 < ⟨m.1 + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).1
      have hmem_Ps : f m ∈ P_s.verts := by
        rw [hPs]; exact (pathSlice_verts_mem _ _ _).mpr ⟨k, Nat.zero_le _, by omega, hk, hgk⟩
      have hmem_all := (hiff (f m)).mpr ⟨hmem_Ps, hnd⟩
      simp only [List.mem_append, List.mem_singleton] at hmem_all
      rcases hmem_all with (heq | hin) | heq
      · exact absurd (heq ▸ hx0 ▸ isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X col))
          (cc_ring_avoids_sites hCyl arcChoice hN ⟨m.1 + 1, by omega⟩ (by show m.1 + 1 + 1 < s; have := m.2; omega) _ hC)
      · exact hin
      · have hne : f m ≠ v0 := fun h => by
          rw [hv0, ← hgk] at h
          have hk_eq := ((D.hpO_path col).1.2.1.getElem_inj_iff).mp h
          have : D.xLo col r0 ≤ kX := hkX_lo; omega
        exact (hne heq).elim
    refine ⟨hmem, fun m₁ m₂ h12 => ?_⟩
    obtain ⟨_, _, k1, hk1, hk1a, hk1b, hgk1⟩ := hf_spec m₁
    obtain ⟨_, _, k2, hk2, hk2a, hk2b, hgk2⟩ := hf_spec m₂
    have hro := (D.hxy_ring_ord col (show (⟨m₁.1 + 1, by omega⟩ : Fin s) < ⟨m₂.1 + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).1
    have hk_lt : k2 < k1 := by omega
    have hro1 := (D.hxy_ring_ord col (show r0 < ⟨m₁.1 + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).1
    have hPs_len : P_s.verts.length = kX + 1 := by rw [hPs, pathSlice_length]; omega
    have hgP1 : P_s.verts[k1]'(by omega) = f m₁ := by
      have h1 : P_s.verts[k1]'(by omega) = (pathSlice (D.pO col) 0 kX (Nat.zero_le _) hkX_lt).verts[k1]'(by rw [pathSlice_length]; omega) := by
        simp only [hPs]
      rw [h1, pathSlice_getElem]; simpa only [Nat.zero_add] using hgk1
    have hgP2 : P_s.verts[k2]'(by omega) = f m₂ := by
      have h1 : P_s.verts[k2]'(by omega) = (pathSlice (D.pO col) 0 kX (Nat.zero_le _) hkX_lt).verts[k2]'(by rw [pathSlice_length]; omega) := by
        simp only [hPs]
      rw [h1, pathSlice_getElem]; simpa only [Nat.zero_add] using hgk2
    have hidxP1 : P_s.verts.idxOf (f m₁) = k1 := by rw [← hgP1]; exact List.Nodup.idxOf_getElem hPs_nd k1 (by omega)
    have hidxP2 : P_s.verts.idxOf (f m₂) = k2 := by rw [← hgP2]; exact List.Nodup.idxOf_getElem hPs_nd k2 (by omega)
    have hin_sub : inL.Sublist P_s.verts :=
      (List.sublist_append_right [x0] inL).trans ((List.sublist_append_left ([x0] ++ inL) [v0]).trans hsub)
    let a := inL.idxOf (f m₂); let b := inL.idxOf (f m₁)
    have ha : a < inL.length := List.idxOf_lt_length_iff.mpr (hmem m₂)
    have hb : b < inL.length := List.idxOf_lt_length_iff.mpr (hmem m₁)
    by_contra hge
    rcases lt_or_eq_of_le (Nat.le_of_not_lt hge) with hba | heq
    · have := sublist_idxOf_lt hin_sub hPs_nd hb ha hba
      rw [List.getElem_idxOf hb, List.getElem_idxOf ha, hidxP1, hidxP2] at this; omega
    · have hf_eq : f m₂ = f m₁ := by
        rw [← List.getElem_idxOf ha, ← List.getElem_idxOf hb]; congr 1; exact heq.symm
      rw [hf_eq, hidxP1] at hidxP2; omega
  -- Helper for Y-side cut column `col` (`P_Y` = `(pathSlice (D.pO col) kY (len - 1)).reverse`):
  have hY_side : ∀ (col : Fin w) (kY : ℕ) (hkY_hi : kY ≤ D.yHi col r0) (hkY_lt : kY < (D.pO col).verts.length)
      (y0 v0 : ℕ) (inL : List ℕ) (P_s : Path)
      (hy0 : y0 = D.ys col) (hv0 : v0 = (D.pO col).verts[kY]'hkY_lt)
      (hPs : P_s = (pathSlice (D.pO col) kY ((D.pO col).verts.length - 1) (Nat.le_sub_one_of_lt hkY_lt)
        (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hkY_lt) Nat.zero_lt_one)).reverse)
      (hsub : ([y0] ++ inL ++ [v0]).Sublist P_s.verts)
      (hiff : ∀ v, v ∈ [y0] ++ inL ++ [v0] ↔ v ∈ P_s.verts ∧ R.map.IsNode v)
      (f : Fin 16 → ℕ)
      (hf_spec : ∀ m : Fin 16,
        let r : Fin s := ⟨m.1 + 1, by omega⟩
        R.map.IsNode (f m) ∧ f m ∈ (C r).verts ∧
        ∃ (k : ℕ) (hk : k < (D.pO col).verts.length),
          D.yLo col r ≤ k ∧ k ≤ D.yHi col r ∧ (D.pO col).verts[k]'hk = f m),
      (∀ m : Fin 16, f m ∈ inL) ∧ (∀ m₁ m₂ : Fin 16, m₁ < m₂ → inL.idxOf (f m₂) < inL.idxOf (f m₁)) := by
    intro col kY hkY_hi hkY_lt y0 v0 inL P_s hy0 hv0 hPs hsub hiff f hf_spec
    let Praw := pathSlice (D.pO col) kY ((D.pO col).verts.length - 1) (Nat.le_sub_one_of_lt hkY_lt)
      (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hkY_lt) Nat.zero_lt_one)
    have hPraw_p := pathSlice_isPathIn (D.hpO_path col).1 (Nat.le_sub_one_of_lt hkY_lt)
      (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hkY_lt) Nat.zero_lt_one)
    have hPs_nd : P_s.verts.Nodup := (hPs ▸ Path.reverse_isPathIn hPraw_p).2.1
    have hPraw_len : Praw.verts.length = (D.pO col).verts.length - kY := by
      dsimp only [Praw]; rw [pathSlice_length]; omega
    have hPs_len : P_s.verts.length = (D.pO col).verts.length - kY := by
      rw [hPs]; simp only [Path.reverse, List.length_reverse]; exact hPraw_len
    have hmem : ∀ m : Fin 16, f m ∈ inL := fun m => by
      obtain ⟨hnd, hC, k, hk, hk1, hk2, hgk⟩ := hf_spec m
      have hro := (D.hxy_ring_ord col (show r0 < ⟨m.1 + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).2
      have hmem_raw : f m ∈ Praw.verts :=
        (pathSlice_verts_mem _ _ _).mpr ⟨k, by omega, Nat.le_sub_one_of_lt hk, hk, hgk⟩
      have hmem_Ps : f m ∈ P_s.verts := by rw [hPs]; simpa [Path.reverse] using hmem_raw
      have hmem_all := (hiff (f m)).mpr ⟨hmem_Ps, hnd⟩
      simp only [List.mem_append, List.mem_singleton] at hmem_all
      rcases hmem_all with (heq | hin) | heq
      · exact absurd (heq ▸ hy0 ▸ isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y col))
          (cc_ring_avoids_sites hCyl arcChoice hN ⟨m.1 + 1, by omega⟩ (by show m.1 + 1 + 1 < s; have := m.2; omega) _ hC)
      · exact hin
      · have hne : f m ≠ v0 := fun h => by
          rw [hv0, ← hgk] at h
          have hk_eq := ((D.hpO_path col).1.2.1.getElem_inj_iff).mp h
          have : kY ≤ D.yHi col r0 := hkY_hi; omega
        exact (hne heq).elim
    refine ⟨hmem, fun m₁ m₂ h12 => ?_⟩
    obtain ⟨_, _, k1, hk1, hk1a, hk1b, hgk1⟩ := hf_spec m₁
    obtain ⟨_, _, k2, hk2, hk2a, hk2b, hgk2⟩ := hf_spec m₂
    have hro := (D.hxy_ring_ord col (show (⟨m₁.1 + 1, by omega⟩ : Fin s) < ⟨m₂.1 + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).2
    have hro1 := (D.hxy_ring_ord col (show r0 < ⟨m₁.1 + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).2
    have hk_lt : k1 < k2 := by omega
    have hget_Ps : ∀ (k : ℕ) (hk : k < (D.pO col).verts.length) (hkge : kY ≤ k),
        P_s.verts[(D.pO col).verts.length - 1 - k]'(by rw [hPs_len]; omega) = (D.pO col).verts[k]'hk := fun k hk hkge => by
      have h1 : P_s.verts[(D.pO col).verts.length - 1 - k]'(by rw [hPs_len]; omega) =
          Praw.verts.reverse[(D.pO col).verts.length - 1 - k]'(by rw [List.length_reverse, hPraw_len]; omega) := by
        simp only [hPs, Praw, Path.reverse]
      rw [h1, List.getElem_reverse]; dsimp only [Praw]; rw [pathSlice_getElem]
      congr 1; rw [pathSlice_length]; omega
    have hidxP1 : P_s.verts.idxOf (f m₁) = (D.pO col).verts.length - 1 - k1 := by
      rw [← hgk1, ← hget_Ps k1 hk1 (by omega)]
      exact List.Nodup.idxOf_getElem hPs_nd _ (by omega)
    have hidxP2 : P_s.verts.idxOf (f m₂) = (D.pO col).verts.length - 1 - k2 := by
      rw [← hgk2, ← hget_Ps k2 hk2 (by omega)]
      exact List.Nodup.idxOf_getElem hPs_nd _ (by omega)
    have hin_sub : inL.Sublist P_s.verts :=
      (List.sublist_append_right [y0] inL).trans ((List.sublist_append_left ([y0] ++ inL) [v0]).trans hsub)
    let a := inL.idxOf (f m₂); let b := inL.idxOf (f m₁)
    have ha : a < inL.length := List.idxOf_lt_length_iff.mpr (hmem m₂)
    have hb : b < inL.length := List.idxOf_lt_length_iff.mpr (hmem m₁)
    by_contra hge
    rcases lt_or_eq_of_le (Nat.le_of_not_lt hge) with hba | heq
    · have := sublist_idxOf_lt hin_sub hPs_nd hb ha hba
      rw [List.getElem_idxOf hb, List.getElem_idxOf ha, hidxP1, hidxP2] at this; omega
    · have hf_eq : f m₂ = f m₁ := by
        rw [← List.getElem_idxOf ha, ← List.getElem_idxOf hb]; congr 1; exact heq.symm
      rw [hf_eq, hidxP1] at hidxP2; omega
  have hXL := hX_side colCutL ctx.kXL ctx.hkXL_lo ctx.hkXL_lt ctx.xXL ctx.vXL ctx.inXL ctx.P_XL
    ctx.hxXL ctx.hvXL_eq ctx.hPXL_eq ctx.hnds_XL_sub ctx.hnds_XL_iff uL (fun m => by
      let r : Fin s := ⟨m.1 + 1, by omega⟩
      have hsp := cc_maxNodeIdx_X_spec hS hCyl hw2 hP D r colCutL
      obtain ⟨k, hk1, hk2, hk, hgk⟩ := (D.hc_mem_X r colCutL (uL m)).mpr ⟨_, hsp.1, hsp.2.1, hsp.2.2.1.choose, rfl⟩
      exact ⟨hsp.2.2.1.choose_spec, (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem _)), k, hk, hk1, hk2, hgk⟩)
  have hXR := hX_side colCutR ctx.kXR ctx.hkXR_lo ctx.hkXR_lt ctx.xXR ctx.vXR ctx.inXR ctx.P_XR
    ctx.hxXR ctx.hvXR_eq ctx.hPXR_eq ctx.hnds_XR_sub ctx.hnds_XR_iff uR (fun m => by
      let r : Fin s := ⟨m.1 + 1, by omega⟩
      have hsp := cc_minNodeIdx_X_spec hS hCyl hw2 hP D r colCutR
      obtain ⟨k, hk1, hk2, hk, hgk⟩ := (D.hc_mem_X r colCutR (uR m)).mpr ⟨_, hsp.1, hsp.2.1, hsp.2.2.1.choose, rfl⟩
      exact ⟨hsp.2.2.1.choose_spec, (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem _)), k, hk, hk1, hk2, hgk⟩)
  have hYL := hY_side colCutL ctx.kYL ctx.hkYL_hi ctx.hkYL_lt ctx.yYL ctx.vYL ctx.inYL ctx.P_YL
    ctx.hyYL ctx.hvYL_eq ctx.hPYL_eq ctx.hnds_YL_sub ctx.hnds_YL_iff vL (fun m => by
      let r : Fin s := ⟨m.1 + 1, by omega⟩
      have hsp := cc_maxNodeIdx_Y_spec hS hCyl hw2 hP D r colCutL
      obtain ⟨k, hk1, hk2, hk, hgk⟩ := (D.hc_mem_Y r colCutL (vL m)).mpr ⟨_, hsp.1, hsp.2.1, hsp.2.2.1.choose, rfl⟩
      exact ⟨hsp.2.2.1.choose_spec, (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem _)), k, hk, hk1, hk2, hgk⟩)
  have hYR := hY_side colCutR ctx.kYR ctx.hkYR_hi ctx.hkYR_lt ctx.yYR ctx.vYR ctx.inYR ctx.P_YR
    ctx.hyYR ctx.hvYR_eq ctx.hPYR_eq ctx.hnds_YR_sub ctx.hnds_YR_iff vR (fun m => by
      let r : Fin s := ⟨m.1 + 1, by omega⟩
      have hsp := cc_minNodeIdx_Y_spec hS hCyl hw2 hP D r colCutR
      obtain ⟨k, hk1, hk2, hk, hgk⟩ := (D.hc_mem_Y r colCutR (vR m)).mpr ⟨_, hsp.1, hsp.2.1, hsp.2.2.1.choose, rfl⟩
      exact ⟨hsp.2.2.1.choose_spec, (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem _)), k, hk, hk1, hk2, hgk⟩)
  exact ⟨fun m => ⟨hXL.1 m, hXR.1 m, hYL.1 m, hYR.1 m⟩,
    fun m₁ m₂ h12 => ⟨hXL.2 m₁ m₂ h12, hXR.2 m₁ m₂ h12, hYL.2 m₁ m₂ h12, hYR.2 m₁ m₂ h12⟩⟩

end InRecMembership

/-! ## 3. Remaining strip edges `E_rem`: shared terminals, cycle avoidance, and `E_rem ⊆ I_1` -/

section EremProps

/-- An edge `e` of `S.graph` belongs to the strip subgraph of `Q` in `SZ = deleteVertsSociety S Z`. -/
@[expose] public def cc_isStripEdge (S : Society) (Z : Finset ℕ) (Q : Transaction) (XQ YQ : List ℕ)
    (e : Fin S.graph.m) : Prop :=
  ∃ idx : Fin (deleteVertsSociety S Z).graph.m,
    idx.1 ∈ (stripSubgraph (deleteVertsSociety S Z) Q XQ YQ).edges ∧
    S.graph.edge e = (deleteVertsSociety S Z).graph.edge idx

/-- Every vertex of an edge `e` of `S.graph` satisfying `cc_isStripEdge` lies in
`(stripSubgraph SZ Q XQ YQ).verts`. -/
public lemma cc_isStripEdge_ends_in_strip {S : Society} {Z : Finset ℕ} {Q : Transaction}
    {XQ YQ : List ℕ} (hQ : Q.IsTransaction (deleteVertsSociety S Z)) {e : Fin S.graph.m}
    (he : cc_isStripEdge S Z Q XQ YQ e) :
    (S.graph.edge e).1 ∈ (stripSubgraph (deleteVertsSociety S Z) Q XQ YQ).verts ∧
    (S.graph.edge e).2 ∈ (stripSubgraph (deleteVertsSociety S Z) Q XQ YQ).verts := by
  let SZ := deleteVertsSociety S Z
  obtain ⟨idx, hidx, heq⟩ := he
  rw [heq]
  rcases hidx with hbase | ⟨B, hB, hB_e⟩
  · obtain ⟨P, hP, heP⟩ := hbase
    have hPp := (hQ.1 P hP).1
    obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp heP
    obtain ⟨hlt, _, hjo⟩ := hPp.2.2.2.2 ⟨k, hk⟩
    have hEL := hPp.2.2.1
    rw [List.getD_eq_getElem P.verts 0 (by omega), List.getD_eq_getElem P.verts 0 (by omega)] at hjo
    have hge : SZ.graph.edge ⟨P.edges[k]'hk, hlt⟩ = SZ.graph.edge idx := by congr 1; exact Fin.ext hgk
    simp only [Fin.getElem_fin] at hjo
    rw [hge] at hjo
    have h1m : P.verts[k]'(by omega) ∈ (stripBaseH' Q XQ YQ).verts :=
      Or.inl ⟨P, hP, List.getElem_mem _⟩
    have h2m : P.verts[k + 1]'(by omega) ∈ (stripBaseH' Q XQ YQ).verts :=
      Or.inl ⟨P, hP, List.getElem_mem _⟩
    rcases hjo with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨Or.inl (ha ▸ h1m), Or.inl (hb ▸ h2m)⟩
    · exact ⟨Or.inl (ha ▸ h2m), Or.inl (hb ▸ h1m)⟩
  · obtain ⟨_, _, h1, h2⟩ := hB_e
    exact ⟨Or.inr ⟨B, hB, h1⟩, Or.inr ⟨B, hB, h2⟩⟩

/-- Shared-terminal, cycle-avoidance, and `I_1`-containment properties of every remaining strip edge
`e ∈ E_rem` (`cc_isStripEdge`, neither `inRecX` nor `inRecY`). -/
public theorem cc_Erem_props {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {Z : Finset ℕ} {𝒴 : Finset (Fin w)}
    (hZ_CI0 : ∀ z ∈ Z, z ∈ (T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts)
    (hpO_noZ : ∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ (D.pO i).verts, v ∉ Z)
    {sk w' : ℕ} (hw' : 2 ≤ w') (hsk_hi : sk + w' + 40 ≤ w)
    (hclean : ∀ d : ℕ, d < w' + 40 → ∀ hlt : sk + d < w, (⟨sk + d, hlt⟩ : Fin w) ∉ 𝒴)
    {Q : Transaction}
    (hQ_len : Q.paths.length = w')
    (hQ_props : ∀ t : Fin Q.paths.length,
      Q.paths[t].verts = (D.pO ⟨sk + 20 + t.1, by omega⟩).verts ∧
      Q.paths[t].first = D.xs ⟨sk + 20 + t.1, by omega⟩ ∧
      Q.paths[t].last = D.ys ⟨sk + 20 + t.1, by omega⟩)
    (hQ_cc : IsCrosscapWithSegments (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    (ctx : FlipRectsCtx T hR arcChoice hs hN D ⟨sk + 16, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩) :
    let SZ := deleteVertsSociety S Z
    let XQ := D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
    let YQ := D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
    let r1 : Fin s := ⟨1, by omega⟩
    let Γ1 := T.fullTrace hR (hN.grounded r1) (hN.avoids_center r1)
    ∀ (e : Fin S.graph.m),
      cc_isStripEdge S Z Q XQ YQ e →
      ¬ inRecX ctx (Rendition.cellOfEdge hR e.2) →
      ¬ inRecY ctx (Rendition.cellOfEdge hR e.2) →
      ∀ v, (v = (S.graph.edge e).1 ∨ v = (S.graph.edge e).2) →
        ((∃ z : Fin ctx.rim.M_rim.F,
            (onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X z ∨ ctx.rim.M_rim.OnCycle ctx.Γ_RecX z) ∧
            ctx.rim.M_rim.lab z = some v) → v ∈ ctx.inG0X) ∧
        ((∃ z : Fin ctx.rim.M_rim.F,
            (onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y z ∨ ctx.rim.M_rim.OnCycle ctx.Γ_RecY z) ∧
            ctx.rim.M_rim.lab z = some v) → v ∈ ctx.inG0Y) ∧
        (∀ m : Fin 16, v ∉ (C ⟨m.1 + 1, by omega⟩).verts) ∧
        v ∈ (T.innerSubgraph arcChoice Γ1).verts := by
  classical
  intro SZ XQ YQ r1 Γ1
  have hw2 : 2 ≤ w := by omega
  let r0 : Fin s := ⟨0, hs⟩
  let colCutL : Fin w := ⟨sk + 16, by omega⟩
  let colCutR : Fin w := ⟨sk + 20 + w' + 2, by omega⟩
  have hCL_gap : colCutL.1 + 1 < colCutR.1 := by dsimp only [colCutL, colCutR]; omega
  obtain ⟨hout_col, hout_ring⟩ :=
    cc_nonFlat_outside_strip hS hCyl (by omega) hP D hZ_CI0 hpO_noZ hw' hsk_hi hclean hQ_len hQ_props hQ_cc hIso
  have hCL_out : ∀ v ∈ (D.pO colCutL).verts, v ∉ (stripSubgraph SZ Q XQ YQ).verts :=
    hout_col colCutL (hclean 16 (by omega) _) (Or.inl (by dsimp only [colCutL]; omega))
  have hCR_clean : colCutR ∉ 𝒴 := by
    have h := hclean (20 + w' + 2) (by omega) (by omega)
    exact (show (⟨sk + (20 + w' + 2), by omega⟩ : Fin w) = colCutR from Fin.ext (by dsimp only [colCutR]; omega)) ▸ h
  have hCR_out : ∀ v ∈ (D.pO colCutR).verts, v ∉ (stripSubgraph SZ Q XQ YQ).verts :=
    hout_col colCutR hCR_clean (Or.inr (by dsimp only [colCutR]; omega))
  -- Helper: endpoint `v` of `e ∈ E_rem` has `v ∈ (stripSubgraph SZ Q XQ YQ).verts` and `v ∈ R.cells[i].verts`:
  have hend_in : ∀ (e : Fin S.graph.m), cc_isStripEdge S Z Q XQ YQ e →
      ∀ v, (v = (S.graph.edge e).1 ∨ v = (S.graph.edge e).2) →
        v ∈ (stripSubgraph SZ Q XQ YQ).verts ∧ v ∈ R.cells[Rendition.cellOfEdge hR e.2].verts := by
    intro e he v hv
    have hst := cc_isStripEdge_ends_in_strip hQ_cc.1 he
    obtain ⟨_, h1, h2⟩ := hR.edge_ends_in_cell (List.getElem_mem (Rendition.cellOfEdge hR e.2).2)
      (Rendition.cellOfEdge_mem hR e.2)
    rcases hv with rfl | rfl
    · exact ⟨hst.1, h1⟩
    · exact ⟨hst.2, h2⟩
  -- Part (a): shared terminal with `M_RecX` lies in `ctx.inG0X`:
  have hportX : ∀ (e : Fin S.graph.m), cc_isStripEdge S Z Q XQ YQ e →
      ¬ inRecX ctx (Rendition.cellOfEdge hR e.2) →
      ∀ v, (v = (S.graph.edge e).1 ∨ v = (S.graph.edge e).2) →
        (∃ z : Fin ctx.rim.M_rim.F,
          (onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X z ∨ ctx.rim.M_rim.OnCycle ctx.Γ_RecX z) ∧
          ctx.rim.M_rim.lab z = some v) → v ∈ ctx.inG0X := by
    intro e he hnotX v hv ⟨zX, hzX_in, hzX_lab⟩
    obtain ⟨hv_st, hv_cell⟩ := hend_in e he v hv
    let i := Rendition.cellOfEdge hR e.2
    have hv_node : R.map.IsNode v := (T.isNode_iff v).mp ((ctx.rim.hMr_node v).mp ⟨zX, hzX_lab⟩)
    have hv_port : v ∈ R.cells[i].ports := hR.node_in_cell_is_port (List.getElem_mem i.2) hv_cell hv_node
    obtain ⟨zI, hzIf, hzIl⟩ := TracedMap.port_in_shrunkFace hCyl T arcChoice i hv_port
    have hne_out : ¬ T.map.SameFace T.outerFlag (T.shrunkFace arcChoice i) :=
      fun h => cc_shrunkFace_ne_outer T arcChoice i h.symm
    have hsf_r : ctx.rim.M_rim.SameFace (ctx.rim.embR zI) (ctx.rim.embR (T.shrunkFace arcChoice i)) :=
      ((ctx.rim.hMr_unt _ hne_out).2.2.1 zI).mpr hzIf.symm |>.symm
    have hnot_side : ¬ onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR zI) := by
      intro hon
      have hon_sf : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR (T.shrunkFace arcChoice i)) :=
        Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hsf_r.symm).mono fun _ _ f => Or.inl f) hon
      by_cases hic : i.1 = R.center
      · simp only [TracedMap.shrunkFace, dite_eq_left hic] at hon_sf
        exact ctx.hcenter_not_X hon_sf
      · exact hnotX ⟨hic, hon_sf⟩
    let bdryX := [ctx.xXL] ++ ctx.inXL ++ [ctx.vXL] ++ ctx.inG0X ++ [ctx.vXR] ++ ctx.inXR.reverse ++ [ctx.xXR] ++ ctx.inX.reverse
    have hv_bdryX : v ∈ bdryX := by
      by_contra hnb
      have hconn := cc_node_sameSide_off_bdry ctx.rim.hMr_val ctx.hΓX_step_labs v (ctx.rim.embR zI) zX
        ((ctx.rim.hMr_lab zI).trans hzIl) hzX_lab hnb
      rcases hzX_in with hsd | ⟨c, hc, hse⟩
      · exact hnot_side (Relation.EqvGen.trans _ _ _ hconn hsd)
      · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hc
        obtain ⟨⟨h1, hl1⟩, ⟨h2, hl2⟩⟩ := ctx.hΓX_step_labs ⟨q, hq⟩
        have hmem_b : v ∈ bdryX := by
          rcases (ctx.rim.M_rim.toMap.sameEdge_iff ctx.rim.hMr_val.1).mp hse with h | h | h | h
          · exact Option.some.inj (hl1.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzX_lab)) ▸ List.getElem_mem h1
          · exact Option.some.inj (hl2.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzX_lab)) ▸ List.getElem_mem h2
          · exact Option.some.inj (hl1.symm.trans ((ctx.rim.hMr_val.2.1 _).2.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzX_lab))) ▸ List.getElem_mem h1
          · rw [ctx.rim.hMr_val.1.t0_t2] at h
            exact Option.some.inj (hl2.symm.trans ((ctx.rim.hMr_val.2.1 _).2.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzX_lab))) ▸ List.getElem_mem h2
        exact hnb hmem_b
    simp only [bdryX, List.mem_append, List.mem_reverse, List.mem_singleton] at hv_bdryX
    rcases hv_bdryX with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact (hCL_out v (h ▸ ctx.hxXL ▸ D.hpO_first colCutL ▸ path_first_mem_nf (D.hpO_path colCutL).1.1) hv_st).elim
    · have hPXL := ((ctx.hnds_XL_iff v).mp (by simp [h])).1
      rw [ctx.hPXL_eq] at hPXL
      obtain ⟨j, _, _, hj, hgj⟩ := (pathSlice_verts_mem _ _ v).mp hPXL
      exact (hCL_out v (hgj ▸ List.getElem_mem hj) hv_st).elim
    · exact (hCL_out v (h ▸ ctx.hvXL_eq ▸ List.getElem_mem _) hv_st).elim
    · exact h
    · exact (hCR_out v (h ▸ ctx.hvXR_eq ▸ List.getElem_mem _) hv_st).elim
    · have hPXR := ((ctx.hnds_XR_iff v).mp (by simp [h])).1
      rw [ctx.hPXR_eq] at hPXR
      obtain ⟨j, _, _, hj, hgj⟩ := (pathSlice_verts_mem _ _ v).mp hPXR
      exact (hCR_out v (hgj ▸ List.getElem_mem hj) hv_st).elim
    · exact (hCR_out v (h ▸ ctx.hxXR ▸ D.hpO_first colCutR ▸ path_first_mem_nf (D.hpO_path colCutR).1.1) hv_st).elim
    · exfalso
      by_cases hic : i.1 = R.center
      · have hv_Xcut : v ∈ D.subBankX colCutL colCutR := by rw [← ctx.hX_cut]; simp [h]
        have hv_X : v ∈ X := (subSlice_sublist X _ _).subset hv_Xcut
        have hv_I0 : v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0))).verts := by
          left; right
          refine ⟨i, ?_, hv_cell⟩
          simp only [TracedMap.onDiskSide, TracedMap.shrunkFace, dite_eq_left hic]; exact Relation.EqvGen.refl _
        exact cc_site_not_CI0 (arcChoice := arcChoice) hCyl (by omega) hN
          (isSegmentList_subset hP.2.2.1 _ hv_X) (Or.inl hv_I0)
      · exact hnotX (cc_cell_at_inX_inRecX hCyl ctx hic h hv_cell)
  -- Part (b): shared terminal with `M_RecY` lies in `ctx.inG0Y`:
  have hportY : ∀ (e : Fin S.graph.m), cc_isStripEdge S Z Q XQ YQ e →
      ¬ inRecY ctx (Rendition.cellOfEdge hR e.2) →
      ∀ v, (v = (S.graph.edge e).1 ∨ v = (S.graph.edge e).2) →
        (∃ z : Fin ctx.rim.M_rim.F,
          (onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y z ∨ ctx.rim.M_rim.OnCycle ctx.Γ_RecY z) ∧
          ctx.rim.M_rim.lab z = some v) → v ∈ ctx.inG0Y := by
    intro e he hnotY v hv ⟨zY, hzY_in, hzY_lab⟩
    obtain ⟨hv_st, hv_cell⟩ := hend_in e he v hv
    let i := Rendition.cellOfEdge hR e.2
    have hv_node : R.map.IsNode v := (T.isNode_iff v).mp ((ctx.rim.hMr_node v).mp ⟨zY, hzY_lab⟩)
    have hv_port : v ∈ R.cells[i].ports := hR.node_in_cell_is_port (List.getElem_mem i.2) hv_cell hv_node
    obtain ⟨zI, hzIf, hzIl⟩ := TracedMap.port_in_shrunkFace hCyl T arcChoice i hv_port
    have hne_out : ¬ T.map.SameFace T.outerFlag (T.shrunkFace arcChoice i) :=
      fun h => cc_shrunkFace_ne_outer T arcChoice i h.symm
    have hsf_r : ctx.rim.M_rim.SameFace (ctx.rim.embR zI) (ctx.rim.embR (T.shrunkFace arcChoice i)) :=
      ((ctx.rim.hMr_unt _ hne_out).2.2.1 zI).mpr hzIf.symm |>.symm
    have hnot_side : ¬ onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR zI) := by
      intro hon
      have hon_sf : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR (T.shrunkFace arcChoice i)) :=
        Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hsf_r.symm).mono fun _ _ f => Or.inl f) hon
      by_cases hic : i.1 = R.center
      · simp only [TracedMap.shrunkFace, dite_eq_left hic] at hon_sf
        exact ctx.hcenter_not_Y hon_sf
      · exact hnotY ⟨hic, hon_sf⟩
    let bdryY := [ctx.yYR] ++ ctx.inYR ++ [ctx.vYR] ++ ctx.inG0Y ++ [ctx.vYL] ++ ctx.inYL.reverse ++ [ctx.yYL] ++ ctx.inY.reverse
    have hv_bdryY : v ∈ bdryY := by
      by_contra hnb
      have hconn := cc_node_sameSide_off_bdry ctx.rim.hMr_val ctx.hΓY_step_labs v (ctx.rim.embR zI) zY
        ((ctx.rim.hMr_lab zI).trans hzIl) hzY_lab hnb
      rcases hzY_in with hsd | ⟨c, hc, hse⟩
      · exact hnot_side (Relation.EqvGen.trans _ _ _ hconn hsd)
      · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hc
        obtain ⟨⟨h1, hl1⟩, ⟨h2, hl2⟩⟩ := ctx.hΓY_step_labs ⟨q, hq⟩
        have hmem_b : v ∈ bdryY := by
          rcases (ctx.rim.M_rim.toMap.sameEdge_iff ctx.rim.hMr_val.1).mp hse with h | h | h | h
          · exact Option.some.inj (hl1.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzY_lab)) ▸ List.getElem_mem h1
          · exact Option.some.inj (hl2.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzY_lab)) ▸ List.getElem_mem h2
          · exact Option.some.inj (hl1.symm.trans ((ctx.rim.hMr_val.2.1 _).2.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzY_lab))) ▸ List.getElem_mem h1
          · rw [ctx.rim.hMr_val.1.t0_t2] at h
            exact Option.some.inj (hl2.symm.trans ((ctx.rim.hMr_val.2.1 _).2.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzY_lab))) ▸ List.getElem_mem h2
        exact hnb hmem_b
    simp only [bdryY, List.mem_append, List.mem_reverse, List.mem_singleton] at hv_bdryY
    rcases hv_bdryY with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact (hCR_out v (h ▸ ctx.hyYR ▸ D.hpO_last colCutR ▸ (path_verts_last_nf (D.hpO_path colCutR).1.1 ▸ List.getElem_mem _)) hv_st).elim
    · have hPYR := ((ctx.hnds_YR_iff v).mp (by simp [h])).1
      rw [ctx.hPYR_eq] at hPYR
      have hraw : v ∈ (pathSlice (D.pO colCutR) ctx.kYR ((D.pO colCutR).verts.length - 1)
          (Nat.le_sub_one_of_lt ctx.hkYR_lt) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) ctx.hkYR_lt) Nat.zero_lt_one)).verts := by
        simpa [Path.reverse] using hPYR
      obtain ⟨j, _, _, hj, hgj⟩ := (pathSlice_verts_mem _ _ v).mp hraw
      exact (hCR_out v (hgj ▸ List.getElem_mem hj) hv_st).elim
    · exact (hCR_out v (h ▸ ctx.hvYR_eq ▸ List.getElem_mem _) hv_st).elim
    · exact h
    · exact (hCL_out v (h ▸ ctx.hvYL_eq ▸ List.getElem_mem _) hv_st).elim
    · have hPYL := ((ctx.hnds_YL_iff v).mp (by simp [h])).1
      rw [ctx.hPYL_eq] at hPYL
      have hraw : v ∈ (pathSlice (D.pO colCutL) ctx.kYL ((D.pO colCutL).verts.length - 1)
          (Nat.le_sub_one_of_lt ctx.hkYL_lt) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) ctx.hkYL_lt) Nat.zero_lt_one)).verts := by
        simpa [Path.reverse] using hPYL
      obtain ⟨j, _, _, hj, hgj⟩ := (pathSlice_verts_mem _ _ v).mp hraw
      exact (hCL_out v (hgj ▸ List.getElem_mem hj) hv_st).elim
    · exact (hCL_out v (h ▸ ctx.hyYL ▸ D.hpO_last colCutL ▸ (path_verts_last_nf (D.hpO_path colCutL).1.1 ▸ List.getElem_mem _)) hv_st).elim
    · exfalso
      by_cases hic : i.1 = R.center
      · have hv_Ycut : v ∈ (D.subBankY colCutL colCutR).reverse := by rw [← ctx.hY_cut]; simp [h]
        have hv_Y : v ∈ Y := (subSlice_sublist Y _ _).subset (List.mem_reverse.mp hv_Ycut)
        have hv_I0 : v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0))).verts := by
          left; right
          refine ⟨i, ?_, hv_cell⟩
          simp only [TracedMap.onDiskSide, TracedMap.shrunkFace, dite_eq_left hic]; exact Relation.EqvGen.refl _
        exact cc_site_not_CI0 (arcChoice := arcChoice) hCyl (by omega) hN
          (isSegmentList_subset hP.2.2.2.1 _ hv_Y) (Or.inl hv_I0)
      · exact hnotY (cc_cell_at_inY_inRecY hCyl ctx hic h hv_cell)
  -- Helper: if `v` is an endpoint of `e ∈ E_rem` and `v ∈ R.cells[j].verts` with `inRecX ctx j` (resp. `inRecY ctx j`),
  -- then `v ∈ ctx.inG0X` (resp. `ctx.inG0Y`), hence `v ∈ (C r0).verts`!
  have hshared_cell : ∀ (e : Fin S.graph.m), cc_isStripEdge S Z Q XQ YQ e →
      ¬ inRecX ctx (Rendition.cellOfEdge hR e.2) → ¬ inRecY ctx (Rendition.cellOfEdge hR e.2) →
      ∀ v, (v = (S.graph.edge e).1 ∨ v = (S.graph.edge e).2) →
        ∀ j : Fin R.cells.length, (inRecX ctx j ∨ inRecY ctx j) → v ∈ R.cells[j].verts →
          v ∈ (C r0).verts := by
    intro e he hnotX hnotY v hv j hj hvj
    obtain ⟨_, hvi⟩ := hend_in e he v hv
    have hij : Rendition.cellOfEdge hR e.2 ≠ j := fun h => by
      rcases hj with hX | hY
      · exact hnotX (h ▸ hX)
      · exact hnotY (h ▸ hY)
    have hv_nd : R.map.IsNode v := hR.shared_vert_is_node hij hvi hvj
    have hv_pj : v ∈ R.cells[j].ports := hR.node_in_cell_is_port (List.getElem_mem j.2) hvj hv_nd
    obtain ⟨zj, hzjf, hzjl⟩ := TracedMap.port_in_shrunkFace hCyl T arcChoice j hv_pj
    have hne_out : ¬ T.map.SameFace T.outerFlag (T.shrunkFace arcChoice j) :=
      fun h => cc_shrunkFace_ne_outer T arcChoice j h.symm
    have hsf_j : ctx.rim.M_rim.SameFace (ctx.rim.embR zj) (ctx.rim.embR (T.shrunkFace arcChoice j)) :=
      ((ctx.rim.hMr_unt _ hne_out).2.2.1 zj).mpr hzjf.symm |>.symm
    rcases hj with hX | hY
    · have hon : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR zj) :=
        Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hsf_j).mono fun _ _ f => Or.inl f) hX.2
      have hin := hportX e he hnotX v hv ⟨ctx.rim.embR zj, Or.inl hon, (ctx.rim.hMr_lab zj).trans hzjl⟩
      obtain ⟨t, ht, _, _, rfl, _⟩ := (ctx.hG0X_iff v).mp (by simp [hin])
      exact (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht))
    · have hon : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR zj) :=
        Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hsf_j).mono fun _ _ f => Or.inl f) hY.2
      have hin := hportY e he hnotY v hv ⟨ctx.rim.embR zj, Or.inl hon, (ctx.rim.hMr_lab zj).trans hzjl⟩
      obtain ⟨t, ht, _, _, rfl, _⟩ := (ctx.hG0Y_iff v).mp (by simp [hin])
      exact (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht))
  -- Part (c): `E_rem` avoids `C (m + 1)` for all `m : Fin 16`:
  have hnoC : ∀ (e : Fin S.graph.m), cc_isStripEdge S Z Q XQ YQ e →
      ¬ inRecX ctx (Rendition.cellOfEdge hR e.2) → ¬ inRecY ctx (Rendition.cellOfEdge hR e.2) →
      ∀ v, (v = (S.graph.edge e).1 ∨ v = (S.graph.edge e).2) →
        ∀ m : Fin 16, v ∉ (C ⟨m.1 + 1, by omega⟩).verts := by
    intro e he hnotX hnotY v hv m hvC
    let r : Fin s := ⟨m.1 + 1, by omega⟩
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    obtain ⟨hv_st, _⟩ := hend_in e he v hv
    have hv_ov : v ∈ ov := List.mem_rotate.mpr ((D.hringCyc_verts r v).mpr hvC)
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hv_ov
    have hnot_out := fun hcond => hout_ring r (by dsimp only [r]; omega) t ht hcond hv_st
    have hordL : cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL < D.cLo r ⟨sk + 17, by omega⟩ := by
      have h1 := (cc_maxNodeIdx_X_spec hS hCyl hw2 hP D r colCutL).2.1
      have h2 := D.hc_strict r (show (⟨colCutL.1, by omega⟩ : Fin (2 * w)) < ⟨sk + 17, by omega⟩ from
        Fin.mk_lt_mk.mpr (by dsimp only [colCutL]; omega))
      omega
    have hordR : D.cHi r ⟨sk + 20 + w' + 1, by omega⟩ < cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR := by
      have h1 := (cc_minNodeIdx_X_spec hS hCyl hw2 hP D r colCutR).1
      have h2 := D.hc_strict r (show (⟨sk + 20 + w' + 1, by omega⟩ : Fin (2 * w)) < ⟨colCutR.1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by dsimp only [colCutR]; omega))
      omega
    have hordYL : cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL < D.cLo r ⟨w + (sk + 17), by omega⟩ := by
      have h1 := (cc_maxNodeIdx_Y_spec hS hCyl hw2 hP D r colCutL).2.1
      have h2 := D.hc_strict r (show (⟨w + colCutL.1, by omega⟩ : Fin (2 * w)) < ⟨w + (sk + 17), by omega⟩ from
        Fin.mk_lt_mk.mpr (by dsimp only [colCutL]; omega))
      omega
    have hordYR : D.cHi r ⟨w + (sk + 20 + w' + 1), by omega⟩ < cc_minNodeIdx_Y hS hCyl hw2 hP D r colCutR := by
      have h1 := (cc_minNodeIdx_Y_spec hS hCyl hw2 hP D r colCutR).1
      have h2 := D.hc_strict r (show (⟨w + (sk + 20 + w' + 1), by omega⟩ : Fin (2 * w)) < ⟨w + colCutR.1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by dsimp only [colCutR]; omega))
      omega
    have hcases : (D.cLo r ⟨sk + 17, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨sk + 20 + w' + 1, by omega⟩) ∨
        (D.cLo r ⟨w + (sk + 17), by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨w + (sk + 20 + w' + 1), by omega⟩) := by
      by_contra hno; apply hnot_out; omega
    have hr_ne0 : r ≠ r0 := fun h => by have := congrArg Fin.val h; dsimp only [r, r0] at this; omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨htLR, htR_lt, A, hAp, hAv, _, _, _, hAin⟩ := cc_ringArcX_inRecX hS hCyl hs18 hw2 hP hCL_gap ctx m
      change cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR < (D.ringCyc r).verts.length at htR_lt
      change A.verts = List.ofFn (fun d : Fin (cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR -
        cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL + 1) =>
        ov[cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL + d.1]'(by rw [List.length_rotate]; have := d.2; omega)) at hAv
      have ht_in : t - cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL < A.edges.length := by
        have hEL := hAp.2.2.1
        have hAL : A.verts.length = cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR -
            cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL + 1 := by rw [hAv, List.length_ofFn]
        omega
      let j := Rendition.cellOfEdge hR (hAp.2.2.2.2 ⟨t - cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL, ht_in⟩).1
      have hjX : inRecX ctx j := hAin _ _ (List.getElem_mem ht_in)
      have hv_j : ov[t]'ht ∈ R.cells[j].verts := by
        have h := (cc_cell_of_path_edge_ports hR hAp ht_in).1
        have hge : A.verts[t - cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL]'(by have := hAp.2.2.1; omega) = ov[t]'ht := by
          simp only [hAv, List.getElem_ofFn]; congr 1; omega
        exact hge ▸ h
      exact Set.disjoint_left.mp (hN.disjoint r r0 hr_ne0) hvC (hshared_cell e he hnotX hnotY _ hv j (Or.inl hjX) hv_j)
    · obtain ⟨htLR, htR_lt, A, hAp, hAv, _, _, _, hAin⟩ := cc_ringArcY_inRecY hS hCyl hs18 hw2 hP hCL_gap ctx m
      change cc_minNodeIdx_Y hS hCyl hw2 hP D r colCutR < (D.ringCyc r).verts.length at htR_lt
      change A.verts = List.ofFn (fun d : Fin (cc_minNodeIdx_Y hS hCyl hw2 hP D r colCutR -
        cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL + 1) =>
        ov[cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL + d.1]'(by rw [List.length_rotate]; have := d.2; omega)) at hAv
      have ht_in : t - cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL < A.edges.length := by
        have hEL := hAp.2.2.1
        have hAL : A.verts.length = cc_minNodeIdx_Y hS hCyl hw2 hP D r colCutR -
            cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL + 1 := by rw [hAv, List.length_ofFn]
        omega
      let j := Rendition.cellOfEdge hR (hAp.2.2.2.2 ⟨t - cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL, ht_in⟩).1
      have hjY : inRecY ctx j := hAin _ _ (List.getElem_mem ht_in)
      have hv_j : ov[t]'ht ∈ R.cells[j].verts := by
        have h := (cc_cell_of_path_edge_ports hR hAp ht_in).1
        have hge : A.verts[t - cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL]'(by have := hAp.2.2.1; omega) = ov[t]'ht := by
          simp only [hAv, List.getElem_ofFn]; congr 1; omega
        exact hge ▸ h
      exact Set.disjoint_left.mp (hN.disjoint r r0 hr_ne0) hvC (hshared_cell e he hnotX hnotY _ hv j (Or.inr hjY) hv_j)
  -- Part (d): `E_rem` vertices lie in `I_1 = (T.innerSubgraph arcChoice Γ1).verts`:
  let U : ℕ → Prop := fun u =>
    u ∈ (T.outerSubgraph arcChoice Γ1).verts ∧
    ¬ (∃ j : Fin R.cells.length, (inRecX ctx j ∨ inRecY ctx j) ∧ u ∈ R.cells[j].verts)
  have hCI0_disj_O1 : ∀ u, u ∈ (C r0).verts → u ∉ (T.outerSubgraph arcChoice Γ1).verts := fun u huC huO =>
    Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))).1
      (Or.inr huC) (Or.inl huO)
  have hpart1 := T.inner_outer_partition hR hCyl arcChoice
    (T.fullTrace_isCycle hR (hN.grounded r1) (hN.avoids_center r1)) (hN.separates r1)
  have hstep_U : ∀ (e_S : Fin S.graph.m), cc_isStripEdge S Z Q XQ YQ e_S →
      ∀ x y : ℕ, Joins (S.graph.edge e_S) x y → U x →
        ¬ inRecX ctx (Rendition.cellOfEdge hR e_S.2) ∧
        ¬ inRecY ctx (Rendition.cellOfEdge hR e_S.2) ∧ U y := by
    intro e_S he_S x y hjo hUx
    have hx_end : x = (S.graph.edge e_S).1 ∨ x = (S.graph.edge e_S).2 := by
      rcases hjo with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1.symm; exact Or.inr h2.symm
    have hy_end : y = (S.graph.edge e_S).1 ∨ y = (S.graph.edge e_S).2 := by
      rcases hjo with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2.symm; exact Or.inl h1.symm
    let i := Rendition.cellOfEdge hR e_S.2
    obtain ⟨_, hx_ci⟩ := hend_in e_S he_S x hx_end
    obtain ⟨_, hy_ci⟩ := hend_in e_S he_S y hy_end
    have hnotX : ¬ inRecX ctx i := fun hX => hUx.2 ⟨i, Or.inl hX, hx_ci⟩
    have hnotY : ¬ inRecY ctx i := fun hY => hUx.2 ⟨i, Or.inr hY, hx_ci⟩
    have hx_notC1 : x ∉ (C r1).verts := hnoC e_S he_S hnotX hnotY x hx_end ⟨0, by decide⟩
    have hi_out : T.onOuterSide Γ1 (T.shrunkFace arcChoice i) := by
      rcases T.two_sides_dichotomy (T.fullTrace_isCycle hR (hN.grounded r1) (hN.avoids_center r1))
          (hN.separates r1) (T.shrunkFace arcChoice i) with hd | ho
      · exfalso
        have hx_I1 : x ∈ (T.innerSubgraph arcChoice Γ1).verts := Or.inl (Or.inr ⟨i, hd, hx_ci⟩)
        have hx_tn : x ∈ T.trackNodes Γ1 := by rw [← hpart1.2.2.1]; exact ⟨hx_I1, hUx.1⟩
        exact hx_notC1 (T.trackNodes_fullTrace_subset hR (hN.grounded r1) (hN.avoids_center r1) hx_tn)
      · exact ho
    have hy_O1 : y ∈ (T.outerSubgraph arcChoice Γ1).verts := Or.inl (Or.inr ⟨i, hi_out, hy_ci⟩)
    have hy_notRec : ¬ (∃ j : Fin R.cells.length, (inRecX ctx j ∨ inRecY ctx j) ∧ y ∈ R.cells[j].verts) := by
      rintro ⟨j, hj, hy_cj⟩
      exact hCI0_disj_O1 y (hshared_cell e_S he_S hnotX hnotY y hy_end j hj hy_cj) hy_O1
    exact ⟨hnotX, hnotY, hy_O1, hy_notRec⟩
  have hbase_no_U : ∀ (e_S : Fin S.graph.m), cc_isStripEdge S Z Q XQ YQ e_S →
      ¬ inRecX ctx (Rendition.cellOfEdge hR e_S.2) → ¬ inRecY ctx (Rendition.cellOfEdge hR e_S.2) →
      ∀ a, (a = (S.graph.edge e_S).1 ∨ a = (S.graph.edge e_S).2) →
        a ∈ (stripBaseH' Q XQ YQ).verts → ¬ U a := by
    intro e_S he_S hnotX hnotY a ha haH' hUa
    rcases haH' with ⟨q, hq, haq⟩ | haX | haY
    · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hq
      let col : Fin w := ⟨sk + 20 + t, by omega⟩
      have hqv : (Q.paths[t]'ht).verts = (D.pO col).verts := (hQ_props ⟨t, ht⟩).1
      rw [hqv] at haq
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp haq
      have hCL_col : colCutL < col := Fin.mk_lt_mk.mpr (by omega)
      have hcol_CR : col < colCutR := Fin.mk_lt_mk.mpr (by omega)
      have hidx_cases : idx ≤ D.xHi col r1 ∨ D.yLo col r1 ≤ idx := by
        by_contra hmid; push Not at hmid
        exact D.hxy_not_outer col r1 idx hidx hmid (Or.inl hUa.1)
      have hro := D.hxy_ring_ord col (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))
      rcases hidx_cases with hle | hge
      · obtain ⟨hPXp, hPXpos, _, _, hPX_in⟩ := cc_col_prefix_inRecX hS hCyl (by omega) hw2 hP ctx col hCL_col hcol_CR
        have hkX_lo := (cc_firstNodeIdx_X_spec hS hCyl hw2 hP D col).1
        have hkX_lt := (cc_firstNodeIdx_X_spec hS hCyl hw2 hP D col).2.2.1.1
        let PX := pathSlice (D.pO col) 0 (cc_firstNodeIdx_X hS hCyl hw2 hP D col) (Nat.zero_le _) hkX_lt
        have hPX_len : PX.verts.length = cc_firstNodeIdx_X hS hCyl hw2 hP D col + 1 := by
          dsimp only [PX]; rw [pathSlice_length]; omega
        have hPX_elen : PX.edges.length = cc_firstNodeIdx_X hS hCyl hw2 hP D col := by
          have h1 : PX.edges.length + 1 = PX.verts.length := hPXp.2.2.1; omega
        have hidx_lt_e : idx < PX.edges.length := by
          change D.xLo col r0 ≤ cc_firstNodeIdx_X hS hCyl hw2 hP D col at hkX_lo; omega
        let j := Rendition.cellOfEdge hR (hPXp.2.2.2.2 ⟨idx, hidx_lt_e⟩).1
        have hmem_j : (D.pO col).verts[idx]'hidx ∈ R.cells[j].verts := by
          have h := (cc_cell_of_path_edge_ports hR hPXp hidx_lt_e).1
          have hg : PX.verts[idx]'(by omega) = (D.pO col).verts[idx]'hidx := by
            dsimp only [PX]; rw [pathSlice_getElem]; simp only [Nat.zero_add]
          exact hg ▸ h
        exact hUa.2 ⟨j, Or.inl (hPX_in _ _ (List.getElem_mem hidx_lt_e)), hmem_j⟩
      · obtain ⟨hPYp, hPYpos, _, _, hPY_in⟩ := cc_col_suffix_inRecY hS hCyl (by omega) hw2 hP ctx col hCL_col hcol_CR
        have hkY_hi := (cc_lastNodeIdx_Y_spec hS hCyl hw2 hP D col).2.1
        have hkY_lt := (cc_lastNodeIdx_Y_spec hS hCyl hw2 hP D col).2.2.1.1
        let PY := (pathSlice (D.pO col) (cc_lastNodeIdx_Y hS hCyl hw2 hP D col) ((D.pO col).verts.length - 1)
          (Nat.le_sub_one_of_lt hkY_lt) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hkY_lt) Nat.zero_lt_one)).reverse
        have hPY_vlen : PY.verts.length = (D.pO col).verts.length - cc_lastNodeIdx_Y hS hCyl hw2 hP D col := by
          simp only [PY, Path.reverse, List.length_reverse, pathSlice_length]; omega
        have hPY_elen : PY.edges.length = (D.pO col).verts.length - 1 - cc_lastNodeIdx_Y hS hCyl hw2 hP D col := by
          have h1 : PY.edges.length + 1 = PY.verts.length := hPYp.2.2.1; omega
        have hq_lt : (D.pO col).verts.length - 1 - idx < PY.edges.length := by
          change cc_lastNodeIdx_Y hS hCyl hw2 hP D col ≤ D.yHi col r0 at hkY_hi; omega
        let j := Rendition.cellOfEdge hR (hPYp.2.2.2.2 ⟨(D.pO col).verts.length - 1 - idx, hq_lt⟩).1
        have hmem_j : (D.pO col).verts[idx]'hidx ∈ R.cells[j].verts := by
          have h := (cc_cell_of_path_edge_ports hR hPYp hq_lt).1
          have hg : PY.verts[(D.pO col).verts.length - 1 - idx]'(by omega) = (D.pO col).verts[idx]'hidx := by
            simp only [PY, Path.reverse]; rw [List.getElem_reverse, pathSlice_getElem]
            congr 1; rw [pathSlice_length]; omega
          exact hg ▸ h
        exact hUa.2 ⟨j, Or.inr (hPY_in _ _ (List.getElem_mem hq_lt)), hmem_j⟩
    · -- `a ∈ XQ`: then `a ∈ X_cut`, so `a ∈ bdryX`, so `a ∈ inG0X ⊆ C 0`, contradicting `hCI0_disj_O1`!
      have ha_Xcut : a ∈ D.subBankX colCutL colCutR := by
        have hsmX := D.xs_idxOf_strictMono hS hP
        have h1 : X.idxOf (D.xs colCutL) < X.idxOf (D.xs ⟨sk + 20, by omega⟩) :=
          hsmX (Fin.mk_lt_mk.mpr (by show sk + 16 < sk + 20; omega))
        have h12 : X.idxOf (D.xs ⟨sk + 20, by omega⟩) ≤ X.idxOf (D.xs ⟨sk + 20 + w' - 1, by omega⟩) :=
          hsmX.monotone (Fin.mk_le_mk.mpr (by omega))
        have h2 : X.idxOf (D.xs ⟨sk + 20 + w' - 1, by omega⟩) < X.idxOf (D.xs colCutR) :=
          hsmX (Fin.mk_lt_mk.mpr (by show sk + 20 + w' - 1 < sk + 20 + w' + 2; omega))
        have h3 : X.idxOf (D.xs colCutR) < X.length := List.idxOf_lt_length_iff.mpr (D.xs_mem_X colCutR)
        dsimp only [XQ, CrosscapOrthTransData.subBankX, subSlice] at haX
        dsimp only [CrosscapOrthTransData.subBankX, subSlice]
        obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp haX
        simp only [List.length_take, List.length_drop] at hk
        rw [List.getElem_take, List.getElem_drop] at hgk
        rw [List.mem_iff_getElem]
        refine ⟨X.idxOf (D.xs ⟨sk + 20, by omega⟩) - X.idxOf (D.xs colCutL) + k,
          by simp only [List.length_take, List.length_drop]; omega, ?_⟩
        rw [List.getElem_take, List.getElem_drop]
        simpa only [show X.idxOf (D.xs colCutL) + (X.idxOf (D.xs ⟨sk + 20, by omega⟩) - X.idxOf (D.xs colCutL) + k) =
          X.idxOf (D.xs ⟨sk + 20, by omega⟩) + k by omega] using hgk
      have ha_onΓX : ∃ z : Fin ctx.rim.M_rim.F, ctx.rim.M_rim.OnCycle ctx.Γ_RecX z ∧ ctx.rim.M_rim.lab z = some a := by
        have hm : some a ∈ ctx.Γ_RecX.map ctx.rim.M_rim.lab := by
          rw [ctx.hΓX_labs, List.mem_map]; refine ⟨a, ?_, rfl⟩
          rw [← ctx.hX_cut] at ha_Xcut
          simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at ha_Xcut ⊢
          rcases ha_Xcut with (h | h) | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
          · exact Or.inr h
          · exact Or.inl (Or.inr h)
        obtain ⟨z, hz, hl⟩ := List.mem_map.mp hm
        exact ⟨z, ⟨z, hz, ctx.rim.M_rim.toMap.sameEdge_refl z⟩, hl⟩
      obtain ⟨z, hzon, hzlab⟩ := ha_onΓX
      have hin := hportX e_S he_S hnotX a ha ⟨z, Or.inr hzon, hzlab⟩
      obtain ⟨t, ht, _, _, rfl, _⟩ := (ctx.hG0X_iff a).mp (by simp [hin])
      exact hCI0_disj_O1 _ ((D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht))) hUa.1
    · -- `a ∈ YQ`: symmetric!
      have ha_Ycut : a ∈ (D.subBankY colCutL colCutR).reverse := by
        rw [List.mem_reverse]
        have hsmY := D.ys_idxOf_strictMono hS hP
        have h1 : Y.idxOf (D.ys colCutL) < Y.idxOf (D.ys ⟨sk + 20, by omega⟩) :=
          hsmY (Fin.mk_lt_mk.mpr (by show sk + 16 < sk + 20; omega))
        have h12 : Y.idxOf (D.ys ⟨sk + 20, by omega⟩) ≤ Y.idxOf (D.ys ⟨sk + 20 + w' - 1, by omega⟩) :=
          hsmY.monotone (Fin.mk_le_mk.mpr (by omega))
        have h2 : Y.idxOf (D.ys ⟨sk + 20 + w' - 1, by omega⟩) < Y.idxOf (D.ys colCutR) :=
          hsmY (Fin.mk_lt_mk.mpr (by show sk + 20 + w' - 1 < sk + 20 + w' + 2; omega))
        have h3 : Y.idxOf (D.ys colCutR) < Y.length := List.idxOf_lt_length_iff.mpr (D.ys_mem_Y colCutR)
        dsimp only [YQ, CrosscapOrthTransData.subBankY, subSlice] at haY
        dsimp only [CrosscapOrthTransData.subBankY, subSlice]
        obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp haY
        simp only [List.length_take, List.length_drop] at hk
        rw [List.getElem_take, List.getElem_drop] at hgk
        rw [List.mem_iff_getElem]
        refine ⟨Y.idxOf (D.ys ⟨sk + 20, by omega⟩) - Y.idxOf (D.ys colCutL) + k,
          by simp only [List.length_take, List.length_drop]; omega, ?_⟩
        rw [List.getElem_take, List.getElem_drop]
        simpa only [show Y.idxOf (D.ys colCutL) + (Y.idxOf (D.ys ⟨sk + 20, by omega⟩) - Y.idxOf (D.ys colCutL) + k) =
          Y.idxOf (D.ys ⟨sk + 20, by omega⟩) + k by omega] using hgk
      have ha_onΓY : ∃ z : Fin ctx.rim.M_rim.F, ctx.rim.M_rim.OnCycle ctx.Γ_RecY z ∧ ctx.rim.M_rim.lab z = some a := by
        have hm : some a ∈ ctx.Γ_RecY.map ctx.rim.M_rim.lab := by
          rw [ctx.hΓY_labs, List.mem_map]; refine ⟨a, ?_, rfl⟩
          rw [← ctx.hY_cut] at ha_Ycut
          simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at ha_Ycut ⊢
          rcases ha_Ycut with (h | h) | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
          · exact Or.inr h
          · exact Or.inl (Or.inr h)
        obtain ⟨z, hz, hl⟩ := List.mem_map.mp hm
        exact ⟨z, ⟨z, hz, ctx.rim.M_rim.toMap.sameEdge_refl z⟩, hl⟩
      obtain ⟨z, hzon, hzlab⟩ := ha_onΓY
      have hin := hportY e_S he_S hnotY a ha ⟨z, Or.inr hzon, hzlab⟩
      obtain ⟨t, ht, _, _, rfl, _⟩ := (ctx.hG0Y_iff a).mp (by simp [hin])
      exact hCI0_disj_O1 _ ((D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht))) hUa.1
  -- Helper: any edge of `SZ.graph` belonging to `stripSubgraph` lifts to `S.graph` with `cc_isStripEdge`:
  have hSZ_to_S : ∀ (j : Fin SZ.graph.m), j.1 ∈ (stripSubgraph SZ Q XQ YQ).edges →
      ∃ e_S : Fin S.graph.m, cc_isStripEdge S Z Q XQ YQ e_S ∧ S.graph.edge e_S = SZ.graph.edge j := by
    intro j hj
    have hm : SZ.graph.edge j ∈ S.graph.edges := by
      have h := List.getElem_mem j.2
      simp only [SZ, deleteVertsSociety, deleteVertsGraph, List.mem_filter] at h
      exact h.1
    obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨k, hk⟩, ⟨j, hj, hgk⟩, hgk⟩
  -- Final assembly for any `e ∈ E_rem`:
  intro e he hnotX hnotY v hv
  refine ⟨hportX e he hnotX v hv, hportY e he hnotY v hv, hnoC e he hnotX hnotY v hv, ?_⟩
  by_contra hnotI1
  obtain ⟨hv_st, _⟩ := hend_in e he v hv
  have hv_lt : v < S.graph.n := by
    obtain ⟨h1, h2⟩ := hS.1 (S.graph.edge e) (List.getElem_mem e.2)
    rcases hv with rfl | rfl <;> assumption
  have hv_O1 : v ∈ (T.outerSubgraph arcChoice Γ1).verts := by
    have hu : v ∈ (T.innerSubgraph arcChoice Γ1).verts ∪ (T.outerSubgraph arcChoice Γ1).verts := by
      rw [hpart1.2.2.2.1]; exact hv_lt
    exact hu.resolve_left hnotI1
  have hUv : U v := ⟨hv_O1, fun ⟨j, hj, hvj⟩ =>
    hCI0_disj_O1 v (hshared_cell e he hnotX hnotY v hv j hj hvj) hv_O1⟩
  rcases hv_st with hvH' | ⟨B, hB, hv_trim⟩
  · exact hbase_no_U e he hnotX hnotY v hv hvH' hUv
  · by_cases hvH' : v ∈ (stripBaseH' Q XQ YQ).verts
    · exact hbase_no_U e he hnotX hnotY v hv hvH' hUv
    · rcases hB.1 with ⟨e_ch, he_ch, _, h1H, h2H, rfl⟩ | ⟨c, hc_n, hc_nH, ⟨j_att, u_att, a_att, hcu, haH, hjo_att⟩, rfl⟩
      · -- `chordBridge`: both endpoints lie in `H.verts`, so `trimBridge` vertices lie in `H'.verts`:
        obtain ⟨hvB, hv_notdiff⟩ := hv_trim
        have hvH : v ∈ (stripBaseH SZ Q).verts := by
          simp only [chordBridge, Set.mem_insert_iff, Set.mem_singleton_iff] at hvB
          rcases hvB with rfl | rfl <;> assumption
        exact hv_notdiff ⟨hvH, hvH'⟩
      · -- `compBridge`: `v ∉ H'.verts` and `v ∈ trimBridge` forces `SameOffComp SZ.graph H c v`:
        let H := stripBaseH SZ Q
        let H' := stripBaseH' Q XQ YQ
        have hcv : SameOffComp SZ.graph H c v := by
          rcases hv_trim.1 with h | ⟨hvH, _⟩
          · exact h
          · exact (hv_trim.2 ⟨hvH, hvH'⟩).elim
        -- Pick an attachment `a0 ∈ H'.verts` of `B = compBridge SZ.graph H c` from `hB.2`!
        obtain ⟨a0, ⟨ha0_B, ha0_H⟩, ha0_H', _⟩ := hB.2
        have ha0_att : ∃ (j0 : Fin SZ.graph.m) (u0 : ℕ), SameOffComp SZ.graph H c u0 ∧ Joins (SZ.graph.edge j0) u0 a0 := by
          rcases ha0_B with hca0 | ⟨_, j0, u0, hcu0, hjo0⟩
          · exfalso
            have hnotH : ∀ x, SameOffComp SZ.graph H c x → x ∉ H.verts := fun x hcx => by
              induction hcx with
              | refl => exact hc_nH
              | tail _ hadj _ => exact hadj.2.2.2.1
            exact hnotH a0 hca0 ha0_H
          · exact ⟨j0, u0, hcu0, hjo0⟩
        obtain ⟨j0, u0, hcu0, hjo0⟩ := ha0_att
        -- `SameOffComp` is symmetric, so `SameOffComp SZ.graph H v u0`:
        have hoff_symm : ∀ a b, OffCompAdj SZ.graph H a b → OffCompAdj SZ.graph H b a := fun a b h =>
          ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.symm⟩
        have hsame_symm : ∀ a b, SameOffComp SZ.graph H a b → SameOffComp SZ.graph H b a := fun a b h => by
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hadj ih => exact Relation.ReflTransGen.head (hoff_symm _ _ hadj) ih
        have hvc : SameOffComp SZ.graph H v c := hsame_symm c v hcv
        have hvu0 : SameOffComp SZ.graph H v u0 := hvc.trans hcu0
        -- Induction along `SameOffComp SZ.graph H v u0` preserves `U`:
        have hUu0 : U u0 := by
          have hpres : ∀ x, SameOffComp SZ.graph H v x → U x := by
            intro x hvx
            induction hvx with
            | refl => exact hUv
            | @tail a b hva hab hUa =>
              obtain ⟨_, e_ab, he_ab_m, hjo_ab⟩ := hab.2.2.2.2
              obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp he_ab_m
              have hgk' : SZ.graph.edge ⟨k, hk⟩ = e_ab := hgk
              have hca : SameOffComp SZ.graph H c a := hcv.trans hva
              have hcb : SameOffComp SZ.graph H c b := hca.tail hab
              have hk_B : k ∈ (compBridge SZ.graph H c).edges := by
                refine ⟨hk, ?_⟩
                rcases hjo_ab with ⟨h1, _⟩ | ⟨_, h2⟩
                · left; rw [hgk', h1]; exact hca
                · right; rw [hgk', h2]; exact hca
              have hk_trim : k ∈ (trimBridge SZ.graph H H' (compBridge SZ.graph H c)).edges := by
                refine ⟨hk_B, hk, ?_, ?_⟩
                · rcases hjo_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rw [hgk', h1]; exact ⟨Or.inl hca, fun h => hab.2.2.1 h.1⟩
                  · rw [hgk', h1]; exact ⟨Or.inl hcb, fun h => hab.2.2.2.1 h.1⟩
                · rcases hjo_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rw [hgk', h2]; exact ⟨Or.inl hcb, fun h => hab.2.2.2.1 h.1⟩
                  · rw [hgk', h2]; exact ⟨Or.inl hca, fun h => hab.2.2.1 h.1⟩
              obtain ⟨e_S, he_S, heq_S⟩ := hSZ_to_S ⟨k, hk⟩ (Or.inr ⟨compBridge SZ.graph H c, hB, hk_trim⟩)
              exact (hstep_U e_S he_S a b (by rw [heq_S, hgk']; exact hjo_ab) hUa).2.2
          exact hpres u0 hvu0
        -- Now cross the attachment edge `j0 : (u0, a0)` into `H'.verts`!
        have hu0_notH : u0 ∉ H.verts := by
          induction hcu0 with
          | refl => exact hc_nH
          | tail _ hadj _ => exact hadj.2.2.2.1
        have hj0_B : j0.1 ∈ (compBridge SZ.graph H c).edges := by
          refine ⟨j0.2, ?_⟩
          rcases hjo0 with ⟨h1, _⟩ | ⟨_, h2⟩
          · left; exact h1.symm ▸ hcu0
          · right; exact h2.symm ▸ hcu0
        have hj0_trim : j0.1 ∈ (trimBridge SZ.graph H H' (compBridge SZ.graph H c)).edges := by
          refine ⟨hj0_B, j0.2, ?_, ?_⟩
          · have hjo0' := hjo0
            rcases hjo0' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact h1.symm ▸ ⟨Or.inl hcu0, fun h => hu0_notH h.1⟩
            · exact h1.symm ▸ ⟨Or.inr ⟨ha0_H, j0, u0, hcu0, hjo0⟩, fun h => h.2 ha0_H'⟩
          · have hjo0' := hjo0
            rcases hjo0' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact h2.symm ▸ ⟨Or.inr ⟨ha0_H, j0, u0, hcu0, hjo0⟩, fun h => h.2 ha0_H'⟩
            · exact h2.symm ▸ ⟨Or.inl hcu0, fun h => hu0_notH h.1⟩
        obtain ⟨e_S, he_S, heq_S⟩ := hSZ_to_S j0 (Or.inr ⟨compBridge SZ.graph H c, hB, hj0_trim⟩)
        obtain ⟨hnX, hnY, hUa0⟩ := hstep_U e_S he_S u0 a0 (heq_S ▸ hjo0) hUu0
        have ha0_end : a0 = (S.graph.edge e_S).1 ∨ a0 = (S.graph.edge e_S).2 := by
          rw [heq_S]; rcases hjo0 with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2.symm; exact Or.inl h1.symm
        exact hbase_no_U e_S he_S hnX hnY a0 ha0_end ha0_H' hUa0

end EremProps

end Wall

end MinorDecomp

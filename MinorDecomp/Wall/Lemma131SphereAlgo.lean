module

public import MinorDecomp.Wall.Lemma131Marks
public import MinorDecomp.Wall.Lemma131SphereMath
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Sphere-Rendition Assembly Procedures for Lemma 13.1

Implements deterministic linear-time Word-RAM extraction of the exterior center cell `c_e`
(`verts` and `edges`) and serialization of the non-vortex cells of `concreteSphereRend`
(Lemma 13.1, Section 13):

- `collectCenterVerts`: scans `0 .. G.n - 1` against `(inZ, omMark, vMark)` (`O(G.n + 1)`),
  matching `concreteSphereCenterCell.verts` verbatim.
- `collectCenterEdges`: scans `0 .. G.m - 1` against `(G.encode, inZ, eOwner)` (`O(G.m + 1)`),
  matching `concreteSphereCenterCell.edges` verbatim.
- `emitSphOrdCells`: iterates `emitCell` over `keptSphIdxs0` using the bucketed CSR edges
  (`O(kSph + totalCellEnc + 1)`), matching `(keptSphIdxs0.map concreteSphereOrdCell).flatMap Cell.encode`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Pure Filter Models and Bridges to `concreteSphereRend` -/

@[expose] public section

/-- Vertices `v < k` with `inZ[v] = 0 ∧ (omMark[v] ≠ 0 ∨ vMark[v] = 0)`. -/
def centerVertsPref (inZ omMark vMark : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).filter fun v =>
    decide (inZ.getD v 0 = 0 ∧ (omMark.getD v 0 ≠ 0 ∨ vMark.getD v 0 = 0))

/-- Edges `e < k` of `G` with `eOwner[e] = 0 ∧ inZ[u] = 0 ∧ inZ[v] = 0`. -/
def centerEdgesPref (G : Graph) (inZ eOwner : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).filter fun e =>
    let uv := G.edges.getD e (0, 0)
    decide (eOwner.getD e 0 = 0 ∧ inZ.getD uv.1 0 = 0 ∧ inZ.getD uv.2 0 = 0)

end

lemma centerVertsPref_length_le (inZ omMark vMark : List ℕ) (k : ℕ) :
    (centerVertsPref inZ omMark vMark k).length ≤ k := by
  simpa [centerVertsPref] using List.length_filter_le _ (List.range k)

lemma centerVertsPref_succ (inZ omMark vMark : List ℕ) (k : ℕ) :
    centerVertsPref inZ omMark vMark (k + 1) =
      if inZ.getD k 0 = 0 ∧ (omMark.getD k 0 ≠ 0 ∨ vMark.getD k 0 = 0) then
        centerVertsPref inZ omMark vMark k ++ [k]
      else centerVertsPref inZ omMark vMark k := by
  by_cases h : inZ.getD k 0 = 0 ∧ (omMark.getD k 0 ≠ 0 ∨ vMark.getD k 0 = 0)
  · rw [ite_eq_left h]
    simp only [centerVertsPref, List.range_succ, List.filter_append, List.filter_cons,
      List.filter_nil, decide_eq_true h, ↓reduceIte]
  · rw [ite_eq_right h]
    simp only [centerVertsPref, List.range_succ, List.filter_append, List.filter_cons,
      List.filter_nil, decide_eq_false h, Bool.false_eq_true, ↓reduceIte, List.append_nil]

lemma centerEdgesPref_length_le (G : Graph) (inZ eOwner : List ℕ) (k : ℕ) :
    (centerEdgesPref G inZ eOwner k).length ≤ k := by
  simpa [centerEdgesPref] using List.length_filter_le _ (List.range k)

lemma centerEdgesPref_succ (G : Graph) (inZ eOwner : List ℕ) (k : ℕ) :
    let uv := G.edges.getD k (0, 0)
    centerEdgesPref G inZ eOwner (k + 1) =
      if eOwner.getD k 0 = 0 ∧ inZ.getD uv.1 0 = 0 ∧ inZ.getD uv.2 0 = 0 then
        centerEdgesPref G inZ eOwner k ++ [k]
      else centerEdgesPref G inZ eOwner k := by
  intro uv
  by_cases h : eOwner.getD k 0 = 0 ∧ inZ.getD uv.1 0 = 0 ∧ inZ.getD uv.2 0 = 0
  · rw [ite_eq_left h]
    simp only [centerEdgesPref, List.range_succ, List.filter_append, List.filter_cons,
      List.filter_nil]
    rw [decide_eq_true h]; simp
  · rw [ite_eq_right h]
    simp only [centerEdgesPref, List.range_succ, List.filter_append, List.filter_cons,
      List.filter_nil]
    rw [decide_eq_false h]; simp

public lemma centerVertsPref_eq_concrete (G : Graph) (Z : Finset ℕ) [DecidablePred (· ∈ Z)]
    (M_sph : NodeMap) (f_e : Fin M_sph.F) (Ω_e : List ℕ) (R0 : Rendition) (compEdgeToG : List ℕ)
    (keptSphIdxs : List (Fin R0.cells.length)) (inZ omMark vMark : List ℕ)
    (hZ : ∀ v < G.n, inZ.getD v 0 = 0 ↔ v ∉ Z)
    (hOm : ∀ v < G.n, omMark.getD v 0 ≠ 0 ↔ v ∈ Ω_e)
    (hV : ∀ v < G.n, vMark.getD v 0 ≠ 0 ↔ M_sph.IsNode v ∨ ∃ i ∈ keptSphIdxs, v ∈ R0.cells[i].verts) :
    centerVertsPref inZ omMark vMark G.n =
      (concreteSphereCenterCell G Z M_sph f_e Ω_e R0 compEdgeToG keptSphIdxs).verts := by
  classical
  unfold centerVertsPref concreteSphereCenterCell
  apply List.filter_congr
  intro v hv
  have hvlt : v < G.n := List.mem_range.mp hv
  simp only [decide_eq_decide]
  rw [hZ v hvlt, hOm v hvlt]
  have hv0 : vMark.getD v 0 = 0 ↔ ¬ (M_sph.IsNode v ∨ ∃ i ∈ keptSphIdxs, v ∈ R0.cells[i].verts) := by
    rw [← hV v hvlt]; simp
  rw [hv0]

public lemma centerEdgesPref_eq_concrete (G : Graph) (hG : G.IsValid)
    (Z : Finset ℕ) [DecidablePred (· ∈ Z)]
    (M_sph : NodeMap) (f_e : Fin M_sph.F) (Ω_e : List ℕ) (R0 : Rendition) (compEdgeToG : List ℕ)
    (keptSphIdxs : List (Fin R0.cells.length)) (inZ eOwner : List ℕ)
    (hZ : ∀ v < G.n, inZ.getD v 0 = 0 ↔ v ∉ Z)
    (hOw : ∀ e < G.m, eOwner.getD e 0 = 0 ↔
      ∀ i ∈ keptSphIdxs, ∀ j ∈ R0.cells[i].edges, compEdgeToG.getD j 0 ≠ e) :
    centerEdgesPref G inZ eOwner G.m =
      (concreteSphereCenterCell G Z M_sph f_e Ω_e R0 compEdgeToG keptSphIdxs).edges := by
  classical
  unfold centerEdgesPref concreteSphereCenterCell
  apply List.filter_congr
  intro e he
  have helt : e < G.m := List.mem_range.mp he
  have hge : G.edges.getD e (0, 0) = G.edge ⟨e, helt⟩ := List.getD_eq_getElem _ _ helt
  have hu_lt : (G.edge ⟨e, helt⟩).1 < G.n := (hG _ (List.getElem_mem helt)).1
  have hv_lt : (G.edge ⟨e, helt⟩).2 < G.n := (hG _ (List.getElem_mem helt)).2
  simp only [decide_eq_decide, hge]
  rw [hOw e helt, hZ _ hu_lt, hZ _ hv_lt]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨helt, hu_lt, h2, hv_lt, h3, h1⟩,
         fun ⟨_, _, h2, _, h3, h1⟩ => ⟨h1, h2, h3⟩⟩

public lemma bucketList_eq_sphereOrdCell_edges (G : Graph) (R0 : Rendition) (compEdgeToG : List ℕ)
    {F : ℕ} (cellFace₁ : Fin R0.cells.length → Fin F) (keptSphIdxs : List (Fin R0.cells.length))
    (eOwner : List ℕ)
    (hOw : ∀ t (ht : t < keptSphIdxs.length), ∀ e < G.m,
      eOwner.getD e 0 = t + 1 ↔ ∃ j ∈ R0.cells[keptSphIdxs[t]'ht].edges, compEdgeToG.getD j 0 = e) :
    ∀ t (ht : t < keptSphIdxs.length),
      bucketList eOwner G.m t =
        (concreteSphereOrdCell G R0 compEdgeToG cellFace₁ (keptSphIdxs[t]'ht)).edges := by
  classical
  intro t ht
  unfold bucketList concreteSphereOrdCell
  apply List.filter_congr
  intro e he
  have helt : e < G.m := List.mem_range.mp he
  simp only [decide_eq_decide]
  exact hOw t ht e helt

/-! ## 2. `collectCenterVerts`: Extract `c_e.verts` in `O(G.n + 1)` -/

@[expose] public section

wram_def collectCenterVerts (nG, inZ, omMark, vMark, outVerts) {
  cnt := 0
  for v in 0 .. nG {
    z := mem[inZ + v]
    if z == 0 {
      om := mem[omMark + v]
      vm := mem[vMark + v]
      if om == 0 {
        if vm == 0 {
          mem[outVerts + cnt] := v
          cnt := cnt + 1
        }
      } else {
        mem[outVerts + cnt] := v
        cnt := cnt + 1
      }
    }
  }
  return cnt
}

def collectCenterVertsSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (inZ, omMark, vMark) args =>
    let nG := inZ.length
    ⨆ (pZ : ℕ) (pOm : ℕ) (pV : ℕ) (pOut : ℕ),
      ⌜args = [nG, pZ, pOm, pV, pOut] ∧
        omMark.length = nG ∧ vMark.length = nG ∧
        pZ + nG < 2 ^ w ∧ pOm + nG < 2 ^ w ∧ pV + nG < 2 ^ w ∧ pOut + nG < 2 ^ w⌝ *
      Assn.list pZ inZ * Assn.list pOm omMark * Assn.list pV vMark * Assn.free pOut nG
  post := fun (inZ, omMark, vMark) args ret =>
    let nG := inZ.length
    let vs := centerVertsPref inZ omMark vMark nG
    ⨆ (pZ : ℕ) (pOm : ℕ) (pV : ℕ) (pOut : ℕ),
      ⌜args = [nG, pZ, pOm, pV, pOut] ∧ ret = vs.length⌝ *
      Assn.list pZ inZ * Assn.list pOm omMark * Assn.list pV vMark *
      Assn.list pOut vs * Assn.free (pOut + vs.length) (nG - vs.length)

def collectCenterVertsCost (nG : ℕ) : ℕ := 90 * nG + 30

end

public theorem collectCenterVerts_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some collectCenterVerts) :
    Meets w p f ((collectCenterVertsSpec w).withCost fun x _ => collectCenterVertsCost x.1.length) := by
  sep_enter ⟨inZ, omMark, vMark⟩ with homL hvL hpZ hpOm hpV hpOut
  dsimp only [collectCenterVertsCost]
  let nG := inZ.length
  let D := List.replicate nG 0
  have hDlen : D.length = nG := List.length_replicate
  have hinit : Assn.free pOut nG =
      Assn.list pOut (centerVertsPref inZ omMark vMark 0 ++ D.drop (centerVertsPref inZ omMark vMark 0).length) := by
    simp [Assn.free, centerVertsPref, D]
  sep_apply hinit
  sep_step -- cnt := 0
  sep_for (fun v (st : ℕ × ℕ × ℕ) =>
    ⟨[nG, pZ, pOm, pV, pOut, (centerVertsPref inZ omMark vMark v).length, v, st.1, st.2.1, st.2.2],
     v ≤ nG,
     75 * (nG - v) + 12,
     [Assn.list pZ inZ, Assn.list pOm omMark, Assn.list pV vMark,
      Assn.list pOut (centerVertsPref inZ omMark vMark v ++ D.drop (centerVertsPref inZ omMark vMark v).length)]⟩) with st
  · have hv : v < nG := by wr_omega
    have hle := centerVertsPref_length_le inZ omMark vMark v
    have hcur_l : (centerVertsPref inZ omMark vMark v ++ D.drop (centerVertsPref inZ omMark vMark v).length).length = nG := by
      simp [hDlen]; wr_omega
    have hz_g : inZ[v]'hv = inZ.getD v 0 := (List.getD_eq_getElem _ _ hv).symm
    have hom_g : omMark[v]'(by wr_omega) = omMark.getD v 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hvm_g : vMark[v]'(by wr_omega) = vMark.getD v 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step; rw [hz_g]
    sep_step -- if z == 0
    · have hz0 : inZ.getD v 0 = 0 := hcond; clear hcond
      sep_step; rw [hom_g]
      sep_step; rw [hvm_g]
      sep_step -- if om == 0
      · have hom0 : omMark.getD v 0 = 0 := hcond; clear hcond
        sep_step -- if vm == 0
        · have hvm0 : vMark.getD v 0 = 0 := hcond; clear hcond
          have hsucc : centerVertsPref inZ omMark vMark (v + 1) = centerVertsPref inZ omMark vMark v ++ [v] := by
            rw [centerVertsPref_succ, ite_eq_left ⟨hz0, Or.inr hvm0⟩]
          have hset : (centerVertsPref inZ omMark vMark v ++ D.drop (centerVertsPref inZ omMark vMark v).length).set
              (centerVertsPref inZ omMark vMark v).length v =
              centerVertsPref inZ omMark vMark (v + 1) ++ D.drop (centerVertsPref inZ omMark vMark (v + 1)).length := by
            have h1 := list_set_pref_at_emit (D := D) (pref := centerVertsPref inZ omMark vMark v)
              (i := (centerVertsPref inZ omMark vMark v).length) (v := v) rfl (by rw [hDlen]; wr_omega)
            rw [h1, hsucc]; simp
          have hlen1 : (centerVertsPref inZ omMark vMark (v + 1)).length = (centerVertsPref inZ omMark vMark v).length + 1 := by
            rw [hsucc]; simp
          sep_step; rw [hset]
          sep_step
        · have hvm0 : vMark.getD v 0 ≠ 0 := hcond; clear hcond
          have hsucc : centerVertsPref inZ omMark vMark (v + 1) = centerVertsPref inZ omMark vMark v := by
            rw [centerVertsPref_succ, ite_eq_right (by intro ⟨_, h⟩; rcases h with h | h <;> contradiction)]
          rw [hsucc]; sep_step
      · have hom0 : omMark.getD v 0 ≠ 0 := hcond; clear hcond
        have hsucc : centerVertsPref inZ omMark vMark (v + 1) = centerVertsPref inZ omMark vMark v ++ [v] := by
          rw [centerVertsPref_succ, ite_eq_left ⟨hz0, Or.inl hom0⟩]
        have hset : (centerVertsPref inZ omMark vMark v ++ D.drop (centerVertsPref inZ omMark vMark v).length).set
            (centerVertsPref inZ omMark vMark v).length v =
            centerVertsPref inZ omMark vMark (v + 1) ++ D.drop (centerVertsPref inZ omMark vMark (v + 1)).length := by
          have h1 := list_set_pref_at_emit (D := D) (pref := centerVertsPref inZ omMark vMark v)
            (i := (centerVertsPref inZ omMark vMark v).length) (v := v) rfl (by rw [hDlen]; wr_omega)
          rw [h1, hsucc]; simp
        have hlen1 : (centerVertsPref inZ omMark vMark (v + 1)).length = (centerVertsPref inZ omMark vMark v).length + 1 := by
          rw [hsucc]; simp
        sep_step; rw [hset]
        sep_step
    · have hz0 : inZ.getD v 0 ≠ 0 := hcond; clear hcond
      have hsucc : centerVertsPref inZ omMark vMark (v + 1) = centerVertsPref inZ omMark vMark v := by
        rw [centerVertsPref_succ, ite_eq_right (by intro ⟨h, _⟩; exact hz0 h)]
      rw [hsucc]; sep_step
  · have hle := centerVertsPref_length_le inZ omMark vMark nG
    have hsp : Assn.list pOut (centerVertsPref inZ omMark vMark nG ++
        D.drop (centerVertsPref inZ omMark vMark nG).length) =
        Assn.list pOut (centerVertsPref inZ omMark vMark nG) *
        Assn.free (pOut + (centerVertsPref inZ omMark vMark nG).length)
          (nG - (centerVertsPref inZ omMark vMark nG).length) := by
      rw [Assn.list_append, List.drop_replicate]; rfl
    sep_apply hsp
    sep_step

/-! ## 3. `collectCenterEdges`: Extract `c_e.edges` in `O(G.m + 1)` -/

@[expose] public section

wram_def collectCenterEdges (gEnc, mG, inZ, eOwner, outEdges) {
  cnt := 0
  for e in 0 .. mG {
    ow := mem[eOwner + e]
    if ow == 0 {
      e2 := e + e
      u := mem[gEnc + 2 + e2]
      v := mem[gEnc + 3 + e2]
      zu := mem[inZ + u]
      zv := mem[inZ + v]
      bad := zu + zv
      if bad == 0 {
        mem[outEdges + cnt] := e
        cnt := cnt + 1
      }
    }
  }
  return cnt
}

def collectCenterEdgesSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ) where
  pre := fun (G, inZ, eOwner) args =>
    ⨆ (pG : ℕ) (pZ : ℕ) (pOw : ℕ) (pOut : ℕ),
      ⌜args = [pG, G.m, pZ, pOw, pOut] ∧
        G.IsValid ∧ inZ.length = G.n ∧ eOwner.length = G.m ∧
        (∀ v < G.n, inZ.getD v 0 ≤ 1) ∧
        pG + G.encode.length < 2 ^ w ∧ pZ + G.n < 2 ^ w ∧ pOw + G.m < 2 ^ w ∧ pOut + G.m < 2 ^ w⌝ *
      Assn.list pG G.encode * Assn.list pZ inZ * Assn.list pOw eOwner * Assn.free pOut G.m
  post := fun (G, inZ, eOwner) args ret =>
    let es := centerEdgesPref G inZ eOwner G.m
    ⨆ (pG : ℕ) (pZ : ℕ) (pOw : ℕ) (pOut : ℕ),
      ⌜args = [pG, G.m, pZ, pOw, pOut] ∧ ret = es.length⌝ *
      Assn.list pG G.encode * Assn.list pZ inZ * Assn.list pOw eOwner *
      Assn.list pOut es * Assn.free (pOut + es.length) (G.m - es.length)

def collectCenterEdgesCost (mG : ℕ) : ℕ := 125 * mG + 30

end

public theorem collectCenterEdges_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some collectCenterEdges) :
    Meets w p f ((collectCenterEdgesSpec w).withCost fun x _ => collectCenterEdgesCost x.1.m) := by
  sep_enter ⟨G, inZ, eOwner⟩ with hG hzL howL hzLe hpG hpZ hpOw hpOut
  dsimp only [collectCenterEdgesCost]
  let D := List.replicate G.m 0
  have hDlen : D.length = G.m := List.length_replicate
  have hinit : Assn.free pOut G.m =
      Assn.list pOut (centerEdgesPref G inZ eOwner 0 ++ D.drop (centerEdgesPref G inZ eOwner 0).length) := by
    simp [Assn.free, centerEdgesPref, D]
  sep_apply hinit
  sep_step -- cnt := 0
  sep_for (fun e (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pG, G.m, pZ, pOw, pOut, (centerEdgesPref G inZ eOwner e).length, e,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
     e ≤ G.m,
     110 * (G.m - e) + 12,
     [Assn.list pG G.encode, Assn.list pZ inZ, Assn.list pOw eOwner,
      Assn.list pOut (centerEdgesPref G inZ eOwner e ++ D.drop (centerEdgesPref G inZ eOwner e).length)]⟩) with st
  · have he : e < G.m := by wr_omega
    have hle := centerEdgesPref_length_le G inZ eOwner e
    have hcur_l : (centerEdgesPref G inZ eOwner e ++ D.drop (centerEdgesPref G inZ eOwner e).length).length = G.m := by
      simp [hDlen]; wr_omega
    have how_g : eOwner[e]'(by wr_omega) = eOwner.getD e 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    obtain ⟨hgL, _, hgu, hgv⟩ := graph_encode_edges_getElem G e he
    have hge : G.edges.getD e (0, 0) = G.edges[e]'he := List.getD_eq_getElem _ _ he
    have hu_lt : (G.edges[e]'he).1 < G.n := (hG _ (List.getElem_mem he)).1
    have hv_lt : (G.edges[e]'he).2 < G.n := (hG _ (List.getElem_mem he)).2
    have hzu_g : inZ[(G.edges[e]'he).1]'(by wr_omega) = inZ.getD (G.edges[e]'he).1 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hzv_g : inZ[(G.edges[e]'he).2]'(by wr_omega) = inZ.getD (G.edges[e]'he).2 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hzu_le : inZ.getD (G.edges[e]'he).1 0 ≤ 1 := hzLe _ hu_lt
    have hzv_le : inZ.getD (G.edges[e]'he).2 0 ≤ 1 := hzLe _ hv_lt
    have heu_idx : G.encode[e + e + 2]'(by rw [hgL]; wr_omega) = (G.edges[e]'he).1 := by
      convert hgu using 2; wr_omega
    have hev_idx : G.encode[e + e + 3]'(by rw [hgL]; wr_omega) = (G.edges[e]'he).2 := by
      convert hgv using 2; wr_omega
    sep_step; (try subst ow); rw [how_g]
    sep_step -- if ow == 0
    · have how0 : eOwner.getD e 0 = 0 := hcond; clear hcond
      sep_step; try subst e2
      sep_step; (try subst u); rw [heu_idx]
      sep_step; (try subst v); rw [hev_idx]
      sep_step; (try subst zu); rw [hzu_g]
      sep_step; (try subst zv); rw [hzv_g]
      sep_step; try subst bad
      sep_step -- if bad == 0
      · have hbad0 : inZ.getD (G.edges[e]'he).1 0 = 0 ∧ inZ.getD (G.edges[e]'he).2 0 = 0 := by wr_omega
        have hsucc : centerEdgesPref G inZ eOwner (e + 1) = centerEdgesPref G inZ eOwner e ++ [e] := by
          have := centerEdgesPref_succ G inZ eOwner e; dsimp only at this
          rw [this, hge, ite_eq_left ⟨how0, hbad0.1, hbad0.2⟩]
        have hset : (centerEdgesPref G inZ eOwner e ++ D.drop (centerEdgesPref G inZ eOwner e).length).set
            (centerEdgesPref G inZ eOwner e).length e =
            centerEdgesPref G inZ eOwner (e + 1) ++ D.drop (centerEdgesPref G inZ eOwner (e + 1)).length := by
          have h1 := list_set_pref_at_emit (D := D) (pref := centerEdgesPref G inZ eOwner e)
            (i := (centerEdgesPref G inZ eOwner e).length) (v := e) rfl (by rw [hDlen]; wr_omega)
          rw [h1, hsucc]; simp
        have hlen1 : (centerEdgesPref G inZ eOwner (e + 1)).length = (centerEdgesPref G inZ eOwner e).length + 1 := by
          rw [hsucc]; simp
        sep_step; rw [hset]
        sep_step
      · have hsucc : centerEdgesPref G inZ eOwner (e + 1) = centerEdgesPref G inZ eOwner e := by
          have := centerEdgesPref_succ G inZ eOwner e; dsimp only at this
          rw [this, hge, ite_eq_right (by intro ⟨_, h1, h2⟩; wr_omega)]
        rw [hsucc]; sep_step
    · have hsucc : centerEdgesPref G inZ eOwner (e + 1) = centerEdgesPref G inZ eOwner e := by
        have := centerEdgesPref_succ G inZ eOwner e; dsimp only at this
        rw [this, ite_eq_right (by intro ⟨h1, _⟩; exact hcond h1)]
      rw [hsucc]; sep_step
  · have hle := centerEdgesPref_length_le G inZ eOwner G.m
    have hsp : Assn.list pOut (centerEdgesPref G inZ eOwner G.m ++
        D.drop (centerEdgesPref G inZ eOwner G.m).length) =
        Assn.list pOut (centerEdgesPref G inZ eOwner G.m) *
        Assn.free (pOut + (centerEdgesPref G inZ eOwner G.m).length)
          (G.m - (centerEdgesPref G inZ eOwner G.m).length) := by
      rw [Assn.list_append, List.drop_replicate]; rfl
    sep_apply hsp
    sep_step

/-! ## 4. `emitSphOrdCells`: Emit All Kept Ordinary Sphere Cells -/

@[expose] public section

/-- Emit `Cell.encode` for each ordinary sphere cell `t = 0 .. k - 1` (`i = idxs[t]`), using
ports/verts from CSR `(cPOff, cPData)` / `(cVOff, cVData)`, edges from bucketed CSR `(bOff, bData)`,
and face `cellFace[i]`. Returns the updated output cursor. -/
wram_def emitSphOrdCells (emitCellP : ℕ)
    (idxs, k, cPOff, cPData, cVOff, cVData, bOff, bData, cellFace, out, pos) {
  for t in 0 .. k {
    i := mem[idxs + t]
    p0 := mem[cPOff + i]; p1 := mem[cPOff + i + 1]; pLen := p1 - p0
    v0 := mem[cVOff + i]; v1 := mem[cVOff + i + 1]; vLen := v1 - v0
    e0 := mem[bOff + t]; e1 := mem[bOff + t + 1]; eLen := e1 - e0
    fc := mem[cellFace + i]
    pos := emitCellP(cPData, p0, pLen, cVData, v0, vLen, bData, e0, eLen, fc, out, pos)
    tmp := 0
  }
  return pos
}

structure EmitSphOrdInput where
  idxs : List ℕ
  nC : ℕ
  fP : ℕ → List ℕ
  fV : ℕ → List ℕ
  fE : ℕ → List ℕ
  cellFace : List ℕ
  pref : List ℕ
  rem : ℕ

def EmitSphOrdInput.mkCell (s : EmitSphOrdInput) (t : ℕ) : Cell where
  ports := s.fP (s.idxs.getD t 0)
  verts := s.fV (s.idxs.getD t 0)
  edges := s.fE t
  face := s.cellFace.getD (s.idxs.getD t 0) 0

def EmitSphOrdInput.encoded (s : EmitSphOrdInput) (k : ℕ) : List ℕ :=
  ((List.range k).map s.mkCell).flatMap Cell.encode

def emitSphOrdCellsSpec (w : ℕ) : Spec EmitSphOrdInput where
  pre := fun s args =>
    let k := s.idxs.length
    ⨆ (pIdxs : ℕ) (pPO : ℕ) (pPD : ℕ) (pVO : ℕ) (pVD : ℕ) (pBO : ℕ) (pBD : ℕ)
      (pCF : ℕ) (pOut : ℕ),
      ⌜args = [pIdxs, k, pPO, pPD, pVO, pVD, pBO, pBD, pCF, pOut, s.pref.length] ∧
        s.cellFace.length = s.nC ∧
        (∀ i ∈ s.idxs, i < s.nC) ∧
        (s.encoded k).length ≤ s.rem ∧
        pIdxs + k < 2 ^ w ∧ pPO + s.nC + 1 < 2 ^ w ∧ pPD + start s.fP s.nC < 2 ^ w ∧
        pVO + s.nC + 1 < 2 ^ w ∧ pVD + start s.fV s.nC < 2 ^ w ∧
        pBO + k + 1 < 2 ^ w ∧ pBD + start s.fE k < 2 ^ w ∧
        pCF + s.nC < 2 ^ w ∧ pOut + s.pref.length + s.rem < 2 ^ w⌝ *
      Assn.list pIdxs s.idxs *
      Assn.adj pPO pPD s.nC s.fP * Assn.adj pVO pVD s.nC s.fV * Assn.adj pBO pBD k s.fE *
      Assn.list pCF s.cellFace * Assn.list pOut s.pref * Assn.free (pOut + s.pref.length) s.rem
  post := fun s args ret =>
    let k := s.idxs.length
    let enc := s.encoded k
    ⨆ (pIdxs : ℕ) (pPO : ℕ) (pPD : ℕ) (pVO : ℕ) (pVD : ℕ) (pBO : ℕ) (pBD : ℕ)
      (pCF : ℕ) (pOut : ℕ),
      ⌜args = [pIdxs, k, pPO, pPD, pVO, pVD, pBO, pBD, pCF, pOut, s.pref.length] ∧
        ret = s.pref.length + enc.length⌝ *
      Assn.list pIdxs s.idxs *
      Assn.adj pPO pPD s.nC s.fP * Assn.adj pVO pVD s.nC s.fV * Assn.adj pBO pBD k s.fE *
      Assn.list pCF s.cellFace *
      Assn.list pOut (s.pref ++ enc) * Assn.free (pOut + (s.pref.length + enc.length)) (s.rem - enc.length)

def emitSphOrdCellsCost (s : EmitSphOrdInput) : ℕ :=
  65 * (s.encoded s.idxs.length).length + 60 * s.idxs.length + 50

end

private lemma targets_len_sph (g : ℕ → List ℕ) (k : ℕ) : (targets k g).length = start g k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hsp : targets (m + 1) g = targets m g ++ g m := by
      change (List.range (m + 1)).flatMap g = (List.range m).flatMap g ++ g m
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [hsp, List.length_append, ih, start_succ]

private lemma targets_drop_take_eq (n : ℕ) (g : ℕ → List ℕ) {i : ℕ} (hi : i < n) :
    ((targets n g).drop (start g i)).take (g i).length = g i := by
  induction n with
  | zero => wr_omega
  | succ m ih =>
    have hsp : targets (m + 1) g = targets m g ++ g m := by
      change (List.range (m + 1)).flatMap g = (List.range m).flatMap g ++ g m
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hml : (targets m g).length = start g m := targets_len_sph g m
    rw [hsp]
    by_cases him : i < m
    · have hle : start g i + (g i).length ≤ (targets m g).length := by
        rw [hml, ← start_succ]; exact start_mono g (by wr_omega)
      rw [List.drop_append_of_le_length (by wr_omega), List.take_append_of_le_length (by simp; wr_omega)]
      exact ih him
    · have heq : i = m := by wr_omega
      subst heq
      rw [List.drop_append_of_le_length (by wr_omega), List.drop_of_length_le (by rw [hml]),
          List.nil_append, List.take_length]

public theorem emitSphOrdCells_meets {w : ℕ} {p : Program} {f emitCellP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (emitSphOrdCells emitCellP))
    (hEC : Meets w p emitCellP ((emitCellSpec w).withCost fun s _ => emitCellCost s.pLen s.vLen s.eLen)) :
    Meets w p f ((emitSphOrdCellsSpec w).withCost fun s _ => emitSphOrdCellsCost s) := by
  sep_enter s with hcfL hidxLt hrem hpIdxs hpPO hpPD hpVO hpVD hpBO hpBD hpCF hpOut
  rcases s with ⟨idxs, nC, fP, fV, fE, cellFace, pref, rem⟩
  let S : EmitSphOrdInput := ⟨idxs, nC, fP, fV, fE, cellFace, pref, rem⟩
  dsimp only [emitSphOrdCellsCost] at *
  have hadjP : Assn.adj pPO pPD nC fP = Assn.list pPO (offsets nC fP) * Assn.list pPD (targets nC fP) := rfl
  have hadjV : Assn.adj pVO pVD nC fV = Assn.list pVO (offsets nC fV) * Assn.list pVD (targets nC fV) := rfl
  have hadjE : Assn.adj pBO pBD idxs.length fE = Assn.list pBO (offsets idxs.length fE) * Assn.list pBD (targets idxs.length fE) := rfl
  sep_apply hadjP; sep_apply hadjV; sep_apply hadjE
  have hPO_l : (offsets nC fP).length = nC + 1 := by simp [offsets]
  have hVO_l : (offsets nC fV).length = nC + 1 := by simp [offsets]
  have hBO_l : (offsets idxs.length fE).length = idxs.length + 1 := by simp [offsets]
  have hPD_l : (targets nC fP).length = start fP nC := targets_len_sph fP nC
  have hVD_l : (targets nC fV).length = start fV nC := targets_len_sph fV nC
  have hBD_l : (targets idxs.length fE).length = start fE idxs.length := targets_len_sph fE idxs.length
  let totLen := (S.encoded idxs.length).length
  have henc_step : ∀ t, S.encoded (t + 1) = S.encoded t ++ (S.mkCell t).encode := fun t => by
    simp [EmitSphOrdInput.encoded, List.range_succ, List.flatMap_append]
  have henc_le : ∀ t ≤ idxs.length, (S.encoded t).length ≤ totLen := fun t ht => by
    have hsp : List.range idxs.length = List.range t ++ (List.range idxs.length).drop t := by
      have htk : (List.range idxs.length).take t = List.range t := by
        apply List.ext_getElem; · simp; wr_omega
        · intro _ _ _; simp
      rw [← htk, List.take_append_drop]
    have : totLen = (S.encoded t).length + (((List.range idxs.length).drop t).map S.mkCell |>.flatMap Cell.encode).length := by
      dsimp only [totLen, EmitSphOrdInput.encoded]
      conv_lhs => rw [hsp]; simp only [List.map_append, List.flatMap_append, List.length_append]
    wr_omega
  have hinit0 : Assn.list pOut pref * Assn.free (pOut + pref.length) rem =
      Assn.list pOut (pref ++ S.encoded 0) * Assn.free (pOut + (pref.length + (S.encoded 0).length)) (rem - (S.encoded 0).length) := by
    simp [EmitSphOrdInput.encoded]
  sep_apply hinit0
  sep_for (fun t (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pIdxs, idxs.length, pPO, pPD, pVO, pVD, pBO, pBD, pCF, pOut, pref.length + (S.encoded t).length, t,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
      st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2, 0],
     t ≤ idxs.length,
     65 * (totLen - (S.encoded t).length) + 50 * (idxs.length - t) + 15,
     [Assn.list pIdxs idxs,
      Assn.list pPO (offsets nC fP), Assn.list pPD (targets nC fP),
      Assn.list pVO (offsets nC fV), Assn.list pVD (targets nC fV),
      Assn.list pBO (offsets idxs.length fE), Assn.list pBD (targets idxs.length fE),
      Assn.list pCF cellFace,
      Assn.list pOut (pref ++ S.encoded t),
      Assn.free (pOut + (pref.length + (S.encoded t).length)) (rem - (S.encoded t).length)]⟩) with st
  · have ht : t < idxs.length := by wr_omega
    let i0 := idxs[t]'ht
    have hi0 : i0 < nC := hidxLt i0 (List.getElem_mem ht)
    have hi0_g : idxs.getD t 0 = i0 := List.getD_eq_getElem _ _ ht
    have hP0 : (offsets nC fP)[i0]'(by rw [hPO_l]; wr_omega) = start fP i0 := by simp [offsets]
    have hP1 : (offsets nC fP)[i0 + 1]'(by rw [hPO_l]; wr_omega) = start fP (i0 + 1) := by simp [offsets]
    have hPL : start fP (i0 + 1) - start fP i0 = (fP i0).length := by rw [start_succ, Nat.add_sub_cancel_left]
    have hV0 : (offsets nC fV)[i0]'(by rw [hVO_l]; wr_omega) = start fV i0 := by simp [offsets]
    have hV1 : (offsets nC fV)[i0 + 1]'(by rw [hVO_l]; wr_omega) = start fV (i0 + 1) := by simp [offsets]
    have hVL : start fV (i0 + 1) - start fV i0 = (fV i0).length := by rw [start_succ, Nat.add_sub_cancel_left]
    have hE0 : (offsets idxs.length fE)[t]'(by rw [hBO_l]; wr_omega) = start fE t := by simp [offsets]
    have hE1 : (offsets idxs.length fE)[t + 1]'(by rw [hBO_l]; wr_omega) = start fE (t + 1) := by simp [offsets]
    have hEL : start fE (t + 1) - start fE t = (fE t).length := by rw [start_succ, Nat.add_sub_cancel_left]
    have hfc_g : cellFace[i0]'(by wr_omega) = cellFace.getD i0 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hclen : (S.mkCell t).encode.length = (fP i0).length + (fV i0).length + (fE t).length + 4 := by
      simp only [EmitSphOrdInput.mkCell, S, cell_encode_length]; rw [hi0_g]
    have henc1 : (S.encoded (t + 1)).length = (S.encoded t).length + ((fP i0).length + (fV i0).length + (fE t).length + 4) := by
      rw [henc_step, List.length_append, hclen]
    have henc1_le : (S.encoded (t + 1)).length ≤ totLen := henc_le (t + 1) (by wr_omega)
    have htot_le : totLen ≤ rem := hrem
    have hrem_t : (fP i0).length + (fV i0).length + (fE t).length + 4 ≤ rem - (S.encoded t).length := by wr_omega
    have hP_le : start fP i0 + (fP i0).length ≤ (targets nC fP).length := by
      rw [hPD_l, ← start_succ]; exact start_mono fP (by wr_omega)
    have hV_le : start fV i0 + (fV i0).length ≤ (targets nC fV).length := by
      rw [hVD_l, ← start_succ]; exact start_mono fV (by wr_omega)
    have hE_le : start fE t + (fE t).length ≤ (targets idxs.length fE).length := by
      rw [hBD_l, ← start_succ]; exact start_mono fE (by wr_omega)
    have hpref_l : (pref ++ S.encoded t).length = pref.length + (S.encoded t).length := List.length_append
    have hpo_t : pOut + (pref ++ S.encoded t).length + (rem - (S.encoded t).length) < 2 ^ w := by
      rw [hpref_l]; have := henc_le t (by wr_omega); wr_omega
    sep_step
    sep_step; (try subst p0); rw [hP0]
    sep_step; (try subst p1); rw [hP1]
    sep_step; (try subst pLen); rw [hPL]
    sep_step; (try subst v0); rw [hV0]
    sep_step; (try subst v1); rw [hV1]
    sep_step; (try subst vLen); rw [hVL]
    sep_step; (try subst e0); rw [hE0]
    sep_step; (try subst e1); rw [hE1]
    sep_step; (try subst eLen); rw [hEL]
    sep_step; (try subst fc); rw [hfc_g]
    rw [← hpref_l]
    sep_step from (⟨targets nC fP, start fP i0, (fP i0).length,
      targets nC fV, start fV i0, (fV i0).length,
      targets idxs.length fE, start fE t, (fE t).length,
      cellFace.getD i0 0, pref ++ S.encoded t, rem - (S.encoded t).length⟩ : EmitCellInput)
    try subst pos
    have hcell_eq : (EmitCellInput.mk (targets nC fP) (start fP i0) (fP i0).length
        (targets nC fV) (start fV i0) (fV i0).length
        (targets idxs.length fE) (start fE t) (fE t).length
        (cellFace.getD i0 0) (pref ++ S.encoded t) (rem - (S.encoded t).length)).toCell = S.mkCell t := by
      simp only [EmitCellInput.toCell, EmitSphOrdInput.mkCell, S, hi0_g,
        targets_drop_take_eq nC fP hi0, targets_drop_take_eq nC fV hi0,
        targets_drop_take_eq idxs.length fE ht]
    rw [hcell_eq, List.append_assoc, ← henc_step, hpref_l, Nat.add_assoc, ← henc1, Nat.sub_sub, ← henc1]
    sep_step -- tmp := 0
    · dsimp only [emitCellCost, emitSliceCost]; clear * - ht henc1 henc1_le; wr_omega
  · sep_apply hadjP.symm; sep_apply hadjV.symm; sep_apply hadjE.symm
    sep_step
  · have h0 : (S.encoded 0).length = 0 := rfl
    have htot_eq : (S.encoded idxs.length).length =
        (EmitSphOrdInput.mk idxs nC fP fV fE cellFace pref rem |>.encoded idxs.length).length := rfl
    dsimp only [totLen]; rw [h0, htot_eq]; clear * -; wr_omega

end MinorDecomp.Wall

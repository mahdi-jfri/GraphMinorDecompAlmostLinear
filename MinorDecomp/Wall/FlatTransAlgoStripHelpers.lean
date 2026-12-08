module

public import MinorDecomp.Wall.FlatTransAlgoStripMath
public import MinorDecomp.Wall.FlatTransAlgoPathHeader
public import MinorDecomp.Wall.FlatTransAlgoAlignRing
public import MinorDecomp.Wall.FlatTransAlgoJumpElimHelpers
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-time Word-RAM helpers for strip isolation testing, flatness testing, and substrip drawing

This file implements and verifies the small linear-time leaf procedures shared between
`findFlatTransaction` (`[GSW, Lemma 7.1]`) and `stripCuts` (Lemma 10.6):

1. `flatBuildVertMap`: scans a vertex mask `M_V`, producing `newId` and `origV = subOrigV`.
2. `flatBuildEdgeSub`: scans an edge mask `M_E`, writing renumbered edges to `outG + 2` and
   `origE = maskOrigE`.
3. `flatEmitMappedList`: maps a list of vertices through `newId`.
4. `flatBuildStripSoc`: composes (1)–(3) and `copy` to emit `(stripRenumberedSociety G M_V M_E XQ YQ).encode`.
5. `flatExtractBankSlice`: extracts `subSlice bank (bank.idxOf a) (bank.idxOf b)` via `flatFindPos` + `copySlice`.
6. `flatMarkSliceTx`: walks an oriented transaction `tx` and marks vertices/edges of paths `lo .. hi - 1`,
   boundary path vertices `P_lo, P_{hi-1}`, and writes `[P_lo.first, P_lo.last, P_{hi-1}.first, P_{hi-1}.last]`.
7. `flatExtractTxSlice`: copies encoded path records `lo .. hi - 1` of `tx` into `qOut`.
8. `flatCheckChords`: scans edges of `G` checking no `Z`-avoiding edge joins `Core` to `H \ H'`.
9. `flatCheckComps` (+ `flatScanCompRange`): scans `compOff` component neighborhoods, filling
   `hitCore` and checking no component touches both `Core` and `H \ H'`.
10. `flatBuildStripMasks`: fills `mvOut` and `meOut` from `(H', X_off, Bd, TxE, L_comp, hitCore)`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-! ## 1. `flatBuildVertMap` -/

/-- Prefix of `origV` built by scanning `0 .. i - 1`. -/
def flatVertOrigPrefix (M_V : List ℕ) (i : ℕ) : List ℕ :=
  (List.range i).filter (markPred M_V)

/-- Prefix of `newId` built by scanning `0 .. i - 1`. -/
def flatVertNewIdPrefix (M_V init : List ℕ) : ℕ → List ℕ
  | 0 => init
  | i + 1 =>
    let prev := flatVertNewIdPrefix M_V init i
    if M_V.getD i 0 ≠ 0 then prev.set i (flatVertOrigPrefix M_V i).length else prev

lemma flatVertOrigPrefix_length_le (M_V : List ℕ) (i : ℕ) :
    (flatVertOrigPrefix M_V i).length ≤ i := by
  unfold flatVertOrigPrefix
  calc ((List.range i).filter _).length ≤ (List.range i).length := List.length_filter_le _ _
    _ = i := List.length_range

lemma flatVertNewIdPrefix_length (M_V init : List ℕ) (i : ℕ) :
    (flatVertNewIdPrefix M_V init i).length = init.length := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [flatVertNewIdPrefix]; split_ifs <;> simp [ih]

lemma flatVertNewIdPrefix_getD (M_V init : List ℕ) {v i : ℕ}
    (hv : v < i) (hlen : i ≤ init.length) (hm : M_V.getD v 0 ≠ 0) :
    (flatVertNewIdPrefix M_V init i).getD v 0 = subNewId (markPred M_V) v := by
  induction i with
  | zero => wr_omega
  | succ i ih =>
    simp only [flatVertNewIdPrefix]
    have hplen := flatVertNewIdPrefix_length M_V init i
    by_cases hvi : v = i
    · subst hvi
      rw [ite_eq_left hm, List.getD_eq_getElem _ _ (by simp [hplen]; wr_omega), List.getElem_set_self]
      rfl
    · split_ifs with hmi
      · rw [List.getD_eq_getElem _ _ (by simp [hplen]; wr_omega), List.getElem_set_ne (by wr_omega),
          ← List.getD_eq_getElem _ 0 (by wr_omega)]
        exact ih (by wr_omega) (by wr_omega)
      · exact ih (by wr_omega) (by wr_omega)

/-- Scan `0 .. n - 1`: for each `v` with `M_V[v] ≠ 0`, write `newId[v] := nv` and `origV[nv] := v`.
Returns `nv = (subOrigV n (markPred M_V)).length`. -/
wram_def flatBuildVertMap (mv, n, newId, origV) {
  nv := 0
  for v in 0 .. n {
    if mem[mv + v] {
      mem[newId + v] := nv
      mem[origV + nv] := v
      nv := nv + 1
    }
  }
  return nv
}

def flatBuildVertMapSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (M_V, oldNewId, oldOrigV) args => ⨆ (mvp : ℕ) (nid : ℕ) (ov : ℕ),
    ⌜args = [mvp, M_V.length, nid, ov] ∧
      oldNewId.length = M_V.length ∧ oldOrigV.length = M_V.length ∧
      mvp + M_V.length < 2 ^ w ∧ nid + M_V.length < 2 ^ w ∧ ov + M_V.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list mvp M_V * Assn.list nid oldNewId * Assn.list ov oldOrigV
  post := fun (M_V, oldNewId, oldOrigV) args ret => ⨆ (mvp : ℕ) (nid : ℕ) (ov : ℕ),
    let origV := subOrigV M_V.length (markPred M_V)
    ⌜args = [mvp, M_V.length, nid, ov] ∧ ret = origV.length⌝ *
      Assn.list mvp M_V *
      Assn.list nid (flatVertNewIdPrefix M_V oldNewId M_V.length) *
      Assn.list ov origV *
      Assn.list (ov + origV.length) (oldOrigV.drop origV.length)

theorem flatBuildVertMap_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatBuildVertMap) :
    Meets w p f ((flatBuildVertMapSpec w).withCost fun x _ => 60 * x.1.length + 40) := by
  sep_enter ⟨M_V, oldNewId, oldOrigV⟩ with hnid hov hmvp hnidfit hovfit hw
  sep_step -- nv := 0
  have hsplit0 : Assn.list ov oldOrigV =
      Assn.list ov (flatVertOrigPrefix M_V 0) * Assn.list (ov + (flatVertOrigPrefix M_V 0).length) (oldOrigV.drop (flatVertOrigPrefix M_V 0).length) := by
    simp [flatVertOrigPrefix]
  sep_apply hsplit0
  sep_for fun v =>
    ⟨[mvp, M_V.length, nid, ov, (flatVertOrigPrefix M_V v).length, v], v ≤ M_V.length,
      50 * (M_V.length - v) + 10,
      [Assn.list mvp M_V, Assn.list nid (flatVertNewIdPrefix M_V oldNewId v),
       Assn.list ov (flatVertOrigPrefix M_V v),
       Assn.list (ov + (flatVertOrigPrefix M_V v).length) (oldOrigV.drop (flatVertOrigPrefix M_V v).length)]⟩
  · have hnv_le := flatVertOrigPrefix_length_le M_V v
    have hnid_len : (flatVertNewIdPrefix M_V oldNewId v).length = M_V.length :=
      (flatVertNewIdPrefix_length ..).trans hnid
    have hmv_get : M_V[v]'(by wr_omega) = M_V.getD v 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step -- if mem[mv + v]
    · have hmv_nz : M_V.getD v 0 ≠ 0 := hmv_get ▸ hcond
      have hdrop_ne : oldOrigV.drop (flatVertOrigPrefix M_V v).length ≠ [] := by
        simp only [ne_eq, List.drop_eq_nil_iff]; wr_omega
      have hdrop_cons : oldOrigV.drop (flatVertOrigPrefix M_V v).length =
          oldOrigV[(flatVertOrigPrefix M_V v).length]'(by wr_omega) ::
          oldOrigV.drop ((flatVertOrigPrefix M_V v).length + 1) :=
        List.drop_eq_getElem_cons (by wr_omega)
      have hsplit_d : Assn.list (ov + (flatVertOrigPrefix M_V v).length)
          (oldOrigV.drop (flatVertOrigPrefix M_V v).length) =
          (ov + (flatVertOrigPrefix M_V v).length ↦ oldOrigV[(flatVertOrigPrefix M_V v).length]'(by wr_omega)) *
          Assn.list (ov + (flatVertOrigPrefix M_V v).length + 1)
            (oldOrigV.drop ((flatVertOrigPrefix M_V v).length + 1)) := by
        rw [hdrop_cons, Assn.list_cons]
      sep_apply hsplit_d
      sep_step; sep_step
      have horig_step : flatVertOrigPrefix M_V (v + 1) = flatVertOrigPrefix M_V v ++ [v] := by
        simp only [flatVertOrigPrefix, List.range_succ, List.filter_append, List.filter_cons,
          List.filter_nil, markPred, decide_eq_true hmv_nz, ↓reduceIte]
      have hjoin_o : Assn.list ov (flatVertOrigPrefix M_V v) *
          (ov + (flatVertOrigPrefix M_V v).length ↦ v) =
          Assn.list ov (flatVertOrigPrefix M_V (v + 1)) := by
        rw [horig_step, Assn.list_append]; simp
      sep_apply hjoin_o
      have hlen_next : (flatVertOrigPrefix M_V (v + 1)).length = (flatVertOrigPrefix M_V v).length + 1 := by
        rw [horig_step, List.length_append]; simp
      have hnid_step : (flatVertNewIdPrefix M_V oldNewId v).set v (flatVertOrigPrefix M_V v).length =
          flatVertNewIdPrefix M_V oldNewId (v + 1) := by
        simp only [flatVertNewIdPrefix]; split_ifs <;> first | rfl | contradiction
      rw [hnid_step, ← hlen_next]
      sep_step
    · have hmv_z : M_V.getD v 0 = 0 := hmv_get ▸ hcond
      have hmv_not : ¬ (M_V.getD v 0 ≠ 0) := not_not.mpr hmv_z
      have horig_step : flatVertOrigPrefix M_V (v + 1) = flatVertOrigPrefix M_V v := by
        simp only [flatVertOrigPrefix, List.range_succ, List.filter_append, List.filter_cons,
          List.filter_nil, markPred, decide_eq_false hmv_not, Bool.false_eq_true, ↓reduceIte,
          List.append_nil]
      have hnid_step : flatVertNewIdPrefix M_V oldNewId (v + 1) = flatVertNewIdPrefix M_V oldNewId v := by
        simp only [flatVertNewIdPrefix]; split_ifs <;> first | rfl | contradiction
      rw [horig_step, hnid_step]
      sep_run
  · have heq : flatVertOrigPrefix M_V M_V.length = subOrigV M_V.length (markPred M_V) := rfl
    rw [heq]; sep_run

/-! ## 2. `flatBuildEdgeSub` -/

/-- Prefix of `origE` built by scanning edges `0 .. i - 1`. -/
def flatEdgeOrigPrefix (M_E : List ℕ) (i : ℕ) : List ℕ :=
  (List.range i).filter fun e => decide (M_E.getD e 0 ≠ 0)

/-- Renumbered edge-cell pairs emitted for edges in `flatEdgeOrigPrefix M_E i`. -/
def flatEdgeCellsPrefix (G : Graph) (M_E newId : List ℕ) (i : ℕ) : List ℕ :=
  edgeCells ((flatEdgeOrigPrefix M_E i).map fun e =>
    (newId.getD (G.edges.getD e (0, 0)).1 0, newId.getD (G.edges.getD e (0, 0)).2 0))

lemma flatEdgeOrigPrefix_length_le (M_E : List ℕ) (i : ℕ) :
    (flatEdgeOrigPrefix M_E i).length ≤ i := by
  unfold flatEdgeOrigPrefix
  calc ((List.range i).filter _).length ≤ (List.range i).length := List.length_filter_le _ _
    _ = i := List.length_range

lemma flatEdgeCellsPrefix_length (G : Graph) (M_E newId : List ℕ) (i : ℕ) :
    (flatEdgeCellsPrefix G M_E newId i).length =
      (flatEdgeOrigPrefix M_E i).length + (flatEdgeOrigPrefix M_E i).length := by
  unfold flatEdgeCellsPrefix
  rw [length_edgeCells, List.length_map]

/-- Scan `0 .. m - 1`: for each `e` with `M_E[e] ≠ 0`, emit `(newId[u], newId[v])` to `outG + 2`
and `e` to `origE`. Returns `mc = (maskOrigE G M_E).length`. -/
wram_def flatBuildEdgeSub (g, me, newId, outG, origE) {
  m := mem[g + 1]
  mc := 0
  u := 0
  v := 0
  nu := 0
  nv := 0
  for e in 0 .. m {
    if mem[me + e] {
      u := mem[g + 2 + e + e]
      v := mem[g + 2 + e + e + 1]
      nu := mem[newId + u]
      nv := mem[newId + v]
      mem[outG + 2 + mc + mc] := nu
      mem[outG + 2 + mc + mc + 1] := nv
      mem[origE + mc] := e
      mc := mc + 1
    }
  }
  return mc
}

def flatBuildEdgeSubSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (G, M_E, newId, oldOutEdges, oldOrigE) args =>
    ⨆ (g : ℕ) (mep : ℕ) (nid : ℕ) (outG : ℕ) (oe : ℕ),
    ⌜args = [g, mep, nid, outG, oe] ∧ G.IsValid ∧
      M_E.length = G.m ∧ newId.length = G.n ∧
      oldOutEdges.length = G.m + G.m ∧ oldOrigE.length = G.m ∧
      g + G.encode.length < 2 ^ w ∧ mep + G.m < 2 ^ w ∧ nid + G.n < 2 ^ w ∧
      outG + 2 + (G.m + G.m) < 2 ^ w ∧ oe + G.m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list g G.encode * Assn.list mep M_E * Assn.list nid newId *
      Assn.list (outG + 2) oldOutEdges * Assn.list oe oldOrigE
  post := fun (G, M_E, newId, oldOutEdges, oldOrigE) args ret =>
    ⨆ (g : ℕ) (mep : ℕ) (nid : ℕ) (outG : ℕ) (oe : ℕ),
    let origE := maskOrigE G M_E
    let eCells := edgeCells (origE.map fun e =>
      (newId.getD (G.edges.getD e (0, 0)).1 0, newId.getD (G.edges.getD e (0, 0)).2 0))
    ⌜args = [g, mep, nid, outG, oe] ∧ ret = origE.length⌝ *
      Assn.list g G.encode * Assn.list mep M_E * Assn.list nid newId *
      Assn.list (outG + 2) eCells *
      Assn.list (outG + 2 + (origE.length + origE.length))
        (oldOutEdges.drop (origE.length + origE.length)) *
      Assn.list oe origE *
      Assn.list (oe + origE.length) (oldOrigE.drop origE.length)

private lemma graph_encode_len (G : Graph) : G.encode.length = 2 + (G.m + G.m) := by
  have he : G.encode = G.n :: G.m :: edgeCells G.edges := rfl
  rw [he, List.length_cons, List.length_cons, length_edgeCells]; change _ = 2 + (G.edges.length + G.edges.length); wr_omega

private lemma edgeCells_getElem_pair (G : Graph) {e : ℕ} (he : e < G.m) :
    (edgeCells G.edges)[e + e]'(by rw [length_edgeCells]; exact Nat.add_lt_add he he) = (G.edges.getD e (0, 0)).1 ∧
    (edgeCells G.edges)[e + e + 1]'(by rw [length_edgeCells]; change e + e + 1 < G.m + G.m; wr_omega) = (G.edges.getD e (0, 0)).2 := by
  have haux : ∀ (es : List (ℕ × ℕ)) (k : ℕ) (hk : k < es.length),
      (edgeCells es)[k + k]'(by rw [length_edgeCells]; wr_omega) = (es[k]'hk).1 ∧
      (edgeCells es)[k + k + 1]'(by rw [length_edgeCells]; wr_omega) = (es[k]'hk).2 := by
    intro es
    induction es with
    | nil => intro _ hk; simp at hk
    | cons p ps ih =>
      intro k hk
      cases k with
      | zero => simp [edgeCells]
      | succ k' =>
        have hk' : k' < ps.length := by simpa using hk
        have heq : edgeCells (p :: ps) = p.1 :: p.2 :: edgeCells ps := rfl
        simp only [heq]
        constructor
        · have hidx : (k' + 1) + (k' + 1) = (k' + k') + 2 := by wr_omega
          simpa [hidx] using (ih k' hk').1
        · have hidx : (k' + 1) + (k' + 1) + 1 = (k' + k' + 1) + 2 := by wr_omega
          simpa [hidx] using (ih k' hk').2
  rw [List.getD_eq_getElem _ _ he]
  exact haux G.edges e he

private lemma graph_encode_split' (g : ℕ) (G : Graph) :
    Assn.list g G.encode = (g ↦ G.n) * (g + 1 ↦ G.m) * Assn.list (g + 2) (edgeCells G.edges) := by
  have henc : G.encode = G.n :: G.m :: edgeCells G.edges := rfl
  rw [henc, Assn.list_cons, Assn.list_cons, Nat.add_assoc]; ac_rfl

theorem flatBuildEdgeSub_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatBuildEdgeSub) :
    Meets w p f ((flatBuildEdgeSubSpec w).withCost fun x _ => 90 * x.1.m + 60) := by
  sep_enter ⟨G, M_E, newId, oldOutEdges, oldOrigE⟩ with
    hG hME hnid hOElen hOlen hgfit hmefit hnidfit houtfit hoefit hw
  have hGenc_len : G.encode.length = 2 + (G.m + G.m) := graph_encode_len G
  sep_apply graph_encode_split' g G
  sep_step -- m := mem[g + 1]
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hsplitE0 : Assn.list (outG + 2) oldOutEdges =
      Assn.list (outG + 2) (flatEdgeCellsPrefix G M_E newId 0) *
      Assn.list (outG + 2 + ((flatEdgeOrigPrefix M_E 0).length + (flatEdgeOrigPrefix M_E 0).length))
        (oldOutEdges.drop ((flatEdgeOrigPrefix M_E 0).length + (flatEdgeOrigPrefix M_E 0).length)) := by
    simp [flatEdgeCellsPrefix, flatEdgeOrigPrefix, edgeCells]
  have hsplitO0 : Assn.list oe oldOrigE =
      Assn.list oe (flatEdgeOrigPrefix M_E 0) *
      Assn.list (oe + (flatEdgeOrigPrefix M_E 0).length) (oldOrigE.drop (flatEdgeOrigPrefix M_E 0).length) := by
    simp [flatEdgeOrigPrefix]
  sep_apply hsplitE0
  sep_apply hsplitO0
  sep_for (fun e (t : ℕ × ℕ × ℕ × ℕ) =>
    let mc := (flatEdgeOrigPrefix M_E e).length
    ⟨[g, mep, nid, outG, oe, G.m, mc, t.1, t.2.1, t.2.2.1, t.2.2.2, e], e ≤ G.m,
      80 * (G.m - e) + 10,
      [g ↦ G.n, g + 1 ↦ G.m, Assn.list (g + 2) (edgeCells G.edges),
       Assn.list mep M_E, Assn.list nid newId,
       Assn.list (outG + 2) (flatEdgeCellsPrefix G M_E newId e),
       Assn.list (outG + 2 + (mc + mc)) (oldOutEdges.drop (mc + mc)),
       Assn.list oe (flatEdgeOrigPrefix M_E e),
       Assn.list (oe + mc) (oldOrigE.drop mc)]⟩) with ⟨u_t, v_t, nu_t, nv_t⟩
  · have hmc_le := flatEdgeOrigPrefix_length_le M_E e
    have hme_get : M_E[e]'(by wr_omega) = M_E.getD e 0 := (List.getD_eq_getElem _ _ _).symm
    have hlt_e := hG (G.edges.getD e (0, 0)) (by rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi)
    have hedge_cells_len : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
    sep_step -- if mem[me + e]
    · have hme_nz : M_E.getD e 0 ≠ 0 := hme_get ▸ hcond
      wr_set mc := (flatEdgeOrigPrefix M_E e).length
      have hdropE : Assn.list (outG + 2 + (mc + mc)) (oldOutEdges.drop (mc + mc)) =
          (outG + 2 + (mc + mc) ↦ oldOutEdges[mc + mc]'(by wr_omega)) *
          (outG + 2 + (mc + mc) + 1 ↦ oldOutEdges[mc + mc + 1]'(by wr_omega)) *
          Assn.list (outG + 2 + (mc + mc) + 2) (oldOutEdges.drop (mc + mc + 2)) := by
        rw [List.drop_eq_getElem_cons (by wr_omega), List.drop_eq_getElem_cons (by wr_omega),
          Assn.list_cons, Assn.list_cons, Nat.add_assoc]; ac_rfl
      have hdropO : Assn.list (oe + mc) (oldOrigE.drop mc) =
          (oe + mc ↦ oldOrigE[mc]'(by wr_omega)) * Assn.list (oe + mc + 1) (oldOrigE.drop (mc + 1)) := by
        rw [List.drop_eq_getElem_cons (by wr_omega), Assn.list_cons]
      sep_apply hdropE
      sep_apply hdropO
      sep_step -- u := mem[g + 2 + e + e]
      sep_step -- v := mem[g + 2 + e + e + 1]
      obtain ⟨he1, he2⟩ := edgeCells_getElem_pair G hhi
      have hu_eq : u = (G.edges.getD e (0, 0)).1 := hu.trans he1
      have hv_eq : v = (G.edges.getD e (0, 0)).2 := hv.trans he2
      subst hu_eq hv_eq
      sep_step -- nu := mem[newId + u]
      sep_step -- nv := mem[newId + v]
      sep_step -- mem[outG + 2 + mc + mc] := nu
      sep_step -- mem[outG + 2 + mc + mc + 1] := nv
      sep_step -- mem[origE + mc] := e
      have hnu_eq : newId[(G.edges.getD e (0, 0)).1]'(by wr_omega) = newId.getD (G.edges.getD e (0, 0)).1 0 :=
        (List.getD_eq_getElem _ _ _).symm
      have hnv_eq : newId[(G.edges.getD e (0, 0)).2]'(by wr_omega) = newId.getD (G.edges.getD e (0, 0)).2 0 :=
        (List.getD_eq_getElem _ _ _).symm
      have horig_step : flatEdgeOrigPrefix M_E (e + 1) = flatEdgeOrigPrefix M_E e ++ [e] := by
        simp only [flatEdgeOrigPrefix, List.range_succ, List.filter_append, List.filter_cons,
          List.filter_nil, decide_eq_true hme_nz, ↓reduceIte]
      have hcells_step : flatEdgeCellsPrefix G M_E newId (e + 1) =
          flatEdgeCellsPrefix G M_E newId e ++
          [newId.getD (G.edges.getD e (0, 0)).1 0, newId.getD (G.edges.getD e (0, 0)).2 0] := by
        simp only [flatEdgeCellsPrefix, horig_step, List.map_append, List.map_singleton,
          edgeCells, List.flatMap_append, List.flatMap_singleton]
      have hlen_next : (flatEdgeOrigPrefix M_E (e + 1)).length = mc + 1 := by
        rw [horig_step, List.length_append]; simp [mc]
      have hjoinE : Assn.list (outG + 2) (flatEdgeCellsPrefix G M_E newId e) *
          (outG + 2 + (mc + mc) ↦ newId[(G.edges.getD e (0, 0)).1]'(by wr_omega)) *
          (outG + 2 + (mc + mc) + 1 ↦ newId[(G.edges.getD e (0, 0)).2]'(by wr_omega)) =
          Assn.list (outG + 2) (flatEdgeCellsPrefix G M_E newId (e + 1)) := by
        rw [hcells_step, Assn.list_append, flatEdgeCellsPrefix_length, hnu_eq, hnv_eq,
          Assn.list_cons, Assn.list_cons, Assn.list_nil, mul_one]; ac_rfl
      have hjoinO : Assn.list oe (flatEdgeOrigPrefix M_E e) * (oe + mc ↦ e) =
          Assn.list oe (flatEdgeOrigPrefix M_E (e + 1)) := by
        rw [horig_step, Assn.list_append]; simp [mc]
      sep_apply hjoinE
      sep_apply hjoinO
      have hnorm1 : outG + 2 + (mc + mc) + 2 = outG + 2 + ((flatEdgeOrigPrefix M_E (e + 1)).length + (flatEdgeOrigPrefix M_E (e + 1)).length) := by
        rw [hlen_next]; wr_omega
      have hnorm2 : mc + mc + 2 = (flatEdgeOrigPrefix M_E (e + 1)).length + (flatEdgeOrigPrefix M_E (e + 1)).length := by
        rw [hlen_next]; wr_omega
      rw [hnorm1, hnorm2, ← hlen_next]
      sep_step -- mc := mc + 1
    · have hme_z : M_E.getD e 0 = 0 := hme_get ▸ hcond
      have hme_not : ¬ (M_E.getD e 0 ≠ 0) := not_not.mpr hme_z
      have horig_step : flatEdgeOrigPrefix M_E (e + 1) = flatEdgeOrigPrefix M_E e := by
        simp only [flatEdgeOrigPrefix, List.range_succ, List.filter_append, List.filter_cons,
          List.filter_nil, decide_eq_false hme_not, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      have hcells_step : flatEdgeCellsPrefix G M_E newId (e + 1) = flatEdgeCellsPrefix G M_E newId e := by
        simp only [flatEdgeCellsPrefix, horig_step]
      rw [horig_step, hcells_step]
      sep_run
  · sep_apply (graph_encode_split' g G).symm
    have heq : flatEdgeOrigPrefix M_E G.m = maskOrigE G M_E := rfl
    have heqc : flatEdgeCellsPrefix G M_E newId G.m =
        edgeCells ((maskOrigE G M_E).map fun e =>
          (newId.getD (G.edges.getD e (0, 0)).1 0, newId.getD (G.edges.getD e (0, 0)).2 0)) := rfl
    rw [heq, heqc]
    sep_run

/-! ## 3. `flatEmitMappedList` -/

/-- Map `src[0 .. len - 1]` through `newId` into `dst[0 .. len - 1]`. -/
wram_def flatEmitMappedList (src, len, newId, dst) {
  v := 0
  nv := 0
  for i in 0 .. len {
    v := mem[src + i]
    nv := mem[newId + v]
    mem[dst + i] := nv
  }
  return 0
}

def flatEmitMappedListSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (srcL, newId, oldDst) args => ⨆ (src : ℕ) (nid : ℕ) (dst : ℕ),
    ⌜args = [src, srcL.length, nid, dst] ∧ oldDst.length = srcL.length ∧
      (∀ v ∈ srcL, v < newId.length) ∧
      src + srcL.length < 2 ^ w ∧ nid + newId.length < 2 ^ w ∧ dst + srcL.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list src srcL * Assn.list nid newId * Assn.list dst oldDst
  post := fun (srcL, newId, _oldDst) args ret => ⨆ (src : ℕ) (nid : ℕ) (dst : ℕ),
    ⌜args = [src, srcL.length, nid, dst] ∧ ret = 0⌝ *
      Assn.list src srcL * Assn.list nid newId * Assn.list dst (srcL.map fun v => newId.getD v 0)

theorem flatEmitMappedList_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatEmitMappedList) :
    Meets w p f ((flatEmitMappedListSpec w).withCost fun x _ => 50 * x.1.length + 40) := by
  sep_enter ⟨srcL, newId, oldDst⟩ with hdst hbound hsrc hnid hdstfit hw
  sep_step; sep_step
  let val : ℕ → ℕ := fun i => newId.getD (srcL.getD i 0) 0
  sep_for (fun i (t : ℕ × ℕ) =>
    ⟨[src, srcL.length, nid, dst, t.1, t.2, i], i ≤ srcL.length, 40 * (srcL.length - i) + 10,
      [Assn.list src srcL, Assn.list nid newId, Assn.list dst (flatWriteMaskPrefix val oldDst i)]⟩)
    with ⟨v_t, nv_t⟩
  · have hplen := (flatWriteMaskPrefix_length val oldDst i).trans hdst
    have hv_lt := hbound _ (List.getElem_mem hhi)
    sep_step; sep_step
    have hval_eq : newId[srcL[i]'hhi]'hv_lt = val i := by
      simp only [val, List.getD_eq_getElem _ _ hhi, List.getD_eq_getElem _ _ hv_lt]
    rw [hval_eq] at hnv; subst hnv
    sep_step
  · have heq : flatWriteMaskPrefix val oldDst srcL.length = srcL.map (fun v => newId.getD v 0) := by
      refine List.ext_getElem (by simp [flatWriteMaskPrefix_length, hdst]) fun i hi _ => ?_
      have hilt : i < srcL.length := by simpa [flatWriteMaskPrefix_length, hdst] using hi
      rw [← List.getD_eq_getElem _ 0 hi, flatWriteMaskPrefix_getD val oldDst hilt (le_of_eq hdst.symm)]
      simp only [val, List.getElem_map, List.getD_eq_getElem _ _ hilt]
    rw [heq]; sep_run

/-! ## 4. `flatExtractBankSlice` -/

/-- Extract `subSlice bank (bank.idxOf a) (bank.idxOf b)` into `dst`, returning its length. -/
wram_def flatExtractBankSlice (findP copySliceP : ℕ) (bank, bankLen, a, b, dst) {
  lo := findP(bank, bankLen, a)
  hi := findP(bank, bankLen, b)
  len := hi - lo + 1
  unused := copySliceP(bank, lo, dst, 0, len)
  return len
}

def flatExtractBankSliceSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (bank, a, b, oldDst) args => ⨆ (bp : ℕ) (dst : ℕ),
    ⌜args = [bp, bank.length, a, b, dst] ∧ bank.Nodup ∧ a ∈ bank ∧ b ∈ bank ∧
      bank.idxOf a ≤ bank.idxOf b ∧ bank.length ≤ oldDst.length ∧
      bp + bank.length < 2 ^ w ∧ dst + oldDst.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list bp bank * Assn.list dst oldDst
  post := fun (bank, a, b, oldDst) args ret => ⨆ (bp : ℕ) (dst : ℕ),
    let sl := subSlice bank (bank.idxOf a) (bank.idxOf b)
    ⌜args = [bp, bank.length, a, b, dst] ∧ ret = sl.length⌝ *
      Assn.list bp bank * Assn.list dst (sl ++ oldDst.drop sl.length)

theorem flatExtractBankSlice_meets {w : ℕ} {p : Program} {f findP copySliceP : ℕ}
    (hp : p.procs[f]? = some (flatExtractBankSlice findP copySliceP))
    (hfind : Meets w p findP ((flatFindPosSpec w).withCost fun x _ => 40 * x.1.length + 25))
    (hslice : Meets w p copySliceP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((flatExtractBankSliceSpec w).withCost fun x _ => 110 * x.1.length + 120) := by
  sep_enter ⟨bank, a, b, oldDst⟩ with hnd ha hb hle hdst hbp hdstfit hw
  have hlt_b : bank.idxOf b < bank.length := List.idxOf_lt_length_iff.mpr hb
  sep_step from (bank, a)
  sep_step from (bank, b)
  rw [flatFindPosPrefix_eq_idxOf hnd ha] at hlo
  rw [flatFindPosPrefix_eq_idxOf hnd hb] at hhi
  subst hlo hhi
  sep_step -- len := hi - lo + 1
  sep_step from (bank, oldDst, bank.idxOf a, 0, bank.idxOf b - bank.idxOf a + 1)
  have hsl_len : (subSlice bank (bank.idxOf a) (bank.idxOf b)).length = bank.idxOf b - bank.idxOf a + 1 := by
    simp only [subSlice, List.length_take, List.length_drop]; wr_omega
  simp only [List.take_zero, List.nil_append, Nat.zero_add]
  rw [← hsl_len]; sep_run
  rw [hsl_len]; rfl

/-! ## 5. `flatCheckChords` -/

/-- Pure check: no `Z`-avoiding edge of `G` in `0 .. i - 1` joins `Core` to `HOut`. -/
def flatNoBadChordPrefix (G : Graph) (mZ mCore mHOut : List ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 =>
    let e := G.edges.getD i (0, 0)
    if mZ.getD e.1 0 = 0 ∧ mZ.getD e.2 0 = 0 ∧
        ((mCore.getD e.1 0 ≠ 0 ∧ mHOut.getD e.2 0 ≠ 0) ∨
         (mCore.getD e.2 0 ≠ 0 ∧ mHOut.getD e.1 0 ≠ 0)) then 0
    else flatNoBadChordPrefix G mZ mCore mHOut i

lemma flatNoBadChordPrefix_eq_one_iff (G : Graph) (mZ mCore mHOut : List ℕ) (k : ℕ) :
    flatNoBadChordPrefix G mZ mCore mHOut k = 1 ↔
      ∀ i < k, ¬ (mZ.getD (G.edges.getD i (0, 0)).1 0 = 0 ∧
        mZ.getD (G.edges.getD i (0, 0)).2 0 = 0 ∧
        ((mCore.getD (G.edges.getD i (0, 0)).1 0 ≠ 0 ∧ mHOut.getD (G.edges.getD i (0, 0)).2 0 ≠ 0) ∨
         (mCore.getD (G.edges.getD i (0, 0)).2 0 ≠ 0 ∧ mHOut.getD (G.edges.getD i (0, 0)).1 0 ≠ 0))) := by
  induction k with
  | zero => simp [flatNoBadChordPrefix]
  | succ k ih =>
    simp only [flatNoBadChordPrefix]
    split_ifs with hbad
    · constructor
      · intro h; cases h
      · intro hall; exact (hall k (Nat.lt_succ_self k) hbad).elim
    · rw [ih]
      constructor
      · intro hall i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hall i hlt
        · exact hbad
      · intro hall i hi; exact hall i (by wr_omega)

lemma flatNoBadChordPrefix_le_one (G : Graph) (mZ mCore mHOut : List ℕ) (k : ℕ) :
    flatNoBadChordPrefix G mZ mCore mHOut k ≤ 1 := by
  induction k with
  | zero => simp [flatNoBadChordPrefix]
  | succ k ih => simp only [flatNoBadChordPrefix]; split_ifs <;> wr_omega

/-- Check whether any `Z`-avoiding edge of `g` joins `mCore` to `mHOut`. Returns `1` iff clean. -/
wram_def flatCheckChords (g, mZ, mCore, mHOut) {
  m := mem[g + 1]
  ok := 1
  u := 0
  v := 0
  for e in 0 .. m {
    u := mem[g + 2 + e + e]
    v := mem[g + 2 + e + e + 1]
    if mem[mZ + u] == 0 {
      if mem[mZ + v] == 0 {
        if mem[mCore + u] {
          if mem[mHOut + v] { ok := 0 }
        }
        if mem[mCore + v] {
          if mem[mHOut + u] { ok := 0 }
        }
      }
    }
  }
  return ok
}

def flatCheckChordsSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × List ℕ) where
  pre := fun (G, mZ, mCore, mHOut) args => ⨆ (g : ℕ) (zp : ℕ) (cp : ℕ) (hp : ℕ),
    ⌜args = [g, zp, cp, hp] ∧ G.IsValid ∧
      mZ.length = G.n ∧ mCore.length = G.n ∧ mHOut.length = G.n ∧
      g + G.encode.length < 2 ^ w ∧ zp + G.n < 2 ^ w ∧ cp + G.n < 2 ^ w ∧ hp + G.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list g G.encode * Assn.list zp mZ * Assn.list cp mCore * Assn.list hp mHOut
  post := fun (G, mZ, mCore, mHOut) args ret => ⨆ (g : ℕ) (zp : ℕ) (cp : ℕ) (hp : ℕ),
    ⌜args = [g, zp, cp, hp] ∧ ret = flatNoBadChordPrefix G mZ mCore mHOut G.m⌝ *
      Assn.list g G.encode * Assn.list zp mZ * Assn.list cp mCore * Assn.list hp mHOut

theorem flatCheckChords_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatCheckChords) :
    Meets w p f ((flatCheckChordsSpec w).withCost fun x _ => 100 * x.1.m + 60) := by
  sep_enter ⟨G, mZ, mCore, mHOut⟩ with hG hZ hC hH hgfit hzfit hcfit hhfit hw
  have hGenc_len : G.encode.length = 2 + (G.m + G.m) := graph_encode_len G
  sep_apply graph_encode_split' g G
  sep_step; sep_step; sep_step; sep_step
  sep_for (fun e (t : ℕ × ℕ) =>
    ⟨[g, zp, cp, hp_1, G.m, flatNoBadChordPrefix G mZ mCore mHOut e, t.1, t.2, e], e ≤ G.m,
      90 * (G.m - e) + 10,
      [g ↦ G.n, g + 1 ↦ G.m, Assn.list (g + 2) (edgeCells G.edges),
       Assn.list zp mZ, Assn.list cp mCore, Assn.list hp_1 mHOut]⟩) with ⟨u_t, v_t⟩
  · have hedge_cells_len : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
    have hlt_e := hG (G.edges.getD e (0, 0)) (by rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi)
    sep_step; sep_step
    obtain ⟨he1, he2⟩ := edgeCells_getElem_pair G hhi
    have hu_eq : u = (G.edges.getD e (0, 0)).1 := hu.trans he1
    have hv_eq : v = (G.edges.getD e (0, 0)).2 := hv.trans he2
    subst hu_eq hv_eq
    have hzu : mZ[(G.edges.getD e (0, 0)).1]'(by wr_omega) = mZ.getD (G.edges.getD e (0, 0)).1 0 := (List.getD_eq_getElem _ _ _).symm
    have hzv : mZ[(G.edges.getD e (0, 0)).2]'(by wr_omega) = mZ.getD (G.edges.getD e (0, 0)).2 0 := (List.getD_eq_getElem _ _ _).symm
    have hcu : mCore[(G.edges.getD e (0, 0)).1]'(by wr_omega) = mCore.getD (G.edges.getD e (0, 0)).1 0 := (List.getD_eq_getElem _ _ _).symm
    have hcv : mCore[(G.edges.getD e (0, 0)).2]'(by wr_omega) = mCore.getD (G.edges.getD e (0, 0)).2 0 := (List.getD_eq_getElem _ _ _).symm
    have hhu : mHOut[(G.edges.getD e (0, 0)).1]'(by wr_omega) = mHOut.getD (G.edges.getD e (0, 0)).1 0 := (List.getD_eq_getElem _ _ _).symm
    have hhv : mHOut[(G.edges.getD e (0, 0)).2]'(by wr_omega) = mHOut.getD (G.edges.getD e (0, 0)).2 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step -- if mem[mZ + u] == 0
    · sep_step -- if mem[mZ + v] == 0
      · sep_step -- if mem[mCore + u]
        · sep_step -- if mem[mHOut + v]
          · sep_step -- ok := 0
            have hbad : mZ.getD (G.edges.getD e (0, 0)).1 0 = 0 ∧ mZ.getD (G.edges.getD e (0, 0)).2 0 = 0 ∧
                ((mCore.getD (G.edges.getD e (0, 0)).1 0 ≠ 0 ∧ mHOut.getD (G.edges.getD e (0, 0)).2 0 ≠ 0) ∨
                 (mCore.getD (G.edges.getD e (0, 0)).2 0 ≠ 0 ∧ mHOut.getD (G.edges.getD e (0, 0)).1 0 ≠ 0)) := by
              rw [hzu, hzv, hcu, hhv] at *; exact ⟨by wr_omega, by wr_omega, Or.inl ⟨by wr_omega, by wr_omega⟩⟩
            have hstep_bad : flatNoBadChordPrefix G mZ mCore mHOut (e + 1) = 0 := by
              simp only [flatNoBadChordPrefix]; split_ifs <;> first | rfl | contradiction
            sep_step -- if mem[mCore + v]
            · sep_step -- if mem[mHOut + u]
              · sep_step
              · rw [hstep_bad]; sep_run
            · rw [hstep_bad]; sep_run
          · sep_step -- nop of inner if
            sep_step -- if mem[mCore + v]
            · sep_step -- if mem[mHOut + u]
              · have hstep_bad : flatNoBadChordPrefix G mZ mCore mHOut (e + 1) = 0 := by
                  simp only [flatNoBadChordPrefix]; split_ifs with h
                  · rfl
                  · exfalso; simp only [← List.getD_eq_getElem _ 0] at *
                    exact h ⟨by wr_omega, by wr_omega, Or.inr ⟨by wr_omega, by wr_omega⟩⟩
                sep_step
              · have hstep_ok : flatNoBadChordPrefix G mZ mCore mHOut (e + 1) = flatNoBadChordPrefix G mZ mCore mHOut e := by
                  simp only [flatNoBadChordPrefix]; split_ifs with h
                  · exfalso; simp only [← List.getD_eq_getElem _ 0] at *; rcases h.2.2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> wr_omega
                  · rfl
                rw [hstep_ok]; sep_run
            · have hstep_ok : flatNoBadChordPrefix G mZ mCore mHOut (e + 1) = flatNoBadChordPrefix G mZ mCore mHOut e := by
                simp only [flatNoBadChordPrefix]; split_ifs with h
                · exfalso; simp only [← List.getD_eq_getElem _ 0] at *; rcases h.2.2 with ⟨_, h2⟩ | ⟨h1, _⟩ <;> wr_omega
                · rfl
              rw [hstep_ok]; sep_run
        · sep_step -- nop of outer if
          sep_step -- if mem[mCore + v]
          · sep_step -- if mem[mHOut + u]
            · have hstep_bad : flatNoBadChordPrefix G mZ mCore mHOut (e + 1) = 0 := by
                simp only [flatNoBadChordPrefix]; split_ifs with h
                · rfl
                · exfalso; simp only [← List.getD_eq_getElem _ 0] at *
                  exact h ⟨by wr_omega, by wr_omega, Or.inr ⟨by wr_omega, by wr_omega⟩⟩
              sep_step
            · have hstep_ok : flatNoBadChordPrefix G mZ mCore mHOut (e + 1) = flatNoBadChordPrefix G mZ mCore mHOut e := by
                simp only [flatNoBadChordPrefix]; split_ifs with h
                · exfalso; simp only [← List.getD_eq_getElem _ 0] at *; rcases h.2.2 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> wr_omega
                · rfl
              rw [hstep_ok]; sep_run
          · have hstep_ok : flatNoBadChordPrefix G mZ mCore mHOut (e + 1) = flatNoBadChordPrefix G mZ mCore mHOut e := by
              simp only [flatNoBadChordPrefix]; split_ifs with h
              · exfalso; simp only [← List.getD_eq_getElem _ 0] at *; rcases h.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> wr_omega
              · rfl
            rw [hstep_ok]; sep_run
      · have hstep_ok : flatNoBadChordPrefix G mZ mCore mHOut (e + 1) = flatNoBadChordPrefix G mZ mCore mHOut e := by
          simp only [flatNoBadChordPrefix]; split_ifs with h
          · exfalso; simp only [hzv] at *; exact absurd h.2.1 (by wr_omega)
          · rfl
        rw [hstep_ok]; sep_run
    · have hstep_ok : flatNoBadChordPrefix G mZ mCore mHOut (e + 1) = flatNoBadChordPrefix G mZ mCore mHOut e := by
        simp only [flatNoBadChordPrefix]; split_ifs with h
        · exfalso; simp only [hzu] at *; exact absurd h.1 (by wr_omega)
        · rfl
      rw [hstep_ok]; sep_run
  · sep_apply (graph_encode_split' g G).symm; sep_run

/-! ## 6. `flatCheckComps` (scanning `compOff` neighborhoods for `hitCore` & isolation) -/

/-- Pure scan of one component's attachment list `N c`: bit 1 (`hc`) if any attachment in `mCore`,
bit 2 (`ho`) if any attachment in `mHOut`. -/
def flatScanNbrCore (xs : List ℕ) (mCore : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if mCore.getD (xs.getD k 0) 0 ≠ 0 then 1 else flatScanNbrCore xs mCore k

def flatScanNbrOut (xs : List ℕ) (mHOut : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if mHOut.getD (xs.getD k 0) 0 ≠ 0 then 1 else flatScanNbrOut xs mHOut k

lemma flatScanNbrCore_eq_one_iff (xs mCore : List ℕ) (k : ℕ) (hk : k ≤ xs.length) :
    flatScanNbrCore xs mCore k = 1 ↔ ∃ j < k, mCore.getD (xs.getD j 0) 0 ≠ 0 := by
  induction k with
  | zero => simp [flatScanNbrCore]
  | succ k ih =>
    simp only [flatScanNbrCore]
    split_ifs with h
    · exact ⟨fun _ => ⟨k, Nat.lt_succ_self k, h⟩, fun _ => rfl⟩
    · rw [ih (by wr_omega)]
      constructor
      · rintro ⟨j, hj, hm⟩; exact ⟨j, by wr_omega, hm⟩
      · rintro ⟨j, hj, hm⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact ⟨j, hlt, hm⟩
        · exact (h hm).elim

lemma flatScanNbrOut_eq_one_iff (xs mHOut : List ℕ) (k : ℕ) (hk : k ≤ xs.length) :
    flatScanNbrOut xs mHOut k = 1 ↔ ∃ j < k, mHOut.getD (xs.getD j 0) 0 ≠ 0 := by
  induction k with
  | zero => simp [flatScanNbrOut]
  | succ k ih =>
    simp only [flatScanNbrOut]
    split_ifs with h
    · exact ⟨fun _ => ⟨k, Nat.lt_succ_self k, h⟩, fun _ => rfl⟩
    · rw [ih (by wr_omega)]
      constructor
      · rintro ⟨j, hj, hm⟩; exact ⟨j, by wr_omega, hm⟩
      · rintro ⟨j, hj, hm⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact ⟨j, hlt, hm⟩
        · exact (h hm).elim

/-- Scan `nlist[lo .. hi - 1]`: sets `mem[res2] := 1` iff any entry in `mCore`, and
`mem[res2 + 1] := 1` iff any entry in `mHOut`. -/
wram_def flatScanCompRange (nlist, lo, hi, mCore, mHOut, res2) {
  hc := 0
  ho := 0
  x := 0
  for i in lo .. hi {
    x := mem[nlist + i]
    if mem[mCore + x] { hc := 1 }
    if mem[mHOut + x] { ho := 1 }
  }
  mem[res2] := hc
  mem[res2 + 1] := ho
  return 0
}

def flatScanCompRangeSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × ℕ × List ℕ × List ℕ) where
  pre := fun (numComp, N_comp, c, mCore, mHOut) args => ⨆ (nl : ℕ) (cp : ℕ) (hp : ℕ) (r2 : ℕ),
    ⌜args = [nl, start N_comp c, start N_comp c + (N_comp c).length, cp, hp, r2] ∧
      c < numComp ∧ mHOut.length = mCore.length ∧
      (∀ x ∈ N_comp c, x < mCore.length) ∧
      nl + start N_comp numComp < 2 ^ w ∧ cp + mCore.length < 2 ^ w ∧
      hp + mHOut.length < 2 ^ w ∧ r2 + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list nl (targets numComp N_comp) * Assn.list cp mCore * Assn.list hp mHOut * Assn.block r2 2
  post := fun (numComp, N_comp, c, mCore, mHOut) args ret => ⨆ (nl : ℕ) (cp : ℕ) (hp : ℕ) (r2 : ℕ),
    ⌜args = [nl, start N_comp c, start N_comp c + (N_comp c).length, cp, hp, r2] ∧ ret = 0⌝ *
      Assn.list nl (targets numComp N_comp) * Assn.list cp mCore * Assn.list hp mHOut *
      (r2 ↦ flatScanNbrCore (N_comp c) mCore (N_comp c).length) *
      (r2 + 1 ↦ flatScanNbrOut (N_comp c) mHOut (N_comp c).length)

private lemma block_two_eq (a : ℕ) :
    Assn.block a 2 = (⨆ x, a ↦ x) * (⨆ y, a + 1 ↦ y) := by
  have h1 : ∀ p : ℕ, Assn.block p 1 = ⨆ v, p ↦ v := fun p => by
    rw [Assn.block_succ, Assn.block_zero]; simp
  rw [show (2 : ℕ) = 1 + 1 by rfl, Assn.block_add, h1, h1]

theorem flatScanCompRange_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatScanCompRange) :
    Meets w p f ((flatScanCompRangeSpec w).withCost fun x _ => 70 * (x.2.1 x.2.2.1).length + 50) := by
  sep_enter ⟨numComp, N_comp, c, mCore, mHOut⟩ with hc hHlen hbound hnl hcp hhp hr2 hw
  have htlen := length_targets numComp N_comp
  have hst := start_mono N_comp (show c + 1 ≤ numComp by wr_omega)
  rw [start_succ] at hst
  sep_apply block_two_eq r2
  sep_step; sep_step; sep_step
  sep_for (fun i x_t =>
    let k := i - start N_comp c
    ⟨[nl, start N_comp c, start N_comp c + (N_comp c).length, cp, hp_1, r2,
      flatScanNbrCore (N_comp c) mCore k, flatScanNbrOut (N_comp c) mHOut k, x_t, i],
      start N_comp c ≤ i ∧ i ≤ start N_comp c + (N_comp c).length,
      60 * (start N_comp c + (N_comp c).length - i) + 20,
      [Assn.list nl (targets numComp N_comp), Assn.list cp mCore, Assn.list hp_1 mHOut,
       ⨆ v0, r2 ↦ v0, ⨆ v1, r2 + 1 ↦ v1]⟩) with x_t
  · wr_set k := i - start N_comp c
    have hk_lt : k < (N_comp c).length := by wr_omega
    have hidx_eq : start N_comp c + k = i := by wr_omega
    have htarget : (targets numComp N_comp)[i]'(by wr_omega) = (N_comp c)[k]'hk_lt := by
      have h1 : (targets numComp N_comp)[start N_comp c + k]'(by wr_omega) = (N_comp c)[k]'hk_lt := by
        rw [← List.getD_eq_getElem _ 0 (by wr_omega), targets_getD hc hk_lt, List.getD_eq_getElem _ _ hk_lt]
      simpa only [hidx_eq] using h1
    have hx_lt : (N_comp c)[k]'hk_lt < mCore.length := hbound _ (List.getElem_mem hk_lt)
    sep_step -- x := mem[nlist + i]
    rw [htarget] at hx_1; subst hx_1
    have hget_c : mCore[(N_comp c)[k]'hk_lt]'hx_lt = mCore.getD ((N_comp c).getD k 0) 0 := by
      rw [List.getD_eq_getElem _ _ hk_lt, List.getD_eq_getElem _ _ hx_lt]
    have hget_o : mHOut[(N_comp c)[k]'hk_lt]'(by wr_omega) = mHOut.getD ((N_comp c).getD k 0) 0 := by
      rw [List.getD_eq_getElem _ _ hk_lt, List.getD_eq_getElem _ _ (by wr_omega)]
    have hk1 : i + 1 - start N_comp c = k + 1 := by wr_omega
    sep_step -- if mem[mCore + x]
    · have hc1 : flatScanNbrCore (N_comp c) mCore (k + 1) = 1 := by
        simp only [flatScanNbrCore]; split_ifs with h
        · rfl
        · exfalso; rw [List.getD_eq_getElem _ _ hk_lt] at h; simp only [← List.getD_eq_getElem _ 0] at *; exact h hcond
      sep_step -- hc := 1
      sep_step -- if mem[mHOut + x]
      · have ho1 : flatScanNbrOut (N_comp c) mHOut (k + 1) = 1 := by
          simp only [flatScanNbrOut]; split_ifs with h
          · rfl
          · exfalso; rw [List.getD_eq_getElem _ _ hk_lt] at h; simp only [← List.getD_eq_getElem _ 0] at *; exact h hcond_1
        sep_step
      · have ho0 : flatScanNbrOut (N_comp c) mHOut (k + 1) = flatScanNbrOut (N_comp c) mHOut k := by
          simp only [flatScanNbrOut]; split_ifs with h
          · exfalso; rw [List.getD_eq_getElem _ _ hk_lt] at h; simp only [← List.getD_eq_getElem _ 0] at *; exact h hcond_1
          · rfl
        sep_run
    · have hc0 : flatScanNbrCore (N_comp c) mCore (k + 1) = flatScanNbrCore (N_comp c) mCore k := by
        simp only [flatScanNbrCore]; split_ifs with h
        · exfalso; rw [List.getD_eq_getElem _ _ hk_lt] at h; simp only [← List.getD_eq_getElem _ 0] at *; exact h hcond
        · rfl
      sep_step -- nop of first if
      sep_step -- if mem[mHOut + x]
      · have ho1 : flatScanNbrOut (N_comp c) mHOut (k + 1) = 1 := by
          simp only [flatScanNbrOut]; split_ifs with h
          · rfl
          · exfalso; rw [List.getD_eq_getElem _ _ hk_lt] at h; simp only [← List.getD_eq_getElem _ 0] at *; exact h hcond_1
        sep_step
      · have ho0 : flatScanNbrOut (N_comp c) mHOut (k + 1) = flatScanNbrOut (N_comp c) mHOut k := by
          simp only [flatScanNbrOut]; split_ifs with h
          · exfalso; rw [List.getD_eq_getElem _ _ hk_lt] at h; simp only [← List.getD_eq_getElem _ 0] at *; exact h hcond_1
          · rfl
        sep_run
  · rw [Nat.add_sub_cancel_left]; sep_run
  · simp [flatScanNbrCore]
  · simp [flatScanNbrOut]

/-- Pure prefix arrays for `flatCheckComps`. -/
def flatHitCorePrefix (N_comp : ℕ → List ℕ) (mCore init : List ℕ) : ℕ → List ℕ
  | 0 => init
  | c + 1 => (flatHitCorePrefix N_comp mCore init c).set c (flatScanNbrCore (N_comp c) mCore (N_comp c).length)

def flatNoBadCompPrefix (N_comp : ℕ → List ℕ) (mCore mHOut : List ℕ) : ℕ → ℕ
  | 0 => 1
  | c + 1 =>
    if flatScanNbrCore (N_comp c) mCore (N_comp c).length ≠ 0 ∧
       flatScanNbrOut (N_comp c) mHOut (N_comp c).length ≠ 0 then 0
    else flatNoBadCompPrefix N_comp mCore mHOut c

lemma flatHitCorePrefix_length (N_comp : ℕ → List ℕ) (mCore init : List ℕ) (k : ℕ) :
    (flatHitCorePrefix N_comp mCore init k).length = init.length := by
  induction k with | zero => rfl | succ k ih => simp [flatHitCorePrefix, ih]

lemma flatHitCorePrefix_getD (N_comp : ℕ → List ℕ) (mCore init : List ℕ) {c k : ℕ}
    (hc : c < k) (hk : k ≤ init.length) :
    (flatHitCorePrefix N_comp mCore init k).getD c 0 =
      flatScanNbrCore (N_comp c) mCore (N_comp c).length := by
  induction k with
  | zero => wr_omega
  | succ k ih =>
    simp only [flatHitCorePrefix]
    have hlen := flatHitCorePrefix_length N_comp mCore init k
    by_cases hck : c = k
    · subst hck; rw [List.getD_eq_getElem _ _ (by simp [hlen]; wr_omega), List.getElem_set_self]
    · rw [List.getD_eq_getElem _ _ (by simp [hlen]; wr_omega), List.getElem_set_ne (by wr_omega),
        ← List.getD_eq_getElem _ 0 (by wr_omega)]
      exact ih (by wr_omega) (by wr_omega)

lemma flatNoBadCompPrefix_eq_one_iff (N_comp : ℕ → List ℕ) (mCore mHOut : List ℕ) (k : ℕ) :
    flatNoBadCompPrefix N_comp mCore mHOut k = 1 ↔
      ∀ c < k, ¬ ((∃ x ∈ N_comp c, mCore.getD x 0 ≠ 0) ∧ (∃ y ∈ N_comp c, mHOut.getD y 0 ≠ 0)) := by
  have h1 : ∀ c, flatScanNbrCore (N_comp c) mCore (N_comp c).length ≠ 0 ↔ ∃ x ∈ N_comp c, mCore.getD x 0 ≠ 0 := fun c => by
    have hle : flatScanNbrCore (N_comp c) mCore (N_comp c).length ≤ 1 := by
      generalize (N_comp c).length = l; induction l with | zero => simp [flatScanNbrCore] | succ l ih => simp only [flatScanNbrCore]; split_ifs <;> wr_omega
    constructor
    · intro hne
      obtain ⟨j, hj, hm⟩ := (flatScanNbrCore_eq_one_iff (N_comp c) mCore (N_comp c).length le_rfl).mp (by wr_omega)
      rw [List.getD_eq_getElem _ _ hj] at hm
      exact ⟨(N_comp c)[j]'hj, List.getElem_mem hj, hm⟩
    · rintro ⟨x, hx, hm⟩
      rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
      have := (flatScanNbrCore_eq_one_iff (N_comp c) mCore (N_comp c).length le_rfl).mpr
        ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj]; exact hm⟩
      wr_omega
  have h2 : ∀ c, flatScanNbrOut (N_comp c) mHOut (N_comp c).length ≠ 0 ↔ ∃ y ∈ N_comp c, mHOut.getD y 0 ≠ 0 := fun c => by
    have hle : flatScanNbrOut (N_comp c) mHOut (N_comp c).length ≤ 1 := by
      generalize (N_comp c).length = l; induction l with | zero => simp [flatScanNbrOut] | succ l ih => simp only [flatScanNbrOut]; split_ifs <;> wr_omega
    constructor
    · intro hne
      obtain ⟨j, hj, hm⟩ := (flatScanNbrOut_eq_one_iff (N_comp c) mHOut (N_comp c).length le_rfl).mp (by wr_omega)
      rw [List.getD_eq_getElem _ _ hj] at hm
      exact ⟨(N_comp c)[j]'hj, List.getElem_mem hj, hm⟩
    · rintro ⟨y, hy, hm⟩
      rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
      have := (flatScanNbrOut_eq_one_iff (N_comp c) mHOut (N_comp c).length le_rfl).mpr
        ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj]; exact hm⟩
      wr_omega
  induction k with
  | zero => simp [flatNoBadCompPrefix]
  | succ k ih =>
    simp only [flatNoBadCompPrefix]
    split_ifs with hbad
    · constructor
      · intro h; cases h
      · intro hall; exact (hall k (Nat.lt_succ_self k) ⟨(h1 k).mp hbad.1, (h2 k).mp hbad.2⟩).elim
    · exact ih.trans ⟨fun hall c hc => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
        · exact hall c hlt
        · rintro ⟨ha, hb⟩; exact hbad ⟨(h1 c).mpr ha, (h2 c).mpr hb⟩,
        fun hall c hc => hall c (by wr_omega)⟩

/-- Scan all `numComp` components, writing `hitCore[c]`, and returning `1` iff no component touches
both `mCore` and `mHOut`. -/
wram_def flatCheckComps (rangeP : ℕ) (numComp, noff, nlist, mCore, mHOut, hitCore, res2) {
  ok := 1
  lo := 0
  hi := 0
  hc := 0
  ho := 0
  for c in 0 .. numComp {
    lo := mem[noff + c]
    hi := mem[noff + c + 1]
    unused := rangeP(nlist, lo, hi, mCore, mHOut, res2)
    hc := mem[res2]
    ho := mem[res2 + 1]
    mem[hitCore + c] := hc
    if hc {
      if ho { ok := 0 }
    }
  }
  return ok
}

def flatCheckCompsSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × List ℕ × List ℕ × List ℕ) where
  pre := fun (numComp, N_comp, mCore, mHOut, oldHitCore) args =>
    ⨆ (no : ℕ) (nl : ℕ) (cp : ℕ) (hp : ℕ) (hcp : ℕ) (r2 : ℕ),
    ⌜args = [numComp, no, nl, cp, hp, hcp, r2] ∧
      mHOut.length = mCore.length ∧ oldHitCore.length = numComp ∧
      (∀ c < numComp, ∀ x ∈ N_comp c, x < mCore.length) ∧
      no + numComp + 1 < 2 ^ w ∧ nl + start N_comp numComp < 2 ^ w ∧
      cp + mCore.length < 2 ^ w ∧ hp + mHOut.length < 2 ^ w ∧
      hcp + numComp < 2 ^ w ∧ r2 + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.adj no nl numComp N_comp * Assn.list cp mCore * Assn.list hp mHOut *
      Assn.list hcp oldHitCore * Assn.block r2 2
  post := fun (numComp, N_comp, mCore, mHOut, oldHitCore) args ret =>
    ⨆ (no : ℕ) (nl : ℕ) (cp : ℕ) (hp : ℕ) (hcp : ℕ) (r2 : ℕ),
    ⌜args = [numComp, no, nl, cp, hp, hcp, r2] ∧
      ret = flatNoBadCompPrefix N_comp mCore mHOut numComp⌝ *
      Assn.adj no nl numComp N_comp * Assn.list cp mCore * Assn.list hp mHOut *
      Assn.list hcp (flatHitCorePrefix N_comp mCore oldHitCore numComp) * Assn.block r2 2

theorem flatCheckComps_meets {w : ℕ} {p : Program} {f rangeP : ℕ}
    (hp : p.procs[f]? = some (flatCheckComps rangeP))
    (hrange : Meets w p rangeP ((flatScanCompRangeSpec w).withCost fun x _ => 70 * (x.2.1 x.2.2.1).length + 50)) :
    Meets w p f ((flatCheckCompsSpec w).withCost fun x _ =>
      130 * x.1 + 70 * start x.2.1 x.1 + 60) := by
  sep_enter ⟨numComp, N_comp, mCore, mHOut, oldHitCore⟩ with
    hHlen hhitLen hbound hno hnl hcpfit hhp hhcp hr2 hw
  sep_apply (adj_eq no nl numComp N_comp).symm
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hlo_len := length_offsets numComp N_comp
  sep_for (fun c (t : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[numComp, no, nl, cp, hp_1, hcp, r2, flatNoBadCompPrefix N_comp mCore mHOut c,
      t.1, t.2.1, t.2.2.1, t.2.2.2.1, c, t.2.2.2.2], c ≤ numComp,
      120 * (numComp - c) + 70 * (start N_comp numComp - start N_comp c) + 10,
      [Assn.list no (offsets numComp N_comp), Assn.list nl (targets numComp N_comp),
       Assn.list cp mCore, Assn.list hp_1 mHOut,
       Assn.list hcp (flatHitCorePrefix N_comp mCore oldHitCore c), Assn.block r2 2]⟩)
    with ⟨lo_t, hi_t, hc_t, ho_t, un_t⟩
  · have hsu := start_succ N_comp c
    have hsn := start_mono N_comp (show c + 1 ≤ numComp by wr_omega)
    have hplen := (flatHitCorePrefix_length N_comp mCore oldHitCore c).trans hhitLen
    have hO0 : (offsets numComp N_comp)[c]'(by wr_omega) = start N_comp c := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD N_comp (by wr_omega)]
    have hO1 : (offsets numComp N_comp)[c + 1]'(by wr_omega) = start N_comp c + (N_comp c).length := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD N_comp (by wr_omega), start_succ]
    sep_step -- lo := mem[noff + c]
    sep_step -- hi := mem[noff + c + 1]
    rw [hO0] at hlo_1; rw [hO1] at hhi_1; subst hlo_1 hhi_1
    -- neighbor vertices of component c fit in mCore
    have hbound_c : ∀ x ∈ N_comp c, x < mCore.length := hbound c (by wr_omega)
    sep_step from (numComp, N_comp, c, mCore, mHOut)
    sep_step -- hc := mem[res2]
    sep_step -- ho := mem[res2 + 1]
    subst hhc hho
    sep_step -- mem[hitCore + c] := hc
    have hr2_blk : (r2 ↦ flatScanNbrCore (N_comp c) mCore (N_comp c).length) *
        (r2 + 1 ↦ flatScanNbrOut (N_comp c) mHOut (N_comp c).length) ≤ Assn.block r2 2 := by
      have h1 : ∀ a v, (a ↦ v) ≤ Assn.block a 1 := fun a v => by simpa using (Assn.list_le_block (a := a) (l := [v]) rfl)
      calc _ ≤ Assn.block r2 1 * Assn.block (r2 + 1) 1 := Assn.mul_le_mul_of_le (h1 _ _) (h1 _ _)
        _ = Assn.block r2 2 := by rw [← Assn.block_add]
    sep_apply hr2_blk
    sep_step -- if hc
    · sep_step -- if ho
      · have hstep_bad : flatNoBadCompPrefix N_comp mCore mHOut (c + 1) = 0 := by
          simp only [flatNoBadCompPrefix]; split_ifs with h
          · rfl
          · exact absurd ⟨hcond, hcond_1⟩ h
        sep_step
      · have hnb : ¬ (flatScanNbrCore (N_comp c) mCore (N_comp c).length ≠ 0 ∧
            flatScanNbrOut (N_comp c) mHOut (N_comp c).length ≠ 0) := fun h => h.2 hcond_1
        simp only [flatHitCorePrefix, flatNoBadCompPrefix, hnb, ↓reduceIte]
        sep_run
    · have hnb : ¬ (flatScanNbrCore (N_comp c) mCore (N_comp c).length ≠ 0 ∧
          flatScanNbrOut (N_comp c) mHOut (N_comp c).length ≠ 0) := fun h => h.1 hcond
      simp only [flatHitCorePrefix, flatNoBadCompPrefix, hnb, ↓reduceIte]
      sep_run
  · sep_apply (adj_eq no nl numComp N_comp); sep_run

/-! ## 7. `flatBuildStripMasks` -/

/-- Pure strip vertex mask built from `(mH', mXoff, L_comp, hitCore)`. -/
def flatStripVertMask (n : ℕ) (mH' mXoff L_comp hitCore : List ℕ) : List ℕ :=
  List.ofFn fun v : Fin n =>
    if mH'.getD v.1 0 ≠ 0 ∨ (mXoff.getD v.1 0 = 0 ∧ hitCore.getD (L_comp.getD v.1 0) 0 ≠ 0) then 1 else 0

/-- Pure strip edge mask built from `(G, mTxE, mv, mBd)`. -/
def flatStripEdgeMask (G : Graph) (mTxE mv mBd : List ℕ) : List ℕ :=
  List.ofFn fun e : Fin G.m =>
    let p := G.edges.getD e.1 (0, 0)
    if mTxE.getD e.1 0 ≠ 0 ∨ (mv.getD p.1 0 ≠ 0 ∧ mv.getD p.2 0 ≠ 0 ∧ (mBd.getD p.1 0 = 0 ∨ mBd.getD p.2 0 = 0))
    then 1 else 0

lemma flatStripVertMask_length (n : ℕ) (mH' mXoff L_comp hitCore : List ℕ) :
    (flatStripVertMask n mH' mXoff L_comp hitCore).length = n := by
  simp [flatStripVertMask]

lemma flatStripVertMask_getD_ne_zero_iff (n : ℕ) (mH' mXoff L_comp hitCore : List ℕ)
    {v : ℕ} (hv : v < n) :
    (flatStripVertMask n mH' mXoff L_comp hitCore).getD v 0 ≠ 0 ↔
      mH'.getD v 0 ≠ 0 ∨ (mXoff.getD v 0 = 0 ∧ hitCore.getD (L_comp.getD v 0) 0 ≠ 0) := by
  rw [List.getD_eq_getElem _ _ (by simp [flatStripVertMask, hv])]
  simp only [flatStripVertMask, List.getElem_ofFn]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => by decide⟩
  · exact ⟨fun h0 => (h0 rfl).elim, fun hp => (h hp).elim⟩

lemma flatStripEdgeMask_length (G : Graph) (mTxE mv mBd : List ℕ) :
    (flatStripEdgeMask G mTxE mv mBd).length = G.m := by
  simp [flatStripEdgeMask]

lemma flatStripEdgeMask_getD_ne_zero_iff (G : Graph) (mTxE mv mBd : List ℕ)
    {e : ℕ} (he : e < G.m) :
    (flatStripEdgeMask G mTxE mv mBd).getD e 0 ≠ 0 ↔
      mTxE.getD e 0 ≠ 0 ∨
        (mv.getD (G.edges.getD e (0, 0)).1 0 ≠ 0 ∧ mv.getD (G.edges.getD e (0, 0)).2 0 ≠ 0 ∧
          (mBd.getD (G.edges.getD e (0, 0)).1 0 = 0 ∨ mBd.getD (G.edges.getD e (0, 0)).2 0 = 0)) := by
  rw [List.getD_eq_getElem _ _ (by simp [flatStripEdgeMask, he])]
  simp only [flatStripEdgeMask, List.getElem_ofFn]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => by decide⟩
  · exact ⟨fun h0 => (h0 rfl).elim, fun hp => (h hp).elim⟩

/-- Fill `mvOut` (`n` words) with `flatStripVertMask`. -/
wram_def flatBuildStripVertMaskProc (mH', mXoff, L_comp, hitCore, mvOut, n) {
  c := 0
  for v in 0 .. n {
    if mem[mH' + v] {
      mem[mvOut + v] := 1
    } else {
      if mem[mXoff + v] == 0 {
        c := mem[L_comp + v]
        if mem[hitCore + c] {
          mem[mvOut + v] := 1
        } else {
          mem[mvOut + v] := 0
        }
      } else {
        mem[mvOut + v] := 0
      }
    }
  }
  return 0
}

def flatBuildStripVertMaskSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (mH', mXoff, L_comp, hitCore, oldOut) args =>
    ⨆ (hp : ℕ) (xp : ℕ) (lp : ℕ) (hcp : ℕ) (op : ℕ),
    ⌜args = [hp, xp, lp, hcp, op, mH'.length] ∧
      mXoff.length = mH'.length ∧ L_comp.length = mH'.length ∧ oldOut.length = mH'.length ∧
      (∀ v < mH'.length, mXoff.getD v 0 = 0 → L_comp.getD v 0 < hitCore.length) ∧
      hp + mH'.length < 2 ^ w ∧ xp + mXoff.length < 2 ^ w ∧ lp + L_comp.length < 2 ^ w ∧
      hcp + hitCore.length < 2 ^ w ∧ op + oldOut.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list hp mH' * Assn.list xp mXoff * Assn.list lp L_comp * Assn.list hcp hitCore * Assn.list op oldOut
  post := fun (mH', mXoff, L_comp, hitCore, _oldOut) args ret =>
    ⨆ (hp : ℕ) (xp : ℕ) (lp : ℕ) (hcp : ℕ) (op : ℕ),
    ⌜args = [hp, xp, lp, hcp, op, mH'.length] ∧ ret = 0⌝ *
      Assn.list hp mH' * Assn.list xp mXoff * Assn.list lp L_comp * Assn.list hcp hitCore *
      Assn.list op (flatStripVertMask mH'.length mH' mXoff L_comp hitCore)

theorem flatBuildStripVertMaskProc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatBuildStripVertMaskProc) :
    Meets w p f ((flatBuildStripVertMaskSpec w).withCost fun x _ => 80 * x.1.length + 50) := by
  sep_enter ⟨mH', mXoff, L_comp, hitCore, oldOut⟩ with
    hxlen hllen holen hcbound hhp hxp hlp hhcp hop hw
  sep_step -- c := 0
  let bit : ℕ → ℕ := fun v =>
    if mH'.getD v 0 ≠ 0 ∨ (mXoff.getD v 0 = 0 ∧ hitCore.getD (L_comp.getD v 0) 0 ≠ 0) then 1 else 0
  sep_for (fun v c_t =>
    ⟨[hp_1, xp, lp, hcp, op, mH'.length, c_t, v], v ≤ mH'.length, 70 * (mH'.length - v) + 10,
      [Assn.list hp_1 mH', Assn.list xp mXoff, Assn.list lp L_comp, Assn.list hcp hitCore,
       Assn.list op (flatWriteMaskPrefix bit oldOut v)]⟩) with c_t
  · have hplen := (flatWriteMaskPrefix_length bit oldOut v).trans holen
    have hHget : mH'[v]'(by wr_omega) = mH'.getD v 0 := (List.getD_eq_getElem _ _ _).symm
    have hXget : mXoff[v]'(by wr_omega) = mXoff.getD v 0 := (List.getD_eq_getElem _ _ _).symm
    have hLget : L_comp[v]'(by wr_omega) = L_comp.getD v 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step -- if mem[mH' + v]
    · have h1 : mH'.getD v 0 ≠ 0 := hHget ▸ hcond
      have hb : bit v = 1 := by simp only [bit]; split_ifs <;> first | rfl | exact absurd (Or.inl h1) ‹_›
      simp only [flatWriteMaskPrefix, hb]; sep_run
    · sep_step -- if mem[mXoff + v] == 0
      · have hc_lt : L_comp.getD v 0 < hitCore.length := hcbound v hhi (hXget ▸ hcond_1)
        sep_step -- c := mem[L_comp + v]
        rw [hLget]
        have hHCget : hitCore[L_comp.getD v 0]'hc_lt = hitCore.getD (L_comp.getD v 0) 0 := (List.getD_eq_getElem _ _ _).symm
        sep_step -- if mem[hitCore + c]
        · have hok : mH'.getD v 0 ≠ 0 ∨ (mXoff.getD v 0 = 0 ∧ hitCore.getD (L_comp.getD v 0) 0 ≠ 0) :=
            Or.inr ⟨hXget ▸ hcond_1, hHCget ▸ hcond_2⟩
          have hb : bit v = 1 := by simp only [bit, hok, ↓reduceIte]
          simp only [flatWriteMaskPrefix, hb]; sep_run
        · have hno : ¬ (mH'.getD v 0 ≠ 0 ∨ (mXoff.getD v 0 = 0 ∧ hitCore.getD (L_comp.getD v 0) 0 ≠ 0)) := by
            rw [hHget, hXget, hHCget] at *; wr_omega
          have hb : bit v = 0 := by simp only [bit, hno, ↓reduceIte]
          simp only [flatWriteMaskPrefix, hb]; sep_run
      · have hno : ¬ (mH'.getD v 0 ≠ 0 ∨ (mXoff.getD v 0 = 0 ∧ hitCore.getD (L_comp.getD v 0) 0 ≠ 0)) := by
          rw [hHget, hXget] at *; wr_omega
        have hb : bit v = 0 := by simp only [bit, hno, ↓reduceIte]
        simp only [flatWriteMaskPrefix, hb]; sep_run
  · have heq : flatWriteMaskPrefix bit oldOut mH'.length =
        flatStripVertMask mH'.length mH' mXoff L_comp hitCore := by
      refine List.ext_getElem (by simp [flatWriteMaskPrefix_length, holen, flatStripVertMask]) fun i hi _ => ?_
      have hilt : i < mH'.length := by simpa [flatWriteMaskPrefix_length, holen] using hi
      rw [← List.getD_eq_getElem _ 0 hi, flatWriteMaskPrefix_getD bit oldOut hilt (le_of_eq holen.symm)]
      simp only [flatStripVertMask, List.getElem_ofFn, bit]
    rw [heq]; sep_run

/-- Fill `meOut` (`G.m` words) with `flatStripEdgeMask`. -/
wram_def flatBuildStripEdgeMaskProc (g, mTxE, mv, mBd, meOut) {
  m := mem[g + 1]
  u := 0
  v := 0
  for e in 0 .. m {
    if mem[mTxE + e] {
      mem[meOut + e] := 1
    } else {
      u := mem[g + 2 + e + e]
      v := mem[g + 2 + e + e + 1]
      if mem[mv + u] {
        if mem[mv + v] {
          if mem[mBd + u] == 0 {
            mem[meOut + e] := 1
          } else {
            if mem[mBd + v] == 0 {
              mem[meOut + e] := 1
            } else {
              mem[meOut + e] := 0
            }
          }
        } else {
          mem[meOut + e] := 0
        }
      } else {
        mem[meOut + e] := 0
      }
    }
  }
  return 0
}

def flatBuildStripEdgeMaskSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (G, mTxE, mv, mBd, oldOut) args =>
    ⨆ (g : ℕ) (ep : ℕ) (vp : ℕ) (bp : ℕ) (op : ℕ),
    ⌜args = [g, ep, vp, bp, op] ∧ G.IsValid ∧
      mTxE.length = G.m ∧ mv.length = G.n ∧ mBd.length = G.n ∧ oldOut.length = G.m ∧
      g + G.encode.length < 2 ^ w ∧ ep + G.m < 2 ^ w ∧ vp + G.n < 2 ^ w ∧
      bp + G.n < 2 ^ w ∧ op + G.m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list g G.encode * Assn.list ep mTxE * Assn.list vp mv * Assn.list bp mBd * Assn.list op oldOut
  post := fun (G, mTxE, mv, mBd, _oldOut) args ret =>
    ⨆ (g : ℕ) (ep : ℕ) (vp : ℕ) (bp : ℕ) (op : ℕ),
    ⌜args = [g, ep, vp, bp, op] ∧ ret = 0⌝ *
      Assn.list g G.encode * Assn.list ep mTxE * Assn.list vp mv * Assn.list bp mBd *
      Assn.list op (flatStripEdgeMask G mTxE mv mBd)

theorem flatBuildStripEdgeMaskProc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatBuildStripEdgeMaskProc) :
    Meets w p f ((flatBuildStripEdgeMaskSpec w).withCost fun x _ => 100 * x.1.m + 60) := by
  sep_enter ⟨G, mTxE, mv, mBd, oldOut⟩ with hG heLen hvLen hbLen hoLen hgfit hep hvp hbp hop hw
  have hGenc_len : G.encode.length = 2 + (G.m + G.m) := graph_encode_len G
  sep_apply graph_encode_split' g G
  sep_step; sep_step; sep_step
  let bit : ℕ → ℕ := fun e =>
    let pair := G.edges.getD e (0, 0)
    if mTxE.getD e 0 ≠ 0 ∨ (mv.getD pair.1 0 ≠ 0 ∧ mv.getD pair.2 0 ≠ 0 ∧
      (mBd.getD pair.1 0 = 0 ∨ mBd.getD pair.2 0 = 0)) then 1 else 0
  sep_for (fun e (t : ℕ × ℕ) =>
    ⟨[g, ep, vp, bp, op, G.m, t.1, t.2, e], e ≤ G.m, 90 * (G.m - e) + 10,
      [g ↦ G.n, g + 1 ↦ G.m, Assn.list (g + 2) (edgeCells G.edges),
       Assn.list ep mTxE, Assn.list vp mv, Assn.list bp mBd,
       Assn.list op (flatWriteMaskPrefix bit oldOut e)]⟩) with ⟨u_t, v_t⟩
  · have hplen := (flatWriteMaskPrefix_length bit oldOut e).trans hoLen
    have hedge_cells_len : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
    have hlt_e := hG (G.edges.getD e (0, 0)) (by rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi)
    have hte_get : mTxE[e]'(by wr_omega) = mTxE.getD e 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step -- if mem[mTxE + e]
    · have h1 : mTxE.getD e 0 ≠ 0 := hte_get ▸ hcond
      have hb : bit e = 1 := by simp only [bit]; split_ifs <;> first | rfl | exact absurd (Or.inl h1) ‹_›
      simp only [flatWriteMaskPrefix, hb]; sep_run
    · sep_step; sep_step
      obtain ⟨he1, he2⟩ := edgeCells_getElem_pair G hhi
      have hu_eq : u = (G.edges.getD e (0, 0)).1 := hu.trans he1
      have hv_eq : v = (G.edges.getD e (0, 0)).2 := hv.trans he2
      subst hu_eq hv_eq
      have hvu : mv[(G.edges.getD e (0, 0)).1]'(by wr_omega) = mv.getD (G.edges.getD e (0, 0)).1 0 := (List.getD_eq_getElem _ _ _).symm
      have hvv : mv[(G.edges.getD e (0, 0)).2]'(by wr_omega) = mv.getD (G.edges.getD e (0, 0)).2 0 := (List.getD_eq_getElem _ _ _).symm
      have hbu : mBd[(G.edges.getD e (0, 0)).1]'(by wr_omega) = mBd.getD (G.edges.getD e (0, 0)).1 0 := (List.getD_eq_getElem _ _ _).symm
      have hbv : mBd[(G.edges.getD e (0, 0)).2]'(by wr_omega) = mBd.getD (G.edges.getD e (0, 0)).2 0 := (List.getD_eq_getElem _ _ _).symm
      sep_step -- if mem[mv + u]
      · sep_step -- if mem[mv + v]
        · sep_step -- if mem[mBd + u] == 0
          · have hok : mTxE.getD e 0 ≠ 0 ∨ (mv.getD (G.edges.getD e (0, 0)).1 0 ≠ 0 ∧
                mv.getD (G.edges.getD e (0, 0)).2 0 ≠ 0 ∧
                (mBd.getD (G.edges.getD e (0, 0)).1 0 = 0 ∨ mBd.getD (G.edges.getD e (0, 0)).2 0 = 0)) :=
              Or.inr ⟨hvu ▸ hcond_1, hvv ▸ hcond_2, Or.inl (hbu ▸ hcond_3)⟩
            have hb : bit e = 1 := by simp only [bit, hok, ↓reduceIte]
            simp only [flatWriteMaskPrefix, hb]; sep_run
          · sep_step -- if mem[mBd + v] == 0
            · have hok : mTxE.getD e 0 ≠ 0 ∨ (mv.getD (G.edges.getD e (0, 0)).1 0 ≠ 0 ∧
                  mv.getD (G.edges.getD e (0, 0)).2 0 ≠ 0 ∧
                  (mBd.getD (G.edges.getD e (0, 0)).1 0 = 0 ∨ mBd.getD (G.edges.getD e (0, 0)).2 0 = 0)) :=
                Or.inr ⟨hvu ▸ hcond_1, hvv ▸ hcond_2, Or.inr (hbv ▸ hcond_4)⟩
              have hb : bit e = 1 := by simp only [bit, hok, ↓reduceIte]
              simp only [flatWriteMaskPrefix, hb]; sep_run
            · have hno : ¬ (mTxE.getD e 0 ≠ 0 ∨ (mv.getD (G.edges.getD e (0, 0)).1 0 ≠ 0 ∧
                  mv.getD (G.edges.getD e (0, 0)).2 0 ≠ 0 ∧
                  (mBd.getD (G.edges.getD e (0, 0)).1 0 = 0 ∨ mBd.getD (G.edges.getD e (0, 0)).2 0 = 0))) := by
                rw [hte_get, hbu, hbv] at *; wr_omega
              have hb : bit e = 0 := by simp only [bit, hno, ↓reduceIte]
              simp only [flatWriteMaskPrefix, hb]; sep_run
        · have hno : ¬ (mTxE.getD e 0 ≠ 0 ∨ (mv.getD (G.edges.getD e (0, 0)).1 0 ≠ 0 ∧
              mv.getD (G.edges.getD e (0, 0)).2 0 ≠ 0 ∧
              (mBd.getD (G.edges.getD e (0, 0)).1 0 = 0 ∨ mBd.getD (G.edges.getD e (0, 0)).2 0 = 0))) := by
            rw [hte_get, hvv] at *; wr_omega
          have hb : bit e = 0 := by simp only [bit, hno, ↓reduceIte]
          simp only [flatWriteMaskPrefix, hb]; sep_run
      · have hno : ¬ (mTxE.getD e 0 ≠ 0 ∨ (mv.getD (G.edges.getD e (0, 0)).1 0 ≠ 0 ∧
            mv.getD (G.edges.getD e (0, 0)).2 0 ≠ 0 ∧
            (mBd.getD (G.edges.getD e (0, 0)).1 0 = 0 ∨ mBd.getD (G.edges.getD e (0, 0)).2 0 = 0))) := by
          rw [hte_get, hvu] at *; wr_omega
        have hb : bit e = 0 := by simp only [bit, hno, ↓reduceIte]
        simp only [flatWriteMaskPrefix, hb]; sep_run
  · sep_apply (graph_encode_split' g G).symm
    have heq : flatWriteMaskPrefix bit oldOut G.m = flatStripEdgeMask G mTxE mv mBd := by
      refine List.ext_getElem (by simp [flatWriteMaskPrefix_length, hoLen, flatStripEdgeMask]) fun i hi _ => ?_
      have hilt : i < G.m := by simpa [flatWriteMaskPrefix_length, hoLen] using hi
      rw [← List.getD_eq_getElem _ 0 hi, flatWriteMaskPrefix_getD bit oldOut hilt (le_of_eq hoLen.symm)]
      simp only [flatStripEdgeMask, List.getElem_ofFn, bit]
    rw [heq]; sep_run

/-! ## 8. `flatBuildStripSoc` -/

/-- Build `(stripRenumberedSociety G M_V M_E XQ YQ).encode` at `socOut` together with `origV` and
`origE`, returning the society encoding length. -/
wram_def flatBuildStripSoc (vertMapP edgeSubP copyP mapListP : ℕ)
    (g, mv, me, xqPtr, xqLen, yqPtr, yqLen, outG, newId, origV, origE, socOut) {
  n := mem[g]
  nv := vertMapP(mv, n, newId, origV)
  mc := edgeSubP(g, me, newId, outG, origE)
  mem[outG] := nv
  mem[outG + 1] := mc
  gLen := 2 + mc + mc
  unused := copyP(outG, socOut, gLen)
  mem[socOut + gLen] := xqLen + yqLen
  unused := mapListP(xqPtr, xqLen, newId, socOut + gLen + 1)
  unused := mapListP(yqPtr, yqLen, newId, socOut + gLen + 1 + xqLen)
  return gLen + 1 + xqLen + yqLen
}

def flatBuildStripSocSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (G, M_V, M_E, XQ, YQ) args =>
    ⨆ (g : ℕ) (mvp : ℕ) (mep : ℕ) (xp : ℕ) (yp : ℕ)
      (outG : ℕ) (nid : ℕ) (ov : ℕ) (oe : ℕ) (soc : ℕ),
    ⌜args = [g, mvp, mep, xp, XQ.length, yp, YQ.length, outG, nid, ov, oe, soc] ∧ G.IsValid ∧
      M_V.length = G.n ∧ M_E.length = G.m ∧
      (∀ e < G.m, M_E.getD e 0 ≠ 0 →
        M_V.getD (G.edges.getD e (0, 0)).1 0 ≠ 0 ∧ M_V.getD (G.edges.getD e (0, 0)).2 0 ≠ 0) ∧
      (∀ v ∈ XQ ++ YQ, v < G.n ∧ M_V.getD v 0 ≠ 0) ∧
      g + G.encode.length < 2 ^ w ∧ mvp + G.n < 2 ^ w ∧ mep + G.m < 2 ^ w ∧
      xp + XQ.length < 2 ^ w ∧ yp + YQ.length < 2 ^ w ∧
      outG + 2 + (G.m + G.m) < 2 ^ w ∧ nid + G.n < 2 ^ w ∧ ov + G.n < 2 ^ w ∧ oe + G.m < 2 ^ w ∧
      soc + 3 + (G.m + G.m) + XQ.length + YQ.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list g G.encode * Assn.list mvp M_V * Assn.list mep M_E *
      Assn.list xp XQ * Assn.list yp YQ *
      Assn.free outG (2 + (G.m + G.m)) * Assn.free nid G.n *
      Assn.free ov G.n * Assn.free oe G.m *
      Assn.free soc (3 + (G.m + G.m) + XQ.length + YQ.length)
  post := fun (G, M_V, M_E, XQ, YQ) args ret =>
    ⨆ (g : ℕ) (mvp : ℕ) (mep : ℕ) (xp : ℕ) (yp : ℕ)
      (outG : ℕ) (nid : ℕ) (ov : ℕ) (oe : ℕ) (soc : ℕ),
    let S_st := stripRenumberedSociety G M_V M_E XQ YQ
    let origV := subOrigV G.n (markPred M_V)
    let origE := maskOrigE G M_E
    ⌜args = [g, mvp, mep, xp, XQ.length, yp, YQ.length, outG, nid, ov, oe, soc] ∧
      ret = S_st.encode.length⌝ *
      Assn.list g G.encode * Assn.list mvp M_V * Assn.list mep M_E *
      Assn.list xp XQ * Assn.list yp YQ *
      Assn.block outG (2 + (G.m + G.m)) * Assn.block nid G.n *
      Assn.list ov origV * Assn.block (ov + origV.length) (G.n - origV.length) *
      Assn.list oe origE * Assn.block (oe + origE.length) (G.m - origE.length) *
      Assn.list soc S_st.encode *
      Assn.block (soc + S_st.encode.length) (3 + (G.m + G.m) + XQ.length + YQ.length - S_st.encode.length)

theorem flatBuildStripSoc_meets {w : ℕ} {p : Program}
    {f vertMapP edgeSubP copyP mapListP : ℕ}
    (hp : p.procs[f]? = some (flatBuildStripSoc vertMapP edgeSubP copyP mapListP))
    (hvm : Meets w p vertMapP ((flatBuildVertMapSpec w).withCost fun x _ => 60 * x.1.length + 40))
    (hes : Meets w p edgeSubP ((flatBuildEdgeSubSpec w).withCost fun x _ => 90 * x.1.m + 60))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hmap : Meets w p mapListP ((flatEmitMappedListSpec w).withCost fun x _ => 50 * x.1.length + 40)) :
    Meets w p f ((flatBuildStripSocSpec w).withCost fun (G, _, _, XQ, YQ) _ =>
      60 * G.n + 140 * G.m + 50 * (XQ.length + YQ.length) + 500) := by
  sep_enter ⟨G, M_V, M_E, XQ, YQ⟩ with
    hG hMV hME hclosed hXY hgfit hmvp hmep hxp hyp hout hnid hov hoe hsoc hw
  have hGenc_len : G.encode.length = 2 + (G.m + G.m) := graph_encode_len G
  have hG0 : G.encode[0]'(by wr_omega) = G.n := rfl
  sep_step; rw [hG0] at hn; subst hn
  have hnid_init : Assn.free nid G.n = Assn.list nid (List.replicate G.n 0) := rfl
  have hov_init : Assn.free ov G.n = Assn.list ov (List.replicate G.n 0) := rfl
  have hoe_init : Assn.free oe G.m = Assn.list oe (List.replicate G.m 0) := rfl
  have hout_split : Assn.free outG (2 + (G.m + G.m)) =
      (outG ↦ 0) * (outG + 1 ↦ 0) * Assn.list (outG + 2) (List.replicate (G.m + G.m) 0) := by
    change Assn.list outG (List.replicate (2 + (G.m + G.m)) 0) = _
    rw [show 2 + (G.m + G.m) = 1 + 1 + (G.m + G.m) by wr_omega,
      List.replicate_add, List.replicate_add, Assn.list_append, Assn.list_append]
    simp only [List.replicate_one, Assn.list_cons, Assn.list_nil, mul_one,
      List.length_append, Nat.add_assoc]
    ac_rfl
  sep_apply hnid_init
  sep_apply hov_init
  sep_apply hoe_init
  sep_apply hout_split
  sep_step from (M_V, List.replicate G.n 0, List.replicate G.n 0) -- nv := vertMapP(...)
  rw [hMV]
  wr_set newIdL := flatVertNewIdPrefix M_V (List.replicate G.n 0) G.n
  wr_set origV := subOrigV G.n (markPred M_V)
  have hnidL_len : newIdL.length = G.n := by simp [newIdL, flatVertNewIdPrefix_length]
  have hov_le : origV.length ≤ G.n := subOrigV_length_le G.n (markPred M_V)
  sep_step from (G, M_E, newIdL, List.replicate (G.m + G.m) 0, List.replicate G.m 0) -- mc := edgeSubP(...)
  wr_set origE := maskOrigE G M_E
  have hoe_le : origE.length ≤ G.m := maskOrigE_length_le G M_E
  sep_step -- mem[outG] := nv
  sep_step -- mem[outG + 1] := mc
  sep_step -- gLen := 2 + mc + mc
  rw [hMV] at hnv; subst hnv hmc
  -- Show the emitted graph at `outG` equals `(maskSubGraph G M_V M_E).encode`!
  wr_set G_st := maskSubGraph G M_V M_E
  have hGst_edges : origE.map (fun e => (newIdL.getD (G.edges.getD e (0, 0)).1 0, newIdL.getD (G.edges.getD e (0, 0)).2 0)) =
      G_st.edges := by
    refine List.map_congr_left fun e he => ?_
    rw [show origE = maskOrigE G M_E from rfl, maskOrigE, List.mem_filter, List.mem_range, decide_eq_true_eq] at he
    have hlt := hG (G.edges.getD e (0, 0)) (by rw [List.getD_eq_getElem _ _ he.1]; exact List.getElem_mem he.1)
    obtain ⟨h1m, h2m⟩ := hclosed e he.1 he.2
    simp only [Prod.mk.injEq]
    exact ⟨flatVertNewIdPrefix_getD M_V (List.replicate G.n 0) hlt.1 (by simp) h1m,
           flatVertNewIdPrefix_getD M_V (List.replicate G.n 0) hlt.2 (by simp) h2m⟩
  have hGst_enc_join : (outG ↦ origV.length) * (outG + 1 ↦ origE.length) *
      Assn.list (outG + 2) (edgeCells (origE.map fun e => (newIdL.getD (G.edges.getD e (0, 0)).1 0, newIdL.getD (G.edges.getD e (0, 0)).2 0))) =
      Assn.list outG G_st.encode := by
    rw [hGst_edges, graph_encode_split' outG G_st, maskSubGraph_m]; rfl
  sep_apply hGst_enc_join
  have hGst_enc_len : G_st.encode.length = 2 + (origE.length + origE.length) := by
    have := graph_encode_len G_st; rw [maskSubGraph_m] at this; wr_omega
  -- Split `soc` free buffer into `[G_st.encode.length, 1, XQ.length, YQ.length, rem]`
  have hsoc_eq : 3 + (G.m + G.m) + XQ.length + YQ.length =
      G_st.encode.length + (1 + (XQ.length + (YQ.length + (G.m + G.m - (origE.length + origE.length))))) := by wr_omega
  have hfree_sp : ∀ a k1 k2, Assn.free a (k1 + k2) = Assn.free a k1 * Assn.free (a + k1) k2 := fun a k1 k2 => by
    simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]
  sep_apply (congrArg (Assn.free soc) hsoc_eq)
  sep_apply hfree_sp soc G_st.encode.length _
  sep_apply hfree_sp (soc + G_st.encode.length) 1 _
  sep_apply hfree_sp (soc + G_st.encode.length + 1) XQ.length _
  sep_apply hfree_sp (soc + G_st.encode.length + 1 + XQ.length) YQ.length _
  have hsoc1 : Assn.free (soc + G_st.encode.length) 1 = (soc + G_st.encode.length ↦ 0) := by
    simp [Assn.free]
  sep_apply hsoc1
  have hsocG_init : Assn.free soc G_st.encode.length = Assn.list soc (List.replicate G_st.encode.length 0) := rfl
  have hsocX_init : Assn.free (soc + G_st.encode.length + 1) XQ.length =
      Assn.list (soc + G_st.encode.length + 1) (List.replicate XQ.length 0) := rfl
  have hsocY_init : Assn.free (soc + G_st.encode.length + 1 + XQ.length) YQ.length =
      Assn.list (soc + G_st.encode.length + 1 + XQ.length) (List.replicate YQ.length 0) := rfl
  sep_apply hsocG_init
  sep_apply hsocX_init
  sep_apply hsocY_init
  have hX_lt : ∀ v ∈ XQ, v < newIdL.length := fun v hv => hnidL_len.symm ▸ (hXY v (List.mem_append_left YQ hv)).1
  have hY_lt : ∀ v ∈ YQ, v < newIdL.length := fun v hv => hnidL_len.symm ▸ (hXY v (List.mem_append_right XQ hv)).1
  sep_step from (G_st.encode, List.replicate G_st.encode.length 0) -- copyP
  sep_step -- mem[socOut + gLen] := xqLen + yqLen
  sep_step from (XQ, newIdL, List.replicate XQ.length 0) -- mapListP XQ
  sep_step from (YQ, newIdL, List.replicate YQ.length 0) -- mapListP YQ
  -- Identify mapped `XQ ++ YQ` with `(stripRenumberedSociety G M_V M_E XQ YQ).sites`
  have hXmap : XQ.map (fun v => newIdL.getD v 0) = XQ.map (subNewId (markPred M_V)) :=
    List.map_congr_left fun v hv => by
      obtain ⟨hlt, hm⟩ := hXY v (List.mem_append_left YQ hv)
      exact flatVertNewIdPrefix_getD M_V (List.replicate G.n 0) hlt (by simp) hm
  have hYmap : YQ.map (fun v => newIdL.getD v 0) = YQ.map (subNewId (markPred M_V)) :=
    List.map_congr_left fun v hv => by
      obtain ⟨hlt, hm⟩ := hXY v (List.mem_append_right XQ hv)
      exact flatVertNewIdPrefix_getD M_V (List.replicate G.n 0) hlt (by simp) hm
  wr_set S_st := stripRenumberedSociety G M_V M_E XQ YQ
  have hSst_enc_len : S_st.encode.length = G_st.encode.length + 1 + XQ.length + YQ.length := by
    simp only [S_st, G_st, Society.encode, encList, stripRenumberedSociety, List.length_append,
      List.length_cons, List.length_map]; wr_omega
  have hSst_join : Assn.list soc G_st.encode *
      (soc + G_st.encode.length ↦ XQ.length + YQ.length) *
      Assn.list (soc + G_st.encode.length + 1) (XQ.map fun v => newIdL.getD v 0) *
      Assn.list (soc + G_st.encode.length + 1 + XQ.length) (YQ.map fun v => newIdL.getD v 0) =
      Assn.list soc S_st.encode := by
    rw [hXmap, hYmap]
    have henc : S_st.encode = G_st.encode ++ (XQ.length + YQ.length) ::
        (XQ.map (subNewId (markPred M_V)) ++ YQ.map (subNewId (markPred M_V))) := by
      simp [S_st, G_st, Society.encode, encList, stripRenumberedSociety, List.map_append]
    rw [henc, Assn.list_append, Assn.list_cons, Assn.list_append, List.length_map]
    ac_rfl
  sep_apply hSst_join
  -- Collapse scratch buffers to blocks
  have hout_blk : Assn.list outG G_st.encode *
      Assn.list (outG + 2 + (origE.length + origE.length))
        ((List.replicate (G.m + G.m) 0).drop (origE.length + origE.length)) ≤
      Assn.block outG (2 + (G.m + G.m)) := by
    have hadd : outG + (2 + (origE.length + origE.length)) = outG + 2 + (origE.length + origE.length) := by wr_omega
    calc _ ≤ Assn.block outG (2 + (origE.length + origE.length)) *
          Assn.block (outG + (2 + (origE.length + origE.length))) (G.m + G.m - (origE.length + origE.length)) := by
            rw [hadd]
            exact Assn.mul_le_mul_of_le (Assn.list_le_block hGst_enc_len) (Assn.list_le_block (by simp))
      _ = Assn.block outG (2 + (G.m + G.m)) := by rw [← Assn.block_add]; congr 1; wr_omega
  sep_apply hout_blk
  sep_apply (Assn.list_le_block hnidL_len)
  sep_apply (Assn.list_le_block (a := ov + origV.length) (n := G.n - origV.length)
    (l := (List.replicate G.n 0).drop origV.length) (by simp))
  sep_apply (Assn.list_le_block (a := oe + origE.length) (n := G.m - origE.length)
    (l := (List.replicate G.m 0).drop origE.length) (by simp))
  have hsoc_rem : Assn.free (soc + G_st.encode.length + 1 + XQ.length + YQ.length)
      (G.m + G.m - (origE.length + origE.length)) ≤
      Assn.block (soc + S_st.encode.length) (3 + (G.m + G.m) + XQ.length + YQ.length - S_st.encode.length) := by
    have ha : soc + G_st.encode.length + 1 + XQ.length + YQ.length = soc + S_st.encode.length := by wr_omega
    have hb : G.m + G.m - (origE.length + origE.length) = 3 + (G.m + G.m) + XQ.length + YQ.length - S_st.encode.length := by wr_omega
    rw [ha, hb]; exact Assn.list_le_block List.length_replicate
  sep_apply hsoc_rem
  have hret_eq : gLen + 1 + XQ.length + YQ.length = (stripRenumberedSociety G M_V M_E XQ YQ).encode.length := by
    change gLen + 1 + XQ.length + YQ.length = S_st.encode.length; wr_omega
  sep_run
  all_goals first | exact hret_eq | wr_omega

/-! ## 9. Bundled deterministic module for strip helpers -/

def flatStripHelpersMod : Module String :=
  ⟨[("flat_sh_vert_map", fun _ => flatBuildVertMap),
    ("flat_sh_edge_sub", fun _ => flatBuildEdgeSub),
    ("flat_sh_emit_mapped", fun _ => flatEmitMappedList),
    ("flat_sh_copy", fun _ => copy),
    ("flat_sh_build_soc", fun idx => flatBuildStripSoc
      (idx "flat_sh_vert_map") (idx "flat_sh_edge_sub")
      (idx "flat_sh_copy") (idx "flat_sh_emit_mapped")),
    ("flat_sh_find_pos", fun _ => flatFindPos),
    ("flat_sh_copy_slice", fun _ => copySlice),
    ("flat_sh_extract_bank", fun idx => flatExtractBankSlice
      (idx "flat_sh_find_pos") (idx "flat_sh_copy_slice")),
    ("flat_sh_check_chords", fun _ => flatCheckChords),
    ("flat_sh_scan_comp_range", fun _ => flatScanCompRange),
    ("flat_sh_check_comps", fun idx => flatCheckComps (idx "flat_sh_scan_comp_range")),
    ("flat_sh_build_vert_mask", fun _ => flatBuildStripVertMaskProc),
    ("flat_sh_build_edge_mask", fun _ => flatBuildStripEdgeMaskProc)]⟩

theorem flatStripHelpersMod_deterministic :
    flatStripHelpersMod.NoRand ∧ flatStripHelpersMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [flatStripHelpersMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [flatBuildVertMap, flatBuildEdgeSub, flatEmitMappedList, copy, flatBuildStripSoc,
        flatFindPos, copySlice, flatExtractBankSlice, flatCheckChords, flatScanCompRange,
        flatCheckComps, flatBuildStripVertMaskProc, flatBuildStripEdgeMaskProc,
        forRange, forUp, Stmt.NoRand]
  · decide

end

end MinorDecomp.Wall

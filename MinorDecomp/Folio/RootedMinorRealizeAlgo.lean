module

public import MinorDecomp.Folio.GenericToTableAlgo
public import MinorDecomp.Society.CompactAlgoLoop
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Operation 1 End-to-End Realizer (`RootedMinorRealizeAlgo`)

Combines `gfGenRowTable`, `buildNamedAdjMatProg`, `extractFolioVecProg`, and a bump-allocator
version of `findRealizingGraphProg` (`findRealizingGraphBumpProg`, which needs NO knowledge of the
existential `[KPS, Lemma 6.13]` order bound `B` at run time) into one unified bump-allocator
procedure `realizeFromSrcProg`:

- `srcMode = 0`: from `encodeConcreteRows rows` (value-mode rows branch)
- `srcMode = 1`: from `encodeFolioTable entries` (model-mode folio table)
- `srcMode = 2`: all-1 presence vector (generic folio / value-mode clique certificate)
- `checkAdj = 0`: preserves detail-`d` folio (component replacement in Lemma 14.1)
- `checkAdj = 1`: preserves both detail-`d` folio and named adjacencies (`graphEntry` at `d = 0`)
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: `buildNamedAdjEdgesProg` and `buildNamedAdjMatProg` -/

/-- Pure prefix of the named-adjacency matrix after scanning the first `k` edges of `G`. -/
def namedAdjPrefix (G : Graph) (X : List ℕ) (k : ℕ) : List ℕ :=
  flatBoolMat X.length fun i j =>
    (X.getD i 0 != X.getD j 0) &&
    (G.edges.take k).any fun e =>
      (e.1 == X.getD i 0 && e.2 == X.getD j 0) || (e.1 == X.getD j 0 && e.2 == X.getD i 0)

private lemma namedAdjPrefix_length (G : Graph) (X : List ℕ) (k : ℕ) :
    (namedAdjPrefix G X k).length = X.length * X.length :=
  flatBoolMat_length X.length _

private lemma namedAdjPrefix_zero (G : Graph) (X : List ℕ) :
    namedAdjPrefix G X 0 = List.replicate (X.length * X.length) 0 := by
  apply List.ext_getElem (by rw [namedAdjPrefix_length, List.length_replicate])
  intro idx hidx _
  rw [List.getElem_replicate]
  have h1 : idx < X.length * X.length := by rwa [namedAdjPrefix_length] at hidx
  have ha_pos : 0 < X.length := by
    by_contra h0; simp [show X.length = 0 by wr_omega] at h1
  have hi : idx / X.length < X.length := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hj : idx % X.length < X.length := Nat.mod_lt _ ha_pos
  have hidx_eq : idx / X.length * X.length + idx % X.length = idx := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod idx X.length
  have hget := flatBoolMat_getElem X.length (fun i j =>
    (X.getD i 0 != X.getD j 0) &&
    (G.edges.take 0).any fun e =>
      (e.1 == X.getD i 0 && e.2 == X.getD j 0) || (e.1 == X.getD j 0 && e.2 == X.getD i 0)) hi hj
  rw [← List.getD_eq_getElem _ 0 hidx, ← hidx_eq,
    List.getD_eq_getElem _ 0 (by rw [namedAdjPrefix_length]; wr_nlinarith)]
  simpa [namedAdjPrefix] using hget

private lemma namedAdjPrefix_full (G : Graph) (X : List ℕ) :
    namedAdjPrefix G X G.m = flatBoolMat X.length (fun i j => folioAdjBool G (X.getD i 0) (X.getD j 0)) := by
  unfold namedAdjPrefix folioAdjBool
  rw [show G.edges.take G.m = G.edges from List.take_length]

private lemma namedAdjPrefix_succ_set {G : Graph} {X : List ℕ} (hnd : X.Nodup)
    {k : ℕ} (hk : k < G.m)
    (he_ne : (G.edges[k]'hk).1 ≠ (G.edges[k]'hk).2)
    {iu iv : ℕ} (hiu : iu < X.length) (hiv : iv < X.length)
    (hXu : X.getD iu 0 = (G.edges[k]'hk).1) (hXv : X.getD iv 0 = (G.edges[k]'hk).2) :
    ((namedAdjPrefix G X k).set (iu * X.length + iv) 1).set (iv * X.length + iu) 1 =
      namedAdjPrefix G X (k + 1) := by
  apply List.ext_getElem (by simp [namedAdjPrefix_length])
  intro idx hidx _
  have h1 : idx < X.length * X.length := by simpa [namedAdjPrefix_length] using hidx
  have ha_pos : 0 < X.length := by wr_omega
  wr_set i := idx / X.length
  wr_set j := idx % X.length
  have hi : i < X.length := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hj : j < X.length := Nat.mod_lt _ ha_pos
  have hij_eq : i * X.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx X.length
  have huniq : ∀ p q, p < X.length → q < X.length → (p * X.length + q = idx ↔ p = i ∧ q = j) := fun p q hp hq => by
    constructor
    · intro heq
      have h1' : (p * X.length + q) / X.length = p := by
        rw [Nat.mul_comm, Nat.mul_add_div ha_pos, Nat.div_eq_of_lt hq, Nat.add_zero]
      have h2' : (p * X.length + q) % X.length = q := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
      exact ⟨by rw [← h1', heq], by rw [← h2', heq]⟩
    · rintro ⟨rfl, rfl⟩; exact hij_eq
  have hget_rhs : (namedAdjPrefix G X (k + 1))[idx]'(by rw [namedAdjPrefix_length]; exact h1) =
      if ((X.getD i 0 != X.getD j 0) &&
        (G.edges.take (k + 1)).any fun e =>
          (e.1 == X.getD i 0 && e.2 == X.getD j 0) || (e.1 == X.getD j 0 && e.2 == X.getD i 0)) then 1 else 0 := by
    rw [← List.getD_eq_getElem _ 0 (by rw [namedAdjPrefix_length]; exact h1), ← hij_eq,
      List.getD_eq_getElem _ 0 (by rw [namedAdjPrefix_length]; wr_nlinarith)]
    exact flatBoolMat_getElem X.length _ hi hj
  have hget_lhs : (namedAdjPrefix G X k)[idx]'(by rw [namedAdjPrefix_length]; exact h1) =
      if ((X.getD i 0 != X.getD j 0) &&
        (G.edges.take k).any fun e =>
          (e.1 == X.getD i 0 && e.2 == X.getD j 0) || (e.1 == X.getD j 0 && e.2 == X.getD i 0)) then 1 else 0 := by
    rw [← List.getD_eq_getElem _ 0 (by rw [namedAdjPrefix_length]; exact h1), ← hij_eq,
      List.getD_eq_getElem _ 0 (by rw [namedAdjPrefix_length]; wr_nlinarith)]
    exact flatBoolMat_getElem X.length _ hi hj
  change (((namedAdjPrefix G X k).set (iu * X.length + iv) 1).set (iv * X.length + iu) 1)[idx]'hidx = _
  rw [hget_rhs, List.take_succ_eq_append_getElem hk, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  by_cases hA : iv * X.length + iu = idx
  · simp only [List.getElem_set, hA, ↓reduceIte]
    obtain ⟨rfl, rfl⟩ := (huniq iv iu hiv hiu).mp hA
    rw [hXu, hXv]; simp [he_ne.symm, bne]
  · rw [List.getElem_set_ne hA]
    by_cases hB : iu * X.length + iv = idx
    · simp only [List.getElem_set, hB, ↓reduceIte]
      obtain ⟨rfl, rfl⟩ := (huniq iu iv hiu hiv).mp hB
      rw [hXu, hXv]; simp [he_ne, bne]
    · rw [List.getElem_set_ne hB, hget_lhs]
      have hne_pair : ¬((G.edges[k]'hk).1 = X.getD i 0 ∧ (G.edges[k]'hk).2 = X.getD j 0) ∧
          ¬((G.edges[k]'hk).1 = X.getD j 0 ∧ (G.edges[k]'hk).2 = X.getD i 0) := by
        constructor
        · rintro ⟨h1', h2'⟩
          have hu' : iu = i := injOn_getD_of_nodup hnd (Finset.mem_range.mpr hiu) (Finset.mem_range.mpr hi) (hXu.trans h1')
          have hv' : iv = j := injOn_getD_of_nodup hnd (Finset.mem_range.mpr hiv) (Finset.mem_range.mpr hj) (hXv.trans h2')
          exact hB ((huniq iu iv hiu hiv).mpr ⟨hu', hv'⟩)
        · rintro ⟨h1', h2'⟩
          have hu' : iu = j := injOn_getD_of_nodup hnd (Finset.mem_range.mpr hiu) (Finset.mem_range.mpr hj) (hXu.trans h1')
          have hv' : iv = i := injOn_getD_of_nodup hnd (Finset.mem_range.mpr hiv) (Finset.mem_range.mpr hi) (hXv.trans h2')
          exact hA ((huniq iv iu hiv hiu).mpr ⟨hv', hu'⟩)
      have hb_false : (((G.edges[k]'hk).1 == X.getD i 0 && (G.edges[k]'hk).2 == X.getD j 0) ||
          ((G.edges[k]'hk).1 == X.getD j 0 && (G.edges[k]'hk).2 == X.getD i 0)) = false := by
        rw [Bool.eq_false_iff]; intro h
        rcases Bool.or_eq_true_iff.mp h with h1' | h2'
        · exact hne_pair.1 ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1').1, beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1').2⟩
        · exact hne_pair.2 ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp h2').1, beq_iff_eq.mp (Bool.and_eq_true_iff.mp h2').2⟩
      rw [hb_false, Bool.or_false]

private lemma namedAdjPrefix_succ_skip {G : Graph} {X : List ℕ} {k : ℕ} (hk : k < G.m)
    (hskip : (G.edges[k]'hk).1 = (G.edges[k]'hk).2 ∨
      (G.edges[k]'hk).1 ∉ X ∨ (G.edges[k]'hk).2 ∉ X) :
    namedAdjPrefix G X (k + 1) = namedAdjPrefix G X k := by
  apply List.ext_getElem (by rw [namedAdjPrefix_length, namedAdjPrefix_length])
  intro idx hidx _
  have h1 : idx < X.length * X.length := by rwa [namedAdjPrefix_length] at hidx
  have ha_pos : 0 < X.length := by
    by_contra h0; simp [show X.length = 0 by wr_omega] at h1
  wr_set i := idx / X.length
  wr_set j := idx % X.length
  have hi : i < X.length := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hj : j < X.length := Nat.mod_lt _ ha_pos
  have hij_eq : i * X.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx X.length
  have hget1 : (namedAdjPrefix G X (k + 1))[idx]'hidx =
      if ((X.getD i 0 != X.getD j 0) &&
        (G.edges.take (k + 1)).any fun e =>
          (e.1 == X.getD i 0 && e.2 == X.getD j 0) || (e.1 == X.getD j 0 && e.2 == X.getD i 0)) then 1 else 0 := by
    rw [← List.getD_eq_getElem _ 0 hidx, ← hij_eq,
      List.getD_eq_getElem _ 0 (by rw [namedAdjPrefix_length]; wr_nlinarith)]
    exact flatBoolMat_getElem X.length _ hi hj
  have hget2 : (namedAdjPrefix G X k)[idx]'(by rw [namedAdjPrefix_length]; exact h1) =
      if ((X.getD i 0 != X.getD j 0) &&
        (G.edges.take k).any fun e =>
          (e.1 == X.getD i 0 && e.2 == X.getD j 0) || (e.1 == X.getD j 0 && e.2 == X.getD i 0)) then 1 else 0 := by
    rw [← List.getD_eq_getElem _ 0 (by rw [namedAdjPrefix_length]; exact h1), ← hij_eq,
      List.getD_eq_getElem _ 0 (by rw [namedAdjPrefix_length]; wr_nlinarith)]
    exact flatBoolMat_getElem X.length _ hi hj
  rw [hget1, hget2]
  have hXi : X.getD i 0 ∈ X := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hXj : X.getD j 0 ∈ X := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  rw [List.take_succ_eq_append_getElem hk, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  by_cases hne : X.getD i 0 = X.getD j 0
  · rw [hne]; simp
  · have hb_false : (((G.edges[k]'hk).1 == X.getD i 0 && (G.edges[k]'hk).2 == X.getD j 0) ||
        ((G.edges[k]'hk).1 == X.getD j 0 && (G.edges[k]'hk).2 == X.getD i 0)) = false := by
      rw [Bool.eq_false_iff]; intro h
      rcases Bool.or_eq_true_iff.mp h with h1' | h2'
      · have he1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1').1
        have he2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1').2
        rcases hskip with heq | hu | hv
        · exact hne (he1.symm.trans (heq.trans he2))
        · exact hu (he1 ▸ hXi)
        · exact hv (he2 ▸ hXj)
      · have he1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h2').1
        have he2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h2').2
        rcases hskip with heq | hu | hv
        · exact hne (he2.symm.trans (heq.symm.trans he1))
        · exact hu (he1 ▸ hXj)
        · exact hv (he2 ▸ hXi)
    rw [hb_false, Bool.or_false]

/-- Scans `G.edges` using pre-filled `xIdx[0..G.n-1]` to populate `adjOut[0..a*a-1]`. -/
wram_def buildNamedAdjEdgesProg (gPtr, a, xIdxPtr, adjOut) {
  gm := mem[gPtr + 1]
  e := 0
  while e < gm {
    u := mem[gPtr + 2 + e + e]
    v := mem[gPtr + 2 + e + e + 1]
    if u == v {
      skip
    } else {
      iu := mem[xIdxPtr + u]
      iv := mem[xIdxPtr + v]
      if iu < a {
        if iv < a {
          mem[adjOut + iu * a + iv] := 1
          mem[adjOut + iv * a + iu] := 1
        } else {
          skip
        }
      } else {
        skip
      }
    }
    e := e + 1
  }
  return 0
}

def buildNamedAdjEdgesSpec (w : ℕ) : Spec (Graph × List ℕ) where
  pre := fun (G, X) args => ⨆ (gPtr : ℕ) (xIdxPtr : ℕ) (adjOut : ℕ),
    ⌜args = [gPtr, X.length, xIdxPtr, adjOut] ∧
      G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
      gPtr + G.encode.length < 2 ^ w ∧
      xIdxPtr + G.n < 2 ^ w ∧
      adjOut + X.length * X.length < 2 ^ w ∧
      2 * G.m + 4 < 2 ^ w ∧ X.length * X.length + 4 < 2 ^ w⌝ *
    Assn.list gPtr G.encode *
    Assn.list xIdxPtr (initXIdxStep X G.n X.length) *
    Assn.list adjOut (List.replicate (X.length * X.length) 0)
  post := fun (G, X) args res => ⨆ (gPtr : ℕ) (xIdxPtr : ℕ) (adjOut : ℕ),
    ⌜args = [gPtr, X.length, xIdxPtr, adjOut] ∧ res = 0⌝ *
    Assn.list gPtr G.encode *
    Assn.list xIdxPtr (initXIdxStep X G.n X.length) *
    Assn.list adjOut (flatBoolMat X.length (fun i j => folioAdjBool G (X.getD i 0) (X.getD j 0)))

def buildNamedAdjEdgesCost (gm : ℕ) : ℕ := 90 * gm + 45

theorem buildNamedAdjEdges_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some buildNamedAdjEdgesProg) :
    Meets w prog f ((buildNamedAdjEdgesSpec w).withCost fun x _ => buildNamedAdjEdgesCost x.1.m) := by
  sep_enter ⟨G, X⟩ with hG hX_nd hX_lt hgW hxiW hadjW h2mW ha2W
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hxi_len : (initXIdxStep X G.n X.length).length = G.n := initXIdxStep_length X G.n X.length
  have hG_enc : G.encode.length = 2 + 2 * G.m := by simp [Graph.encode, encPairs, Graph.m]; wr_omega
  sep_apply Wram.list_encode_eq gPtr G
  sep_step -- gm := mem[gPtr + 1]
  sep_step -- e := 0
  sep_apply (show Assn.list adjOut (List.replicate (X.length * X.length) 0) =
      Assn.list adjOut (namedAdjPrefix G X 0) by rw [namedAdjPrefix_zero])
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let e := st.1; let u_ := st.2.1; let v_ := st.2.2.1; let iu_ := st.2.2.2.1; let iv_ := st.2.2.2.2
      ⟨[gPtr, X.length, xIdxPtr, adjOut, G.m, e, u_, v_, iu_, iv_],
       e ≤ G.m,
       85 * (G.m - e) + 20,
       [gPtr ↦ G.n, gPtr + 1 ↦ G.m, Assn.list (gPtr + 1 + 1) (edgeCells G.edges),
        Assn.list xIdxPtr (initXIdxStep X G.n X.length),
        Assn.list adjOut (namedAdjPrefix G X e)]⟩)
    (fun st => G.m - st.1)
    from (0, 0, 0, 0, 0)
    with ⟨e, u_, v_, iu_, iv_⟩
  · have he : e < G.m := by wr_omega
    have hec_len : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
    have he_mem : G.edges[e]'he ∈ G.edges := List.getElem_mem he
    have he_lt := hG _ he_mem
    have hU : (edgeCells G.edges)[e + e]'(by wr_omega) = (G.edges[e]'he).1 := by
      have := (edgeCells_getD (E := G.edges) he).1
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ he] at this; exact this
    have hV : (edgeCells G.edges)[e + e + 1]'(by wr_omega) = (G.edges[e]'he).2 := by
      have := (edgeCells_getD (E := G.edges) he).2
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ he] at this; exact this
    have hpref_len : (namedAdjPrefix G X e).length = X.length * X.length := namedAdjPrefix_length G X e
    sep_step -- u
    have hu_eq : u = (G.edges[e]'he).1 := by rw [‹u = _›]; exact hU
    subst hu_eq
    sep_step -- v
    have hv_eq : v = (G.edges[e]'he).2 := by rw [‹v = _›]; exact hV
    subst hv_eq
    sep_step -- if u == v
    · have heq : (G.edges[e]'he).1 = (G.edges[e]'he).2 := by wr_omega
      sep_step -- skip
      sep_apply (congrArg (Assn.list adjOut) (namedAdjPrefix_succ_skip he (Or.inl heq)).symm)
      sep_step -- e := e + 1
    · have hne : (G.edges[e]'he).1 ≠ (G.edges[e]'he).2 := by wr_omega
      sep_step -- seq_assoc
      sep_step -- iu
      have hiu_eq : iu = if (G.edges[e]'he).1 ∈ X then X.idxOf (G.edges[e]'he).1 else X.length := by
        rw [‹iu = _›, ← List.getD_eq_getElem _ 0 (by wr_omega), initXIdx_full hX_nd hX_lt he_lt.1]
      sep_step -- seq_assoc
      sep_step -- iv
      have hiv_eq : iv = if (G.edges[e]'he).2 ∈ X then X.idxOf (G.edges[e]'he).2 else X.length := by
        rw [‹iv = _›, ← List.getD_eq_getElem _ 0 (by wr_omega), initXIdx_full hX_nd hX_lt he_lt.2]
      sep_step -- if iu < a
      · have hu_in : (G.edges[e]'he).1 ∈ X := by
          by_contra hnot; simp only [hnot, ↓reduceIte] at hiu_eq; wr_omega
        simp only [hu_in, ↓reduceIte] at hiu_eq; subst hiu_eq
        sep_step -- if iv < a
        · have hv_in : (G.edges[e]'he).2 ∈ X := by
            by_contra hnot; simp only [hnot, ↓reduceIte] at hiv_eq; wr_omega
          simp only [hv_in, ↓reduceIte] at hiv_eq; subst hiv_eq
          have hiu_lt : X.idxOf (G.edges[e]'he).1 < X.length := List.idxOf_lt_length_of_mem hu_in
          have hiv_lt : X.idxOf (G.edges[e]'he).2 < X.length := List.idxOf_lt_length_of_mem hv_in
          have hmul1 : X.idxOf (G.edges[e]'he).1 * X.length + X.idxOf (G.edges[e]'he).2 < X.length * X.length := by wr_nlinarith
          have hmul2 : X.idxOf (G.edges[e]'he).2 * X.length + X.idxOf (G.edges[e]'he).1 < X.length * X.length := by wr_nlinarith
          sep_step -- seq_assoc
          sep_step -- mem[adjOut + iu * a + iv] := 1
          sep_step -- mem[adjOut + iv * a + iu] := 1
          sep_apply (congrArg (Assn.list adjOut) (namedAdjPrefix_succ_set hX_nd he hne hiu_lt hiv_lt
            (getD_idxOf_of_mem hu_in) (getD_idxOf_of_mem hv_in)))
          sep_step -- e := e + 1
        · have hv_not : (G.edges[e]'he).2 ∉ X := by
            intro hmem; simp only [hmem, ↓reduceIte] at hiv_eq
            have := List.idxOf_lt_length_of_mem hmem; wr_omega
          sep_step -- skip
          sep_apply (congrArg (Assn.list adjOut) (namedAdjPrefix_succ_skip he (Or.inr (Or.inr hv_not))).symm)
          sep_step -- e := e + 1
      · have hu_not : (G.edges[e]'he).1 ∉ X := by
          intro hmem; simp only [hmem, ↓reduceIte] at hiu_eq
          have := List.idxOf_lt_length_of_mem hmem; wr_omega
        sep_step -- skip
        sep_apply (congrArg (Assn.list adjOut) (namedAdjPrefix_succ_skip he (Or.inr (Or.inl hu_not))).symm)
        sep_step -- e := e + 1
  · have heeq : e = G.m := by wr_omega
    subst heeq
    sep_apply (Wram.list_encode_eq gPtr G).symm
    sep_apply (congrArg (Assn.list adjOut) (namedAdjPrefix_full G X))
    sep_step -- return 0
  · unfold buildNamedAdjEdgesCost; wr_omega

/-- Computes `flatBoolMat X.length (fun i j => folioAdjBool G (X.getD i 0) (X.getD j 0))` in
`O(a^2 + G.n + G.m)` steps using `G.n` words of scratch `xIdxBuf`. -/
wram_def buildNamedAdjMatProg (fillP initXP edgesP : ℕ) (gPtr, a, xPtr, adjOut, xIdxBuf) {
  gn := mem[gPtr]
  x := fillP(adjOut, a * a, 0)
  x := fillP(xIdxBuf, gn, a)
  x := initXP(a, xPtr, xIdxBuf)
  x := edgesP(gPtr, a, xIdxBuf, adjOut)
  return 0
}

def buildNamedAdjMatSpec (w : ℕ) : Spec (Graph × List ℕ) where
  pre := fun (G, X) args => ⨆ (gPtr : ℕ) (xPtr : ℕ) (adjOut : ℕ) (xIdxBuf : ℕ),
    ⌜args = [gPtr, X.length, xPtr, adjOut, xIdxBuf] ∧
      G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
      gPtr + G.encode.length < 2 ^ w ∧
      xPtr + X.length < 2 ^ w ∧
      adjOut + X.length * X.length < 2 ^ w ∧
      xIdxBuf + G.n < 2 ^ w ∧
      2 * G.m + 4 < 2 ^ w ∧ G.n + 2 < 2 ^ w ∧ X.length * X.length + 4 < 2 ^ w⌝ *
    Assn.list gPtr G.encode *
    Assn.list xPtr X *
    Assn.block adjOut (X.length * X.length) *
    Assn.block xIdxBuf G.n
  post := fun (G, X) args res => ⨆ (gPtr : ℕ) (xPtr : ℕ) (adjOut : ℕ) (xIdxBuf : ℕ),
    ⌜args = [gPtr, X.length, xPtr, adjOut, xIdxBuf] ∧ res = 0⌝ *
    Assn.list gPtr G.encode *
    Assn.list xPtr X *
    Assn.list adjOut (flatBoolMat X.length (fun i j => folioAdjBool G (X.getD i 0) (X.getD j 0))) *
    Assn.block xIdxBuf G.n

def buildNamedAdjMatCost (a gn gm : ℕ) : ℕ :=
  (17 * (a * a) + 10) + (17 * gn + 10) + initXIdxCost a + buildNamedAdjEdgesCost gm + 90

theorem buildNamedAdjMat_meets {w : ℕ} {prog : Program} {f fillP initXP edgesP : ℕ}
    (hp : prog.procs[f]? = some (buildNamedAdjMatProg fillP initXP edgesP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hinitX : Meets w prog initXP ((initXIdxSpec w).withCost fun x _ => initXIdxCost x.2.length))
    (hedges : Meets w prog edgesP ((buildNamedAdjEdgesSpec w).withCost fun x _ => buildNamedAdjEdgesCost x.1.m)) :
    Meets w prog f ((buildNamedAdjMatSpec w).withCost fun x _ =>
      buildNamedAdjMatCost x.2.length x.1.n x.1.m) := by
  sep_enter ⟨G, X⟩ with hG hX_nd hX_lt hgW hxW hadjW hxiW h2mW hgnW ha2W
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hG_enc_pos : 0 < G.encode.length := by simp [Graph.encode]
  have ha_le_sq : X.length ≤ X.length * X.length := Nat.le_mul_self X.length
  refine se_unpack_block
    (pre := [Assn.list gPtr G.encode, Assn.list xPtr X])
    (post := [Assn.block xIdxBuf G.n]) fun adj0 hadj0 => ?_
  refine se_unpack_block
    (pre := [Assn.list gPtr G.encode, Assn.list xPtr X, Assn.list adjOut adj0])
    (post := []) fun xi0 hxi0 => ?_
  sep_step -- gn := mem[gPtr]
  have hgn_eq : gn = G.n := by rw [‹gn = _›]; rfl
  subst hgn_eq
  sep_step from (adj0, 0) -- fillP(adjOut, a*a, 0)
  rw [hadj0]
  sep_step from (xi0, X.length) -- fillP(xIdxBuf, gn, a)
  rw [hxi0]
  sep_step from (G.n, X) -- initXP(a, xPtr, xIdxBuf)
  sep_step from (G, X) -- edgesP(gPtr, a, xIdxBuf, adjOut)
  sep_apply (Assn.list_le_block (a := xIdxBuf) (n := G.n) (initXIdxStep_length X G.n X.length))
  unfold buildNamedAdjMatCost
  sep_step -- return 0

/-! ## Section 2: Bump-allocator Operation 1 search (`findRealizingGraphBumpProg`) -/

/-- Total scratch+output space consumed by `findRealizingGraphBumpProg` when a matching simple
graph of order `≤ B` exists. -/
def realizeBumpSpace (a d B : ℕ) : ℕ :=
  2 + 2 * (B * B) + realizeOrderScratch a d B

lemma realizeBumpSpace_mono {a d n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    realizeBumpSpace a d n₁ ≤ realizeBumpSpace a d n₂ := by
  unfold realizeBumpSpace realizeOrderScratch rowHasModelScratch
  have hsq : n₁ * n₁ ≤ n₂ * n₂ := Nat.mul_le_mul h h
  wr_omega

/-- Bump-allocator version of Operation 1 (`findRealizingGraphProg`): tries `n = a, a + 1, …`
placing `tryOrderNP`'s scratch at `outPtr + 2 + 2 * n * n`, so it NEVER needs the existential
bound `B` at run time and preserves `Assn.free v r` above the returned high-water mark `v`! -/
wram_def findRealizingGraphBumpProg (tryOrderNP : ℕ)
    (a, d, checkAdj, adjPtr, numRows, tblPtr, vecPtr, outPtr) {
  K := a + d
  rBufLen := 2 + 2 * K * K + 1 + 2 * K + a
  n := a
  endPtr := outPtr
  v := outPtr
  while endPtr == outPtr {
    nn := n * n
    scr := outPtr + 2 + nn + nn
    endPtr := tryOrderNP(a, d, n, checkAdj, adjPtr, numRows, tblPtr, vecPtr, outPtr, scr)
    v := scr + nn + nn + nn + nn + rBufLen + a + n + n + n
    n := n + 1
  }
  return v
}

def findRealizingGraphBumpSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × (ℕ → ℕ → Bool) × List Bool × ℕ) where
  pre := fun (a, d, B, checkAdj, adjMat, vec, r) args => ⨆ (adjPtr : ℕ) (tblPtr : ℕ)
      (vecPtr : ℕ) (outPtr : ℕ),
    let numRows := (allCanonicalRowSpecs a d).length
    ⌜args = [a, d, checkAdj, adjPtr, numRows, tblPtr, vecPtr, outPtr] ∧
      a ≤ B ∧ vec.length = numRows ∧ (checkAdj = 0 ∨ checkAdj = 1) ∧
      (∃ H₀ : Graph, H₀.IsSimple ∧ a ≤ H₀.n ∧ H₀.n ≤ B ∧
        (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat H₀ else matchesFolio a d vec H₀) = true) ∧
      adjPtr + a * a < 2 ^ w ∧
      tblPtr + (rowTable a d).length < 2 ^ w ∧
      vecPtr + numRows < 2 ^ w ∧
      outPtr + realizeBumpSpace a d B + r < 2 ^ w ∧
      B * B + 4 < 2 ^ w ∧ a + d + 4 < 2 ^ w ∧
      maxRowBufLen a d + 4 < 2 ^ w ∧ numRows + 2 < 2 ^ w⌝ *
    Assn.list adjPtr (flatBoolMat a adjMat) *
    Assn.list tblPtr (rowTable a d) *
    Assn.list vecPtr (boolsToWords vec) *
    Assn.free outPtr (realizeBumpSpace a d B + r)
  post := fun (a, d, B, checkAdj, adjMat, vec, r) args v => ⨆ (adjPtr : ℕ) (tblPtr : ℕ)
      (vecPtr : ℕ) (outPtr : ℕ) (H : Graph),
    let numRows := (allCanonicalRowSpecs a d).length
    ⌜args = [a, d, checkAdj, adjPtr, numRows, tblPtr, vecPtr, outPtr] ∧
      outPtr + H.encode.length ≤ v ∧ v ≤ outPtr + realizeBumpSpace a d B ∧
      H.IsSimple ∧ a ≤ H.n ∧ H.n ≤ B ∧
      (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat H else matchesFolio a d vec H) = true⌝ *
    Assn.list adjPtr (flatBoolMat a adjMat) *
    Assn.list tblPtr (rowTable a d) *
    Assn.list vecPtr (boolsToWords vec) *
    Assn.list outPtr H.encode *
    Assn.block (outPtr + H.encode.length) (v - (outPtr + H.encode.length)) *
    Assn.free v r

def findRealizingGraphBumpCost (a d B : ℕ) : ℕ :=
  findRealizingGraphCost a d B + (B + 1 - a) * 120 + 120

private lemma matches_of_adjBool_eq' {a d checkAdj : ℕ} {vec : List Bool} {adjMat : ℕ → ℕ → Bool}
    {H₁ H₂ : Graph} (hn : H₁.n = H₂.n) (hadj : ∀ u v, folioAdjBool H₁ u v = folioAdjBool H₂ u v) :
    (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat H₁ else matchesFolio a d vec H₁) =
    (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat H₂ else matchesFolio a d vec H₂) := by
  have hreach : ∀ cls u s vis, reachIter H₁ cls u s vis = reachIter H₂ cls u s vis := by
    intro cls u s; induction s with
    | zero => intro _; rfl
    | succ s ih =>
      intro vis
      have hst : reachStep H₁ cls u vis = reachStep H₂ cls u vis := by unfold reachStep; simp [hn, hadj]
      rw [reachIter, reachIter, hst, ih]
  have hbc : ∀ cls u, branchConnectedBool H₁ cls u = branchConnectedBool H₂ cls u := by
    intro cls u; unfold branchConnectedBool; simp [hn, hreach]
  have hass : ∀ R cls, assignIsRowModel H₁ a R cls = assignIsRowModel H₂ a R cls := by
    intro R cls; unfold assignIsRowModel; simp [hn, hbc, hadj]
  have hmod : ∀ R, rowHasModelBool H₁ a R = rowHasModelBool H₂ a R := by
    intro R; unfold rowHasModelBool; rw [hn]; congr 1; funext cls; exact hass R cls
  have hmf : matchesFolio a d vec H₁ = matchesFolio a d vec H₂ := by
    unfold matchesFolio; congr 1; funext idx
    cases (allCanonicalRowSpecs a d)[idx]? <;> simp [hmod]
  split_ifs
  · unfold matchesFolioAndAdj; rw [hmf]; congr 1; congr 1; funext i; congr 1; funext j; rw [hadj]
  · exact hmf

private lemma pure_eq_one' {P : Prop} (h : P) : (⌜P⌝ : Assn) = 1 := by
  rw [eq_true h]; exact Assn.pure_true

def findBumpPerOrder (a d B : ℕ) : ℕ :=
  gfFillPairsCost B + 20 * (B * B) +
    2 ^ (B * B) * (100 * (B * B) + 100 + checkGraphMatchesCost a d B +
      110 * (B * B) + 120 + gfOdomNextCost (B * B) + 120) + 300

private lemma simple_m_le_sq' {H : Graph} (hH : H.IsSimple) : H.m ≤ H.n * H.n := by
  have hsub : H.edges.toFinset ⊆ Finset.range H.n ×ˢ Finset.range H.n := fun e he => by
    have hlt := hH.1 e (List.mem_toFinset.mp he)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt.1, Finset.mem_range.mpr hlt.2⟩
  have hcard := Finset.card_le_card hsub
  have hnd : H.edges.Nodup := List.Nodup.of_map (fun e : ℕ × ℕ => s(e.1, e.2)) hH.2.2
  rw [List.toFinset_card_of_nodup hnd, Finset.card_product, Finset.card_range] at hcard
  exact hcard

private lemma checkGraphMatchesCost_mono' {a d n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    checkGraphMatchesCost a d n₁ ≤ checkGraphMatchesCost a d n₂ := by
  unfold checkGraphMatchesCost
  dsimp only
  have hpow : (a + d + 1) ^ n₁ ≤ (a + d + 1) ^ n₂ := Nat.pow_le_pow_right (by wr_omega) h
  have hass : assignIsModelCost a n₁ (a + d) ((a + d) * (a + d)) ≤
      assignIsModelCost a n₂ (a + d) ((a + d) * (a + d)) := by
    unfold assignIsModelCost branchConnCost
    have hn2 : n₁ * n₁ ≤ n₂ * n₂ := Nat.mul_le_mul h h
    have hn3 : n₁ * n₁ * n₁ ≤ n₂ * n₂ * n₂ := Nat.mul_le_mul hn2 h
    have h65 : 65 * n₁ * n₁ * n₁ ≤ 65 * n₂ * n₂ * n₂ := by
      have : 65 * n₁ * n₁ * n₁ = 65 * (n₁ * n₁ * n₁) := by ring
      have : 65 * n₂ * n₂ * n₂ = 65 * (n₂ * n₂ * n₂) := by ring
      wr_nlinarith
    have h100 : 100 * n₁ * n₁ ≤ 100 * n₂ * n₂ := by wr_nlinarith
    have h60 : 60 * n₁ * n₁ ≤ 60 * n₂ * n₂ := by wr_nlinarith
    have h1 : (a + d) * (65 * n₁ * n₁ * n₁ + 100 * n₁ * n₁ + 130 * n₁ + 300 + 40) ≤
        (a + d) * (65 * n₂ * n₂ * n₂ + 100 * n₂ * n₂ + 130 * n₂ + 300 + 40) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    have h2 : (a + d) * (a + d) * (60 * n₁ * n₁ + 50 * n₁ + 90) ≤
        (a + d) * (a + d) * (60 * n₂ * n₂ + 50 * n₂ + 90) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    wr_omega
  have hod : gfOdomNextCost n₁ ≤ gfOdomNextCost n₂ := by unfold gfOdomNextCost; wr_omega
  have hmul := Nat.mul_le_mul hpow (show assignIsModelCost a n₁ (a + d) ((a + d) * (a + d)) + gfOdomNextCost n₁ + 50 ≤
      assignIsModelCost a n₂ (a + d) ((a + d) * (a + d)) + gfOdomNextCost n₂ + 50 by wr_omega)
  have hrow := Nat.mul_le_mul_left (allCanonicalRowSpecs a d).length (show
      80 * (rowTable a d).length + 100 * (a + d) + 200 +
        (20 * a + 50 * ((a + d) + a + 2) + 60 * (a + d) + 100 + 20 * n₁ +
          (a + d + 1) ^ n₁ * (assignIsModelCost a n₁ (a + d) ((a + d) * (a + d)) + gfOdomNextCost n₁ + 50) + 250) + 80 ≤
      80 * (rowTable a d).length + 100 * (a + d) + 200 +
        (20 * a + 50 * ((a + d) + a + 2) + 60 * (a + d) + 100 + 20 * n₂ +
          (a + d + 1) ^ n₂ * (assignIsModelCost a n₂ (a + d) ((a + d) * (a + d)) + gfOdomNextCost n₂ + 50) + 250) + 80 by wr_omega)
  wr_omega

private lemma tryOrderNCost_le_findBumpPerOrder {a d n B : ℕ} (hnB : n ≤ B) :
    tryOrderNCost a d n + 140 ≤ findBumpPerOrder a d B := by
  have hnn_le : n * n ≤ B * B := Nat.mul_le_mul hnB hnB
  have hfp : gfFillPairsCost n ≤ gfFillPairsCost B := by unfold gfFillPairsCost; wr_nlinarith
  have hchk := checkGraphMatchesCost_mono' (a := a) (d := d) hnB
  have hod : gfOdomNextCost (n * n) ≤ gfOdomNextCost (B * B) := by unfold gfOdomNextCost; wr_omega
  have hpow : 2 ^ (n * n) ≤ 2 ^ (B * B) := Nat.pow_le_pow_right (by wr_omega) hnn_le
  have hmul : 2 ^ (n * n) * (100 * (n * n) + 100 + checkGraphMatchesCost a d n +
        110 * (n * n) + 120 + gfOdomNextCost (n * n) + 100) ≤
      2 ^ (B * B) * (100 * (B * B) + 100 + checkGraphMatchesCost a d B +
        110 * (B * B) + 120 + gfOdomNextCost (B * B) + 120) :=
    Nat.mul_le_mul hpow (by wr_omega)
  unfold tryOrderNCost findBumpPerOrder; wr_omega

private lemma findBumpPerOrder_total_le (a d B : ℕ) :
    (B + 1 - a) * findBumpPerOrder a d B + 100 ≤ findRealizingGraphBumpCost a d B := by
  unfold findRealizingGraphBumpCost findRealizingGraphCost findBumpPerOrder
  have hmul : (B + 1 - a) * (gfFillPairsCost B + 20 * (B * B) +
      2 ^ (B * B) * (100 * (B * B) + 100 + checkGraphMatchesCost a d B +
        110 * (B * B) + 120 + gfOdomNextCost (B * B) + 120) + 300) =
    (B + 1 - a) * (gfFillPairsCost B + 20 * (B * B) +
      2 ^ (B * B) * (100 * (B * B) + 100 + checkGraphMatchesCost a d B +
        110 * (B * B) + 120 + gfOdomNextCost (B * B) + 120) + 180) + (B + 1 - a) * 120 := by
    rw [← Nat.mul_add]
  wr_omega

theorem findRealizingGraphBump_meets {w : ℕ} {prog : Program} {f tryOrderNP : ℕ}
    (hp : prog.procs[f]? = some (findRealizingGraphBumpProg tryOrderNP))
    (htry : Meets w prog tryOrderNP ((tryOrderNSpec w).withCost fun x _ => tryOrderNCost x.1 x.2.1 x.2.2.1)) :
    Meets w prog f ((findRealizingGraphBumpSpec w).withCost fun x _ =>
      findRealizingGraphBumpCost x.1 x.2.1 x.2.2.1) := by
  sep_enter ⟨a, d, B, checkAdj, adjMat, vec, r⟩ with haB hvecLen hca hex hadjW htblW hvecW houtW hBW hadW hmW hnrW
  wr_set numRows := (allCanonicalRowSpecs a d).length
  wr_set totSp := realizeBumpSpace a d B
  wr_set rBufLen := maxRowBufLen a d
  have hw1 : 1 < 2 ^ w := by wr_omega
  obtain ⟨H₀, hH₀_simp, hH₀_ge, hH₀_le, hH₀_ok⟩ := hex
  obtain ⟨bits₀, hbits₀_mem, hbits₀_adj⟩ := exists_bits_adj_eq hH₀_simp.1
  have hbits₀_adjBool : ∀ u v, folioAdjBool (graphOfBits H₀.n bits₀) u v = folioAdjBool H₀ u v := fun u v => by
    rw [Bool.eq_iff_iff, adjBool_eq_true_iff, adjBool_eq_true_iff, hbits₀_adj]
  have hbits₀_ok : (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat (graphOfBits H₀.n bits₀)
      else matchesFolio a d vec (graphOfBits H₀.n bits₀)) = true := by
    rw [matches_of_adjBool_eq' (H₁ := graphOfBits H₀.n bits₀) (H₂ := H₀) rfl hbits₀_adjBool]; exact hH₀_ok
  have hrbl_eq : 2 + 2 * (a + d) * (a + d) + 1 + 2 * (a + d) + a = rBufLen := by
    unfold rBufLen maxRowBufLen; ring
  have h2KK_W : 2 * (a + d) * (a + d) < 2 ^ w := by unfold rBufLen maxRowBufLen at hmW; wr_nlinarith
  have h2K_W : 2 * (a + d) < 2 ^ w := by unfold rBufLen maxRowBufLen at hmW; wr_nlinarith
  sep_step -- K := a + d
  sep_step -- rBufLen := ...
  have hrbl_reg : rBufLen_1 = rBufLen := by rw [‹rBufLen_1 = _›, hrbl_eq]
  subst hrbl_reg
  sep_step -- n := a
  sep_step -- endPtr := outPtr
  sep_step -- v := outPtr
  sep_apply (show Assn.free outPtr (totSp + r) =
      Assn.block outPtr 0 * Assn.free (outPtr + 0) (totSp - 0 + r) by
    simp [Assn.block_zero])
  have htot := findBumpPerOrder_total_le a d B
  generalize hC_eq : findBumpPerOrder a d B = perC at htot ⊢
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × Option Graph) =>
      let n := st.1; let endPtr := st.2.1; let hi := st.2.2.1
      let nn_ := st.2.2.2.1; let scr_ := st.2.2.2.2.1; let oH := st.2.2.2.2.2
      ⟨[a, d, checkAdj, adjPtr, numRows, tblPtr, vecPtr, outPtr,
        a + d, rBufLen, n, endPtr, outPtr + hi, nn_, scr_],
       a ≤ n ∧ hi ≤ totSp ∧
         (match oH with
          | none => endPtr = outPtr ∧ n ≤ H₀.n ∧ hi ≤ realizeBumpSpace a d n
          | some H => endPtr = outPtr + H.encode.length ∧ outPtr < endPtr ∧
              H.encode.length ≤ hi ∧ H.IsSimple ∧ a ≤ H.n ∧ H.n ≤ B ∧
              (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat H else matchesFolio a d vec H) = true),
       (if oH.isNone then (B + 1 - n) * perC else 0) + 40,
       [Assn.list adjPtr (flatBoolMat a adjMat),
        Assn.list tblPtr (rowTable a d),
        Assn.list vecPtr (boolsToWords vec),
        (match oH with
         | none => Assn.block outPtr hi
         | some H => Assn.list outPtr H.encode * Assn.block (outPtr + H.encode.length) (hi - H.encode.length)),
        Assn.free (outPtr + hi) (totSp - hi + r)]⟩)
    (fun st => if st.2.2.2.2.2.isNone then B + 1 - st.1 else 0)
    from (a, outPtr, 0, 0, 0, none)
    with ⟨n, endPtr, hi, nn_, scr_, oH⟩
  · have hoH_none : oH = none := by
      cases oH with
      | none => rfl
      | some H => exact absurd hcond (by wr_omega)
    subst hoH_none
    obtain ⟨hend_eq, hn_le_H0, hhi_le_n⟩ := hinv_2
    have hnB : n ≤ B := le_trans hn_le_H0 hH₀_le
    have hnn_le : n * n ≤ B * B := Nat.mul_le_mul hnB hnB
    wr_set hi' := realizeBumpSpace a d n
    have hhi'_le : hi' ≤ totSp := realizeBumpSpace_mono hnB
    have hhi'_def : hi' = 2 + 2 * (n * n) + realizeOrderScratch a d n := rfl
    have hhi'_exp : outPtr + 2 + n * n + n * n + n * n + n * n + n * n + n * n + rBufLen + a + n + n + n =
        outPtr + hi' := by
      unfold hi' realizeBumpSpace realizeOrderScratch rowHasModelScratch rBufLen; wr_omega
    sep_apply (show Assn.free (outPtr + hi) (totSp - hi + r) =
        Assn.free (outPtr + hi) (hi' - hi) * Assn.free (outPtr + hi') (totSp - hi' + r) by
      rw [show totSp - hi + r = (hi' - hi) + (totSp - hi' + r) by wr_omega, free_split,
        show outPtr + hi + (hi' - hi) = outPtr + hi' by wr_omega])
    sep_apply (show Assn.block outPtr hi * Assn.free (outPtr + hi) (hi' - hi) ≤
        Assn.block outPtr (2 + 2 * (n * n)) * Assn.block (outPtr + 2 + n * n + n * n) (realizeOrderScratch a d n) by
      calc Assn.block outPtr hi * Assn.free (outPtr + hi) (hi' - hi)
          ≤ Assn.block outPtr hi * Assn.block (outPtr + hi) (hi' - hi) :=
            Assn.mul_le_mul_of_le le_rfl (free_le_block (outPtr + hi) (hi' - hi))
        _ = Assn.block outPtr hi' := by rw [← Assn.block_add, Nat.add_sub_cancel' hhi_le_n]
        _ = Assn.block outPtr (2 + 2 * (n * n)) * Assn.block (outPtr + (2 + 2 * (n * n))) (realizeOrderScratch a d n) :=
            Assn.block_add ..
        _ = _ := by congr 2; wr_omega)
    sep_step -- nn := n * n
    sep_step -- scr := outPtr + 2 + nn + nn
    sep_step from (a, d, n, checkAdj, adjMat, vec, 2 + 2 * (n * n)) -- endPtr := tryOrderNP(...)
    sep_step -- v := ...
    have hscr_eq : scr = outPtr + 2 + n * n + n * n := by rw [‹scr = _›]
    subst hscr_eq
    have hv_eq : v = outPtr + hi' := by rw [‹v = _›]; exact hhi'_exp
    subst hv_eq
    have htry_le : tryOrderNCost a d n + 140 ≤ perC := by
      rw [← hC_eq]; exact tryOrderNCost_le_findBumpPerOrder hnB
    have hdiff : (B + 1 - n) * perC = perC + (B - n) * perC := by
      rw [show B + 1 - n = 1 + (B - n) by wr_omega, Nat.add_mul, Nat.one_mul]
    have hcr_le : ∀ (c₁ c₂ : ℤ), c₂ ≤ c₁ → ($ c₁ : Assn) ≤ $ c₂ * Assn.gc := fun c₁ c₂ h => by
      have : ($ c₁ : Assn) = $ c₂ * $ (c₁ - c₂) := by rw [← Assn.credits_add]; congr 1; wr_omega
      rw [this]; exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))
    cases oH with
    | none =>
      dsimp only
      obtain ⟨h1, h2⟩ := ‹endPtr_1 = outPtr ∧ ∀ bits ∈ allLists 2 (allPairs n).length,
        (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat (graphOfBits n bits)
         else matchesFolio a d vec (graphOfBits n bits)) = false›
      subst endPtr_1
      have hmerge : Assn.block outPtr (2 + 2 * (n * n)) *
          Assn.block (outPtr + 2 + n * n + n * n) (realizeOrderScratch a d n) = Assn.block outPtr hi' := by
        rw [show outPtr + 2 + n * n + n * n = outPtr + (2 + 2 * (n * n)) by wr_omega, ← Assn.block_add]; rfl
      sep_apply hmerge
      have hlt_H0 : n + 1 ≤ H₀.n := by
        by_contra hgt
        have hneq : n = H₀.n := by wr_omega
        subst hneq
        have hf := h2 bits₀ hbits₀_mem
        rw [hbits₀_ok] at hf; exact Bool.noConfusion hf
      have hhi'_mono : hi' ≤ realizeBumpSpace a d (n + 1) := realizeBumpSpace_mono (Nat.le_succ n)
      refine SE.assign (v := n + 1)
        (EvalsTo.add (EvalsTo.reg 10) (EvalsTo.const hw1) (by wr_omega)) (by simp) rfl rfl rfl ?_
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ (n + 1, outPtr, hi', n * n, outPtr + 2 + n * n + n * n, none)) le_rfl)
      dsimp only [SE.loopPost, outcomePost, SInv.assn]
      have hmeas : (if (none : Option Graph).isNone then B + 1 - (n + 1) else 0) <
            (if (none : Option Graph).isNone then B + 1 - n else 0) := by simp; wr_omega
      have hinv_next : a ≤ n + 1 ∧ hi' ≤ totSp ∧ outPtr = outPtr ∧ n + 1 ≤ H₀.n ∧ hi' ≤ realizeBumpSpace a d (n + 1) :=
        ⟨by wr_omega, hhi'_le, rfl, hlt_H0, hhi'_mono⟩
      dsimp only [List.set]
      rw [pure_eq_one' (P := _ < _) hmeas, pure_eq_one' (P := argRegs _ = argRegs _ ∧ _) ⟨rfl, hinv_next⟩]
      simp only [one_mul, mul_one]
      refine le_trans (Assn.mul_le_mul_of_le
        (hcr_le _ (((if (none : Option Graph).isNone then (B + 1 - (n + 1)) * perC else 0) : ℕ) + 40 : ℤ) ?_) le_rfl) ?_
      · simp only [Expr.size, Option.isNone_none, ↓reduceIte]; push_cast [hdiff]; wr_omega
      · rw [mul_assoc, mul_comm Assn.gc, ← mul_assoc]
        apply le_of_eq; congr 1; congr 1
        simp only [List.prod_cons, List.prod_nil, mul_one]
        generalize Assn.list adjPtr (flatBoolMat a adjMat) = _A1
        generalize Assn.list tblPtr (rowTable a d) = _A2
        generalize Assn.list vecPtr (boolsToWords vec) = _A3
        generalize Assn.block outPtr hi' = _A4
        generalize Assn.free (outPtr + hi') (totSp - hi' + r) = _A5
        ac_rfl
    | some H =>
      dsimp only
      obtain ⟨h1, h2, h3, h4, h5⟩ := ‹endPtr_1 = outPtr + H.encode.length ∧ outPtr < endPtr_1 ∧
        H.IsSimple ∧ H.n = n ∧
        (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat H else matchesFolio a d vec H) = true›
      have hH_le : H.encode.length ≤ 2 + 2 * (n * n) := by
        have hm := simple_m_le_sq' h3; rw [h4] at hm
        have henc : H.encode.length = 2 + 2 * H.m := by simp [Graph.encode, encPairs, Graph.m]; wr_omega
        wr_omega
      have hmerge : Assn.list outPtr H.encode *
          Assn.block (outPtr + H.encode.length) (2 + 2 * (n * n) - H.encode.length) *
          Assn.block (outPtr + 2 + n * n + n * n) (realizeOrderScratch a d n) =
          Assn.list outPtr H.encode * Assn.block (outPtr + H.encode.length) (hi' - H.encode.length) := by
        rw [mul_assoc, show outPtr + 2 + n * n + n * n = outPtr + H.encode.length + (2 + 2 * (n * n) - H.encode.length) by wr_omega,
          ← Assn.block_add, show 2 + 2 * (n * n) - H.encode.length + realizeOrderScratch a d n = hi' - H.encode.length by wr_omega]
      sep_apply hmerge
      refine SE.assign (v := n + 1)
        (EvalsTo.add (EvalsTo.reg 10) (EvalsTo.const hw1) (by wr_omega)) (by simp) rfl rfl rfl ?_
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ (n + 1, endPtr_1, hi', n * n, outPtr + 2 + n * n + n * n, some H)) le_rfl)
      dsimp only [SE.loopPost, outcomePost, SInv.assn]
      have hmeas : (if (some H).isNone then B + 1 - (n + 1) else 0) <
            (if (none : Option Graph).isNone then B + 1 - n else 0) := by simp; wr_omega
      have hinv_next : a ≤ n + 1 ∧ hi' ≤ totSp ∧ endPtr_1 = outPtr + H.encode.length ∧ outPtr < endPtr_1 ∧
            H.encode.length ≤ hi' ∧ H.IsSimple ∧ a ≤ H.n ∧ H.n ≤ B ∧
            (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat H else matchesFolio a d vec H) = true :=
        ⟨by wr_omega, hhi'_le, h1, h2, by wr_omega, h3, by wr_omega, by wr_omega, h5⟩
      dsimp only [List.set]
      rw [pure_eq_one' (P := _ < _) hmeas, pure_eq_one' (P := argRegs _ = argRegs _ ∧ _) ⟨rfl, hinv_next⟩]
      simp only [one_mul, mul_one]
      refine le_trans (Assn.mul_le_mul_of_le
        (hcr_le _ (((if (some H).isNone then (B + 1 - (n + 1)) * perC else 0) : ℕ) + 40 : ℤ) ?_) le_rfl) ?_
      · simp only [Expr.size, Option.isNone_none, Option.isNone_some, ↓reduceIte, Bool.false_eq_true]
        push_cast [hdiff]; wr_omega
      · rw [mul_assoc, mul_comm Assn.gc, ← mul_assoc]
        apply le_of_eq; congr 1; congr 1
        simp only [List.prod_cons, List.prod_nil, mul_one]
        generalize Assn.list adjPtr (flatBoolMat a adjMat) = _A1
        generalize Assn.list tblPtr (rowTable a d) = _A2
        generalize Assn.list vecPtr (boolsToWords vec) = _A3
        generalize Assn.list outPtr H.encode = _A4
        generalize Assn.block (outPtr + H.encode.length) (hi' - H.encode.length) = _A5
        generalize Assn.free (outPtr + hi') (totSp - hi' + r) = _A6
        ac_rfl
  · cases oH with
    | none => exact absurd hinv_2.1 hcond
    | some H =>
      dsimp only
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hinv_2
      sep_apply (show Assn.free (outPtr + hi) (totSp - hi + r) =
          Assn.free (outPtr + hi) r * Assn.free (outPtr + hi + r) (totSp - hi) by
        rw [Nat.add_comm (totSp - hi) r, free_split])
      sep_apply (show Assn.free (outPtr + hi + r) (totSp - hi) ≤ Assn.gc from
        (Assn.noDebt_list (outPtr + hi + r) (List.replicate (totSp - hi) 0)).le_gc)
      sep_step -- return v
      all_goals try exact h7
      try wr_omega
  · simp only [Option.isNone_none, ↓reduceIte]
    push_cast; wr_omega

/-! ## Section 3: End-to-end bump-allocator wrapper `realizeFromSrcProg` -/

/-- Total bump-allocator space of `realizeFromSrcProg` (bounded by `C(a, d, B) + G.n`). -/
def realizeFromSrcSpace (a d B gn : ℕ) : ℕ :=
  5 + a * a + gn + gfRowGenScratch a d + (rowTable a d).length +
  (allCanonicalRowSpecs a d).length + extractFolioVecScratch a d + realizeBumpSpace a d B

/-- Prefix space used by `realizeSetupProg` before `outPtr`. -/
def realizeSetupSpace (a d gn : ℕ) : ℕ :=
  5 + a * a + gn + gfRowGenScratch a d + (rowTable a d).length +
  (allCanonicalRowSpecs a d).length + extractFolioVecScratch a d

/-- Helper dispatching `srcMode = 2` (all-1 vector) vs `srcMode ∈ {0, 1}` (`extractFolioVecProg`). -/
wram_def realizeFillVecProg (fillP extVecP : ℕ)
    (a, d, numRows, tblPtr, srcMode, srcPtr, vecPtr, extScr) {
  if srcMode == 2 {
    x := fillP(vecPtr, numRows, 1)
  } else {
    x := extVecP(a, d, numRows, tblPtr, srcMode, srcPtr, vecPtr, extScr)
  }
  return 0
}

/-- Part 1 of setup: generates `rowTable`, builds `adjBuf` at `hp + 5`, stores `tblPtr` at `hp + 2`,
and returns `vecPtr = tblPtr + tblLen` (leaving `[tblLen, numRows]` at `hp, hp + 1`). -/
wram_def realizeGenAndAdjProg (genTblP buildAdjP : ℕ) (a, d, gPtr, xPtr, hp) {
  gn := mem[gPtr]
  K := a + d
  K2 := K * K
  adjBuf := hp + 5
  xIdxBuf := adjBuf + a * a
  genScr := xIdxBuf + gn
  genScrSz := a + (2 * K + 2) + K2 + K2 + K2 + 2
  tblPtr := genScr + genScrSz
  x := genTblP(a, d, tblPtr, genScr, hp)
  tblLen := mem[hp]
  x := buildAdjP(gPtr, a, xPtr, adjBuf, xIdxBuf)
  mem[hp + 2] := tblPtr
  return tblPtr + tblLen
}

/-- Setup phase of `realizeFromSrcProg`: calls `realizeGenAndAdjProg` then `realizeFillVecProg`,
records `[tblPtr, vecPtr, numRows]` at `hp + 2 .. hp + 4`, and returns `outPtr`. -/
wram_def realizeSetupProg (genAdjP fillVecP : ℕ)
    (a, d, gPtr, xPtr, srcMode, srcPtr, hp) {
  vecPtr := genAdjP(a, d, gPtr, xPtr, hp)
  tblPtr := mem[hp + 2]
  numRows := mem[hp + 1]
  extScr := vecPtr + numRows
  x := fillVecP(a, d, numRows, tblPtr, srcMode, srcPtr, vecPtr, extScr)
  mem[hp + 3] := vecPtr
  mem[hp + 4] := numRows
  K := a + d
  K2 := K * K
  extScrSz := 4 * K2 + 3 * K + 3 * a + 3
  return extScr + extScrSz
}

/-- End-to-end Operation 1 bump-allocator wrapper: writes `(outPtr, H.encode.length)` at `hp, hp + 1`,
writes a simple realizing graph `H` at `outPtr`, preserves `Assn.free v r`, and returns `v`. -/
wram_def realizeFromSrcProg (setupP findBumpP : ℕ)
    (a, d, checkAdj, gPtr, xPtr, srcMode, srcPtr, hp) {
  outPtr := setupP(a, d, gPtr, xPtr, srcMode, srcPtr, hp)
  tblPtr := mem[hp + 2]
  vecPtr := mem[hp + 3]
  numRows := mem[hp + 4]
  adjBuf := hp + 5
  v := findBumpP(a, d, checkAdj, adjBuf, numRows, tblPtr, vecPtr, outPtr)
  hm := mem[outPtr + 1]
  mem[hp] := outPtr
  mem[hp + 1] := 2 + hm + hm
  return v
}

/-- Input source for `realizeFromSrcProg`:
- `.inl src`: `extractFolioVecProg` source (`srcMode = 0` for `rows`, `srcMode = 1` for `entries`)
- `.inr ()`: generic-folio all-1 presence vector (`srcMode = 2`). -/
def realizeSrcMode : (List ConcreteRow ⊕ List (ConcreteRow × RowWitness)) ⊕ Unit → ℕ
  | .inl src => rowSrcMode src
  | .inr () => 2

def realizeSrcWords : (List ConcreteRow ⊕ List (ConcreteRow × RowWitness)) ⊕ Unit → List ℕ
  | .inl src => rowSrcWords src
  | .inr () => []

/-- Boolean presence vector corresponding to `folioPresenceVec`. -/
def folioPresenceBools (a d : ℕ) (rows : List ConcreteRow) : List Bool :=
  (allCanonicalRowSpecs a d).map fun spec => rows.any (rowIsoCheck a spec.toConcreteRow)

private lemma boolsToWords_folioPresenceBools (a d : ℕ) (rows : List ConcreteRow) :
    boolsToWords (folioPresenceBools a d rows) = folioPresenceVec a d rows := by
  simp [boolsToWords, folioPresenceBools, folioPresenceVec]

private lemma folioPresenceBools_length (a d : ℕ) (rows : List ConcreteRow) :
    (folioPresenceBools a d rows).length = (allCanonicalRowSpecs a d).length := by
  simp [folioPresenceBools]

def realizeSrcVec (a d : ℕ) : (List ConcreteRow ⊕ List (ConcreteRow × RowWitness)) ⊕ Unit → List Bool
  | .inl src => folioPresenceBools a d (rowSrcRows src)
  | .inr () => List.replicate (allCanonicalRowSpecs a d).length true

def realizeFromSrcCost (a d B gn gm : ℕ)
    (src : (List ConcreteRow ⊕ List (ConcreteRow × RowWitness)) ⊕ Unit) : ℕ :=
  gfGenRowTableCost a d + buildNamedAdjMatCost a gn gm +
  (match src with
   | .inl s => extractFolioVecCost a d s
   | .inr () => 17 * (allCanonicalRowSpecs a d).length + 10) +
  findRealizingGraphBumpCost a d B + 500

def RealizeFromSrcPre (w : ℕ) (G : Graph) (X : List ℕ) (d B checkAdj : ℕ)
    (src : (List ConcreteRow ⊕ List (ConcreteRow × RowWitness)) ⊕ Unit) (r : ℕ)
    (gPtr xPtr srcPtr hp : ℕ) : Prop :=
  G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
  X.length ≤ B ∧ (checkAdj = 0 ∨ checkAdj = 1) ∧
  (match src with
   | .inl s =>
       (∀ R ∈ rowSrcRows s, R.IsValid X.length ∧ R.graph.n + 2 < 2 ^ w ∧ R.graph.m + 2 < 2 ^ w) ∧
       (match s with
        | .inl _ => True
        | .inr entries => ∀ e ∈ entries, e.2.branches.length = e.1.graph.n ∧
            e.2.branchTrees.length = e.1.graph.n ∧ e.2.joinEdges.length = e.1.graph.m) ∧
       srcPtr + (rowSrcWords s).length < 2 ^ w ∧
       (rowSrcRows s).length + 2 < 2 ^ w
   | .inr () => True) ∧
  (∃ H₀ : Graph, H₀.IsSimple ∧ X.length ≤ H₀.n ∧ H₀.n ≤ B ∧
    (if checkAdj = 1 then
      matchesFolioAndAdj X.length d (realizeSrcVec X.length d src) (fun i j => folioAdjBool G (X.getD i 0) (X.getD j 0)) H₀
     else matchesFolio X.length d (realizeSrcVec X.length d src) H₀) = true) ∧
  gPtr + G.encode.length < 2 ^ w ∧
  xPtr + X.length < 2 ^ w ∧
  hp + realizeFromSrcSpace X.length d B G.n + r < 2 ^ w ∧
  2 * G.m + 4 < 2 ^ w ∧ G.n + 2 < 2 ^ w ∧
  B * B + 4 < 2 ^ w ∧ (X.length + d) * (X.length + d) * 2 + 4 * (X.length + d) + 10 < 2 ^ w ∧
  (allCanonicalRowSpecs X.length d).length + 2 ^ ((X.length + d) * (X.length + d)) + 2 < 2 ^ w ∧
  (rowTable X.length d).length + 2 < 2 ^ w ∧
  maxRowBufLen X.length d + 4 < 2 ^ w

def realizeFromSrcSpec (w : ℕ) :
    Spec (Graph × List ℕ × ℕ × ℕ × ℕ × ((List ConcreteRow ⊕ List (ConcreteRow × RowWitness)) ⊕ Unit) × ℕ) where
  pre := fun (G, X, d, B, checkAdj, src, r) args => ⨆ (gPtr : ℕ) (xPtr : ℕ) (srcPtr : ℕ) (hp : ℕ),
    ⌜args = [X.length, d, checkAdj, gPtr, xPtr, realizeSrcMode src, srcPtr, hp] ∧
      RealizeFromSrcPre w G X d B checkAdj src r gPtr xPtr srcPtr hp⌝ *
    Assn.list gPtr G.encode *
    Assn.list xPtr X *
    Assn.list srcPtr (realizeSrcWords src) *
    Assn.free hp (realizeFromSrcSpace X.length d B G.n + r)
  post := fun (G, X, d, B, checkAdj, src, r) args v => ⨆ (gPtr : ℕ) (xPtr : ℕ) (srcPtr : ℕ) (hp : ℕ)
      (outPtr : ℕ) (H : Graph),
    ⌜args = [X.length, d, checkAdj, gPtr, xPtr, realizeSrcMode src, srcPtr, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + H.encode.length ≤ v ∧
      v ≤ hp + realizeFromSrcSpace X.length d B G.n ∧
      H.IsSimple ∧ X.length ≤ H.n ∧ H.n ≤ B ∧
      (if checkAdj = 1 then
        matchesFolioAndAdj X.length d (realizeSrcVec X.length d src) (fun i j => folioAdjBool G (X.getD i 0) (X.getD j 0)) H
       else matchesFolio X.length d (realizeSrcVec X.length d src) H) = true⌝ *
    Assn.list gPtr G.encode *
    Assn.list xPtr X *
    Assn.list srcPtr (realizeSrcWords src) *
    (hp ↦ outPtr) * (hp + 1 ↦ H.encode.length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr H.encode *
    Assn.block (outPtr + H.encode.length) (v - (outPtr + H.encode.length)) *
    Assn.free v r

private lemma boolsToWords_replicate_true (n : ℕ) :
    boolsToWords (List.replicate n true) = List.replicate n 1 := by
  induction n with
  | zero => rfl
  | succ n _ => simp [boolsToWords, List.replicate_succ]

def realizeFillVecCost (a d : ℕ) (src : (List ConcreteRow ⊕ List (ConcreteRow × RowWitness)) ⊕ Unit) : ℕ :=
  (match src with
   | .inl s => extractFolioVecCost a d s
   | .inr () => 17 * (allCanonicalRowSpecs a d).length + 10) + 40

def realizeFillVecSpec (w : ℕ) :
    Spec (ℕ × ℕ × ((List ConcreteRow ⊕ List (ConcreteRow × RowWitness)) ⊕ Unit)) where
  pre := fun (a, d, src) args => ⨆ (tblPtr : ℕ) (srcPtr : ℕ) (vecPtr : ℕ) (extScr : ℕ),
    ⌜args = [a, d, (allCanonicalRowSpecs a d).length, tblPtr, realizeSrcMode src, srcPtr, vecPtr, extScr] ∧
      (match src with
       | .inl s =>
           (∀ R ∈ rowSrcRows s, R.IsValid a ∧ R.graph.n + 2 < 2 ^ w ∧ R.graph.m + 2 < 2 ^ w) ∧
           (match s with
            | .inl _ => True
            | .inr entries => ∀ e ∈ entries, e.2.branches.length = e.1.graph.n ∧
                e.2.branchTrees.length = e.1.graph.n ∧ e.2.joinEdges.length = e.1.graph.m) ∧
           srcPtr + (rowSrcWords s).length < 2 ^ w ∧
           (rowSrcRows s).length + 2 < 2 ^ w
       | .inr () => True) ∧
      tblPtr + (rowTable a d).length < 2 ^ w ∧
      vecPtr + (allCanonicalRowSpecs a d).length < 2 ^ w ∧
      extScr + extractFolioVecScratch a d < 2 ^ w ∧
      (allCanonicalRowSpecs a d).length + 2 < 2 ^ w ∧
      2 * (a + d) * (a + d) + 4 < 2 ^ w ∧ a + d + 2 < 2 ^ w⌝ *
    Assn.list tblPtr (rowTable a d) *
    Assn.list srcPtr (realizeSrcWords src) *
    Assn.free vecPtr (allCanonicalRowSpecs a d).length *
    Assn.block extScr (extractFolioVecScratch a d)
  post := fun (a, d, src) args res => ⨆ (tblPtr : ℕ) (srcPtr : ℕ) (vecPtr : ℕ) (extScr : ℕ),
    ⌜args = [a, d, (allCanonicalRowSpecs a d).length, tblPtr, realizeSrcMode src, srcPtr, vecPtr, extScr] ∧
      res = 0⌝ *
    Assn.list tblPtr (rowTable a d) *
    Assn.list srcPtr (realizeSrcWords src) *
    Assn.list vecPtr (boolsToWords (realizeSrcVec a d src)) *
    Assn.block extScr (extractFolioVecScratch a d)

theorem realizeFillVec_meets {w : ℕ} {prog : Program} {f fillP extVecP : ℕ}
    (hproc : prog.procs[f]? = some (realizeFillVecProg fillP extVecP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hext : Meets w prog extVecP ((extractFolioVecSpec w).withCost fun x _ => extractFolioVecCost x.1 x.2.1 x.2.2)) :
    Meets w prog f ((realizeFillVecSpec w).withCost fun x _ => realizeFillVecCost x.1 x.2.1 x.2.2) := by
  sep_enter ⟨a, d, src⟩ with hsrcP htblW hvecW hextW hnrW hK2W hKW
  have hw1 : 1 < 2 ^ w := by wr_omega
  cases src with
  | inr u =>
    cases u
    simp only [realizeSrcMode, realizeSrcWords, realizeFillVecCost] at *
    sep_step -- if srcMode == 2
    sep_apply (show Assn.free vecPtr (allCanonicalRowSpecs a d).length =
        Assn.list vecPtr (List.replicate (allCanonicalRowSpecs a d).length 0) from rfl)
    sep_step from (List.replicate (allCanonicalRowSpecs a d).length 0, 1) -- fillP
    sep_apply (show Assn.list vecPtr (List.replicate (List.replicate (allCanonicalRowSpecs a d).length 0).length 1) =
        Assn.list vecPtr (boolsToWords (realizeSrcVec a d (Sum.inr ()))) by
      rw [List.length_replicate, realizeSrcVec, boolsToWords_replicate_true])
    sep_step -- return 0
  | inl s =>
    simp only [realizeSrcMode, realizeSrcWords, realizeFillVecCost] at *
    obtain ⟨hsV, hsW, hsPtrW, hsLenW⟩ := hsrcP
    have hmode_ne2 : rowSrcMode s ≠ 2 := by cases s <;> simp [rowSrcMode]
    sep_step -- if srcMode == 2 (else)
    sep_apply (free_le_block vecPtr (allCanonicalRowSpecs a d).length)
    sep_step from (a, d, s) -- extVecP
    sep_apply (show Assn.list vecPtr (folioPresenceVec a d (rowSrcRows s)) =
        Assn.list vecPtr (boolsToWords (folioPresenceBools a d (rowSrcRows s))) by
      rw [boolsToWords_folioPresenceBools])
    sep_step -- return 0
    exact hsW

/-- Bundled dead scratch blocks between `adjBuf` and `outPtr` (keeps `sep_step` low-atom). -/
def realizeDeadScr (hp a gn d : ℕ) : Assn :=
  Assn.block (hp + 5 + a * a) gn *
  Assn.block (hp + 5 + a * a + gn) (gfRowGenScratch a d) *
  Assn.block (hp + 5 + a * a + gn + gfRowGenScratch a d + (rowTable a d).length +
    (allCanonicalRowSpecs a d).length) (extractFolioVecScratch a d)

def realizeGenAndAdjSpace (a d gn : ℕ) : ℕ :=
  5 + a * a + gn + gfRowGenScratch a d + (rowTable a d).length

def realizeGenAndAdjCost (a d gn gm : ℕ) : ℕ :=
  gfGenRowTableCost a d + buildNamedAdjMatCost a gn gm + 120

/-- Bundled pure preconditions for `realizeGenAndAdjProg` (keeps `omega` contexts tiny!). -/
def RealizeGenAndAdjPre (w : ℕ) (G : Graph) (X : List ℕ) (d gPtr xPtr hp : ℕ) : Prop :=
  let a := X.length
  G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
  gPtr + G.encode.length < 2 ^ w ∧ xPtr + a < 2 ^ w ∧
  hp + realizeGenAndAdjSpace a d G.n < 2 ^ w ∧
  2 * G.m + 4 < 2 ^ w ∧ G.n + 2 < 2 ^ w ∧ a * a + 4 < 2 ^ w ∧
  (a + d) * (a + d) * 2 + 4 * (a + d) + 10 < 2 ^ w ∧
  (allCanonicalRowSpecs a d).length + 2 ^ ((a + d) * (a + d)) + 2 < 2 ^ w ∧
  (rowTable a d).length + 2 < 2 ^ w

def realizeGenAndAdjSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (G, X, d) args => ⨆ (gPtr : ℕ) (xPtr : ℕ) (hp : ℕ),
    let a := X.length
    ⌜args = [a, d, gPtr, xPtr, hp] ∧ RealizeGenAndAdjPre w G X d gPtr xPtr hp⌝ *
    Assn.list gPtr G.encode * Assn.list xPtr X *
    Assn.free hp (realizeGenAndAdjSpace a d G.n)
  post := fun (G, X, d) args vecPtr => ⨆ (gPtr : ℕ) (xPtr : ℕ) (hp : ℕ),
    let a := X.length
    let tblPtr := hp + 5 + a * a + G.n + gfRowGenScratch a d
    ⌜args = [a, d, gPtr, xPtr, hp] ∧ vecPtr = tblPtr + (rowTable a d).length⌝ *
    Assn.list gPtr G.encode * Assn.list xPtr X *
    Assn.list hp [(rowTable a d).length, (allCanonicalRowSpecs a d).length] *
    (hp + 2 ↦ tblPtr) * (hp + 3 ↦ 0) * (hp + 4 ↦ 0) *
    Assn.list (hp + 5) (flatBoolMat a fun i j => folioAdjBool G (X.getD i 0) (X.getD j 0)) *
    Assn.block (hp + 5 + a * a) G.n *
    Assn.block (hp + 5 + a * a + G.n) (gfRowGenScratch a d) *
    Assn.list tblPtr (rowTable a d)

private lemma free_split_genAdj (hp a gn genScrSz tblLen : ℕ) :
    Assn.free hp (5 + a * a + gn + genScrSz + tblLen) =
      Assn.free hp 2 *
      (hp + 2 ↦ 0) * (hp + 3 ↦ 0) * (hp + 4 ↦ 0) *
      Assn.free (hp + 5) (a * a) *
      Assn.free (hp + 5 + a * a) gn *
      Assn.free (hp + 5 + a * a + gn) genScrSz *
      Assn.free (hp + 5 + a * a + gn + genScrSz) tblLen := by
  rw [show 5 + a * a + gn + genScrSz + tblLen =
      2 + (3 + (a * a + (gn + (genScrSz + tblLen)))) by wr_omega]
  repeat rw [free_split]
  have h3 : Assn.free (hp + 2) 3 = (hp + 2 ↦ 0) * (hp + 3 ↦ 0) * (hp + 4 ↦ 0) := by
    simp [Assn.free, Assn.list, List.replicate_succ, mul_assoc]
  rw [h3]
  simp only [mul_assoc]

theorem realizeGenAndAdj_meets {w : ℕ} {prog : Program} {f genTblP buildAdjP : ℕ}
    (hproc : prog.procs[f]? = some (realizeGenAndAdjProg genTblP buildAdjP))
    (hgen : Meets w prog genTblP ((gfGenRowTableSpec w).withCost fun x _ => gfGenRowTableCost x.1 x.2))
    (hadj : Meets w prog buildAdjP ((buildNamedAdjMatSpec w).withCost fun x _ => buildNamedAdjMatCost x.2.length x.1.n x.1.m)) :
    Meets w prog f ((realizeGenAndAdjSpec w).withCost fun x _ =>
      realizeGenAndAdjCost x.2.1.length x.2.2 x.1.n x.1.m) := by
  sep_enter ⟨G, X, d⟩ with hpre
  wr_set a := X.length
  wr_set K := a + d
  wr_set tblLen := (rowTable a d).length
  wr_set genScrSz := gfRowGenScratch a d
  -- Extract ONLY compact bounds into context so `omega` certificates stay tiny!
  have hhpW : hp + 5 + a * a + G.n + genScrSz + tblLen < 2 ^ w := by
    have := hpre.2.2.2.2.2.1; unfold realizeGenAndAdjSpace at this; dsimp only [a, genScrSz, tblLen]; wr_omega
  have hgW : gPtr + G.encode.length < 2 ^ w := hpre.2.2.2.1
  have hG_enc_pos : 0 < G.encode.length := by simp [Graph.encode]
  have hK2W : K * K * 2 + 4 * K + 10 < 2 ^ w := hpre.2.2.2.2.2.2.2.2.2.1
  have hK2_lt : (a + d) * (a + d) < 2 ^ w := by dsimp only [K] at hK2W; wr_omega
  have hgs_eq0 : a + (2 * K + 2) + K * K + K * K + K * K + 2 = genScrSz := by
    unfold genScrSz gfRowGenScratch; rfl
  have hgs_lt : a + (2 * K + 2) + K * K + K * K + K * K + 2 < 2 ^ w := by wr_omega
  unfold realizeGenAndAdjSpace
  sep_apply (free_split_genAdj hp a G.n genScrSz tblLen)
  sep_apply (free_le_block hp 2)
  sep_apply (free_le_block (hp + 5) (a * a))
  sep_apply (free_le_block (hp + 5 + a * a) G.n)
  sep_step -- gn
  have hgn_eq : gn = G.n := by rw [‹gn = _›]; rfl
  subst hgn_eq
  sep_step -- K
  sep_step -- K2
  have hK2_eq : K2 = K * K := by rw [‹K2 = _›]
  subst hK2_eq
  sep_step -- adjBuf
  sep_step -- xIdxBuf
  sep_step -- genScr
  sep_step -- genScrSz
  have hgs_eq : genScrSz_1 = genScrSz := by rw [‹genScrSz_1 = _›]; exact hgs_eq0
  subst hgs_eq
  sep_step -- tblPtr
  have hxidx_eq : xIdxBuf = hp + 5 + a * a := ‹xIdxBuf = _›
  have hgscr_eq : genScr = xIdxBuf + G.n := ‹genScr = _›
  subst hgscr_eq; subst hxidx_eq
  have hnrW : (allCanonicalRowSpecs a d).length + 2 ^ (K * K) + 2 < 2 ^ w := hpre.2.2.2.2.2.2.2.2.2.2.1
  sep_step from (a, d) -- genTblP
  sep_step -- tblLen
  have htl_eq : tblLen_1 = tblLen := by rw [‹tblLen_1 = _›]; rfl
  subst htl_eq
  have hadj_aux : G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧ xPtr + a < 2 ^ w ∧
      2 * G.m + 4 < 2 ^ w ∧ G.n + 2 < 2 ^ w ∧ a * a + 4 < 2 ^ w :=
    ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2.1,
     hpre.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.1⟩
  rcases hadj_aux with ⟨hG, hX_nd, hX_lt, hxW, h2mW, hgnW, ha2W⟩
  sep_step from (G, X) -- buildAdjP
  sep_step -- mem[hp + 2] := tblPtr
  have hcr : (gfGenRowTableCost a d : ℤ) + (buildNamedAdjMatCost a G.n G.m : ℤ) + 100 ≤
      (realizeGenAndAdjCost a d G.n G.m : ℤ) := by
    unfold realizeGenAndAdjCost; push_cast; wr_omega
  refine SE.ret (EvalsTo.add (EvalsTo.reg 12) (EvalsTo.reg 14)
    (by simp only [argRegs, List.getD_cons_succ, List.getD_cons_zero]; wr_omega)) rfl rfl ?_
  simp only [argRegs, List.getD_cons_succ, List.getD_cons_zero, Spec.withCost, Outcome.value]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ gPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ xPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ hp) le_rfl)
  dsimp only
  have hret_pure : [a, d, gPtr, xPtr, hp] = [X.length, d, gPtr, xPtr, hp] ∧
      hp + 5 + a * a + G.n + genScrSz + tblLen =
      hp + 5 + X.length * X.length + G.n + gfRowGenScratch X.length d + (rowTable X.length d).length :=
    ⟨rfl, rfl⟩
  rw [pure_eq_one' hret_pure, one_mul]
  refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by simp only [Expr.size]; dsimp only [a] at hcr ⊢; wr_omega)) le_rfl) ?_
  rw [mul_comm Assn.gc]
  apply Assn.mul_le_mul_of_le _ le_rfl
  simp only [List.prod_cons, List.prod_nil, mul_one]
  generalize Assn.list gPtr G.encode = _B0
  generalize Assn.list xPtr X = _B1
  generalize Assn.list hp [tblLen, (allCanonicalRowSpecs a d).length] = _B2
  generalize (hp + 2 ↦ hp + 5 + a * a + G.n + genScrSz) = _B3
  generalize (hp + 3 ↦ 0) = _B4
  generalize (hp + 4 ↦ 0) = _B5
  generalize Assn.list (hp + 5) (flatBoolMat a fun i j => folioAdjBool G (X.getD i 0) (X.getD j 0)) = _B6
  generalize Assn.block (hp + 5 + a * a) G.n = _B7
  generalize Assn.block (hp + 5 + a * a + G.n) genScrSz = _B8
  generalize Assn.list (hp + 5 + a * a + G.n + genScrSz) (rowTable a d) = _B9
  exact le_of_eq (by ac_rfl)

def realizeSetupCost (a d gn gm : ℕ)
    (src : (List ConcreteRow ⊕ List (ConcreteRow × RowWitness)) ⊕ Unit) : ℕ :=
  realizeGenAndAdjCost a d gn gm + realizeFillVecCost a d src + 140

def RealizeSetupPre (w : ℕ) (G : Graph) (X : List ℕ) (d : ℕ)
    (src : (List ConcreteRow ⊕ List (ConcreteRow × RowWitness)) ⊕ Unit)
    (gPtr xPtr srcPtr hp : ℕ) : Prop :=
  G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
  (match src with
   | .inl s =>
       (∀ R ∈ rowSrcRows s, R.IsValid X.length ∧ R.graph.n + 2 < 2 ^ w ∧ R.graph.m + 2 < 2 ^ w) ∧
       (match s with
        | .inl _ => True
        | .inr entries => ∀ e ∈ entries, e.2.branches.length = e.1.graph.n ∧
            e.2.branchTrees.length = e.1.graph.n ∧ e.2.joinEdges.length = e.1.graph.m) ∧
       srcPtr + (rowSrcWords s).length < 2 ^ w ∧
       (rowSrcRows s).length + 2 < 2 ^ w
   | .inr () => True) ∧
  gPtr + G.encode.length < 2 ^ w ∧
  xPtr + X.length < 2 ^ w ∧
  hp + realizeSetupSpace X.length d G.n < 2 ^ w ∧
  2 * G.m + 4 < 2 ^ w ∧ G.n + 2 < 2 ^ w ∧
  X.length * X.length + 4 < 2 ^ w ∧
  (X.length + d) * (X.length + d) * 2 + 4 * (X.length + d) + 10 < 2 ^ w ∧
  (allCanonicalRowSpecs X.length d).length + 2 ^ ((X.length + d) * (X.length + d)) + 2 < 2 ^ w ∧
  (rowTable X.length d).length + 2 < 2 ^ w ∧
  maxRowBufLen X.length d + 4 < 2 ^ w

def realizeSetupSpec (w : ℕ) :
    Spec (Graph × List ℕ × ℕ × ((List ConcreteRow ⊕ List (ConcreteRow × RowWitness)) ⊕ Unit)) where
  pre := fun (G, X, d, src) args => ⨆ (gPtr : ℕ) (xPtr : ℕ) (srcPtr : ℕ) (hp : ℕ),
    ⌜args = [X.length, d, gPtr, xPtr, realizeSrcMode src, srcPtr, hp] ∧
      RealizeSetupPre w G X d src gPtr xPtr srcPtr hp⌝ *
    Assn.list gPtr G.encode *
    Assn.list xPtr X *
    Assn.list srcPtr (realizeSrcWords src) *
    Assn.free hp (realizeSetupSpace X.length d G.n)
  post := fun (G, X, d, src) args outPtr => ⨆ (gPtr : ℕ) (xPtr : ℕ) (srcPtr : ℕ) (hp : ℕ),
    let a := X.length
    let tblPtr := hp + 5 + a * a + G.n + gfRowGenScratch a d
    let vecPtr := tblPtr + (rowTable a d).length
    ⌜args = [a, d, gPtr, xPtr, realizeSrcMode src, srcPtr, hp] ∧
      outPtr = vecPtr + (allCanonicalRowSpecs a d).length + extractFolioVecScratch a d⌝ *
    Assn.list gPtr G.encode *
    Assn.list xPtr X *
    Assn.list srcPtr (realizeSrcWords src) *
    Assn.block hp 2 *
    (hp + 2 ↦ tblPtr) * (hp + 3 ↦ vecPtr) * (hp + 4 ↦ (allCanonicalRowSpecs a d).length) *
    Assn.list (hp + 5) (flatBoolMat a fun i j => folioAdjBool G (X.getD i 0) (X.getD j 0)) *
    Assn.list tblPtr (rowTable a d) *
    Assn.list vecPtr (boolsToWords (realizeSrcVec a d src)) *
    realizeDeadScr hp a G.n d

theorem realizeSetup_meets {w : ℕ} {prog : Program} {f genAdjP fillVecP : ℕ}
    (hproc : prog.procs[f]? = some (realizeSetupProg genAdjP fillVecP))
    (hga : Meets w prog genAdjP ((realizeGenAndAdjSpec w).withCost fun x _ =>
      realizeGenAndAdjCost x.2.1.length x.2.2 x.1.n x.1.m))
    (hfv : Meets w prog fillVecP ((realizeFillVecSpec w).withCost fun x _ => realizeFillVecCost x.1 x.2.1 x.2.2)) :
    Meets w prog f ((realizeSetupSpec w).withCost fun x _ =>
      realizeSetupCost x.2.1.length x.2.2.1 x.1.n x.1.m x.2.2.2) := by
  sep_enter ⟨G, X, d, src⟩ with hpre
  wr_set K := X.length + d
  wr_set gaSp := realizeGenAndAdjSpace X.length d G.n
  wr_set numRows := (allCanonicalRowSpecs X.length d).length
  wr_set extScrSz := extractFolioVecScratch X.length d
  wr_set tblPtr0 := hp + 5 + X.length * X.length + G.n + gfRowGenScratch X.length d
  wr_set vecPtr0 := tblPtr0 + (rowTable X.length d).length
  have hvp_eq0 : hp + gaSp = vecPtr0 := by
    dsimp only [gaSp, realizeGenAndAdjSpace, vecPtr0, tblPtr0]; wr_omega
  have hsp_eq : realizeSetupSpace X.length d G.n = gaSp + (numRows + extScrSz) := by
    unfold realizeSetupSpace; dsimp only [gaSp, realizeGenAndAdjSpace, numRows, extScrSz]; wr_omega
  have hhpW : vecPtr0 + numRows + extScrSz < 2 ^ w := by
    have := hpre.2.2.2.2.2.2.1; rw [hsp_eq] at this; wr_omega
  have hgaPre : RealizeGenAndAdjPre w G X d gPtr xPtr hp :=
    ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2.1, hpre.2.2.2.2.2.1, by change hp + gaSp < 2 ^ w; wr_omega,
     hpre.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.1,
     hpre.2.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hK2W : K * K * 2 + 4 * K + 10 < 2 ^ w := hpre.2.2.2.2.2.2.2.2.2.2.1
  have h2K2W : 2 * (X.length + d) * (X.length + d) + 4 < 2 ^ w := by dsimp only [K] at hK2W; wr_nlinarith
  have hK2_lt : (X.length + d) * (X.length + d) < 2 ^ w := by dsimp only [K] at hK2W; wr_omega
  have hes_eq0 : 4 * (K * K) + 3 * K + 3 * X.length + 3 = extScrSz := by
    unfold extScrSz extractFolioVecScratch rowIsoScratch; dsimp only [K]; ring
  rw [hsp_eq]
  sep_apply (free_split hp gaSp (numRows + extScrSz))
  sep_apply (show Assn.free (hp + gaSp) (numRows + extScrSz) =
      Assn.free vecPtr0 numRows * Assn.free (vecPtr0 + numRows) extScrSz by
    rw [hvp_eq0, free_split])
  sep_apply (free_le_block (vecPtr0 + numRows) extScrSz)
  have hsrcP := hpre.2.2.2.1
  have hnr2W : numRows + 2 < 2 ^ w := by have := hpre.2.2.2.2.2.2.2.2.2.2.2.1; dsimp only [numRows]; wr_omega
  have h4K2W : 4 * (K * K) + 3 * K + 3 * X.length + 3 < 2 ^ w := by wr_omega
  have htblW : tblPtr0 + (rowTable X.length d).length < 2 ^ w := by dsimp only [vecPtr0] at hhpW; wr_omega
  have hKW : K + 4 < 2 ^ w := by wr_omega
  clear hpre hvp_eq0 hsp_eq
  sep_step from (G, X, d) -- vecPtr := genAdjP(...)
  clear hgaPre
  have hvp_eq : vecPtr = vecPtr0 := ‹vecPtr = _›
  subst hvp_eq
  sep_step -- tblPtr := mem[hp + 2]
  have htp_eq : tblPtr = tblPtr0 := by rw [‹tblPtr = _›]
  subst htp_eq
  sep_step -- numRows := mem[hp + 1]
  have hnr_eq : numRows_1 = numRows := by rw [‹numRows_1 = _›]; rfl
  subst hnr_eq
  sep_step -- extScr
  sep_step from (X.length, d, src) -- fillVecP
  clear hsrcP htblW hnr2W hK2W hKW
  sep_step -- mem[hp + 3] := vecPtr
  sep_step -- mem[hp + 4] := numRows
  sep_step -- K
  have hK_eq : K_1 = K := hK_1
  subst hK_eq
  sep_step -- K2
  sep_step -- extScrSz
  have hes_eq : extScrSz_1 = extScrSz := by rw [‹extScrSz_1 = _›]; exact hes_eq0
  subst hes_eq
  sep_apply (Assn.list_le_block (a := hp) (l := [(rowTable X.length d).length, numRows]) rfl)
  sep_apply (show Assn.block (hp + 5 + X.length * X.length) G.n *
      Assn.block (hp + 5 + X.length * X.length + G.n) (gfRowGenScratch X.length d) *
      Assn.block (vecPtr0 + numRows) extScrSz = realizeDeadScr hp X.length G.n d by
    simp only [realizeDeadScr, vecPtr0, tblPtr0, numRows, extScrSz])
  have hcr : (realizeGenAndAdjCost X.length d G.n G.m : ℤ) + (realizeFillVecCost X.length d src : ℤ) + 120 ≤
      (realizeSetupCost X.length d G.n G.m src : ℤ) := by
    unfold realizeSetupCost; push_cast; wr_omega
  refine SE.ret (EvalsTo.add (EvalsTo.reg 10) (EvalsTo.reg 14)
    (by simp only [argRegs, List.getD_cons_succ, List.getD_cons_zero]; wr_omega)) rfl rfl ?_
  simp only [argRegs, List.getD_cons_succ, List.getD_cons_zero, Spec.withCost, Outcome.value]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ gPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ xPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ srcPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ hp) le_rfl)
  dsimp only
  have hret_pure : [X.length, d, gPtr, xPtr, realizeSrcMode src, srcPtr, hp] =
      [X.length, d, gPtr, xPtr, realizeSrcMode src, srcPtr, hp] ∧
      vecPtr0 + numRows + extScrSz =
      hp + 5 + X.length * X.length + G.n + gfRowGenScratch X.length d + (rowTable X.length d).length +
        (allCanonicalRowSpecs X.length d).length + extractFolioVecScratch X.length d :=
    ⟨rfl, by simp only [vecPtr0, tblPtr0, numRows, extScrSz]⟩
  rw [pure_eq_one' hret_pure, one_mul]
  refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by simp only [Expr.size]; wr_omega)) le_rfl) ?_
  rw [mul_comm Assn.gc]
  apply Assn.mul_le_mul_of_le _ le_rfl
  simp only [List.prod_cons, List.prod_nil, mul_one]
  generalize Assn.list gPtr G.encode = _C0
  generalize Assn.list xPtr X = _C1
  generalize Assn.list srcPtr (realizeSrcWords src) = _C2
  generalize Assn.block hp 2 = _C3
  generalize (hp + 2 ↦ tblPtr0) = _C4
  generalize (hp + 3 ↦ vecPtr0) = _C5
  generalize (hp + 4 ↦ numRows) = _C6
  generalize Assn.list (hp + 5) (flatBoolMat X.length fun i j => folioAdjBool G (X.getD i 0) (X.getD j 0)) = _C7
  generalize Assn.list tblPtr0 (rowTable X.length d) = _C8
  generalize Assn.list vecPtr0 (boolsToWords (realizeSrcVec X.length d src)) = _C9
  generalize realizeDeadScr hp X.length G.n d = _C10
  exact le_of_eq (by ac_rfl)

private lemma realizeFromSrc_pre_block {hp a gn d : ℕ}
    {adjMat : ℕ → ℕ → Bool} {vec : List Bool}
    (hvec : vec.length = (allCanonicalRowSpecs a d).length) :
    (hp + 2 ↦ hp + 5 + a * a + gn + gfRowGenScratch a d) *
      (hp + 3 ↦ hp + 5 + a * a + gn + gfRowGenScratch a d + (rowTable a d).length) *
      (hp + 4 ↦ (allCanonicalRowSpecs a d).length) *
      Assn.list (hp + 5) (flatBoolMat a adjMat) *
      Assn.list (hp + 5 + a * a + gn + gfRowGenScratch a d) (rowTable a d) *
      Assn.list (hp + 5 + a * a + gn + gfRowGenScratch a d + (rowTable a d).length) (boolsToWords vec) *
      realizeDeadScr hp a gn d ≤
      Assn.block (hp + 2) (hp + realizeSetupSpace a d gn - (hp + 2)) := by
  unfold realizeDeadScr realizeSetupSpace
  have h3 : (hp + 2 ↦ hp + 5 + a * a + gn + gfRowGenScratch a d) *
      (hp + 3 ↦ hp + 5 + a * a + gn + gfRowGenScratch a d + (rowTable a d).length) *
      (hp + 4 ↦ (allCanonicalRowSpecs a d).length) ≤ Assn.block (hp + 2) 3 := by
    calc _ ≤ Assn.block (hp + 2) 1 * Assn.block (hp + 3) 1 * Assn.block (hp + 4) 1 :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            (pt_le_block (hp + 2) _) (pt_le_block (hp + 3) _)) (pt_le_block (hp + 4) _)
      _ = Assn.block (hp + 2) 3 := by
          rw [block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
  wr_set genScrSz := gfRowGenScratch a d
  wr_set tblLen := (rowTable a d).length
  wr_set numRows := (allCanonicalRowSpecs a d).length
  wr_set extScrSz := extractFolioVecScratch a d
  calc _ = ((hp + 2 ↦ hp + 5 + a * a + gn + genScrSz) *
            (hp + 3 ↦ hp + 5 + a * a + gn + genScrSz + tblLen) * (hp + 4 ↦ numRows)) *
          Assn.list (hp + 5) (flatBoolMat a adjMat) *
          Assn.block (hp + 5 + a * a) gn *
          Assn.block (hp + 5 + a * a + gn) genScrSz *
          Assn.list (hp + 5 + a * a + gn + genScrSz) (rowTable a d) *
          Assn.list (hp + 5 + a * a + gn + genScrSz + tblLen) (boolsToWords vec) *
          Assn.block (hp + 5 + a * a + gn + genScrSz + tblLen + numRows) extScrSz := by ac_rfl
    _ ≤ Assn.block (hp + 2) 3 *
          Assn.block (hp + 5) (a * a) * Assn.block (hp + 5 + a * a) gn *
          Assn.block (hp + 5 + a * a + gn) genScrSz *
          Assn.block (hp + 5 + a * a + gn + genScrSz) tblLen *
          Assn.block (hp + 5 + a * a + gn + genScrSz + tblLen) numRows *
          Assn.block (hp + 5 + a * a + gn + genScrSz + tblLen + numRows) extScrSz :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h3 (Assn.list_le_block (flatBoolMat_length ..))) le_rfl) le_rfl)
          (Assn.list_le_block rfl)) (Assn.list_le_block (by simp [boolsToWords, hvec]))) le_rfl
    _ = _ := by
        rw [block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega),
          block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
        congr 1; wr_omega

theorem realizeFromSrc_meets {w : ℕ} {prog : Program} {f setupP findBumpP : ℕ}
    (hproc : prog.procs[f]? = some (realizeFromSrcProg setupP findBumpP))
    (hsetup : Meets w prog setupP ((realizeSetupSpec w).withCost fun x _ =>
      realizeSetupCost x.2.1.length x.2.2.1 x.1.n x.1.m x.2.2.2))
    (hfind : Meets w prog findBumpP ((findRealizingGraphBumpSpec w).withCost fun x _ => findRealizingGraphBumpCost x.1 x.2.1 x.2.2.1)) :
    Meets w prog f ((realizeFromSrcSpec w).withCost fun x _ =>
      realizeFromSrcCost x.2.1.length x.2.2.1 x.2.2.2.1 x.1.n x.1.m x.2.2.2.2.2.1) := by
  sep_enter ⟨G, X, d, B, checkAdj, src, r⟩ with hpre
  wr_set a := X.length
  wr_set numRows := (allCanonicalRowSpecs a d).length
  wr_set setupSp := realizeSetupSpace a d G.n
  wr_set bumpSp := realizeBumpSpace a d B
  wr_set outP0 := hp + 5 + a * a + G.n + gfRowGenScratch a d + (rowTable a d).length +
    (allCanonicalRowSpecs a d).length + extractFolioVecScratch a d
  have hsp_sum : realizeFromSrcSpace a d B G.n = setupSp + bumpSp := rfl
  have hsp_eq : realizeFromSrcSpace a d B G.n + r = setupSp + (bumpSp + r) := by wr_omega
  have houtP0_eq : hp + setupSp = outP0 := by
    dsimp only [setupSp, realizeSetupSpace, outP0]; wr_omega
  have hhpW : hp + setupSp + bumpSp + r < 2 ^ w := by
    have := hpre.2.2.2.2.2.2.2.2.2.1; rw [hsp_sum] at this; wr_omega
  have hvec_len : (realizeSrcVec a d src).length = numRows := by
    cases src with
    | inl s => exact folioPresenceBools_length a d (rowSrcRows s)
    | inr u => cases u; simp [realizeSrcVec, numRows]
  have hsetupPre : RealizeSetupPre w G X d src gPtr xPtr srcPtr hp := by
    have ha2 : a * a ≤ B * B := Nat.mul_le_mul hpre.2.2.2.1 hpre.2.2.2.1
    have hBW : B * B + 4 < 2 ^ w := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2.2.1,
      hpre.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.1, by change hp + setupSp < 2 ^ w; wr_omega,
      hpre.2.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.2.1, by dsimp only [a] at ha2; wr_omega,
      hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  rw [hsp_eq]
  sep_apply (free_split hp setupSp (bumpSp + r))
  sep_apply (show Assn.free (hp + setupSp) (bumpSp + r) = Assn.free outP0 (bumpSp + r) by rw [houtP0_eq])
  sep_step from (G, X, d, src) -- outPtr := setupP(...)
  have hout_eq : outPtr = outP0 := ‹outPtr = _›
  subst hout_eq
  sep_step -- tblPtr := mem[hp + 2]
  sep_step -- vecPtr := mem[hp + 3]
  sep_step -- numRows := mem[hp + 4]
  sep_step -- adjBuf := hp + 5
  have hvecW : vecPtr + (allCanonicalRowSpecs a d).length < 2 ^ w := by
    rw [‹vecPtr = _›]; dsimp only [a, outP0] at houtP0_eq hhpW ⊢; wr_omega
  have htblW : tblPtr + (rowTable a d).length < 2 ^ w := by
    rw [‹tblPtr = _›]; dsimp only [a, outP0] at houtP0_eq hhpW ⊢; wr_omega
  have hadjW : hp + 5 + a * a < 2 ^ w := by
    dsimp only [a, outP0] at houtP0_eq hhpW ⊢; wr_omega
  have hfind_aux : a ≤ B ∧ (checkAdj = 0 ∨ checkAdj = 1) ∧
      (∃ H₀ : Graph, H₀.IsSimple ∧ a ≤ H₀.n ∧ H₀.n ≤ B ∧
        (if checkAdj = 1 then matchesFolioAndAdj a d (realizeSrcVec a d src) (fun i j => folioAdjBool G (X.getD i 0) (X.getD j 0)) H₀
         else matchesFolio a d (realizeSrcVec a d src) H₀) = true) ∧
      B * B + 4 < 2 ^ w ∧ a + d + 4 < 2 ^ w ∧ maxRowBufLen a d + 4 < 2 ^ w ∧ numRows + 2 < 2 ^ w := by
    have hK2 := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hnr := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨hpre.2.2.2.1, hpre.2.2.2.2.1, hpre.2.2.2.2.2.2.1,
      hpre.2.2.2.2.2.2.2.2.2.2.2.2.1, by wr_omega, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, by dsimp only [numRows]; wr_omega⟩
  rcases hfind_aux with ⟨hXB, hca, hex, hBW, hadW, hmW, hnr2W⟩
  sep_step from (a, d, B, checkAdj, fun i j => folioAdjBool G (X.getD i 0) (X.getD j 0),
      realizeSrcVec a d src, r) -- v := findBumpP(...)
  have hH_enc : H.encode.length = 2 + 2 * H.m := by simp [Graph.encode, encPairs, Graph.m]; wr_omega
  sep_step -- hm := mem[outPtr + 1]
  have hhm_eq : hm = H.m := by rw [‹hm = _›]; rfl
  subst hhm_eq
  refine se_unpack_block (pre := [Assn.list gPtr G.encode, Assn.list xPtr X, Assn.list srcPtr (realizeSrcWords src)])
    (post := _) fun hdr hhdr_len => ?_
  rcases hdr with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hhdr_len
  sep_step -- mem[hp] := outPtr
  sep_step -- mem[hp + 1] := 2 + hm + hm
  have hhdr : Assn.list hp (([x0, x1].set 0 outP0).set 1 (2 + H.m + H.m)) =
      (hp ↦ outP0) * (hp + 1 ↦ H.encode.length) := by
    rw [show 2 + H.m + H.m = H.encode.length by wr_omega]; simp [Assn.list]
  sep_apply hhdr
  have hpre_blk := realizeFromSrc_pre_block (hp := hp) (a := a) (gn := G.n) (d := d)
    (adjMat := fun i j => folioAdjBool G (X.getD i 0) (X.getD j 0)) hvec_len
  rw [houtP0_eq] at hpre_blk
  sep_apply hpre_blk
  have hcr : (realizeSetupCost a d G.n G.m src : ℤ) + (findRealizingGraphBumpCost a d B : ℤ) + 80 ≤
      (realizeFromSrcCost a d B G.n G.m src : ℤ) := by
    cases src <;> simp only [realizeFromSrcCost, realizeSetupCost, realizeGenAndAdjCost, realizeFillVecCost] <;> push_cast <;> wr_omega
  refine SE.ret (EvalsTo.reg 13) rfl rfl ?_
  simp only [argRegs, List.getD_cons_succ, List.getD_cons_zero, Spec.withCost, Outcome.value]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ gPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ xPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ srcPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ hp) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ outP0) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ H) le_rfl)
  have hv_le : v ≤ hp + realizeFromSrcSpace X.length d B G.n := by
    change v ≤ hp + (setupSp + bumpSp); wr_omega
  have houtP0_ge : hp + 2 ≤ outP0 := by dsimp only [outP0]; wr_omega
  have hret_pure : [a, d, checkAdj, gPtr, xPtr, realizeSrcMode src, srcPtr, hp] =
      [X.length, d, checkAdj, gPtr, xPtr, realizeSrcMode src, srcPtr, hp] ∧
      hp + 2 ≤ outP0 ∧ outP0 + H.encode.length ≤ v ∧
      v ≤ hp + realizeFromSrcSpace X.length d B G.n ∧
      H.IsSimple ∧ X.length ≤ H.n ∧ H.n ≤ B ∧
      (if checkAdj = 1 then
        matchesFolioAndAdj X.length d (realizeSrcVec X.length d src) (fun i j => folioAdjBool G (X.getD i 0) (X.getD j 0)) H
       else matchesFolio X.length d (realizeSrcVec X.length d src) H) = true :=
    ⟨rfl, houtP0_ge, by wr_omega, hv_le, ‹H.IsSimple›, by wr_omega, by wr_omega,
     ‹(if checkAdj = 1 then _ else _) = true›⟩
  rw [pure_eq_one' hret_pure, one_mul]
  refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by simp only [Expr.size]; dsimp only [a] at hcr ⊢; wr_omega)) le_rfl) ?_
  rw [mul_comm Assn.gc]
  apply Assn.mul_le_mul_of_le _ le_rfl
  simp only [List.prod_cons, List.prod_nil, mul_one]
  generalize Assn.list gPtr G.encode = _D0
  generalize Assn.list xPtr X = _D1
  generalize Assn.list srcPtr (realizeSrcWords src) = _D2
  generalize (hp ↦ outP0) = _D3
  generalize (hp + 1 ↦ H.encode.length) = _folioApex
  generalize Assn.block (hp + 2) (outP0 - (hp + 2)) = _D5
  generalize Assn.list outP0 H.encode = _D6
  generalize Assn.block (outP0 + H.encode.length) (v - (outP0 + H.encode.length)) = _D7
  generalize Assn.free v r = _D8
  exact le_of_eq (by ac_rfl)

/-- Deterministic linkable module for the end-to-end Operation 1 realizer. -/
def rmRealizeMod : Module String := ⟨[
  ("rm_buildNamedAdjEdges", fun _ => buildNamedAdjEdgesProg),
  ("rm_buildNamedAdjMat", fun idx => buildNamedAdjMatProg (idx "fill") (idx "rm_initXIdx") (idx "rm_buildNamedAdjEdges")),
  ("rm_findRealizingGraphBump", fun idx => findRealizingGraphBumpProg (idx "rm_tryOrderN")),
  ("rm_realizeFillVec", fun idx => realizeFillVecProg (idx "fill") (idx "rm_extractFolioVec")),
  ("rm_realizeGenAndAdj", fun idx => realizeGenAndAdjProg (idx "gfGenRowTable") (idx "rm_buildNamedAdjMat")),
  ("rm_realizeSetup", fun idx => realizeSetupProg (idx "rm_realizeGenAndAdj") (idx "rm_realizeFillVec")),
  ("rm_realizeFromSrc", fun idx => realizeFromSrcProg (idx "rm_realizeSetup") (idx "rm_findRealizingGraphBump"))
]⟩

theorem rmRealizeMod_noRand : rmRealizeMod.NoRand := by
  unfold rmRealizeMod; wram_no_rand

end MinorDecomp

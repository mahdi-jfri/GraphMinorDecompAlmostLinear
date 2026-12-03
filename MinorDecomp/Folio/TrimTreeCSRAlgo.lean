module

public import MinorDecomp.Folio.Contract
public import MinorDecomp.Folio.TrimTreeMath
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Ring

/-!
# Linear-Time Branch Spanning-Tree Trimming (`trimBranchTreeProg`)

Implements and verifies `trimBranchTreeProg`, the linear-time spanning-tree trimmer used by
Lemma 14.2 (Section 14: *"trim the final trees once"*).

Decomposed into six small single-purpose procedures:
1. `markVIdxProg`: marks `vIdx[B[k]] := k`.
2. `clearVIdxProg`: restores `vIdx[B[k]] := G.n`.
3. `countLocalDegProg`: counts local degrees `localDegList G B E E.length`.
4. `prefixSumLocalOffProg`: computes CSR offset arrays `off` and `cur`.
5. `scatterLocalCSRProg`: scatters local CSR neighbor and edge-ID arrays `toArr`, `eidArr`.
6. `bfsSpanningTreeProg`: runs BFS from `0` over the local CSR, emitting a spanning tree `T ⊆ E`.
7. `trimBranchTreeProg`: straight-line composition in `O(|B| + |E| + 1)` time.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: `markVIdxProg` and `clearVIdxProg` -/

wram_def markVIdxProg (bLen, bPtr, vIdxPtr) {
  k := 0
  while k < bLen {
    bk := mem[bPtr + k]
    mem[vIdxPtr + bk] := k
    k := k + 1
  }
  return 0
}

def markVIdxSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (n, B) args => ⨆ (bPtr : ℕ) (vIdxPtr : ℕ),
    ⌜args = [B.length, bPtr, vIdxPtr] ∧
      B.Nodup ∧ (∀ v ∈ B, v < n) ∧
      bPtr + B.length < 2 ^ w ∧ vIdxPtr + n < 2 ^ w ∧
      n + 2 < 2 ^ w ∧ B.length + 2 < 2 ^ w⌝ *
    Assn.list bPtr B *
    Assn.list vIdxPtr (List.replicate n n)
  post := fun (n, B) args res => ⨆ (bPtr : ℕ) (vIdxPtr : ℕ),
    ⌜args = [B.length, bPtr, vIdxPtr] ∧ res = 0⌝ *
    Assn.list bPtr B *
    Assn.list vIdxPtr (vIdxPrefix n B B.length)

def markVIdxCost (bLen : ℕ) : ℕ := 30 * bLen + 25

set_option maxHeartbeats 600000 in
theorem markVIdx_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some markVIdxProg) :
    Meets w prog f ((markVIdxSpec w).withCost fun x _ => markVIdxCost x.2.length) := by
  sep_enter ⟨n, B⟩ with hnd hlt hbW hvW hnW hblW
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step -- k := 0
  sep_apply (show Assn.list vIdxPtr (List.replicate n n) = Assn.list vIdxPtr (vIdxPrefix n B 0) by
    rw [vIdxPrefix_zero])
  sep_while
    (fun (st : ℕ × ℕ) =>
      let k := st.1; let bk_ := st.2
      ⟨[B.length, bPtr, vIdxPtr, k, bk_],
       k ≤ B.length,
       30 * (B.length - k) + 15,
       [Assn.list bPtr B, Assn.list vIdxPtr (vIdxPrefix n B k)]⟩)
    (fun st => B.length - st.1)
    from (0, 0)
    with ⟨k, bk_⟩
  · have hk_lt : k < B.length := by wr_omega
    have hbk_lt : B[k]'hk_lt < n := hlt _ (List.getElem_mem hk_lt)
    have hv_len : (vIdxPrefix n B k).length = n := vIdxPrefix_length n B k
    sep_step -- bk := mem[bPtr + k]
    sep_step -- mem[vIdxPtr + bk] := k
    sep_apply (show Assn.list vIdxPtr ((vIdxPrefix n B k).set (B[k]'hk_lt) k) =
        Assn.list vIdxPtr (vIdxPrefix n B (k + 1)) by rw [vIdxPrefix_succ hnd hlt hk_lt])
    sep_step -- k := k + 1
  · have hkeq : k = B.length := by wr_omega
    subst hkeq
    sep_step -- return 0
  · unfold markVIdxCost; push_cast; wr_omega

wram_def clearVIdxProg (n, bLen, bPtr, vIdxPtr) {
  k := 0
  while k < bLen {
    bk := mem[bPtr + k]
    mem[vIdxPtr + bk] := n
    k := k + 1
  }
  return 0
}

def clearVIdxSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (n, B) args => ⨆ (bPtr : ℕ) (vIdxPtr : ℕ),
    ⌜args = [n, B.length, bPtr, vIdxPtr] ∧
      B.Nodup ∧ (∀ v ∈ B, v < n) ∧
      bPtr + B.length < 2 ^ w ∧ vIdxPtr + n < 2 ^ w ∧
      n + 2 < 2 ^ w ∧ B.length + 2 < 2 ^ w⌝ *
    Assn.list bPtr B *
    Assn.list vIdxPtr (vIdxPrefix n B B.length)
  post := fun (n, B) args res => ⨆ (bPtr : ℕ) (vIdxPtr : ℕ),
    ⌜args = [n, B.length, bPtr, vIdxPtr] ∧ res = 0⌝ *
    Assn.list bPtr B *
    Assn.list vIdxPtr (List.replicate n n)

def clearVIdxCost (bLen : ℕ) : ℕ := 30 * bLen + 25

set_option maxHeartbeats 600000 in
theorem clearVIdx_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some clearVIdxProg) :
    Meets w prog f ((clearVIdxSpec w).withCost fun x _ => clearVIdxCost x.2.length) := by
  sep_enter ⟨n, B⟩ with hnd hlt hbW hvW hnW hblW
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step -- k := 0
  sep_apply (show Assn.list vIdxPtr (vIdxPrefix n B B.length) =
      Assn.list vIdxPtr (vIdxClearPrefix n B 0) by rw [vIdxClearPrefix_zero])
  sep_while
    (fun (st : ℕ × ℕ) =>
      let k := st.1; let bk_ := st.2
      ⟨[n, B.length, bPtr, vIdxPtr, k, bk_],
       k ≤ B.length,
       30 * (B.length - k) + 15,
       [Assn.list bPtr B, Assn.list vIdxPtr (vIdxClearPrefix n B k)]⟩)
    (fun st => B.length - st.1)
    from (0, 0)
    with ⟨k, bk_⟩
  · have hk_lt : k < B.length := by wr_omega
    have hbk_lt : B[k]'hk_lt < n := hlt _ (List.getElem_mem hk_lt)
    have hv_len : (vIdxClearPrefix n B k).length = n := vIdxClearPrefix_length n B k
    sep_step -- bk := mem[bPtr + k]
    sep_step -- mem[vIdxPtr + bk] := n
    sep_apply (show Assn.list vIdxPtr ((vIdxClearPrefix n B k).set (B[k]'hk_lt) n) =
        Assn.list vIdxPtr (vIdxClearPrefix n B (k + 1)) by rw [vIdxClearPrefix_succ hnd hlt hk_lt])
    sep_step -- k := k + 1
  · have hkeq : k = B.length := by wr_omega
    subst hkeq
    sep_apply (show Assn.list vIdxPtr (vIdxClearPrefix n B B.length) =
        Assn.list vIdxPtr (List.replicate n n) by rw [vIdxClearPrefix_full])
    sep_step -- return 0
  · unfold clearVIdxCost; push_cast; wr_omega

/-! ## Section 2: `countLocalDegProg` and `prefixSumLocalOffProg` -/

wram_def countLocalDegProg (fillP : ℕ) (gPtr, bLen, eLen, ePtr, vIdxPtr, deg) {
  x := fillP(deg, bLen, 0)
  j := 0
  while j < eLen {
    eid := mem[ePtr + j]
    u := mem[gPtr + 2 + eid + eid]
    v := mem[gPtr + 2 + eid + eid + 1]
    iu := mem[vIdxPtr + u]
    iv := mem[vIdxPtr + v]
    if iu < bLen {
      if iv < bLen {
        if iu == iv {
          skip
        } else {
          du := mem[deg + iu]
          mem[deg + iu] := du + 1
          dv := mem[deg + iv]
          mem[deg + iv] := dv + 1
        }
      } else {
        skip
      }
    } else {
      skip
    }
    j := j + 1
  }
  return 0
}

def countLocalDegSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ) where
  pre := fun (G, B, E) args => ⨆ (gPtr : ℕ) (ePtr : ℕ) (vIdxPtr : ℕ) (deg : ℕ),
    ⌜args = [gPtr, B.length, E.length, ePtr, vIdxPtr, deg] ∧
      G.IsValid ∧ (∀ eid ∈ E, eid < G.m) ∧
      gPtr + G.encode.length < 2 ^ w ∧ ePtr + E.length < 2 ^ w ∧
      vIdxPtr + G.n < 2 ^ w ∧ deg + B.length < 2 ^ w ∧
      G.n + 2 < 2 ^ w ∧ G.m * 2 + 4 < 2 ^ w ∧
      B.length + 2 < 2 ^ w ∧ 2 * E.length + 4 < 2 ^ w⌝ *
    Assn.list gPtr G.encode *
    Assn.list ePtr E *
    Assn.list vIdxPtr (vIdxPrefix G.n B B.length) *
    Assn.block deg B.length
  post := fun (G, B, E) args res => ⨆ (gPtr : ℕ) (ePtr : ℕ) (vIdxPtr : ℕ) (deg : ℕ),
    ⌜args = [gPtr, B.length, E.length, ePtr, vIdxPtr, deg] ∧ res = 0⌝ *
    Assn.list gPtr G.encode *
    Assn.list ePtr E *
    Assn.list vIdxPtr (vIdxPrefix G.n B B.length) *
    Assn.list deg (localDegList G B E E.length)

def countLocalDegCost (bLen eLen : ℕ) : ℕ := 16 * bLen + 115 * eLen + 50

set_option maxHeartbeats 800000 in
theorem countLocalDeg_meets {w : ℕ} {prog : Program} {f fillP : ℕ}
    (hp : prog.procs[f]? = some (countLocalDegProg fillP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w prog f ((countLocalDegSpec w).withCost fun x _ => countLocalDegCost x.2.1.length x.2.2.length) := by
  sep_enter ⟨G, B, E⟩ with hG hE_lt hgW heW hvW hdegW hnW hmW hblW helW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hgn_len : G.encode.length = 2 + 2 * G.m := graph_encode_len_trim G
  wr_set vIdxFull := vIdxPrefix G.n B B.length
  have hvFull_len : vIdxFull.length = G.n := vIdxPrefix_length G.n B B.length
  refine se_unpack_block (pre := [Assn.list gPtr G.encode, Assn.list ePtr E, Assn.list vIdxPtr vIdxFull])
    (post := []) fun deg0 hdeg0 => ?_
  sep_step from (deg0, 0) -- fillP(deg, bLen, 0)
  sep_apply (show Assn.list deg (List.replicate deg0.length 0) = Assn.list deg (localDegList G B E 0) by
    rw [hdeg0, localDegList_zero])
  sep_step -- j := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let j := st.1; let eid_ := st.2.1; let u_ := st.2.2.1; let v_ := st.2.2.2.1
      let iu_ := st.2.2.2.2.1; let iv_ := st.2.2.2.2.2.1; let du_ := st.2.2.2.2.2.2.1; let dv_ := st.2.2.2.2.2.2.2
      ⟨[gPtr, B.length, E.length, ePtr, vIdxPtr, deg, 0, j, eid_, u_, v_, iu_, iv_, du_, dv_],
       j ≤ E.length,
       115 * (E.length - j) + 20,
       [Assn.list gPtr G.encode, Assn.list ePtr E, Assn.list vIdxPtr vIdxFull,
        Assn.list deg (localDegList G B E j)]⟩)
    (fun st => E.length - st.1)
    from (0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨j, eid_, u_, v_, iu_, iv_, du_, dv_⟩
  · have hj_lt : j < E.length := by wr_omega
    wr_set ej := E[j]'hj_lt
    have hej_lt : ej < G.m := hE_lt ej (List.getElem_mem hj_lt)
    have hedge_lt := hG (G.edges[ej]'hej_lt) (List.getElem_mem hej_lt)
    have hge1 := graph_enc_edge1_getD G hej_lt
    have hge2 := graph_enc_edge2_getD G hej_lt
    have hu_lt : (G.edges.getD ej (0, 0)).1 < G.n := by rw [List.getD_eq_getElem _ _ hej_lt]; exact hedge_lt.1
    have hv_lt : (G.edges.getD ej (0, 0)).2 < G.n := by rw [List.getD_eq_getElem _ _ hej_lt]; exact hedge_lt.2
    have hdl_len : (localDegList G B E j).length = B.length := localDegList_length G B E j
    sep_step -- eid
    sep_step -- u
    have hu_eq : u = (G.edges.getD ej (0, 0)).1 := by rw [hu]; convert hge1 using 2; wr_omega
    subst hu_eq
    sep_step -- v
    have hv_eq : v = (G.edges.getD ej (0, 0)).2 := by rw [hv]; convert hge2 using 2; wr_omega
    subst hv_eq
    sep_step -- iu
    sep_step -- iv
    have hiu_eq : iu = vIdxFull.getD (G.edges.getD ej (0, 0)).1 G.n := by
      rw [hiu]; symm; exact List.getD_eq_getElem _ _ (by wr_omega)
    have hiv_eq : iv = vIdxFull.getD (G.edges.getD ej (0, 0)).2 G.n := by
      rw [hiv]; symm; exact List.getD_eq_getElem _ _ (by wr_omega)
    have hiu_eq' : iu = (vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj_lt) (0, 0)).1 G.n := hiu_eq
    have hiv_eq' : iv = (vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj_lt) (0, 0)).2 G.n := hiv_eq
    sep_step -- if iu < bLen
    · sep_step -- if iv < bLen
      · sep_step -- if iu == iv
        · sep_step -- skip
          have hnext : localDegList G B E (j + 1) = localDegList G B E j :=
            localDegList_succ_noop hj_lt (by rintro ⟨h1, h2, h3⟩; wr_omega)
          sep_apply (congrArg (Assn.list deg) hnext.symm)
          sep_step -- j := j + 1
        · have hne : iu ≠ iv := by wr_omega
          have hdu_val : (localDegList G B E j)[iu]'(by wr_omega) = localDeg G B E j iu := by
            simp [localDegList]
          have hdv_val : ((localDegList G B E j).set iu ((localDegList G B E j)[iu]'(by wr_omega) + 1))[iv]'(by simp [hdl_len]; wr_omega) =
              localDeg G B E j iv := by
            rw [List.getElem_set_ne (by wr_omega)]; simp [localDegList]
          have hdu_lt : localDeg G B E j iu < 2 * E.length + 1 := by
            have hle : localDeg G B E j iu ≤ ((List.range B.length).map (localDeg G B E j)).sum :=
              List.le_sum_of_mem (List.mem_map.mpr ⟨iu, List.mem_range.mpr (by wr_omega), rfl⟩)
            have := sum_localDeg_le G B E j; wr_omega
          have hdv_lt : localDeg G B E j iv < 2 * E.length + 1 := by
            have hle : localDeg G B E j iv ≤ ((List.range B.length).map (localDeg G B E j)).sum :=
              List.le_sum_of_mem (List.mem_map.mpr ⟨iv, List.mem_range.mpr (by wr_omega), rfl⟩)
            have := sum_localDeg_le G B E j; wr_omega
          sep_step; sep_step -- du := mem[deg + iu]
          sep_step; sep_step -- mem[deg + iu] := du + 1
          sep_step; sep_step -- dv := mem[deg + iv]
          sep_step -- mem[deg + iv] := dv + 1
          have hnext : ((localDegList G B E j).set iu ((localDegList G B E j)[iu]'(by wr_omega) + 1)).set iv
              (((localDegList G B E j).set iu ((localDegList G B E j)[iu]'(by wr_omega) + 1))[iv]'(by simp [hdl_len]; wr_omega) + 1) =
              localDegList G B E (j + 1) := by
            rw [hdv_val, hdu_val]
            exact localDegList_succ_inc hj_lt hiu_eq hiv_eq (by wr_omega) (by wr_omega) hne
          sep_apply (congrArg (Assn.list deg) hnext)
          sep_step -- j := j + 1
      · sep_step -- skip
        have hnext : localDegList G B E (j + 1) = localDegList G B E j :=
          localDegList_succ_noop hj_lt (by rintro ⟨h1, h2, h3⟩; wr_omega)
        sep_apply (congrArg (Assn.list deg) hnext.symm)
        sep_step -- j := j + 1
    · sep_step -- skip
      have hnext : localDegList G B E (j + 1) = localDegList G B E j :=
        localDegList_succ_noop hj_lt (by rintro ⟨h1, h2, h3⟩; wr_omega)
      sep_apply (congrArg (Assn.list deg) hnext.symm)
      sep_step -- j := j + 1
  · have hjeq : j = E.length := by wr_omega
    subst hjeq
    sep_step -- return 0
  · unfold countLocalDegCost; push_cast; wr_omega

wram_def prefixSumLocalOffProg (bLen, deg, off, cur) {
  sum := 0
  k := 0
  while k < bLen {
    mem[off + k] := sum
    mem[cur + k] := sum
    dk := mem[deg + k]
    sum := sum + dk
    k := k + 1
  }
  mem[off + bLen] := sum
  return sum
}

def prefixSumLocalOffSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ) where
  pre := fun (G, B, E) args => ⨆ (deg : ℕ) (off : ℕ) (cur : ℕ),
    ⌜args = [B.length, deg, off, cur] ∧
      deg + B.length < 2 ^ w ∧ off + (B.length + 1) < 2 ^ w ∧ cur + B.length < 2 ^ w ∧
      B.length + 2 < 2 ^ w ∧ 2 * E.length + 4 < 2 ^ w⌝ *
    Assn.list deg (localDegList G B E E.length) *
    Assn.block off (B.length + 1) *
    Assn.block cur B.length
  post := fun (G, B, E) args res => ⨆ (deg : ℕ) (off : ℕ) (cur : ℕ) (offArr : List ℕ) (curArr : List ℕ),
    ⌜args = [B.length, deg, off, cur] ∧ res = localOff G B E B.length ∧
      offArr.length = B.length + 1 ∧ curArr.length = B.length ∧
      (∀ x ≤ B.length, offArr.getD x 0 = localOff G B E x) ∧
      (∀ x < B.length, curArr.getD x 0 = localOff G B E x)⌝ *
    Assn.list deg (localDegList G B E E.length) *
    Assn.list off offArr *
    Assn.list cur curArr

def prefixSumLocalOffCost (bLen : ℕ) : ℕ := 45 * bLen + 40

set_option maxHeartbeats 600000 in
theorem prefixSumLocalOff_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some prefixSumLocalOffProg) :
    Meets w prog f ((prefixSumLocalOffSpec w).withCost fun x _ => prefixSumLocalOffCost x.2.1.length) := by
  sep_enter ⟨G, B, E⟩ with hdegW hoffW hcurW hblW helW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hdl_len : (localDegList G B E E.length).length = B.length := localDegList_length G B E E.length
  refine se_unpack_block (pre := [Assn.list deg (localDegList G B E E.length)])
    (post := [Assn.block cur B.length]) fun off0 hoff0 => ?_
  refine se_unpack_block (pre := [Assn.list deg (localDegList G B E E.length), Assn.list off off0])
    (post := []) fun cur0 hcur0 => ?_
  sep_step -- sum := 0
  sep_step -- k := 0
  sep_while
    (fun (st : ℕ × ℕ × List ℕ × List ℕ) =>
      let k := st.1; let dk_ := st.2.1; let offL := st.2.2.1; let curL := st.2.2.2
      ⟨[B.length, deg, off, cur, localOff G B E k, k, dk_],
       k ≤ B.length ∧ offL.length = B.length + 1 ∧ curL.length = B.length ∧
         (∀ x < k, offL.getD x 0 = localOff G B E x ∧ curL.getD x 0 = localOff G B E x),
       45 * (B.length - k) + 25,
       [Assn.list deg (localDegList G B E E.length), Assn.list off offL, Assn.list cur curL]⟩)
    (fun st => B.length - st.1)
    from (0, 0, off0, cur0)
    with ⟨k, dk_, offL, curL⟩
  · have hk_lt : k < B.length := by wr_omega
    have hoff_next_le : localOff G B E (k + 1) ≤ 2 * E.length := localOff_le_two_mul G B E (by wr_omega)
    have hsucc_off := localOff_succ G B E k
    sep_step -- mem[off + k] := sum
    sep_step -- mem[cur + k] := sum
    sep_step -- dk := mem[deg + k]
    have hdk_eq : dk = localDeg G B E E.length k := by rw [hdk]; simp [localDegList]
    subst hdk_eq
    sep_step -- sum := sum + dk
    sep_step -- k := k + 1
    · intro x hx
      rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega),
        List.getD_eq_getElem _ _ (by simp [hinv_2]; wr_omega)]
      by_cases hxk : x = k
      · subst hxk; rw [List.getElem_set_self (by simp [hinv_1]; wr_omega), List.getElem_set_self (by simp [hinv_2]; wr_omega)]; exact ⟨rfl, rfl⟩
      · rw [List.getElem_set_ne (by wr_omega), List.getElem_set_ne (by wr_omega)]
        have := hinv_3 x (by wr_omega)
        rwa [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at this
  · have hkeq : k = B.length := by wr_omega
    subst hkeq
    have hoff_full_le : localOff G B E B.length ≤ 2 * E.length := localOff_le_two_mul G B E le_rfl
    sep_step -- mem[off + bLen] := sum
    sep_step -- return sum
    · intro x hx
      rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega)]
      by_cases hxb : x = B.length
      · subst hxb; exact List.getElem_set_self (by simp [hinv_1])
      · rw [List.getElem_set_ne (by wr_omega)]
        have := (hinv_3 x (by wr_omega)).1; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    · intro x hx; exact (hinv_3 x hx).2
  · unfold prefixSumLocalOffCost; push_cast; wr_omega

/-! ## Section 3: `scatterLocalCSRProg` -/

/-- Soundness predicate for the local CSR `(toArr, eidArr)` of `(G, B, E)`. -/
def LocalCSRSound (G : Graph) (B E toArr eidArr : List ℕ) : Prop :=
  toArr.length = 2 * E.length ∧ eidArr.length = 2 * E.length ∧
  ∀ x (hx : x < B.length), ∀ p, localOff G B E x ≤ p → p < localOff G B E (x + 1) →
    let nb := toArr.getD p 0
    let eid := eidArr.getD p 0
    ∃ hnb : nb < B.length, nb ≠ x ∧ eid ∈ E ∧ eid < G.m ∧
      Joins (G.edges.getD eid (0, 0)) (B[x]'hx) (B[nb]'hnb)

wram_def scatterLocalCSRProg (gPtr, bLen, eLen, ePtr, vIdxPtr, cur, toArr, eidArr) {
  j := 0
  while j < eLen {
    eid := mem[ePtr + j]
    u := mem[gPtr + 2 + eid + eid]
    v := mem[gPtr + 2 + eid + eid + 1]
    iu := mem[vIdxPtr + u]
    iv := mem[vIdxPtr + v]
    if iu < bLen {
      if iv < bLen {
        if iu == iv {
          skip
        } else {
          pu := mem[cur + iu]
          mem[toArr + pu] := iv
          mem[eidArr + pu] := eid
          mem[cur + iu] := pu + 1
          pv := mem[cur + iv]
          mem[toArr + pv] := iu
          mem[eidArr + pv] := eid
          mem[cur + iv] := pv + 1
        }
      } else {
        skip
      }
    } else {
      skip
    }
    j := j + 1
  }
  return 0
}

def scatterLocalCSRSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × List ℕ) where
  pre := fun (G, B, E, cur0) args => ⨆ (gPtr : ℕ) (ePtr : ℕ) (vIdxPtr : ℕ) (cur : ℕ) (toArr : ℕ) (eidArr : ℕ),
    ⌜args = [gPtr, B.length, E.length, ePtr, vIdxPtr, cur, toArr, eidArr] ∧
      G.IsValid ∧ B.Nodup ∧ (∀ v ∈ B, v < G.n) ∧ (∀ eid ∈ E, eid < G.m) ∧
      cur0.length = B.length ∧ (∀ x < B.length, cur0.getD x 0 = localOff G B E x) ∧
      gPtr + G.encode.length < 2 ^ w ∧ ePtr + E.length < 2 ^ w ∧
      vIdxPtr + G.n < 2 ^ w ∧ cur + B.length < 2 ^ w ∧
      toArr + 2 * E.length < 2 ^ w ∧ eidArr + 2 * E.length < 2 ^ w ∧
      G.n + 2 < 2 ^ w ∧ G.m * 2 + 4 < 2 ^ w ∧
      B.length + 2 < 2 ^ w ∧ 2 * E.length + 4 < 2 ^ w⌝ *
    Assn.list gPtr G.encode *
    Assn.list ePtr E *
    Assn.list vIdxPtr (vIdxPrefix G.n B B.length) *
    Assn.list cur cur0 *
    Assn.block toArr (2 * E.length) *
    Assn.block eidArr (2 * E.length)
  post := fun (G, B, E, _) args res => ⨆ (gPtr : ℕ) (ePtr : ℕ) (vIdxPtr : ℕ) (cur : ℕ) (toArr : ℕ) (eidArr : ℕ)
      (toL : List ℕ) (eidL : List ℕ),
    ⌜args = [gPtr, B.length, E.length, ePtr, vIdxPtr, cur, toArr, eidArr] ∧ res = 0 ∧
      LocalCSRSound G B E toL eidL ∧
      (∀ eid ∈ E, ∀ x (hx : x < B.length), ∀ y (hy : y < B.length), x ≠ y →
        Joins (G.edges.getD eid (0, 0)) (B[x]'hx) (B[y]'hy) →
        ∃ p, localOff G B E x ≤ p ∧ p < localOff G B E (x + 1) ∧
          ∃ hp : p < toL.length, toL[p]'hp = y)⌝ *
    Assn.list gPtr G.encode *
    Assn.list ePtr E *
    Assn.list vIdxPtr (vIdxPrefix G.n B B.length) *
    Assn.block cur B.length *
    Assn.list toArr toL *
    Assn.list eidArr eidL

def scatterLocalCSRCost (eLen : ℕ) : ℕ := 155 * eLen + 40

set_option maxHeartbeats 1200000 in
theorem scatterLocalCSR_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some scatterLocalCSRProg) :
    Meets w prog f ((scatterLocalCSRSpec w).withCost fun x _ => scatterLocalCSRCost x.2.2.1.length) := by
  sep_enter ⟨G, B, E, cur0⟩ with hG hB_nd hB_lt hE_lt hcur0_len hcur0_get hgW heW hvW hcurW htoW heidW hnW hmW hblW helW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hgn_len : G.encode.length = 2 + 2 * G.m := graph_encode_len_trim G
  wr_set vIdxFull := vIdxPrefix G.n B B.length
  have hvFull_len : vIdxFull.length = G.n := vIdxPrefix_length G.n B B.length
  have hB_le_n : B.length ≤ G.n := by
    have hsub : B.toFinset ⊆ Finset.range G.n := fun v hv =>
      Finset.mem_range.mpr (hB_lt v (List.mem_toFinset.mp hv))
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hB_nd, Finset.card_range] at this
    exact this
  refine se_unpack_block (pre := [Assn.list gPtr G.encode, Assn.list ePtr E,
    Assn.list vIdxPtr vIdxFull, Assn.list cur cur0])
    (post := [Assn.block eidArr (2 * E.length)]) fun to0 hto0 => ?_
  refine se_unpack_block (pre := [Assn.list gPtr G.encode, Assn.list ePtr E,
    Assn.list vIdxPtr vIdxFull, Assn.list cur cur0, Assn.list toArr to0])
    (post := []) fun eid0 heid0 => ?_
  sep_step -- j := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) =>
      let j := st.1; let eid_ := st.2.1; let u_ := st.2.2.1; let v_ := st.2.2.2.1
      let iu_ := st.2.2.2.2.1; let iv_ := st.2.2.2.2.2.1; let pu_ := st.2.2.2.2.2.2.1; let pv_ := st.2.2.2.2.2.2.2.1
      let curL := st.2.2.2.2.2.2.2.2.1; let toL := st.2.2.2.2.2.2.2.2.2.1; let eidL := st.2.2.2.2.2.2.2.2.2.2
      ⟨[gPtr, B.length, E.length, ePtr, vIdxPtr, cur, toArr, eidArr, j, eid_, u_, v_, iu_, iv_, pu_, pv_],
       j ≤ E.length ∧ curL.length = B.length ∧ toL.length = 2 * E.length ∧ eidL.length = 2 * E.length ∧
         (∀ x < B.length, curL.getD x 0 = localOff G B E x + localDeg G B E j x) ∧
         (∀ x (hx : x < B.length), ∀ p, localOff G B E x ≤ p → p < curL.getD x 0 →
           let nb := toL.getD p 0
           let eid := eidL.getD p 0
           ∃ hnb : nb < B.length, nb ≠ x ∧ eid ∈ E ∧ eid < G.m ∧
             Joins (G.edges.getD eid (0, 0)) (B[x]'hx) (B[nb]'hnb)) ∧
         (∀ eid ∈ E.take j, ∀ x (hx : x < B.length), ∀ y (hy : y < B.length), x ≠ y →
           Joins (G.edges.getD eid (0, 0)) (B[x]'hx) (B[y]'hy) →
           ∃ p, localOff G B E x ≤ p ∧ p < curL.getD x 0 ∧
             p < toL.length ∧ toL.getD p 0 = y),
       155 * (E.length - j) + 20,
       [Assn.list gPtr G.encode, Assn.list ePtr E, Assn.list vIdxPtr vIdxFull,
        Assn.list cur curL, Assn.list toArr toL, Assn.list eidArr eidL]⟩)
    (fun st => E.length - st.1)
    from (0, 0, 0, 0, 0, 0, 0, 0, cur0, to0, eid0)
    with ⟨j, eid_, u_, v_, iu_, iv_, pu_, pv_, curL, toL, eidL⟩
  · have hj_lt : j < E.length := by wr_omega
    wr_set ej := E[j]'hj_lt
    have hej_mem : ej ∈ E := List.getElem_mem hj_lt
    have hej_lt : ej < G.m := hE_lt ej hej_mem
    have hedge_lt := hG (G.edges[ej]'hej_lt) (List.getElem_mem hej_lt)
    have hge1 := graph_enc_edge1_getD G hej_lt
    have hge2 := graph_enc_edge2_getD G hej_lt
    have hu_lt : (G.edges.getD ej (0, 0)).1 < G.n := by rw [List.getD_eq_getElem _ _ hej_lt]; exact hedge_lt.1
    have hv_lt : (G.edges.getD ej (0, 0)).2 < G.n := by rw [List.getD_eq_getElem _ _ hej_lt]; exact hedge_lt.2
    have hdeg_le : ∀ x < B.length, localDeg G B E (j + 1) x ≤ localDeg G B E E.length x :=
      fun x _ => localDeg_mono G B E (by wr_omega) x
    have htake_j : ∀ eid, eid ∈ E.take (j + 1) ↔ eid ∈ E.take j ∨ eid = ej := fun eid => by
      rw [List.take_succ_eq_append_getElem hj_lt, List.mem_append, List.mem_singleton]
    have hv_of_B : ∀ {v x} (hx : x < B.length), v = B[x]'hx → vIdxFull.getD v G.n = x := fun hx hv => by
      subst hv
      rw [List.getD_eq_getElem _ _ (by rw [hvFull_len]; exact hB_lt _ (List.getElem_mem hx))]
      exact vIdxPrefix_getElem_B hB_nd hB_lt hx
    have hB_of_vIdx : ∀ {v} (hv : v < G.n) (hlt : vIdxFull.getD v G.n < B.length),
        B[vIdxFull.getD v G.n]'hlt = v := by
      intro v hv hlt
      have hget := vIdxPrefix_getElem hB_nd hB_lt hv
      have hv_len : v < vIdxFull.length := by rw [hvFull_len]; exact hv
      have hgd : vIdxFull.getD v G.n = vIdxFull[v]'hv_len := List.getD_eq_getElem _ _ hv_len
      have hlt' : vIdxFull[v]'hv_len < B.length := by wr_omega
      have hEq : B[vIdxFull.getD v G.n]'hlt = B[vIdxFull[v]'hv_len]'hlt' := by congr 1
      rw [hEq]
      dsimp only [vIdxFull] at hlt' ⊢
      rcases hget with ⟨hlt2, hq⟩ | ⟨heq', _⟩
      · rw [List.getElem?_eq_getElem hlt2, Option.some.injEq] at hq; exact hq
      · wr_omega
    sep_step -- eid
    sep_step -- u
    have hu_eq : u = (G.edges.getD ej (0, 0)).1 := by rw [hu]; convert hge1 using 2; wr_omega
    subst hu_eq
    sep_step -- v
    have hv_eq : v = (G.edges.getD ej (0, 0)).2 := by rw [hv]; convert hge2 using 2; wr_omega
    subst hv_eq
    sep_step -- iu
    sep_step -- iv
    have hiu_eq : iu = vIdxFull.getD (G.edges.getD ej (0, 0)).1 G.n := by
      rw [hiu]; symm; exact List.getD_eq_getElem _ _ (by wr_omega)
    have hiv_eq : iv = vIdxFull.getD (G.edges.getD ej (0, 0)).2 G.n := by
      rw [hiv]; symm; exact List.getD_eq_getElem _ _ (by wr_omega)
    sep_step -- if iu < bLen
    · sep_step -- if iv < bLen
      · sep_step -- if iu == iv
        · sep_step -- skip
          sep_step -- j := j + 1
          · intro x hx
            rw [hinv_4 x hx, localDeg_succ G B E hj_lt x, ← hiu_eq, ← hiv_eq,
              ite_eq_right_iff.mpr (fun ⟨_, _, hne, _⟩ => by wr_omega), Nat.add_zero]
          · intro eid heid x hx y hy hxy hjoin
            rcases (htake_j eid).mp heid with heid_old | rfl
            · exact hinv_6 eid heid_old x hx y hy hxy hjoin
            · exfalso
              rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have := hv_of_B hx h1; have := hv_of_B hy h2; wr_omega
              · have := hv_of_B hy h1; have := hv_of_B hx h2; wr_omega
        · have hne : iu ≠ iv := by wr_omega
          have hBi_u : B[iu]'(by wr_omega) = (G.edges.getD ej (0, 0)).1 := by
            have h1 := hB_of_vIdx hu_lt (by wr_omega); convert h1 using 2
          have hBi_v : B[iv]'(by wr_omega) = (G.edges.getD ej (0, 0)).2 := by
            have h1 := hB_of_vIdx hv_lt (by wr_omega); convert h1 using 2
          wr_set pu := curL[iu]'(by wr_omega)
          have hpu_val : pu = localOff G B E iu + localDeg G B E j iu := by
            have := hinv_4 iu (by wr_omega); rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
          have hpv_val : curL[iv]'(by wr_omega) = localOff G B E iv + localDeg G B E j iv := by
            have := hinv_4 iv (by wr_omega); rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
          have hpu_lt_next : localOff G B E iu + localDeg G B E j iu < localOff G B E (iu + 1) := by
            rw [localOff_succ]; have := hdeg_le iu (by wr_omega)
            rw [localDeg_succ G B E hj_lt iu, ← hiu_eq, ← hiv_eq,
              ite_eq_left_iff.mpr (fun h => absurd ⟨by wr_omega, by wr_omega, hne, Or.inl rfl⟩ h)] at this
            wr_omega
          have hpv_lt_next : localOff G B E iv + localDeg G B E j iv < localOff G B E (iv + 1) := by
            rw [localOff_succ]; have := hdeg_le iv (by wr_omega)
            rw [localDeg_succ G B E hj_lt iv, ← hiu_eq, ← hiv_eq,
              ite_eq_left_iff.mpr (fun h => absurd ⟨by wr_omega, by wr_omega, hne, Or.inr rfl⟩ h)] at this
            wr_omega
          have hpu_lt_2e : pu < 2 * E.length :=
            lt_of_lt_of_le (by rw [hpu_val]; exact hpu_lt_next) (localOff_le_two_mul G B E (by wr_omega))
          have hpv_lt_2e : curL[iv]'(by wr_omega) < 2 * E.length :=
            lt_of_lt_of_le (by rw [hpv_val]; exact hpv_lt_next) (localOff_le_two_mul G B E (by wr_omega))
          have hpu_ne_pv : pu ≠ curL[iv]'(by wr_omega) := by
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have := localOff_mono G B E (show iu + 1 ≤ iv by wr_omega); wr_omega
            · have := localOff_mono G B E (show iv + 1 ≤ iu by wr_omega); wr_omega
          sep_step; sep_step -- pu := mem[cur + iu]
          sep_step; sep_step -- mem[toArr + pu] := iv
          sep_step; sep_step -- mem[eidArr + pu] := eid
          sep_step; sep_step -- mem[cur + iu] := pu + 1
          have hpv_get : (curL.set iu (pu + 1))[iv]'(by simp [hinv_1]; wr_omega) = curL[iv]'(by wr_omega) :=
            List.getElem_set_ne (by wr_omega) _
          have hpv_lt_toL : (curL.set iu (pu + 1))[iv]'(by simp [hinv_1]; wr_omega) < toL.length := by
            rw [hpv_get]; wr_omega
          have hpv_lt_eidL : (curL.set iu (pu + 1))[iv]'(by simp [hinv_1]; wr_omega) < eidL.length := by
            rw [hpv_get]; wr_omega
          sep_step; sep_step -- pv := mem[cur + iv]
          have hpv_eq : pv = curL[iv]'(by wr_omega) := by rw [hpv, hpv_get]
          have hpv_lt_to' : pv < (toL.set pu iv).length := by simp [hpv_eq]; wr_omega
          have hpv_lt_eid' : pv < (eidL.set pu (E[j]'hj_lt)).length := by simp [hpv_eq]; wr_omega
          sep_step; sep_step -- mem[toArr + pv] := iu
          sep_step; sep_step -- mem[eidArr + pv] := eid
          sep_step -- mem[cur + iv] := pv + 1
          sep_step -- j := j + 1
          · intro x hx
            rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega), localDeg_succ G B E hj_lt x, ← hiu_eq, ← hiv_eq]
            by_cases hxv : x = iv
            · subst hxv; rw [List.getElem_set_self (by simp [hinv_1]; wr_omega), hpv_eq, hpv_val,
                ite_eq_left_iff.mpr (fun h => absurd ⟨by wr_omega, by wr_omega, hne, Or.inr rfl⟩ h)]; wr_omega
            · rw [List.getElem_set_ne (by wr_omega)]
              by_cases hxu : x = iu
              · subst hxu; rw [List.getElem_set_self (by simp [hinv_1]; wr_omega)]
                dsimp only [pu] at hpu_val
                rw [hpu_val, ite_eq_left_iff.mpr (fun h => absurd ⟨by wr_omega, by wr_omega, hne, Or.inl rfl⟩ h)]; wr_omega
              · rw [List.getElem_set_ne (by wr_omega), ite_eq_right_iff.mpr (fun ⟨_, _, _, h⟩ => by wr_omega)]
                have := hinv_4 x hx; rw [List.getD_eq_getElem _ _ (by wr_omega)] at this; wr_omega
          · intro x hx p hp1 hp2
            have hp2_lt : p < 2 * E.length := by
              rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega)] at hp2
              have hcx : ((curL.set iu (curL[iu]'(by wr_omega) + 1)).set iv (pv + 1))[x]'(by simp [hinv_1]; wr_omega) ≤ localOff G B E (x + 1) := by
                rw [localOff_succ]; by_cases hxv : x = iv
                · subst hxv; rw [List.getElem_set_self (by simp [hinv_1]; wr_omega), hpv_eq, hpv_val]
                  have := hdeg_le x (by wr_omega); rw [localDeg_succ G B E hj_lt x, ← hiu_eq, ← hiv_eq,
                    ite_eq_left_iff.mpr (fun h => absurd ⟨by wr_omega, by wr_omega, hne, Or.inr rfl⟩ h)] at this; wr_omega
                · rw [List.getElem_set_ne (by wr_omega)]
                  by_cases hxu : x = iu
                  · subst hxu; rw [List.getElem_set_self (by simp [hinv_1]; wr_omega)]
                    dsimp only [pu] at hpu_val
                    have := hdeg_le x (by wr_omega); rw [localDeg_succ G B E hj_lt x, ← hiu_eq, ← hiv_eq,
                      ite_eq_left_iff.mpr (fun h => absurd ⟨by wr_omega, by wr_omega, hne, Or.inl rfl⟩ h)] at this; wr_omega
                  · rw [List.getElem_set_ne (by wr_omega)]
                    have := hinv_4 x hx; rw [List.getD_eq_getElem _ _ (by wr_omega)] at this
                    have := hdeg_le x hx; rw [localDeg_succ G B E hj_lt x] at this; wr_omega
              exact lt_of_lt_of_le (lt_of_lt_of_le hp2 hcx) (localOff_le_two_mul G B E (by wr_omega))
            simp only [List.getD_eq_getElem _ _ (by simp [hinv_2]; wr_omega : p < ((toL.set (curL[iu]'(by wr_omega)) iv).set pv iu).length),
              List.getD_eq_getElem _ _ (by simp [hinv_3]; wr_omega : p < ((eidL.set (curL[iu]'(by wr_omega)) (E[j]'hj_lt)).set pv (E[j]'hj_lt)).length)]
            by_cases hpv' : p = pv
            · subst hpv'
              have hxv : x = iv := by
                by_contra hne_x
                rcases Nat.lt_or_gt_of_ne hne_x with hlt | hgt
                · have hm1 := localOff_mono G B E (show x + 1 ≤ iv by wr_omega)
                  rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega)] at hp2
                  have hcx : ((curL.set iu (curL[iu]'(by wr_omega) + 1)).set iv (p + 1))[x]'(by simp [hinv_1]; wr_omega) ≤ localOff G B E (x + 1) := by
                    rw [localOff_succ, List.getElem_set_ne (by wr_omega)]
                    by_cases hxu : x = iu
                    · subst hxu; rw [List.getElem_set_self (by simp [hinv_1]; wr_omega)]
                      dsimp only [pu] at hpu_val
                      have := hdeg_le x (by wr_omega); rw [localDeg_succ G B E hj_lt x, ← hiu_eq, ← hiv_eq,
                        ite_eq_left_iff.mpr (fun h => absurd ⟨by wr_omega, by wr_omega, hne, Or.inl rfl⟩ h)] at this; wr_omega
                    · rw [List.getElem_set_ne (by wr_omega)]
                      have := hinv_4 x hx; rw [List.getD_eq_getElem _ _ (by wr_omega)] at this
                      have := hdeg_le x hx; rw [localDeg_succ G B E hj_lt x] at this; wr_omega
                  wr_omega
                · have hm2 := localOff_mono G B E (show iv + 1 ≤ x by wr_omega); wr_omega
              subst hxv
              simp only [List.getElem_set_self]
              exact ⟨by wr_omega, hne, hej_mem, hej_lt, Or.inr ⟨hBi_u.symm, hBi_v.symm⟩⟩
            · simp only [List.getElem_set_ne (show pv ≠ p by wr_omega)]
              by_cases hpu' : p = curL[iu]'(by wr_omega)
              · have hxu : x = iu := by
                  by_contra hne_x
                  rcases Nat.lt_or_gt_of_ne hne_x with hlt | hgt
                  · have hm1 := localOff_mono G B E (show x + 1 ≤ iu by wr_omega)
                    rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega)] at hp2
                    have hcx : ((curL.set iu (curL[iu]'(by wr_omega) + 1)).set iv (pv + 1))[x]'(by simp [hinv_1]; wr_omega) ≤ localOff G B E (x + 1) := by
                      rw [localOff_succ]; by_cases hxv : x = iv
                      · subst hxv; rw [List.getElem_set_self (by simp [hinv_1]; wr_omega), hpv_eq, hpv_val]
                        have := hdeg_le x (by wr_omega); rw [localDeg_succ G B E hj_lt x, ← hiu_eq, ← hiv_eq,
                          ite_eq_left_iff.mpr (fun h => absurd ⟨by wr_omega, by wr_omega, hne, Or.inr rfl⟩ h)] at this; wr_omega
                      · rw [List.getElem_set_ne (by wr_omega), List.getElem_set_ne (by wr_omega)]
                        have := hinv_4 x hx; rw [List.getD_eq_getElem _ _ (by wr_omega)] at this
                        have := hdeg_le x hx; rw [localDeg_succ G B E hj_lt x] at this; wr_omega
                    wr_omega
                  · have hm2 := localOff_mono G B E (show iu + 1 ≤ x by wr_omega); wr_omega
                subst hxu
                simp only [hpu', List.getElem_set_self]
                exact ⟨by wr_omega, hne.symm, hej_mem, hej_lt, Or.inl ⟨hBi_u.symm, hBi_v.symm⟩⟩
              · simp only [List.getElem_set_ne (show curL[iu]'(by wr_omega) ≠ p by wr_omega)]
                have hp2_old : p < curL.getD x 0 := by
                  rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega)] at hp2
                  rw [List.getD_eq_getElem _ _ (by wr_omega)]
                  by_cases hxv : x = iv
                  · subst hxv; rw [List.getElem_set_self (by simp [hinv_1]; wr_omega)] at hp2; wr_omega
                  · rw [List.getElem_set_ne (by wr_omega)] at hp2
                    by_cases hxu : x = iu
                    · subst hxu; rw [List.getElem_set_self (by simp [hinv_1]; wr_omega)] at hp2; wr_omega
                    · rwa [List.getElem_set_ne (by wr_omega)] at hp2
                have hold := hinv_5 x hx p hp1 hp2_old
                rwa [List.getD_eq_getElem _ _ (by wr_omega : p < toL.length),
                  List.getD_eq_getElem _ _ (by wr_omega : p < eidL.length)] at hold
          · intro eid heid x hx y hy hxy hjoin
            rcases (htake_j eid).mp heid with heid_old | rfl
            · obtain ⟨p, hp1, hp2, hp_len, htp⟩ := hinv_6 eid heid_old x hx y hy hxy hjoin
              have hp_ne_pu : p ≠ curL[iu]'(by wr_omega) := by
                by_cases hxu : x = iu
                · subst hxu; rw [List.getD_eq_getElem _ _ (by wr_omega)] at hp2; wr_omega
                · rcases Nat.lt_or_gt_of_ne hxu with hlt | hgt
                  · have := localOff_mono G B E (show x + 1 ≤ iu by wr_omega)
                    have hle' : curL.getD x 0 ≤ localOff G B E (x + 1) := by
                      rw [hinv_4 x hx, localOff_succ]; have := hdeg_le x hx; rw [localDeg_succ G B E hj_lt x] at this; wr_omega
                    wr_omega
                  · have := localOff_mono G B E (show iu + 1 ≤ x by wr_omega); wr_omega
              have hp_ne_pv : p ≠ pv := by
                by_cases hxv : x = iv
                · subst hxv; rw [List.getD_eq_getElem _ _ (by wr_omega)] at hp2; wr_omega
                · rcases Nat.lt_or_gt_of_ne hxv with hlt | hgt
                  · have := localOff_mono G B E (show x + 1 ≤ iv by wr_omega)
                    have hle' : curL.getD x 0 ≤ localOff G B E (x + 1) := by
                      rw [hinv_4 x hx, localOff_succ]; have := hdeg_le x hx; rw [localDeg_succ G B E hj_lt x] at this; wr_omega
                    wr_omega
                  · have := localOff_mono G B E (show iv + 1 ≤ x by wr_omega); wr_omega
              refine ⟨p, hp1, ?_, by simp [hinv_2]; wr_omega, ?_⟩
              · rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega)]
                rw [List.getD_eq_getElem _ _ (by wr_omega)] at hp2
                by_cases hxv : x = iv
                · subst hxv; rw [List.getElem_set_self (by simp [hinv_1]; wr_omega)]; wr_omega
                · rw [List.getElem_set_ne (by wr_omega)]
                  by_cases hxu : x = iu
                  · subst hxu; rw [List.getElem_set_self (by simp [hinv_1]; wr_omega)]; wr_omega
                  · rwa [List.getElem_set_ne (by wr_omega)]
              · rw [List.getD_eq_getElem _ _ (by simp [hinv_2]; wr_omega),
                  List.getElem_set_ne (by wr_omega), List.getElem_set_ne (by wr_omega)]
                rwa [List.getD_eq_getElem _ _ hp_len] at htp
            · rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hxu : x = iu := congrArg Fin.val
                  ((List.nodup_iff_injective_getElem.mp hB_nd) (a₁ := ⟨x, hx⟩) (a₂ := ⟨iu, by wr_omega⟩) (h1.symm.trans hBi_u.symm))
                have hyv : y = iv := congrArg Fin.val
                  ((List.nodup_iff_injective_getElem.mp hB_nd) (a₁ := ⟨y, hy⟩) (a₂ := ⟨iv, by wr_omega⟩) (h2.symm.trans hBi_v.symm))
                subst hxu hyv
                refine ⟨curL[x]'(by wr_omega), by wr_omega, ?_, by simp [hinv_2]; wr_omega, ?_⟩
                · rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega),
                    List.getElem_set_ne (by wr_omega), List.getElem_set_self (by simp [hinv_1]; wr_omega)]; wr_omega
                · rw [List.getD_eq_getElem _ _ (by simp [hinv_2]; wr_omega),
                    List.getElem_set_ne (by wr_omega), List.getElem_set_self (by simp [hinv_2]; wr_omega)]
              · have hxv : x = iv := congrArg Fin.val
                  ((List.nodup_iff_injective_getElem.mp hB_nd) (a₁ := ⟨x, hx⟩) (a₂ := ⟨iv, by wr_omega⟩) (h2.symm.trans hBi_v.symm))
                have hyu : y = iu := congrArg Fin.val
                  ((List.nodup_iff_injective_getElem.mp hB_nd) (a₁ := ⟨y, hy⟩) (a₂ := ⟨iu, by wr_omega⟩) (h1.symm.trans hBi_u.symm))
                subst hxv hyu
                refine ⟨pv, by wr_omega, ?_, by simp [hinv_2]; wr_omega, ?_⟩
                · rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega), List.getElem_set_self (by simp [hinv_1]; wr_omega)]; wr_omega
                · rw [List.getD_eq_getElem _ _ (by simp [hinv_2]; wr_omega), List.getElem_set_self (by simp [hinv_2]; wr_omega)]
      · sep_step -- skip
        sep_step -- j := j + 1
        · intro x hx
          rw [hinv_4 x hx, localDeg_succ G B E hj_lt x, ← hiu_eq, ← hiv_eq,
            ite_eq_right_iff.mpr (fun ⟨_, h2, _, _⟩ => by wr_omega), Nat.add_zero]
        · intro eid heid x hx y hy hxy hjoin
          rcases (htake_j eid).mp heid with heid_old | rfl
          · exact hinv_6 eid heid_old x hx y hy hxy hjoin
          · exfalso
            rcases hjoin with ⟨_, h2⟩ | ⟨_, h2⟩
            · have := hv_of_B hy h2; wr_omega
            · have := hv_of_B hx h2; wr_omega
    · sep_step -- skip
      sep_step -- j := j + 1
      · intro x hx
        rw [hinv_4 x hx, localDeg_succ G B E hj_lt x, ← hiu_eq, ← hiv_eq,
          ite_eq_right_iff.mpr (fun ⟨h1, _, _, _⟩ => by wr_omega), Nat.add_zero]
      · intro eid heid x hx y hy hxy hjoin
        rcases (htake_j eid).mp heid with heid_old | rfl
        · exact hinv_6 eid heid_old x hx y hy hxy hjoin
        · exfalso
          rcases hjoin with ⟨h1, _⟩ | ⟨h1, _⟩
          · have := hv_of_B hx h1; wr_omega
          · have := hv_of_B hy h1; wr_omega
  · have hjeq : j = E.length := by wr_omega
    subst hjeq
    sep_apply (Assn.list_le_block hinv_1)
    sep_step -- return 0
    · refine ⟨hinv_2, hinv_3, fun x hx p hp1 hp2 => ?_⟩
      have hc := hinv_4 x hx; rw [← localOff_succ] at hc
      exact hinv_5 x hx p hp1 (by wr_omega)
    · intro eid heid x hx y hy hxy hjoin
      have hc := hinv_4 x hx; rw [← localOff_succ] at hc
      obtain ⟨p, hp1, hp2, hplen, htp⟩ := hinv_6 eid (by rwa [List.take_length]) x hx y hy hxy hjoin
      exact ⟨p, hp1, by wr_omega, hplen, by rwa [List.getD_eq_getElem _ _ hplen] at htp⟩
  · unfold scatterLocalCSRCost; push_cast; wr_omega
  · intro x hx p hp1 hp2; rw [hcur0_get x hx] at hp2; wr_omega
  · intro eid heid; simp at heid

end MinorDecomp

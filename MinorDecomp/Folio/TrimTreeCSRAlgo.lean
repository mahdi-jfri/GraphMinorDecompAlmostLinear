module

public import MinorDecomp.Folio.Contract
public import MinorDecomp.Folio.TrimTreeMath
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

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

private theorem se_of_seq_ex {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s t : Stmt} {α : Type} {l' : α → List ℕ} {P : α → Prop}
    {c' : α → ℤ} {Hs' : α → List Assn} {Q : Outcome → Regs → Assn}
    (h₁ : SE w p names l (c - 1) Hs s
      (fun o ρ => ⨆ x : α, ⌜o = .normal ∧ P x ∧ ρ = argRegs (l' x)⌝ * $ (c' x) * (Hs' x).prod))
    (h₂ : ∀ x, P x → SE w p names (l' x) (c' x) (Hs' x) t Q) :
    SE w p names l c Hs (.seq s t) Q := by
  refine (Tri.seq_normal (R := fun ρ => ⨆ x : α, ⌜P x⌝ * (⌜ρ = argRegs (l' x)⌝ * $ (c' x) * (Hs' x).prod))
    (h₁.mono_post fun o ρ => ?_)
    (Tri.exists_pre fun x => Tri.pure_pre fun hP => h₂ x hP)).mono_pre fun ρ => ?_
  · refine Assn.iSup_le_iff'.mpr fun x => ?_
    rw [Assn.pure_and, Assn.pure_and, mul_assoc, mul_assoc, mul_assoc]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.le_iSup_of x (le_of_eq (by ac_rfl)))
  · rw [Assn.pre_pay _ _ c 1]

private lemma le_iSup_of_credits {α : Type} (x : α) {P : Prop} {c₁ c₂ : ℤ} {H H' : Assn}
    {f : α → Assn} (hf : f x = ⌜P⌝ * $ c₂ * H') (hP : P) (hc : c₂ ≤ c₁) (hH : H = H') :
    $ c₁ * H ≤ (⨆ a, f a) * Assn.gc := by
  have hcr : $ c₁ ≤ $ c₂ * Assn.gc := by
    have hsplit : c₁ = c₂ + (c₁ - c₂) := by omega
    rw [hsplit, Assn.credits_add]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by omega))
  have h1 : $ c₁ * H ≤ ($ c₂ * Assn.gc) * H := Assn.mul_le_mul_of_le hcr le_rfl
  rw [eq_true hP, Assn.pure_true, one_mul, ← hH] at hf
  calc $ c₁ * H ≤ ($ c₂ * Assn.gc) * H := h1
    _ = ($ c₂ * H) * Assn.gc := by ac_rfl
    _ = (f x) * Assn.gc := by rw [hf]
    _ ≤ (⨆ a, f a) * Assn.gc := Assn.mul_le_mul_of_le (Assn.le_iSup_of x le_rfl) le_rfl

private def csrRO (gPtr ePtr vIdxPtr : ℕ) (G : Graph) (E vIdxFull : List ℕ) : Assn :=
  Assn.list gPtr G.encode * Assn.list ePtr E * Assn.list vIdxPtr vIdxFull

private lemma csrRO_eq (gPtr ePtr vIdxPtr : ℕ) (G : Graph) (E vIdxFull : List ℕ) :
    csrRO gPtr ePtr vIdxPtr G E vIdxFull =
    Assn.list gPtr G.encode * Assn.list ePtr E * Assn.list vIdxPtr vIdxFull := rfl

private def csrRW (cur toArr eidArr : ℕ) (curL toL eidL : List ℕ) : Assn :=
  Assn.list cur curL * Assn.list toArr toL * Assn.list eidArr eidL

private lemma csrRW_eq (cur toArr eidArr : ℕ) (curL toL eidL : List ℕ) :
    csrRW cur toArr eidArr curL toL eidL =
    Assn.list cur curL * Assn.list toArr toL * Assn.list eidArr eidL := rfl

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
  sep_apply (csrRO_eq gPtr ePtr vIdxPtr G E vIdxFull).symm
  sep_step -- j := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let j := st.1; let eid_ := st.2.1; let u_ := st.2.2.1; let v_ := st.2.2.2.1
      let iu_ := st.2.2.2.2.1; let iv_ := st.2.2.2.2.2.1; let du_ := st.2.2.2.2.2.2.1; let dv_ := st.2.2.2.2.2.2.2
      ⟨[gPtr, B.length, E.length, ePtr, vIdxPtr, deg, 0, j, eid_, u_, v_, iu_, iv_, du_, dv_],
       j ≤ E.length,
       115 * (E.length - j) + 20,
       [csrRO gPtr ePtr vIdxPtr G E vIdxFull, Assn.list deg (localDegList G B E j)]⟩)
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
    sep_apply (csrRO_eq gPtr ePtr vIdxPtr G E vIdxFull)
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
    sep_apply (csrRO_eq gPtr ePtr vIdxPtr G E vIdxFull).symm
    refine se_of_seq_ex
      (α := ℕ × ℕ)
      (l' := fun x => [gPtr, B.length, E.length, ePtr, vIdxPtr, deg, 0, j, ej,
        (G.edges.getD ej (0, 0)).1, (G.edges.getD ej (0, 0)).2, iu, iv, x.1, x.2])
      (P := fun _ => True)
      (c' := fun _ => 115 * (E.length - (j + 1)) + 30)
      (Hs' := fun _ => [csrRO gPtr ePtr vIdxPtr G E vIdxFull, Assn.list deg (localDegList G B E (j + 1))])
      ?_ ?_
    · have hskip_eq : ∀ (h : ¬ (iu < B.length ∧ iv < B.length ∧ iu ≠ iv)),
          Assn.list deg (localDegList G B E j) = Assn.list deg (localDegList G B E (j + 1)) := fun h =>
        congrArg (Assn.list deg) (localDegList_succ_noop hj_lt (by
          dsimp only [vIdxFull, ej] at hiu_eq hiv_eq
          rintro ⟨a, b, c⟩; exact h ⟨by omega, by omega, by omega⟩)).symm
      sep_step -- if iu < bLen
      · sep_step -- if iv < bLen
        · sep_step -- if iu == iv
          · sep_apply (hskip_eq (by omega))
            sep_step -- skip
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
            sep_step; sep_step -- du := mem[deg + iu]; mem[deg + iu] := du + 1
            sep_step; sep_step -- dv := mem[deg + iv]; mem[deg + iv] := dv + 1
            rw [hdv, hdu, hdv_val, hdu_val]
            exact localDegList_succ_inc hj_lt hiu_eq hiv_eq (by wr_omega) (by wr_omega) hne
        · sep_apply (hskip_eq (by omega))
          sep_step -- skip
      · sep_apply (hskip_eq (by omega))
        sep_step -- skip
    · intro ⟨du', dv'⟩ _
      sep_step -- j := j + 1
  · have hjeq : j = E.length := by wr_omega
    subst hjeq
    sep_apply (csrRO_eq gPtr ePtr vIdxPtr G E vIdxFull)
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

private def ScatterInv (G : Graph) (B E : List ℕ) (j : ℕ) (curL toL eidL : List ℕ) : Prop :=
  curL.length = B.length ∧ toL.length = 2 * E.length ∧ eidL.length = 2 * E.length ∧
  (∀ x < B.length, curL.getD x 0 = localOff G B E x + localDeg G B E j x) ∧
  (∀ x (hx : x < B.length), ∀ p, localOff G B E x ≤ p → p < curL.getD x 0 →
    let nb := toL.getD p 0
    let eid := eidL.getD p 0
    ∃ hnb : nb < B.length, nb ≠ x ∧ eid ∈ E ∧ eid < G.m ∧
      Joins (G.edges.getD eid (0, 0)) (B[x]'hx) (B[nb]'hnb)) ∧
  (∀ eid ∈ E.take j, ∀ x (hx : x < B.length), ∀ y (hy : y < B.length), x ≠ y →
    Joins (G.edges.getD eid (0, 0)) (B[x]'hx) (B[y]'hy) →
    ∃ p, localOff G B E x ≤ p ∧ p < curL.getD x 0 ∧
      p < toL.length ∧ toL.getD p 0 = y)

private lemma scatter_skip_inv {G : Graph} {B E curL toL eidL : List ℕ} {j iu iv : ℕ}
    (hj_lt : j < E.length)
    (hiu : iu = (vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj_lt) (0, 0)).1 G.n)
    (hiv : iv = (vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj_lt) (0, 0)).2 G.n)
    (hv_of_B : ∀ {v x} (hx : x < B.length), v = B[x]'hx → (vIdxPrefix G.n B B.length).getD v G.n = x)
    (hskip : ¬ (iu < B.length ∧ iv < B.length ∧ iu ≠ iv))
    (hinv : ScatterInv G B E j curL toL eidL) :
    ScatterInv G B E (j + 1) curL toL eidL := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv
  have hcur : ∀ x < B.length, curL.getD x 0 = localOff G B E x + localDeg G B E (j + 1) x := by
    intro x hx
    rw [h4 x hx, localDeg_succ G B E hj_lt x, ← hiu, ← hiv,
      ite_eq_right_iff.mpr (fun ⟨a, b, c, _⟩ => (hskip ⟨a, b, c⟩).elim), Nat.add_zero]
  refine ⟨h1, h2, h3, hcur, h5, fun eid heid x hx y hy hxy hjoin => ?_⟩
  rw [List.take_succ_eq_append_getElem hj_lt, List.mem_append, List.mem_singleton] at heid
  rcases heid with heid_old | rfl
  · exact h6 eid heid_old x hx y hy hxy hjoin
  · exfalso
    rcases hjoin with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have := hv_of_B hx ha; have := hv_of_B hy hb; exact hskip ⟨by omega, by omega, by omega⟩
    · have := hv_of_B hy ha; have := hv_of_B hx hb; exact hskip ⟨by omega, by omega, by omega⟩

private lemma scatter_active_inv {G : Graph} {B E curL toL eidL : List ℕ} {j iu iv pu pv : ℕ}
    (hB_nd : B.Nodup)
    (hj_lt : j < E.length)
    (hej_lt : E[j]'hj_lt < G.m)
    (hiu_lt : iu < B.length) (hiv_lt : iv < B.length) (hne : iu ≠ iv)
    (hiu : iu = (vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj_lt) (0, 0)).1 G.n)
    (hiv : iv = (vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj_lt) (0, 0)).2 G.n)
    (hBi_u : B[iu]'hiu_lt = (G.edges.getD (E[j]'hj_lt) (0, 0)).1)
    (hBi_v : B[iv]'hiv_lt = (G.edges.getD (E[j]'hj_lt) (0, 0)).2)
    (hinv : ScatterInv G B E j curL toL eidL)
    (hpu_eq : pu = curL[iu]'(hinv.1.symm ▸ hiu_lt))
    (hpv_eq : pv = curL[iv]'(hinv.1.symm ▸ hiv_lt)) :
    ScatterInv G B E (j + 1)
      ((curL.set iu (pu + 1)).set iv (pv + 1))
      ((toL.set pu iv).set pv iu)
      ((eidL.set pu (E[j]'hj_lt)).set pv (E[j]'hj_lt)) := by
  obtain ⟨hinv_1, hinv_2, hinv_3, hinv_4, hinv_5, hinv_6⟩ := hinv
  have hdeg_le : ∀ x < B.length, localDeg G B E (j + 1) x ≤ localDeg G B E E.length x :=
    fun x _ => localDeg_mono G B E hj_lt x
  have hcur1_len : (curL.set iu (pu + 1)).length = B.length := by rw [List.length_set, hinv_1]
  have hcur2_len : ((curL.set iu (pu + 1)).set iv (pv + 1)).length = B.length := by rw [List.length_set, hcur1_len]
  have hto1_len : (toL.set pu iv).length = 2 * E.length := by rw [List.length_set, hinv_2]
  have hto2_len : ((toL.set pu iv).set pv iu).length = 2 * E.length := by rw [List.length_set, hto1_len]
  have heid2_len : ((eidL.set pu (E[j]'hj_lt)).set pv (E[j]'hj_lt)).length = 2 * E.length := by
    rw [List.length_set, List.length_set, hinv_3]
  have hpu_val : pu = localOff G B E iu + localDeg G B E j iu := by
    rw [hpu_eq]; have := hinv_4 iu hiu_lt; rwa [List.getD_eq_getElem _ _ (hinv_1.symm ▸ hiu_lt)] at this
  have hpv_val : pv = localOff G B E iv + localDeg G B E j iv := by
    rw [hpv_eq]; have := hinv_4 iv hiv_lt; rwa [List.getD_eq_getElem _ _ (hinv_1.symm ▸ hiv_lt)] at this
  have hdeg_u_succ : localDeg G B E (j + 1) iu = localDeg G B E j iu + 1 := by
    rw [localDeg_succ G B E hj_lt iu, ← hiu, ← hiv,
      ite_eq_left_iff.mpr (fun h => absurd ⟨hiu_lt, hiv_lt, hne, Or.inl rfl⟩ h)]
  have hdeg_v_succ : localDeg G B E (j + 1) iv = localDeg G B E j iv + 1 := by
    rw [localDeg_succ G B E hj_lt iv, ← hiu, ← hiv,
      ite_eq_left_iff.mpr (fun h => absurd ⟨hiu_lt, hiv_lt, hne, Or.inr rfl⟩ h)]
  have hpu_lt_next : pu < localOff G B E (iu + 1) := by
    rw [hpu_val, localOff_succ]; have := hdeg_le iu hiu_lt; rw [hdeg_u_succ] at this
    exact Nat.add_lt_add_left (Nat.lt_of_succ_le this) _
  have hpv_lt_next : pv < localOff G B E (iv + 1) := by
    rw [hpv_val, localOff_succ]; have := hdeg_le iv hiv_lt; rw [hdeg_v_succ] at this
    exact Nat.add_lt_add_left (Nat.lt_of_succ_le this) _
  have hpu_lt_2e : pu < 2 * E.length :=
    lt_of_lt_of_le hpu_lt_next (localOff_le_two_mul G B E hiu_lt)
  have hpv_lt_2e : pv < 2 * E.length :=
    lt_of_lt_of_le hpv_lt_next (localOff_le_two_mul G B E hiv_lt)
  have hpu_ge : localOff G B E iu ≤ pu := hpu_val ▸ Nat.le_add_right _ _
  have hpv_ge : localOff G B E iv ≤ pv := hpv_val ▸ Nat.le_add_right _ _
  have hpu_ne_pv : pu ≠ pv := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Nat.ne_of_lt (lt_of_lt_of_le hpu_lt_next (le_trans (localOff_mono G B E hlt) hpv_ge))
    · exact (Nat.ne_of_lt (lt_of_lt_of_le hpv_lt_next (le_trans (localOff_mono G B E hgt) hpu_ge))).symm
  have hcur_step : ∀ x < B.length,
      ((curL.set iu (pu + 1)).set iv (pv + 1)).getD x 0 = localOff G B E x + localDeg G B E (j + 1) x := by
    intro x hx
    rw [List.getD_eq_getElem _ _ (hcur2_len.symm ▸ hx)]
    by_cases hxv : x = iv
    · subst hxv; rw [List.getElem_set_self (hcur2_len.symm ▸ hx), hpv_val, hdeg_v_succ, Nat.add_assoc]
    · rw [List.getElem_set_ne (Ne.symm hxv)]
      by_cases hxu : x = iu
      · subst hxu; rw [List.getElem_set_self (hcur1_len.symm ▸ hx), hpu_val, hdeg_u_succ, Nat.add_assoc]
      · rw [List.getElem_set_ne (Ne.symm hxu), localDeg_succ G B E hj_lt x, ← hiu, ← hiv,
          ite_eq_right_iff.mpr (fun ⟨_, _, _, h⟩ => (h.elim (fun h1 => hxu h1.symm) (fun h2 => hxv h2.symm)).elim)]
        simp only [Nat.add_zero]
        have := hinv_4 x hx; rwa [List.getD_eq_getElem _ _ (hinv_1.symm ▸ hx)] at this
  have hcx_le : ∀ z < B.length,
      ((curL.set iu (pu + 1)).set iv (pv + 1)).getD z 0 ≤ localOff G B E (z + 1) := fun z hz => by
    rw [hcur_step z hz, localOff_succ]; exact Nat.add_le_add_left (hdeg_le z hz) _
  have hej_mem : E[j]'hj_lt ∈ E := List.getElem_mem hj_lt
  have hslot_uniq : ∀ x (hx : x < B.length) z (hz : z < B.length) p,
      localOff G B E x ≤ p → p < localOff G B E (x + 1) →
      localOff G B E z ≤ p → p < localOff G B E (z + 1) → x = z := fun x _ z _ p hx1 hx2 hz1 hz2 => by
    by_contra hne_xz
    rcases Nat.lt_or_gt_of_ne hne_xz with hlt | hgt
    · exact Nat.not_lt_of_ge (le_trans (localOff_mono G B E hlt) hz1) hx2
    · exact Nat.not_lt_of_ge (le_trans (localOff_mono G B E hgt) hx1) hz2
  refine ⟨hcur2_len, hto2_len, heid2_len, hcur_step, ?_, ?_⟩
  · intro x hx p hp1 hp2
    have hp_lt_next : p < localOff G B E (x + 1) := lt_of_lt_of_le hp2 (hcx_le x hx)
    have hp2_lt : p < 2 * E.length := lt_of_lt_of_le hp_lt_next (localOff_le_two_mul G B E hx)
    simp only [List.getD_eq_getElem _ _ (hto2_len.symm ▸ hp2_lt),
      List.getD_eq_getElem _ _ (heid2_len.symm ▸ hp2_lt)]
    by_cases hpv' : p = pv
    · subst hpv'
      have hxv : x = iv := hslot_uniq x hx iv hiv_lt p hp1 hp_lt_next hpv_ge hpv_lt_next
      subst hxv; simp only [List.getElem_set_self]
      exact ⟨hiu_lt, hne, hej_mem, hej_lt, Or.inr ⟨hBi_u.symm, hBi_v.symm⟩⟩
    · simp only [List.getElem_set_ne (Ne.symm hpv')]
      by_cases hpu' : p = pu
      · subst hpu'
        have hxu : x = iu := hslot_uniq x hx iu hiu_lt p hp1 hp_lt_next hpu_ge hpu_lt_next
        subst hxu; simp only [List.getElem_set_self]
        exact ⟨hiv_lt, hne.symm, hej_mem, hej_lt, Or.inl ⟨hBi_u.symm, hBi_v.symm⟩⟩
      · simp only [List.getElem_set_ne (Ne.symm hpu')]
        have hp2_old : p < curL.getD x 0 := by
          rw [hcur_step x hx] at hp2; rw [hinv_4 x hx]
          by_cases hxv : x = iv
          · subst hxv; rw [hdeg_v_succ, ← Nat.add_assoc, ← hpv_val] at hp2
            rw [← hpv_val]; exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hp2) hpv'
          · by_cases hxu : x = iu
            · subst hxu; rw [hdeg_u_succ, ← Nat.add_assoc, ← hpu_val] at hp2
              rw [← hpu_val]; exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hp2) hpu'
            · rw [localDeg_succ G B E hj_lt x, ← hiu, ← hiv,
                ite_eq_right_iff.mpr (fun ⟨_, _, _, h⟩ => (h.elim (fun h1 => hxu h1.symm) (fun h2 => hxv h2.symm)).elim),
                Nat.add_zero] at hp2
              exact hp2
        have hold := hinv_5 x hx p hp1 hp2_old
        rwa [List.getD_eq_getElem _ _ (hinv_2.symm ▸ hp2_lt),
          List.getD_eq_getElem _ _ (hinv_3.symm ▸ hp2_lt)] at hold
  · intro eid heid x hx y hy hxy hjoin
    rw [List.take_succ_eq_append_getElem hj_lt, List.mem_append, List.mem_singleton] at heid
    rcases heid with heid_old | rfl
    · obtain ⟨p, hp1, hp2, hp_len, htp⟩ := hinv_6 eid heid_old x hx y hy hxy hjoin
      have hp_lt_next : p < localOff G B E (x + 1) := by
        have hle := Nat.add_le_add_left (le_trans (localDeg_mono G B E (Nat.le_succ j) x) (hdeg_le x hx)) (localOff G B E x)
        rw [← hinv_4 x hx, ← localOff_succ] at hle
        exact lt_of_lt_of_le hp2 hle
      have hp_ne_pu : p ≠ pu := fun hpeq => by
        have hxu := hslot_uniq x hx iu hiu_lt p hp1 hp_lt_next (hpeq ▸ hpu_ge) (hpeq ▸ hpu_lt_next)
        subst hxu; rw [hpeq, hinv_4 x hx, ← hpu_val] at hp2; exact Nat.lt_irrefl pu hp2
      have hp_ne_pv : p ≠ pv := fun hpeq => by
        have hxv := hslot_uniq x hx iv hiv_lt p hp1 hp_lt_next (hpeq ▸ hpv_ge) (hpeq ▸ hpv_lt_next)
        subst hxv; rw [hpeq, hinv_4 x hx, ← hpv_val] at hp2; exact Nat.lt_irrefl pv hp2
      have hp_lt_to2 : p < ((toL.set pu iv).set pv iu).length := by rw [hto2_len, ← hinv_2]; exact hp_len
      refine ⟨p, hp1, ?_, hp_lt_to2, ?_⟩
      · rw [hcur_step x hx]; rw [hinv_4 x hx] at hp2
        exact lt_of_lt_of_le hp2 (Nat.add_le_add_left (localDeg_mono G B E (Nat.le_succ j) x) _)
      · rw [List.getD_eq_getElem _ _ hp_lt_to2,
          List.getElem_set_ne hp_ne_pv.symm, List.getElem_set_ne hp_ne_pu.symm]
        rwa [List.getD_eq_getElem _ _ hp_len] at htp
    · rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hxu : x = iu := congrArg Fin.val
          ((List.nodup_iff_injective_getElem.mp hB_nd) (a₁ := ⟨x, hx⟩) (a₂ := ⟨iu, hiu_lt⟩) (h1.symm.trans hBi_u.symm))
        have hyv : y = iv := congrArg Fin.val
          ((List.nodup_iff_injective_getElem.mp hB_nd) (a₁ := ⟨y, hy⟩) (a₂ := ⟨iv, hiv_lt⟩) (h2.symm.trans hBi_v.symm))
        subst hxu hyv
        refine ⟨pu, hpu_ge, ?_, hto2_len.symm ▸ hpu_lt_2e, ?_⟩
        · rw [hcur_step x hx, hdeg_u_succ, ← Nat.add_assoc, ← hpu_val]; exact Nat.lt_succ_self pu
        · rw [List.getD_eq_getElem _ _ (hto2_len.symm ▸ hpu_lt_2e),
            List.getElem_set_ne hpu_ne_pv.symm, List.getElem_set_self (hto1_len.symm ▸ hpu_lt_2e)]
      · have hxv : x = iv := congrArg Fin.val
          ((List.nodup_iff_injective_getElem.mp hB_nd) (a₁ := ⟨x, hx⟩) (a₂ := ⟨iv, hiv_lt⟩) (h2.symm.trans hBi_v.symm))
        have hyu : y = iu := congrArg Fin.val
          ((List.nodup_iff_injective_getElem.mp hB_nd) (a₁ := ⟨y, hy⟩) (a₂ := ⟨iu, hiu_lt⟩) (h1.symm.trans hBi_u.symm))
        subst hxv hyu
        refine ⟨pv, hpv_ge, ?_, hto2_len.symm ▸ hpv_lt_2e, ?_⟩
        · rw [hcur_step x hx, hdeg_v_succ, ← Nat.add_assoc, ← hpv_val]; exact Nat.lt_succ_self pv
        · rw [List.getD_eq_getElem _ _ (hto2_len.symm ▸ hpv_lt_2e),
            List.getElem_set_self (hto2_len.symm ▸ hpv_lt_2e)]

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
  sep_apply (csrRO_eq gPtr ePtr vIdxPtr G E vIdxFull).symm
  sep_apply (csrRW_eq cur toArr eidArr cur0 to0 eid0).symm
  sep_step -- j := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) =>
      let j := st.1; let eid_ := st.2.1; let u_ := st.2.2.1; let v_ := st.2.2.2.1
      let iu_ := st.2.2.2.2.1; let iv_ := st.2.2.2.2.2.1; let pu_ := st.2.2.2.2.2.2.1; let pv_ := st.2.2.2.2.2.2.2.1
      let curL := st.2.2.2.2.2.2.2.2.1; let toL := st.2.2.2.2.2.2.2.2.2.1; let eidL := st.2.2.2.2.2.2.2.2.2.2
      ⟨[gPtr, B.length, E.length, ePtr, vIdxPtr, cur, toArr, eidArr, j, eid_, u_, v_, iu_, iv_, pu_, pv_],
       j ≤ E.length ∧ ScatterInv G B E j curL toL eidL,
       155 * (E.length - j) + 20,
       [csrRO gPtr ePtr vIdxPtr G E vIdxFull, csrRW cur toArr eidArr curL toL eidL]⟩)
    (fun st => E.length - st.1)
    from (0, 0, 0, 0, 0, 0, 0, 0, cur0, to0, eid0)
    with ⟨j, eid_, u_, v_, iu_, iv_, pu_, pv_, curL, toL, eidL⟩
  · have hj_lt : j < E.length := by wr_omega
    have hinv_s : ScatterInv G B E j curL toL eidL := hinv_1
    wr_set ej := E[j]'hj_lt
    have hej_lt : ej < G.m := hE_lt ej (List.getElem_mem hj_lt)
    have hedge_lt := hG (G.edges[ej]'hej_lt) (List.getElem_mem hej_lt)
    have hge1 := graph_enc_edge1_getD G hej_lt
    have hge2 := graph_enc_edge2_getD G hej_lt
    have hu_lt : (G.edges.getD ej (0, 0)).1 < G.n := by rw [List.getD_eq_getElem _ _ hej_lt]; exact hedge_lt.1
    have hv_lt : (G.edges.getD ej (0, 0)).2 < G.n := by rw [List.getD_eq_getElem _ _ hej_lt]; exact hedge_lt.2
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
      rw [hEq]; dsimp only [vIdxFull] at hlt' ⊢
      rcases hget with ⟨hlt2, hq⟩ | ⟨heq', _⟩
      · rw [List.getElem?_eq_getElem hlt2, Option.some.injEq] at hq; exact hq
      · wr_omega
    sep_apply (csrRO_eq gPtr ePtr vIdxPtr G E vIdxFull)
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
    sep_apply (csrRO_eq gPtr ePtr vIdxPtr G E vIdxFull).symm
    refine se_of_seq_ex
      (α := ℕ × ℕ × List ℕ × List ℕ × List ℕ)
      (l' := fun x => [gPtr, B.length, E.length, ePtr, vIdxPtr, cur, toArr, eidArr,
        j, ej, (G.edges.getD ej (0, 0)).1, (G.edges.getD ej (0, 0)).2, iu, iv, x.1, x.2.1])
      (P := fun x => ScatterInv G B E (j + 1) x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (c' := fun _ => 155 * (E.length - (j + 1)) + 30)
      (Hs' := fun x => [csrRO gPtr ePtr vIdxPtr G E vIdxFull,
        csrRW cur toArr eidArr x.2.2.1 x.2.2.2.1 x.2.2.2.2])
      ?_ ?_
    · sep_step -- if iu < bLen
      · sep_step -- if iv < bLen
        · sep_step -- if iu == iv
          · sep_step -- skip
            exact scatter_skip_inv hj_lt hiu_eq hiv_eq hv_of_B (by omega) hinv_s
          · have hinv_1 := hinv_s.1
            have hinv_2 := hinv_s.2.1
            have hinv_3 := hinv_s.2.2.1
            have hinv_4 := hinv_s.2.2.2.1
            have hne : iu ≠ iv := by wr_omega
            have hiu_lt : iu < B.length := by wr_omega
            have hiv_lt : iv < B.length := by wr_omega
            have hBi_u : B[iu]'hiu_lt = (G.edges.getD ej (0, 0)).1 := by
              have h1 := hB_of_vIdx hu_lt (by wr_omega); convert h1 using 2
            have hBi_v : B[iv]'hiv_lt = (G.edges.getD ej (0, 0)).2 := by
              have h1 := hB_of_vIdx hv_lt (by wr_omega); convert h1 using 2
            have hdeg_le : ∀ x < B.length, localDeg G B E (j + 1) x ≤ localDeg G B E E.length x :=
              fun x _ => localDeg_mono G B E (by wr_omega) x
            wr_set pu := curL[iu]'(by wr_omega)
            have hpu_val : pu = localOff G B E iu + localDeg G B E j iu := by
              have := hinv_4 iu hiu_lt; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
            have hpv_val : curL[iv]'(by wr_omega) = localOff G B E iv + localDeg G B E j iv := by
              have := hinv_4 iv hiv_lt; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
            have hpu_lt_2e : pu < 2 * E.length := by
              have h1 : localOff G B E iu + localDeg G B E j iu < localOff G B E (iu + 1) := by
                rw [localOff_succ]; have := hdeg_le iu hiu_lt
                rw [localDeg_succ G B E hj_lt iu, ← hiu_eq, ← hiv_eq,
                  ite_eq_left_iff.mpr (fun h => absurd ⟨hiu_lt, hiv_lt, hne, Or.inl rfl⟩ h)] at this; wr_omega
              exact lt_of_lt_of_le (by rw [hpu_val]; exact h1) (localOff_le_two_mul G B E (by wr_omega))
            have hpv_lt_2e : curL[iv]'(by wr_omega) < 2 * E.length := by
              have h1 : localOff G B E iv + localDeg G B E j iv < localOff G B E (iv + 1) := by
                rw [localOff_succ]; have := hdeg_le iv hiv_lt
                rw [localDeg_succ G B E hj_lt iv, ← hiu_eq, ← hiv_eq,
                  ite_eq_left_iff.mpr (fun h => absurd ⟨hiu_lt, hiv_lt, hne, Or.inr rfl⟩ h)] at this; wr_omega
              exact lt_of_lt_of_le (by rw [hpv_val]; exact h1) (localOff_le_two_mul G B E (by wr_omega))
            sep_apply (csrRW_eq cur toArr eidArr curL toL eidL)
            sep_step -- pu := mem[cur + iu]
            sep_step -- mem[toArr + pu] := iv
            sep_step -- mem[eidArr + pu] := eid
            sep_step -- mem[cur + iu] := pu + 1
            have hpv_get : (curL.set iu (pu + 1))[iv]'(by simp [hinv_1]; wr_omega) = curL[iv]'(by wr_omega) :=
              List.getElem_set_ne (by wr_omega) _
            have hpv_lt_toL : (curL.set iu (pu + 1))[iv]'(by simp [hinv_1]; wr_omega) < toL.length := by
              rw [hpv_get]; wr_omega
            have hpv_lt_eidL : (curL.set iu (pu + 1))[iv]'(by simp [hinv_1]; wr_omega) < eidL.length := by
              rw [hpv_get]; wr_omega
            sep_step -- pv := mem[cur + iv]
            have hpv_eq : pv = curL[iv]'(by wr_omega) := by rw [hpv, hpv_get]
            have hpv_lt_to' : pv < (toL.set pu iv).length := by simp [hpv_eq]; wr_omega
            have hpv_lt_eid' : pv < (eidL.set pu (E[j]'hj_lt)).length := by simp [hpv_eq]; wr_omega
            sep_step -- mem[toArr + pv] := iu
            sep_step -- mem[eidArr + pv] := eid
            sep_step -- mem[cur + iv] := pv + 1
            have hact := scatter_active_inv hB_nd hj_lt hej_lt hiu_lt hiv_lt hne hiu_eq hiv_eq
              hBi_u hBi_v hinv_s rfl hpv_eq
            exact le_iSup_of_credits (curL[iu]'(by wr_omega), pv,
                (curL.set iu (curL[iu]'(by wr_omega) + 1)).set iv (pv + 1),
                (toL.set (curL[iu]'(by wr_omega)) iv).set pv iu,
                (eidL.set (curL[iu]'(by wr_omega)) (E[j]'hj_lt)).set pv (E[j]'hj_lt))
              rfl ⟨rfl, hact, rfl⟩ (by wr_omega)
              (by simp only [List.prod_cons, List.prod_nil, mul_one, List.cons_append, List.nil_append, csrRW]; ac_rfl)
        · sep_step -- skip
          exact scatter_skip_inv hj_lt hiu_eq hiv_eq hv_of_B (by omega) hinv_s
      · sep_step -- skip
        exact scatter_skip_inv hj_lt hiu_eq hiv_eq hv_of_B (by omega) hinv_s
    · intro ⟨pu', pv', curL', toL', eidL'⟩ hinv_next
      sep_step -- j := j + 1
  · have hjeq : j = E.length := by wr_omega
    subst hjeq
    obtain ⟨hinv_1, hinv_2, hinv_3, hinv_4, hinv_5, hinv_6⟩ := hinv_1
    sep_apply (csrRO_eq gPtr ePtr vIdxPtr G E vIdxFull)
    sep_apply (csrRW_eq cur toArr eidArr curL toL eidL)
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
  · refine ⟨hcur0_len, hto0, heid0, hcur0_get, ?_, ?_⟩
    · intro x hx p hp1 hp2; rw [hcur0_get x hx] at hp2; wr_omega
    · intro eid heid; simp at heid

end MinorDecomp

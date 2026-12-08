module

public import MinorDecomp.Society.Peel
import MinorDecomp.Torso.AddChords
import MinorDecomp.Wram.FastArithHook

/-!
# A boundary cycle inside a face, keeping orientability

To paste a rendition into a cell (Lemma 10.1, of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)), the proof draws a
boundary cycle through the terminals inside the face of the cell, and then identifies the two
boundary cycles. `NodeMap.addRimCycle` draws the boundary cycle by adding chords one at a time, and
records that the Euler characteristic does not change. `NodeMap.rimFold` is the same construction,
and `NodeMap.rimFold_spec` records that orientability does not change either (each chord is added
inside a face, `Map.isOrientable_addEdge_iff`). The surface of the band of Lemma 10.7 may be
orientable or not, so the proof of Lemma 10.1 needs this. -/

namespace MinorDecomp

private theorem faceStep_iterate_mod {M : Map} {f : Fin M.F} (n : ℕ) :
    M.faceStep^[n] f = M.faceStep^[n % M.faceLength f] f := by
  have hmul : ∀ q, M.faceStep^[M.faceLength f * q] f = f := by
    intro q; induction q with
    | zero => rfl
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih]
      exact M.faceStep_iterate_faceLength f
  conv_lhs => rw [← Nat.div_add_mod n (M.faceLength f), add_comm]
  rw [Function.iterate_add_apply, hmul]

public section

/-- Add an edge between the corners at the flags numbered `xy.1` and `xy.2`, when both are
flags. -/
@[expose] def NodeMap.addEdgeN (M : NodeMap) (xy : ℕ × ℕ) : NodeMap :=
  if h : xy.1 < M.F ∧ xy.2 < M.F then M.addEdge ⟨xy.1, h.1⟩ ⟨xy.2, h.2⟩ else M

/-- The chords of the boundary cycle through the corners `cs` of a face of a map with `F` flags:
chord `k` joins corner `k` to corner `k + 1`, and the last chord joins the last corner to the
flag `F + 2`, the corner that the first chord adds at corner `0` inside the face. -/
@[expose] def rimChords (F : ℕ) (cs : List ℕ) : List (ℕ × ℕ) :=
  (List.range cs.length).map fun k =>
    (cs.getD k 0, if k + 1 < cs.length then cs.getD (k + 1) 0 else F + 2)

/-- The boundary cycle through the corners `cs`, drawn by adding its chords one at a time. -/
@[expose] def NodeMap.rimFold (M : NodeMap) (cs : List ℕ) : NodeMap :=
  (rimChords M.F cs).foldl NodeMap.addEdgeN M

theorem rimChords_take_succ (F : ℕ) (cs : List ℕ) {k : ℕ} (hk : k < cs.length) :
    (rimChords F cs).take (k + 1) = (rimChords F cs).take k ++
      [(cs.getD k 0, if k + 1 < cs.length then cs.getD (k + 1) 0 else F + 2)] := by
  unfold rimChords
  rw [List.take_add_one, List.getElem?_map, List.getElem?_range hk]
  rfl

theorem rimChords_length (F : ℕ) (cs : List ℕ) : (rimChords F cs).length = cs.length := by
  simp [rimChords]

theorem NodeMap.foldl_rimChords_take_succ (M : NodeMap) (cs : List ℕ) {k : ℕ}
    (hk : k < cs.length) :
    ((rimChords M.F cs).take (k + 1)).foldl NodeMap.addEdgeN M =
      (((rimChords M.F cs).take k).foldl NodeMap.addEdgeN M).addEdgeN
        (cs.getD k 0, if k + 1 < cs.length then cs.getD (k + 1) 0 else M.F + 2) := by
  rw [rimChords_take_succ _ _ hk, List.foldl_append]
  rfl

theorem NodeMap.addEdgeN_eq (M : NodeMap) (x y : Fin M.F) {a b : ℕ} (ha : a = x.1)
    (hb : b = y.1) : M.addEdgeN (a, b) = M.addEdge x y := by
  subst ha hb
  unfold NodeMap.addEdgeN
  rw [dite_eq_left ⟨x.2, y.2⟩]

/-- **The boundary cycle on given corners** (Lemma 10.1). Let `f₂` be a flag of the
face `f₀` of a valid `NodeMap` `M`, and let `idx` be increasing positions below the length of the
face, with `idx 0 = 0`, at whose corners the labels are `ω` (`4 ≤ ω.length`, `ω.Nodup`). Adding
the chords of the boundary cycle through the corners `cs` at these positions (`NodeMap.rimFold`)
gives a valid map with `4 |ω|` more flags. The old flags keep their numbers, and the flag `M.F + 2`
lies on a face of length `|ω|` whose corners carry `ω` in order. As in `NodeMap.addRimCycle`, the
Euler characteristic, the orientability, the nodes, and the faces other than `f₀` do not change. -/
theorem NodeMap.rimFold_spec {M : NodeMap} (hM : M.IsValid) {f₀ f₂ : Fin M.F} {ω : List ℕ}
    (h4 : 4 ≤ ω.length) (hnd : ω.Nodup) (hsf2 : M.SameFace f₀ f₂)
    {idx : Fin ω.length → ℕ} (hidx0 : idx ⟨0, by omega⟩ = 0) (hidx_mono : StrictMono idx)
    (hidx_lt : ∀ j, idx j < M.faceLength f₂)
    (hidx_lab : ∀ j : Fin ω.length, M.lab (M.faceStep^[idx j] f₂) = some ω[j])
    {cs : List ℕ} (hcs : cs = List.ofFn fun j => (M.faceStep^[idx j] f₂).1) :
    (M.rimFold cs).F = M.F + 4 * ω.length ∧
    ∃ (emb : Fin M.F ↪ Fin (M.rimFold cs).F) (f' : Fin (M.rimFold cs).F),
      (∀ z, (emb z).1 = z.1) ∧ f'.1 = M.F + 2 ∧
      (M.rimFold cs).IsValid ∧ (M.rimFold cs).eulerChar = M.eulerChar ∧
      ((M.rimFold cs).IsOrientable ↔ M.IsOrientable) ∧
      (∀ v, (M.rimFold cs).IsNode v ↔ M.IsNode v) ∧
      (∀ z, (M.rimFold cs).lab (emb z) = M.lab z) ∧
      (∀ a b, (M.rimFold cs).SameVertex (emb a) (emb b) ↔ M.SameVertex a b) ∧
      (∀ z, ¬ M.SameFace f₀ z →
        (M.rimFold cs).faceStep (emb z) = emb (M.faceStep z) ∧
        (M.rimFold cs).faceLength (emb z) = M.faceLength z ∧
        (∀ w, (M.rimFold cs).SameFace (emb z) (emb w) ↔ M.SameFace z w) ∧
        (∀ ω', M.AppearsAround z ω' → (M.rimFold cs).AppearsAround (emb z) ω')) ∧
      (M.rimFold cs).faceLength f' = ω.length ∧
      (∀ i : Fin ω.length, (M.rimFold cs).lab ((M.rimFold cs).faceStep^[i.1] f') = some ω[i]) ∧
      (∀ z : Fin M.F, ¬ M.SameFace f₀ z → ¬ (M.rimFold cs).SameFace f' (emb z)) := by
  let m := ω.length
  have hm_pos : 0 < m := by omega
  let L := M.faceLength f₂
  have hidx_lt : ∀ j : Fin m, idx j < L := hidx_lt
  have hidx_mono : ∀ i j : Fin m, i < j → idx i < idx j := fun i j h => hidx_mono h
  have hcs_len : cs.length = m := by rw [hcs, List.length_ofFn]
  have hcs_get : ∀ (k : ℕ) (hk : k < m), cs.getD k 0 = (M.faceStep^[idx ⟨k, hk⟩] f₂).1 := by
    intro k hk
    have hk' : k < ω.length := hk
    subst hcs
    simp [List.getD_eq_getElem?_getD, hk']
  have hind : ∀ (k : ℕ) (hk : k < m),
      ∃ (Mk : NodeMap) (emb : Fin M.F ↪ Fin Mk.F) (f_cur : Fin Mk.F),
        Mk = ((rimChords M.F cs).take k).foldl NodeMap.addEdgeN M ∧ Mk.F = M.F + 4 * k ∧
        (∀ z, (emb z).1 = z.1) ∧ (0 < k → f_cur.1 = M.F + 2) ∧
        Mk.IsValid ∧ Mk.eulerChar = M.eulerChar ∧ (Mk.IsOrientable ↔ M.IsOrientable) ∧
        (∀ v, Mk.IsNode v ↔ M.IsNode v) ∧
        (∀ z, Mk.lab (emb z) = M.lab z) ∧
        (∀ a b, Mk.SameVertex (emb a) (emb b) ↔ M.SameVertex a b) ∧
        (∀ z, ¬ M.SameFace f₀ z →
          Mk.faceStep (emb z) = emb (M.faceStep z) ∧
          Mk.faceLength (emb z) = M.faceLength z ∧
          (∀ w, Mk.SameFace (emb z) (emb w) ↔ M.SameFace z w) ∧
          (∀ ω', M.AppearsAround z ω' → Mk.AppearsAround (emb z) ω')) ∧
        Mk.faceLength f_cur = k + (L - idx ⟨k, hk⟩) ∧
        (∀ j : Fin k, Mk.lab (Mk.faceStep^[j.1] f_cur) = some (ω[j.1]'(by omega))) ∧
        (∀ d : ℕ, d < L - idx ⟨k, hk⟩ →
          Mk.faceStep^[k + d] f_cur = emb (M.faceStep^[idx ⟨k, hk⟩ + d] f₂)) ∧
        (∀ z : Fin M.F, ¬ M.SameFace f₀ z → ¬ Mk.SameFace f_cur (emb z)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨M, Function.Embedding.refl _, f₂, by simp, by simp, fun _ => rfl,
        fun h => absurd h (Nat.lt_irrefl 0), hM, rfl, Iff.rfl, fun _ => Iff.rfl,
        fun _ => rfl, fun _ _ => Iff.rfl,
        fun _ _ => ⟨rfl, rfl, fun _ => Iff.rfl, fun _ h => h⟩,
        by rw [hidx0]; omega,
        fun j => Fin.elim0 j,
        fun d _ => by simp [hidx0],
        fun z hz hsf => hz (hsf2.trans hsf)⟩
    | succ k ih =>
      intro hk
      obtain ⟨Mk, emb, f_cur, hMk_eq, hMkF, hemb, hfcur, hMkv, hMke, hMko, hMkN, hlab, hsv, hunt,
        hfl_cur, hrim, hsuf, hoff⟩ := ih (by omega)
      let x := Mk.faceStep^[k] f_cur
      let step := idx ⟨k + 1, hk⟩ - idx ⟨k, by omega⟩
      have hmono_k : idx ⟨k, by omega⟩ < idx ⟨k + 1, hk⟩ :=
        hidx_mono ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have hflx : Mk.faceLength x = k + (L - idx ⟨k, by omega⟩) :=
        (hMkv.1.faceLength_eq_of_sameFace (Mk.sameFace_faceStep_iterate f_cur k)).trans hfl_cur
      have hstep_lt : step < Mk.faceLength x := by
        have := hidx_lt ⟨k + 1, hk⟩; dsimp only [step]; omega
      let y := Mk.faceStep^[step] x
      have hx_eq : x = emb (M.faceStep^[idx ⟨k, by omega⟩] f₂) := by
        have := hsuf 0 (by have := hidx_lt ⟨k, by omega⟩; omega)
        simpa [x] using this
      have hy_eq : y = emb (M.faceStep^[idx ⟨k + 1, hk⟩] f₂) := by
        have hlt_d : step < L - idx ⟨k, by omega⟩ := by
          have := hidx_lt ⟨k + 1, hk⟩; dsimp only [step]; omega
        have h1 := hsuf step hlt_d
        have hadd : idx ⟨k, by omega⟩ + step = idx ⟨k + 1, hk⟩ := by dsimp only [step]; omega
        rw [hadd] at h1
        simpa [y, x, ← Function.iterate_add_apply, Nat.add_comm] using h1
      have hx_lab : Mk.lab x = some (ω[k]'(by omega)) := by
        rw [hx_eq, hlab]; exact hidx_lab ⟨k, by omega⟩
      have hy_lab : Mk.lab y = some (ω[k + 1]'(by omega)) := by
        rw [hy_eq, hlab]; exact hidx_lab ⟨k + 1, hk⟩
      have hxy : Mk.SameFaceOrbit x y := ⟨step, rfl⟩
      have hne_xy : x ≠ y := fun h => by
        have h1 := hx_lab.symm.trans ((congrArg Mk.lab h).trans hy_lab)
        have h2 := (List.Nodup.getElem_inj_iff hnd).mp (Option.some.inj h1)
        omega
      let Mk' := Mk.addEdge x y
      have hMk'v : Mk'.IsValid := Mk.addEdge_isValid hMkv hxy hne_xy
      let emb' : Fin M.F ↪ Fin Mk'.F := emb.trans ⟨Mk.oldFlag, Mk.oldFlag_injective⟩
      obtain ⟨_, _, _, hprefR, hRL, hRL1⟩ :=
        Map.addEdge_faceStep_prefix hMkv.1 hxy hne_xy hstep_lt rfl
      obtain ⟨_, hflR⟩ := Map.faceLength_addEdge hMkv.1 hxy hne_xy hstep_lt rfl
      let rem : ℕ := L - idx ⟨k + 1, hk⟩
      let f_cur' : Fin Mk'.F := Mk'.faceStep^[rem] (Mk.oldFlag y)
      have hfl_fcur' : Mk'.faceLength f_cur' = (k + 1) + (L - idx ⟨k + 1, hk⟩) := by
        have hsf := Mk'.sameFace_faceStep_iterate (Mk.oldFlag y) rem
        rw [hMk'v.1.faceLength_eq_of_sameFace hsf, hflR, hflx]
        have := hidx_lt ⟨k + 1, hk⟩; dsimp only [step]; omega
      have hnot_x_old : ∀ z : Fin M.F, ¬ M.SameFace f₀ z → ¬ Mk.SameFace x (emb z) := fun z hz h =>
        hoff z hz ((Mk.sameFace_faceStep_iterate f_cur k).trans h)
      have hstep_add_k : Mk.faceLength x - step = rem + k := by
        have := hidx_lt ⟨k + 1, hk⟩; dsimp only [rem, step]; omega
      have hiter_lt_k : ∀ j < k, Mk'.faceStep^[j] f_cur' = Mk.oldFlag (Mk.faceStep^[j] f_cur) := by
        intro j hj
        dsimp only [f_cur']
        rw [← Function.iterate_add_apply, Nat.add_comm, hprefR (rem + j) (by omega)]
        congr 1; dsimp only [x]
        rw [← Function.iterate_add_apply, faceStep_iterate_mod, hfl_cur]
        have hsum : step + (rem + j) + k = j + (k + (L - idx ⟨k, by omega⟩)) := by
          have := hidx_lt ⟨k + 1, hk⟩; dsimp only [rem, step]; omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hiter_k : Mk'.faceStep^[k] f_cur' = Mk.newFlag2 := by
        dsimp only [f_cur']
        rw [← Function.iterate_add_apply, Nat.add_comm, ← hstep_add_k, hRL]
      have hiter_suf : ∀ d < rem,
          Mk'.faceStep^[k + 1 + d] f_cur' = emb' (M.faceStep^[idx ⟨k + 1, hk⟩ + d] f₂) := by
        intro d hd
        have h1 : Mk'.faceStep^[k + 1 + d] f_cur' = Mk'.faceStep^[d] (Mk.oldFlag y) := by
          dsimp only [f_cur']
          rw [← Function.iterate_add_apply,
            show k + 1 + d + rem = d + (Mk.faceLength x - step + 1) by omega,
            Function.iterate_add_apply, hRL1]
        rw [h1, hprefR d (by omega)]
        change Mk.oldFlag (Mk.faceStep^[step + d] x) =
          Mk.oldFlag (emb (M.faceStep^[idx ⟨k + 1, hk⟩ + d] f₂))
        congr 1; dsimp only [x]
        rw [← Function.iterate_add_apply, show step + d + k = k + (step + d) by omega]
        have hds : step + d < L - idx ⟨k, by omega⟩ := by
          have := hidx_lt ⟨k + 1, hk⟩; dsimp only [rem, step] at hd ⊢; omega
        rw [hsuf (step + d) hds]
        congr 2; dsimp only [step]; omega
      have hMk'_eq : Mk' = ((rimChords M.F cs).take (k + 1)).foldl NodeMap.addEdgeN M := by
        rw [NodeMap.foldl_rimChords_take_succ _ _ (by omega), ← hMk_eq, ite_eq_left (by omega)]
        refine (Mk.addEdgeN_eq x y ?_ ?_).symm
        · rw [hcs_get k (by omega), hx_eq, hemb]
        · rw [hcs_get (k + 1) hk, hy_eq, hemb]
      have hfcur' : f_cur'.1 = M.F + 2 := by
        rcases Nat.eq_zero_or_pos k with hk0 | hk0
        · have h1 : Mk'.faceStep^[k] f_cur' = Mk.newFlag2 := hiter_k
          rw [hk0, Function.iterate_zero, id] at h1
          rw [h1]; show Mk.F + 2 = M.F + 2; rw [hMkF, hk0]
        · have h1 := hiter_lt_k 0 hk0
          rw [Function.iterate_zero, id, Function.iterate_zero, id] at h1
          rw [h1]; exact hfcur hk0
      refine ⟨Mk', emb', f_cur', hMk'_eq, by show Mk.F + 4 = _; omega,
        fun z => hemb z, fun _ => hfcur',
        hMk'v, (Mk.addEdge_eulerChar hMkv hxy hne_xy).trans hMke,
        (Map.isOrientable_addEdge_iff hMkv.1 hxy hne_xy).trans hMko,
        fun v => (Mk.addEdge_isNode_iff x y v).trans (hMkN v),
        fun z => by simp [emb', Mk', NodeMap.addEdge, Map.oldFlag, (emb z).2, hlab z],
        fun a b => (Map.sameVertex_addEdge_old_iff hMkv.1 hxy hne_xy).trans (hsv a b),
        fun z hz => ?_,
        hfl_fcur', fun j => ?_, hiter_suf, fun z hz => ?_⟩
      · have hnx := hnot_x_old z hz
        refine ⟨Map.addEdge_faceStep_untouched hMkv.1 hxy hnx ▸ (congrArg Mk.oldFlag (hunt z hz).1),
          (Map.addEdge_faceLength_untouched hMkv.1 hxy hnx).trans (hunt z hz).2.1,
          fun w => (Map.addEdge_sameFace_untouched_iff hMkv.1 hxy hne_xy hnx (emb w)).trans
            ((hunt z hz).2.2.1 w),
          fun ω' hω' =>
            Mk.addEdge_appearsAround_untouched hMkv.1 hxy hnx ((hunt z hz).2.2.2 ω' hω')⟩
      · by_cases hjk : j.1 < k
        · rw [hiter_lt_k j.1 hjk]
          simp [Mk', Map.oldFlag, (Mk.faceStep^[j.1] f_cur).2, hrim ⟨j.1, hjk⟩]
        · have hjlt : j.1 < k + 1 := j.2
          have hj_eq : j.1 = k := by omega
          have hj_fin : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hj_eq
          subst hj_fin
          rw [hiter_k]
          simp [Mk', Map.newFlag2, hx_lab]
      · intro hsf
        have hsf_y : Mk'.SameFace (Mk.oldFlag y) (Mk.oldFlag (emb z)) :=
          (Mk'.sameFace_faceStep_iterate (Mk.oldFlag y) rem).trans hsf
        exact (Map.addEdge_not_sameFace_split_untouched hMkv.1 hxy hne_xy (hnot_x_old z hz)).2 hsf_y
  obtain ⟨Mk, emb, f_cur, hMk_eq, hMkF, hemb, hfcur, hMkv, hMke, hMko, hMkN, hlab, hsv, hunt,
    hfl_cur, hrim, hsuf, hoff⟩ := hind (m - 1) (by omega)
  let x := Mk.faceStep^[m - 1] f_cur
  let step := L - idx ⟨m - 1, by omega⟩
  have hflx : Mk.faceLength x = (m - 1) + step :=
    (hMkv.1.faceLength_eq_of_sameFace (Mk.sameFace_faceStep_iterate f_cur (m - 1))).trans hfl_cur
  have hstep_lt : step < Mk.faceLength x := by rw [hflx]; omega
  have hstep_eq : Mk.faceStep^[step] x = f_cur := by
    dsimp only [x]
    rw [← Function.iterate_add_apply, Nat.add_comm, ← hfl_cur]
    exact Mk.faceStep_iterate_faceLength f_cur
  have hx_eq : x = emb (M.faceStep^[idx ⟨m - 1, by omega⟩] f₂) := by
    have := hsuf 0 (by have := hidx_lt ⟨m - 1, by omega⟩; omega); simpa [x] using this
  have hx_lab : Mk.lab x = some (ω[m - 1]'(by omega)) := by
    rw [hx_eq, hlab]; exact hidx_lab ⟨m - 1, by omega⟩
  have hfcur_lab : Mk.lab f_cur = some (ω[0]'(by omega)) := by
    simpa using hrim ⟨0, by omega⟩
  have hxy : Mk.SameFaceOrbit x f_cur := ⟨step, hstep_eq⟩
  have hne_xy : x ≠ f_cur := fun h => by
    have h1 := hx_lab.symm.trans ((congrArg Mk.lab h).trans hfcur_lab)
    have h2 := (List.Nodup.getElem_inj_iff hnd).mp (Option.some.inj h1)
    omega
  let M' := Mk.addEdge x f_cur
  have hM'v : M'.IsValid := Mk.addEdge_isValid hMkv hxy hne_xy
  let emb' : Fin M.F ↪ Fin M'.F := emb.trans ⟨Mk.oldFlag, Mk.oldFlag_injective⟩
  let f' : Fin M'.F := Mk.oldFlag f_cur
  obtain ⟨_, _, _, hprefR, hRL, _⟩ :=
    Map.addEdge_faceStep_prefix hMkv.1 hxy hne_xy hstep_lt hstep_eq
  obtain ⟨_, hflR⟩ := Map.faceLength_addEdge hMkv.1 hxy hne_xy hstep_lt hstep_eq
  have hfl_f' : M'.faceLength f' = m := by rw [hflR, hflx]; omega
  have hnot_x_old : ∀ z : Fin M.F, ¬ M.SameFace f₀ z → ¬ Mk.SameFace x (emb z) := fun z hz h =>
    hoff z hz ((Mk.sameFace_faceStep_iterate f_cur (m - 1)).trans h)
  have hiter_f' : ∀ j : Fin m,
      M'.lab (M'.faceStep^[j.1] f') = some ω[j] := by
    intro j
    by_cases hjm : j.1 < m - 1
    · have hstep_j : M'.faceStep^[j.1] f' = Mk.oldFlag (Mk.faceStep^[j.1] f_cur) := by
        rw [hprefR j.1 (by omega)]
        congr 1; dsimp only [x]
        rw [← Function.iterate_add_apply, faceStep_iterate_mod, hfl_cur]
        have hsum : step + j.1 + (m - 1) = j.1 + (m - 1 + step) := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hstep_j]
      simp [M', Map.oldFlag, (Mk.faceStep^[j.1] f_cur).2, hrim ⟨j.1, hjm⟩]
    · have hj_eq : j.1 = m - 1 := by have := j.2; omega
      have hstep_j : M'.faceStep^[j.1] f' = Mk.newFlag2 := by
        rw [hj_eq, show m - 1 = Mk.faceLength x - step by omega]; exact hRL
      rw [hstep_j]
      simp only [Fin.getElem_fin, hj_eq]
      simp [M', Map.newFlag2, hx_lab]
  have hM'_eq : M' = M.rimFold cs := by
    have hall : (rimChords M.F cs).take (m - 1 + 1) = rimChords M.F cs :=
      List.take_of_length_le (by rw [rimChords_length]; omega)
    unfold NodeMap.rimFold
    rw [← hall, NodeMap.foldl_rimChords_take_succ _ _ (by omega), ← hMk_eq, ite_eq_right (by omega)]
    refine (Mk.addEdgeN_eq x f_cur ?_ ?_).symm
    · rw [hcs_get (m - 1) (by omega), hx_eq, hemb]
    · rw [hfcur (by omega)]
  have hM'F : M'.F = M.F + 4 * ω.length := by
    show Mk.F + 4 = _
    have : m = ω.length := rfl
    omega
  rw [← hM'_eq]
  refine ⟨hM'F, emb', f', fun z => hemb z, hfcur (by omega),
    hM'v, (Mk.addEdge_eulerChar hMkv hxy hne_xy).trans hMke,
    (Map.isOrientable_addEdge_iff hMkv.1 hxy hne_xy).trans hMko,
    fun v => (Mk.addEdge_isNode_iff x f_cur v).trans (hMkN v),
    fun z => by simp [emb', M', NodeMap.addEdge, Map.oldFlag, (emb z).2, hlab z],
    fun a b => (Map.sameVertex_addEdge_old_iff hMkv.1 hxy hne_xy).trans (hsv a b),
    fun z hz => ?_,
    hfl_f', fun i => hiter_f' i, fun z hz => ?_⟩
  · have hnx := hnot_x_old z hz
    refine ⟨Map.addEdge_faceStep_untouched hMkv.1 hxy hnx ▸ (congrArg Mk.oldFlag (hunt z hz).1),
      (Map.addEdge_faceLength_untouched hMkv.1 hxy hnx).trans (hunt z hz).2.1,
      fun w => (Map.addEdge_sameFace_untouched_iff hMkv.1 hxy hne_xy hnx (emb w)).trans
        ((hunt z hz).2.2.1 w),
      fun ω' hω' => Mk.addEdge_appearsAround_untouched hMkv.1 hxy hnx ((hunt z hz).2.2.2 ω' hω')⟩
  · exact (Map.addEdge_not_sameFace_split_untouched hMkv.1 hxy hne_xy (hnot_x_old z hz)).2


end

end MinorDecomp

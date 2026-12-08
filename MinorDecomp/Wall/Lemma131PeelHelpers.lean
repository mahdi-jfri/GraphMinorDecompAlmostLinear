module

public import MinorDecomp.Wall.Lemma131PeelMath
public import MinorDecomp.Nest.ScanAlgo
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Peeling Sub-Procedures and Pure Table Bridges for Lemma 13.1

Pure bridges and the first three linear-time Word-RAM sub-procedures for peeling a closed sphere
map `M` along a cycle `C` toward `f_side` (Lemma 13.1):

- Pure bridges: `cycleMarkFold_eq_cycleMarkArray`, `oldToNewTable_getD_eq`,
  `peelRewireLoop_eq_of_agree`, `peelTablePref_t0_t2_eq`.
- `markCycleFlags`: sets `onC[c] = onC[t0[c]] = onC[t2[c]] = onC[t0[t2[c]]] = 1` (`O(|C| + 1)`).
- `alignCycleBySideAlgo`: aligns `C` to the `side = 1` side (`O(|C| + 1)`).
- `collectKeptFlags`: collects `keptFlagsBySide` and builds `oldToNew` (`O(F + 1)`).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Pure Helpers Bridging Word-RAM Loops to `concretePeelMap` -/

@[expose] public section

/-- Fold marking the four flags of each cycle edge `C[0 .. k - 1]` in an array of length `M.F`. -/
def cycleMarkFold (M : Map) (C : List (Fin M.F)) : ℕ → List ℕ
  | 0 => List.replicate M.F 0
  | k + 1 =>
    let prev := cycleMarkFold M C k
    if hk : k < C.length then
      let c := C[k]'hk
      (((prev.set c.1 1).set (M.t0 c).1 1).set (M.t2 c).1 1).set (M.t0 (M.t2 c)).1 1
    else prev

/-- Prefix of `keptFlagsBySide M side` over flags `0 .. k - 1`. -/
def keptFlagsPrefix (M : Map) (side : List ℕ) (k : ℕ) : List (Fin M.F) :=
  ((List.finRange M.F).take k).filter fun z =>
    (side.getD z.1 0 == 1) || (side.getD (M.t2 z).1 0 == 1)

/-- Prefix of the inverse table `oldToNew` after processing flags `0 .. k - 1`. -/
def oldToNewPrefix (M : Map) (side : List ℕ) : ℕ → List ℕ
  | 0 => List.replicate M.F 0
  | k + 1 =>
    let prev := oldToNewPrefix M side k
    if hk : k < M.F then
      let z : Fin M.F := ⟨k, hk⟩
      if (side.getD k 0 == 1) || (side.getD (M.t2 z).1 0 == 1) then
        prev.set k (keptFlagsPrefix M side k).length
      else prev
    else prev

/-- Full `oldToNew` table produced by `collectKeptFlags`. -/
def oldToNewTable (M : Map) (side : List ℕ) : List ℕ :=
  oldToNewPrefix M side M.F

/-- Prefix of reindexed `t0`/`t1`/`t2` table over `0 .. k - 1` using `oldToNew`. -/
def peelTablePref (M : Map) (kept : List (Fin M.F)) (oldToNew : List ℕ)
    (fn : Fin M.F → Fin M.F) (k : ℕ) : List ℕ :=
  (kept.take k).map fun z => oldToNew.getD (fn z).1 0

/-- Prefix of copied labels over `0 .. k - 1`. -/
def peelLabPref (M : NodeMap) (kept : List (Fin M.F)) (k : ℕ) : List ℕ :=
  (kept.take k).map fun z => (M.lab z).getD 0

end

public lemma list_set_pref_at_peel {D pref : List ℕ} {i v : ℕ}
    (hp : pref.length = i) (hi : i < D.length) :
    (pref ++ D.drop i).set i v = (pref ++ [v]) ++ D.drop (i + 1) := by
  rw [List.set_append, ite_eq_right (by wr_omega), hp, Nat.sub_self, List.append_assoc]
  congr 1
  rw [← List.cons_getElem_drop_succ (h := hi), List.set_cons_zero]; rfl

public lemma cycleMarkFold_length (M : Map) (C : List (Fin M.F)) (k : ℕ) :
    (cycleMarkFold M C k).length = M.F := by
  induction k with
  | zero => simp [cycleMarkFold]
  | succ k ih => simp only [cycleMarkFold]; split_ifs <;> simp [ih]

public lemma cycleMarkFold_eq_cycleMarkArray (M : Map) (C : List (Fin M.F)) :
    cycleMarkFold M C C.length = cycleMarkArray M C := by
  have hinv : ∀ k ≤ C.length, ∀ z : Fin M.F,
      (cycleMarkFold M C k)[z.1]'(by rw [cycleMarkFold_length]; exact z.2) =
        if (C.take k).any (fun c => decide (z = c ∨ z = M.t0 c ∨ z = M.t2 c ∨ z = M.t0 (M.t2 c)))
        then 1 else 0 := by
    intro k
    induction k with
    | zero => intro _ z; simp [cycleMarkFold]
    | succ m ih =>
      intro hm z
      have hml : m < C.length := by wr_omega
      let c := C[m]'hml
      have hlen := cycleMarkFold_length M C m
      have hstep : cycleMarkFold M C (m + 1) =
          ((((cycleMarkFold M C m).set c.1 1).set (M.t0 c).1 1).set (M.t2 c).1 1).set (M.t0 (M.t2 c)).1 1 := by
        simp only [cycleMarkFold, dite_eq_left hml, c]
      have htk : C.take (m + 1) = C.take m ++ [c] := List.take_succ_eq_append_getElem hml
      rw [htk, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
      simp only [hstep]
      by_cases h4 : z.1 = (M.t0 (M.t2 c)).1
      · have hz4 : z = M.t0 (M.t2 c) := Fin.ext h4
        have hgs := List.getElem_set_self (l := (((cycleMarkFold M C m).set c.1 1).set (M.t0 c).1 1).set (M.t2 c).1 1)
          (i := (M.t0 (M.t2 c)).1) (a := 1) (by simp [hlen, (M.t0 (M.t2 c)).2])
        exact (by simpa only [← h4] using hgs : _ = 1).trans (by simp [hz4])
      · rw [List.getElem_set_ne (Ne.symm h4) (by simp [hlen, z.2])]
        by_cases h3 : z.1 = (M.t2 c).1
        · have hz3 : z = M.t2 c := Fin.ext h3
          have hgs := List.getElem_set_self (l := ((cycleMarkFold M C m).set c.1 1).set (M.t0 c).1 1)
            (i := (M.t2 c).1) (a := 1) (by simp [hlen, (M.t2 c).2])
          exact (by simpa only [← h3] using hgs : _ = 1).trans (by simp [hz3])
        · rw [List.getElem_set_ne (Ne.symm h3) (by simp [hlen, z.2])]
          by_cases h2 : z.1 = (M.t0 c).1
          · have hz2 : z = M.t0 c := Fin.ext h2
            have hgs := List.getElem_set_self (l := (cycleMarkFold M C m).set c.1 1)
              (i := (M.t0 c).1) (a := 1) (by simp [hlen, (M.t0 c).2])
            exact (by simpa only [← h2] using hgs : _ = 1).trans (by simp [hz2])
          · rw [List.getElem_set_ne (Ne.symm h2) (by simp [hlen, z.2])]
            by_cases h1 : z.1 = c.1
            · have hz1 : z = c := Fin.ext h1
              have hgs := List.getElem_set_self (l := cycleMarkFold M C m)
                (i := c.1) (a := 1) (by simp [hlen, c.2])
              exact (by simpa only [← h1] using hgs : _ = 1).trans (by simp [hz1])
            · rw [List.getElem_set_ne (Ne.symm h1) (by simp [hlen, z.2]), ih (by wr_omega) z]
              have hne : ¬ (z = c ∨ z = M.t0 c ∨ z = M.t2 c ∨ z = M.t0 (M.t2 c)) := by
                rintro (rfl | rfl | rfl | rfl) <;> contradiction
              simp [hne]
  apply List.ext_getElem
  · rw [cycleMarkFold_length]; simp [cycleMarkArray]
  · intro z hz1 hz2
    have hz : z < M.F := by rw [cycleMarkFold_length] at hz1; exact hz1
    have h := hinv C.length le_rfl ⟨z, hz⟩
    rw [List.take_length] at h
    simp only [cycleMarkArray, List.getElem_map, List.getElem_finRange]
    exact h

public lemma keptFlagsPrefix_full (M : Map) (side : List ℕ) :
    keptFlagsPrefix M side M.F = keptFlagsBySide M side := by
  unfold keptFlagsPrefix keptFlagsBySide
  rw [List.take_of_length_le (by simp)]

public lemma keptFlagsPrefix_length_le (M : Map) (side : List ℕ) (k : ℕ) :
    (keptFlagsPrefix M side k).length ≤ k := by
  unfold keptFlagsPrefix
  exact le_trans (List.length_filter_le _ _) (by simp)

public lemma keptFlagsPrefix_succ (M : Map) (side : List ℕ) {k : ℕ} (hk : k < M.F) :
    let z : Fin M.F := ⟨k, hk⟩
    keptFlagsPrefix M side (k + 1) =
      if (side.getD k 0 == 1) || (side.getD (M.t2 z).1 0 == 1) then
        keptFlagsPrefix M side k ++ [z]
      else keptFlagsPrefix M side k := by
  intro z
  unfold keptFlagsPrefix
  have ht : (List.finRange M.F).take (k + 1) = (List.finRange M.F).take k ++ [z] := by
    rw [List.take_succ_eq_append_getElem (by simp [hk])]; simp [z]
  rw [ht, List.filter_append, List.filter_cons, List.filter_nil]
  split_ifs with h <;> simp

public lemma oldToNewPrefix_length (M : Map) (side : List ℕ) (k : ℕ) :
    (oldToNewPrefix M side k).length = M.F := by
  induction k with
  | zero => simp [oldToNewPrefix]
  | succ k ih => simp only [oldToNewPrefix]; split_ifs <;> simp [ih]

public lemma oldToNewTable_getD_eq (M : Map) (side : List ℕ) :
    ∀ z ∈ keptFlagsBySide M side,
      (oldToNewTable M side).getD z.1 0 = (keptFlagsBySide M side).idxOf z := by
  have hinv : ∀ k ≤ M.F, ∀ z : Fin M.F, z.1 < k → z ∈ keptFlagsPrefix M side k →
      (oldToNewPrefix M side k).getD z.1 0 = (keptFlagsPrefix M side k).idxOf z := by
    intro k
    induction k with
    | zero => intro _ z hz; wr_omega
    | succ m ih =>
      intro hm z hzk hmem
      have hml : m < M.F := by wr_omega
      let zm : Fin M.F := ⟨m, hml⟩
      have hlen := oldToNewPrefix_length M side m
      have hks := keptFlagsPrefix_succ M side hml
      dsimp only at hks
      simp only [oldToNewPrefix, dite_eq_left hml]
      by_cases hcond : ((side.getD m 0 == 1) || (side.getD (M.t2 zm).1 0 == 1)) = true
      · rw [ite_eq_left hcond] at hks ⊢
        by_cases hzm : z.1 = m
        · have hze : z = zm := Fin.ext hzm
          subst hze
          rw [List.getD_eq_getElem _ _ (by simp [hlen, hml]),
              List.getElem_set_self (by simp [hlen]; exact hml), hks]
          have hnot : zm ∉ keptFlagsPrefix M side m := by
            intro h
            have hmem_tk := List.mem_of_mem_filter h
            rcases List.mem_iff_getElem.mp hmem_tk with ⟨j, hj, hjz⟩
            have hjlt : j < m := by
              simp only [List.length_take, List.length_finRange, Nat.min_eq_left (by wr_omega : m ≤ M.F)] at hj; exact hj
            simp only [List.getElem_take, List.getElem_finRange, Fin.ext_iff, Fin.val_cast] at hjz
            dsimp only [zm] at hjz; wr_omega
          rw [List.idxOf_append_of_notMem hnot, List.idxOf_cons_self, Nat.add_zero]
        · rw [List.getD_eq_getElem _ _ (by simp [hlen, z.2]),
              List.getElem_set_ne (Ne.symm hzm) (by simp [hlen, z.2]),
              ← List.getD_eq_getElem _ _ (by rw [hlen]; exact z.2)]
          rw [hks] at hmem ⊢
          have hmem' : z ∈ keptFlagsPrefix M side m := by
            rcases List.mem_append.mp hmem with h | h
            · exact h
            · simp only [List.mem_singleton] at h; exact (hzm (congrArg Fin.val h)).elim
          rw [List.idxOf_append_of_mem hmem', ih (by wr_omega) z (by wr_omega) hmem']
      · rw [ite_eq_right hcond] at hks ⊢
        rw [hks] at hmem ⊢
        have hzm : z.1 ≠ m := by
          intro heq
          have hmem_tk := List.mem_of_mem_filter hmem
          rcases List.mem_iff_getElem.mp hmem_tk with ⟨j, hj, hjz⟩
          have hjlt : j < m := by
            simp only [List.length_take, List.length_finRange, Nat.min_eq_left (by wr_omega : m ≤ M.F)] at hj; exact hj
          simp only [List.getElem_take, List.getElem_finRange, Fin.ext_iff, Fin.val_cast] at hjz
          wr_omega
        exact ih (by wr_omega) z (by wr_omega) hmem
  intro z hz
  rw [← keptFlagsPrefix_full] at hz ⊢
  exact hinv M.F le_rfl z z.2 hz

public lemma peelRewireLoop_eq_of_agree {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.toMap.IsCycle C) (f_side : Fin M.F) (side : List ℕ)
    (hside : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide C f_side z)
    (t1Init2 : List ℕ)
    (hlen : t1Init2.length = (keptFlagsBySide M.toMap side).length)
    (hagree : ∀ x : Fin (keptFlagsBySide M.toMap side).length,
      M.t1 ((keptFlagsBySide M.toMap side)[x]) ∈ keptFlagsBySide M.toMap side →
      t1Init2[x.1]'(hlen.symm ▸ x.2) = (keptFlagsBySide M.toMap side).idxOf (M.t1 ((keptFlagsBySide M.toMap side)[x]))) :
    let C' := M.toMap.alignCycleToSide C f_side
    let kept := keptFlagsBySide M.toMap side
    peelRewireLoop M.toMap C' kept t1Init2 C'.length =
      mapT1Table (concretePeelMap M C' kept).toMap := by
  intro C' kept
  let t1Init : List ℕ := kept.map fun z => kept.idxOf (M.t1 z)
  have hmain := peelRewireLoop_eq_mapT1Table hM hχ hC f_side side hside
  rw [← hmain]
  have hC'_cyc := M.toMap.alignCycleToSide_isCycle hM.1 hC f_side
  have hC'_side := M.toMap.alignCycleToSide_on_side hM.1 hχ hC f_side
  have hC'_sfs := M.toMap.alignCycleToSide_sameFaceSide_iff C f_side
  have hL : 0 < C'.length := hC'_cyc.1
  obtain ⟨hkept_nd, hkept_mem0⟩ := keptFlagsBySide_spec C f_side side hside
  have hkept_mem : ∀ z : Fin M.F, z ∈ kept ↔
      M.toMap.SameFaceSide C' f_side z ∨ M.toMap.SameFaceSide C' f_side (M.t2 z) := fun z =>
    (hkept_mem0 z).trans (or_congr (hC'_sfs _ _).symm (hC'_sfs _ _).symm)
  have hstep_agree : ∀ k ≤ C'.length, ∀ x : Fin kept.length,
      (M.t1 kept[x] ∈ kept ∨ ∃ i : Fin C'.length, i.1 < k ∧
        (kept[x] = M.t0 (M.t2 C'[i]) ∨ kept[x] = M.t2 (C'[(i.1 + 1) % C'.length]'(Nat.mod_lt _ hL)))) →
      (peelRewireLoop M.toMap C' kept t1Init2 k)[x.1]'(by rw [peelRewireLoop_length, hlen]; exact x.2) =
      (peelRewireLoop M.toMap C' kept t1Init k)[x.1]'(by rw [peelRewireLoop_length]; simp [t1Init, x.2]) := by
    intro k
    induction k with
    | zero =>
      intro _ x hx
      rcases hx with hm | ⟨_, hi, _⟩
      · simpa [peelRewireLoop, t1Init] using hagree x hm
      · wr_omega
    | succ m ih =>
      intro hm x hx
      have hml : m < C'.length := by wr_omega
      let a := M.t0 (M.t2 (C'[m]'hml))
      let b := M.t2 (C'[(m + 1) % C'.length]'(Nat.mod_lt _ hL))
      have ha_mem : a ∈ kept := (hkept_mem _).mpr (Or.inr (by
        rw [← hM.1.t0_t2, hM.1.t2_t2]
        exact .trans _ _ _ (hC'_side _ (List.getElem_mem hml)) (.rel _ _ (Or.inl (Or.inl rfl)))))
      have hb_mem : b ∈ kept := (hkept_mem _).mpr (Or.inr (by
        rw [hM.1.t2_t2]; exact hC'_side _ (List.getElem_mem (Nat.mod_lt _ hL))))
      have hxa_lt : kept.idxOf a < kept.length := List.idxOf_lt_length_of_mem ha_mem
      have hxb_lt : kept.idxOf b < kept.length := List.idxOf_lt_length_of_mem hb_mem
      have hlen2 : (peelRewireLoop M.toMap C' kept t1Init2 m).length = kept.length := by
        rw [peelRewireLoop_length, hlen]
      have hlen1 : (peelRewireLoop M.toMap C' kept t1Init m).length = kept.length := by
        rw [peelRewireLoop_length]; simp [t1Init]
      have hs2 : peelRewireLoop M.toMap C' kept t1Init2 (m + 1) =
          ((peelRewireLoop M.toMap C' kept t1Init2 m).set (kept.idxOf a) (kept.idxOf b)).set (kept.idxOf b) (kept.idxOf a) := by
        conv_lhs => unfold peelRewireLoop; unfold peelRewireStep
        rw [dite_eq_left hL, dite_eq_left hml]
      have hs1 : peelRewireLoop M.toMap C' kept t1Init (m + 1) =
          ((peelRewireLoop M.toMap C' kept t1Init m).set (kept.idxOf a) (kept.idxOf b)).set (kept.idxOf b) (kept.idxOf a) := by
        conv_lhs => unfold peelRewireLoop; unfold peelRewireStep
        rw [dite_eq_left hL, dite_eq_left hml]
      simp only [hs2, hs1]
      by_cases hxb : x.1 = kept.idxOf b
      · have g2 := List.getElem_set_self (l := (peelRewireLoop M.toMap C' kept t1Init2 m).set (kept.idxOf a) (kept.idxOf b))
          (i := kept.idxOf b) (a := kept.idxOf a) (by simp [hlen2, hxb_lt])
        have g1 := List.getElem_set_self (l := (peelRewireLoop M.toMap C' kept t1Init m).set (kept.idxOf a) (kept.idxOf b))
          (i := kept.idxOf b) (a := kept.idxOf a) (by simp [hlen1, hxb_lt])
        exact (by simpa only [← hxb] using g2 : _ = kept.idxOf a).trans
          (by simpa only [← hxb] using g1 : _ = kept.idxOf a).symm
      · rw [List.getElem_set_ne (Ne.symm hxb), List.getElem_set_ne (Ne.symm hxb)]
        by_cases hxa : x.1 = kept.idxOf a
        · have g2 := List.getElem_set_self (l := peelRewireLoop M.toMap C' kept t1Init2 m)
            (i := kept.idxOf a) (a := kept.idxOf b) (by simp [hlen2, hxa_lt])
          have g1 := List.getElem_set_self (l := peelRewireLoop M.toMap C' kept t1Init m)
            (i := kept.idxOf a) (a := kept.idxOf b) (by simp [hlen1, hxa_lt])
          exact (by simpa only [← hxa] using g2 : _ = kept.idxOf b).trans
            (by simpa only [← hxa] using g1 : _ = kept.idxOf b).symm
        · rw [List.getElem_set_ne (Ne.symm hxa), List.getElem_set_ne (Ne.symm hxa)]
          apply ih (by wr_omega) x
          rcases hx with h1 | ⟨i, hi, hdisj⟩
          · exact Or.inl h1
          · by_cases him : i.1 = m
            · have hie : i = ⟨m, hml⟩ := Fin.ext him; subst hie
              rcases hdisj with h | h
              · have hx_eq : x.1 = kept.idxOf a := by
                  have hnd := List.Nodup.idxOf_getElem hkept_nd x.1 x.2
                  simp only [Fin.getElem_fin] at h
                  have ha : a = kept[x.1]'x.2 := h.symm
                  rw [ha, hnd]
                exact (hxa hx_eq).elim
              · have hx_eq : x.1 = kept.idxOf b := by
                  have hnd := List.Nodup.idxOf_getElem hkept_nd x.1 x.2
                  simp only [Fin.getElem_fin] at h
                  have hb : b = kept[x.1]'x.2 := h.symm
                  rw [hb, hnd]
                exact (hxb hx_eq).elim
            · exact Or.inr ⟨i, by wr_omega, hdisj⟩
  apply List.ext_getElem
  · rw [peelRewireLoop_length, peelRewireLoop_length, hlen]; simp [t1Init]
  · intro x hx1 hx2
    have hx : x < kept.length := by rw [peelRewireLoop_length, hlen] at hx1; exact hx1
    apply hstep_agree C'.length le_rfl ⟨x, hx⟩
    by_cases hbdry : ∃ i : Fin C'.length,
        kept[x]'hx = M.t0 (M.t2 C'[i]) ∨ kept[x]'hx = M.t2 (C'[(i.1 + 1) % C'.length]'(Nat.mod_lt _ hL))
    · obtain ⟨i, hi⟩ := hbdry; exact Or.inr ⟨i, i.2, hi⟩
    · left
      have hs : M.toMap.SameFaceSide C' f_side (kept[x]'hx) := by
        rcases (hkept_mem _).mp (List.getElem_mem hx) with h | h
        · exact h
        · by_contra hns
          have hon : M.toMap.OnCycle C' (kept[x]'hx) := by
            by_contra hno
            have hno2 : ¬ M.toMap.OnCycle C' (M.t2 (kept[x]'hx)) := fun ⟨c, hc, hse⟩ =>
              hno ⟨c, hc, hse.trans (M.sameEdge_t2 _).symm⟩
            exact hns (.trans _ _ _ h (.rel _ _ (Or.inr ⟨(hM.1.t2_t2 _).symm, hno2⟩)))
          obtain ⟨c, hc, hse⟩ := hon
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
          rcases (M.sameEdge_iff hM.1).mp hse with he | he | he | he
          · exact hns (he ▸ hC'_side _ (List.getElem_mem hj))
          · exact hns (.trans _ _ _ (hC'_side _ (List.getElem_mem hj)) (he ▸ .rel _ _ (Or.inl (Or.inl rfl))))
          · let jp : Fin C'.length := ⟨(j + C'.length - 1) % C'.length, Nat.mod_lt _ hL⟩
            have hj_nxt : (jp.1 + 1) % C'.length = j := by
              dsimp only [jp]; rw [Nat.mod_add_mod, show j + C'.length - 1 + 1 = j + C'.length by wr_omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hj]
            exact hbdry ⟨jp, Or.inr (by rw [he]; congr 2; exact hj_nxt.symm)⟩
          · exact hbdry ⟨⟨j, hj⟩, Or.inl he⟩
      exact (hkept_mem _).mpr (Or.inl (.trans _ _ _ hs (.rel _ _ (Or.inl (Or.inr rfl)))))

public lemma peelTablePref_t0_t2_eq {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.toMap.IsCycle C) (f_side : Fin M.F) (side : List ℕ)
    (hside : ∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide C f_side z) :
    let C' := M.toMap.alignCycleToSide C f_side
    let kept := keptFlagsBySide M.toMap side
    let otn := oldToNewTable M.toMap side
    peelTablePref M.toMap kept otn M.t0 kept.length = mapT0Table (concretePeelMap M C' kept).toMap ∧
    peelTablePref M.toMap kept otn M.t2 kept.length = mapT2Table (concretePeelMap M C' kept).toMap ∧
    peelLabPref M kept kept.length = nodeMapLabTable (concretePeelMap M C' kept) := by
  intro C' kept otn
  have hC'_sfs := M.toMap.alignCycleToSide_sameFaceSide_iff C f_side
  obtain ⟨_, hkept_mem0⟩ := keptFlagsBySide_spec C f_side side hside
  have hkept_mem : ∀ z : Fin M.F, z ∈ kept ↔
      M.toMap.SameFaceSide C' f_side z ∨ M.toMap.SameFaceSide C' f_side (M.t2 z) := fun z =>
    (hkept_mem0 z).trans (or_congr (hC'_sfs _ _).symm (hC'_sfs _ _).symm)
  have ht0_mem : ∀ z ∈ kept, M.t0 z ∈ kept := fun z hz => by
    rcases (hkept_mem z).mp hz with h | h
    · exact (hkept_mem _).mpr (Or.inl (.trans _ _ _ h (.rel _ _ (Or.inl (Or.inl rfl)))))
    · exact (hkept_mem _).mpr (Or.inr (by
        rw [← hM.1.t0_t2]; exact .trans _ _ _ h (.rel _ _ (Or.inl (Or.inl rfl)))))
  have ht2_mem : ∀ z ∈ kept, M.t2 z ∈ kept := fun z hz => by
    rcases (hkept_mem z).mp hz with h | h
    · exact (hkept_mem _).mpr (Or.inr (by rw [hM.1.t2_t2]; exact h))
    · exact (hkept_mem _).mpr (Or.inl h)
  refine ⟨?_, ?_, ?_⟩
  · apply List.ext_getElem
    · simp [peelTablePref, mapT0Table, concretePeelMap]
    · intro x h1 h2
      have hx : x < kept.length := by simpa [peelTablePref] using h1
      have hm := ht0_mem (kept[x]'hx) (List.getElem_mem hx)
      have hlt : kept.idxOf (M.t0 (kept[x]'hx)) < kept.length := List.idxOf_lt_length_of_mem hm
      simp only [peelTablePref, List.take_length, List.getElem_map, mapT0Table, List.getElem_finRange,
        concretePeelMap, Fin.getElem_fin, Fin.val_cast, dite_eq_left hlt]
      exact oldToNewTable_getD_eq M.toMap side _ hm
  · apply List.ext_getElem
    · simp [peelTablePref, mapT2Table, concretePeelMap]
    · intro x h1 h2
      have hx : x < kept.length := by simpa [peelTablePref] using h1
      have hm := ht2_mem (kept[x]'hx) (List.getElem_mem hx)
      have hlt : kept.idxOf (M.t2 (kept[x]'hx)) < kept.length := List.idxOf_lt_length_of_mem hm
      simp only [peelTablePref, List.take_length, List.getElem_map, mapT2Table, List.getElem_finRange,
        concretePeelMap, Fin.getElem_fin, Fin.val_cast, dite_eq_left hlt]
      exact oldToNewTable_getD_eq M.toMap side _ hm
  · apply List.ext_getElem
    · simp [peelLabPref, nodeMapLabTable, concretePeelMap]
    · intro x h1 h2
      have hx : x < kept.length := by simpa [peelLabPref] using h1
      simp [peelLabPref, nodeMapLabTable, concretePeelMap]

/-! ## 2. `markCycleFlags`: Build `cycleMarkArray M C` in `O(|C| + 1)` -/

@[expose] public section

wram_def markCycleFlags (t0Ptr, t2Ptr, cycPtr, len, onCPtr) {
  for i in 0 .. len {
    c := mem[cycPtr + i]
    c0 := mem[t0Ptr + c]
    c2 := mem[t2Ptr + c]
    c02 := mem[t0Ptr + c2]
    mem[onCPtr + c] := 1
    mem[onCPtr + c0] := 1
    mem[onCPtr + c2] := 1
    mem[onCPtr + c02] := 1
  }
  return 0
}

def markCycleFlagsSpec (w : ℕ) : Spec (Σ M : Map, List (Fin M.F)) where
  pre := fun ⟨M, C⟩ args =>
    ⨆ (pT0 : ℕ) (pT2 : ℕ) (pCyc : ℕ) (pOnC : ℕ),
      ⌜args = [pT0, pT2, pCyc, C.length, pOnC] ∧
        pT0 + M.F < 2 ^ w ∧ pT2 + M.F < 2 ^ w ∧
        pCyc + C.length < 2 ^ w ∧ pOnC + M.F < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table M) * Assn.list pT2 (mapT2Table M) *
      Assn.list pCyc (C.map Fin.val) * Assn.free pOnC M.F
  post := fun ⟨M, C⟩ args ret =>
    ⨆ (pT0 : ℕ) (pT2 : ℕ) (pCyc : ℕ) (pOnC : ℕ),
      ⌜args = [pT0, pT2, pCyc, C.length, pOnC] ∧ ret = 0⌝ *
      Assn.list pT0 (mapT0Table M) * Assn.list pT2 (mapT2Table M) *
      Assn.list pCyc (C.map Fin.val) * Assn.list pOnC (cycleMarkArray M C)

def markCycleFlagsCost (len : ℕ) : ℕ := 95 * len + 30

end

public theorem markCycleFlags_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some markCycleFlags) :
    Meets w p f ((markCycleFlagsSpec w).withCost fun x _ => markCycleFlagsCost x.2.length) := by
  sep_enter ⟨M, C⟩ with hpT0 hpT2 hpCyc hpOnC
  dsimp only [markCycleFlagsCost]
  have hinit : Assn.free pOnC M.F = Assn.list pOnC (cycleMarkFold M C 0) := rfl
  sep_apply hinit
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pT0, pT2, pCyc, C.length, pOnC, i, st.1, st.2.1, st.2.2.1, st.2.2.2],
     i ≤ C.length,
     80 * (C.length - i) + 12,
     [Assn.list pT0 (mapT0Table M), Assn.list pT2 (mapT2Table M),
      Assn.list pCyc (C.map Fin.val), Assn.list pOnC (cycleMarkFold M C i)]⟩) with st
  · have hi : i < C.length := by wr_omega
    let c := C[i]'hi
    have hc_lt : c.1 < M.F := c.2
    have hc0_lt : (M.t0 c).1 < M.F := (M.t0 c).2
    have hc2_lt : (M.t2 c).1 < M.F := (M.t2 c).2
    have hc02_lt : (M.t0 (M.t2 c)).1 < M.F := (M.t0 (M.t2 c)).2
    have hT0_l : (mapT0Table M).length = M.F := mapT0Table_length M
    have hT2_l : (mapT2Table M).length = M.F := mapT2Table_length M
    have honC_l : (cycleMarkFold M C i).length = M.F := cycleMarkFold_length M C i
    have hC_g : (C.map Fin.val)[i]'(by simp [hi]) = c.1 := by simp [c]
    have hT0_c : (mapT0Table M)[c.1]'(by rw [hT0_l]; exact hc_lt) = (M.t0 c).1 := by simp [mapT0Table]
    have hT2_c : (mapT2Table M)[c.1]'(by rw [hT2_l]; exact hc_lt) = (M.t2 c).1 := by simp [mapT2Table]
    have hT0_c2 : (mapT0Table M)[(M.t2 c).1]'(by rw [hT0_l]; exact hc2_lt) = (M.t0 (M.t2 c)).1 := by
      simp [mapT0Table]
    have hfold : ((((cycleMarkFold M C i).set c.1 1).set (M.t0 c).1 1).set (M.t2 c).1 1).set (M.t0 (M.t2 c)).1 1 =
        cycleMarkFold M C (i + 1) := by simp only [cycleMarkFold, dite_eq_left hi, c]
    sep_step; (try subst c_1); rw [hC_g]
    sep_step; (try subst c0); rw [hT0_c]
    sep_step; (try subst c2); rw [hT2_c]
    sep_step; (try subst c02); rw [hT0_c2]
    sep_step; sep_step; sep_step; sep_step
  · rw [cycleMarkFold_eq_cycleMarkArray]
    sep_step

/-! ## 3. `alignCycleBySideAlgo`: Align `C` to `side = 1` in `O(|C| + 1)` -/

@[expose] public section

wram_def alignCycleBySideAlgo (t2Ptr, cycPtr, len, sidePtr, cycAPtr) {
  for i in 0 .. len {
    c := mem[cycPtr + i]
    s := mem[sidePtr + c]
    if s == 1 {
      mem[cycAPtr + i] := c
    } else {
      c2 := mem[t2Ptr + c]
      mem[cycAPtr + i] := c2
    }
  }
  return 0
}

def alignCycleBySideSpec (w : ℕ) : Spec (Σ M : Map, List (Fin M.F) × List ℕ) where
  pre := fun ⟨M, C, side⟩ args =>
    ⨆ (pT2 : ℕ) (pCyc : ℕ) (pSide : ℕ) (pCycA : ℕ),
      ⌜args = [pT2, pCyc, C.length, pSide, pCycA] ∧
        side.length = M.F ∧
        pT2 + M.F < 2 ^ w ∧ pCyc + C.length < 2 ^ w ∧
        pSide + M.F < 2 ^ w ∧ pCycA + C.length < 2 ^ w⌝ *
      Assn.list pT2 (mapT2Table M) * Assn.list pCyc (C.map Fin.val) *
      Assn.list pSide side * Assn.free pCycA C.length
  post := fun ⟨M, C, side⟩ args ret =>
    ⨆ (pT2 : ℕ) (pCyc : ℕ) (pSide : ℕ) (pCycA : ℕ),
      ⌜args = [pT2, pCyc, C.length, pSide, pCycA] ∧ ret = 0⌝ *
      Assn.list pT2 (mapT2Table M) * Assn.list pCyc (C.map Fin.val) *
      Assn.list pSide side * Assn.list pCycA ((alignCycleBySide M C side).map Fin.val)

def alignCycleBySideCost (len : ℕ) : ℕ := 65 * len + 30

end

public theorem alignCycleBySide_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some alignCycleBySideAlgo) :
    Meets w p f ((alignCycleBySideSpec w).withCost fun x _ => alignCycleBySideCost x.2.1.length) := by
  sep_enter ⟨M, C, side⟩ with hsideL hpT2 hpCyc hpSide hpCycA
  dsimp only [alignCycleBySideCost]
  let aligned := (alignCycleBySide M C side).map Fin.val
  have hAl_len : aligned.length = C.length := by simp [aligned, alignCycleBySide]
  let D := List.replicate C.length 0
  have hinit : Assn.free pCycA C.length = Assn.list pCycA (aligned.take 0 ++ D.drop 0) := by
    simp [Assn.free, D]
  sep_apply hinit
  sep_for (fun i (st : ℕ × ℕ × ℕ) =>
    ⟨[pT2, pCyc, C.length, pSide, pCycA, i, st.1, st.2.1, st.2.2],
     i ≤ C.length,
     50 * (C.length - i) + 12,
     [Assn.list pT2 (mapT2Table M), Assn.list pCyc (C.map Fin.val),
      Assn.list pSide side, Assn.list pCycA (aligned.take i ++ D.drop i)]⟩) with st
  · have hi : i < C.length := by wr_omega
    let c := C[i]'hi
    have hc_lt : c.1 < M.F := c.2
    have hT2_l : (mapT2Table M).length = M.F := mapT2Table_length M
    have hcur_l : (aligned.take i ++ D.drop i).length = C.length := by
      simp [hAl_len, D]; wr_omega
    have hC_g : (C.map Fin.val)[i]'(by simp [hi]) = c.1 := by simp [c]
    have hT2_c : (mapT2Table M)[c.1]'(by rw [hT2_l]; exact hc_lt) = (M.t2 c).1 := by simp [mapT2Table]
    have hside_g : side[c.1]'(by wr_omega) = side.getD c.1 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step; (try subst c_1); rw [hC_g]
    sep_step; (try subst s); rw [hside_g]
    sep_step -- if s == 1
    · have hal_i : aligned[i]'(by wr_omega) = c.1 := by
        simp only [aligned, alignCycleBySide, List.getElem_map, beq_iff_eq]
        rw [ite_eq_left hcond]
      have hset : (aligned.take i ++ D.drop i).set i c.1 = aligned.take (i + 1) ++ D.drop (i + 1) := by
        have h1 := list_set_pref_at_peel (D := D) (pref := aligned.take i) (i := i) (v := c.1)
          (by simp [hAl_len]; wr_omega) (by simp [D]; wr_omega)
        rw [h1, ← hal_i, List.take_succ_eq_append_getElem]
      sep_step
    · have hal_i : aligned[i]'(by wr_omega) = (M.t2 c).1 := by
        simp only [aligned, alignCycleBySide, List.getElem_map, beq_iff_eq]
        rw [ite_eq_right hcond]
      have hset : (aligned.take i ++ D.drop i).set i (M.t2 c).1 = aligned.take (i + 1) ++ D.drop (i + 1) := by
        have h1 := list_set_pref_at_peel (D := D) (pref := aligned.take i) (i := i) (v := (M.t2 c).1)
          (by simp [hAl_len]; wr_omega) (by simp [D]; wr_omega)
        rw [h1, ← hal_i, List.take_succ_eq_append_getElem]
      sep_step; (try subst c2); rw [hT2_c]
      sep_step
  · have hfin : aligned.take C.length ++ D.drop C.length = aligned := by simp [D, hAl_len]
    rw [hfin]; sep_step

/-! ## 4. `collectKeptFlags`: Collect `keptFlagsBySide` and Build `oldToNew` in `O(F + 1)` -/

@[expose] public section

wram_def collectKeptFlags (t2Ptr, F, sidePtr, keptPtr, oldToNewPtr) {
  cnt := 0
  for z in 0 .. F {
    s1 := mem[sidePtr + z]
    z2 := mem[t2Ptr + z]
    s2 := mem[sidePtr + z2]
    ok := s1 + s2
    if ok == 0 {
      tmp := 0
    } else {
      mem[keptPtr + cnt] := z
      mem[oldToNewPtr + z] := cnt
      cnt := cnt + 1
    }
  }
  return cnt
}

def collectKeptFlagsSpec (w : ℕ) : Spec (Map × List ℕ) where
  pre := fun (M, side) args =>
    ⨆ (pT2 : ℕ) (pSide : ℕ) (pKept : ℕ) (pOTN : ℕ),
      ⌜args = [pT2, M.F, pSide, pKept, pOTN] ∧
        side.length = M.F ∧
        (∀ z < M.F, side.getD z 0 = 0 ∨ side.getD z 0 = 1) ∧
        pT2 + M.F < 2 ^ w ∧ pSide + M.F < 2 ^ w ∧
        pKept + M.F < 2 ^ w ∧ pOTN + M.F < 2 ^ w⌝ *
      Assn.list pT2 (mapT2Table M) * Assn.list pSide side *
      Assn.free pKept M.F * Assn.free pOTN M.F
  post := fun (M, side) args ret =>
    let kept := keptFlagsBySide M side
    ⨆ (pT2 : ℕ) (pSide : ℕ) (pKept : ℕ) (pOTN : ℕ),
      ⌜args = [pT2, M.F, pSide, pKept, pOTN] ∧ ret = kept.length⌝ *
      Assn.list pT2 (mapT2Table M) * Assn.list pSide side *
      Assn.list pKept (kept.map Fin.val) * Assn.free (pKept + kept.length) (M.F - kept.length) *
      Assn.list pOTN (oldToNewTable M side)

def collectKeptFlagsCost (F : ℕ) : ℕ := 90 * F + 30

end

public theorem collectKeptFlags_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some collectKeptFlags) :
    Meets w p f ((collectKeptFlagsSpec w).withCost fun x _ => collectKeptFlagsCost x.1.F) := by
  sep_enter ⟨M, side⟩ with hsideL hbin hpT2 hpSide hpKept hpOTN
  dsimp only [collectKeptFlagsCost]
  let D := List.replicate M.F 0
  have hDlen : D.length = M.F := List.length_replicate
  have hinitK : Assn.free pKept M.F =
      Assn.list pKept ((keptFlagsPrefix M side 0).map Fin.val ++ D.drop (keptFlagsPrefix M side 0).length) := by
    simp [Assn.free, keptFlagsPrefix, D]
  have hinitO : Assn.free pOTN M.F = Assn.list pOTN (oldToNewPrefix M side 0) := rfl
  sep_apply hinitK; sep_apply hinitO
  sep_step -- cnt := 0
  sep_for (fun z (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pT2, M.F, pSide, pKept, pOTN, (keptFlagsPrefix M side z).length, z,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
     z ≤ M.F,
     75 * (M.F - z) + 12,
     [Assn.list pT2 (mapT2Table M), Assn.list pSide side,
      Assn.list pKept ((keptFlagsPrefix M side z).map Fin.val ++ D.drop (keptFlagsPrefix M side z).length),
      Assn.list pOTN (oldToNewPrefix M side z)]⟩) with st
  · have hz : z < M.F := by wr_omega
    let zf : Fin M.F := ⟨z, hz⟩
    have hz2_lt : (M.t2 zf).1 < M.F := (M.t2 zf).2
    have hT2_l : (mapT2Table M).length = M.F := mapT2Table_length M
    have hkle : (keptFlagsPrefix M side z).length ≤ z := keptFlagsPrefix_length_le M side z
    have hcurK_l : ((keptFlagsPrefix M side z).map Fin.val ++ D.drop (keptFlagsPrefix M side z).length).length =
        M.F := by simp [hDlen]; wr_omega
    have hcurO_l : (oldToNewPrefix M side z).length = M.F := oldToNewPrefix_length M side z
    have hs1_g : side[z]'(by wr_omega) = side.getD z 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hT2_z : (mapT2Table M)[z]'(by rw [hT2_l]; exact hz) = (M.t2 zf).1 := by simp [mapT2Table, zf]
    have hs2_g : side[(M.t2 zf).1]'(by wr_omega) = side.getD (M.t2 zf).1 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hb1 := hbin z hz
    have hb2 := hbin (M.t2 zf).1 hz2_lt
    sep_step; rw [hs1_g]
    sep_step; (try subst z2); rw [hT2_z]
    sep_step; (try subst s2); rw [hs2_g]
    sep_step; try subst ok
    sep_step -- if ok == 0
    · have hfls : ((side.getD z 0 == 1) || (side.getD (M.t2 ⟨z, hz⟩).1 0 == 1)) = false := by
        rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> simp_all [zf]
      have hk1 : keptFlagsPrefix M side (z + 1) = keptFlagsPrefix M side z := by
        have := keptFlagsPrefix_succ M side hz; dsimp only at this
        rw [this, hfls]; rfl
      have ho1 : oldToNewPrefix M side (z + 1) = oldToNewPrefix M side z := by
        simp only [oldToNewPrefix, dite_eq_left hz, hfls]; rfl
      rw [hk1, ho1]; sep_step
    · have htru : ((side.getD z 0 == 1) || (side.getD (M.t2 ⟨z, hz⟩).1 0 == 1)) = true := by
        rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> simp_all [zf]
      have hk1 : keptFlagsPrefix M side (z + 1) = keptFlagsPrefix M side z ++ [zf] := by
        have := keptFlagsPrefix_succ M side hz; dsimp only at this
        rw [this, htru]; rfl
      have ho1 : oldToNewPrefix M side (z + 1) =
          (oldToNewPrefix M side z).set z (keptFlagsPrefix M side z).length := by
        simp only [oldToNewPrefix, dite_eq_left hz, htru]; rfl
      have hsetK : ((keptFlagsPrefix M side z).map Fin.val ++ D.drop (keptFlagsPrefix M side z).length).set
          (keptFlagsPrefix M side z).length z =
          (keptFlagsPrefix M side (z + 1)).map Fin.val ++ D.drop (keptFlagsPrefix M side (z + 1)).length := by
        have h1 := list_set_pref_at_peel (D := D) (pref := (keptFlagsPrefix M side z).map Fin.val)
          (i := (keptFlagsPrefix M side z).length) (v := z) (by simp) (by rw [hDlen]; wr_omega)
        rw [h1, hk1]; simp [zf]
      have hlen1 : (keptFlagsPrefix M side (z + 1)).length = (keptFlagsPrefix M side z).length + 1 := by
        rw [hk1]; simp
      sep_step; rw [hsetK]
      sep_step; rw [← ho1]
      sep_step
  · have hkf := keptFlagsPrefix_full M side
    have hkle : (keptFlagsBySide M side).length ≤ M.F := by rw [← hkf]; exact keptFlagsPrefix_length_le M side M.F
    have hsp : Assn.list pKept ((keptFlagsPrefix M side M.F).map Fin.val ++
        D.drop (keptFlagsPrefix M side M.F).length) =
        Assn.list pKept ((keptFlagsBySide M side).map Fin.val) *
        Assn.free (pKept + (keptFlagsBySide M side).length) (M.F - (keptFlagsBySide M side).length) := by
      rw [hkf, Assn.list_append, List.length_map, List.drop_replicate]; rfl
    sep_apply hsp
    rw [hkf]
    sep_step

end MinorDecomp.Wall

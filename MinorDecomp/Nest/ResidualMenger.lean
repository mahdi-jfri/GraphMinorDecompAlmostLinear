module

public import MinorDecomp.Nest.PathOps
public import MinorDecomp.Bridge.Menger
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Residual-digraph Menger augmentation and 1-step hook switch

This file proves the vertex-splitting residual-digraph form of Menger's theorem
(`exists_residual_augmenting_path`) together with the 1-step hook-switch lemma
(`resPath_first_hit_switch`) used in Claim 1 of `[KTW, Lemma 4.5]` (`KTW45.lean`).
-/

namespace MinorDecomp

/-! ## 4. Residual-digraph Menger augmentation and 1-step hook switch -/

@[expose] public section

/-- Whether vertex `v` belongs to the linkage `J : Fin m → Path`. -/
def InLinkage {m : ℕ} (J : Fin m → Path) (v : ℕ) : Prop :=
  ∃ i : Fin m, v ∈ (J i).verts

/-- Whether `(u, v)` is a consecutive forward step along some path `J i`. -/
def IsLinkageStep {m : ℕ} (J : Fin m → Path) (u v : ℕ) : Prop :=
  ∃ (i : Fin m) (t : ℕ) (ht : t + 1 < (J i).verts.length),
    (J i).verts[t]'(by omega) = u ∧ (J i).verts[t + 1]'ht = v

/-- Directed arc in the vertex-splitting residual digraph `D_J` for a linkage `J` in `H`:
* `(v, false) → (v, true)` for `v ∉ V(J)` (free vertex internal arc);
* `(v, true) → (v, false)` for `v ∈ V(J)` (saturated vertex backward internal arc);
* `(u, true) → (v, false)` for `H.adj.Adj u v` with `¬ IsLinkageStep J u v` (forward non-`J` edge);
* `(v, false) → (u, true)` for `IsLinkageStep J u v` (backward `J` edge). -/
def ResArc (H : Graph) {m : ℕ} (J : Fin m → Path) (a b : ℕ × Bool) : Prop :=
  (a.2 = false ∧ b.2 = true ∧ a.1 = b.1 ∧ ¬ InLinkage J a.1) ∨
  (a.2 = true ∧ b.2 = false ∧ a.1 = b.1 ∧ InLinkage J a.1) ∨
  (a.2 = true ∧ b.2 = false ∧ H.adj.Adj a.1 b.1 ∧ ¬ IsLinkageStep J a.1 b.1) ∨
  (a.2 = false ∧ b.2 = true ∧ IsLinkageStep J b.1 a.1)

/-- A simple directed augmenting path in `ResArc H J` from `X \ V(J)` to `Y \ V(J)`. -/
def IsResPath (H : Graph) {m : ℕ} (J : Fin m → Path) (X Y : Finset ℕ) (π : List (ℕ × Bool)) : Prop :=
  ∃ hne : 0 < π.length,
    π.Nodup ∧
    (π[0]'hne).2 = false ∧ (π[0]'hne).1 ∈ X ∧ ¬ InLinkage J (π[0]'hne).1 ∧
    (π[π.length - 1]'(by omega)).2 = true ∧ (π[π.length - 1]'(by omega)).1 ∈ Y ∧
      ¬ InLinkage J (π[π.length - 1]'(by omega)).1 ∧
    ∀ t (ht : t + 1 < π.length), ResArc H J (π[t]'(by omega)) (π[t + 1]'ht)

/-- Count of vertices of `π` whose underlying graph vertex lies in `V(J)`. -/
noncomputable def resHitCount {m : ℕ} (J : Fin m → Path) (π : List (ℕ × Bool)) : ℕ := by
  classical
  exact (π.filter fun z => decide (InLinkage J z.1)).length

end

public section

/-- **Augmenting-path Menger theorem (`exists_residual_augmenting_path`)**:
If `J : Fin m → Path` is a linkage of `m` pairwise vertex-disjoint paths in a valid graph `H`, each
meeting `X` only at its first vertex and `Y` only at its last vertex, and every `(X, Y)`-separator
in `H` has size at least `m + 1`, then there exists a simple directed augmenting path `π` in
`ResArc H J` from `X \ V(J)` to `Y \ V(J)`. -/
theorem exists_residual_augmenting_path {H : Graph} (hH : H.IsValid) {X Y : Finset ℕ}
    (hX : X ⊆ Finset.range H.n) (hY : Y ⊆ Finset.range H.n)
    {m : ℕ} (J : Fin m → Path)
    (hJ_path : ∀ i : Fin m, (J i).IsPathIn H {v | v < H.n} {e | e < H.m})
    (hJ_disj : ∀ i j : Fin m, i ≠ j → ∀ v ∈ (J i).verts, v ∉ (J j).verts)
    (hJ_X : ∀ i : Fin m, (J i).first ∈ X ∧ ∀ v ∈ (J i).verts, v ∈ X → v = (J i).first)
    (hJ_Y : ∀ i : Fin m, (J i).last ∈ Y ∧ ∀ v ∈ (J i).verts, v ∈ Y → v = (J i).last)
    (hsep : ∀ S : Finset ℕ, H.IsSeparator X Y S → m + 1 ≤ S.card) :
    ∃ π : List (ℕ × Bool), IsResPath H J X Y π := by
  classical
  -- Reachability relation `R z` from `{(x, false) | x ∈ X \ V(J)}` via `ResArc H J`.
  let Reach : (ℕ × Bool) → Prop := fun z =>
    ∃ x ∈ X, ¬ InLinkage J x ∧ Relation.ReflTransGen (ResArc H J) (x, false) z
  -- First show some `(y, true)` with `y ∈ Y \ V(J)` is reachable; otherwise construct a separator of size `≤ m`!
  have hreach_Y : ∃ y ∈ Y, ¬ InLinkage J y ∧ Reach (y, true) := by
    by_contra hno; push Not at hno
    -- Along each path `J i`, reachability is backward-closed!
    have hback_step : ∀ (i : Fin m) (t : ℕ) (ht : t + 1 < (J i).verts.length),
        Reach ((J i).verts[t + 1]'ht, false) → Reach ((J i).verts[t]'(by omega), true) := by
      rintro i t ht ⟨x, hxX, hxJ, hr⟩
      exact ⟨x, hxX, hxJ, hr.tail (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, i, t, ht, rfl, rfl⟩)))⟩
    have hback_int : ∀ (i : Fin m) (t : ℕ) (ht : t < (J i).verts.length),
        Reach ((J i).verts[t]'ht, true) → Reach ((J i).verts[t]'ht, false) := by
      rintro i t ht ⟨x, hxX, hxJ, hr⟩
      exact ⟨x, hxX, hxJ, hr.tail (Or.inr (Or.inl ⟨rfl, rfl, rfl, i, List.getElem_mem ht⟩))⟩
    have hback_lt : ∀ (i : Fin m) (a b : ℕ) (hb : b < (J i).verts.length) (hab : a < b),
        Reach ((J i).verts[b]'hb, false) →
        Reach ((J i).verts[a]'(by omega), false) ∧ Reach ((J i).verts[a]'(by omega), true) := by
      intro i a b hb hab hr
      induction b with
      | zero => omega
      | succ b' ih =>
        have hr_t : Reach ((J i).verts[b']'(by omega), true) := hback_step i b' hb hr
        have hr_f : Reach ((J i).verts[b']'(by omega), false) := hback_int i b' (by omega) hr_t
        by_cases ha : a = b'
        · subst ha; exact ⟨hr_f, hr_t⟩
        · exact ih (by omega) (by omega) hr_f
    -- Pick one cut vertex `cutIdx i < (J i).verts.length` on each `J i`!
    let reachSet : Fin m → Finset ℕ := fun i =>
      (Finset.range (J i).verts.length).filter fun t =>
        ∃ ht : t < (J i).verts.length, Reach ((J i).verts[t]'ht, false)
    have hreach_ne : ∀ (i : Fin m), Reach ((J i).verts[0]'(List.length_pos_of_ne_nil (hJ_path i).1), false) →
        (reachSet i).Nonempty := fun i h =>
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (List.length_pos_of_ne_nil (hJ_path i).1),
        List.length_pos_of_ne_nil (hJ_path i).1, h⟩⟩
    let cutIdx : Fin m → ℕ := fun i =>
      if h0 : ¬ Reach ((J i).verts[0]'(List.length_pos_of_ne_nil (hJ_path i).1), false) then 0
      else if hL : Reach ((J i).verts[(J i).verts.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil (hJ_path i).1) Nat.one_pos), true) then
        (J i).verts.length - 1
      else
        (reachSet i).max' (hreach_ne i (not_not.mp h0))
    have hcut_lt : ∀ i : Fin m, cutIdx i < (J i).verts.length := fun i => by
      have hpos := List.length_pos_of_ne_nil (hJ_path i).1
      dsimp only [cutIdx]
      by_cases h0 : ¬ Reach ((J i).verts[0]'hpos, false)
      · rw [dite_eq_left h0]; exact hpos
      · rw [dite_eq_right h0]
        by_cases hL : Reach ((J i).verts[(J i).verts.length - 1]'(Nat.sub_lt hpos Nat.one_pos), true)
        · rw [dite_eq_left hL]; omega
        · rw [dite_eq_right hL]
          exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem (reachSet i) (hreach_ne i (not_not.mp h0)))).1
    let cutV : Fin m → ℕ := fun i => (J i).verts[cutIdx i]'(hcut_lt i)
    let S : Finset ℕ := Finset.univ.image cutV
    have hS_card : S.card ≤ m := by
      calc S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := Finset.card_fin m
    -- Key dichotomy along every `J i`: for `a < cutIdx i`, both `false` & `true` are reachable;
    -- for `a > cutIdx i`, neither `false` nor `true` is reachable!
    have hcut_lt_reach : ∀ (i : Fin m) (a : ℕ) (ha : a < (J i).verts.length), a < cutIdx i →
        Reach ((J i).verts[a]'ha, false) ∧ Reach ((J i).verts[a]'ha, true) := by
      intro i a ha halt
      have hpos := List.length_pos_of_ne_nil (hJ_path i).1
      dsimp only [cutIdx] at halt
      by_cases h0 : ¬ Reach ((J i).verts[0]'hpos, false)
      · rw [dite_eq_left h0] at halt; omega
      · rw [dite_eq_right h0] at halt
        by_cases hL : Reach ((J i).verts[(J i).verts.length - 1]'(Nat.sub_lt hpos Nat.one_pos), true)
        · rw [dite_eq_left hL] at halt
          exact hback_lt i a ((J i).verts.length - 1) (by omega) halt (hback_int i _ (by omega) hL)
        · rw [dite_eq_right hL] at halt
          have hmax := (Finset.mem_filter.mp (Finset.max'_mem (reachSet i) (hreach_ne i (not_not.mp h0)))).2
          rcases hmax with ⟨hmlt, hmr⟩
          exact hback_lt i a _ hmlt halt hmr
    have hcut_gt_not : ∀ (i : Fin m) (a : ℕ) (ha : a < (J i).verts.length), cutIdx i < a →
        ¬ Reach ((J i).verts[a]'ha, false) ∧ ¬ Reach ((J i).verts[a]'ha, true) := by
      intro i a ha hagt
      have hpos := List.length_pos_of_ne_nil (hJ_path i).1
      dsimp only [cutIdx] at hagt
      by_cases h0 : ¬ Reach ((J i).verts[0]'hpos, false)
      · rw [dite_eq_left h0] at hagt
        refine ⟨fun hr => h0 (hback_lt i 0 a ha hagt hr).1,
                fun hr => h0 (hback_lt i 0 a ha hagt (hback_int i a ha hr)).1⟩
      · rw [dite_eq_right h0] at hagt
        by_cases hL : Reach ((J i).verts[(J i).verts.length - 1]'(Nat.sub_lt hpos Nat.one_pos), true)
        · rw [dite_eq_left hL] at hagt; omega
        · rw [dite_eq_right hL] at hagt
          have hnf : ¬ Reach ((J i).verts[a]'ha, false) := fun hr => by
            have hmem : a ∈ reachSet i :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, ha, hr⟩
            have hle := Finset.le_max' (reachSet i) a hmem
            omega
          exact ⟨hnf, fun hr => hnf (hback_int i a ha hr)⟩
    -- Now prove `H.IsSeparator X Y S`!
    have hS_sep : H.IsSeparator X Y S := by
      rw [Graph.isSeparator_iff_walk]
      refine ⟨fun v hv => ?_, fun u hu v hv p => ?_⟩
      · rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        exact Finset.mem_range.mpr ((hJ_path i).2.2.2.1 _ (List.getElem_mem _))
      · by_contra havoid; push Not at havoid
        -- Prove `Reach (u, true)`!
        have hu_reach : Reach (u, true) := by
          by_cases huJ : InLinkage J u
          · rcases huJ with ⟨i, hui⟩
            have huf : u = (J i).first := (hJ_X i).2 u hui hu
            have hpos := List.length_pos_of_ne_nil (hJ_path i).1
            have hu0 : (J i).verts[0]'hpos = u := by
              rw [huf]; unfold Path.first
              rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]; rfl
            have hcut_pos : 0 < cutIdx i := by
              by_contra h0; have hc0 : cutIdx i = 0 := by omega
              apply havoid u p.start_mem_support
              refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
              dsimp only [cutV]; simp only [hc0, hu0]
            exact hu0 ▸ (hcut_lt_reach i 0 hpos hcut_pos).2
          · exact ⟨u, hu, huJ, Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl, rfl, huJ⟩)⟩
        -- Prove `¬ Reach (v, true)`!
        have hv_not : ¬ Reach (v, true) := by
          by_cases hvJ : InLinkage J v
          · rcases hvJ with ⟨i, hvi⟩
            have hvl : v = (J i).last := (hJ_Y i).2 v hvi hv
            have hpos := List.length_pos_of_ne_nil (hJ_path i).1
            have hvL : (J i).verts[(J i).verts.length - 1]'(by omega) = v := by
              rw [hvl]; unfold Path.last
              rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
            have hcut_lt_L : cutIdx i < (J i).verts.length - 1 := by
              by_contra hge
              have hcL : cutIdx i = (J i).verts.length - 1 := by have := hcut_lt i; omega
              apply havoid v p.end_mem_support
              refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
              dsimp only [cutV]; simp only [hcL, hvL]
            exact hvL ▸ (hcut_gt_not i _ (by omega) hcut_lt_L).2
          · exact hno v hv hvJ
        -- Walk along `p`: `Reach (w, true)` is preserved across every step avoiding `S`!
        have hstep : ∀ {a b : ℕ}, H.adj.Adj a b → a ∉ S → b ∉ S → Reach (a, true) → Reach (b, true) := by
          intro a b hab haS hbS hra
          by_cases hst : IsLinkageStep J a b
          · rcases hst with ⟨i, t, ht, rfl, rfl⟩
            have ha_ne : t ≠ cutIdx i := fun h => haS (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by dsimp only [cutV]; simp [h]⟩)
            have hb_ne : t + 1 ≠ cutIdx i := fun h => hbS (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by dsimp only [cutV]; simp [h]⟩)
            have ht_lt : t < cutIdx i := by
              by_contra hge; exact (hcut_gt_not i t (by omega) (by omega)).2 hra
            exact (hcut_lt_reach i (t + 1) ht (by omega)).2
          · have hbf : Reach (b, false) := by
              rcases hra with ⟨x, hxX, hxJ, hr⟩
              exact ⟨x, hxX, hxJ, hr.tail (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hab, hst⟩)))⟩
            by_cases hbJ : InLinkage J b
            · rcases hbJ with ⟨i, hbi⟩
              rcases List.mem_iff_getElem.mp hbi with ⟨t, ht, rfl⟩
              have hb_ne : t ≠ cutIdx i := fun h => hbS (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by dsimp only [cutV]; simp [h]⟩)
              have ht_lt : t < cutIdx i := by
                by_contra hge; exact (hcut_gt_not i t ht (by omega)).1 hbf
              exact (hcut_lt_reach i t ht ht_lt).2
            · rcases hbf with ⟨x, hxX, hxJ, hr⟩
              exact ⟨x, hxX, hxJ, hr.tail (Or.inl ⟨rfl, rfl, rfl, hbJ⟩)⟩
        have hwalk : ∀ {a b : ℕ} (w : H.adj.Walk a b), (∀ z ∈ w.support, z ∉ S) →
            Reach (a, true) → Reach (b, true) := by
          intro a b w
          induction w with
          | nil => intro _ hr; exact hr
          | @cons a b c hab rest ih =>
            intro hav hra
            exact ih (fun z hz => hav z (List.mem_cons_of_mem _ hz))
              (hstep hab (hav a (List.mem_cons_self ..)) (hav b (List.mem_cons_of_mem _ rest.start_mem_support)) hra)
        exact hv_not (hwalk p havoid hu_reach)
    have := hsep S hS_sep; omega
  -- Convert `Relation.ReflTransGen (ResArc H J) (x, false) (y, true)` into a simple (`Nodup`) list!
  rcases hreach_Y with ⟨y, hyY, hyJ, x, hxX, hxJ, hrt⟩
  have htoList : ∀ {a b : ℕ × Bool}, Relation.ReflTransGen (ResArc H J) a b →
      ∃ L : List (ℕ × Bool), ∃ hpos : 0 < L.length,
        L[0]'hpos = a ∧ L[L.length - 1]'(by omega) = b ∧
        ∀ t (ht : t + 1 < L.length), ResArc H J (L[t]'(by omega)) (L[t + 1]'ht) := by
    intro a b hr
    induction hr with
    | refl => exact ⟨[a], by simp, rfl, rfl, fun t ht => by simp at ht⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨L, hpos, h0, hlast, hsteps⟩
      refine ⟨L ++ [c], by simp, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left hpos]; exact h0
      · simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
        rw [List.getElem_append_right (le_refl _)]; simp
      · intro t ht; simp only [List.length_append, List.length_singleton] at ht
        by_cases hlt : t + 1 < L.length
        · rw [List.getElem_append_left (by omega : t < L.length), List.getElem_append_left hlt]
          exact hsteps t hlt
        · have ht_eq : t = L.length - 1 := by omega
          rw [List.getElem_append_left (by omega : t < L.length),
              List.getElem_append_right (by omega : L.length ≤ t + 1)]
          have h1 : L[t]'(by omega) = b := by simpa [ht_eq] using hlast
          have h2 : ([c])[t + 1 - L.length]'(by simp; omega) = c := by
            have : t + 1 - L.length = 0 := by omega
            simp [this]
          rw [h1, h2]; exact hbc
  -- Minimize length over all valid lists from `(x, false)` to `(y, true)` to get `Nodup`!
  let P_list : List (ℕ × Bool) → Prop := fun L =>
    ∃ hpos : 0 < L.length, L[0]'hpos = (x, false) ∧ L[L.length - 1]'(by omega) = (y, true) ∧
      ∀ t (ht : t + 1 < L.length), ResArc H J (L[t]'(by omega)) (L[t + 1]'ht)
  have hex_len : ∃ n, ∃ L, L.length = n ∧ P_list L := by
    rcases htoList hrt with ⟨L, hL⟩; exact ⟨L.length, L, rfl, hL⟩
  let n_min := Nat.find hex_len
  rcases Nat.find_spec hex_len with ⟨π, hπ_len, hpos, h0, hlast, hsteps⟩
  have hnd : π.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    by_contra hne
    have hneq : i ≠ j := fun h => hne (Fin.ext h)
    suffices hshort : ∀ (a b : ℕ) (ha : a < π.length) (hb : b < π.length),
        a < b → π[a]'ha = π[b]'hb → False by
      rcases lt_or_gt_of_ne hneq with hlt | hgt
      · exact hshort i j hi hj hlt heq
      · exact hshort j i hj hi hgt heq.symm
    intro a b ha hb hab hab_eq
    let π' := π.take a ++ π.drop b
    have hlen' : π'.length = a + (π.length - b) := by
      simp [π', List.length_take, List.length_drop]; omega
    have hlt_min : π'.length < n_min := by omega
    have hpos' : 0 < π'.length := by omega
    have hP' : P_list π' := by
      refine ⟨hpos', ?_, ?_, ?_⟩
      · by_cases ha0 : a = 0
        · simp only [π', ha0, List.take_zero, List.nil_append, List.getElem_drop, Nat.add_zero]
          exact hab_eq.symm.trans (by simpa [ha0] using h0)
        · rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]; exact h0
      · rw [List.getElem_append_right (by simp [List.length_take]; omega), List.getElem_drop]
        have hidx : b + (π'.length - 1 - (π.take a).length) = π.length - 1 := by
          simp [List.length_take]; omega
        have hget : π[b + (π'.length - 1 - (π.take a).length)]'(by omega) = π[π.length - 1]'(by omega) := by
          congr 1
        exact hget.trans hlast
      · intro t ht
        have hlt_ta : (π.take a).length = a := by simp [List.length_take]; omega
        by_cases ht1 : t + 1 < a
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
              List.getElem_take, List.getElem_take]
          exact hsteps t (by omega)
        · by_cases ht2 : t < a
          · have hta : t + 1 = a := by omega
            rw [List.getElem_append_left (by omega), List.getElem_take,
                List.getElem_append_right (by omega), List.getElem_drop]
            have h0' : b + (t + 1 - (π.take a).length) = b := by omega
            simp only [h0', ← hab_eq]
            have hstep := hsteps t (by omega)
            simpa [hta] using hstep
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                List.getElem_drop, List.getElem_drop]
            have hidx : b + (t + 1 - (π.take a).length) = b + (t - (π.take a).length) + 1 := by omega
            simp only [hidx]
            exact hsteps (b + (t - (π.take a).length)) (by omega)
    exact Nat.find_min hex_len hlt_min ⟨π', rfl, hP'⟩
  refine ⟨π, hpos, hnd, ?_, ?_, ?_, ?_, ?_, ?_, hsteps⟩
  · rw [h0]
  · rw [h0]; exact hxX
  · rw [h0]; exact hxJ
  · rw [hlast]
  · rw [hlast]; exact hyY
  · rw [hlast]; exact hyJ

/-- Extract a simple path in `H` from a prefix of a residual path `π` that avoids `V(J)` strictly
before its last vertex (or everywhere). -/
private theorem resPath_free_prefix_to_path {H : Graph} (hH : H.IsValid) {m : ℕ} (J : Fin m → Path)
    {π : List (ℕ × Bool)} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < π.length) (hnd : π.Nodup)
    (hsteps : ∀ t (ht : t + 1 < π.length), ResArc H J (π[t]'(by omega)) (π[t + 1]'ht))
    (hlo_f : (π[lo]'(by omega)).2 = false) (hlo_lt : (π[lo]'(by omega)).1 < H.n)
    (hfree : ∀ t (ht : lo ≤ t ∧ t < hi), ¬ InLinkage J (π[t]'(by omega)).1)
    (hhi_end : (π[hi]'hhi).2 = false ∨ ((π[hi]'hhi).2 = true ∧ ¬ InLinkage J (π[hi]'hhi).1)) :
    ∃ R : Path,
      R.IsPathIn H {v | v < H.n} {e | e < H.m} ∧
      R.first = (π[lo]'(by omega)).1 ∧ R.last = (π[hi]'hhi).1 ∧
      (∀ v ∈ R.verts, ∃ t, lo ≤ t ∧ t ≤ hi ∧ ∃ ht : t < π.length, (π[t]'ht).1 = v) ∧
      (∀ v ∈ R.verts, v ≠ R.last → ¬ InLinkage J v) ∧
      (∀ v ∈ R.verts, v ≠ R.last → ∃ t, lo ≤ t ∧ ∃ ht : t < hi, (π[t]'(by omega)) = (v, false)) ∧
      (∀ v ∈ R.verts, v ≠ R.last → ∃ t, lo ≤ t ∧ ∃ ht : t < hi, (π[t]'(by omega)) = (v, true)) := by
  classical
  -- Prove by strong induction on `hi - lo`!
  suffices h : ∀ d (lo hi : ℕ), hi - lo = d → (hlo : lo ≤ hi) → (hhi : hi < π.length) →
      (π[lo]'(by omega)).2 = false → (π[lo]'(by omega)).1 < H.n →
      (∀ t (ht : lo ≤ t ∧ t < hi), ¬ InLinkage J (π[t]'(by omega)).1) →
      ((π[hi]'hhi).2 = false ∨ ((π[hi]'hhi).2 = true ∧ ¬ InLinkage J (π[hi]'hhi).1)) →
      ∃ R : Path,
        R.IsPathIn H {v | v < H.n} {e | e < H.m} ∧
        R.first = (π[lo]'(by omega)).1 ∧ R.last = (π[hi]'hhi).1 ∧
        (∀ v ∈ R.verts, ∃ t, lo ≤ t ∧ t ≤ hi ∧ ∃ ht : t < π.length, (π[t]'ht).1 = v) ∧
        (∀ v ∈ R.verts, v ≠ R.last → ¬ InLinkage J v) ∧
        (∀ v ∈ R.verts, v ≠ R.last → ∃ t, lo ≤ t ∧ ∃ ht : t < hi, (π[t]'(by omega)) = (v, false)) ∧
        (∀ v ∈ R.verts, v ≠ R.last → ∃ t, lo ≤ t ∧ ∃ ht : t < hi, (π[t]'(by omega)) = (v, true)) from
    h (hi - lo) lo hi rfl hlo hhi hlo_f hlo_lt hfree hhi_end
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro lo hi hd hlo hhi hlo_f hlo_lt hfree hhi_end
    by_cases h0 : lo = hi
    · subst h0
      refine ⟨⟨[(π[lo]'hhi).1], []⟩, ⟨by simp, by simp, rfl, fun v hv => by simp at hv; exact hv ▸ hlo_lt,
        fun ⟨i, hi'⟩ => by simp at hi'⟩, rfl, rfl,
        fun v hv => by simp at hv; exact ⟨lo, le_refl _, le_refl _, hhi, hv.symm⟩,
        fun v hv hne => by simp [Path.last] at hv hne; exact (hne hv).elim,
        fun v hv hne => by simp [Path.last] at hv hne; exact (hne hv).elim,
        fun v hv hne => by simp [Path.last] at hv hne; exact (hne hv).elim⟩
    · -- `lo < hi`, so `lo + 1 ≤ hi`. Step `lo → lo + 1` MUST be `(u, false) → (u, true)` since `u ∉ V(J)`!
      have hlo_free : ¬ InLinkage J (π[lo]'(by omega)).1 := hfree lo ⟨le_refl _, by omega⟩
      have hstep0 := hsteps lo (by omega)
      have hlo1_eq : π[lo + 1]'(by omega) = ((π[lo]'(by omega)).1, true) := by
        rcases hstep0 with ⟨_, hb, hv, _⟩ | ⟨ha, _, _, _⟩ | ⟨ha, _, _, _⟩ | ⟨_, _, i, t, ht, _, h2⟩
        · exact Prod.ext hv.symm hb
        · rw [hlo_f] at ha; simp at ha
        · rw [hlo_f] at ha; simp at ha
        · exact (hlo_free ⟨i, h2 ▸ List.getElem_mem ht⟩).elim
      by_cases h1 : lo + 1 = hi
      · subst h1
        have hv_eq : (π[lo + 1]'hhi).1 = (π[lo]'(by omega)).1 := by rw [hlo1_eq]
        refine ⟨⟨[(π[lo]'(by omega)).1], []⟩, ⟨by simp, by simp, rfl, fun v hv => by simp at hv; exact hv ▸ hlo_lt,
          fun ⟨i, hi'⟩ => by simp at hi'⟩, rfl, by simp [Path.last, hv_eq],
          fun v hv => by simp at hv; exact ⟨lo, le_refl _, by omega, by omega, hv.symm⟩,
          fun v hv hne => by simp [Path.last] at hv hne; exact (hne hv).elim,
          fun v hv hne => by simp [Path.last] at hv hne; exact (hne hv).elim,
          fun v hv hne => by simp [Path.last] at hv hne; exact (hne hv).elim⟩
      · -- `lo + 2 ≤ hi`. Step `lo + 1 → lo + 2` starts at `(u, true)` with `u ∉ V(J)`, so it MUST be an `H`-edge `(u, true) → (v, false)`!
        have hstep1 := hsteps (lo + 1) (by omega)
        have hlo2_prop : (π[lo + 2]'(by omega)).2 = false ∧ H.adj.Adj (π[lo]'(by omega)).1 (π[lo + 2]'(by omega)).1 := by
          rw [hlo1_eq] at hstep1
          rcases hstep1 with ⟨ha, _, _, _⟩ | ⟨_, _, _, hin⟩ | ⟨_, hb, hadj, _⟩ | ⟨ha, _, _⟩
          · simp at ha
          · exact (hlo_free hin).elim
          · exact ⟨hb, hadj⟩
          · simp at ha
        obtain ⟨hne_uv, ep, hep_m, hJ_ep⟩ := hlo2_prop.2
        rcases List.mem_iff_getElem.mp hep_m with ⟨eIdx, heIdx, he_eq⟩
        have heIdx_m : eIdx < H.m := heIdx
        have hv_lt : (π[lo + 2]'(by omega)).1 < H.n := (hH.adj_lt hlo2_prop.2).2
        obtain ⟨R_rest, hR_p, hR_f, hR_l, hR_in, hR_free, hR_false, hR_true⟩ :=
          ih (hi - (lo + 2)) (by omega) (lo + 2) hi rfl (by omega) hhi hlo2_prop.1 hv_lt
            (fun t ht => hfree t ⟨by omega, ht.2⟩) hhi_end
        have hu_not_rest : (π[lo]'(by omega)).1 ∉ R_rest.verts := by
          intro hmem
          rcases hR_in _ hmem with ⟨t, ht1, ht2, htl, hteq⟩
          rcases Bool.eq_false_or_eq_true (π[t]'htl).2 with hbt | hbf
          · have heq : π[t]'htl = π[lo + 1]'(by omega) := by rw [hlo1_eq]; exact Prod.ext hteq hbt
            have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
          · have heq : π[t]'htl = π[lo]'(by omega) := Prod.ext hteq (hbf.trans hlo_f.symm)
            have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
        let R : Path := ⟨(π[lo]'(by omega)).1 :: R_rest.verts, eIdx :: R_rest.edges⟩
        have hR_first : R.first = (π[lo]'(by omega)).1 := rfl
        have hR_last : R.last = (π[hi]'hhi).1 := by
          dsimp only [R]; unfold Path.last
          cases hv : R_rest.verts with
          | nil => exact (hR_p.1 hv).elim
          | cons z zs => simpa [Path.last, hv] using hR_l
        have hR_path : R.IsPathIn H {v | v < H.n} {e | e < H.m} := by
          refine ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hu_not_rest, hR_p.2.1⟩,
            by simp [R, hR_p.2.2.1], fun v hv => by
              simp only [R, List.mem_cons] at hv
              rcases hv with rfl | hv; exact hlo_lt; exact hR_p.2.2.2.1 v hv, ?_⟩
          intro ⟨k, hk⟩
          cases k with
          | zero =>
            refine ⟨by simpa [R] using heIdx_m, by simpa [R] using heIdx_m, ?_⟩
            have h0v : R.verts.getD 0 0 = (π[lo]'(by omega)).1 := rfl
            have h1v : R.verts.getD 1 0 = (π[lo + 2]'(by omega)).1 := by
              cases hv : R_rest.verts with
              | nil => exact (hR_p.1 hv).elim
              | cons z zs => simpa [R, Path.first, hv] using hR_f
            rw [h0v, h1v]
            have hed : H.edge ⟨R.edges[(⟨0, hk⟩ : Fin R.edges.length)], by simpa [R] using heIdx_m⟩ = ep := by
              change H.edges[eIdx]'heIdx = ep; exact he_eq
            rw [hed]; exact hJ_ep
          | succ k' =>
            have hk' : k' < R_rest.edges.length := by simpa [R] using hk
            obtain ⟨hlt, hm', hJ'⟩ := hR_p.2.2.2.2 ⟨k', hk'⟩
            exact ⟨hlt, hm', hJ'⟩
        refine ⟨R, hR_path, hR_first, hR_last, ?_, ?_, ?_, ?_⟩
        · intro v hv; simp only [R, List.mem_cons] at hv
          rcases hv with rfl | hv
          · exact ⟨lo, le_refl _, by omega, by omega, rfl⟩
          · rcases hR_in v hv with ⟨t, ht1, ht2, htl, hteq⟩; exact ⟨t, by omega, ht2, htl, hteq⟩
        · intro v hv hne; simp only [R, List.mem_cons] at hv
          rcases hv with rfl | hv
          · exact hlo_free
          · exact hR_free v hv (by rwa [hR_l, ← hR_last])
        · intro v hv hne; simp only [R, List.mem_cons] at hv
          rcases hv with rfl | hv
          · exact ⟨lo, le_refl _, by omega, Prod.ext rfl hlo_f⟩
          · rcases hR_false v hv (by rwa [hR_l, ← hR_last]) with ⟨t, ht1, ht2, hteq⟩
            exact ⟨t, by omega, ht2, hteq⟩
        · intro v hv hne; simp only [R, List.mem_cons] at hv
          rcases hv with rfl | hv
          · exact ⟨lo + 1, by omega, by omega, hlo1_eq⟩
          · rcases hR_true v hv (by rwa [hR_l, ← hR_last]) with ⟨t, ht1, ht2, hteq⟩
            exact ⟨t, by omega, ht2, hteq⟩

/-- When a residual augmenting path `π` has `resHitCount J π = 0`, it yields a simple path `R` in
`H` from `X \ V(J)` to `Y \ V(J)` completely vertex-disjoint from `V(J)` (and internally disjoint
from `X ∪ Y`). -/
theorem resPath_zero_hits_to_path {H : Graph} (hH : H.IsValid) {X Y : Finset ℕ}
    (hX : X ⊆ Finset.range H.n) {m : ℕ} (J : Fin m → Path) {π : List (ℕ × Bool)}
    (hπ : IsResPath H J X Y π) (hzero : resHitCount J π = 0) :
    ∃ R : Path,
      R.IsPathIn H {v | v < H.n} {e | e < H.m} ∧
      R.first ∈ X ∧ R.last ∈ Y ∧
      (∀ v ∈ R.verts, ¬ InLinkage J v) ∧
      (∀ v ∈ R.verts, v ≠ R.first → v ∉ X) ∧
      (∀ v ∈ R.verts, v ≠ R.last → v ∉ Y) := by
  classical
  rcases hπ with ⟨hpos, hnd, h0f, h0X, h0J, hlt, hlY, hlJ, hsteps⟩
  have hall_free : ∀ t (ht : t < π.length), ¬ InLinkage J (π[t]'ht).1 := by
    intro t ht hin
    have hmem : π[t]'ht ∈ π.filter (fun z => decide (InLinkage J z.1)) :=
      List.mem_filter.mpr ⟨List.getElem_mem ht, decide_eq_true hin⟩
    have := List.length_pos_of_mem hmem
    unfold resHitCount at hzero; omega
  obtain ⟨R0, hR0_p, hR0_f, hR0_l, hR0_in, _, _, _⟩ :=
    resPath_free_prefix_to_path hH J (Nat.zero_le (π.length - 1)) (by omega) hnd hsteps h0f
      (Finset.mem_range.mp (hX h0X)) (fun t ht => hall_free t (by omega)) (Or.inr ⟨hlt, hlJ⟩)
  have hR0_free : ∀ v ∈ R0.verts, ¬ InLinkage J v := fun v hv => by
    rcases hR0_in v hv with ⟨t, _, _, ht, rfl⟩; exact hall_free t ht
  -- Trim `R0` to start at its LAST vertex in `X` and then end at its FIRST vertex in `Y` after that!
  have h0_mem_X : ∃ i, ∃ hi : i < R0.verts.length, R0.verts[i]'hi ∈ X := by
    refine ⟨0, List.length_pos_of_ne_nil hR0_p.1, ?_⟩
    have : R0.verts[0]'(List.length_pos_of_ne_nil hR0_p.1) = R0.first := by
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem _]; rfl
    rw [this, hR0_f]; exact h0X
  let loSet : Finset ℕ := (Finset.range R0.verts.length).filter fun i =>
    ∃ hi : i < R0.verts.length, R0.verts[i]'hi ∈ X
  have hlo_ne : loSet.Nonempty := by
    rcases h0_mem_X with ⟨i, hi, hX'⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hX'⟩⟩
  let lo := loSet.max' hlo_ne
  have hlo_spec := Finset.mem_filter.mp (Finset.max'_mem loSet hlo_ne)
  have hlo_lt : lo < R0.verts.length := Finset.mem_range.mp hlo_spec.1
  have hlo_X : R0.verts[lo]'hlo_lt ∈ X := hlo_spec.2.2
  have hlo_max : ∀ i (hi : i < R0.verts.length), lo < i → R0.verts[i]'hi ∉ X := fun i hi hgt hX' => by
    have hle := Finset.le_max' loSet i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hX'⟩)
    omega
  have hex_Y : ∃ i, lo ≤ i ∧ ∃ hi : i < R0.verts.length, R0.verts[i]'hi ∈ Y := by
    refine ⟨R0.verts.length - 1, by omega, by omega, ?_⟩
    have : R0.verts[R0.verts.length - 1]'(by omega) = R0.last := by
      unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
    rw [this, hR0_l]; exact hlY
  let hiSet : Finset ℕ := (Finset.range R0.verts.length).filter fun i =>
    lo ≤ i ∧ ∃ h : i < R0.verts.length, R0.verts[i]'h ∈ Y
  have hhi_ne : hiSet.Nonempty := by
    rcases hex_Y with ⟨i, hle, hlt', hY'⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt', hle, hlt', hY'⟩⟩
  let hi := hiSet.min' hhi_ne
  have hhi_spec := Finset.mem_filter.mp (Finset.min'_mem hiSet hhi_ne)
  have hhi_lt : hi < R0.verts.length := Finset.mem_range.mp hhi_spec.1
  have hlo_le_hi : lo ≤ hi := hhi_spec.2.1
  have hhi_Y : R0.verts[hi]'hhi_lt ∈ Y := hhi_spec.2.2.2
  have hhi_min : ∀ i (hi' : i < R0.verts.length), lo ≤ i → i < hi → R0.verts[i]'hi' ∉ Y := fun i hi' h1 h2 hY' => by
    have hle := Finset.min'_le hiSet i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi', h1, hi', hY'⟩)
    omega
  let R := R0.subpath lo hi
  refine ⟨R, Path.subpath_isPathIn hR0_p hlo_le_hi hhi_lt,
    by rw [Path.subpath_first hlo_le_hi hhi_lt]; exact hlo_X,
    by rw [Path.subpath_last hlo_le_hi hhi_lt]; exact hhi_Y, ?_, ?_, ?_⟩
  · intro v hv; rcases (Path.mem_subpath_verts_iff hlo_le_hi hhi_lt v).mp hv with ⟨t, _, _, htl, rfl⟩
    exact hR0_free _ (List.getElem_mem htl)
  · intro v hv hne; rcases (Path.mem_subpath_verts_iff hlo_le_hi hhi_lt v).mp hv with ⟨t, ht1, _, htl, rfl⟩
    rw [Path.subpath_first hlo_le_hi hhi_lt] at hne
    have hgt : lo < t := by by_contra hle; have hte : t = lo := (by omega); exact hne (by congr 1)
    exact hlo_max t htl hgt
  · intro v hv hne; rcases (Path.mem_subpath_verts_iff hlo_le_hi hhi_lt v).mp hv with ⟨t, ht1, ht2, htl, rfl⟩
    rw [Path.subpath_last hlo_le_hi hhi_lt] at hne
    have hlt' : t < hi := by by_contra hge; have hte : t = hi := (by omega); exact hne (by congr 1)
    exact hhi_min t htl ht1 hlt'

private theorem path_append_verts_length (P₁ P₂ : Path) (h1 : 0 < P₁.verts.length)
    (h2 : 0 < P₂.verts.length) :
    (P₁.append P₂).verts.length = P₁.verts.length + P₂.verts.length - 1 := by
  simp [Path.append, List.length_tail]; omega

private theorem path_append_verts_getElem_right {P₁ P₂ : Path}
    (hEL : P₁.edges.length + 1 = P₁.verts.length) (hjoin : P₁.last = P₂.first)
    {k : ℕ} (hk : k < P₂.verts.length) :
    (P₁.append P₂).verts[P₁.edges.length + k]'(by
      rw [path_append_verts_length P₁ P₂ (by omega) (by omega)]; omega) = P₂.verts[k]'hk := by
  cases k with
  | zero =>
    simp only [Path.append, List.getElem_append_left (by omega : P₁.edges.length + 0 < P₁.verts.length)]
    have h1l : P₁.verts[P₁.edges.length + 0]'(by omega) = P₁.last := by
      unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega)]; simp only [Option.getD_some]; congr 1; omega
    have h2f : P₂.verts[0]'hk = P₂.first := by
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hk]; rfl
    exact h1l.trans (hjoin.trans h2f.symm)
  | succ k' =>
    have hge : P₁.verts.length ≤ P₁.edges.length + (k' + 1) := by omega
    simp only [Path.append, List.getElem_append_right hge, List.getElem_tail]
    congr 1; omega

private theorem resPath_build_switched (H : Graph) {m : ℕ} (J J' : Fin m → Path) (X Y : Finset ℕ)
    (π : List (ℕ × Bool)) (i : Fin m) (q : ℕ) (hq0 : 0 < q) (hql : q < (J i).verts.length)
    (r : ℕ) (hr_lt : r < q)
    (fst : ℕ) (hfst_lt : fst < π.length) (hfst_in : InLinkage J (π[fst]'hfst_lt).1)
    (lst : ℕ) (hlst_lt : lst < π.length) (hfst_lt_lst : fst < lst)
    (hlst_eq : π[lst]'hlst_lt = ((J i).verts[r]'(by omega), true))
    (hlst_lt_last : lst < π.length - 1)
    (hJ_path : ∀ j, (J j).IsPathIn H {v | v < H.n} {e | e < H.m}) (hJ_X : ∀ j, (J j).first ∈ X)
    (hπ : IsResPath H J X Y π)
    (hpref_not_J' : ∀ s (hs : s < q), ¬ InLinkage J' ((J i).verts[s]'(by omega)))
    (hafter_no_pref : ∀ t (ht : t < π.length), lst < t → ∀ s (hs : s < q),
      (π[t]'ht).1 ≠ (J i).verts[s]'(by omega))
    (hafter_in_iff : ∀ t (ht : t < π.length), lst < t →
      (InLinkage J' (π[t]'ht).1 ↔ InLinkage J (π[t]'ht).1))
    (hstep_after : ∀ t (ht : t + 1 < π.length), lst ≤ t →
      ResArc H J' (π[t]'(by omega)) (π[t + 1]'ht)) :
    ∃ π', IsResPath H J' X Y π' ∧ resHitCount J' π' < resHitCount J π := by
  classical
  obtain ⟨hlen, hnd, _, _, _, hlt, hlY, hlJ, _⟩ := hπ
  let pref : List (ℕ × Bool) := List.ofFn fun idx : Fin (2 * (r + 1)) =>
    ((J i).verts[idx.1 / 2]'(by omega), decide (idx.1 % 2 = 1))
  let π' := pref ++ π.drop (lst + 1)
  have hpref_len : pref.length = 2 * (r + 1) := List.length_ofFn
  have hπ'_len : π'.length = 2 * (r + 1) + (π.length - (lst + 1)) := by
    simp [π', hpref_len, List.length_drop]
  have hpref_nd : pref.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    have ha' : a < 2 * (r + 1) := by omega
    have hb' : b < 2 * (r + 1) := by omega
    change pref[a]'ha = pref[b]'hb at heq
    simp only [pref, List.getElem_ofFn, Prod.mk.injEq] at heq
    have hdiv : a / 2 = b / 2 := (List.Nodup.getElem_inj_iff (hJ_path i).2.1).mp heq.1
    have hmod : a % 2 = b % 2 := by
      have h2 := heq.2
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha2 with h1 | h1 <;> rcases hb2 with h2' | h2' <;> simp [h1, h2'] at h2 ⊢
    exact Fin.ext (show a = b by omega)
  have hπ'_nd : π'.Nodup := by
    rw [List.nodup_append]
    refine ⟨hpref_nd, hnd.sublist (List.drop_sublist _ _), fun a ha b hb heq => ?_⟩
    subst heq
    simp only [pref, List.mem_ofFn] at ha
    rcases ha with ⟨idx, rfl⟩
    rcases List.mem_iff_getElem.mp hb with ⟨k, hk, hkeq⟩
    rw [List.getElem_drop] at hkeq
    exact hafter_no_pref (lst + 1 + k) (by rw [List.length_drop] at hk; omega) (by omega)
      (idx.1 / 2) (by omega) (congrArg Prod.fst hkeq)
  have hπ'_steps : ∀ t (ht : t + 1 < π'.length), ResArc H J' (π'[t]'(by omega)) (π'[t + 1]'ht) := by
    intro t ht
    by_cases ht1 : t + 1 < pref.length
    · rw [List.getElem_append_left (by omega : t < pref.length), List.getElem_append_left ht1]
      simp only [pref, List.getElem_ofFn]
      by_cases heven : t % 2 = 0
      · left
        have hd : (t + 1) / 2 = t / 2 := by omega
        have hm1 : (t + 1) % 2 = 1 := by omega
        refine ⟨by simp [heven], by simp [hm1], by simp only [hd], hpref_not_J' (t / 2) (by omega)⟩
      · right; right; left
        have hodd : t % 2 = 1 := by omega
        have hm1 : (t + 1) % 2 = 0 := by omega
        have hd : (t + 1) / 2 = t / 2 + 1 := by omega
        have hELi := (hJ_path i).2.2.1
        have ht2_e : t / 2 < (J i).edges.length := by omega
        obtain ⟨he_lt, _, hJe⟩ := (hJ_path i).2.2.2.2 ⟨t / 2, ht2_e⟩
        rw [List.getD_eq_getElem _ _ (by omega : t / 2 < (J i).verts.length),
            List.getD_eq_getElem _ _ (by omega : t / 2 + 1 < (J i).verts.length)] at hJe
        have hne_adj : (J i).verts[t / 2]'(by omega) ≠ (J i).verts[t / 2 + 1]'(by omega) := fun h => by
          have := (List.Nodup.getElem_inj_iff (hJ_path i).2.1).mp h; omega
        have hadj : H.adj.Adj ((J i).verts[t / 2]'(by omega)) ((J i).verts[(t + 1) / 2]'(by omega)) := by
          have hge : (J i).verts[(t + 1) / 2]'(by omega) = (J i).verts[t / 2 + 1]'(by omega) := by congr 1
          rw [hge]; exact ⟨hne_adj, H.edge ⟨(J i).edges[t / 2]'ht2_e, he_lt⟩, List.getElem_mem he_lt, hJe⟩
        refine ⟨by simp [hodd], by simp [hm1], hadj, fun ⟨j, s, hs, h1, _⟩ =>
          hpref_not_J' (t / 2) (by omega) ⟨j, h1 ▸ List.getElem_mem _⟩⟩
    · by_cases ht2 : t < pref.length
      · have ht_eq : t = pref.length - 1 := by omega
        rw [List.getElem_append_left ht2, List.getElem_append_right (by omega : pref.length ≤ t + 1),
            List.getElem_drop]
        have hlast_pref : pref[t]'ht2 = π[lst]'hlst_lt := by
          rw [hlst_eq]; simp only [pref, List.getElem_ofFn, Prod.mk.injEq]
          refine ⟨by congr 1; omega, by simp [show t % 2 = 1 by omega]⟩
        have hdrop0 : lst + 1 + (t + 1 - pref.length) = lst + 1 := by omega
        rw [hlast_pref]; simp only [hdrop0]
        exact hstep_after lst (by omega) (le_refl _)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
            List.getElem_drop, List.getElem_drop]
        have hidx : lst + 1 + (t + 1 - pref.length) = lst + 1 + (t - pref.length) + 1 := by omega
        simp only [hidx]
        exact hstep_after (lst + 1 + (t - pref.length)) (by omega) (by omega)
  have hπ'_0 : π'[0]'(by omega) = ((J i).verts[0]'(by omega), false) := by
    simp only [π', List.getElem_append_left (by omega : 0 < pref.length)]
    simp [pref]
  have hπ'_last : π'[π'.length - 1]'(by omega) = π[π.length - 1]'(by omega) := by
    simp only [π', List.getElem_append_right (by omega : pref.length ≤ π'.length - 1), List.getElem_drop]
    congr 1; simp only [List.length_append, hpref_len, List.length_drop]; omega
  have hπ'_res : IsResPath H J' X Y π' := by
    refine ⟨by omega, hπ'_nd, ?_, ?_, ?_, ?_, ?_, ?_, hπ'_steps⟩
    · rw [hπ'_0]
    · rw [hπ'_0]
      have hf : (J i).verts[0]'(by omega) = (J i).first := by
        unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hf]; exact hJ_X i
    · rw [hπ'_0]; exact hpref_not_J' 0 hq0
    · rw [hπ'_last]; exact hlt
    · rw [hπ'_last]; exact hlY
    · rw [hπ'_last]; rw [hafter_in_iff (π.length - 1) (by omega) hlst_lt_last]; exact hlJ
  have hhit_lt : resHitCount J' π' < resHitCount J π := by
    unfold resHitCount
    have hsub : (π'.filter fun z => decide (InLinkage J' z.1)).toFinset ⊂
        (π.filter fun z => decide (InLinkage J z.1)).toFinset := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun z hz => ?_, fun heq => ?_⟩
      · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hz ⊢
        rcases List.mem_append.mp hz.1 with hp | hd
        · simp only [pref, List.mem_ofFn] at hp
          rcases hp with ⟨idx, rfl⟩
          exact (hpref_not_J' (idx.1 / 2) (by omega) hz.2).elim
        · rcases List.mem_iff_getElem.mp hd with ⟨k, hk, rfl⟩
          rw [List.getElem_drop] at hz ⊢
          have hkt : lst + 1 + k < π.length := by rw [List.length_drop] at hk; omega
          exact ⟨List.getElem_mem hkt, (hafter_in_iff (lst + 1 + k) hkt (by omega)).mp hz.2⟩
      · have hmem_rhs : π[fst]'hfst_lt ∈ (π.filter fun z => decide (InLinkage J z.1)).toFinset := by
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          exact ⟨List.getElem_mem hfst_lt, hfst_in⟩
        rw [← heq] at hmem_rhs
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hmem_rhs
        rcases List.mem_append.mp hmem_rhs.1 with hp | hd
        · simp only [pref, List.mem_ofFn] at hp
          rcases hp with ⟨idx, hidx⟩
          exact hpref_not_J' (idx.1 / 2) (by omega) (hidx ▸ hmem_rhs.2)
        · rcases List.mem_iff_getElem.mp hd with ⟨k, hk, hkeq⟩
          rw [List.getElem_drop] at hkeq
          have := (List.Nodup.getElem_inj_iff hnd).mp hkeq; omega
    have hcard := Finset.card_lt_card hsub
    rwa [List.toFinset_card_of_nodup (hπ'_nd.filter _), List.toFinset_card_of_nodup (hnd.filter _)] at hcard
  exact ⟨π', hπ'_res, hhit_lt⟩

/-- **1-step hook-switch lemma (`resPath_first_hit_switch`)**:
Given a residual augmenting path `π` with `0 < resHitCount J π`, EITHER:
* **(Left)** there is already a zero-hit simple path `R₀` in `H` from `X \ V(J)` to `Y \ V(J)`
  completely disjoint from `V(J)` (if the free prefix of `π` hits `Y` before hitting `V(J)`), OR
* **(Right)** there exist `i : Fin m`, `0 < q < (J i).verts.length`, a path `R₁` in `H` from
  `X \ V(J)` to `(J i).verts[q]` internally disjoint from `X ∪ Y ∪ V(J)`, and a residual
  augmenting path `π'` for `J' := Function.update J i (R₁.append ((J i).subpath q ((J i).verts.length - 1)))`
  with `resHitCount J' π' < resHitCount J π`! -/
theorem resPath_first_hit_switch {H : Graph} (hH : H.IsValid) {X Y : Finset ℕ}
    (hX : X ⊆ Finset.range H.n) {m : ℕ} (J : Fin m → Path)
    (hJ_path : ∀ i : Fin m, (J i).IsPathIn H {v | v < H.n} {e | e < H.m})
    (hJ_disj : ∀ i j : Fin m, i ≠ j → ∀ v ∈ (J i).verts, v ∉ (J j).verts)
    (hJ_X : ∀ i : Fin m, (J i).first ∈ X)
    {π : List (ℕ × Bool)} (hπ : IsResPath H J X Y π) (hhit : 0 < resHitCount J π) :
    (∃ R₀ : Path, R₀.IsPathIn H {v | v < H.n} {e | e < H.m} ∧
        R₀.first ∈ X ∧ R₀.last ∈ Y ∧ (∀ v ∈ R₀.verts, ¬ InLinkage J v) ∧
        (∀ v ∈ R₀.verts, v ≠ R₀.first → v ∉ X) ∧ (∀ v ∈ R₀.verts, v ≠ R₀.last → v ∉ Y)) ∨
    (∃ (i : Fin m) (q : ℕ) (hq0 : 0 < q) (hql : q < (J i).verts.length) (R₁ : Path) (π' : List (ℕ × Bool)),
      R₁.IsPathIn H {v | v < H.n} {e | e < H.m} ∧
      R₁.first ∈ X ∧ R₁.last = (J i).verts[q]'hql ∧
      (∀ v ∈ R₁.verts, v ≠ R₁.last → ¬ InLinkage J v) ∧
      (∀ v ∈ R₁.verts, v ≠ R₁.first → v ≠ R₁.last → v ∉ X) ∧
      (∀ v ∈ R₁.verts, v ≠ R₁.last → v ∉ Y) ∧
      let J' := Function.update J i (R₁.append ((J i).subpath q ((J i).verts.length - 1)))
      IsResPath H J' X Y π' ∧ resHitCount J' π' < resHitCount J π) := by
  classical
  rcases hπ with ⟨hpos, hnd, h0f, h0X, h0J, hlt, hlY, hlJ, hsteps⟩
  have hex_hit : ∃ t, ∃ ht : t < π.length, InLinkage J (π[t]'ht).1 := by
    have hne : π.filter (fun z => decide (InLinkage J z.1)) ≠ [] := by
      intro hnil; unfold resHitCount at hhit; rw [hnil] at hhit; simp at hhit
    rcases List.exists_mem_of_ne_nil _ hne with ⟨z, hz⟩
    rw [List.mem_filter, decide_eq_true_eq] at hz
    rcases List.mem_iff_getElem.mp hz.1 with ⟨t, ht, rfl⟩
    exact ⟨t, ht, hz.2⟩
  let fstSet : Finset ℕ := (Finset.range π.length).filter fun t =>
    ∃ ht : t < π.length, InLinkage J (π[t]'ht).1
  have hfst_ne : fstSet.Nonempty := by
    rcases hex_hit with ⟨t, ht, h⟩; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ht, h⟩⟩
  let fst := fstSet.min' hfst_ne
  have hfst_spec := Finset.mem_filter.mp (Finset.min'_mem fstSet hfst_ne)
  have hfst_lt : fst < π.length := Finset.mem_range.mp hfst_spec.1
  have hfst_in : InLinkage J (π[fst]'hfst_lt).1 := hfst_spec.2.2
  have hfst_min : ∀ t (ht : t < π.length), t < fst → ¬ InLinkage J (π[t]'ht).1 := fun t ht hlt' hin => by
    have hle := Finset.min'_le fstSet t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ht, hin⟩)
    omega
  have hfst_pos : 0 < fst := by
    by_contra h0; have h0e : fst = 0 := by omega
    have h1 : InLinkage J (π[0]'hpos).1 := by simpa [h0e] using hfst_in
    exact h0J h1
  have hfst_lt_last : fst < π.length - 1 := by
    by_contra hge; have hle : fst = π.length - 1 := by omega
    have h1 : InLinkage J (π[π.length - 1]'(by omega)).1 := by simpa [hle] using hfst_in
    exact hlJ h1
  -- Step `fst - 1 → fst` goes from `∉ V(J)` to `∈ V(J)`, so `π[fst].2 = false`!
  have hfst_f : (π[fst]'hfst_lt).2 = false := by
    have hprev := hsteps (fst - 1) (by omega)
    have hpf := hfst_min (fst - 1) (by omega) (by omega)
    have hidx : fst - 1 + 1 = fst := by omega
    simp only [hidx] at hprev
    rcases hprev with ⟨_, _, hv, _⟩ | ⟨_, _, _, hin⟩ | ⟨_, hb, _, _⟩ | ⟨_, _, _, _, _, _, h2⟩
    · exact (hpf (hv.symm ▸ hfst_in)).elim
    · exact (hpf hin).elim
    · exact hb
    · exact (hpf ⟨_, h2 ▸ List.getElem_mem _⟩).elim
  -- Step `fst → fst + 1` leaves `(π[fst].1, false)` with `π[fst].1 ∈ V(J)`, so it MUST be a backward `J`-step!
  have hstep_fst := hsteps fst (by omega)
  have hback_fst : (π[fst + 1]'(by omega)).2 = true ∧ IsLinkageStep J (π[fst + 1]'(by omega)).1 (π[fst]'hfst_lt).1 := by
    rcases hstep_fst with ⟨_, _, _, hni⟩ | ⟨ha, _, _, _⟩ | ⟨ha, _, _, _⟩ | ⟨_, hb, hst⟩
    · exact (hni hfst_in).elim
    · rw [hfst_f] at ha; simp at ha
    · rw [hfst_f] at ha; simp at ha
    · exact ⟨hb, hst⟩
  rcases hback_fst.2 with ⟨i, q0, hq0_lt, hq0_v, hq1_v⟩
  let q := q0 + 1
  have hq0 : 0 < q := by omega
  have hql : q < (J i).verts.length := hq0_lt
  have hfst_eq_vq : (π[fst]'hfst_lt).1 = (J i).verts[q]'hql := hq1_v.symm
  have hfst1_eq : π[fst + 1]'(by omega) = ((J i).verts[q0]'(by omega), true) :=
    Prod.ext hq0_v.symm hback_fst.1
  -- Extract free prefix path `R_pref` from `π[0]` to `π[fst]`!
  obtain ⟨R_pref, hRp_p, hRp_f, hRp_l, hRp_in, hRp_free, hRp_false, hRp_true⟩ :=
    resPath_free_prefix_to_path hH J (Nat.zero_le fst) hfst_lt hnd hsteps h0f
      (Finset.mem_range.mp (hX h0X)) (fun t ht => hfst_min t (by omega) ht.2) (Or.inl hfst_f)
  -- Trim `R_pref` from its LAST vertex in `X` (`< R_pref.verts.length - 1`, since `R_pref.last = v_q ∈ V(J)`!).
  -- First check if `R_pref` hits `Y` strictly before its end!
  have hRp_last_eq : R_pref.last = (J i).verts[q]'hql := hRp_l.trans hfst_eq_vq
  have hex_X : ∃ t, ∃ ht : t < R_pref.verts.length, R_pref.verts[t]'ht ∈ X ∧ t + 1 < R_pref.verts.length := by
    have hlen_ge : 2 ≤ R_pref.verts.length := by
      by_contra hlt'
      have h1 : R_pref.verts.length = 1 := by have := List.length_pos_of_ne_nil hRp_p.1; omega
      have hfeq : R_pref.first = R_pref.last := by
        rcases List.length_eq_one_iff.mp h1 with ⟨v, hv⟩; simp [Path.first, Path.last, hv]
      have h0in : InLinkage J (π[0]'hpos).1 := by
        rw [← hRp_f, hfeq, hRp_last_eq]; exact ⟨i, List.getElem_mem hql⟩
      exact h0J h0in
    refine ⟨0, by omega, ?_, by omega⟩
    have : R_pref.verts[0]'(by omega) = R_pref.first := by
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
    rw [this, hRp_f]; exact h0X
  let sXSet : Finset ℕ := (Finset.range (R_pref.verts.length - 1)).filter fun t =>
    ∃ ht : t < R_pref.verts.length, R_pref.verts[t]'ht ∈ X
  have hsX_ne : sXSet.Nonempty := by
    rcases hex_X with ⟨t, ht, hX', hlt'⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht, hX'⟩⟩
  let sX := sXSet.max' hsX_ne
  have hsX_spec := Finset.mem_filter.mp (Finset.max'_mem sXSet hsX_ne)
  have hsX_lt : sX + 1 < R_pref.verts.length := by have := Finset.mem_range.mp hsX_spec.1; omega
  have hsX_X : R_pref.verts[sX]'(by omega) ∈ X := hsX_spec.2.2
  have hsX_max : ∀ t (ht : t < R_pref.verts.length), sX < t → t < R_pref.verts.length - 1 →
      R_pref.verts[t]'ht ∉ X := fun t ht hgt hlt' hX' => by
    have hle := Finset.le_max' sXSet t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht, hX'⟩)
    omega
  -- Check if any `t` with `sX ≤ t < R_pref.verts.length - 1` has `R_pref.verts[t] ∈ Y`!
  by_cases hhitY : ∃ t, sX ≤ t ∧ t < R_pref.verts.length - 1 ∧ ∃ ht : t < R_pref.verts.length, R_pref.verts[t]'ht ∈ Y
  · -- Left case: we immediately get a zero-hit path `R₀` avoiding `V(J)`!
    left
    let eYSet : Finset ℕ := (Finset.range (R_pref.verts.length - 1)).filter fun t =>
      sX ≤ t ∧ ∃ ht : t < R_pref.verts.length, R_pref.verts[t]'ht ∈ Y
    have heY_ne : eYSet.Nonempty := by
      rcases hhitY with ⟨t, h1, h2, ht, hY'⟩
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, h1, ht, hY'⟩⟩
    let eY := eYSet.min' heY_ne
    have heY_spec := Finset.mem_filter.mp (Finset.min'_mem eYSet heY_ne)
    have heY_lt : eY < R_pref.verts.length - 1 := Finset.mem_range.mp heY_spec.1
    have hsX_le_eY : sX ≤ eY := heY_spec.2.1
    have heY_Y : R_pref.verts[eY]'(by omega) ∈ Y := heY_spec.2.2.2
    let R₀ := R_pref.subpath sX eY
    refine ⟨R₀, Path.subpath_isPathIn hRp_p hsX_le_eY (by omega),
      by rw [Path.subpath_first hsX_le_eY (by omega)]; exact hsX_X,
      by rw [Path.subpath_last hsX_le_eY (by omega)]; exact heY_Y, ?_, ?_, ?_⟩
    · intro v hv; rcases (Path.mem_subpath_verts_iff hsX_le_eY (by omega) v).mp hv with ⟨t, _, ht2, htl, rfl⟩
      apply hRp_free _ (List.getElem_mem htl)
      intro heq; unfold Path.last at heq
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at heq
      have := (List.Nodup.getElem_inj_iff hRp_p.2.1).mp heq; omega
    · intro v hv hne; rcases (Path.mem_subpath_verts_iff hsX_le_eY (by omega) v).mp hv with ⟨t, ht1, ht2, htl, rfl⟩
      rw [Path.subpath_first hsX_le_eY (by omega)] at hne
      have hgt : sX < t := by by_contra hle; have hte : t = sX := (by omega); exact hne (by congr 1)
      exact hsX_max t htl hgt (by omega)
    · intro v hv hne; rcases (Path.mem_subpath_verts_iff hsX_le_eY (by omega) v).mp hv with ⟨t, ht1, ht2, htl, rfl⟩
      rw [Path.subpath_last hsX_le_eY (by omega)] at hne
      have hlt' : t < eY := by by_contra hge; have hte : t = eY := (by omega); exact hne (by congr 1)
      intro hY'
      have hle := Finset.min'_le eYSet t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht1, htl, hY'⟩)
      omega
  · -- Right case: `R₁ := R_pref.subpath sX (R_pref.verts.length - 1)` is internally disjoint from `X ∪ Y ∪ V(J)`!
    right
    push Not at hhitY
    let R₁ := R_pref.subpath sX (R_pref.verts.length - 1)
    have hR1_p := Path.subpath_isPathIn hRp_p (show sX ≤ R_pref.verts.length - 1 by omega) (by omega)
    have hR1_f : R₁.first = R_pref.verts[sX]'(by omega) := Path.subpath_first (by omega) (by omega)
    have hR1_l : R₁.last = (J i).verts[q]'hql := by
      rw [Path.subpath_last (by omega) (by omega)]
      have : R_pref.verts[R_pref.verts.length - 1]'(by omega) = R_pref.last := by
        unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
      rw [this, hRp_last_eq]
    have hR1_sub_Rp : ∀ v ∈ R₁.verts, v ∈ R_pref.verts := fun v hv => by
      rcases (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp hv with ⟨_, _, _, htl, rfl⟩
      exact List.getElem_mem htl
    have hR1_free : ∀ v ∈ R₁.verts, v ≠ R₁.last → ¬ InLinkage J v := fun v hv hne =>
      hRp_free v (hR1_sub_Rp v hv) (by rw [hRp_last_eq, ← hR1_l]; exact hne)
    have hR1_notX : ∀ v ∈ R₁.verts, v ≠ R₁.first → v ≠ R₁.last → v ∉ X := by
      intro v hv hnf hnl hX'
      rcases (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp hv with ⟨t, ht1, ht2, htl, rfl⟩
      rw [hR1_f] at hnf
      have hgt : sX < t := by by_contra hle; have hte : t = sX := (by omega); exact hnf (by congr 1)
      have hlt' : t < R_pref.verts.length - 1 := by
        by_contra hge; have hte : t = R_pref.verts.length - 1 := by omega
        apply hnl; rw [Path.subpath_last (by omega) (by omega)]; congr 1
      exact hsX_max t htl hgt hlt' hX'
    have hR1_notY : ∀ v ∈ R₁.verts, v ≠ R₁.last → v ∉ Y := by
      intro v hv hnl hY'
      rcases (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp hv with ⟨t, ht1, ht2, htl, rfl⟩
      have hlt' : t < R_pref.verts.length - 1 := by
        by_contra hge; have hte : t = R_pref.verts.length - 1 := by omega
        apply hnl; rw [Path.subpath_last (by omega) (by omega)]; congr 1
      exact hhitY t ht1 hlt' htl hY'
    -- Find the LAST index `lst` in `π` of the form `((J i).verts[r], true)` with `r < q`!
    have hex_lst : ∃ t, ∃ ht : t < π.length, ∃ r, ∃ hr : r < q, π[t]'ht = ((J i).verts[r]'(by omega), true) :=
      ⟨fst + 1, by omega, q0, by omega, hfst1_eq⟩
    let lstSet : Finset ℕ := (Finset.range π.length).filter fun t =>
      ∃ ht : t < π.length, ∃ r, ∃ hr : r < q, π[t]'ht = ((J i).verts[r]'(by omega), true)
    have hlst_ne : lstSet.Nonempty := by
      rcases hex_lst with ⟨t, ht, h⟩
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ht, h⟩⟩
    let lst := lstSet.max' hlst_ne
    have hlst_spec := Finset.mem_filter.mp (Finset.max'_mem lstSet hlst_ne)
    have hlst_lt : lst < π.length := Finset.mem_range.mp hlst_spec.1
    rcases hlst_spec.2.2 with ⟨r, hr_lt, hlst_eq⟩
    have hfst1_le_lst : fst + 1 ≤ lst :=
      Finset.le_max' lstSet (fst + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, q0, by omega, hfst1_eq⟩)
    have hlst_lt_last : lst < π.length - 1 := by
      by_contra hge; have heq : lst = π.length - 1 := by omega
      have h1 : (π[π.length - 1]'(by omega)).1 = (J i).verts[r]'(by omega) := by
        have h2 : (π[lst]'hlst_lt).1 = (J i).verts[r]'(by omega) := congrArg Prod.fst hlst_eq
        simpa [heq] using h2
      exact hlJ ⟨i, h1 ▸ List.getElem_mem _⟩
    -- After `lst`, `π` NEVER visits any vertex `(J i).verts[s]` with `s < q`, nor any vertex of `R₁ \ {R₁.last}`, nor `((J i).verts[q], false)`!
    have hafter_no_pref : ∀ t (ht : t < π.length), lst < t → ∀ s (hs : s < q), (π[t]'ht).1 ≠ (J i).verts[s]'(by omega) := by
      intro t ht hgt s hs heq
      rcases Bool.eq_false_or_eq_true (π[t]'ht).2 with hbt | hbf
      · have hmem_f : t ∈ lstSet :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ht, s, hs, Prod.ext heq hbt⟩
        have hle := Finset.le_max' lstSet t hmem_f; omega
      · -- `π[t] = ((J i).verts[s], false)`! Then `t < π.length - 1` and `π[t + 1]` must be `((J i).verts[s - 1], true)` with `s - 1 < q`!
        have ht_lt_last : t < π.length - 1 := by
          by_contra hge; have hte : t = π.length - 1 := by omega
          have h1 : (π[π.length - 1]'(by omega)).2 = false := by simpa [hte] using hbf
          rw [hlt] at h1; simp at h1
        have hst := hsteps t (by omega)
        have hnext : (π[t + 1]'(by omega)).2 = true ∧ IsLinkageStep J (π[t + 1]'(by omega)).1 ((J i).verts[s]'(by omega)) := by
          rcases hst with ⟨_, _, _, hni⟩ | ⟨ha, _, _, _⟩ | ⟨ha, _, _, _⟩ | ⟨_, hb, hstep⟩
          · exact (hni ⟨i, heq ▸ List.getElem_mem _⟩).elim
          · rw [hbf] at ha; simp at ha
          · rw [hbf] at ha; simp at ha
          · exact ⟨hb, heq ▸ hstep⟩
        rcases hnext.2 with ⟨j, s', hs', h1, h2⟩
        have hji : j = i := by
          by_contra hne; exact hJ_disj j i hne _ (List.getElem_mem hs') (h2 ▸ List.getElem_mem _)
        subst hji
        have hs_eq : s' + 1 = s := (List.Nodup.getElem_inj_iff (hJ_path j).2.1).mp h2
        have hmem_f : t + 1 ∈ lstSet :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, s', by omega, Prod.ext h1.symm hnext.1⟩
        have hle := Finset.le_max' lstSet (t + 1) hmem_f; omega
    have hafter_no_R1 : ∀ t (ht : t < π.length), lst < t → ∀ v ∈ R₁.verts, v ≠ R₁.last → (π[t]'ht).1 ≠ v := by
      intro t ht hgt v hv hnl heq
      have hv_ne_Rp : v ≠ R_pref.last := by rw [hRp_last_eq, ← hR1_l]; exact hnl
      rcases Bool.eq_false_or_eq_true (π[t]'ht).2 with hbt | hbf
      · rcases hRp_true v (hR1_sub_Rp v hv) hv_ne_Rp with ⟨t0, _, ht0_lt, ht0_eq⟩
        have hpeq : π[t]'ht = π[t0]'(by omega) := by rw [ht0_eq]; exact Prod.ext heq hbt
        have := (List.Nodup.getElem_inj_iff hnd).mp hpeq; omega
      · rcases hRp_false v (hR1_sub_Rp v hv) hv_ne_Rp with ⟨t0, _, ht0_lt, ht0_eq⟩
        have hpeq : π[t]'ht = π[t0]'(by omega) := by rw [ht0_eq]; exact Prod.ext heq hbf
        have := (List.Nodup.getElem_inj_iff hnd).mp hpeq; omega
    have hafter_ne_fq : ∀ t (ht : t < π.length), lst < t → π[t]'ht ≠ ((J i).verts[q]'hql, false) := by
      intro t ht hgt heq
      have hpeq : π[t]'ht = π[fst]'hfst_lt := heq.trans (Prod.ext hfst_eq_vq.symm hfst_f.symm)
      have := (List.Nodup.getElem_inj_iff hnd).mp hpeq; omega
    -- Build the switched linkage `J'`!
    let suf := (J i).subpath q ((J i).verts.length - 1)
    have hsuf_p := Path.subpath_isPathIn (hJ_path i) (show q ≤ (J i).verts.length - 1 by omega) (by omega)
    have hj_R1 : R₁.last = suf.first := by rw [hR1_l, Path.subpath_first (by omega) (by omega)]
    let Ji' := R₁.append suf
    let J' := Function.update J i Ji'
    have hJi'_verts : ∀ v, v ∈ Ji'.verts ↔ (v ∈ R₁.verts ∧ v ≠ R₁.last) ∨
        ∃ s, q ≤ s ∧ ∃ hs : s < (J i).verts.length, (J i).verts[s]'hs = v := by
      intro v
      rw [Path.mem_append_verts_iff hR1_p.1 hsuf_p.1 hj_R1]
      rw [Path.mem_subpath_verts_iff (P := J i) (by omega) (by omega)]
      constructor
      · rintro (h1 | ⟨s, hs1, _, hsl, rfl⟩)
        · by_cases hve : v = R₁.last
          · right; exact ⟨q, le_refl _, hql, hR1_l.symm.trans hve.symm⟩
          · left; exact ⟨h1, hve⟩
        · right; exact ⟨s, hs1, hsl, rfl⟩
      · rintro (⟨h1, _⟩ | ⟨s, hs1, hsl, rfl⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨s, hs1, by omega, hsl, rfl⟩
    have hIn_J'_iff : ∀ v, InLinkage J' v ↔
        (InLinkage J v ∧ ∀ s (hs : s < q), v ≠ (J i).verts[s]'(by omega)) ∨ (v ∈ R₁.verts ∧ v ≠ R₁.last) := by
      intro v; constructor
      · rintro ⟨j, hvj⟩
        by_cases hji : j = i
        · subst hji; simp only [J', Function.update_self] at hvj
          rcases (hJi'_verts v).mp hvj with h1 | ⟨s, hs1, hsl, rfl⟩
          · exact Or.inr h1
          · left; refine ⟨⟨j, List.getElem_mem hsl⟩, fun s' hs' heq => ?_⟩
            have := (List.Nodup.getElem_inj_iff (hJ_path j).2.1).mp heq; omega
        · simp only [J', Function.update_of_ne hji] at hvj
          left; refine ⟨⟨j, hvj⟩, fun s' _ heq => hJ_disj j i hji v hvj (heq ▸ List.getElem_mem _)⟩
      · rintro (⟨⟨j, hvj⟩, hnot⟩ | ⟨hvR, hnl⟩)
        · by_cases hji : j = i
          · subst hji; refine ⟨j, ?_⟩; simp only [J', Function.update_self]
            rcases List.mem_iff_getElem.mp hvj with ⟨s, hs, rfl⟩
            have hge : q ≤ s := by
              by_contra hlt'; exact hnot s (by omega) rfl
            exact (hJi'_verts _).mpr (Or.inr ⟨s, hge, hs, rfl⟩)
          · exact ⟨j, by simp only [J', Function.update_of_ne hji]; exact hvj⟩
        · exact ⟨i, by simp only [J', Function.update_self]; exact (hJi'_verts v).mpr (Or.inl ⟨hvR, hnl⟩)⟩
    have hpref_not_J' : ∀ s (hs : s < q), ¬ InLinkage J' ((J i).verts[s]'(by omega)) := by
      intro s hs hin
      rcases (hIn_J'_iff _).mp hin with ⟨_, hnot⟩ | ⟨hvR, hnl⟩
      · exact hnot s hs rfl
      · exact hR1_free _ hvR hnl ⟨i, List.getElem_mem _⟩
    have hafter_in_iff : ∀ t (ht : t < π.length), lst < t →
        (InLinkage J' (π[t]'ht).1 ↔ InLinkage J (π[t]'ht).1) := by
      intro t ht hgt
      rw [hIn_J'_iff]
      constructor
      · rintro (⟨h, _⟩ | ⟨hvR, hnl⟩)
        · exact h
        · exact (hafter_no_R1 t ht hgt _ hvR hnl rfl).elim
      · intro h; exact Or.inl ⟨h, fun s hs => hafter_no_pref t ht hgt s hs⟩
    -- Prove every step `π[t] → π[t + 1]` for `lst ≤ t < π.length - 1` is STILL in `ResArc H J'`!
    have hR1_pos : 0 < R₁.verts.length := List.length_pos_of_ne_nil hR1_p.1
    have hsuf_pos : 0 < suf.verts.length := List.length_pos_of_ne_nil hsuf_p.1
    have hEL1 : R₁.edges.length + 1 = R₁.verts.length := hR1_p.2.2.1
    have hlen_suf : suf.verts.length = (J i).verts.length - 1 - q + 1 :=
      Path.subpath_verts_length (J i) q ((J i).verts.length - 1)
    have hlen_Ji' : Ji'.verts.length = R₁.verts.length + suf.verts.length - 1 :=
      path_append_verts_length R₁ suf hR1_pos hsuf_pos
    have hstep_after : ∀ t (ht : t + 1 < π.length), lst ≤ t →
        ResArc H J' (π[t]'(by omega)) (π[t + 1]'ht) := by
      intro t ht hge
      have hst := hsteps t ht
      by_cases hteq : t = lst
      · subst hteq
        have h1_not_r : (π[lst + 1]'ht).1 ≠ (J i).verts[r]'(by omega) :=
          hafter_no_pref (lst + 1) ht (by omega) r hr_lt
        rw [hlst_eq] at hst ⊢
        rcases hst with ⟨ha, _, _, _⟩ | ⟨_, _, hv, _⟩ | ⟨_, hb, hadj, _⟩ | ⟨ha, _, _⟩
        · simp at ha
        · exact (h1_not_r hv.symm).elim
        · right; right; left
          refine ⟨rfl, hb, hadj, fun ⟨j, s, hs, h1, _⟩ => by
            dsimp only at h1; exact hpref_not_J' r hr_lt ⟨j, h1 ▸ List.getElem_mem _⟩⟩
        · simp at ha
      · have ht_gt : lst < t := by omega
        have hin1 := hafter_in_iff t (by omega) ht_gt
        have hin2 := hafter_in_iff (t + 1) ht (by omega)
        rcases hst with ⟨ha, hb, hv, hni⟩ | ⟨ha, hb, hv, hi'⟩ | ⟨ha, hb, hadj, hns⟩ | ⟨ha, hb, j, s, hs, h1, h2⟩
        · exact Or.inl ⟨ha, hb, hv, by rwa [hin1]⟩
        · exact Or.inr (Or.inl ⟨ha, hb, hv, by rwa [hin1]⟩)
        · right; right; left
          refine ⟨ha, hb, hadj, ?_⟩
          rintro ⟨j, s, hs, h1, h2⟩
          by_cases hji : j = i
          · subst hji
            simp only [J', Function.update_self] at hs h1 h2
            -- `Ji' = R₁.append suf`: split `s < R₁.edges.length` vs `R₁.edges.length ≤ s`!
            by_cases hs1 : s < R₁.edges.length
            · have hv_eq : Ji'.verts[s]'(by omega) = R₁.verts[s]'(by omega) :=
                List.getElem_append_left (by omega)
              have hne_last : R₁.verts[s]'(by omega) ≠ R₁.last := by
                intro h; unfold Path.last at h
                rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
                have := (List.Nodup.getElem_inj_iff hR1_p.2.1).mp h; omega
              exact hafter_no_R1 t (by omega) ht_gt _ (List.getElem_mem _) hne_last (h1.symm.trans hv_eq)
            · have hge1 : R₁.edges.length ≤ s := by omega
              have hs_suf : s - R₁.edges.length + 1 < suf.verts.length := by omega
              have h1' : (J j).verts[q + (s - R₁.edges.length)]'(by omega) = (π[t]'(by omega)).1 := by
                have hv_s := path_append_verts_getElem_right hEL1 hj_R1 (k := s - R₁.edges.length) (by omega)
                have hsub_eq := Path.subpath_verts_getElem (P := J j) (lo := q) (hi := (J j).verts.length - 1)
                  (d := s - R₁.edges.length) (by omega) (by omega)
                have hidx2 : Ji'.verts[R₁.edges.length + (s - R₁.edges.length)]'(by omega) =
                    Ji'.verts[s]'(by omega) := by congr 1; omega
                rw [← hsub_eq]; exact hv_s.symm.trans (hidx2.trans h1)
              have h2' : (J j).verts[q + (s - R₁.edges.length) + 1]'(by omega) = (π[t + 1]'ht).1 := by
                have hv_s := path_append_verts_getElem_right hEL1 hj_R1 (k := s - R₁.edges.length + 1) hs_suf
                have hsub_eq := Path.subpath_verts_getElem (P := J j) (lo := q) (hi := (J j).verts.length - 1)
                  (d := s - R₁.edges.length + 1) (by omega) (by omega)
                have hidx1 : (J j).verts[q + (s - R₁.edges.length) + 1]'(by omega) =
                    (J j).verts[q + (s - R₁.edges.length + 1)]'(by omega) := by congr 1
                have hidx2 : Ji'.verts[R₁.edges.length + (s - R₁.edges.length + 1)]'(by omega) =
                    Ji'.verts[s + 1]'(by omega) := by congr 1; omega
                rw [hidx1, ← hsub_eq]; exact hv_s.symm.trans (hidx2.trans h2)
              exact hns ⟨j, q + (s - R₁.edges.length), by omega, h1', h2'⟩
          · simp only [J', Function.update_of_ne hji] at hs h1 h2
            exact hns ⟨j, s, hs, h1, h2⟩
        · right; right; right
          refine ⟨ha, hb, ?_⟩
          by_cases hji : j = i
          · subst hji
            have hs_ge : q ≤ s := by
              by_contra hlt'; exact hafter_no_pref (t + 1) ht (by omega) s (by omega) h1.symm
            refine ⟨j, R₁.edges.length + (s - q), ?_, ?_, ?_⟩
            · simp only [J', Function.update_self]; omega
            · simp only [J', Function.update_self]
              have hv_s := path_append_verts_getElem_right hEL1 hj_R1 (k := s - q) (by omega)
              have hsub_eq := Path.subpath_verts_getElem (P := J j) (lo := q) (hi := (J j).verts.length - 1)
                (d := s - q) (by omega) (by omega)
              have hidx : (J j).verts[q + (s - q)]'(by omega) = (J j).verts[s]'(by omega) := by congr 1; omega
              exact hv_s.trans (hsub_eq.trans (hidx.trans h1))
            · simp only [J', Function.update_self]
              have hv_s := path_append_verts_getElem_right hEL1 hj_R1 (k := s - q + 1) (by omega)
              have hsub_eq := Path.subpath_verts_getElem (P := J j) (lo := q) (hi := (J j).verts.length - 1)
                (d := s - q + 1) (by omega) (by omega)
              have hidx1 : Ji'.verts[R₁.edges.length + (s - q) + 1]'(by omega) =
                  Ji'.verts[R₁.edges.length + (s - q + 1)]'(by omega) := by congr 1
              have hidx2 : (J j).verts[q + (s - q + 1)]'(by omega) = (J j).verts[s + 1]'(by omega) := by congr 1; omega
              exact hidx1.trans (hv_s.trans (hsub_eq.trans (hidx2.trans h2)))
          · exact ⟨j, s, by simp only [J', Function.update_of_ne hji]; exact hs,
              by simp only [J', Function.update_of_ne hji]; exact h1,
              by simp only [J', Function.update_of_ne hji]; exact h2⟩
    obtain ⟨π', hπ'_res, hhit_lt⟩ := resPath_build_switched H J J' X Y π i q hq0 hql r hr_lt
      fst hfst_lt hfst_in lst hlst_lt (by omega) hlst_eq hlst_lt_last
      hJ_path hJ_X ⟨hpos, hnd, h0f, h0X, h0J, hlt, hlY, hlJ, hsteps⟩
      hpref_not_J' hafter_no_pref hafter_in_iff hstep_after
    exact ⟨i, q, hq0, hql, R₁, π', hR1_p, by rw [hR1_f]; exact hsX_X, hR1_l,
      hR1_free, hR1_notX, hR1_notY, hπ'_res, hhit_lt⟩

end

end MinorDecomp

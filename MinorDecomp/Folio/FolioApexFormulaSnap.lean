/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Folio.FolioApexFormulaSat
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Linked-Bag and FLPSZ Snapshot Semantics (`FolioApexFormulaSnap`)

This file proves the exact MSO₂ satisfaction equivalences for the two deepest subformulas of
the apex-or-folio step's dynamic query (`MinorDecomp/Folio/FolioApexFormulaDefs.lean`):

1. **`sat_linkedBag4Form`:** `linkedBag4Form` holds on `(Comp, Z, c0, c1, c2, c3)` if and only if
   `Z ⊆ Comp` and `IsLinkedBag W.compassSociety.graph W.compassSociety.sites.toFinset Z 4`.
2. **Workspace left/right frame cells (`wsFrameLRCells_spec`):** `wsFrameLRCells` lists every
   left/right cell of `Frame[ℓ]` (`ℓ < q`) in strictly increasing `Workspace.frameLt q ℓ` order.
3. **Combinatorial snapshot patterns (`FolioApexSnapPattern`):**
   - `hasAmbientBool_iff`: exact equivalence between `pat.hasAmbientBool M = true` and existence
     of an ambient root-free graph `H` (`|E(H)| + is(H) ≤ M`) admitting `H' ∈ sd^η(H)`.
   - `sat_snapRealizableForm`: exact equivalence between `snapRealizableForm` and
     `I.IsRealizable W_ws ℓ η σ` for every valid pattern `pat ∈ allValidSnapPatterns`.
   - `sat_stampDisj_iff`: exact equivalence between the stamp-comparison disjunction of
     `blockStampBody` and `∃ s, I.IsRedundantStamp W_ws lam η μ s ∧ z ∈ W_ws.cell (q - 1 - (lam * s - 1)) (q - 1 - (lam * s - 1))`.
-/

namespace MinorDecomp

open Dyn

namespace FolioApexMso

/-! ## Section 1: Exact 4-linked bag semantics (`sat_linkedBag4Form`) -/

private lemma connected_to_path {G : SimpleGraph ℕ} {K : Finset ℕ}
    (hconn : (G.induce (K : Set ℕ)).Connected) {a b : ℕ} (ha : a ∈ K) (hb : b ∈ K) :
    ∃ w : G.Walk a b, w.IsPath ∧ ∀ x ∈ w.support, x ∈ K := by
  obtain ⟨p⟩ := hconn.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  let q := (p.map (SimpleGraph.Embedding.induce (K : Set ℕ)).toHom).toPath
  refine ⟨q.1, q.2, fun x hx => ?_⟩
  have h1 : x ∈ (p.map (SimpleGraph.Embedding.induce (K : Set ℕ)).toHom).support :=
    SimpleGraph.Walk.support_toPath_subset_support _ hx
  rw [SimpleGraph.Walk.support_map, List.mem_map] at h1
  obtain ⟨y, _, rfl⟩ := h1; exact y.2

private lemma walk_support_connected {G : SimpleGraph ℕ} {a b : ℕ} (w : G.Walk a b) :
    (G.induce (w.support.toFinset : Set ℕ)).Connected := by
  classical
  have ha : a ∈ w.support.toFinset := List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support w)
  have hreach : ∀ {s t : ℕ} (p : G.Walk s t), (∀ x ∈ p.support, x ∈ w.support.toFinset) →
      ∀ (hs : s ∈ w.support.toFinset) (x : (w.support.toFinset : Set ℕ)), x.1 ∈ p.support →
        (G.induce (w.support.toFinset : Set ℕ)).Reachable ⟨s, hs⟩ x := by
    intro s t p
    induction p with
    | @nil s => intro _ hs x hx; simp at hx; rw [show x = ⟨s, hs⟩ from Subtype.ext hx]
    | @cons u v _ huv _ ih =>
      intro hp hu x hx
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with hxu | hxr
      · rw [show x = ⟨u, hu⟩ from Subtype.ext hxu]
      · have hv : v ∈ w.support.toFinset := hp v (by simp)
        exact (show (G.induce _).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv).reachable.trans
          (ih (fun z hz => hp z (List.mem_cons_of_mem _ hz)) hv x hxr)
  refine { nonempty := ⟨⟨a, ha⟩⟩, preconnected := fun x y => ?_ }
  exact (hreach w (fun z hz => List.mem_toFinset.mpr hz) ha x (List.mem_toFinset.mp x.2)).symm.trans
    (hreach w (fun z hz => List.mem_toFinset.mpr hz) ha y (List.mem_toFinset.mp y.2))

private lemma walk_lift_compass {numColors : ℕ} {C : ColoredGraph numColors} {G_clean : Graph} {h r : ℕ}
    (W : Wall G_clean h r) {K : Finset ℕ} (hKC : ∀ x ∈ K, x ∈ W.compassVerts)
    (hAdj : ∀ x, x ∈ W.compassVerts → ∀ y, y ∈ W.compassVerts →
      (C.adj.Adj x y ↔ W.compassGraph.adj.Adj x y))
    {a b : ℕ} (w : C.adj.Walk a b) (hw : ∀ x ∈ w.support, x ∈ K) :
    ∃ w' : W.compassGraph.adj.Walk a b, w'.support = w.support := by
  induction w with
  | nil => exact ⟨.nil, rfl⟩
  | @cons u v _ huv rest ih =>
    have hu : u ∈ K := hw u (by simp)
    have hv : v ∈ K := hw v (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
    have huv' : W.compassGraph.adj.Adj u v := (hAdj u (hKC u hu) v (hKC v hv)).mp huv
    obtain ⟨w', hw'⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    exact ⟨.cons huv' w', by simp [hw']⟩

private lemma walk_to_C_compass {numColors : ℕ} {C : ColoredGraph numColors} {G_clean : Graph} {h r : ℕ}
    (W : Wall G_clean h r)
    (hAdj : ∀ x, x ∈ W.compassVerts → ∀ y, y ∈ W.compassVerts →
      (C.adj.Adj x y ↔ W.compassGraph.adj.Adj x y))
    {a b : ℕ} (w : W.compassGraph.adj.Walk a b) (ha : a ∈ W.compassVerts) :
    (∀ x ∈ w.support, x ∈ W.compassVerts) ∧ ∃ w' : C.adj.Walk a b, w'.support = w.support := by
  have hedge_mem : ∀ {u v}, W.compassGraph.adj.Adj u v → u ∈ W.compassVerts ∧ v ∈ W.compassVerts := by
    intro u v ⟨_, e, he, hj⟩
    rw [W.compassGraph_edge_mem_iff] at he
    obtain ⟨_, _, h1, h2⟩ := he
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩
  induction w with
  | nil => exact ⟨fun x hx => by simp at hx; exact hx ▸ ha, .nil, rfl⟩
  | @cons u v _ huv rest ih =>
    obtain ⟨huC, hvC⟩ := hedge_mem huv
    obtain ⟨hsup, w', hw'⟩ := ih hvC
    refine ⟨fun x hx => by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hr; exact huC; exact hsup x hr,
      .cons ((hAdj u huC v hvC).mpr huv) w', by simp [hw']⟩

open Classical in
private lemma sat_wrapEx {numColors : ℕ} {C : ColoredGraph numColors} :
    ∀ (ks : List ℕ) (env : MSO2Formula.Env) (φ : MSO2Formula numColors),
      ks.Nodup →
      ((linkKToCorners.wrapEx ks φ).Sat C env ↔
        ∃ f : Fin ks.length → Finset ℕ, (∀ i, f i ⊆ Finset.range C.n) ∧
          φ.Sat C { env with vsEnv := fun v =>
            if h : (∃ (i : Fin ks.length), ks[i.1]'i.2 = v) then f h.choose else env.vsEnv v })
  | [], env, φ, _ => by
    simp only [linkKToCorners.wrapEx]
    constructor
    · intro h; refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
      convert h using 2; funext v; simp
    · rintro ⟨_, _, h⟩; convert h using 2; funext v; simp
  | k :: tl, env, φ, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [linkKToCorners.wrapEx, MSO2Formula.Sat, sat_wrapEx tl _ φ hnd.2]
    constructor
    · rintro ⟨S, hS, f, hf, hsat⟩
      let g : Fin (tl.length + 1) → Finset ℕ := fun i =>
        if h : i.1 = 0 then S else f ⟨i.1 - 1, by wr_omega⟩
      refine ⟨g, fun i => by dsimp only [g]; split_ifs; exact hS; exact hf _, ?_⟩
      convert hsat using 2
      funext v
      by_cases hvk : v = k
      · subst hvk
        have hex : ∃ i : Fin (v :: tl).length, (v :: tl)[i.1]'i.2 = v := ⟨⟨0, by simp⟩, rfl⟩
        have hno : ¬ ∃ i : Fin tl.length, tl[i.1]'i.2 = v := fun ⟨i, hi⟩ => hnd.1 (hi ▸ List.getElem_mem i.2)
        rw [dite_eq_left_of_eq_true (eq_true hex), dite_eq_right_of_eq_false (eq_false hno), Function.update_self]
        have hch0 : hex.choose.1 = 0 := by
          by_contra hne
          obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
          have h1 := hex.choose_spec
          have hj_lt : j < tl.length := by have := hex.choose.2; simp [hj] at this; exact this
          have hmem : tl[j]'hj_lt = v := by
            have hget : (v :: tl)[j + 1]'(by simp; wr_omega) = tl[j]'hj_lt := List.getElem_cons_succ _ _ _ _
            rw [← hget]; simpa [hj] using h1
          exact hnd.1 (hmem ▸ List.getElem_mem hj_lt)
        dsimp only [g]
        rw [dite_eq_left_of_eq_true (eq_true hch0)]
      · by_cases htl : ∃ i : Fin tl.length, tl[i.1]'i.2 = v
        · have hex : ∃ i : Fin (k :: tl).length, (k :: tl)[i.1]'i.2 = v :=
            ⟨⟨htl.choose.1 + 1, by simp⟩, htl.choose_spec⟩
          rw [dite_eq_left_of_eq_true (eq_true hex), dite_eq_left_of_eq_true (eq_true htl)]
          have hne0 : hex.choose.1 ≠ 0 := fun h0 => hvk (by simpa [h0] using hex.choose_spec.symm)
          dsimp only [g]
          rw [dite_eq_right_of_eq_false (eq_false hne0)]
          obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne0
          have hj_lt : j < tl.length := by have := hex.choose.2; simp [hj] at this; exact this
          have h1' : tl[j]'hj_lt = v := by
            have hget : (k :: tl)[j + 1]'(by simp; wr_omega) = tl[j]'hj_lt := List.getElem_cons_succ _ _ _ _
            rw [← hget]; simpa [hj] using hex.choose_spec
          have hidx : (⟨hex.choose.1 - 1, by have := hex.choose.2; simp at this; wr_omega⟩ : Fin tl.length) = htl.choose := by
            apply Fin.ext
            have := (List.Nodup.getElem_inj_iff hnd.2).mp (h1'.trans htl.choose_spec.symm)
            dsimp; wr_omega
          rw [hidx]
        · have hno : ¬ ∃ i : Fin (k :: tl).length, (k :: tl)[i.1]'i.2 = v := by
            rintro ⟨⟨i, hi⟩, hEq⟩
            cases i with
            | zero => exact hvk hEq.symm
            | succ j => exact htl ⟨⟨j, by simpa using hi⟩, hEq⟩
          rw [dite_eq_right_of_eq_false (eq_false hno), dite_eq_right_of_eq_false (eq_false htl), Function.update_of_ne hvk]
    · rintro ⟨g, hg, hsat⟩
      refine ⟨g ⟨0, by simp⟩, hg _, fun i => g ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩, fun i => hg _, ?_⟩
      convert hsat using 2
      funext v
      by_cases hvk : v = k
      · subst hvk
        have hex : ∃ i : Fin (v :: tl).length, (v :: tl)[i.1]'i.2 = v := ⟨⟨0, by simp⟩, rfl⟩
        have hno : ¬ ∃ i : Fin tl.length, tl[i.1]'i.2 = v := fun ⟨i, hi⟩ => hnd.1 (hi ▸ List.getElem_mem i.2)
        rw [dite_eq_right_of_eq_false (eq_false hno), dite_eq_left_of_eq_true (eq_true hex), Function.update_self]
        have hch0 : hex.choose = ⟨0, by simp⟩ := by
          apply Fin.ext
          by_contra hne
          obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
          have hj_lt : j < tl.length := by have := hex.choose.2; simp [hj] at this; exact this
          have hmem : tl[j]'hj_lt = v := by
            have hget : (v :: tl)[j + 1]'(by simp; wr_omega) = tl[j]'hj_lt := List.getElem_cons_succ _ _ _ _
            rw [← hget]; simpa [hj] using hex.choose_spec
          exact hnd.1 (hmem ▸ List.getElem_mem hj_lt)
        rw [hch0]
      · by_cases htl : ∃ i : Fin tl.length, tl[i.1]'i.2 = v
        · have hex : ∃ i : Fin (k :: tl).length, (k :: tl)[i.1]'i.2 = v :=
            ⟨⟨htl.choose.1 + 1, by simp⟩, htl.choose_spec⟩
          rw [dite_eq_left_of_eq_true (eq_true htl), dite_eq_left_of_eq_true (eq_true hex)]
          have hne0 : hex.choose.1 ≠ 0 := fun h0 => hvk (by simpa [h0] using hex.choose_spec.symm)
          obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne0
          have hj_lt : j < tl.length := by have := hex.choose.2; simp [hj] at this; exact this
          have h1' : tl[j]'hj_lt = v := by
            have hget : (k :: tl)[j + 1]'(by simp; wr_omega) = tl[j]'hj_lt := List.getElem_cons_succ _ _ _ _
            rw [← hget]; simpa [hj] using hex.choose_spec
          have hidx : (⟨htl.choose.1 + 1, Nat.add_lt_add_right htl.choose.2 1⟩ : Fin (k :: tl).length) = hex.choose := by
            apply Fin.ext
            have := (List.Nodup.getElem_inj_iff hnd.2).mp (htl.choose_spec.trans h1'.symm)
            dsimp; wr_omega
          change g ⟨htl.choose.1 + 1, _⟩ = g hex.choose
          rw [hidx]
        · have hno : ¬ ∃ i : Fin (k :: tl).length, (k :: tl)[i.1]'i.2 = v := by
            rintro ⟨⟨i, hi⟩, hEq⟩
            cases i with
            | zero => exact hvk hEq.symm
            | succ j => exact htl ⟨⟨j, by simpa using hi⟩, hEq⟩
          rw [dite_eq_right_of_eq_false (eq_false htl), dite_eq_right_of_eq_false (eq_false hno), Function.update_of_ne hvk]

private lemma sat_linkKToCorners {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {G_clean : Graph} {h r : ℕ} (W : Wall G_clean h r)
    {vt₁ vt₂ vst₀ vst₁ vst₂ vst₃ vst₄ vsComp c0 c1 c2 c3 : ℕ} {zs : List ℕ}
    (h12 : vt₁ ≠ vt₂)
    (hvs_nd : ([vst₀, vst₁, vst₂, vst₃, vst₄, vsComp] : List ℕ).Nodup)
    (hc_nd : ([c0, c1, c2, c3] : List ℕ).Nodup)
    (hComp_eq : ∀ x, x ∈ env.vsEnv vsComp ↔ x ∈ W.compassVerts)
    (hComp_sub : env.vsEnv vsComp ⊆ Finset.range C.n)
    (hAdj_eq : ∀ x ∈ env.vsEnv vsComp, ∀ y ∈ env.vsEnv vsComp,
      C.adj.Adj x y ↔ W.compassGraph.adj.Adj x y)
    (hc0 : env.vEnv c0 = W.corner 0) (hc1 : env.vEnv c1 = W.corner 1)
    (hc2 : env.vEnv c2 = W.corner 2) (hc3 : env.vEnv c3 = W.corner 3)
    (hcorners_nd : W.cornerList.Nodup)
    (hzs_pos : 1 ≤ zs.length) (hzs_le : zs.length ≤ 4)
    (hzs_mem : ∀ z ∈ zs, env.vEnv z ∈ env.vsEnv vsComp)
    (hzs_inj : (zs.map env.vEnv).Nodup) :
    (linkKToCorners vt₁ vt₂ vst₀ vst₁ vst₂ vst₃ vst₄ vsComp [c0, c1, c2, c3] zs).Sat C env ↔
      W.compassGraph.HasDisjointPaths (zs.map env.vEnv).toFinset W.cornerList.toFinset zs.length := by
  classical
  let corners := [c0, c1, c2, c3]
  let ks := [vst₀, vst₁, vst₂, vst₃].take zs.length
  have hks_len : ks.length = zs.length := by simp [ks, Nat.min_eq_left hzs_le]
  have hks_nd : ks.Nodup := (hvs_nd.sublist (List.sublist_append_left [vst₀, vst₁, vst₂, vst₃] [vst₄, vsComp])).take
  have hks_ne_C : ∀ x ∈ ks, x ≠ vsComp := fun x hx heq => by
    have hx4 : x ∈ [vst₀, vst₁, vst₂, vst₃] := List.mem_of_mem_take hx
    subst heq
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hvs_nd hx4
    tauto
  have hks_ne_4 : ∀ x ∈ ks, x ≠ vst₄ := fun x hx heq => by
    have hx4 : x ∈ [vst₀, vst₁, vst₂, vst₃] := List.mem_of_mem_take hx
    subst heq
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hvs_nd hx4
    tauto
  have hAdj_W : ∀ x, x ∈ W.compassVerts → ∀ y, y ∈ W.compassVerts →
      (C.adj.Adj x y ↔ W.compassGraph.adj.Adj x y) := fun x hx y hy =>
    hAdj_eq x ((hComp_eq x).mpr hx) y ((hComp_eq y).mpr hy)
  have hcor_val : ∀ c ∈ corners, env.vEnv c ∈ W.cornerList := fun c hc => by
    simp only [corners, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> simp [Wall.cornerList, hc0, hc1, hc2, hc3]
  have hcor_inj : ∀ a ∈ corners, ∀ b ∈ corners, env.vEnv a = env.vEnv b → a = b := by
    intro a ha b hb heq
    simp only [corners, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    simp only [Wall.cornerList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hcorners_nd
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      (try rfl) <;> (try rw [hc0] at heq) <;> (try rw [hc1] at heq) <;> (try rw [hc2] at heq) <;> (try rw [hc3] at heq) <;> tauto
  have hcor_surj : ∀ w ∈ W.cornerList, ∃ c ∈ corners, env.vEnv c = w := fun w hw => by
    simp only [Wall.cornerList, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨c0, by simp [corners], hc0⟩
    · exact ⟨c1, by simp [corners], hc1⟩
    · exact ⟨c2, by simp [corners], hc2⟩
    · exact ⟨c3, by simp [corners], hc3⟩
  -- Characterize membership in `permDisj`: lists of length `zs.length` of distinct elements of `corners`!
  let permDisj : List (List ℕ) :=
    match zs.length with
    | 1 => corners.map fun c => [c]
    | 2 => corners.flatMap fun c1 =>
             (corners.filter (· ≠ c1)).map fun c2 => [c1, c2]
    | 3 => corners.flatMap fun c1 =>
             (corners.filter (· ≠ c1)).flatMap fun c2 =>
               (corners.filter fun c3 => c3 ≠ c1 && c3 ≠ c2).map fun c3 => [c1, c2, c3]
    | 4 => corners.flatMap fun c1 =>
             (corners.filter (· ≠ c1)).flatMap fun c2 =>
               (corners.filter fun c3 => c3 ≠ c1 && c3 ≠ c2).flatMap fun c3 =>
                 (corners.filter fun c4 => c4 ≠ c1 && c4 ≠ c2 && c4 ≠ c3).map fun c4 => [c1, c2, c3, c4]
    | _ => [[]]
  have hperm_iff : ∀ cs : List ℕ, cs ∈ permDisj ↔ cs.length = zs.length ∧ cs.Nodup ∧ ∀ c ∈ cs, c ∈ corners := by
    intro cs
    match hlen : zs.length with
    | 0 => wr_omega
    | 1 =>
      simp only [permDisj, hlen, List.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨rfl, List.nodup_singleton a, by simpa using ha⟩
      · rintro ⟨hl, _, hsub⟩
        match cs, hl with
        | [a], _ => exact ⟨a, hsub a (by simp), rfl⟩
    | 2 =>
      simp only [permDisj, hlen, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨a, ha, b, ⟨hb, hba⟩, rfl⟩
        refine ⟨rfl, by simp [Ne.symm hba], fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption⟩
      · rintro ⟨hl, hnd, hsub⟩
        match cs, hl with
        | [a, b], _ =>
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true] at hnd
          exact ⟨a, hsub a (by simp), b, ⟨hsub b (by simp), Ne.symm hnd⟩, rfl⟩
    | 3 =>
      simp only [permDisj, hlen, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨a, ha, b, ⟨hb, hba⟩, c, ⟨hc, hca, hcb⟩, rfl⟩
        refine ⟨rfl, by simp [Ne.symm hba, Ne.symm hca, Ne.symm hcb],
          fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> assumption⟩
      · rintro ⟨hl, hnd, hsub⟩
        match cs, hl with
        | [a, b, c], _ =>
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
          exact ⟨a, hsub a (by simp), b, ⟨hsub b (by simp), Ne.symm hnd.1.1⟩,
            c, ⟨hsub c (by simp), Ne.symm hnd.1.2, Ne.symm hnd.2⟩, rfl⟩
    | 4 =>
      simp only [permDisj, hlen, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨a, ha, b, ⟨hb, hba⟩, c, ⟨hc, hca, hcb⟩, d, ⟨hd, ⟨hda, hdb⟩, hdc⟩, rfl⟩
        refine ⟨rfl, by simp [Ne.symm hba, Ne.symm hca, Ne.symm hcb, Ne.symm hda, Ne.symm hdb, Ne.symm hdc],
          fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption⟩
      · rintro ⟨hl, hnd, hsub⟩
        match cs, hl with
        | [a, b, c, d], _ =>
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
          exact ⟨a, hsub a (by simp), b, ⟨hsub b (by simp), Ne.symm hnd.1.1⟩,
            c, ⟨hsub c (by simp), Ne.symm hnd.1.2.1, Ne.symm hnd.2.1.1⟩,
            d, ⟨hsub d (by simp), ⟨Ne.symm hnd.1.2.2, Ne.symm hnd.2.1.2⟩, Ne.symm hnd.2.2⟩, rfl⟩
    | n + 5 => wr_omega
  unfold linkKToCorners
  dsimp only
  change (linkKToCorners.wrapEx ks _).Sat C env ↔ _
  rw [sat_wrapEx ks env _ hks_nd]
  have henv_get : ∀ (f : Fin ks.length → Finset ℕ) (i : Fin ks.length),
      (if h : ∃ j : Fin ks.length, ks[j.1]'j.2 = ks[i.1]'i.2 then f h.choose else env.vsEnv (ks[i.1]'i.2)) = f i := by
    intro f i
    have hex : ∃ j : Fin ks.length, ks[j.1]'j.2 = ks[i.1]'i.2 := ⟨i, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact congrArg f (Fin.ext ((List.Nodup.getElem_inj_iff hks_nd).mp hex.choose_spec))
  have henv_C : ∀ (f : Fin ks.length → Finset ℕ),
      (if h : ∃ j : Fin ks.length, ks[j.1]'j.2 = vsComp then f h.choose else env.vsEnv vsComp) = env.vsEnv vsComp := by
    intro f
    have hno : ¬ ∃ j : Fin ks.length, ks[j.1]'j.2 = vsComp := fun ⟨j, hj⟩ => hks_ne_C _ (List.getElem_mem j.2) hj
    rw [dite_eq_right_of_eq_false (eq_false hno)]
  have hks_def : List.take zs.length [vst₀, vst₁, vst₂, vst₃] = ks := rfl
  constructor
  · rintro ⟨f, hf_sub, h1, h2, h3, h4⟩
    simp only [hks_def, sat_conj', sat_disj, List.mem_map, List.mem_flatMap, List.mem_range] at h1 h2 h3 h4
    obtain ⟨_, ⟨cs, hcs_perm, rfl⟩, hcs_mem⟩ := h4
    obtain ⟨hcs_len, hcs_nd, hcs_cor⟩ := (hperm_iff cs).mp hcs_perm
    rw [sat_conj'] at hcs_mem
    have hf_comp : ∀ i : Fin ks.length, f i ⊆ env.vsEnv vsComp := fun i => by
      have hi := h1 _ ⟨ks[i.1]'i.2, List.getElem_mem i.2, rfl⟩
      have hsub := hi.1
      rw [sat_vSubsetAt (by dsimp only; rw [henv_get f i]; exact hf_sub i)] at hsub
      dsimp only at hsub
      rw [henv_get f i, henv_C f] at hsub
      exact hsub
    have hf_conn : ∀ i : Fin ks.length, (C.adj.induce (f i : Set ℕ)).Connected := fun i => by
      have hi := h1 _ ⟨ks[i.1]'i.2, List.getElem_mem i.2, rfl⟩
      have hcn := hi.2
      rw [sat_vConnectedAt h12 (hks_ne_4 _ (List.getElem_mem i.2)).symm (by dsimp only; rw [henv_get f i]; exact hf_sub i)] at hcn
      dsimp only at hcn
      rw [henv_get f i] at hcn
      exact hcn
    have hf_disj : ∀ i j : Fin ks.length, i ≠ j → Disjoint (f i) (f j) := by
      intro i j hij
      suffices ∀ a b : Fin ks.length, a.1 < b.1 → Disjoint (f a) (f b) by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact this i j hlt
        · exact (this j i hgt).symm
      intro a b hab
      have hd := h2 (vDisjointAt vt₁ (ks.getD a.1 0) (ks.getD b.1 0))
        ⟨a.1, a.2, b.1 - a.1 - 1, by wr_omega, by simp [show a.1 + 1 + (b.1 - a.1 - 1) = b.1 by wr_omega]⟩
      rw [List.getD_eq_getElem _ _ a.2, List.getD_eq_getElem _ _ b.2] at hd
      rw [sat_vDisjointAt (by dsimp only; rw [henv_get f a]; exact hf_sub a)] at hd
      dsimp only at hd
      rw [henv_get f a, henv_get f b] at hd
      exact hd
    have hpath_i : ∀ i : Fin zs.length,
        ∃ P : W.compassGraph.XYPath (zs.map env.vEnv).toFinset W.cornerList.toFinset,
          ∀ x ∈ P.walk.support, x ∈ f ⟨i.1, hks_len.symm ▸ i.2⟩ := by
      intro i
      let idx : Fin ks.length := ⟨i.1, hks_len.symm ▸ i.2⟩
      have hz_in : env.vEnv (zs[i.1]'i.2) ∈ f idx := by
        have hm := h3 _ ⟨i.1, idx.2, rfl⟩
        dsimp only [MSO2Formula.Sat] at hm
        rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ idx.2, henv_get f idx] at hm
        exact hm
      have hci : i.1 < cs.length := hcs_len.symm ▸ i.2
      have hc_in : env.vEnv (cs[i.1]'hci) ∈ f idx := by
        have hm := hcs_mem _ (List.mem_map.mpr ⟨i.1, List.mem_range.mpr idx.2, rfl⟩)
        dsimp only [MSO2Formula.Sat] at hm
        rw [List.getD_eq_getElem _ _ hci, List.getD_eq_getElem _ _ idx.2, henv_get f idx] at hm
        exact hm
      obtain ⟨wC, hwC_p, hwC_sub⟩ := connected_to_path (hf_conn idx) hz_in hc_in
      obtain ⟨wW, hwW_sup⟩ := walk_lift_compass W (fun x hx => (hComp_eq x).mp (hf_comp idx hx)) hAdj_W wC hwC_sub
      refine ⟨{
        start := env.vEnv (zs[i.1]'i.2)
        finish := env.vEnv (cs[i.1]'hci)
        start_mem := List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem i.2))
        finish_mem := List.mem_toFinset.mpr (hcor_val _ (hcs_cor _ (List.getElem_mem hci)))
        walk := wW
        isPath := by rw [SimpleGraph.Walk.isPath_def, hwW_sup]; exact hwC_p.support_nodup
      }, fun x hx => hwC_sub x (hwW_sup ▸ hx)⟩
    choose P hP using hpath_i
    refine ⟨P, fun i j hij v hv1 hv2 => ?_⟩
    exact Finset.disjoint_left.mp (hf_disj ⟨i.1, hks_len.symm ▸ i.2⟩ ⟨j.1, hks_len.symm ▸ j.2⟩
      (fun h => hij (Fin.ext (congrArg (fun x : Fin ks.length => x.1) h)))) (hP i v hv1) (hP j v hv2)
  · rintro ⟨P, hPdisj⟩
    -- Every `z ∈ zs` appears as `(P j).start` for a unique `j : Fin zs.length`!
    have hcard_S : (zs.map env.vEnv).toFinset.card = zs.length := by
      rw [List.toFinset_card_of_nodup hzs_inj, List.length_map]
    let startFin : Fin zs.length → (zs.map env.vEnv).toFinset := fun j => ⟨(P j).start, (P j).start_mem⟩
    have hstart_inj : Function.Injective startFin := by
      intro i j hij
      by_contra hne
      have heq : (P i).start = (P j).start := congrArg Subtype.val hij
      exact hPdisj i j hne (P i).start (SimpleGraph.Walk.start_mem_support _) (by rw [heq]; exact SimpleGraph.Walk.start_mem_support _)
    have hstart_surj : Function.Surjective startFin :=
      (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by simp [hcard_S]))).mp hstart_inj
    let perm : Fin zs.length → Fin zs.length := fun i =>
      (hstart_surj ⟨env.vEnv (zs[i.1]'i.2), List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem i.2))⟩).choose
    have hperm_start : ∀ i : Fin zs.length, (P (perm i)).start = env.vEnv (zs[i.1]'i.2) := fun i =>
      congrArg Subtype.val (hstart_surj _).choose_spec
    have hperm_inj : Function.Injective perm := by
      intro i j hij
      have h1 : env.vEnv (zs[i.1]'i.2) = env.vEnv (zs[j.1]'j.2) := by
        rw [← hperm_start i, ← hperm_start j, hij]
      have h2 : (zs.map env.vEnv)[i.1]'(by simp [i.2]) = (zs.map env.vEnv)[j.1]'(by simp [j.2]) := by simpa using h1
      exact Fin.ext ((List.Nodup.getElem_inj_iff hzs_inj).mp h2)
    -- Lift each `(P (perm i)).walk` to a connected `K_i ⊆ Comp` in `C`!
    have hwalk_C : ∀ i : Fin zs.length,
        (∀ x ∈ (P (perm i)).walk.support, x ∈ W.compassVerts) ∧
        ∃ w' : C.adj.Walk (P (perm i)).start (P (perm i)).finish, w'.support = (P (perm i)).walk.support := fun i =>
      walk_to_C_compass W hAdj_W (P (perm i)).walk
        ((hComp_eq _).mp (hperm_start i ▸ hzs_mem _ (List.getElem_mem i.2)))
    let f : Fin ks.length → Finset ℕ := fun i => (P (perm ⟨i.1, hks_len ▸ i.2⟩)).walk.support.toFinset
    have hf_comp : ∀ i : Fin ks.length, f i ⊆ env.vsEnv vsComp := fun i x hx =>
      (hComp_eq x).mpr ((hwalk_C ⟨i.1, hks_len ▸ i.2⟩).1 x (List.mem_toFinset.mp hx))
    have hf_sub : ∀ i : Fin ks.length, f i ⊆ Finset.range C.n := fun i => (hf_comp i).trans hComp_sub
    -- Build corner variable list `cs` matching `(P (perm i)).finish`.
    let cOf : Fin zs.length → ℕ := fun i =>
      (hcor_surj (P (perm i)).finish (List.mem_toFinset.mp (P (perm i)).finish_mem)).choose
    have hcOf_spec : ∀ i : Fin zs.length, cOf i ∈ corners ∧ env.vEnv (cOf i) = (P (perm i)).finish := fun i =>
      (hcor_surj (P (perm i)).finish (List.mem_toFinset.mp (P (perm i)).finish_mem)).choose_spec
    let cs : List ℕ := (List.finRange zs.length).map cOf
    have hcs_perm : cs ∈ permDisj := by
      rw [hperm_iff]
      refine ⟨by simp [cs], ?_, fun c hc => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc; exact (hcOf_spec i).1⟩
      refine (List.nodup_finRange zs.length).map_on fun i _ j _ heq => ?_
      by_contra hne
      have hfEq : (P (perm i)).finish = (P (perm j)).finish := by
        rw [← (hcOf_spec i).2, ← (hcOf_spec j).2, heq]
      exact hPdisj (perm i) (perm j) (fun h => hne (hperm_inj h))
        (P (perm i)).finish (SimpleGraph.Walk.end_mem_support _) (by rw [hfEq]; exact SimpleGraph.Walk.end_mem_support _)
    refine ⟨f, hf_sub, ?_, ?_, ?_, ?_⟩
    · rw [sat_conj']; intro φ hφ
      obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hφ
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hK
      let i : Fin ks.length := ⟨idx, hidx⟩
      refine ⟨?_, ?_⟩
      · rw [sat_vSubsetAt (by dsimp only; rw [henv_get f i]; exact hf_sub i)]
        dsimp only; rw [henv_get f i, henv_C f]; exact hf_comp i
      · rw [sat_vConnectedAt h12 (hks_ne_4 _ (List.getElem_mem hidx)).symm (by dsimp only; rw [henv_get f i]; exact hf_sub i)]
        dsimp only; rw [henv_get f i]
        obtain ⟨w', hw'⟩ := (hwalk_C ⟨i.1, hks_len ▸ i.2⟩).2
        have hEq : f i = w'.support.toFinset := by simp [f, hw']
        rw [hEq]; exact walk_support_connected w'
    · rw [sat_conj']; intro φ hφ
      obtain ⟨i, hi, hφ'⟩ := List.mem_flatMap.mp hφ
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hφ'
      rw [List.mem_range] at hi hd
      change i < ks.length at hi
      change d < ks.length - (i + 1) at hd
      let ia : Fin ks.length := ⟨i, hi⟩
      let ib : Fin ks.length := ⟨i + 1 + d, by wr_omega⟩
      rw [List.getD_eq_getElem _ _ ia.2, List.getD_eq_getElem _ _ ib.2]
      rw [sat_vDisjointAt (by dsimp only; rw [henv_get f ia]; exact hf_sub ia)]
      dsimp only; rw [henv_get f ia, henv_get f ib, Finset.disjoint_left]
      intro v hv1 hv2
      exact hPdisj (perm ⟨ia.1, hks_len ▸ ia.2⟩) (perm ⟨ib.1, hks_len ▸ ib.2⟩)
        (fun h => by have := congrArg Fin.val (hperm_inj h); dsimp [ia, ib] at this; wr_omega)
        v (List.mem_toFinset.mp hv1) (List.mem_toFinset.mp hv2)
    · rw [sat_conj']; intro φ hφ
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hφ
      rw [List.mem_range] at hi
      change i < ks.length at hi
      let idx : Fin ks.length := ⟨i, hi⟩
      let iz : Fin zs.length := ⟨i, hks_len ▸ hi⟩
      change env.vEnv (zs.getD i 0) ∈ (if h : ∃ j : Fin ks.length, ks[j.1]'j.2 = ks.getD i 0 then f h.choose else env.vsEnv (ks.getD i 0))
      rw [List.getD_eq_getElem _ _ iz.2, List.getD_eq_getElem _ _ idx.2, henv_get f idx, ← hperm_start iz]
      exact List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support _)
    · rw [sat_disj]
      refine ⟨_, List.mem_map.mpr ⟨cs, hcs_perm, rfl⟩, ?_⟩
      rw [sat_conj']; intro φ hφ
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hφ
      rw [List.mem_range] at hi
      change i < ks.length at hi
      let idx : Fin ks.length := ⟨i, hi⟩
      let iz : Fin zs.length := ⟨i, hks_len ▸ hi⟩
      have hcs_len' : i < cs.length := by simp [cs]; exact iz.2
      have hcs_i : cs.getD i 0 = cOf iz := by
        rw [List.getD_eq_getElem _ _ hcs_len']
        simp [cs, iz]
      change env.vEnv (cs.getD i 0) ∈ (if h : ∃ j : Fin ks.length, ks[j.1]'j.2 = ks.getD i 0 then f h.choose else env.vsEnv (ks.getD i 0))
      rw [hcs_i, List.getD_eq_getElem _ _ idx.2, henv_get f idx, (hcOf_spec iz).2]
      exact List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support _)

/-- **Exact characterization of `linkedBag4Form`:**
`linkedBag4Form` holds on `(Comp, Z, c0, c1, c2, c3)` iff `Z ⊆ Comp` and
`IsLinkedBag W.compassSociety.graph W.compassSociety.sites.toFinset Z 4`. -/
public theorem sat_linkedBag4Form {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {G_clean : Graph} {h r : ℕ} (W : Wall G_clean h r)
    {vt₀ vt₁ vt₂ vt₃ vt₄ vt₅ vst₀ vst₁ vst₂ vst₃ vst₄ vsComp vsZ c0 c1 c2 c3 : ℕ}
    (hv_nd : ([vt₀, vt₁, vt₂, vt₃, vt₄, vt₅, c0, c1, c2, c3] : List ℕ).Nodup)
    (hvs_nd : ([vst₀, vst₁, vst₂, vst₃, vst₄, vsComp, vsZ] : List ℕ).Nodup)
    (hComp_eq : ∀ x, x ∈ env.vsEnv vsComp ↔ x ∈ W.compassVerts)
    (hComp_sub : env.vsEnv vsComp ⊆ Finset.range C.n)
    (hZ_sub_C : env.vsEnv vsZ ⊆ Finset.range C.n)
    (hComp_lt : ∀ x ∈ env.vsEnv vsComp, x < W.compassGraph.n)
    (hAdj_eq : ∀ x ∈ env.vsEnv vsComp, ∀ y ∈ env.vsEnv vsComp,
      C.adj.Adj x y ↔ W.compassGraph.adj.Adj x y)
    (hc0 : env.vEnv c0 = W.corner 0) (hc1 : env.vEnv c1 = W.corner 1)
    (hc2 : env.vEnv c2 = W.corner 2) (hc3 : env.vEnv c3 = W.corner 3)
    (hcorners_nd : W.cornerList.Nodup) :
    (linkedBag4Form vt₀ vt₁ vt₂ vt₃ vt₄ vt₅ vst₀ vst₁ vst₂ vst₃ vst₄ vsComp vsZ c0 c1 c2 c3).Sat C env ↔
      env.vsEnv vsZ ⊆ env.vsEnv vsComp ∧
      IsLinkedBag W.compassSociety.graph W.compassSociety.sites.toFinset (env.vsEnv vsZ) 4 := by
  classical
  have hvs_sub6 : ([vst₀, vst₁, vst₂, vst₃, vst₄, vsComp] : List ℕ).Nodup :=
    hvs_nd.sublist (List.sublist_append_left [vst₀, vst₁, vst₂, vst₃, vst₄, vsComp] [vsZ])
  have hc_nd : ([c0, c1, c2, c3] : List ℕ).Nodup :=
    hv_nd.sublist (List.sublist_append_right [vt₀, vt₁, vt₂, vt₃, vt₄, vt₅] [c0, c1, c2, c3])
  have hne : ∀ {i j : Fin 10}, i ≠ j →
      ([vt₀, vt₁, vt₂, vt₃, vt₄, vt₅, c0, c1, c2, c3] : List ℕ)[i.1]'(by simp [i.2]) ≠
      ([vt₀, vt₁, vt₂, vt₃, vt₄, vt₅, c0, c1, c2, c3] : List ℕ)[j.1]'(by simp [j.2]) :=
    fun hij => fun h => hij (Fin.ext ((List.Nodup.getElem_inj_iff hv_nd).mp h))
  have hneS : ∀ {i j : Fin 7}, i ≠ j →
      ([vst₀, vst₁, vst₂, vst₃, vst₄, vsComp, vsZ] : List ℕ)[i.1]'(by simp [i.2]) ≠
      ([vst₀, vst₁, vst₂, vst₃, vst₄, vsComp, vsZ] : List ℕ)[j.1]'(by simp [j.2]) :=
    fun hij => fun h => hij (Fin.ext ((List.Nodup.getElem_inj_iff hvs_nd).mp h))
  have h45 : vt₄ ≠ vt₅ := hne (by decide : (4 : Fin 10) ≠ 5)
  have hS01 : vst₁ ≠ vst₀ := hneS (by decide : (1 : Fin 7) ≠ 0)
  have hS0C : vst₀ ≠ vsComp := hneS (by decide : (0 : Fin 7) ≠ 5)
  have hS0Z : vst₀ ≠ vsZ := hneS (by decide : (0 : Fin 7) ≠ 6)
  have hu0 : vt₀ ≠ vt₁ := hne (by decide : (0 : Fin 10) ≠ 1)
  have hu02 : vt₀ ≠ vt₂ := hne (by decide : (0 : Fin 10) ≠ 2)
  have hu03 : vt₀ ≠ vt₃ := hne (by decide : (0 : Fin 10) ≠ 3)
  have hu12 : vt₁ ≠ vt₂ := hne (by decide : (1 : Fin 10) ≠ 2)
  have hu13 : vt₁ ≠ vt₃ := hne (by decide : (1 : Fin 10) ≠ 3)
  have hu23 : vt₂ ≠ vt₃ := hne (by decide : (2 : Fin 10) ≠ 3)
  have h40 : vt₄ ≠ vt₀ := hne (by decide : (4 : Fin 10) ≠ 0)
  have h41 : vt₄ ≠ vt₁ := hne (by decide : (4 : Fin 10) ≠ 1)
  have h42 : vt₄ ≠ vt₂ := hne (by decide : (4 : Fin 10) ≠ 2)
  have h43 : vt₄ ≠ vt₃ := hne (by decide : (4 : Fin 10) ≠ 3)
  -- Helper: `threeNbr` ↔ `∀ w < W.compassGraph.n, w ∉ Z → (omittedCompNbrs W.compassGraph Z w).card < 4`
  have h3_iff : ∀ (hZ_comp : env.vsEnv vsZ ⊆ env.vsEnv vsComp),
      (MSO2Formula.neg (.existsVS vst₀
        (.and (vSubsetAt vt₄ vst₀ vsComp)
          (.and (vDisjointAt vt₄ vst₀ vsZ)
            (.and (vConnectedAt vt₄ vt₅ vst₁ vst₀)
              (.existsV vt₀ (.existsV vt₁ (.existsV vt₂ (.existsV vt₃
                (.and (.vMem vt₀ vsZ) (.and (.vMem vt₁ vsZ) (.and (.vMem vt₂ vsZ) (.and (.vMem vt₃ vsZ)
                  (.and (.neg (.vEq vt₀ vt₁)) (.and (.neg (.vEq vt₀ vt₂)) (.and (.neg (.vEq vt₀ vt₃))
                    (.and (.neg (.vEq vt₁ vt₂)) (.and (.neg (.vEq vt₁ vt₃)) (.and (.neg (.vEq vt₂ vt₃))
                      (.and (vAdjSetAt vt₄ vt₀ vst₀) (.and (vAdjSetAt vt₄ vt₁ vst₀)
                        (.and (vAdjSetAt vt₄ vt₂ vst₀) (vAdjSetAt vt₄ vt₃ vst₀))))))))))))))))))))))).Sat C env ↔
      ∀ w < W.compassGraph.n, w ∉ env.vsEnv vsZ → (omittedCompNbrs W.compassGraph (env.vsEnv vsZ) w).card < 4 := by
    intro hZ_comp
    simp only [MSO2Formula.Sat]
    constructor
    · intro hno w hwlt hwnZ
      by_contra hge
      have h4le : 4 ≤ (omittedCompNbrs W.compassGraph (env.vsEnv vsZ) w).card := by wr_omega
      obtain ⟨T4, hT4sub, hT4card⟩ := Finset.exists_subset_card_eq h4le
      have hL : T4.toList.length = 4 := by rw [Finset.length_toList, hT4card]
      have hLnd : T4.toList.Nodup := Finset.nodup_toList T4
      match hLeq : T4.toList, hL with
      | [a0, a1, a2, a3], _ =>
        rw [hLeq] at hLnd
        simp only [List.nodup_cons, List.mem_cons, not_or, List.nodup_nil, and_true] at hLnd
        have ha_mem : ∀ x ∈ ([a0, a1, a2, a3] : List ℕ), x ∈ omittedCompNbrs W.compassGraph (env.vsEnv vsZ) w := fun x hx =>
          hT4sub (Finset.mem_toList.mp (hLeq ▸ hx))
        -- Collect the omitted component `K ⊆ Comp \ Z` containing `w`!
        let K : Finset ℕ := (env.vsEnv vsComp).filter fun x =>
          ∃ hx : x < W.compassGraph.n ∧ x ∉ env.vsEnv vsZ,
            (W.compassGraph.adj.induce {y | y < W.compassGraph.n ∧ y ∉ env.vsEnv vsZ}).Reachable ⟨w, hwlt, hwnZ⟩ ⟨x, hx⟩
        have hKcomp : K ⊆ env.vsEnv vsComp := Finset.filter_subset _ _
        have hKsub : K ⊆ Finset.range C.n := hKcomp.trans hComp_sub
        have hK_iff : ∀ x, x ∈ K ↔ x ∈ env.vsEnv vsComp ∧ ∃ hx : x < W.compassGraph.n ∧ x ∉ env.vsEnv vsZ,
            (W.compassGraph.adj.induce {y | y < W.compassGraph.n ∧ y ∉ env.vsEnv vsZ}).Reachable ⟨w, hwlt, hwnZ⟩ ⟨x, hx⟩ :=
          fun x => by simp [K]
        -- Since `a0 ∈ omittedCompNbrs ... w`, `w` has a path in `compassGraph - Z` to some `u0` adj to `a0`,
        -- so `w ∈ Comp` (either `w = u0` adj to `a0` or first edge of path is in `compassGraph`).
        have ha_spec : ∀ x ∈ ([a0, a1, a2, a3] : List ℕ),
            x ∈ env.vsEnv vsZ ∧ ∃ u ∈ K, C.adj.Adj x u := by
          intro x hx
          obtain ⟨hxZ, u, hu, hreach, hux⟩ := (mem_omittedCompNbrs_iff ⟨hwlt, hwnZ⟩).mp (ha_mem x hx)
          have huC : u ∈ env.vsEnv vsComp := by
            rw [hComp_eq]
            obtain ⟨_, e, he, hj⟩ := hux
            rw [W.compassGraph_edge_mem_iff] at he
            obtain ⟨_, _, h1, h2⟩ := he
            rcases hj with ⟨h, _⟩ | ⟨_, h⟩; exact h ▸ h1; exact h ▸ h2
          have huK : u ∈ K := (hK_iff u).mpr ⟨huC, hu, hreach⟩
          exact ⟨hxZ, u, huK, ((hAdj_eq u huC x (hZ_comp hxZ)).mpr hux).symm⟩
        have hwC : w ∈ env.vsEnv vsComp := by
          obtain ⟨_, u, hu, hreach, hux⟩ := (mem_omittedCompNbrs_iff ⟨hwlt, hwnZ⟩).mp (ha_mem a0 (by simp))
          obtain ⟨p⟩ := hreach
          cases p with
          | nil =>
            rw [hComp_eq]; obtain ⟨_, e, he, hj⟩ := hux
            rw [W.compassGraph_edge_mem_iff] at he; obtain ⟨_, _, h1, h2⟩ := he
            rcases hj with ⟨h, _⟩ | ⟨_, h⟩; exact h ▸ h1; exact h ▸ h2
          | @cons _ v _ hwv _ =>
            rw [hComp_eq]; obtain ⟨_, e, he, hj⟩ := hwv
            rw [W.compassGraph_edge_mem_iff] at he; obtain ⟨_, _, h1, h2⟩ := he
            rcases hj with ⟨h, _⟩ | ⟨_, h⟩
            · dsimp only [Function.Embedding.subtype_apply] at h; exact h ▸ h1
            · dsimp only [Function.Embedding.subtype_apply] at h; exact h ▸ h2
        have hwK : w ∈ K := (hK_iff w).mpr ⟨hwC, ⟨hwlt, hwnZ⟩, SimpleGraph.Reachable.refl _⟩
        have hKconn : (C.adj.induce (K : Set ℕ)).Connected := by
          refine { nonempty := ⟨⟨w, hwK⟩⟩, preconnected := fun x y => ?_ }
          have hreach_K : ∀ z : (K : Set ℕ), (C.adj.induce (K : Set ℕ)).Reachable ⟨w, hwK⟩ z := by
            intro z
            obtain ⟨_, hz, hr⟩ := (hK_iff z.1).mp z.2
            obtain ⟨p⟩ := hr
            suffices ∀ {s t : {y | y < W.compassGraph.n ∧ y ∉ env.vsEnv vsZ}}
                (q : (W.compassGraph.adj.induce _).Walk s t) (hs : s.1 ∈ K),
                (∀ r : {y | y < W.compassGraph.n ∧ y ∉ env.vsEnv vsZ},
                  (W.compassGraph.adj.induce _).Reachable s r → r.1 ∈ env.vsEnv vsComp → r.1 ∈ K) →
                ∀ (ht : t.1 ∈ K), (C.adj.induce (K : Set ℕ)).Reachable ⟨s.1, hs⟩ ⟨t.1, ht⟩ from
              this p hwK (fun r hr hrC => (hK_iff r.1).mpr ⟨hrC, r.2, hr⟩) z.2
            intro s t q
            induction q with
            | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
            | @cons c d _ hcd _ ih =>
              intro hcK hcl htK
              have hdComp : d.1 ∈ env.vsEnv vsComp := by
                rw [hComp_eq]; obtain ⟨_, e, he, hj⟩ := hcd
                rw [W.compassGraph_edge_mem_iff] at he; obtain ⟨_, _, h1, h2⟩ := he
                rcases hj with ⟨_, h⟩ | ⟨h, _⟩
                · dsimp only [Function.Embedding.subtype_apply] at h; exact h ▸ h2
                · dsimp only [Function.Embedding.subtype_apply] at h; exact h ▸ h1
              have hdK : d.1 ∈ K := hcl d (show (W.compassGraph.adj.induce _).Adj c d from hcd).reachable hdComp
              exact (show (C.adj.induce (K : Set ℕ)).Adj ⟨c.1, hcK⟩ ⟨d.1, hdK⟩ from
                (hAdj_eq c.1 (hKcomp hcK) d.1 hdComp).mpr hcd).reachable.trans
                (ih hdK (fun r hr => hcl r ((show (W.compassGraph.adj.induce _).Adj c d from hcd).reachable.trans hr)) htK)
          exact (hreach_K x).symm.trans (hreach_K y)
        apply hno
        refine ⟨K, hKsub, ?_, ?_, ?_, ?_⟩
        · rw [sat_vSubsetAt (by simp [hKsub])]; simp only [Function.update_self, Function.update_of_ne hS0C.symm]; exact hKcomp
        · rw [sat_vDisjointAt (by simp [hKsub])]; simp only [Function.update_self, Function.update_of_ne hS0Z.symm]
          exact Finset.disjoint_left.mpr fun x hx => ((hK_iff x).mp hx).2.choose.2
        · rw [sat_vConnectedAt h45 hS01 (by simp [hKsub])]; dsimp only; rw [Function.update_self]; exact hKconn
        · obtain ⟨ha0Z, ha0Adj⟩ := ha_spec a0 (by simp)
          obtain ⟨ha1Z, ha1Adj⟩ := ha_spec a1 (by simp)
          obtain ⟨ha2Z, ha2Adj⟩ := ha_spec a2 (by simp)
          obtain ⟨ha3Z, ha3Adj⟩ := ha_spec a3 (by simp)
          refine ⟨a0, Finset.mem_range.mp (hZ_sub_C ha0Z), a1, Finset.mem_range.mp (hZ_sub_C ha1Z),
            a2, Finset.mem_range.mp (hZ_sub_C ha2Z), a3, Finset.mem_range.mp (hZ_sub_C ha3Z), ?_⟩
          simp only [Function.update_self, Function.update_of_ne hS0Z.symm,
            Function.update_of_ne hu0, Function.update_of_ne hu02, Function.update_of_ne hu03,
            Function.update_of_ne hu12, Function.update_of_ne hu13, Function.update_of_ne hu23,
            ha0Z, ha1Z, ha2Z, ha3Z, hLnd.1.1, hLnd.1.2.1, hLnd.1.2.2, hLnd.2.1.1, hLnd.2.1.2, hLnd.2.2,
            not_false_eq_true, true_and]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [sat_vAdjSetAt h40 (by simp [hKsub])]; simpa [Function.update_of_ne hu0, Function.update_of_ne hu02, Function.update_of_ne hu03] using ha0Adj
          · rw [sat_vAdjSetAt h41 (by simp [hKsub])]; simpa [Function.update_of_ne hu12, Function.update_of_ne hu13] using ha1Adj
          · rw [sat_vAdjSetAt h42 (by simp [hKsub])]; simpa [Function.update_of_ne hu23] using ha2Adj
          · rw [sat_vAdjSetAt h43 (by simp [hKsub])]; simpa using ha3Adj
    · rintro hlt4 ⟨K, hKsub, hKcomp, hKdisj, hKconn, a0, _, a1, _, a2, _, a3, _,
        ha0Z, ha1Z, ha2Z, ha3Z, h01, h02, h03, h12, h13, h23, hA0, hA1, hA2, hA3⟩
      rw [sat_vSubsetAt (by simp [hKsub])] at hKcomp; simp only [Function.update_self, Function.update_of_ne hS0C.symm] at hKcomp
      rw [sat_vDisjointAt (by simp [hKsub])] at hKdisj; simp only [Function.update_self, Function.update_of_ne hS0Z.symm] at hKdisj
      rw [sat_vConnectedAt h45 hS01 (by simp [hKsub])] at hKconn; dsimp only at hKconn; rw [Function.update_self] at hKconn
      simp only [Function.update_self, Function.update_of_ne hS0Z.symm,
        Function.update_of_ne hu0, Function.update_of_ne hu02, Function.update_of_ne hu03,
        Function.update_of_ne hu12, Function.update_of_ne hu13, Function.update_of_ne hu23] at ha0Z ha1Z ha2Z ha3Z h01 h02 h03 h12 h13 h23
      rw [sat_vAdjSetAt h40 (by simp [hKsub])] at hA0; simp only [Function.update_self, Function.update_of_ne hu0, Function.update_of_ne hu02, Function.update_of_ne hu03] at hA0
      rw [sat_vAdjSetAt h41 (by simp [hKsub])] at hA1; simp only [Function.update_self, Function.update_of_ne hu12, Function.update_of_ne hu13] at hA1
      rw [sat_vAdjSetAt h42 (by simp [hKsub])] at hA2; simp only [Function.update_self, Function.update_of_ne hu23] at hA2
      rw [sat_vAdjSetAt h43 (by simp [hKsub])] at hA3; simp only [Function.update_self] at hA3
      obtain ⟨⟨w₀, hw₀K⟩⟩ := hKconn.nonempty
      have hK_off : ∀ x ∈ K, x < W.compassGraph.n ∧ x ∉ env.vsEnv vsZ := fun x hx =>
        ⟨hComp_lt x (hKcomp hx), Finset.disjoint_left.mp hKdisj hx⟩
      have hmem_om : ∀ a ∈ env.vsEnv vsZ, (∃ u ∈ K, C.adj.Adj a u) →
          a ∈ omittedCompNbrs W.compassGraph (env.vsEnv vsZ) w₀ := by
        rintro a haZ ⟨u, huK, hau⟩
        rw [mem_omittedCompNbrs_iff (hK_off w₀ hw₀K)]
        obtain ⟨p⟩ := hKconn.preconnected ⟨w₀, hw₀K⟩ ⟨u, huK⟩
        have hr : (W.compassGraph.adj.induce {x | x < W.compassGraph.n ∧ x ∉ env.vsEnv vsZ}).Reachable
            ⟨w₀, hK_off w₀ hw₀K⟩ ⟨u, hK_off u huK⟩ := by
          suffices ∀ {x y : (K : Set ℕ)} (q : (C.adj.induce (K : Set ℕ)).Walk x y),
              (W.compassGraph.adj.induce _).Reachable ⟨x.1, hK_off x.1 x.2⟩ ⟨y.1, hK_off y.1 y.2⟩ from this p
          intro x y q
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons s t _ hst _ ih =>
            exact (show (W.compassGraph.adj.induce _).Adj ⟨s.1, hK_off s.1 s.2⟩ ⟨t.1, hK_off t.1 t.2⟩ from
              (hAdj_eq s.1 (hKcomp s.2) t.1 (hKcomp t.2)).mp hst).reachable.trans ih
        exact ⟨haZ, u, hK_off u huK, hr, ((hAdj_eq a (hZ_comp haZ) u (hKcomp huK)).mp hau).symm⟩
      have hsub4 : ({a0, a1, a2, a3} : Finset ℕ) ⊆ omittedCompNbrs W.compassGraph (env.vsEnv vsZ) w₀ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hmem_om x ha0Z hA0
        · exact hmem_om x ha1Z hA1
        · exact hmem_om x ha2Z hA2
        · exact hmem_om x ha3Z hA3
      have hcard4 : ({a0, a1, a2, a3} : Finset ℕ).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
            Finset.card_insert_of_notMem (by simp [h12, h13]),
            Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      have hle4 : 4 ≤ (omittedCompNbrs W.compassGraph (env.vsEnv vsZ) w₀).card :=
        hcard4 ▸ Finset.card_le_card hsub4
      exact absurd (hlt4 w₀ (hK_off w₀ hw₀K).1 (hK_off w₀ hw₀K).2) (by wr_omega)
  -- Now prove the main equivalence!
  have hΩ_eq : W.compassSociety.sites.toFinset = {W.corner 0, W.corner 1, W.corner 2, W.corner 3} := by
    ext x; simp [Wall.compassSociety, Wall.cornerList]
  have hc_sub : ∀ (vEnv' : ℕ → ℕ),
      vEnv' c0 = W.corner 0 → vEnv' c1 = W.corner 1 →
      vEnv' c2 = W.corner 2 → vEnv' c3 = W.corner 3 →
      ∀ (zs : List ℕ), 1 ≤ zs.length → zs.length ≤ 4 →
      (∀ z ∈ zs, vEnv' z ∈ env.vsEnv vsComp) → (zs.map vEnv').Nodup →
      ((linkKToCorners vt₄ vt₅ vst₀ vst₁ vst₂ vst₃ vst₄ vsComp [c0, c1, c2, c3] zs).Sat C { env with vEnv := vEnv' } ↔
        W.compassGraph.HasDisjointPaths (zs.map vEnv').toFinset W.cornerList.toFinset zs.length) := by
    intro vEnv' h0' h1' h2' h3' zs h1 h2 h3 h4
    exact sat_linkKToCorners W h45 hvs_sub6 hc_nd hComp_eq hComp_sub hAdj_eq
      h0' h1' h2' h3' hcorners_nd h1 h2 h3 h4
  -- Shortcut distinctness facts for updating `vt₀..vt₃` without clobbering `c0..c3`
  have hvt_ne_c : ∀ {i : Fin 4} {j : Fin 4},
      ([vt₀, vt₁, vt₂, vt₃] : List ℕ)[i.1]'(by simp [i.2]) ≠
      ([c0, c1, c2, c3] : List ℕ)[j.1]'(by simp [j.2]) := fun {i j} => by
    have := hne (i := ⟨i.1, by wr_omega⟩) (j := ⟨6 + j.1, by wr_omega⟩) (by intro h; have := congrArg Fin.val h; dsimp at this; wr_omega)
    fin_cases i <;> fin_cases j <;> simpa using this
  have h0c0 : c0 ≠ vt₀ := (hvt_ne_c (i := 0) (j := 0)).symm
  have h0c1 : c1 ≠ vt₀ := (hvt_ne_c (i := 0) (j := 1)).symm
  have h0c2 : c2 ≠ vt₀ := (hvt_ne_c (i := 0) (j := 2)).symm
  have h0c3 : c3 ≠ vt₀ := (hvt_ne_c (i := 0) (j := 3)).symm
  have h1c0 : c0 ≠ vt₁ := (hvt_ne_c (i := 1) (j := 0)).symm
  have h1c1 : c1 ≠ vt₁ := (hvt_ne_c (i := 1) (j := 1)).symm
  have h1c2 : c2 ≠ vt₁ := (hvt_ne_c (i := 1) (j := 2)).symm
  have h1c3 : c3 ≠ vt₁ := (hvt_ne_c (i := 1) (j := 3)).symm
  have h2c0 : c0 ≠ vt₂ := (hvt_ne_c (i := 2) (j := 0)).symm
  have h2c1 : c1 ≠ vt₂ := (hvt_ne_c (i := 2) (j := 1)).symm
  have h2c2 : c2 ≠ vt₂ := (hvt_ne_c (i := 2) (j := 2)).symm
  have h2c3 : c3 ≠ vt₂ := (hvt_ne_c (i := 2) (j := 3)).symm
  have h3c0 : c0 ≠ vt₃ := (hvt_ne_c (i := 3) (j := 0)).symm
  have h3c1 : c1 ≠ vt₃ := (hvt_ne_c (i := 3) (j := 1)).symm
  have h3c2 : c2 ≠ vt₃ := (hvt_ne_c (i := 3) (j := 2)).symm
  have h3c3 : c3 ≠ vt₃ := (hvt_ne_c (i := 3) (j := 3)).symm
  unfold linkedBag4Form
  change (vSubsetAt vt₄ vsZ vsComp).Sat C env ∧ _ ↔ _
  rw [sat_vSubsetAt hZ_sub_C]
  refine and_congr_right fun hZ_comp => ?_
  have hΩ_iff : (W.corner 0 ∈ env.vsEnv vsZ ∧ W.corner 1 ∈ env.vsEnv vsZ ∧
      W.corner 2 ∈ env.vsEnv vsZ ∧ W.corner 3 ∈ env.vsEnv vsZ) ↔
      W.compassSociety.sites.toFinset ⊆ env.vsEnv vsZ := by
    rw [hΩ_eq]; simp [Finset.insert_subset_iff]
  have hZ_range : env.vsEnv vsZ ⊆ Finset.range W.compassGraph.n := fun x hx =>
    Finset.mem_range.mpr (hComp_lt x (hZ_comp hx))
  change (env.vEnv c0 ∈ env.vsEnv vsZ ∧ env.vEnv c1 ∈ env.vsEnv vsZ ∧
    env.vEnv c2 ∈ env.vsEnv vsZ ∧ env.vEnv c3 ∈ env.vsEnv vsZ ∧
    (MSO2Formula.neg _).Sat C env ∧ _) ↔ _
  rw [hc0, hc1, hc2, hc3, h3_iff hZ_comp]
  change (W.corner 0 ∈ env.vsEnv vsZ ∧ W.corner 1 ∈ env.vsEnv vsZ ∧
    W.corner 2 ∈ env.vsEnv vsZ ∧ W.corner 3 ∈ env.vsEnv vsZ ∧
    (∀ w < W.compassGraph.n, w ∉ env.vsEnv vsZ → (omittedCompNbrs W.compassGraph (env.vsEnv vsZ) w).card < 4) ∧
    (allV vt₀ _).Sat C env ∧ (allV vt₀ _).Sat C env ∧ (allV vt₀ _).Sat C env ∧ (allV vt₀ _).Sat C env) ↔ _
  -- Match the 4 linkage clauses (`link1..link4`) with `∀ S ⊆ Z, S.card ≤ 4 → HasDisjointPaths S Ω S.card`.
  have hu01 : vt₀ ≠ vt₁ := hu0
  constructor
  · rintro ⟨h0Z, h1Z, h2Z, h3Z, h3nbr, hL1, hL2, hL3, hL4⟩
    refine ⟨hΩ_iff.mp ⟨h0Z, h1Z, h2Z, h3Z⟩, hZ_range, h3nbr, fun S hSZ hScard => ?_⟩
    have hL : S.toList.length = S.card := Finset.length_toList S
    have hnd : S.toList.Nodup := Finset.nodup_toList S
    match hS : S.toList with
    | [] =>
      have hc0' : S.card = 0 := by rw [← hL, hS]; rfl
      rw [hc0']; exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    | [a0] =>
      have hc1' : S.card = 1 := by rw [← hL, hS]; rfl
      have hSeq : S = {a0} := by ext x; rw [← Finset.mem_toList, hS]; simp
      have ha0Z : a0 ∈ env.vsEnv vsZ := hSZ (hSeq ▸ Finset.mem_singleton_self a0)
      rw [sat_allV] at hL1
      have h1 := hL1 a0 (Finset.mem_range.mp (hZ_sub_C ha0Z))
      rw [sat_impForm] at h1
      have h2 := h1 (by simp [MSO2Formula.Sat, ha0Z])
      rw [hc_sub _ (by simp [Function.update_of_ne h0c0, hc0])
        (by simp [Function.update_of_ne h0c1, hc1])
        (by simp [Function.update_of_ne h0c2, hc2])
        (by simp [Function.update_of_ne h0c3, hc3])
        [vt₀] (by simp) (by simp) (by simp [hZ_comp ha0Z]) (by simp)] at h2
      rw [hc1', hSeq]; simpa [Wall.compassSociety] using h2
    | [a0, a1] =>
      have hc2' : S.card = 2 := by rw [← hL, hS]; rfl
      have hSeq : S = {a0, a1} := by ext x; rw [← Finset.mem_toList, hS]; simp
      rw [hS, List.nodup_cons, List.mem_singleton] at hnd
      have ha0Z : a0 ∈ env.vsEnv vsZ := hSZ (hSeq ▸ by simp)
      have ha1Z : a1 ∈ env.vsEnv vsZ := hSZ (hSeq ▸ by simp)
      simp only [sat_allV, sat_impForm] at hL2
      have h2 := hL2 a0 (Finset.mem_range.mp (hZ_sub_C ha0Z)) a1 (Finset.mem_range.mp (hZ_sub_C ha1Z))
        (by simp [MSO2Formula.Sat, Function.update_of_ne hu01, ha0Z, ha1Z, hnd.1])
      rw [hc_sub _
        (by simp [Function.update_of_ne h0c0, Function.update_of_ne h1c0, hc0])
        (by simp [Function.update_of_ne h0c1, Function.update_of_ne h1c1, hc1])
        (by simp [Function.update_of_ne h0c2, Function.update_of_ne h1c2, hc2])
        (by simp [Function.update_of_ne h0c3, Function.update_of_ne h1c3, hc3])
        [vt₀, vt₁] (by simp) (by simp)
        (by simp [Function.update_of_ne hu01, hZ_comp ha0Z, hZ_comp ha1Z])
        (by simp [Function.update_of_ne hu01, hnd.1])] at h2
      rw [hc2', hSeq]; simpa [Function.update_of_ne hu01, Wall.compassSociety] using h2
    | [a0, a1, a2] =>
      have hc3' : S.card = 3 := by rw [← hL, hS]; rfl
      have hSeq : S = {a0, a1, a2} := by ext x; rw [← Finset.mem_toList, hS]; simp
      rw [hS] at hnd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
      have ha0Z : a0 ∈ env.vsEnv vsZ := hSZ (hSeq ▸ by simp)
      have ha1Z : a1 ∈ env.vsEnv vsZ := hSZ (hSeq ▸ by simp)
      have ha2Z : a2 ∈ env.vsEnv vsZ := hSZ (hSeq ▸ by simp)
      simp only [sat_allV, sat_impForm] at hL3
      have h2 := hL3 a0 (Finset.mem_range.mp (hZ_sub_C ha0Z)) a1 (Finset.mem_range.mp (hZ_sub_C ha1Z))
        a2 (Finset.mem_range.mp (hZ_sub_C ha2Z))
        (by simp [MSO2Formula.Sat, Function.update_of_ne hu01, Function.update_of_ne hu02,
          Function.update_of_ne hu12, ha0Z, ha1Z, ha2Z, hnd.1.1, hnd.1.2, hnd.2])
      rw [hc_sub _
        (by simp [Function.update_of_ne h0c0, Function.update_of_ne h1c0, Function.update_of_ne h2c0, hc0])
        (by simp [Function.update_of_ne h0c1, Function.update_of_ne h1c1, Function.update_of_ne h2c1, hc1])
        (by simp [Function.update_of_ne h0c2, Function.update_of_ne h1c2, Function.update_of_ne h2c2, hc2])
        (by simp [Function.update_of_ne h0c3, Function.update_of_ne h1c3, Function.update_of_ne h2c3, hc3])
        [vt₀, vt₁, vt₂] (by simp) (by simp)
        (by simp [Function.update_of_ne hu01, Function.update_of_ne hu02, Function.update_of_ne hu12, hZ_comp ha0Z, hZ_comp ha1Z, hZ_comp ha2Z])
        (by simp [Function.update_of_ne hu01, Function.update_of_ne hu02, Function.update_of_ne hu12, hnd.1.1, hnd.1.2, hnd.2])] at h2
      rw [hc3', hSeq]; simpa [Function.update_of_ne hu01, Function.update_of_ne hu02, Function.update_of_ne hu12, Wall.compassSociety] using h2
    | [a0, a1, a2, a3] =>
      have hc4' : S.card = 4 := by rw [← hL, hS]; rfl
      have hSeq : S = {a0, a1, a2, a3} := by ext x; rw [← Finset.mem_toList, hS]; simp
      rw [hS] at hnd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
      have ha0Z : a0 ∈ env.vsEnv vsZ := hSZ (hSeq ▸ by simp)
      have ha1Z : a1 ∈ env.vsEnv vsZ := hSZ (hSeq ▸ by simp)
      have ha2Z : a2 ∈ env.vsEnv vsZ := hSZ (hSeq ▸ by simp)
      have ha3Z : a3 ∈ env.vsEnv vsZ := hSZ (hSeq ▸ by simp)
      simp only [sat_allV, sat_impForm] at hL4
      have h2 := hL4 a0 (Finset.mem_range.mp (hZ_sub_C ha0Z)) a1 (Finset.mem_range.mp (hZ_sub_C ha1Z))
        a2 (Finset.mem_range.mp (hZ_sub_C ha2Z)) a3 (Finset.mem_range.mp (hZ_sub_C ha3Z))
        (by simp [MSO2Formula.Sat, Function.update_of_ne hu01, Function.update_of_ne hu02,
          Function.update_of_ne hu03, Function.update_of_ne hu12, Function.update_of_ne hu13,
          Function.update_of_ne hu23, ha0Z, ha1Z, ha2Z, ha3Z,
          hnd.1.1, hnd.1.2.1, hnd.1.2.2, hnd.2.1.1, hnd.2.1.2, hnd.2.2])
      rw [hc_sub _
        (by simp [Function.update_of_ne h0c0, Function.update_of_ne h1c0, Function.update_of_ne h2c0, Function.update_of_ne h3c0, hc0])
        (by simp [Function.update_of_ne h0c1, Function.update_of_ne h1c1, Function.update_of_ne h2c1, Function.update_of_ne h3c1, hc1])
        (by simp [Function.update_of_ne h0c2, Function.update_of_ne h1c2, Function.update_of_ne h2c2, Function.update_of_ne h3c2, hc2])
        (by simp [Function.update_of_ne h0c3, Function.update_of_ne h1c3, Function.update_of_ne h2c3, Function.update_of_ne h3c3, hc3])
        [vt₀, vt₁, vt₂, vt₃] (by simp) (by simp)
        (by simp [Function.update_of_ne hu01, Function.update_of_ne hu02, Function.update_of_ne hu03, Function.update_of_ne hu12, Function.update_of_ne hu13, Function.update_of_ne hu23, hZ_comp ha0Z, hZ_comp ha1Z, hZ_comp ha2Z, hZ_comp ha3Z])
        (by simp [Function.update_of_ne hu01, Function.update_of_ne hu02, Function.update_of_ne hu03, Function.update_of_ne hu12, Function.update_of_ne hu13, Function.update_of_ne hu23, hnd.1.1, hnd.1.2.1, hnd.1.2.2, hnd.2.1.1, hnd.2.1.2, hnd.2.2])] at h2
      rw [hc4', hSeq]; simpa [Function.update_of_ne hu01, Function.update_of_ne hu02, Function.update_of_ne hu03,
        Function.update_of_ne hu12, Function.update_of_ne hu13, Function.update_of_ne hu23, Wall.compassSociety] using h2
    | _ :: _ :: _ :: _ :: _ :: _ => rw [hS] at hL; simp at hL; wr_omega
  · rintro ⟨hΩZ, _, h3nbr, hlink⟩
    obtain ⟨h0Z, h1Z, h2Z, h3Z⟩ := hΩ_iff.mpr hΩZ
    refine ⟨h0Z, h1Z, h2Z, h3Z, h3nbr, ?_, ?_, ?_, ?_⟩
    · simp only [sat_allV, sat_impForm, MSO2Formula.Sat, Function.update_self]
      intro a0 _ ha0Z
      rw [hc_sub _ (by simp [Function.update_of_ne h0c0, hc0])
        (by simp [Function.update_of_ne h0c1, hc1])
        (by simp [Function.update_of_ne h0c2, hc2])
        (by simp [Function.update_of_ne h0c3, hc3])
        [vt₀] (by simp) (by simp) (by simp [hZ_comp ha0Z]) (by simp)]
      simpa [Wall.compassSociety] using hlink {a0} (Finset.singleton_subset_iff.mpr ha0Z) (by simp)
    · simp only [sat_allV, sat_impForm, MSO2Formula.Sat, Function.update_self, Function.update_of_ne hu01]
      rintro a0 _ a1 _ ⟨ha0Z, ha1Z, h01⟩
      rw [hc_sub _
        (by simp [Function.update_of_ne h0c0, Function.update_of_ne h1c0, hc0])
        (by simp [Function.update_of_ne h0c1, Function.update_of_ne h1c1, hc1])
        (by simp [Function.update_of_ne h0c2, Function.update_of_ne h1c2, hc2])
        (by simp [Function.update_of_ne h0c3, Function.update_of_ne h1c3, hc3])
        [vt₀, vt₁] (by simp) (by simp)
        (by simp [Function.update_of_ne hu01, hZ_comp ha0Z, hZ_comp ha1Z])
        (by simp [Function.update_of_ne hu01, h01])]
      have hc : ({a0, a1} : Finset ℕ).card = 2 := by rw [Finset.card_insert_of_notMem (by simp [h01]), Finset.card_singleton]
      simpa [Function.update_of_ne hu01, hc, Wall.compassSociety] using
        hlink {a0, a1} (by simp [Finset.insert_subset_iff, ha0Z, ha1Z]) (by wr_omega)
    · simp only [sat_allV, sat_impForm, MSO2Formula.Sat, Function.update_self,
        Function.update_of_ne hu01, Function.update_of_ne hu02, Function.update_of_ne hu12]
      rintro a0 _ a1 _ a2 _ ⟨ha0Z, ha1Z, ha2Z, h01, h02, h12⟩
      rw [hc_sub _
        (by simp [Function.update_of_ne h0c0, Function.update_of_ne h1c0, Function.update_of_ne h2c0, hc0])
        (by simp [Function.update_of_ne h0c1, Function.update_of_ne h1c1, Function.update_of_ne h2c1, hc1])
        (by simp [Function.update_of_ne h0c2, Function.update_of_ne h1c2, Function.update_of_ne h2c2, hc2])
        (by simp [Function.update_of_ne h0c3, Function.update_of_ne h1c3, Function.update_of_ne h2c3, hc3])
        [vt₀, vt₁, vt₂] (by simp) (by simp)
        (by simp [Function.update_of_ne hu01, Function.update_of_ne hu02, Function.update_of_ne hu12, hZ_comp ha0Z, hZ_comp ha1Z, hZ_comp ha2Z])
        (by simp [Function.update_of_ne hu01, Function.update_of_ne hu02, Function.update_of_ne hu12, h01, h02, h12])]
      have hc : ({a0, a1, a2} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
      simpa [Function.update_of_ne hu01, Function.update_of_ne hu02, Function.update_of_ne hu12, hc, Wall.compassSociety] using
        hlink {a0, a1, a2} (by simp [Finset.insert_subset_iff, ha0Z, ha1Z, ha2Z]) (by wr_omega)
    · simp only [sat_allV, sat_impForm, MSO2Formula.Sat, Function.update_self,
        Function.update_of_ne hu01, Function.update_of_ne hu02, Function.update_of_ne hu03,
        Function.update_of_ne hu12, Function.update_of_ne hu13, Function.update_of_ne hu23]
      rintro a0 _ a1 _ a2 _ a3 _ ⟨ha0Z, ha1Z, ha2Z, ha3Z, h01, h02, h03, h12, h13, h23⟩
      rw [hc_sub _
        (by simp [Function.update_of_ne h0c0, Function.update_of_ne h1c0, Function.update_of_ne h2c0, Function.update_of_ne h3c0, hc0])
        (by simp [Function.update_of_ne h0c1, Function.update_of_ne h1c1, Function.update_of_ne h2c1, Function.update_of_ne h3c1, hc1])
        (by simp [Function.update_of_ne h0c2, Function.update_of_ne h1c2, Function.update_of_ne h2c2, Function.update_of_ne h3c2, hc2])
        (by simp [Function.update_of_ne h0c3, Function.update_of_ne h1c3, Function.update_of_ne h2c3, Function.update_of_ne h3c3, hc3])
        [vt₀, vt₁, vt₂, vt₃] (by simp) (by simp)
        (by simp [Function.update_of_ne hu01, Function.update_of_ne hu02, Function.update_of_ne hu03, Function.update_of_ne hu12, Function.update_of_ne hu13, Function.update_of_ne hu23, hZ_comp ha0Z, hZ_comp ha1Z, hZ_comp ha2Z, hZ_comp ha3Z])
        (by simp [Function.update_of_ne hu01, Function.update_of_ne hu02, Function.update_of_ne hu03, Function.update_of_ne hu12, Function.update_of_ne hu13, Function.update_of_ne hu23, h01, h02, h03, h12, h13, h23])]
      have hc : ({a0, a1, a2, a3} : Finset ℕ).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
            Finset.card_insert_of_notMem (by simp [h12, h13]),
            Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      simpa [Function.update_of_ne hu01, Function.update_of_ne hu02, Function.update_of_ne hu03,
        Function.update_of_ne hu12, Function.update_of_ne hu13, Function.update_of_ne hu23, hc, Wall.compassSociety] using
        hlink {a0, a1, a2, a3} (by simp [Finset.insert_subset_iff, ha0Z, ha1Z, ha2Z, ha3Z]) (by wr_omega)

/-! ## Section 2: Workspace left/right frame cells (`wsFrameLRCells_spec`) -/

public lemma wsFrameLRCells_bounds {vsPartBase q ℓ : ℕ} (bi bj : Fin 3) (hℓ : ℓ < q)
    {k : ℕ} (hk : k < (wsFrameLRCells vsPartBase q bi bj ℓ).length) :
    ((wsFrameLRCells vsPartBase q bi bj ℓ)[k]'hk).1 < 2 * q ∧
    ((wsFrameLRCells vsPartBase q bi bj ℓ)[k]'hk).2.1 < 2 * q := by
  wr_set lo := q - 1 - ℓ
  wr_set hi := q + ℓ
  wr_set ic := hi - lo - 1
  have hLlen : (wsFrameLRCells vsPartBase q bi bj ℓ).length = ic + ic := by
    simp [wsFrameLRCells, hℓ, lo, hi, ic]
  by_cases hlt : k < ic
  · simp only [wsFrameLRCells, hℓ, ↓reduceIte]
    rw [List.getElem_append_left (by simp; wr_omega)]
    simp only [List.getElem_map, List.getElem_range]; wr_omega
  · simp only [wsFrameLRCells, hℓ, ↓reduceIte]
    rw [List.getElem_append_right (by simp; wr_omega)]
    simp only [List.getElem_map, List.getElem_range]; wr_omega

/-- Exact specification of `wsFrameLRCells vsPartBase q bi bj ℓ` (`ℓ < q`):
every entry `(i, j, vsIdx)` is a left/right cell of `Frame[ℓ]` with `vsIdx = wsCellVs ... i j`,
entries are in strictly increasing `Workspace.frameLt q ℓ` order, and every left/right cell of
`Frame[ℓ]` appears at a unique index `k < (wsFrameLRCells ...).length`. -/
public theorem wsFrameLRCells_spec {vsPartBase q ℓ : ℕ} (bi bj : Fin 3) (hℓ : ℓ < q) :
    let L := wsFrameLRCells vsPartBase q bi bj ℓ
    (∀ k (hk : k < L.length),
      let e := L[k]'hk
      e.1 < 2 * q ∧ e.2.1 < 2 * q ∧
      e.2.2 = wsCellVs vsPartBase q bi bj e.1 e.2.1 ∧
      Workspace.inFrame q ℓ ⟨e.1, (wsFrameLRCells_bounds bi bj hℓ hk).1⟩ ⟨e.2.1, (wsFrameLRCells_bounds bi bj hℓ hk).2⟩ ∧
      (Workspace.frameSide q ℓ ⟨e.1, (wsFrameLRCells_bounds bi bj hℓ hk).1⟩ ⟨e.2.1, (wsFrameLRCells_bounds bi bj hℓ hk).2⟩ = .left ∨
       Workspace.frameSide q ℓ ⟨e.1, (wsFrameLRCells_bounds bi bj hℓ hk).1⟩ ⟨e.2.1, (wsFrameLRCells_bounds bi bj hℓ hk).2⟩ = .right)) ∧
    (∀ k₁ k₂ (hk₁ : k₁ < L.length) (hk₂ : k₂ < L.length),
      k₁ < k₂ ↔ Workspace.frameLt q ℓ
        (⟨(L[k₁]'hk₁).1, (wsFrameLRCells_bounds bi bj hℓ hk₁).1⟩,
         ⟨(L[k₁]'hk₁).2.1, (wsFrameLRCells_bounds bi bj hℓ hk₁).2⟩)
        (⟨(L[k₂]'hk₂).1, (wsFrameLRCells_bounds bi bj hℓ hk₂).1⟩,
         ⟨(L[k₂]'hk₂).2.1, (wsFrameLRCells_bounds bi bj hℓ hk₂).2⟩)) ∧
    (∀ i j : Fin (2 * q), Workspace.inFrame q ℓ i j →
      (Workspace.frameSide q ℓ i j = .left ∨ Workspace.frameSide q ℓ i j = .right) →
      ∃ k, ∃ hk : k < L.length, (L[k]'hk).1 = i.1 ∧ (L[k]'hk).2.1 = j.1) := by
  dsimp only
  wr_set lo := q - 1 - ℓ
  wr_set hi := q + ℓ
  wr_set ic := hi - lo - 1
  have hic : ic = 2 * ℓ := by wr_omega
  have hLlen : (wsFrameLRCells vsPartBase q bi bj ℓ).length = ic + ic := by
    simp [wsFrameLRCells, hℓ, lo, hi, ic]
  have hget_R : ∀ k (hk : k < ic),
      (wsFrameLRCells vsPartBase q bi bj ℓ)[k]'(by wr_omega) =
        (lo + 1 + k, hi, wsCellVs vsPartBase q bi bj (lo + 1 + k) hi) := fun k hk => by
    simp only [wsFrameLRCells, hℓ, ↓reduceIte]
    rw [List.getElem_append_left (by simp; wr_omega)]
    simp [lo, hi]
  have hget_L : ∀ k (hk1 : ic ≤ k) (hk2 : k < ic + ic),
      (wsFrameLRCells vsPartBase q bi bj ℓ)[k]'(by wr_omega) =
        (hi - 1 - (k - ic), lo, wsCellVs vsPartBase q bi bj (hi - 1 - (k - ic)) lo) := fun k hk1 hk2 => by
    simp only [wsFrameLRCells, hℓ, ↓reduceIte]
    rw [List.getElem_append_right (by simp; wr_omega)]
    simp [lo, hi, ic]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [hLlen] at hk
    by_cases hlt : k < ic
    · simp only [hget_R k hlt]
      refine ⟨by wr_omega, by wr_omega, trivial, ⟨hℓ, Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp; wr_omega, by dsimp; wr_omega⟩))⟩, Or.inr ?_⟩
      unfold Workspace.frameSide; simp only [show lo + 1 + k ≠ q - 1 - ℓ by wr_omega,
        show lo + 1 + k ≠ q + ℓ by wr_omega, show hi = q + ℓ by rfl, ↓reduceIte]
    · simp only [hget_L k (by wr_omega) hk]
      refine ⟨by wr_omega, by wr_omega, trivial, ⟨hℓ, Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; wr_omega, by dsimp; wr_omega⟩))⟩, Or.inl ?_⟩
      unfold Workspace.frameSide; simp only [show hi - 1 - (k - ic) ≠ q - 1 - ℓ by wr_omega,
        show hi - 1 - (k - ic) ≠ q + ℓ by wr_omega, show lo ≠ q + ℓ by wr_omega, ↓reduceIte]
  · intro k₁ k₂ hk₁ hk₂
    have hk₁' : k₁ < ic + ic := hLlen ▸ hk₁
    have hk₂' : k₂ < ic + ic := hLlen ▸ hk₂
    unfold Workspace.frameLt
    by_cases h1 : k₁ < ic <;> by_cases h2 : k₂ < ic
    · have hs1 : Workspace.frameSide q ℓ ⟨((wsFrameLRCells vsPartBase q bi bj ℓ)[k₁]'hk₁).1, (wsFrameLRCells_bounds bi bj hℓ hk₁).1⟩
          ⟨((wsFrameLRCells vsPartBase q bi bj ℓ)[k₁]'hk₁).2.1, (wsFrameLRCells_bounds bi bj hℓ hk₁).2⟩ = .right := by
        simp only [hget_R k₁ h1]; unfold Workspace.frameSide
        simp [show lo + 1 + k₁ ≠ q - 1 - ℓ by wr_omega, show lo + 1 + k₁ ≠ q + ℓ by wr_omega, hi]
      have hs2 : Workspace.frameSide q ℓ ⟨((wsFrameLRCells vsPartBase q bi bj ℓ)[k₂]'hk₂).1, (wsFrameLRCells_bounds bi bj hℓ hk₂).1⟩
          ⟨((wsFrameLRCells vsPartBase q bi bj ℓ)[k₂]'hk₂).2.1, (wsFrameLRCells_bounds bi bj hℓ hk₂).2⟩ = .right := by
        simp only [hget_R k₂ h2]; unfold Workspace.frameSide
        simp [show lo + 1 + k₂ ≠ q - 1 - ℓ by wr_omega, show lo + 1 + k₂ ≠ q + ℓ by wr_omega, hi]
      rw [hs1, hs2]; simp [Workspace.FrameSide.rank, hget_R k₁ h1, hget_R k₂ h2]
    · have hs1 : Workspace.frameSide q ℓ ⟨((wsFrameLRCells vsPartBase q bi bj ℓ)[k₁]'hk₁).1, (wsFrameLRCells_bounds bi bj hℓ hk₁).1⟩
          ⟨((wsFrameLRCells vsPartBase q bi bj ℓ)[k₁]'hk₁).2.1, (wsFrameLRCells_bounds bi bj hℓ hk₁).2⟩ = .right := by
        simp only [hget_R k₁ h1]; unfold Workspace.frameSide
        simp [show lo + 1 + k₁ ≠ q - 1 - ℓ by wr_omega, show lo + 1 + k₁ ≠ q + ℓ by wr_omega, hi]
      have hs2 : Workspace.frameSide q ℓ ⟨((wsFrameLRCells vsPartBase q bi bj ℓ)[k₂]'hk₂).1, (wsFrameLRCells_bounds bi bj hℓ hk₂).1⟩
          ⟨((wsFrameLRCells vsPartBase q bi bj ℓ)[k₂]'hk₂).2.1, (wsFrameLRCells_bounds bi bj hℓ hk₂).2⟩ = .left := by
        simp only [hget_L k₂ (by wr_omega) hk₂']; unfold Workspace.frameSide
        simp [show hi - 1 - (k₂ - ic) ≠ q - 1 - ℓ by wr_omega, show hi - 1 - (k₂ - ic) ≠ q + ℓ by wr_omega, show lo ≠ q + ℓ by wr_omega]
      rw [hs1, hs2]; simp [Workspace.FrameSide.rank]; wr_omega
    · have hs1 : Workspace.frameSide q ℓ ⟨((wsFrameLRCells vsPartBase q bi bj ℓ)[k₁]'hk₁).1, (wsFrameLRCells_bounds bi bj hℓ hk₁).1⟩
          ⟨((wsFrameLRCells vsPartBase q bi bj ℓ)[k₁]'hk₁).2.1, (wsFrameLRCells_bounds bi bj hℓ hk₁).2⟩ = .left := by
        simp only [hget_L k₁ (by wr_omega) hk₁']; unfold Workspace.frameSide
        simp [show hi - 1 - (k₁ - ic) ≠ q - 1 - ℓ by wr_omega, show hi - 1 - (k₁ - ic) ≠ q + ℓ by wr_omega, show lo ≠ q + ℓ by wr_omega]
      have hs2 : Workspace.frameSide q ℓ ⟨((wsFrameLRCells vsPartBase q bi bj ℓ)[k₂]'hk₂).1, (wsFrameLRCells_bounds bi bj hℓ hk₂).1⟩
          ⟨((wsFrameLRCells vsPartBase q bi bj ℓ)[k₂]'hk₂).2.1, (wsFrameLRCells_bounds bi bj hℓ hk₂).2⟩ = .right := by
        simp only [hget_R k₂ h2]; unfold Workspace.frameSide
        simp [show lo + 1 + k₂ ≠ q - 1 - ℓ by wr_omega, show lo + 1 + k₂ ≠ q + ℓ by wr_omega, hi]
      rw [hs1, hs2]; simp [Workspace.FrameSide.rank]; wr_omega
    · have hs1 : Workspace.frameSide q ℓ ⟨((wsFrameLRCells vsPartBase q bi bj ℓ)[k₁]'hk₁).1, (wsFrameLRCells_bounds bi bj hℓ hk₁).1⟩
          ⟨((wsFrameLRCells vsPartBase q bi bj ℓ)[k₁]'hk₁).2.1, (wsFrameLRCells_bounds bi bj hℓ hk₁).2⟩ = .left := by
        simp only [hget_L k₁ (by wr_omega) hk₁']; unfold Workspace.frameSide
        simp [show hi - 1 - (k₁ - ic) ≠ q - 1 - ℓ by wr_omega, show hi - 1 - (k₁ - ic) ≠ q + ℓ by wr_omega, show lo ≠ q + ℓ by wr_omega]
      have hs2 : Workspace.frameSide q ℓ ⟨((wsFrameLRCells vsPartBase q bi bj ℓ)[k₂]'hk₂).1, (wsFrameLRCells_bounds bi bj hℓ hk₂).1⟩
          ⟨((wsFrameLRCells vsPartBase q bi bj ℓ)[k₂]'hk₂).2.1, (wsFrameLRCells_bounds bi bj hℓ hk₂).2⟩ = .left := by
        simp only [hget_L k₂ (by wr_omega) hk₂']; unfold Workspace.frameSide
        simp [show hi - 1 - (k₂ - ic) ≠ q - 1 - ℓ by wr_omega, show hi - 1 - (k₂ - ic) ≠ q + ℓ by wr_omega, show lo ≠ q + ℓ by wr_omega]
      rw [hs1, hs2]; simp [Workspace.FrameSide.rank, hget_L k₁ (by wr_omega) hk₁', hget_L k₂ (by wr_omega) hk₂']; wr_omega
  · intro i j hfr hlr
    have hi_ne_lo : i.1 ≠ lo := fun h => by unfold Workspace.frameSide at hlr; simp [h, lo] at hlr
    have hi_ne_hi : i.1 ≠ hi := fun h => by
      unfold Workspace.frameSide at hlr
      simp [h, show hi ≠ q - 1 - ℓ by wr_omega, hi] at hlr
    have hi_bounds : lo < i.1 ∧ i.1 < hi := by
      rcases hfr.2 with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨_, b, c⟩ | ⟨_, b, c⟩ <;> wr_omega
    rcases hlr with hL | hR
    · have hj : j.1 = lo := by
        unfold Workspace.frameSide at hL
        simp only [show i.1 ≠ q - 1 - ℓ by wr_omega, show i.1 ≠ q + ℓ by wr_omega, ↓reduceIte] at hL
        have hj_ne_hi : j.1 ≠ hi := fun h => by simp [h, hi] at hL
        rcases hfr.2 with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨hjl, _, _⟩ | ⟨hjr, _, _⟩ <;> wr_omega
      refine ⟨ic + (hi - 1 - i.1), by rw [hLlen]; wr_omega, ?_⟩
      simp only [hget_L (ic + (hi - 1 - i.1)) (by wr_omega) (by wr_omega)]
      exact ⟨by wr_omega, hj.symm⟩
    · have hj : j.1 = hi := by
        unfold Workspace.frameSide at hR
        simp only [show i.1 ≠ q - 1 - ℓ by wr_omega, show i.1 ≠ q + ℓ by wr_omega, ↓reduceIte] at hR
        by_contra hj_ne_hi
        simp [show j.1 ≠ q + ℓ by wr_omega] at hR
      refine ⟨i.1 - (lo + 1), by rw [hLlen]; wr_omega, ?_⟩
      simp only [hget_R (i.1 - (lo + 1)) (by wr_omega)]
      exact ⟨by wr_omega, hj.symm⟩

/-! ## Section 3: `FolioApexSnapPattern` ambient-graph & `allValidSnapPatterns` equivalence -/

private lemma mem_subsets_iff {α : Type} :
    ∀ (l s : List α), s ∈ allValidSnapPatterns.subsets l ↔ s.Sublist l
  | [], s => by
    simp only [allValidSnapPatterns.subsets, List.mem_singleton, List.sublist_nil]
  | a :: tl, s => by
    simp only [allValidSnapPatterns.subsets, List.mem_append, List.mem_map, mem_subsets_iff tl]
    constructor
    · rintro (h | ⟨t, ht, rfl⟩)
      · exact h.cons a
      · exact ht.cons_cons a
    · intro h
      cases h with
      | cons _ h' => exact Or.inl h'
      | cons_cons _ h' => exact Or.inr ⟨_, h', rfl⟩

private lemma mem_subsetsAtMost_iff {α : Type} :
    ∀ (k : ℕ) (l s : List α), s ∈ allValidSnapPatterns.subsetsAtMost k l ↔ s.Sublist l ∧ s.length ≤ k
  | k, [], s => by
    simp only [allValidSnapPatterns.subsetsAtMost, List.mem_singleton, List.sublist_nil]
    exact ⟨fun h => ⟨h, by simp [h]⟩, fun ⟨h, _⟩ => h⟩
  | 0, a :: tl, s => by
    simp only [allValidSnapPatterns.subsetsAtMost, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h ▸ List.nil_sublist _, h⟩, fun ⟨_, h⟩ => h⟩
  | k + 1, a :: tl, s => by
    simp only [allValidSnapPatterns.subsetsAtMost, List.mem_append, List.mem_map,
      mem_subsetsAtMost_iff (k + 1) tl, mem_subsetsAtMost_iff k tl]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨t, ⟨h1, h2⟩, rfl⟩)
      · exact ⟨h1.cons a, h2⟩
      · exact ⟨h1.cons_cons a, by simp; wr_omega⟩
    · rintro ⟨hsub, hlen⟩
      cases hsub with
      | cons _ h' => exact Or.inl ⟨h', hlen⟩
      | cons_cons _ h' => exact Or.inr ⟨_, ⟨h', by simp at hlen; wr_omega⟩, rfl⟩

private lemma mem_subsetsAtMost_hasAmb_iff {α : Type} :
    ∀ (k : ℕ) (l s : List α), s ∈ FolioApexSnapPattern.hasAmbientBool.subsetsAtMost k l ↔ s.Sublist l ∧ s.length ≤ k
  | k, [], s => by
    simp only [FolioApexSnapPattern.hasAmbientBool.subsetsAtMost, List.mem_singleton, List.sublist_nil]
    exact ⟨fun h => ⟨h, by simp [h]⟩, fun ⟨h, _⟩ => h⟩
  | 0, a :: tl, s => by
    simp only [FolioApexSnapPattern.hasAmbientBool.subsetsAtMost, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h ▸ List.nil_sublist _, h⟩, fun ⟨_, h⟩ => h⟩
  | k + 1, a :: tl, s => by
    simp only [FolioApexSnapPattern.hasAmbientBool.subsetsAtMost, List.mem_append, List.mem_map,
      mem_subsetsAtMost_hasAmb_iff (k + 1) tl, mem_subsetsAtMost_hasAmb_iff k tl]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨t, ⟨h1, h2⟩, rfl⟩)
      · exact ⟨h1.cons a, h2⟩
      · exact ⟨h1.cons_cons a, by simp; wr_omega⟩
    · rintro ⟨hsub, hlen⟩
      cases hsub with
      | cons _ h' => exact Or.inl ⟨h', hlen⟩
      | cons_cons _ h' => exact Or.inr ⟨_, ⟨h', by simp at hlen; wr_omega⟩, rfl⟩

private lemma mem_listsOfLen_iff {α : Type} (pool : List α) :
    ∀ (k : ℕ) (xs : List α), xs ∈ allValidSnapPatterns.listsOfLen pool k ↔
      xs.length = k ∧ ∀ x ∈ xs, x ∈ pool
  | 0, xs => by
    simp only [allValidSnapPatterns.listsOfLen, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h, by simp [h]⟩, fun ⟨h, _⟩ => h⟩
  | k + 1, xs => by
    simp only [allValidSnapPatterns.listsOfLen, List.mem_flatMap, List.mem_map, mem_listsOfLen_iff pool k]
    constructor
    · rintro ⟨tl, ⟨htl, hmem⟩, a, ha, rfl⟩
      exact ⟨by simp [htl], fun x hx => by
        rw [List.mem_cons] at hx; rcases hx with rfl | h; exact ha; exact hmem x h⟩
    · rintro ⟨hlen, hmem⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl =>
        exact ⟨tl, ⟨by simp at hlen; wr_omega, fun x hx => hmem x (List.mem_cons_of_mem _ hx)⟩,
          a, hmem a List.mem_cons_self, rfl⟩

/-- Reconstructed root-free `RootedGraph` `H'` of a `FolioApexSnapPattern` `pat`, with vertices
`Finset.range (pat.tCard + pat.s)`. -/
public noncomputable def FolioApexSnapPattern.toH' (pat : FolioApexSnapPattern) : RootedGraph where
  graph :=
    { verts := Finset.range (pat.tCard + pat.s)
      adj :=
        { Adj := fun u v => u < pat.tCard + pat.s ∧ v < pat.tCard + pat.s ∧ u ≠ v ∧
            ((u, v) ∈ pat.allEdges ∨ (v, u) ∈ pat.allEdges)
          symm := ⟨fun _ _ ⟨hu, hv, hne, h⟩ => ⟨hv, hu, hne.symm, h.symm⟩⟩
          loopless := ⟨fun _ ⟨_, _, hne, _⟩ => hne rfl⟩ }
      adj_verts := fun _ _ ⟨hu, hv, _, _⟩ => ⟨Finset.mem_range.mpr hu, Finset.mem_range.mpr hv⟩ }
  roots := ∅
  roots_sub := Finset.empty_subset _
  label := id
  label_inj _ h := by simp at h

/-- Structural validity predicate for a `FolioApexSnapPattern` matching
`allValidSnapPatterns M aPlusM η`. -/
public def FolioApexSnapPattern.IsValid (M aPlusM η : ℕ) (pat : FolioApexSnapPattern) : Prop :=
  pat.tCard ≤ M ∧
  pat.edges.Nodup ∧
  (∀ e ∈ pat.edges, e.1 < e.2 ∧ e.2 < pat.tCard) ∧
  pat.tCard + pat.edges.length ≤ M ∧
  pat.outMask.length = pat.tCard ∧
  (∀ mask ∈ pat.outMask, mask.Nodup ∧ ∀ idx ∈ mask, idx < aPlusM) ∧
  pat.s ≤ η ∧
  pat.f.length = pat.s ∧
  (∀ c < pat.s, match pat.f.getD c (Sum.inl 0) with
    | Sum.inl u => u < pat.tCard
    | Sum.inr c' => c' < pat.s ∧ c' ≠ c ∧ pat.f.getD c' (Sum.inl 0) = Sum.inr c) ∧
  pat.hasAmbientBool M = true

private lemma allPairs_nodup_mem (n : ℕ) :
    let allPairs := (List.range n).flatMap fun u =>
      (List.range (n - (u + 1))).map fun d => (u, u + 1 + d)
    allPairs.Nodup ∧ ∀ e, e ∈ allPairs ↔ e.1 < e.2 ∧ e.2 < n := by
  dsimp only
  constructor
  · rw [List.nodup_flatMap]
    refine ⟨fun u _ => (List.nodup_range).map (fun d₁ d₂ h => by
        have := congrArg Prod.snd h; dsimp at this; wr_omega), ?_⟩
    exact List.nodup_range.pairwise_of_forall_ne fun u₁ _ u₂ _ hne => by
      intro p hp1 hp2
      rw [List.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h2⟩ := hp2
      exact hne (congrArg Prod.fst h2).symm
  · intro ⟨u, v⟩
    simp only [List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨a, ha, d, hd, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      wr_omega
    · rintro ⟨h1, h2⟩
      exact ⟨u, by wr_omega, v - (u + 1), by wr_omega, Prod.ext rfl (by wr_omega)⟩

/-- Every pattern in `allValidSnapPatterns M aPlusM η` satisfies
`FolioApexSnapPattern.IsValid M aPlusM η`. -/
public theorem isValid_of_mem_allValidSnapPatterns {M aPlusM η : ℕ} {pat : FolioApexSnapPattern}
    (hmem : pat ∈ allValidSnapPatterns M aPlusM η) :
    pat.IsValid M aPlusM η := by
  unfold allValidSnapPatterns at hmem
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq] at hmem
  obtain ⟨tCard, htCard, s, hs, edges, hedges, outMask, houtMask, f, hf, hamb, rfl⟩ := hmem
  obtain ⟨hpair_nd, hpair_mem⟩ := allPairs_nodup_mem tCard
  rw [mem_subsetsAtMost_iff] at hedges
  rw [mem_listsOfLen_iff] at houtMask
  rw [List.mem_filter, mem_listsOfLen_iff] at hf
  dsimp only [FolioApexSnapPattern.IsValid]
  refine ⟨by wr_omega, hedges.1.nodup hpair_nd, fun e he => (hpair_mem e).mp (hedges.1.subset he),
    by wr_omega, houtMask.1, fun mask hmask => ?_, by wr_omega, hf.1.1, fun c hc => ?_, hamb⟩
  · have hm := houtMask.2 mask hmask
    rw [mem_subsets_iff] at hm
    exact ⟨hm.nodup List.nodup_range, fun idx hidx => List.mem_range.mp (hm.subset hidx)⟩
  · have hfa := List.all_eq_true.mp hf.2 c (List.mem_range.mpr hc)
    cases hfc : f.getD c (Sum.inl 0) with
    | inl u => simp only [hfc, decide_eq_true_eq] at hfa; exact hfa
    | inr c' => simp only [hfc, decide_eq_true_eq] at hfa; exact hfa

private lemma sublist_of_subset_nodup {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (S : Finset α) (hS : ∀ x ∈ S, x ∈ l) :
    ∃ s : List α, s.Sublist l ∧ s.Nodup ∧ s.length = S.card ∧ ∀ x, x ∈ s ↔ x ∈ S := by
  let s := l.filter fun x => decide (x ∈ S)
  have hsub : s.Sublist l := List.filter_sublist
  have hsnd : s.Nodup := hsub.nodup hnd
  have hsmem : ∀ x, x ∈ s ↔ x ∈ S := fun x => by
    simp only [s, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact hS x
  have hlen : s.length = S.card := by
    rw [← List.toFinset_card_of_nodup hsnd]
    congr 1; ext x; rw [List.mem_toFinset, hsmem]
  exact ⟨s, hsub, hsnd, hlen, hsmem⟩

/-- Exact characterization of `pat.allEdges` for a valid pattern: every edge has `e.1 < e.2 < tCard + s`,
the list has no duplicates, and `pat.toH'.graph.adj.Adj x y` matches `pat.allEdges` verbatim. -/
private lemma valid_allEdges_props {M aPlusM η : ℕ} {pat : FolioApexSnapPattern}
    (hv : pat.IsValid M aPlusM η) :
    (∀ e ∈ pat.allEdges, e.1 < e.2 ∧ e.2 < pat.tCard + pat.s) ∧
    pat.allEdges.Nodup ∧
    (∀ u v, pat.toH'.graph.adj.Adj u v ↔ (u, v) ∈ pat.allEdges ∨ (v, u) ∈ pat.allEdges) := by
  obtain ⟨_, hed_nd, hed_lt, _, _, _, _, hf_len, hf_ok, _⟩ := hv
  have hmem_all : ∀ p, p ∈ pat.allEdges ↔
      p ∈ pat.edges ∨
      (∃ c < pat.s, p.2 = pat.tCard + c ∧ pat.f.getD c (Sum.inl 0) = Sum.inl p.1) ∨
      (∃ c c', c < pat.s ∧ c < c' ∧ p = (pat.tCard + c, pat.tCard + c') ∧
        pat.f.getD c (Sum.inl 0) = Sum.inr c') := by
    intro p
    simp only [FolioApexSnapPattern.allEdges, List.mem_append, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ((h | ⟨c, hc, hEq⟩) | ⟨c, hc, hEq⟩)
      · exact Or.inl h
      · cases hfc : pat.f.getD c (Sum.inl 0) with
        | inl u =>
          rw [hfc] at hEq; simp only [Option.some.injEq] at hEq
          exact Or.inr (Or.inl ⟨c, hc, by rw [← hEq], by rw [← hEq]; exact hfc⟩)
        | inr c' => rw [hfc] at hEq; cases hEq
      · cases hfc : pat.f.getD c (Sum.inl 0) with
        | inl u => rw [hfc] at hEq; cases hEq
        | inr c' =>
          rw [hfc] at hEq; simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hEq
          exact Or.inr (Or.inr ⟨c, c', hc, hEq.1, hEq.2.symm, hfc⟩)
    · rintro (h | ⟨c, hc, hp2, hfc⟩ | ⟨c, c', hc, hcc', hp, hfc⟩)
      · exact Or.inl (Or.inl h)
      · refine Or.inl (Or.inr ⟨c, hc, ?_⟩)
        rw [hfc]; exact congrArg some (Prod.ext rfl hp2.symm)
      · refine Or.inr ⟨c, hc, ?_⟩
        rw [hfc]; simp only [hcc', ↓reduceIte]; exact congrArg some hp.symm
  have hlt : ∀ e ∈ pat.allEdges, e.1 < e.2 ∧ e.2 < pat.tCard + pat.s := by
    intro e he
    rcases (hmem_all e).mp he with h | ⟨c, hc, he2, hfc⟩ | ⟨c, c', hc, hcc', rfl, hfc⟩
    · have := hed_lt e h; wr_omega
    · have hok := hf_ok c hc; rw [hfc] at hok; dsimp at hok; wr_omega
    · have hok := hf_ok c hc; rw [hfc] at hok; dsimp at hok; wr_omega
  have hnd : pat.allEdges.Nodup := by
    unfold FolioApexSnapPattern.allEdges
    have hnd2 : ((List.range pat.s).filterMap fun c =>
        match pat.f.getD c (Sum.inl 0) with | Sum.inl u => some (u, pat.tCard + c) | Sum.inr _ => none).Nodup := by
      refine List.Nodup.filterMap ?_ List.nodup_range
      intro c₁ c₂ p h1 h2
      cases hf1 : pat.f.getD c₁ (Sum.inl 0) <;> rw [hf1] at h1
      · cases hf2 : pat.f.getD c₂ (Sum.inl 0) <;> rw [hf2] at h2
        · dsimp only at h1 h2; injection h1 with h1'; injection h2 with h2'
          have : pat.tCard + c₁ = pat.tCard + c₂ := (congrArg Prod.snd h1').trans (congrArg Prod.snd h2').symm
          wr_omega
        · cases h2
      · cases h1
    have hnd3 : ((List.range pat.s).filterMap fun c =>
        match pat.f.getD c (Sum.inl 0) with | Sum.inr c' => if c < c' then some (pat.tCard + c, pat.tCard + c') else none | Sum.inl _ => none).Nodup := by
      refine List.Nodup.filterMap ?_ List.nodup_range
      intro c₁ c₂ p h1 h2
      cases hf1 : pat.f.getD c₁ (Sum.inl 0) <;> rw [hf1] at h1
      · cases h1
      · cases hf2 : pat.f.getD c₂ (Sum.inl 0) <;> rw [hf2] at h2
        · cases h2
        · dsimp only at h1 h2
          split_ifs at h1
          · split_ifs at h2
            · injection h1 with h1'; injection h2 with h2'
              have : pat.tCard + c₁ = pat.tCard + c₂ := (congrArg Prod.fst h1').trans (congrArg Prod.fst h2').symm
              wr_omega
            · cases h2
          · cases h1
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hed_nd, hnd2, fun e he1 e' he2 heq => ?_⟩, hnd3, fun e he12 e' he3 heq => ?_⟩
    · subst heq
      have h1 := (hed_lt e he1).2
      rw [List.mem_filterMap] at he2
      obtain ⟨c, _, hEq⟩ := he2
      cases hfc : pat.f.getD c (Sum.inl 0) <;> rw [hfc] at hEq
      · dsimp only at hEq; injection hEq with hEq'
        have : e.2 = pat.tCard + c := (congrArg Prod.snd hEq').symm
        wr_omega
      · cases hEq
    · subst heq
      rw [List.mem_filterMap] at he3
      obtain ⟨c, _, hEq⟩ := he3
      cases hfc : pat.f.getD c (Sum.inl 0) <;> rw [hfc] at hEq
      · cases hEq
      · dsimp only at hEq
        split_ifs at hEq
        · injection hEq with hEq'
          have he1_ge : pat.tCard ≤ e.1 := by have := congrArg Prod.fst hEq'; wr_omega
          rw [List.mem_append] at he12
          rcases he12 with h1 | h2
          · have := hed_lt e h1; wr_omega
          · rw [List.mem_filterMap] at h2
            obtain ⟨c₂, hc₂, hEq₂⟩ := h2
            rw [List.mem_range] at hc₂
            cases hfc₂ : pat.f.getD c₂ (Sum.inl 0) <;> rw [hfc₂] at hEq₂
            · dsimp only at hEq₂; injection hEq₂ with hEq₂'
              have hok := hf_ok c₂ hc₂; rw [hfc₂] at hok; dsimp at hok
              have := congrArg Prod.fst hEq₂'; wr_omega
            · cases hEq₂
  refine ⟨hlt, hnd, fun u v => ?_⟩
  simp only [FolioApexSnapPattern.toH']
  constructor
  · rintro ⟨_, _, _, h⟩; exact h
  · intro h
    rcases h with h1 | h2
    · have := hlt (u, v) h1; exact ⟨by wr_omega, by wr_omega, by wr_omega, Or.inl h1⟩
    · have := hlt (v, u) h2; exact ⟨by wr_omega, by wr_omega, by wr_omega, Or.inr h2⟩

/-- **Ambient-graph soundness of `hasAmbientBool`:**
For every valid pattern `pat` (`pat.IsValid M aPlusM η`), there exists a root-free ambient graph
`H : RootedGraph` with `H.graph.verts ∩ pat.toH'.graph.verts = Finset.range pat.tCard`,
`H.graph.edgePairs.card + H.graph.isolatedVerts.card ≤ M`, and `IsSdEta H η pat.toH'`. -/
public theorem exists_ambient_of_valid {M aPlusM η : ℕ} {pat : FolioApexSnapPattern}
    (hv : pat.IsValid M aPlusM η) :
    ∃ H : RootedGraph,
      H.roots = ∅ ∧
      pat.toH'.graph.verts ∩ H.graph.verts = Finset.range pat.tCard ∧
      H.graph.edgePairs.card + H.graph.isolatedVerts.card ≤ M ∧
      IsSdEta H η pat.toH' := by
  classical
  have hv_copy := hv
  obtain ⟨htM, hed_nd, hed_lt, _, _, _, hsη, hf_len, hf_ok, hamb⟩ := hv
  obtain ⟨hall_lt, _, hall_adj⟩ := valid_allEdges_props hv_copy
  unfold FolioApexSnapPattern.hasAmbientBool at hamb
  simp only [List.any_eq_true, List.mem_range] at hamb
  obtain ⟨d, hd, hcheck⟩ := hamb
  wr_set nH := pat.tCard + d
  have hMbase : ¬ M < pat.edges.length := by intro h; simp [h] at hcheck
  simp only [hMbase, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at hcheck
  obtain ⟨extra, hextra_mem, hsz, hdeg⟩ := hcheck
  rw [mem_subsetsAtMost_hasAmb_iff] at hextra_mem
  obtain ⟨hpair_nd, hpair_mem⟩ := allPairs_nodup_mem nH
  have hextra_nd : extra.Nodup := hextra_mem.1.nodup (hpair_nd.filter _)
  have hextra_lt : ∀ e ∈ extra, e.1 < e.2 ∧ e.2 < nH := fun e he =>
    (hpair_mem e).mp (List.mem_filter.mp (hextra_mem.1.subset he)).1
  have hextra_disj : ∀ e ∈ extra, e ∉ pat.edges := fun e he => by
    have h := (List.mem_filter.mp (hextra_mem.1.subset he)).2
    simpa [List.contains_iff_mem] using h
  let E := pat.edges ++ extra
  have hE_nd : E.Nodup := List.nodup_append.mpr ⟨hed_nd, hextra_nd, fun e h1 _ h2 heq => hextra_disj e (heq ▸ h2) h1⟩
  have hE_lt : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < nH := fun e he => by
    rw [List.mem_append] at he
    rcases he with h1 | h2
    · have := hed_lt e h1; wr_omega
    · exact hextra_lt e h2
  -- Shift vertices `tCard .. nH - 1` of `H` above `pat.tCard + pat.s` so `V(H') ∩ V(H) = range tCard`!
  let shift : ℕ → ℕ := fun v => if v < pat.tCard then v else pat.tCard + pat.s + v
  have hshift_inj : Function.Injective shift := by
    intro a b hab; dsimp only [shift] at hab; split_ifs at hab <;> wr_omega
  let H : RootedGraph :=
    { graph :=
        { verts := (Finset.range nH).image shift
          adj :=
            { Adj := fun x y => ∃ e ∈ E, (x = shift e.1 ∧ y = shift e.2) ∨ (x = shift e.2 ∧ y = shift e.1)
              symm := ⟨fun _ _ ⟨e, he, h⟩ => ⟨e, he, h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩⟩
              loopless := ⟨fun x ⟨e, he, h⟩ => by
                have hlt := (hE_lt e he).1
                rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have := hshift_inj (h1.symm.trans h2); wr_omega
                · have := hshift_inj (h1.symm.trans h2); wr_omega⟩ }
          adj_verts := fun x y ⟨e, he, h⟩ => by
            have hlt := hE_lt e he
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by wr_omega)),
                     Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt.2)⟩
            · exact ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt.2),
                     Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by wr_omega))⟩ }
      roots := ∅
      roots_sub := Finset.empty_subset _
      label := id
      label_inj _ h := by simp at h }
  have hinter : pat.toH'.graph.verts ∩ H.graph.verts = Finset.range pat.tCard := by
    ext x
    simp only [FolioApexSnapPattern.toH', H, Finset.mem_inter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, v, hv, rfl⟩
      dsimp only [shift] at hx ⊢
      split_ifs at hx ⊢ with h; exact h; wr_omega
    · intro hx
      exact ⟨by wr_omega, x, by wr_omega, by simp [shift, hx]⟩
  -- Compare `H.graph.deg (shift v)` with `(E.filter fun e => e.1 == v || e.2 == v).length`!
  have hdeg_eq : ∀ v < nH, H.graph.deg (shift v) = (E.filter fun e => e.1 == v || e.2 == v).length := by
    intro v hv
    let Ev := E.filter fun e => e.1 == v || e.2 == v
    have hEv_nd : Ev.Nodup := hE_nd.filter _
    let other : ℕ × ℕ → ℕ := fun e => if e.1 = v then shift e.2 else shift e.1
    have hset : H.graph.verts.filter (fun w => H.graph.adj.Adj (shift v) w) = (Ev.map other).toFinset := by
      ext w
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, Ev, List.mem_filter,
        Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨_, e, he, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · have he1 : e.1 = v := hshift_inj h1.symm
          exact ⟨e, ⟨he, Or.inl he1⟩, by simp [other, he1]⟩
        · have he2 : e.2 = v := hshift_inj h1.symm
          have he1 : e.1 ≠ v := by have := (hE_lt e he).1; wr_omega
          exact ⟨e, ⟨he, Or.inr he2⟩, by simp [other, he1]⟩
      · rintro ⟨e, ⟨he, hev | hev⟩, rfl⟩
        · have hlt := hE_lt e he
          have hoth : other e = shift e.2 := by simp [other, hev]
          rw [hoth]
          refine ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt.2), e, he, Or.inl ⟨by rw [hev], rfl⟩⟩
        · have hlt := hE_lt e he
          have he1 : e.1 ≠ v := by wr_omega
          have hoth : other e = shift e.1 := by simp [other, he1]
          rw [hoth]
          refine ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by wr_omega)), e, he, Or.inr ⟨by rw [hev], rfl⟩⟩
    have hmap_nd : (Ev.map other).Nodup := by
      refine hEv_nd.map_on fun e₁ he₁ e₂ he₂ heq => ?_
      simp only [Ev, List.mem_filter, Bool.or_eq_true, beq_iff_eq] at he₁ he₂
      have h1 := hE_lt e₁ he₁.1; have h2 := hE_lt e₂ he₂.1
      dsimp only [other] at heq
      split_ifs at heq with a1 a2 a2
      · exact Prod.ext (a1.trans a2.symm) (hshift_inj heq)
      · have : e₂.2 = v := he₂.2.resolve_left a2
        have := hshift_inj heq; wr_omega
      · have : e₁.2 = v := he₁.2.resolve_left a1
        have := hshift_inj heq; wr_omega
      · have b1 : e₁.2 = v := he₁.2.resolve_left a1
        have b2 : e₂.2 = v := he₂.2.resolve_left a2
        exact Prod.ext (hshift_inj heq) (b1.trans b2.symm)
    have hdeg_f : H.graph.deg (shift v) = (H.graph.verts.filter (fun w => H.graph.adj.Adj (shift v) w)).card := by
      unfold FinSimpleGraph.deg; congr 1; ext w; simp
    rw [hdeg_f, hset, List.toFinset_card_of_nodup hmap_nd, List.length_map]
  have hedge_card : H.graph.edgePairs.card = E.length := by
    have hset : H.graph.edgePairs = (E.map fun e => (shift e.1, shift e.2)).toFinset := by
      ext ⟨x, y⟩
      simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product,
        List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨⟨_, _⟩, hxy, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨e, he, rfl⟩
        · have hlt := (hE_lt e he).1
          have hmono : ∀ a b, a < b → shift a < shift b := fun a b hab => by
            dsimp only [shift]; split_ifs <;> wr_omega
          have := hmono e.1 e.2 hlt; wr_omega
      · rintro ⟨e, he, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have hlt := hE_lt e he
        have hmono : shift e.1 < shift e.2 := by dsimp only [shift]; split_ifs <;> wr_omega
        exact ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by wr_omega)),
                Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt.2)⟩,
          hmono, e, he, Or.inl ⟨rfl, rfl⟩⟩
    have hnd : (E.map fun e => (shift e.1, shift e.2)).Nodup :=
      hE_nd.map fun e₁ e₂ h => Prod.ext (hshift_inj (congrArg Prod.fst h)) (hshift_inj (congrArg Prod.snd h))
    rw [hset, List.toFinset_card_of_nodup hnd, List.length_map]
  have hiso_card : H.graph.isolatedVerts.card =
      ((List.range nH).filter fun v => (E.filter fun e => e.1 == v || e.2 == v).length == 0).length := by
    let isoL := (List.range nH).filter fun v => (E.filter fun e => e.1 == v || e.2 == v).length == 0
    have hset : H.graph.isolatedVerts = (isoL.map shift).toFinset := by
      ext x
      simp only [FinSimpleGraph.isolatedVerts, Finset.mem_filter, List.mem_toFinset, List.mem_map,
        isoL, List.mem_filter, List.mem_range, beq_iff_eq]
      constructor
      · rintro ⟨hx, hno⟩
        simp only [H, Finset.mem_image, Finset.mem_range] at hx
        obtain ⟨v, hv, rfl⟩ := hx
        refine ⟨v, ⟨hv, ?_⟩, rfl⟩
        rw [← hdeg_eq v hv]
        unfold FinSimpleGraph.deg
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; simp only [Finset.mem_filter] at hw; exact hno w hw.1 hw.2
      · rintro ⟨v, ⟨hv, hd0⟩, rfl⟩
        refine ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hv), fun w hw hadj => ?_⟩
        rw [← hdeg_eq v hv] at hd0
        unfold FinSimpleGraph.deg at hd0
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hd0
        exact hd0 w (by simp [hw, hadj])
    have hnd : (isoL.map shift).Nodup := (List.nodup_range.filter _).map hshift_inj
    rw [hset, List.toFinset_card_of_nodup hnd, List.length_map]
  refine ⟨H, rfl, hinter, by rw [hedge_card, hiso_card]; exact hsz, ?_⟩
  -- Verify `IsSdEta H η pat.toH'`!
  refine ⟨by simp [FolioApexSnapPattern.toH', H], fun _ h => by simp [FolioApexSnapPattern.toH'] at h, ?_, ?_, ?_, ?_⟩
  · -- Subgraph on `V(H') ∩ V(H) = range tCard`
    intro u v hu hv hadj
    have hu' : u < pat.tCard := Finset.mem_range.mp (hinter ▸ Finset.mem_inter.mpr ⟨(pat.toH'.graph.adj_verts u v hadj).1, hu⟩)
    have hv' : v < pat.tCard := Finset.mem_range.mp (hinter ▸ Finset.mem_inter.mpr ⟨(pat.toH'.graph.adj_verts u v hadj).2, hv⟩)
    rw [hall_adj] at hadj
    have hmem_base : ∀ a b, a < pat.tCard → b < pat.tCard → (a, b) ∈ pat.allEdges → (a, b) ∈ pat.edges := by
      intro a b _ hb hab
      simp only [FolioApexSnapPattern.allEdges, List.mem_append, List.mem_filterMap, List.mem_range] at hab
      rcases hab with (h1 | ⟨c, _, h2⟩) | ⟨c, _, h2⟩
      · exact h1
      · cases hfc : pat.f.getD c (Sum.inl 0) <;> rw [hfc] at h2
        · dsimp only at h2; injection h2 with h2'; have := congrArg Prod.snd h2'; wr_omega
        · cases h2
      · cases hfc : pat.f.getD c (Sum.inl 0) <;> rw [hfc] at h2
        · cases h2
        · dsimp only at h2; split_ifs at h2
          injection h2 with h2'; have := congrArg Prod.snd h2'; wr_omega
    rcases hadj with h1 | h2
    · refine ⟨(u, v), List.mem_append_left _ (hmem_base u v hu' hv' h1), Or.inl ⟨by simp [shift, hu'], by simp [shift, hv']⟩⟩
    · refine ⟨(v, u), List.mem_append_left _ (hmem_base v u hv' hu' h2), Or.inr ⟨by simp [shift, hu'], by simp [shift, hv']⟩⟩
  · -- Unique neighbor for every new vertex `u ∈ V(H') \ V(H)` (i.e. `u = tCard + c`, `c < s`)
    intro u hu
    have hu_range : u ∈ Finset.range (pat.tCard + pat.s) ∧ u ∉ Finset.range pat.tCard := by
      have := Finset.mem_sdiff.mp hu
      refine ⟨this.1, fun h => this.2 ?_⟩
      simp only [H, Finset.mem_image, Finset.mem_range]
      exact ⟨u, by have := Finset.mem_range.mp h; wr_omega, by simp [shift, Finset.mem_range.mp h]⟩
    have hc : u - pat.tCard < pat.s := by
      have := Finset.mem_range.mp hu_range.1; have := Finset.mem_range.not.mp hu_range.2; wr_omega
    wr_set c := u - pat.tCard
    have hu_eq : u = pat.tCard + c := by
      have := Finset.mem_range.not.mp hu_range.2; wr_omega
    have hok := hf_ok c hc
    cases hfc : pat.f.getD c (Sum.inl 0) with
    | inl v =>
      rw [hfc] at hok; dsimp at hok
      refine ⟨v, ?_, ?_⟩
      · show pat.toH'.graph.adj.Adj u v
        rw [hall_adj]; right
        simp only [FolioApexSnapPattern.allEdges, List.mem_append, List.mem_filterMap, List.mem_range]
        exact Or.inl (Or.inr ⟨c, hc, by rw [hfc, hu_eq]⟩)
      · intro w hw
        change pat.toH'.graph.adj.Adj u w at hw
        rw [hall_adj] at hw
        simp only [FolioApexSnapPattern.allEdges, List.mem_append, List.mem_filterMap, List.mem_range] at hw
        rcases hw with ((h1 | ⟨c', hc', h2⟩) | ⟨c', hc', h2⟩) | ((h1 | ⟨c', hc', h2⟩) | ⟨c', hc', h2⟩)
        · have := hed_lt _ h1; wr_omega
        · cases hfc' : pat.f.getD c' (Sum.inl 0) <;> rw [hfc'] at h2
          · dsimp only at h2; injection h2 with h2'
            have hok' := hf_ok c' hc'; rw [hfc'] at hok'; dsimp at hok'
            have := congrArg Prod.fst h2'; wr_omega
          · cases h2
        · cases hfc' : pat.f.getD c' (Sum.inl 0) <;> rw [hfc'] at h2
          · cases h2
          · dsimp only at h2; split_ifs at h2
            injection h2 with h2'
            have hcEq : c' = c := by have := congrArg Prod.fst h2'; wr_omega
            rw [hcEq, hfc] at hfc'; cases hfc'
        · have := hed_lt _ h1; wr_omega
        · cases hfc' : pat.f.getD c' (Sum.inl 0) <;> rw [hfc'] at h2
          · dsimp only at h2; injection h2 with h2'
            have hcEq : c' = c := by have := congrArg Prod.snd h2'; wr_omega
            have hwEq : _ = w := congrArg Prod.fst h2'
            rw [hcEq, hfc] at hfc'; injection hfc' with hvEq; wr_omega
          · cases h2
        · cases hfc' : pat.f.getD c' (Sum.inl 0) with
          | inl _ => rw [hfc'] at h2; cases h2
          | inr c'' =>
            rw [hfc'] at h2; dsimp only at h2; split_ifs at h2
            injection h2 with h2'
            have hok' := hf_ok c' hc'; rw [hfc'] at hok'; dsimp at hok'
            have hc2 : c = c'' := by have := congrArg Prod.snd h2'; wr_omega
            rw [← hc2, hfc] at hok'; cases hok'.2.2
    | inr c' =>
      rw [hfc] at hok; dsimp at hok
      refine ⟨pat.tCard + c', ?_, ?_⟩
      · show pat.toH'.graph.adj.Adj u (pat.tCard + c')
        rw [hall_adj]
        rcases lt_or_gt_of_ne (Ne.symm hok.2.1) with hlt | hgt
        · left; simp only [FolioApexSnapPattern.allEdges, List.mem_append, List.mem_filterMap, List.mem_range]
          exact Or.inr ⟨c, hc, by rw [hfc]; simp only [hlt, ↓reduceIte, hu_eq]⟩
        · right; simp only [FolioApexSnapPattern.allEdges, List.mem_append, List.mem_filterMap, List.mem_range]
          exact Or.inr ⟨c', hok.1, by rw [hok.2.2]; simp only [hgt, ↓reduceIte, hu_eq]⟩
      · intro w hw
        change pat.toH'.graph.adj.Adj u w at hw
        rw [hall_adj] at hw
        simp only [FolioApexSnapPattern.allEdges, List.mem_append, List.mem_filterMap, List.mem_range] at hw
        rcases hw with ((h1 | ⟨k, hk, h2⟩) | ⟨k, hk, h2⟩) | ((h1 | ⟨k, hk, h2⟩) | ⟨k, hk, h2⟩)
        · have := hed_lt _ h1; wr_omega
        · cases hfk : pat.f.getD k (Sum.inl 0) <;> rw [hfk] at h2
          · dsimp only at h2; injection h2 with h2'
            have hok' := hf_ok k hk; rw [hfk] at hok'; dsimp at hok'
            have := congrArg Prod.fst h2'; wr_omega
          · cases h2
        · cases hfk : pat.f.getD k (Sum.inl 0) <;> rw [hfk] at h2
          · cases h2
          · dsimp only at h2; split_ifs at h2
            injection h2 with h2'
            have hkEq : k = c := by have := congrArg Prod.fst h2'; wr_omega
            have hwEq := congrArg Prod.snd h2'
            rw [hkEq, hfc] at hfk; injection hfk with hcEq; wr_omega
        · have := hed_lt _ h1; wr_omega
        · cases hfk : pat.f.getD k (Sum.inl 0) <;> rw [hfk] at h2
          · dsimp only at h2; injection h2 with h2'
            have hkEq : k = c := by have := congrArg Prod.snd h2'; wr_omega
            rw [hkEq, hfc] at hfk; cases hfk
          · cases h2
        · cases hfk : pat.f.getD k (Sum.inl 0) with
          | inl _ => rw [hfk] at h2; cases h2
          | inr c'' =>
            rw [hfk] at h2; dsimp only at h2; split_ifs at h2
            injection h2 with h2'
            have hok' := hf_ok k hk; rw [hfk] at hok'; dsimp at hok'
            have hce : c'' = c := by have := congrArg Prod.snd h2'; wr_omega
            have hwEq := congrArg Prod.fst h2'
            rw [hce, hfc] at hok'; injection hok'.2.2 with hkEq; wr_omega
  · -- Degree bound: for `v ∈ V(H') ∩ V(H) = range tCard`, `newDeg v ≤ H.graph.deg v`
    intro v hv
    rw [hinter, Finset.mem_range] at hv
    have hshift_v : shift v = v := by simp [shift, hv]
    have hdeg_v : H.graph.deg v = (E.filter fun e => e.1 == v || e.2 == v).length := by
      simpa only [hshift_v] using hdeg_eq v (by wr_omega)
    rw [hdeg_v]
    have hle := hdeg v hv
    -- Show `((V(H') \ V(H)).filter (H'.adj v ·)).card = pat.newDeg v`!
    have hcard_new : ((pat.toH'.graph.verts \ H.graph.verts).filter fun u => pat.toH'.graph.adj.Adj v u).card =
        pat.newDeg v := by
      have hset : (pat.toH'.graph.verts \ H.graph.verts).filter (fun u => pat.toH'.graph.adj.Adj v u) =
          (((List.range pat.s).filter fun c => decide (pat.f.getD c (Sum.inl 0) = Sum.inl v)).map (pat.tCard + ·)).toFinset := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset, List.mem_map,
          List.mem_filter, List.mem_range, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨huV, huH⟩, hadj⟩
          have hu_ge : pat.tCard ≤ u := by
            by_contra hlt; apply huH
            simp only [H, Finset.mem_image, Finset.mem_range]
            exact ⟨u, by wr_omega, by simp [shift, show u < pat.tCard by wr_omega]⟩
          have hc : u - pat.tCard < pat.s := by simp only [FolioApexSnapPattern.toH', Finset.mem_range] at huV; wr_omega
          refine ⟨u - pat.tCard, ⟨hc, ?_⟩, by wr_omega⟩
          rw [hall_adj] at hadj
          simp only [FolioApexSnapPattern.allEdges, List.mem_append, List.mem_filterMap, List.mem_range] at hadj
          rcases hadj with ((h1 | ⟨k, hk, h2⟩) | ⟨k, hk, h2⟩) | ((h1 | ⟨k, hk, h2⟩) | ⟨k, hk, h2⟩)
          · have := hed_lt _ h1; wr_omega
          · cases hfk : pat.f.getD k (Sum.inl 0) <;> rw [hfk] at h2
            · dsimp only at h2; injection h2 with h2'
              have hkEq : k = u - pat.tCard := by have := congrArg Prod.snd h2'; wr_omega
              have hvEq : _ = v := congrArg Prod.fst h2'
              dsimp only at hvEq; rw [← hkEq, hfk, hvEq]
            · cases h2
          · cases hfk : pat.f.getD k (Sum.inl 0) <;> rw [hfk] at h2
            · cases h2
            · dsimp only at h2; split_ifs at h2
              injection h2 with h2'; have := congrArg Prod.fst h2'; wr_omega
          · have := hed_lt _ h1; wr_omega
          · cases hfk : pat.f.getD k (Sum.inl 0) <;> rw [hfk] at h2
            · dsimp only at h2; injection h2 with h2'; have := congrArg Prod.snd h2'; wr_omega
            · cases h2
          · cases hfk : pat.f.getD k (Sum.inl 0) <;> rw [hfk] at h2
            · cases h2
            · dsimp only at h2; split_ifs at h2
              injection h2 with h2'; have := congrArg Prod.snd h2'; wr_omega
        · rintro ⟨c, ⟨hc, hfc⟩, rfl⟩
          refine ⟨⟨Finset.mem_range.mpr (by wr_omega), ?_⟩, ?_⟩
          · simp only [H, Finset.mem_image, Finset.mem_range, not_exists, not_and]
            intro w _ hw; dsimp only [shift] at hw; split_ifs at hw <;> wr_omega
          · rw [hall_adj]; left
            simp only [FolioApexSnapPattern.allEdges, List.mem_append, List.mem_filterMap, List.mem_range]
            exact Or.inl (Or.inr ⟨c, hc, by rw [hfc]⟩)
      have hnd : (((List.range pat.s).filter fun c => decide (pat.f.getD c (Sum.inl 0) = Sum.inl v)).map (pat.tCard + ·)).Nodup :=
        (List.nodup_range.filter _).map (fun _ _ h => by wr_omega)
      rw [hset, List.toFinset_card_of_nodup hnd, List.length_map]
      unfold FolioApexSnapPattern.newDeg
      have hlen_f : ((List.range pat.s).filter fun c => decide (pat.f.getD c (Sum.inl 0) = Sum.inl v)).length =
          (pat.f.filter fun x => decide (x = Sum.inl v)).length := by
        have hmap : pat.f = (List.range pat.s).map (fun c => pat.f.getD c (Sum.inl 0)) := by
          apply List.ext_getElem (by simp [hf_len])
          intro i h1 h2; rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h1]
        conv_rhs => rw [hmap, List.filter_map, List.length_map]
        rfl
      exact hlen_f
    rw [hcard_new]
    exact hle
  · -- `|V(H') \ V(H)| ≤ η`
    have hsub : pat.toH'.graph.verts \ H.graph.verts ⊆ (Finset.range pat.s).image (pat.tCard + ·) := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
      simp only [FolioApexSnapPattern.toH', Finset.mem_range] at hx1
      have hge : pat.tCard ≤ x := by
        by_contra hlt; apply hx2
        simp only [H, Finset.mem_image, Finset.mem_range]
        exact ⟨x, by wr_omega, by simp [shift, show x < pat.tCard by wr_omega]⟩
      exact Finset.mem_image.mpr ⟨x - pat.tCard, Finset.mem_range.mpr (by wr_omega), by wr_omega⟩
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp [hsη]))

open Classical in
/-- **Ambient-graph completeness of `hasAmbientBool`:**
For any `PartialSolution P` of `I` in `W_ws`, the pattern extracted from `I.camera W_ws ℓ η P`
passes `hasAmbientBool I.snapBound = true`. -/
private theorem hasAmbientBool_of_partialSolution {I : FlpszInstance} {q ℓ η : ℕ}
    {W_ws : Workspace I.D.plane (2 * q)} (P : I.PartialSolution W_ws ℓ η)
    {pat : FolioApexSnapPattern}
    (htCard : pat.tCard = P.tList.length)
    (hedges_nd : pat.edges.Nodup)
    (hedges_mem : ∀ e, e ∈ pat.edges ↔
      e.1 < e.2 ∧ ∃ (h1 : e.1 < P.tList.length) (h2 : e.2 < P.tList.length),
        P.H'.graph.adj.Adj (P.tList[e.1]'h1) (P.tList[e.2]'h2))
    (hnewDeg : ∀ u (hu : u < P.tList.length),
      pat.newDeg u = ((P.H'.graph.verts \ P.H.graph.verts).filter fun w =>
        P.H'.graph.adj.Adj (P.tList[u]'hu) w).card) :
    pat.hasAmbientBool I.snapBound = true := by
  classical
  wr_set M := I.snapBound
  -- Count `|V(H)| ≤ 2 * |E(H)| + is(H) ≤ 2 * M`!
  have hH_card : P.H.graph.verts.card ≤ 2 * M := by
    have hnoniso : (P.H.graph.verts \ P.H.graph.isolatedVerts).card ≤ 2 * P.H.graph.edgePairs.card := by
      have hsub : P.H.graph.verts \ P.H.graph.isolatedVerts ⊆
          P.H.graph.edgePairs.image Prod.fst ∪ P.H.graph.edgePairs.image Prod.snd := by
        intro v hv
        obtain ⟨hvV, hvnIso⟩ := Finset.mem_sdiff.mp hv
        simp only [FinSimpleGraph.isolatedVerts, Finset.mem_filter, hvV, true_and, not_forall, not_not] at hvnIso
        obtain ⟨w, hwV, hvw⟩ := hvnIso
        rcases lt_or_gt_of_ne (P.H.graph.adj.ne_of_adj hvw) with hlt | hgt
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(v, w),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvV, hwV⟩, hlt, hvw⟩, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(w, v),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hwV, hvV⟩, hgt, hvw.symm⟩, rfl⟩)
      calc (P.H.graph.verts \ P.H.graph.isolatedVerts).card
          ≤ (P.H.graph.edgePairs.image Prod.fst ∪ P.H.graph.edgePairs.image Prod.snd).card := Finset.card_le_card hsub
        _ ≤ (P.H.graph.edgePairs.image Prod.fst).card + (P.H.graph.edgePairs.image Prod.snd).card := Finset.card_union_le _ _
        _ ≤ P.H.graph.edgePairs.card + P.H.graph.edgePairs.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * P.H.graph.edgePairs.card := by wr_omega
    have hiso_sub : P.H.graph.isolatedVerts ⊆ P.H.graph.verts := Finset.filter_subset _ _
    have hsplit := Finset.card_sdiff_add_card_eq_card hiso_sub
    have hsz := P.H_size
    wr_omega
  -- Order `V(H)` as `L_H = P.tList ++ (P.H.graph.verts \ P.T_set).toList`, length `nH = |V(H)| ≤ 2 * M`!
  let restL := (P.H.graph.verts \ P.T_set).toList
  let LH := P.tList ++ restL
  have hT_sub_H : P.T_set ⊆ P.H.graph.verts := Finset.inter_subset_right
  have hLH_nd : LH.Nodup := List.nodup_append.mpr ⟨P.tList_nodup, Finset.nodup_toList _, fun x hx1 _ hx2 heq =>
    (Finset.mem_sdiff.mp (Finset.mem_toList.mp (heq ▸ hx2))).2 (P.mem_tList.mp hx1)⟩
  have hLH_mem : ∀ x, x ∈ LH ↔ x ∈ P.H.graph.verts := fun x => by
    simp only [LH, restL, List.mem_append, P.mem_tList, Finset.mem_toList, Finset.mem_sdiff]
    exact ⟨fun h => h.elim (fun h1 => hT_sub_H h1) And.left,
      fun h => by by_cases hx : x ∈ P.T_set; exact Or.inl hx; exact Or.inr ⟨h, hx⟩⟩
  have hLH_len : LH.length = P.H.graph.verts.card := by
    rw [← List.toFinset_card_of_nodup hLH_nd]; congr 1; ext x; rw [List.mem_toFinset, hLH_mem]
  wr_set nH := LH.length
  have ht_le_nH : pat.tCard ≤ nH := by simp [htCard, nH, LH]
  have hnH_le : nH ≤ 2 * M := hLH_len ▸ hH_card
  -- Map edges of `H` to pairs `(i, j)` (`i < j < nH`), splitting into `pat.edges` + `extraS`!
  let allH : Finset (ℕ × ℕ) :=
    ((Finset.range nH ×ˢ Finset.range nH).filter fun e =>
      e.1 < e.2 ∧ ∃ (h1 : e.1 < nH) (h2 : e.2 < nH), P.H.graph.adj.Adj (LH[e.1]'h1) (LH[e.2]'h2))
  have hallH_card : allH.card = P.H.graph.edgePairs.card := by
    refine Finset.card_bij (fun e he =>
      have h1 : e.1 < nH := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
      have h2 : e.2 < nH := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2
      if LH[e.1]'h1 < LH[e.2]'h2 then (LH[e.1]'h1, LH[e.2]'h2) else (LH[e.2]'h2, LH[e.1]'h1)) ?_ ?_ ?_
    · intro e he
      obtain ⟨_, h1, h2, hadj⟩ := (Finset.mem_filter.mp he).2
      have hne : LH[e.1]'h1 ≠ LH[e.2]'h2 := P.H.graph.adj.ne_of_adj hadj
      dsimp only; split_ifs with hlt
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hLH_mem _).mp (List.getElem_mem h1), (hLH_mem _).mp (List.getElem_mem h2)⟩, hlt, hadj⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hLH_mem _).mp (List.getElem_mem h2), (hLH_mem _).mp (List.getElem_mem h1)⟩, by wr_omega, hadj.symm⟩
    · intro e₁ he₁ e₂ he₂ heq
      obtain ⟨hlt1, h11, h12, _⟩ := (Finset.mem_filter.mp he₁).2
      obtain ⟨hlt2, h21, h22, _⟩ := (Finset.mem_filter.mp he₂).2
      dsimp only at heq
      split_ifs at heq with c1 c2 c2
      · rcases Prod.mk.inj heq with ⟨a, b⟩
        exact Prod.ext ((List.Nodup.getElem_inj_iff hLH_nd).mp a) ((List.Nodup.getElem_inj_iff hLH_nd).mp b)
      · rcases Prod.mk.inj heq with ⟨a, b⟩
        have i1 := (List.Nodup.getElem_inj_iff hLH_nd).mp a
        have i2 := (List.Nodup.getElem_inj_iff hLH_nd).mp b; wr_omega
      · rcases Prod.mk.inj heq with ⟨a, b⟩
        have i1 := (List.Nodup.getElem_inj_iff hLH_nd).mp a
        have i2 := (List.Nodup.getElem_inj_iff hLH_nd).mp b; wr_omega
      · rcases Prod.mk.inj heq with ⟨a, b⟩
        exact Prod.ext ((List.Nodup.getElem_inj_iff hLH_nd).mp b) ((List.Nodup.getElem_inj_iff hLH_nd).mp a)
    · intro p hp
      obtain ⟨hpV, hlt, hadj⟩ := Finset.mem_filter.mp hp
      obtain ⟨i1, hi1, heq1⟩ := List.mem_iff_getElem.mp ((hLH_mem p.1).mpr (Finset.mem_product.mp hpV).1)
      obtain ⟨i2, hi2, heq2⟩ := List.mem_iff_getElem.mp ((hLH_mem p.2).mpr (Finset.mem_product.mp hpV).2)
      have hne : i1 ≠ i2 := fun h => by subst h; have := heq1.symm.trans heq2; wr_omega
      rcases lt_or_gt_of_ne hne with h12 | h21
      · refine ⟨(i1, i2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi1, Finset.mem_range.mpr hi2⟩,
          h12, hi1, hi2, heq1.symm ▸ heq2.symm ▸ hadj⟩, ?_⟩
        dsimp only; simp only [heq1, heq2, hlt, ↓reduceIte]
      · refine ⟨(i2, i1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi2, Finset.mem_range.mpr hi1⟩,
          h21, hi2, hi1, heq1.symm ▸ heq2.symm ▸ hadj.symm⟩, ?_⟩
        dsimp only; simp only [heq1, heq2, show ¬ p.2 < p.1 by wr_omega, ↓reduceIte]
  have hbase_sub : pat.edges.toFinset ⊆ allH := by
    intro e he
    obtain ⟨hlt, h1, h2, hadj⟩ := (hedges_mem e).mp (List.mem_toFinset.mp he)
    have hi1 : e.1 < nH := by simp [nH, LH]; wr_omega
    have hi2 : e.2 < nH := by simp [nH, LH]; wr_omega
    have hget1 : LH[e.1]'hi1 = P.tList[e.1]'h1 := List.getElem_append_left h1
    have hget2 : LH[e.2]'hi2 = P.tList[e.2]'h2 := List.getElem_append_left h2
    have hm1 : P.tList[e.1]'h1 ∈ P.H.graph.verts := hT_sub_H (P.mem_tList.mp (List.getElem_mem h1))
    have hm2 : P.tList[e.2]'h2 ∈ P.H.graph.verts := hT_sub_H (P.mem_tList.mp (List.getElem_mem h2))
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi1, Finset.mem_range.mpr hi2⟩,
      hlt, hi1, hi2, hget1.symm ▸ hget2.symm ▸ P.H'_sd.2.2.1 _ _ hm1 hm2 hadj⟩
  have hbase_le_M : pat.edges.length ≤ M := by
    rw [← List.toFinset_card_of_nodup hedges_nd]
    exact le_trans (Finset.card_le_card hbase_sub) (by rw [hallH_card]; exact le_trans (Nat.le_add_right _ _) P.H_size)
  let extraS := allH \ pat.edges.toFinset
  obtain ⟨hpair_nd, hpair_mem⟩ := allPairs_nodup_mem nH
  let extraPool := ((List.range nH).flatMap fun u => (List.range (nH - (u + 1))).map fun d => (u, u + 1 + d)).filter
    fun e => !pat.edges.contains e
  have hextra_sub_pool : ∀ e ∈ extraS, e ∈ extraPool := fun e he => by
    obtain ⟨heH, hnb⟩ := Finset.mem_sdiff.mp he
    have hlt := (Finset.mem_filter.mp heH).2.1
    have he2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp heH).1).2
    refine List.mem_filter.mpr ⟨(hpair_mem e).mpr ⟨hlt, he2⟩, ?_⟩
    simp [List.mem_toFinset.not.mp hnb]
  obtain ⟨extra, hextra_sub, hextra_nd, hextra_len, hextra_mem⟩ :=
    sublist_of_subset_nodup (hpair_nd.filter _) extraS hextra_sub_pool
  have hE_len : (pat.edges ++ extra).length = P.H.graph.edgePairs.card := by
    rw [List.length_append, hextra_len, ← List.toFinset_card_of_nodup hedges_nd,
        Nat.add_comm, Finset.card_sdiff_add_card_eq_card hbase_sub, hallH_card]
  have hextra_le : extra.length ≤ M - pat.edges.length := by
    have := P.H_size; rw [List.length_append] at hE_len; wr_omega
  have hE_iff : ∀ e, e ∈ pat.edges ++ extra ↔ e ∈ allH := fun e => by
    rw [List.mem_append, hextra_mem, Finset.mem_sdiff, List.mem_toFinset]
    exact ⟨fun h => h.elim (fun h1 => hbase_sub (List.mem_toFinset.mpr h1)) And.left,
      fun h => by by_cases hb : e ∈ pat.edges; exact Or.inl hb; exact Or.inr ⟨h, hb⟩⟩
  have hE_nd : (pat.edges ++ extra).Nodup := List.nodup_append.mpr ⟨hedges_nd, hextra_nd, fun e h1 _ h2 heq =>
    (Finset.mem_sdiff.mp ((hextra_mem e).mp (heq ▸ h2))).2 (List.mem_toFinset.mpr h1)⟩
  -- Compare degree of `v < nH` in `pat.edges ++ extra` with `P.H.graph.deg (LH[v])`!
  have hdeg_match : ∀ v (hv : v < nH),
      ((pat.edges ++ extra).filter fun e => e.1 == v || e.2 == v).length = P.H.graph.deg (LH[v]'hv) := by
    intro v hv
    let Ev := (pat.edges ++ extra).filter fun e => e.1 == v || e.2 == v
    let other : ℕ × ℕ → ℕ := fun e => if e.1 = v then LH.getD e.2 0 else LH.getD e.1 0
    have hset : (Ev.map other).toFinset = P.H.graph.verts.filter (fun w => P.H.graph.adj.Adj (LH[v]'hv) w) := by
      ext w
      simp only [List.mem_toFinset, List.mem_map, Ev, List.mem_filter, hE_iff, Bool.or_eq_true, beq_iff_eq,
        Finset.mem_filter]
      constructor
      · rintro ⟨e, ⟨heH, h1 | h2⟩, rfl⟩
        · obtain ⟨_, he1, he2, hadj⟩ := (Finset.mem_filter.mp heH).2
          simp only [other, h1, ↓reduceIte, List.getD_eq_getElem _ _ he2]
          have hLH1 : LH[e.1]'he1 = LH[v]'hv := by congr 1
          exact ⟨(hLH_mem _).mp (List.getElem_mem he2), hLH1 ▸ hadj⟩
        · obtain ⟨hlt, he1, he2, hadj⟩ := (Finset.mem_filter.mp heH).2
          have hne : e.1 ≠ v := by wr_omega
          simp only [other, hne, ↓reduceIte, List.getD_eq_getElem _ _ he1]
          have hLH2 : LH[e.2]'he2 = LH[v]'hv := by congr 1
          exact ⟨(hLH_mem _).mp (List.getElem_mem he1), (hLH2 ▸ hadj).symm⟩
      · rintro ⟨hwV, hadj⟩
        obtain ⟨u, hu, hequ⟩ := List.mem_iff_getElem.mp ((hLH_mem w).mpr hwV)
        have hne : v ≠ u := fun h => by subst h; exact P.H.graph.adj.ne_of_adj hadj hequ
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨(v, u), ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hv, Finset.mem_range.mpr hu⟩,
            hlt, hv, hu, hequ.symm ▸ hadj⟩, Or.inl rfl⟩, ?_⟩
          dsimp only [other]; simp only [↓reduceIte]; rw [List.getD_eq_getElem _ _ hu, hequ]
        · refine ⟨(u, v), ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hu, Finset.mem_range.mpr hv⟩,
            hgt, hu, hv, (hequ.symm ▸ hadj).symm⟩, Or.inr rfl⟩, ?_⟩
          dsimp only [other]; simp only [show u ≠ v by wr_omega, ↓reduceIte]; rw [List.getD_eq_getElem _ _ hu, hequ]
    have hnd : (Ev.map other).Nodup := by
      refine (hE_nd.filter _).map_on fun e₁ he₁ e₂ he₂ heq => ?_
      simp only [Ev, List.mem_filter, hE_iff, Bool.or_eq_true, beq_iff_eq] at he₁ he₂
      obtain ⟨hlt1, h11, h12, _⟩ := (Finset.mem_filter.mp he₁.1).2
      obtain ⟨hlt2, h21, h22, _⟩ := (Finset.mem_filter.mp he₂.1).2
      dsimp only [other] at heq
      split_ifs at heq with a1 a2 a2
      · rw [List.getD_eq_getElem _ _ h12, List.getD_eq_getElem _ _ h22] at heq
        exact Prod.ext (a1.trans a2.symm) ((List.Nodup.getElem_inj_iff hLH_nd).mp heq)
      · have b2 : e₂.2 = v := he₂.2.resolve_left a2
        rw [List.getD_eq_getElem _ _ h12, List.getD_eq_getElem _ _ h21] at heq
        have := (List.Nodup.getElem_inj_iff hLH_nd).mp heq; wr_omega
      · have b1 : e₁.2 = v := he₁.2.resolve_left a1
        rw [List.getD_eq_getElem _ _ h11, List.getD_eq_getElem _ _ h22] at heq
        have := (List.Nodup.getElem_inj_iff hLH_nd).mp heq; wr_omega
      · have b1 : e₁.2 = v := he₁.2.resolve_left a1
        have b2 : e₂.2 = v := he₂.2.resolve_left a2
        rw [List.getD_eq_getElem _ _ h11, List.getD_eq_getElem _ _ h21] at heq
        exact Prod.ext ((List.Nodup.getElem_inj_iff hLH_nd).mp heq) (b1.trans b2.symm)
    have hdeg_f : P.H.graph.deg (LH[v]'hv) = (P.H.graph.verts.filter (fun w => P.H.graph.adj.Adj (LH[v]'hv) w)).card := by
      unfold FinSimpleGraph.deg; congr 1
    rw [hdeg_f, ← hset, List.toFinset_card_of_nodup hnd, List.length_map]
  have hiso_match : ((List.range nH).filter fun v =>
      ((pat.edges ++ extra).filter fun e => e.1 == v || e.2 == v).length == 0).length =
      P.H.graph.isolatedVerts.card := by
    let isoIdx := (List.range nH).filter fun v =>
      ((pat.edges ++ extra).filter fun e => e.1 == v || e.2 == v).length == 0
    have hset : (isoIdx.map fun v => LH.getD v 0).toFinset = P.H.graph.isolatedVerts := by
      ext w
      simp only [List.mem_toFinset, List.mem_map, isoIdx, List.mem_filter, List.mem_range, beq_iff_eq,
        FinSimpleGraph.isolatedVerts, Finset.mem_filter]
      constructor
      · rintro ⟨v, ⟨hv, hd0⟩, rfl⟩
        rw [List.getD_eq_getElem _ _ hv]
        rw [hdeg_match v hv] at hd0
        unfold FinSimpleGraph.deg at hd0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hd0
        exact ⟨(hLH_mem _).mp (List.getElem_mem hv), fun u hu hadj => hd0 hu hadj⟩
      · rintro ⟨hwV, hno⟩
        obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp ((hLH_mem w).mpr hwV)
        refine ⟨v, ⟨hv, ?_⟩, List.getD_eq_getElem _ _ hv⟩
        rw [hdeg_match v hv]
        unfold FinSimpleGraph.deg
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun u hu => hno u hu
    have hnd : (isoIdx.map fun v => LH.getD v 0).Nodup := by
      refine (List.nodup_range.filter _).map_on fun v₁ hv₁ v₂ hv₂ heq => ?_
      have h1 : v₁ < nH := List.mem_range.mp (List.mem_filter.mp hv₁).1
      have h2 : v₂ < nH := List.mem_range.mp (List.mem_filter.mp hv₂).1
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at heq
      exact (List.Nodup.getElem_inj_iff hLH_nd).mp heq
    rw [← hset, List.toFinset_card_of_nodup hnd, List.length_map]
  unfold FolioApexSnapPattern.hasAmbientBool
  simp only [List.any_eq_true, List.mem_range]
  refine ⟨nH - pat.tCard, by wr_omega, ?_⟩
  have hnH_eq : pat.tCard + (nH - pat.tCard) = nH := by wr_omega
  simp only [hnH_eq, show ¬ M < pat.edges.length by wr_omega, ↓reduceIte, List.any_eq_true,
    Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨extra, (mem_subsetsAtMost_hasAmb_iff _ _ _).mpr ⟨hextra_sub, hextra_le⟩,
    by rw [hE_len, hiso_match]; exact P.H_size, fun u hu => ?_⟩
  have hu' : u < P.tList.length := by wr_omega
  have hu_nH : u < nH := by wr_omega
  rw [hdeg_match u hu_nH, List.getElem_append_left hu', hnewDeg u hu']
  exact P.H'_sd.2.2.2.2.1 _ (P.mem_tList.mp (List.getElem_mem hu'))

/-! ## Section 4: `patToSnap`, `sat_snapRealizableForm`, and `sat_stampDisj_iff` -/

/-- Convert a valid combinatorial pattern `pat` (`pat.IsValid I.snapBound (a + mA) η`) into a
root-free `CanonicalSnapshot I η` via an apex enumeration `ap : Fin (a + mA) → ℕ` with
`∀ i, ap i ∈ I.A`. -/
public noncomputable def patToSnap (I : FlpszInstance) {a mA η : ℕ}
    (ap : Fin (a + mA) → ℕ) (_hap_mem : ∀ i, ap i ∈ I.A)
    (pat : FolioApexSnapPattern) (hv : pat.IsValid I.snapBound (a + mA) η) : CanonicalSnapshot I η := by
  classical
  have htM : pat.tCard ≤ I.snapBound := hv.1
  have hed_lt := hv.2.2.1
  have htp := hv.2.2.2.1
  have hsη : pat.s ≤ η := hv.2.2.2.2.2.2.1
  have hf_ok := hv.2.2.2.2.2.2.2.2.1
  let eSet : Finset (Sym2 (Fin I.snapBound)) :=
    (pat.edges.attach.map fun ⟨e, he⟩ =>
      s(⟨e.1, by have := hed_lt e he; wr_omega⟩, ⟨e.2, by have := hed_lt e he; wr_omega⟩)).toFinset
  have heCard : eSet.card ≤ I.snapBound :=
    le_trans (List.toFinset_card_le _) (by simp only [List.length_map, List.length_attach]; wr_omega)
  exact
    { T := Finset.univ.filter fun i : Fin I.snapBound => i.1 < pat.tCard
      T' := ∅
      rho := fun _ => none
      edges := eSet
      edges_card := heCard
      out := fun i =>
        if i.1 < pat.tCard then
          Finset.univ.filter fun x : {v : ℕ // v ∈ I.A} =>
            ∃ j : Fin (a + mA), j.1 ∈ pat.outMask.getD i.1 [] ∧ ap j = x.1
        else ∅
      s := ⟨pat.s, Nat.lt_succ_of_le hsη⟩
      f := fun c =>
        match hfc : pat.f.getD c.1 (Sum.inl 0) with
        | Sum.inl u =>
            Sum.inl ⟨u, by have := hf_ok c.1 c.2; rw [hfc] at this; dsimp at this; wr_omega⟩
        | Sum.inr c' =>
            Sum.inr ⟨c', by have := hf_ok c.1 c.2; rw [hfc] at this; dsimp at this; exact this.1⟩ }

/-- Helper: every root-free `PartialSolution` produces a `CanonicalSnapshot` equal to `patToSnap`
for some `pat ∈ allValidSnapPatterns I.snapBound (a + mA) η`. -/
public theorem exists_pat_of_partialSolution {I : FlpszInstance} {q ℓ η a mA : ℕ}
    {W_ws : Workspace I.D.plane (2 * q)} (P : I.PartialSolution W_ws ℓ η)
    (hroots_disj : Disjoint I.G.roots (I.diskExtVerts W_ws ℓ))
    (ap : Fin (a + mA) → ℕ) (hap_mem : ∀ i, ap i ∈ I.A)
    (hap_surj : ∀ x ∈ I.A, ∃ i : Fin (a + mA), ap i = x) :
    ∃ (pat : FolioApexSnapPattern) (hmem : pat ∈ allValidSnapPatterns I.snapBound (a + mA) η),
      patToSnap I ap hap_mem pat (isValid_of_mem_allValidSnapPatterns hmem) = I.camera W_ws ℓ η P := by
  classical
  wr_set M := I.snapBound
  have hH'roots : P.H'.roots = ∅ := by
    ext r; simp only [Finset.notMem_empty, iff_false]
    intro hr
    have hphi_r := (P.M_phys.phi_roots r hr).1
    exact Finset.disjoint_left.mp hroots_disj (Finset.mem_inter.mp hphi_r).1 (Finset.mem_inter.mp hphi_r).2
  wr_set tCard := P.tList.length
  have htCard_le : tCard ≤ M := P.tList_length_le
  -- Extract canonical `edges : List (ℕ × ℕ)` as a sublist of `allPairs tCard`.
  obtain ⟨hpair_nd, hpair_mem⟩ := allPairs_nodup_mem tCard
  let edgeS : Finset (ℕ × ℕ) :=
    (Finset.range tCard ×ˢ Finset.range tCard).filter fun e =>
      e.1 < e.2 ∧ ∃ (h1 : e.1 < tCard) (h2 : e.2 < tCard),
        P.H'.graph.adj.Adj (P.tList[e.1]'h1) (P.tList[e.2]'h2)
  have hedgeS_sub : ∀ e ∈ edgeS, e ∈ (List.range tCard).flatMap fun u => (List.range (tCard - (u + 1))).map fun d => (u, u + 1 + d) :=
    fun e he => (hpair_mem e).mpr ⟨(Finset.mem_filter.mp he).2.1, Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2⟩
  obtain ⟨edges, hedges_sub, hedges_nd, hedges_len, hedges_mem⟩ :=
    sublist_of_subset_nodup hpair_nd edgeS hedgeS_sub
  have hedges_card_le : tCard + edges.length ≤ M := by
    have hsub_card : edgeS.card ≤
        (P.H'.graph.edgePairs.filter fun e => e.1 ∈ P.H.graph.verts ∧ e.2 ∈ P.H.graph.verts).card := by
      refine Finset.card_le_card_of_injOn (fun e =>
        if h : e.1 < tCard ∧ e.2 < tCard then (P.tList[e.1]'h.1, P.tList[e.2]'h.2) else (0, 0)) ?_ ?_
      · intro e he
        obtain ⟨hlt, h1, h2, hadj⟩ := (Finset.mem_filter.mp he).2
        dsimp only; rw [dite_eq_left_of_eq_true (eq_true ⟨h1, h2⟩)]
        have hpw := Finset.pairwise_sort P.T_set (· ≤ ·)
        have hle := List.pairwise_iff_getElem.mp hpw e.1 e.2 h1 h2 hlt
        have hne := P.H'.graph.adj.ne_of_adj hadj
        have hm1 := P.mem_tList.mp (List.getElem_mem h1)
        have hm2 := P.mem_tList.mp (List.getElem_mem h2)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_inter.mp hm1).1, (Finset.mem_inter.mp hm2).1⟩,
          lt_of_le_of_ne hle hne, hadj⟩, (Finset.mem_inter.mp hm1).2, (Finset.mem_inter.mp hm2).2⟩
      · intro e₁ he₁ e₂ he₂ heq
        obtain ⟨_, h11, h12, _⟩ := (Finset.mem_filter.mp he₁).2
        obtain ⟨_, h21, h22, _⟩ := (Finset.mem_filter.mp he₂).2
        dsimp only at heq; rw [dite_eq_left_of_eq_true (eq_true ⟨h11, h12⟩), dite_eq_left_of_eq_true (eq_true ⟨h21, h22⟩)] at heq
        rcases Prod.mk.inj heq with ⟨a, b⟩
        exact Prod.ext ((List.Nodup.getElem_inj_iff P.tList_nodup).mp a) ((List.Nodup.getElem_inj_iff P.tList_nodup).mp b)
    have ht_eq : tCard = P.T_set.card := P.tList_length
    have htp := P.TP_size
    rw [hedges_len, ht_eq]; exact le_trans (Nat.add_le_add_left hsub_card _) htp
  -- Extract canonical `outMask : List (List ℕ)` of length `tCard`.
  let maskOf (u : ℕ) : List ℕ :=
    (List.range (a + mA)).filter fun j =>
      if h : j < a + mA ∧ u < tCard then decide (ap ⟨j, h.1⟩ ∈ P.out (P.tList[u]'h.2)) else false
  let outMask : List (List ℕ) := (List.range tCard).map maskOf
  -- Extract canonical `s` and `f` directly from `σ := I.camera W_ws ℓ η P`.
  let σ := I.camera W_ws ℓ η P
  let s := σ.s.1
  let f : List (Sum ℕ ℕ) := (List.finRange s).map fun c =>
    match σ.f c with
    | Sum.inl i => Sum.inl i.1
    | Sum.inr c' => Sum.inr c'.1
  let pat : FolioApexSnapPattern := ⟨tCard, edges, outMask, s, f⟩
  -- Prove `f` satisfies the validity predicate (unique neighbor of `cL[c]` is symmetric)!
  have hf_get : ∀ c (hc : c < s), f.getD c (Sum.inl 0) =
      match σ.f ⟨c, hc⟩ with | Sum.inl i => Sum.inl i.1 | Sum.inr c' => Sum.inr c'.1 := fun c hc => by
    rw [List.getD_eq_getElem _ _ (by simp [f, hc])]; simp [f]
  have hσf_spec : ∀ (c : Fin s),
      match σ.f c with
      | Sum.inl i => ∃ h : i.1 < tCard, P.H'.graph.adj.Adj (P.cList[c.1]'c.2) (P.tList[i.1]'h)
      | Sum.inr c' => c' ≠ c ∧ σ.f c' = Sum.inr c ∧
          P.H'.graph.adj.Adj (P.cList[c.1]'c.2) (P.cList[c'.1]'c'.2) := by
    intro c
    dsimp only [σ, FlpszInstance.camera]
    wr_set u := P.cList[c.1]'c.2
    have hu : u ∈ P.C_set := P.mem_cList.mp (List.getElem_mem c.2)
    wr_set w := (P.cList_unique_neighbor hu).choose
    have huw : P.H'.graph.adj.Adj u w := (P.cList_unique_neighbor hu).choose_spec.1
    split_ifs with hwT
    · have hex : ∃ i : Fin M, ∃ h : i.1 < P.tList.length, P.tList[i.1]'h = w := by
        obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp (P.mem_tList.mpr hwT)
        exact ⟨⟨idx, lt_of_lt_of_le hidx P.tList_length_le⟩, hidx, heq⟩
      obtain ⟨h1, h2⟩ := hex.choose_spec
      exact ⟨h1, h2.symm ▸ huw⟩
    · have hwC : w ∈ P.C_set :=
        Finset.mem_sdiff.mpr ⟨(P.H'.graph.adj_verts u w huw).2, fun hwH => hwT (Finset.mem_inter.mpr ⟨(P.H'.graph.adj_verts u w huw).2, hwH⟩)⟩
      have hex : ∃ j : Fin P.cList.length, P.cList[j.1]'j.2 = w := by
        obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp (P.mem_cList.mpr hwC)
        exact ⟨⟨idx, hidx⟩, heq⟩
      wr_set c' := hex.choose
      have hc'w : P.cList[c'.1]'c'.2 = w := hex.choose_spec
      have hne : c' ≠ c := fun h => P.H'.graph.adj.ne_of_adj huw (show u = w from by rw [← hc'w, h]; rfl)
      have hsym : σ.f c' = Sum.inr c := by
        dsimp only [σ, FlpszInstance.camera]
        have hu'_eq : (P.cList_unique_neighbor (P.mem_cList.mp (List.getElem_mem c'.2))).choose = u :=
          ((P.cList_unique_neighbor (P.mem_cList.mp (List.getElem_mem c'.2))).choose_spec.2 u
            (hc'w.symm ▸ huw.symm)).symm
        have hunT : u ∉ P.T_set := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_inter.mp h).2
        split_ifs with hwT'
        · exact absurd (hu'_eq ▸ hwT') hunT
        · congr 1; apply Fin.ext
          generalize_proofs _ _ _ hex'
          exact (List.Nodup.getElem_inj_iff P.cList_nodup).mp (hex'.choose_spec.trans hu'_eq)
      exact ⟨hne, hsym, hc'w.symm ▸ huw⟩
  have hnewDeg : ∀ u (hu : u < P.tList.length),
      pat.newDeg u = ((P.H'.graph.verts \ P.H.graph.verts).filter fun w =>
        P.H'.graph.adj.Adj (P.tList[u]'hu) w).card := by
    intro u hu
    unfold FolioApexSnapPattern.newDeg
    have hmap_len : (f.filter fun x => decide (x = Sum.inl u)).length =
        ((List.finRange s).filter fun c => decide (σ.f c = Sum.inl ⟨u, lt_of_lt_of_le hu htCard_le⟩)).length := by
      simp only [f, List.filter_map, List.length_map]
      congr 1; apply List.filter_congr; intro c _
      cases hsc : σ.f c with
      | inl i => simp [hsc, Fin.ext_iff]
      | inr c' => simp [hsc]
    rw [hmap_len]
    let fc := (List.finRange s).filter fun c => decide (σ.f c = Sum.inl ⟨u, lt_of_lt_of_le hu htCard_le⟩)
    have hset : (fc.map fun c => P.cList[c.1]'c.2).toFinset =
        (P.H'.graph.verts \ P.H.graph.verts).filter (fun w => P.H'.graph.adj.Adj (P.tList[u]'hu) w) := by
      ext w
      simp only [List.mem_toFinset, List.mem_map, fc, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, Finset.mem_filter]
      constructor
      · rintro ⟨c, hfc, rfl⟩
        have hsp := hσf_spec c; rw [hfc] at hsp
        exact ⟨P.mem_cList.mp (List.getElem_mem c.2), hsp.2.symm⟩
      · rintro ⟨hwC, hadj⟩
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (P.mem_cList.mpr hwC)
        refine ⟨⟨idx, hidx⟩, ?_, rfl⟩
        have hsp := hσf_spec ⟨idx, hidx⟩
        cases hsc : σ.f ⟨idx, hidx⟩ with
        | inl i =>
          rw [hsc] at hsp
          obtain ⟨hi, hadj'⟩ := hsp
          have hwuniq := (P.cList_unique_neighbor hwC).unique hadj' hadj.symm
          exact congrArg Sum.inl (Fin.ext ((List.Nodup.getElem_inj_iff P.tList_nodup).mp hwuniq))
        | inr c' =>
          rw [hsc] at hsp
          have hwuniq := (P.cList_unique_neighbor hwC).unique hsp.2.2 hadj.symm
          have h1 := P.mem_cList.mp (List.getElem_mem c'.2)
          have h2 := P.mem_tList.mp (List.getElem_mem hu)
          exact absurd (Finset.mem_inter.mp (hwuniq ▸ h2)).2 (Finset.mem_sdiff.mp h1).2
    have hnd : (fc.map fun c => P.cList[c.1]'c.2).Nodup :=
      ((List.nodup_finRange s).filter _).map fun c₁ c₂ h => Fin.ext ((List.Nodup.getElem_inj_iff P.cList_nodup).mp h)
    rw [← hset, List.toFinset_card_of_nodup hnd, List.length_map]
  have hamb : pat.hasAmbientBool M = true :=
    hasAmbientBool_of_partialSolution P rfl hedges_nd
      (fun e => by
        rw [hedges_mem, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨fun ⟨_, h⟩ => h, fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h2, h3⟩, h1, h2, h3, h4⟩⟩)
      hnewDeg
  have hmem_all : pat ∈ allValidSnapPatterns M (a + mA) η := by
    unfold allValidSnapPatterns
    simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap, Option.ite_none_right_eq_some,
      Option.some.injEq]
    refine ⟨tCard, Nat.lt_succ_of_le htCard_le, s, Nat.lt_succ_of_le P.cList_length_le,
      edges, (mem_subsetsAtMost_iff _ _ _).mpr ⟨hedges_sub, by wr_omega⟩,
      outMask, (mem_listsOfLen_iff _ _ _).mpr ⟨by simp [outMask], fun m hm => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm
        exact (mem_subsets_iff _ _).mpr List.filter_sublist⟩,
      f, List.mem_filter.mpr ⟨(mem_listsOfLen_iff _ _ _).mpr ⟨by simp [f], fun x hx => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
        simp only [List.mem_append, List.mem_map, List.mem_range]
        have hsp := hσf_spec c
        cases hsc : σ.f c with
        | inl i => rw [hsc] at hsp; exact Or.inl ⟨i.1, hsp.1, rfl⟩
        | inr c' => exact Or.inr ⟨c'.1, c'.2, rfl⟩⟩,
        List.all_eq_true.mpr fun c hc => by
          rw [List.mem_range] at hc
          rw [hf_get c hc]
          have hsp := hσf_spec ⟨c, hc⟩
          cases hsc : σ.f ⟨c, hc⟩ with
          | inl i => rw [hsc] at hsp; simp [hsp.1]
          | inr c' =>
            rw [hsc] at hsp
            dsimp only
            rw [hf_get c'.1 c'.2, hsp.2.1]
            simp only [decide_eq_true_eq]
            exact ⟨c'.2, fun h => hsp.1 (Fin.ext h), trivial⟩⟩,
      hamb, rfl⟩
  refine ⟨pat, hmem_all, ?_⟩
  -- Check field-by-field equality `patToSnap I ap hap_mem pat _ = σ`!
  have hT_eq : (patToSnap I ap hap_mem pat (isValid_of_mem_allValidSnapPatterns hmem_all)).T = σ.T := rfl
  have hT'_eq : (patToSnap I ap hap_mem pat (isValid_of_mem_allValidSnapPatterns hmem_all)).T' = σ.T' := by
    ext i; simp [patToSnap, σ, FlpszInstance.camera, hH'roots]
  have hrho_eq : (patToSnap I ap hap_mem pat (isValid_of_mem_allValidSnapPatterns hmem_all)).rho = σ.rho := by
    funext i; simp [patToSnap, σ, FlpszInstance.camera, hH'roots]
  have hedges_eq : (patToSnap I ap hap_mem pat (isValid_of_mem_allValidSnapPatterns hmem_all)).edges = σ.edges := by
    ext e
    simp only [patToSnap, σ, FlpszInstance.camera, List.mem_toFinset, List.mem_map, List.mem_attach,
      true_and, Subtype.exists, Finset.mem_image, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' := (hedges_mem p).mp hp
      obtain ⟨_, hlt, h1, h2, hadj⟩ := Finset.mem_filter.mp hp'
      exact ⟨(⟨p.1, by wr_omega⟩, ⟨p.2, by wr_omega⟩), ⟨hlt, h1, h2, hadj⟩, rfl⟩
    · rintro ⟨⟨i, j⟩, ⟨hlt, h1, h2, hadj⟩, rfl⟩
      have hp : (i.1, j.1) ∈ edges := (hedges_mem _).mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩, hlt, h1, h2, hadj⟩)
      exact ⟨(i.1, j.1), hp, rfl⟩
  have hout_eq : (patToSnap I ap hap_mem pat (isValid_of_mem_allValidSnapPatterns hmem_all)).out = σ.out := by
    funext i
    simp only [patToSnap, σ, FlpszInstance.camera, hH'roots, Finset.notMem_empty, ↓reduceIte]
    split_ifs with hi
    · ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hget : outMask.getD i.1 [] = maskOf i.1 := by
        rw [List.getD_eq_getElem _ _ (by simp [outMask]; exact hi)]; simp [outMask]
      rw [hget]
      constructor
      · rintro ⟨j, hj, hapx⟩
        simp only [maskOf, List.mem_filter, List.mem_range] at hj
        have hj' := hj.2
        split_ifs at hj' with hcond
        exact hapx ▸ decide_eq_true_eq.mp hj'
      · intro hx
        obtain ⟨j, hj⟩ := hap_surj x.1 x.2
        refine ⟨j, ?_, hj⟩
        simp only [maskOf, List.mem_filter, List.mem_range]
        refine ⟨j.2, ?_⟩
        split_ifs with hcond
        · exact decide_eq_true_eq.mpr (hj.symm ▸ hx)
        · exact absurd ⟨j.2, hi⟩ hcond
    · rfl
  have hf_eq : (patToSnap I ap hap_mem pat (isValid_of_mem_allValidSnapPatterns hmem_all)).f = σ.f := by
    funext c
    dsimp only [patToSnap]
    generalize_proofs h1 h2
    have hg := hf_get c.1 c.2
    have hc_eq : (⟨c.1, c.2⟩ : Fin s) = c := Fin.ext rfl
    rw [hc_eq] at hg
    cases hsc : σ.f c with
    | inl i =>
      rw [hsc] at hg
      have heq : pat.f.getD c.1 (Sum.inl 0) = Sum.inl i.1 := hg
      split
      · rename_i u hu; rw [heq] at hu; injection hu with hu'; exact congrArg Sum.inl (Fin.ext hu'.symm)
      · rename_i c' hc'; rw [heq] at hc'; cases hc'
    | inr c' =>
      rw [hsc] at hg
      have heq : pat.f.getD c.1 (Sum.inl 0) = Sum.inr c'.1 := hg
      split
      · rename_i u hu; rw [heq] at hu; cases hu
      · rename_i c'' hc''; rw [heq] at hc''; injection hc'' with hc'''; exact congrArg Sum.inr (Fin.ext hc'''.symm)
  have hsnap_ext : ∀ (a b : CanonicalSnapshot I η),
      a.T = b.T → a.T' = b.T' → a.rho = b.rho → a.edges = b.edges → a.out = b.out →
      a.s = b.s → HEq a.f b.f → a = b := by
    rintro ⟨T1, T'1, r1, e1, ec1, o1, s1, f1⟩ ⟨T2, T'2, r2, e2, ec2, o2, s2, f2⟩ h1 h2 h3 h4 h5 h6 h7
    dsimp only at h1 h2 h3 h4 h5 h6 h7
    subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
    cases eq_of_heq h7; rfl
  exact hsnap_ext _ _ hT_eq hT'_eq hrho_eq hedges_eq hout_eq rfl (heq_of_eq hf_eq)

private lemma walk_mem_tail_dropLast_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hp : w.IsPath) {x : V} (hx : x ∈ w.support.tail.dropLast) :
    x ≠ u ∧ x ≠ v := by
  have hnd := hp.support_nodup
  constructor
  · intro hxu; rcases hxu with rfl
    have htail : x ∈ w.support.tail := List.dropLast_subset _ hx
    have hcons : w.support = x :: w.support.tail := by
      cases w with
      | nil => rfl
      | cons _ _ => rfl
    rw [hcons, List.nodup_cons] at hnd
    exact hnd.1 htail
  · intro hxv; rcases hxv with rfl
    have hdl : x ∈ w.support.dropLast := List.mem_of_mem_tail (by
      have hcomm : w.support.tail.dropLast = w.support.dropLast.tail := by
        cases hw : w.support with
        | nil => simp
        | cons a tl => cases tl <;> simp
      rw [hcomm] at hx; exact hx)
    have hne_nil : w.support ≠ [] := SimpleGraph.Walk.support_ne_nil w
    have hlast : w.support = w.support.dropLast ++ [x] := by
      have := List.dropLast_append_getLast hne_nil
      rw [SimpleGraph.Walk.getLast_support] at this
      exact this.symm
    rw [hlast, List.nodup_append] at hnd
    exact hnd.2.2 x hdl x (by simp) rfl

private lemma camera_f_spec {I : FlpszInstance} {q ℓ η : ℕ} {W_ws : Workspace I.D.plane (2 * q)}
    (P : I.PartialSolution W_ws ℓ η) (c : ℕ) (hc : c < (I.camera W_ws ℓ η P).s.1) :
    (match (I.camera W_ws ℓ η P).f ⟨c, hc⟩ with
     | Sum.inl i => ∃ h : i.1 < P.tList.length, P.H'.graph.adj.Adj (P.cList[c]'hc) (P.tList[i.1]'h)
     | Sum.inr j => P.H'.graph.adj.Adj (P.cList[c]'hc) (P.cList[j.1]'j.2)) := by
  dsimp only [FlpszInstance.camera]
  split_ifs with hwT
  · generalize_proofs _ _ hex1
    obtain ⟨hi, hget⟩ := hex1.choose_spec
    exact ⟨hi, hget.symm ▸ (P.cList_unique_neighbor (P.mem_cList.mp (List.getElem_mem hc))).choose_spec.1⟩
  · generalize_proofs _ _ _ _ hex2
    dsimp only
    exact hex2.choose_spec.symm ▸ (P.cList_unique_neighbor (P.mem_cList.mp (List.getElem_mem hc))).choose_spec.1

private lemma camera_f_eq_inl_of_adj {I : FlpszInstance} {q ℓ η : ℕ} {W_ws : Workspace I.D.plane (2 * q)}
    (P : I.PartialSolution W_ws ℓ η) (c : Fin P.cList.length) (i : Fin P.tList.length)
    (hadj : P.H'.graph.adj.Adj (P.cList[c.1]'c.2) (P.tList[i.1]'i.2)) :
    (I.camera W_ws ℓ η P).f c = Sum.inl ⟨i.1, lt_of_lt_of_le i.2 P.tList_length_le⟩ := by
  have hu := P.mem_cList.mp (List.getElem_mem c.2)
  have huniq : (P.cList_unique_neighbor hu).choose = P.tList[i.1]'i.2 :=
    ((P.cList_unique_neighbor hu).choose_spec.2 _ hadj).symm
  have hwT : (P.cList_unique_neighbor hu).choose ∈ P.T_set :=
    huniq.symm ▸ P.mem_tList.mp (List.getElem_mem i.2)
  dsimp only [FlpszInstance.camera]
  rw [dite_eq_left_of_eq_true (eq_true hwT)]
  congr 1; apply Fin.ext
  generalize_proofs _ _ hex1
  obtain ⟨_, hget⟩ := hex1.choose_spec
  exact (List.Nodup.getElem_inj_iff P.tList_nodup).mp (hget.trans huniq)

private lemma camera_f_eq_inr_of_adj {I : FlpszInstance} {q ℓ η : ℕ} {W_ws : Workspace I.D.plane (2 * q)}
    (P : I.PartialSolution W_ws ℓ η) (c j : Fin P.cList.length)
    (hadj : P.H'.graph.adj.Adj (P.cList[c.1]'c.2) (P.cList[j.1]'j.2)) :
    (I.camera W_ws ℓ η P).f c = Sum.inr j := by
  have hu := P.mem_cList.mp (List.getElem_mem c.2)
  have huniq : (P.cList_unique_neighbor hu).choose = P.cList[j.1]'j.2 :=
    ((P.cList_unique_neighbor hu).choose_spec.2 _ hadj).symm
  have hwnT : (P.cList_unique_neighbor hu).choose ∉ P.T_set := by
    rw [huniq]; intro hT
    exact (Finset.mem_sdiff.mp (P.mem_cList.mp (List.getElem_mem j.2))).2 (Finset.mem_inter.mp hT).2
  dsimp only [FlpszInstance.camera]
  rw [dite_eq_right_of_eq_false (eq_false hwnT)]
  congr 1; apply Fin.ext
  generalize_proofs _ _ _ hex2
  exact (List.Nodup.getElem_inj_iff P.cList_nodup).mp (hex2.choose_spec.trans huniq)

private def snapFVal {I : FlpszInstance} {η : ℕ} (σ : CanonicalSnapshot I η) (c : ℕ) (hc : c < σ.s.1) : ℕ ⊕ ℕ :=
  match σ.f ⟨c, hc⟩ with
  | Sum.inl i => Sum.inl i.1
  | Sum.inr j => Sum.inr j.1

private lemma snapFVal_eq_of_eq {I : FlpszInstance} {η : ℕ} {σ₁ σ₂ : CanonicalSnapshot I η}
    (h : σ₁ = σ₂) (c : ℕ) (h1 : c < σ₁.s.1) (h2 : c < σ₂.s.1) :
    snapFVal σ₁ c h1 = snapFVal σ₂ c h2 := by
  subst h; rfl

private lemma patToSnap_fVal_inl {I : FlpszInstance} {a mA η : ℕ} {ap : Fin (a + mA) → ℕ}
    (hap_mem : ∀ i, ap i ∈ I.A) {pat : FolioApexSnapPattern} (hv : pat.IsValid I.snapBound (a + mA) η)
    {c u : ℕ} (hc : c < (patToSnap I ap hap_mem pat hv).s.1)
    (hfc : pat.f.getD c (Sum.inl 0) = Sum.inl u) :
    snapFVal (patToSnap I ap hap_mem pat hv) c hc = Sum.inl u := by
  unfold snapFVal patToSnap
  dsimp only
  split
  · rename_i u' h'
    split at h'
    · rename_i u'' h''
      injection h' with hu'
      injection (hfc.symm.trans h'') with hu''
      exact congrArg Sum.inl (by rw [← hu']; exact hu''.symm)
    · rename_i c'' h''
      cases hfc.symm.trans h''
  · rename_i c' h'
    split at h'
    · cases h'
    · rename_i c'' h''
      cases hfc.symm.trans h''

private lemma patToSnap_fVal_inr {I : FlpszInstance} {a mA η : ℕ} {ap : Fin (a + mA) → ℕ}
    (hap_mem : ∀ i, ap i ∈ I.A) {pat : FolioApexSnapPattern} (hv : pat.IsValid I.snapBound (a + mA) η)
    {c c' : ℕ} (hc : c < (patToSnap I ap hap_mem pat hv).s.1)
    (hfc : pat.f.getD c (Sum.inl 0) = Sum.inr c') :
    snapFVal (patToSnap I ap hap_mem pat hv) c hc = Sum.inr c' := by
  unfold snapFVal patToSnap
  dsimp only
  split
  · rename_i u' h'
    split at h'
    · rename_i u'' h''
      cases hfc.symm.trans h''
    · cases h'
  · rename_i c'' h'
    split at h'
    · cases h'
    · rename_i c''' h''
      injection h' with hc''
      injection (hfc.symm.trans h'') with hc'''
      exact congrArg Sum.inr (by rw [← hc'']; exact hc'''.symm)

private lemma snap_eq_of_fields {I : FlpszInstance} {η : ℕ} (σ₁ σ₂ : CanonicalSnapshot I η)
    (hT : σ₁.T = σ₂.T) (hT' : σ₁.T' = σ₂.T') (hrho : σ₁.rho = σ₂.rho)
    (hedges : σ₁.edges = σ₂.edges) (hout : σ₁.out = σ₂.out) (hs : σ₁.s = σ₂.s)
    (hf : ∀ (c : ℕ) (h1 : c < σ₁.s.1) (h2 : c < σ₂.s.1), snapFVal σ₁ c h1 = snapFVal σ₂ c h2) :
    σ₁ = σ₂ := by
  cases σ₁ with | mk T₁ T'₁ rho₁ edges₁ _ out₁ s₁ f₁ =>
  cases σ₂ with | mk T₂ T'₂ rho₂ edges₂ _ out₂ s₂ f₂ =>
  dsimp only at hT hT' hrho hedges hout hs
  subst hT; subst hT'; subst hrho; subst hedges; subst hout; subst hs
  congr 1; funext c
  have h := hf c.1 c.2 c.2
  unfold snapFVal at h
  dsimp only at h
  cases h1 : f₁ c <;> cases h2 : f₂ c <;> rw [h1, h2] at h
  · injection h with hv; exact congrArg Sum.inl (Fin.ext hv)
  · cases h
  · cases h
  · injection h with hv; exact congrArg Sum.inr (Fin.ext hv)

set_option maxHeartbeats 400000 in
/-- **Exact characterization of `snapRealizableForm`:**
Under the workspace & `FlpszInstance` bridge hypotheses, for every valid pattern
`pat ∈ allValidSnapPatterns I.snapBound (a + mA) η` and `1 ≤ ℓ < q`,
`snapRealizableForm ... ℓ pat` holds in `C` if and only if
`I.IsRealizable W_ws ℓ η (patToSnap I ap hap_mem pat hv)`. -/
private theorem sat_snapQuant {k nv ne vB vsB esB : ℕ} (φ : MSO2Formula k) (C : ColoredGraph k) (env : MSO2Formula.Env) :
    (exVRange vB nv (exVSRange vsB ne (exESRange esB ne φ))).Sat C env ↔
    ∃ (fV : Fin nv → ℕ), (∀ i, fV i < C.n) ∧
      ∃ (fVS : Fin ne → Finset ℕ), (∀ i, fVS i ⊆ Finset.range C.n) ∧
        ∃ (fES : Fin ne → Finset (Sym2 ℕ)), (∀ i, fES i ⊆ C.edges) ∧
          φ.Sat C { env with
            vEnv := fun v => if h : vB ≤ v ∧ v < vB + nv then fV ⟨v - vB, by wr_omega⟩ else env.vEnv v
            vsEnv := fun v => if h : vsB ≤ v ∧ v < vsB + ne then fVS ⟨v - vsB, by wr_omega⟩ else env.vsEnv v
            esEnv := fun v => if h : esB ≤ v ∧ v < esB + ne then fES ⟨v - esB, by wr_omega⟩ else env.esEnv v } := by
  simp only [sat_exVRange, sat_exVSRange', sat_exESRange]

public theorem sat_snapRealizableForm {a mA q ℓ η : ℕ} {C : ColoredGraph (a + 1)} {env : MSO2Formula.Env}
    {G_clean : Graph} {W : Wall G_clean (3 * (8 * (q + 2)) + 16) (3 * (8 * (q + 2)) + 16)}
    {PG : PublicGridData W} {I : FlpszInstance} {W_ws : Workspace I.D.plane (2 * q)}
    {vApBase vSnapBase vScr vsComp vsZ vsD vsPartBase vsSnapPBase vsScr esSnapBase : ℕ}
    {ap : Fin (a + mA) → ℕ} (hap_mem : ∀ i, ap i ∈ I.A)
    (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hW_sub_D : W_ws.verts ⊆ PG.D)
    (hPG_sub_G0 : PG.D ⊆ I.D.G0.verts)
    (hFresh_disj_D : ∀ x ∈ I.D.G0.verts, x ∈ I.diskExtVerts W_ws ℓ → x ∈ PG.D)
    (hroots_disj : Disjoint I.G.roots (I.diskExtVerts W_ws ℓ))
    (hA_disj : Disjoint I.A (I.diskExtVerts W_ws ℓ))
    -- Variable non-overlap
    (hv_ap_lt : vApBase + mA ≤ vSnapBase)
    (hv_snap_lt : vSnapBase + I.snapBound + η ≤ vScr)
    (hvs_part_lt : vsPartBase + (8 * (q + 2)) * (8 * (q + 2)) ≤ vsSnapPBase)
    (hvs_snap_lt : vsSnapPBase + (I.snapBound + η) ≤ vsScr)
    (hvs_fixed_lt : vsComp < vsPartBase ∧ vsZ < vsPartBase ∧ vsD < vsPartBase)
    -- Colored-graph correspondence with `I` and `W`
    (hComp_eq : ∀ x, x ∈ env.vsEnv vsComp ↔ x ∈ W.compassVerts)
    (hComp_sub : env.vsEnv vsComp ⊆ Finset.range C.n)
    (hZ_eq : env.vsEnv vsZ = PG.Z)
    (hD_eq : env.vsEnv vsD = PG.D)
    (hComp_lt : ∀ x ∈ env.vsEnv vsComp, x < W.compassGraph.n)
    (hAdj_comp : ∀ x ∈ env.vsEnv vsComp, ∀ y ∈ env.vsEnv vsComp,
      C.adj.Adj x y ↔ W.compassGraph.adj.Adj x y)
    (hAdj_I : ∀ x ∈ I.diskExtVerts W_ws ℓ, ∀ y ∈ I.diskExtVerts W_ws ℓ,
      C.adj.Adj x y ↔ (I.starG W_ws ℓ).adj.Adj x y)
    (hDiskExt_sub_C : I.diskExtVerts W_ws ℓ ⊆ Finset.range C.n)
    (hPart_eq : ∀ (r c : Fin (8 * (q + 2))),
      env.vsEnv (vsPartBase + r.1 * (8 * (q + 2)) + c.1) = PG.Part r c)
    (hCell_eq : ∀ (i j : Fin (2 * q)),
      W_ws.cell i j = PG.Part
        ⟨q + 2 + PG.bi.1 * (2 * q + 4) + (i.1 + 2), by
          have := Nat.mul_le_mul_right (2 * q + 4) (by have := PG.bi.2; wr_omega : PG.bi.1 ≤ 2)
          have := i.2; wr_omega⟩
        ⟨q + 2 + PG.bj.1 * (2 * q + 4) + (j.1 + 2), by
          have := Nat.mul_le_mul_right (2 * q + 4) (by have := PG.bj.2; wr_omega : PG.bj.1 ≤ 2)
          have := j.2; wr_omega⟩)
    (hdiskExt_iff : ∀ ℓ' x, x ∈ I.diskExtVerts W_ws ℓ' ↔
      x ∈ W_ws.diskVerts ℓ' ∨
        (x < W.compassGraph.n ∧ x ∈ W.compassVerts ∧ x ∉ PG.Z ∧
          (omittedCompNbrs W.compassGraph PG.Z x).Nonempty ∧
          omittedCompNbrs W.compassGraph PG.Z x ⊆ W_ws.diskVerts ℓ'))
    -- Apex colors (`0 .. a - 1`) and apex variables (`vApBase .. vApBase + mA - 1`)
    (hCol_ap : ∀ i : Fin a, C.color ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = {ap ⟨i.1, by wr_omega⟩})
    (hVar_ap : ∀ j : Fin mA, env.vEnv (vApBase + j.1) = ap ⟨a + j.1, by wr_omega⟩)
    (hAdj_ap : ∀ (i : Fin (a + mA)) (x : ℕ), x ∈ I.diskExtVerts W_ws ℓ →
      (C.adj.Adj x (ap i) ↔ I.G.graph.adj.Adj (ap i) x))
    (hAp_lt : ∀ i : Fin (a + mA), ap i < C.n)
    -- Valid pattern
    {pat : FolioApexSnapPattern} (hv : pat.IsValid I.snapBound (a + mA) η) :
    (snapRealizableForm a q PG.bi PG.bj vApBase vSnapBase vScr vsComp vsZ vsD vsPartBase
      vsSnapPBase vsScr esSnapBase ℓ pat).Sat C env ↔
      I.IsRealizable W_ws ℓ η (patToSnap I ap hap_mem pat hv) := by
  classical
  have hv_copy := hv
  obtain ⟨htM, hed_nd, hed_lt, htp_le, hout_len, hout_ok, hsη, hf_len, hf_ok, _⟩ := hv_copy
  obtain ⟨hall_lt, hall_nd, hall_adj⟩ := valid_allEdges_props hv
  wr_set nVerts := pat.tCard + pat.s
  wr_set edges := pat.allEdges
  wr_set nEdges := edges.length
  wr_set lrCells := wsFrameLRCells vsPartBase q PG.bi PG.bj ℓ
  have hnVerts_le : nVerts ≤ I.snapBound + η := by wr_omega
  have hnEdges_le : nEdges ≤ I.snapBound + η := by
    have hsum_new : ∀ (L : List ℕ),
        (L.filterMap fun c => match pat.f.getD c (Sum.inl 0) with | Sum.inl u => some (u, pat.tCard + c) | Sum.inr _ => none).length +
        (L.filterMap fun c => match pat.f.getD c (Sum.inl 0) with | Sum.inr c' => if c < c' then some (pat.tCard + c, pat.tCard + c') else none | Sum.inl _ => none).length ≤
        L.length := by
      intro L
      induction L with
      | nil => simp
      | cons c tl ih =>
        cases hfc : pat.f.getD c (Sum.inl 0) with
        | inl u => simp only [List.filterMap_cons, hfc, List.length_cons]; wr_omega
        | inr c' =>
          simp only [List.filterMap_cons, hfc, List.length_cons]
          split_ifs <;> simp only [List.length_cons] <;> wr_omega
    have hsn := hsum_new (List.range pat.s)
    simp only [List.length_range] at hsn
    have hlen_all : nEdges = pat.edges.length +
        ((List.range pat.s).filterMap fun c => match pat.f.getD c (Sum.inl 0) with | Sum.inl u => some (u, pat.tCard + c) | Sum.inr _ => none).length +
        ((List.range pat.s).filterMap fun c => match pat.f.getD c (Sum.inl 0) with | Sum.inr c' => if c < c' then some (pat.tCard + c, pat.tCard + c') else none | Sum.inl _ => none).length := by
      simp only [nEdges, edges, FolioApexSnapPattern.allEdges, List.length_append]; rfl
    wr_omega
  obtain ⟨hlr_cell, hlr_ord, hlr_cover⟩ := wsFrameLRCells_spec (vsPartBase := vsPartBase) PG.bi PG.bj hℓq
  have hlr_vs : ∀ k (hk : k < lrCells.length),
      env.vsEnv (lrCells[k]'hk).2.2 = W_ws.cell ⟨(lrCells[k]'hk).1, (hlr_cell k hk).1⟩ ⟨(lrCells[k]'hk).2.1, (hlr_cell k hk).2.1⟩ := by
    intro k hk
    have hvs_eq : (lrCells[k]'hk).2.2 = wsCellVs vsPartBase q PG.bi PG.bj (lrCells[k]'hk).1 (lrCells[k]'hk).2.1 :=
      (hlr_cell k hk).2.2.1
    rw [hCell_eq]
    trans env.vsEnv (wsCellVs vsPartBase q PG.bi PG.bj (lrCells[k]'hk).1 (lrCells[k]'hk).2.1)
    · exact congrArg env.vsEnv hvs_eq
    · have hi : (lrCells[k]'hk).1 < 2 * q := (hlr_cell k hk).1
      have hj : (lrCells[k]'hk).2.1 < 2 * q := (hlr_cell k hk).2.1
      have h1 : PG.bi.1 * (2 * q + 4) ≤ 2 * (2 * q + 4) := Nat.mul_le_mul_right _ (by have := PG.bi.2; wr_omega)
      have h2 : PG.bj.1 * (2 * q + 4) ≤ 2 * (2 * q + 4) := Nat.mul_le_mul_right _ (by have := PG.bj.2; wr_omega)
      have hpeq := hPart_eq
        ⟨q + 2 + PG.bi.1 * (2 * q + 4) + ((lrCells[k]'hk).1 + 2), by wr_omega⟩
        ⟨q + 2 + PG.bj.1 * (2 * q + 4) + ((lrCells[k]'hk).2.1 + 2), by wr_omega⟩
      unfold wsCellVs
      have ha : q + 2 + PG.bi.1 * (2 * q + 4) + (lrCells[k]'hk).1 + 2 =
          q + 2 + PG.bi.1 * (2 * q + 4) + ((lrCells[k]'hk).1 + 2) := by wr_omega
      have hb : q + 2 + PG.bj.1 * (2 * q + 4) + (lrCells[k]'hk).2.1 + 2 =
          q + 2 + PG.bj.1 * (2 * q + 4) + ((lrCells[k]'hk).2.1 + 2) := by wr_omega
      change env.vsEnv (vsPartBase + (q + 2 + PG.bi.1 * (2 * q + 4) + (lrCells[k]'hk).1 + 2) * (8 * (q + 2)) +
        (q + 2 + PG.bj.1 * (2 * q + 4) + (lrCells[k]'hk).2.1 + 2)) = _
      rw [ha, hb]
      exact hpeq
  -- Helper: `diskExtVerts (ℓ - 1)` is disjoint from every cell of `Frame[ℓ]`.
  have hprev_disj_frame : ∀ (i j : Fin (2 * q)), Workspace.inFrame q ℓ i j →
      ∀ x ∈ I.diskExtVerts W_ws (ℓ - 1), x ∉ W_ws.cell i j := by
    intro i j hfr x hx hxc
    have hxD : x ∈ PG.D := hW_sub_D (W_ws.cell_sub_verts i j hxc)
    have hxZ : x ∈ PG.Z := (PG.hD_sub.trans Finset.sdiff_subset) hxD
    rcases (hdiskExt_iff (ℓ - 1) x).mp hx with hxDisk | ⟨_, _, hxnZ, _⟩
    · rw [W_ws.mem_diskVerts_iff] at hxDisk
      obtain ⟨t, ht, hfr_t⟩ := hxDisk
      rw [W_ws.mem_frameVerts_iff] at hfr_t
      obtain ⟨i', j', hfr', hxc'⟩ := hfr_t
      have heq : (i, j) = (i', j') := by
        by_contra hne
        exact Finset.disjoint_left.mp (W_ws.cell_disj i j i' j' hne) hxc hxc'
      injection heq with hi hj; subst hi; subst hj
      have hne_fr := Workspace.inFrame_unique hfr hfr'
      wr_omega
    · exact hxnZ hxZ
  -- Helper: `diskExtVerts (ℓ - 1) ⊆ diskExtVerts ℓ`
  have hprev_sub_cur : I.diskExtVerts W_ws (ℓ - 1) ⊆ I.diskExtVerts W_ws ℓ := by
    intro x hx
    have hdisk_mono : W_ws.diskVerts (ℓ - 1) ⊆ W_ws.diskVerts ℓ := fun z hz => by
      rw [W_ws.mem_diskVerts_iff] at hz ⊢
      obtain ⟨t, ht, hfr⟩ := hz; exact ⟨t, by wr_omega, hfr⟩
    rw [hdiskExt_iff ℓ x]
    rcases (hdiskExt_iff (ℓ - 1) x).mp hx with h1 | ⟨a1, a2, a3, a4, a5⟩
    · exact Or.inl (hdisk_mono h1)
    · exact Or.inr ⟨a1, a2, a3, a4, a5.trans hdisk_mono⟩
  -- Helper: `rep_in_prev` ↔ internal `PG.D` vertices of `M_phys.varphi` lie in `W_ws.diskVerts (ℓ - 1)`!
  have hrep_iff : ∀ {H' : RootedGraph} (M_phys : RootedTopoMinor H' (I.starRooted W_ws ℓ))
      (T_set C_set : Finset ℕ),
      H'.graph.verts = T_set ∪ C_set → Disjoint T_set C_set →
      (∀ c ∈ C_set, M_phys.phi c ∈ W_ws.verts) →
      (∀ u ∈ T_set, M_phys.phi u ∈ I.diskExtVerts W_ws (ℓ - 1)) →
      ((∀ x ∈ (I.repWitness (I.liftStarTopoMinor W_ws ℓ M_phys)).realization.verts,
          x ∉ C_set.image M_phys.phi → 1 ≤ ℓ ∧ x ∈ I.diskExtVerts W_ws (ℓ - 1)) ↔
       (∀ (u v : ℕ) (hlt : u < v) (hadj : H'.graph.adj.Adj u v) (x : ℕ),
          x ∈ (M_phys.varphi u v hlt hadj).support → x ≠ M_phys.phi u → x ≠ M_phys.phi v →
          x ∈ PG.D → x ∈ W_ws.diskVerts (ℓ - 1))) := by
    intro H' M_phys T_set C_set hV_eq hTC_disj hC_W hT_prev
    let M_G := I.liftStarTopoMinor W_ws ℓ M_phys
    have hM_G_sup : ∀ u v hlt hadj, (M_G.varphi u v hlt hadj).support = (M_phys.varphi u v hlt hadj).support := by
      intro u v hlt hadj; simp [M_G, FlpszInstance.liftStarTopoMinor, SimpleGraph.Walk.support_map]
    constructor
    · intro hrep u v hlt hadj x hx hx1 hx2 hxD
      have hG0 : x ∈ I.D.G0.verts := hPG_sub_G0 hxD
      have hx_rep_sup : x ∈ (I.repWalk (M_G.varphi u v hlt hadj)).support :=
        (I.repWalk_props (M_G.varphi u v hlt hadj)).2.1 x (hM_G_sup u v hlt hadj ▸ hx) hG0
      have hx_real : x ∈ (I.repWitness M_G).realization.verts := by
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(u, v), ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(H'.graph.adj_verts u v hadj).1, (H'.graph.adj_verts u v hadj).2⟩, hlt, hadj⟩
        · rw [dite_eq_left_of_eq_true (eq_true ⟨hlt, hadj⟩), List.mem_toFinset]
          exact hx_rep_sup
      have hx_notC : x ∉ C_set.image M_phys.phi := by
        intro hmem
        obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.mp hmem
        have hcV : c ∈ H'.graph.verts := hV_eq ▸ Finset.mem_union_right _ hcC
        have hx_int : M_phys.phi c ∈ (M_phys.varphi u v hlt hadj).support.tail.dropLast :=
          mem_intern_of_mem_support _ (M_phys.varphi_isPath u v hlt hadj) hx hx1 hx2
        exact M_phys.intern_avoid_branch u v hlt hadj c hcV hx_int
      have hx_ext := (hrep x hx_real hx_notC).2
      have hxZ : x ∈ PG.Z := (PG.hD_sub.trans Finset.sdiff_subset) hxD
      rcases (hdiskExt_iff (ℓ - 1) x).mp hx_ext with h1 | ⟨_, _, hxnZ, _⟩
      · exact h1
      · exact absurd hxZ hxnZ
    · intro hint x hx_real hx_notC
      refine ⟨hℓ1, ?_⟩
      have hx_cases : (∃ w ∈ H'.graph.verts, x = M_phys.phi w) ∨
          ∃ (u v : ℕ) (hlt : u < v) (hadj : H'.graph.adj.Adj u v), x ∈ ((I.repWitness M_G).varphi u v hlt hadj).support := by
        rcases Finset.mem_union.mp hx_real with hxT | hxP
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hxT
          exact Or.inl ⟨w, hw, rfl⟩
        · obtain ⟨⟨u, v⟩, hp, hxsup⟩ := Finset.mem_biUnion.mp hxP
          obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hp
          rw [dite_eq_left_of_eq_true (eq_true ⟨hlt, hadj⟩), List.mem_toFinset] at hxsup
          exact Or.inr ⟨u, v, hlt, hadj, hxsup⟩
      rcases hx_cases with ⟨w, hwV, rfl⟩ | ⟨u, v, hlt, hadj, hx_sup⟩
      · rw [hV_eq, Finset.mem_union] at hwV
        rcases hwV with hwT | hwC
        · exact hT_prev w hwT
        · exact absurd (Finset.mem_image_of_mem _ hwC) hx_notC
      · by_cases hxu : x = M_phys.phi u
        · rw [hxu] at hx_notC ⊢
          have huV : u ∈ H'.graph.verts := (H'.graph.adj_verts u v hadj).1
          rw [hV_eq, Finset.mem_union] at huV
          exact huV.elim (hT_prev u) (fun huC => absurd (Finset.mem_image_of_mem _ huC) hx_notC)
        · by_cases hxv : x = M_phys.phi v
          · rw [hxv] at hx_notC ⊢
            have hvV : v ∈ H'.graph.verts := (H'.graph.adj_verts u v hadj).2
            rw [hV_eq, Finset.mem_union] at hvV
            exact hvV.elim (hT_prev v) (fun hvC => absurd (Finset.mem_image_of_mem _ hvC) hx_notC)
          · have hx_phys : x ∈ (M_phys.varphi u v hlt hadj).support := by
              rw [← hM_G_sup u v hlt hadj]
              exact (I.repWalk_props (M_G.varphi u v hlt hadj)).1 x hx_sup
            have hx_extℓ : x ∈ I.diskExtVerts W_ws ℓ := by
              have hmem_v : ∀ {s t : ℕ} (p : (I.starG W_ws ℓ).adj.Walk s t),
                  s ∈ I.diskExtVerts W_ws ℓ → ∀ z ∈ p.support, z ∈ I.diskExtVerts W_ws ℓ := by
                intro s t p
                induction p with
                | @nil s => intro hs z hz; simp at hz; exact hz ▸ hs
                | @cons a b _ hab _ ih =>
                  intro ha z hz
                  rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
                  rcases hz with rfl | hr; exact ha; exact ih hab.2.2 z hr
              exact hmem_v (M_phys.varphi u v hlt hadj)
                (Finset.mem_inter.mp (M_phys.phi_maps u (H'.graph.adj_verts u v hadj).1)).2 x hx_phys
            by_cases hxG0 : x ∈ I.D.G0.verts
            · have hxD : x ∈ PG.D := hFresh_disj_D x hxG0 hx_extℓ
              exact (hdiskExt_iff (ℓ - 1) x).mpr (Or.inl (hint u v hlt hadj x hx_phys hxu hxv hxD))
            · -- `x ∉ I.D.G0.verts`, so `x ∈ I.D.interior F` for some flap `F ∈ I.diskFlaps W_ws ℓ`!
              have hfold_mem : ∀ (L : List FinSimpleGraph) (z : ℕ),
                  z ∈ L.foldr (fun F acc => F.verts ∪ acc) ∅ ↔ ∃ F ∈ L, z ∈ F.verts := by
                intro L z
                induction L with
                | nil => simp
                | cons F tl ih => simp [ih]
              have hx_fl : ∃ F ∈ I.diskFlaps W_ws ℓ, x ∈ F.verts := by
                unfold FlpszInstance.diskExtVerts at hx_extℓ
                rcases Finset.mem_union.mp hx_extℓ with hxW | hxF
                · exact absurd (hPG_sub_G0 (hW_sub_D (W_ws.diskVerts_sub_verts ℓ hxW))) hxG0
                · exact (hfold_mem _ x).mp hxF
              obtain ⟨F, hF_disk, hxF⟩ := hx_fl
              have hF_flaps : F ∈ I.D.flaps := (List.mem_filter.mp hF_disk).1
              have hx_intF : x ∈ I.D.interior F := Finset.mem_sdiff.mpr ⟨hxF, hxG0⟩
              -- No edge of `M_G.varphi u v` meets `I.A` because `M_phys.varphi u v` stays inside `diskExtVerts ℓ` disjoint from `I.A`!
              have hno_A : ∀ a ∈ I.A, ∀ z ∈ F.verts, s(a, z) ∉ (M_G.varphi u v hlt hadj).edges := by
                intro a ha z _ he
                have ha_sup : a ∈ (M_phys.varphi u v hlt hadj).support := by
                  rw [← hM_G_sup u v hlt hadj]
                  exact SimpleGraph.Walk.mem_support_of_mem_edges he (Sym2.mem_mk_left _ _)
                have ha_ext : a ∈ I.diskExtVerts W_ws ℓ := by
                  have hmem_v : ∀ {s t : ℕ} (p : (I.starG W_ws ℓ).adj.Walk s t),
                      s ∈ I.diskExtVerts W_ws ℓ → ∀ y ∈ p.support, y ∈ I.diskExtVerts W_ws ℓ := by
                    intro s t p
                    induction p with
                    | @nil s => intro hs y hy; simp at hy; exact hy ▸ hs
                    | @cons a1 b1 _ hab _ ih =>
                      intro ha1 y hy
                      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
                      rcases hy with rfl | hr; exact ha1; exact ih hab.2.2 y hr
                  exact hmem_v (M_phys.varphi u v hlt hadj)
                    (Finset.mem_inter.mp (M_phys.phi_maps u (H'.graph.adj_verts u v hadj).1)).2 a ha_sup
                exact Finset.disjoint_left.mp hA_disj ha ha_ext
              -- By `repWalk_props`, either `M_phys.phi u ∈ I.D.interior F` or `M_phys.phi v ∈ I.D.interior F`!
              have hend_int : M_phys.phi u ∈ I.D.interior F ∨ M_phys.phi v ∈ I.D.interior F := by
                by_contra hneither
                push Not at hneither
                exact (I.repWalk_props (M_G.varphi u v hlt hadj)).2.2.2.2 F hF_flaps
                  (M_G.varphi_isPath u v hlt hadj) hneither.1 hneither.2 hno_A x hx_sup hx_intF
              have hF_in_prev : ∀ w ∈ H'.graph.verts, M_phys.phi w ∈ I.D.interior F →
                  x ∈ I.diskExtVerts W_ws (ℓ - 1) := by
                intro w hwV hw_intF
                have hwT : w ∈ T_set := by
                  rw [hV_eq, Finset.mem_union] at hwV
                  refine hwV.resolve_right fun hwC => ?_
                  exact (Finset.mem_sdiff.mp hw_intF).2 (hPG_sub_G0 (hW_sub_D (hC_W w hwC)))
                have hw_prev : M_phys.phi w ∈ I.diskExtVerts W_ws (ℓ - 1) := hT_prev w hwT
                -- Since `M_phys.phi w ∈ I.D.interior F ∩ diskExtVerts (ℓ - 1)`, `F ∈ diskFlaps (ℓ - 1)`!
                unfold FlpszInstance.diskExtVerts at hw_prev ⊢
                rcases Finset.mem_union.mp hw_prev with hwW | hwFl
                · exact absurd (hPG_sub_G0 (hW_sub_D (W_ws.diskVerts_sub_verts (ℓ - 1) hwW))) (Finset.mem_sdiff.mp hw_intF).2
                · obtain ⟨F', hF'_disk, hwF'⟩ := (hfold_mem _ _).mp hwFl
                  have hF'_flaps : F' ∈ I.D.flaps := (List.mem_filter.mp hF'_disk).1
                  have hFF' : F = F' := by
                    by_contra hne
                    obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp hF_flaps
                    obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.mp hF'_flaps
                    have hidx_ne : (⟨i1, hi1⟩ : Fin I.D.flaps.length) ≠ ⟨i2, hi2⟩ := fun h =>
                      hne (by cases h; rfl)
                    have hdisj := I.D.flaps_inter_G0 ⟨i1, hi1⟩ ⟨i2, hi2⟩ hidx_ne
                    have hw_in : M_phys.phi w ∈ I.D.flaps[i1].verts ∩ I.D.flaps[i2].verts :=
                      Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hw_intF).1, hwF'⟩
                    exact (Finset.mem_sdiff.mp hw_intF).2 (hdisj hw_in)
                  subst hFF'
                  exact Finset.mem_union_right _ ((hfold_mem _ x).mpr ⟨F, hF'_disk, hxF⟩)
              rcases hend_int with huF | hvF
              · exact hF_in_prev u (H'.graph.adj_verts u v hadj).1 huF
              · exact hF_in_prev v (H'.graph.adj_verts u v hadj).2 hvF
  -- Now prove the main equivalence by unfolding `snapRealizableForm`!
  unfold snapRealizableForm
  dsimp only
  rw [sat_snapQuant]
  -- Helper: evaluate variables in the extended environment `(fV, fVS, fES)`
  let mkEnv (fV : Fin nVerts → ℕ) (fVS : Fin nEdges → Finset ℕ) (fES : Fin nEdges → Finset (Sym2 ℕ)) : MSO2Formula.Env :=
    { env with
      vEnv := fun v => if h : vSnapBase ≤ v ∧ v < vSnapBase + nVerts then fV ⟨v - vSnapBase, by wr_omega⟩ else env.vEnv v
      vsEnv := fun v => if h : vsSnapPBase ≤ v ∧ v < vsSnapPBase + nEdges then fVS ⟨v - vsSnapPBase, by wr_omega⟩ else env.vsEnv v
      esEnv := fun v => if h : esSnapBase ≤ v ∧ v < esSnapBase + nEdges then fES ⟨v - esSnapBase, by wr_omega⟩ else env.esEnv v }
  have hmkV : ∀ fV fVS fES (i : Fin nVerts), (mkEnv fV fVS fES).vEnv (vSnapBase + i.1) = fV i := fun fV fVS fES i => by
    dsimp only [mkEnv]; rw [dite_eq_left_of_eq_true (eq_true ⟨by wr_omega, by wr_omega⟩)]; exact congrArg fV (Fin.ext (by dsimp; wr_omega))
  have hmkV_ap : ∀ fV fVS fES (j : Fin mA), (mkEnv fV fVS fES).vEnv (vApBase + j.1) = ap ⟨a + j.1, by wr_omega⟩ := fun fV fVS fES j => by
    dsimp only [mkEnv]; rw [dite_eq_right_of_eq_false (eq_false (by wr_omega)), hVar_ap j]
  have hmkVS_P : ∀ fV fVS fES (k : Fin nEdges), (mkEnv fV fVS fES).vsEnv (vsSnapPBase + k.1) = fVS k := fun fV fVS fES k => by
    dsimp only [mkEnv]; rw [dite_eq_left_of_eq_true (eq_true ⟨by wr_omega, by wr_omega⟩)]; exact congrArg fVS (Fin.ext (by dsimp; wr_omega))
  have hmkES_E : ∀ fV fVS fES (k : Fin nEdges), (mkEnv fV fVS fES).esEnv (esSnapBase + k.1) = fES k := fun fV fVS fES k => by
    dsimp only [mkEnv]; rw [dite_eq_left_of_eq_true (eq_true ⟨by wr_omega, by wr_omega⟩)]; exact congrArg fES (Fin.ext (by dsimp; wr_omega))
  have hmkVS_fixed : ∀ fV fVS fES (x : ℕ), x < vsSnapPBase → (mkEnv fV fVS fES).vsEnv x = env.vsEnv x := fun fV fVS fES x hx => by
    dsimp only [mkEnv]; rw [dite_eq_right_of_eq_false (eq_false (by wr_omega))]
  have hpart_lt_snap : ∀ (r c : Fin (8 * (q + 2))), vsPartBase + r.1 * (8 * (q + 2)) + c.1 < vsSnapPBase := fun r c => by
    have h1 : (r.1 + 1) * (8 * (q + 2)) ≤ (8 * (q + 2)) * (8 * (q + 2)) := Nat.mul_le_mul_right _ r.2
    have hmul : r.1 * (8 * (q + 2)) + (8 * (q + 2)) = (r.1 + 1) * (8 * (q + 2)) := by ring
    have h2 := c.2; wr_omega
  have hmk_Part : ∀ fV fVS fES (r c : Fin (8 * (q + 2))),
      (mkEnv fV fVS fES).vsEnv (vsPartBase + r.1 * (8 * (q + 2)) + c.1) = PG.Part r c := fun fV fVS fES r c => by
    rw [hmkVS_fixed fV fVS fES _ (hpart_lt_snap r c), hPart_eq r c]
  have hmk_lr : ∀ fV fVS fES (k : ℕ) (hk : k < lrCells.length),
      (mkEnv fV fVS fES).vsEnv (lrCells[k]'hk).2.2 =
        W_ws.cell ⟨(lrCells[k]'hk).1, (hlr_cell k hk).1⟩ ⟨(lrCells[k]'hk).2.1, (hlr_cell k hk).2.1⟩ := fun fV fVS fES k hk => by
    have hvs_eq : (lrCells[k]'hk).2.2 = wsCellVs vsPartBase q PG.bi PG.bj (lrCells[k]'hk).1 (lrCells[k]'hk).2.1 :=
      (hlr_cell k hk).2.2.1
    have hlt : wsCellVs vsPartBase q PG.bi PG.bj (lrCells[k]'hk).1 (lrCells[k]'hk).2.1 < vsSnapPBase := by
      have h1 : PG.bi.1 * (2 * q + 4) ≤ 2 * (2 * q + 4) := Nat.mul_le_mul_right _ (by have := PG.bi.2; wr_omega)
      have h2 : PG.bj.1 * (2 * q + 4) ≤ 2 * (2 * q + 4) := Nat.mul_le_mul_right _ (by have := PG.bj.2; wr_omega)
      have hi : (lrCells[k]'hk).1 < 2 * q := (hlr_cell k hk).1
      have hj : (lrCells[k]'hk).2.1 < 2 * q := (hlr_cell k hk).2.1
      unfold wsCellVs
      exact hpart_lt_snap
        ⟨q + 2 + PG.bi.1 * (2 * q + 4) + (lrCells[k]'hk).1 + 2, by wr_omega⟩
        ⟨q + 2 + PG.bj.1 * (2 * q + 4) + (lrCells[k]'hk).2.1 + 2, by wr_omega⟩
    trans (mkEnv fV fVS fES).vsEnv (wsCellVs vsPartBase q PG.bi PG.bj (lrCells[k]'hk).1 (lrCells[k]'hk).2.1)
    · exact congrArg (mkEnv fV fVS fES).vsEnv hvs_eq
    · rw [hmkVS_fixed fV fVS fES _ hlt]
      exact (congrArg env.vsEnv hvs_eq.symm).trans (hlr_vs k hk)
  have hmk_diskExt : ∀ fV fVS fES (vEnv' : ℕ → ℕ) (ℓ' v : ℕ) (hℓ' : ℓ' < q) (vt₁ vt₂ : ℕ),
      vt₁ ≠ vt₂ →
      ((vInDiskExtForm (numColors := a + 1) vt₁ vt₂ vsScr (vsScr + 1) vsComp vsZ vsPartBase q PG.bi PG.bj ℓ' v).Sat
        C { mkEnv fV fVS fES with vEnv := vEnv' } ↔ vEnv' v ∈ I.diskExtVerts W_ws ℓ') :=
    fun fV fVS fES vEnv' ℓ' v hℓ' vt₁ vt₂ h12 => by
      have hS0C : vsScr ≠ vsComp := by wr_omega
      have hS0Z : vsScr ≠ vsZ := by wr_omega
      have hS0Part : ∀ r c : Fin (8 * (q + 2)), vsScr ≠ vsPartBase + r.1 * (8 * (q + 2)) + c.1 := fun r c => by
        have := hpart_lt_snap r c; wr_omega
      exact sat_vInDiskExtForm (W := W) (PG := PG) (I := I) (W_ws := W_ws)
        (vt₁ := vt₁) (vt₂ := vt₂) (vst₀ := vsScr) (vst₁ := vsScr + 1)
        (vsComp := vsComp) (vsZ := vsZ) (vsPartBase := vsPartBase) (ℓ := ℓ') (v := v)
        hℓ' h12 (by wr_omega) hS0C hS0Z hS0Part
        (by intro x; dsimp only; rw [hmkVS_fixed fV fVS fES vsComp (by wr_omega)]; exact hComp_eq x)
        (by dsimp only; rw [hmkVS_fixed fV fVS fES vsComp (by wr_omega)]; exact hComp_sub)
        (by dsimp only; rw [hmkVS_fixed fV fVS fES vsZ (by wr_omega)]; exact hZ_eq)
        (by intro x hx; dsimp only at hx; rw [hmkVS_fixed fV fVS fES vsComp (by wr_omega)] at hx; exact hComp_lt x hx)
        (by intro x hx y hy; dsimp only at hx hy; rw [hmkVS_fixed fV fVS fES vsComp (by wr_omega)] at hx hy; exact hAdj_comp x hx y hy)
        (hmk_Part fV fVS fES) hCell_eq (hdiskExt_iff ℓ')
  -- Helper for `vAdjApexForm` in `mkEnv`
  have hmk_adjAp : ∀ fV fVS fES (idx : ℕ) (hidx : idx < a + mA) (u : Fin nVerts),
      fV u ∈ I.diskExtVerts W_ws ℓ →
      ((vAdjApexForm a vScr vApBase idx (vSnapBase + u.1)).Sat C (mkEnv fV fVS fES) ↔
        I.G.graph.adj.Adj (ap ⟨idx, hidx⟩) (fV u)) := by
    intro fV fVS fES idx hidx u huExt
    unfold vAdjApexForm
    split_ifs with hlt
    · simp only [MSO2Formula.Sat, hCol_ap ⟨idx, hlt⟩, Finset.mem_singleton, sat_adj',
        Function.update_self, Function.update_of_ne (show vSnapBase + u.1 ≠ vScr by wr_omega), hmkV]
      constructor
      · rintro ⟨w, _, rfl, hadj⟩; exact (hAdj_ap ⟨idx, hidx⟩ (fV u) huExt).mp hadj
      · intro hadj; exact ⟨ap ⟨idx, hidx⟩, hAp_lt ⟨idx, hidx⟩, rfl, (hAdj_ap ⟨idx, hidx⟩ (fV u) huExt).mpr hadj⟩
    · simp only [sat_adj', hmkV]
      have hj : idx - a < mA := by wr_omega
      have hvar := hmkV_ap fV fVS fES ⟨idx - a, hj⟩
      have hidx_eq : (⟨a + (idx - a), by wr_omega⟩ : Fin (a + mA)) = ⟨idx, hidx⟩ := Fin.ext (by dsimp; wr_omega)
      rw [hvar, hidx_eq]
      exact hAdj_ap ⟨idx, hidx⟩ (fV u) huExt
  -- Helper: lift a `C`-walk inside `I.diskExtVerts W_ws ℓ` to `(I.starG W_ws ℓ).adj.Walk` and back.
  have hwalk_to_star : ∀ {s t : ℕ} (w : C.adj.Walk s t),
      (∀ x ∈ w.support, x ∈ I.diskExtVerts W_ws ℓ) →
      ∃ w' : (I.starG W_ws ℓ).adj.Walk s t, w'.support = w.support := by
    intro s t w hw
    induction w with
    | nil => exact ⟨.nil, rfl⟩
    | @cons x y _ hxy _ ih =>
      have hx := hw x (by simp)
      have hy := hw y (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
      obtain ⟨w', hw'⟩ := ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))
      exact ⟨.cons ((hAdj_I x hx y hy).mp hxy) w', by simp [hw']⟩
  have hwalk_from_star : ∀ {s t : ℕ} (w : (I.starG W_ws ℓ).adj.Walk s t),
      s ∈ I.diskExtVerts W_ws ℓ →
      (∀ x ∈ w.support, x ∈ I.diskExtVerts W_ws ℓ) ∧ ∃ w' : C.adj.Walk s t, w'.support = w.support := by
    intro s t w
    induction w with
    | @nil s => intro hs; exact ⟨fun x hx => by simp at hx; exact hx ▸ hs, .nil, rfl⟩
    | @cons x y _ hxy _ ih =>
      intro hx
      have hy : y ∈ I.diskExtVerts W_ws ℓ := hxy.2.2
      obtain ⟨hsup, w', hw'⟩ := ih hy
      refine ⟨fun z hz => by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hr; exact hx; exact hsup z hr,
        .cons ((hAdj_I x hx y hy).mpr hxy) w', by simp [hw']⟩
  -- Both directions!
  constructor
  · rintro ⟨fV, hfV_lt, fVS, hfVS_sub, fES, hfES_sub, hdist, hold, hnewLR, hnewOrd, hpaths, hdisjP⟩
    let env1 := mkEnv fV fVS fES
    -- 1. `fV` is injective.
    have hfV_inj : Function.Injective fV := by
      intro i j hij
      by_contra hne
      suffices ∀ a b : Fin nVerts, a.1 < b.1 → fV a ≠ fV b by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact this i j hlt hij
        · exact this j i hgt hij.symm
      intro a b hab
      rw [sat_conj'] at hdist
      have hd := hdist (MSO2Formula.neg (.vEq (vSnapBase + a.1) (vSnapBase + b.1)))
        (List.mem_flatMap.mpr ⟨a.1, List.mem_range.mpr a.2, List.mem_map.mpr
          ⟨b.1 - a.1 - 1, List.mem_range.mpr (by wr_omega), by simp [show a.1 + 1 + (b.1 - a.1 - 1) = b.1 by wr_omega]⟩⟩)
      change (mkEnv fV fVS fES).vEnv (vSnapBase + a.1) ≠ (mkEnv fV fVS fES).vEnv (vSnapBase + b.1) at hd
      rw [hmkV fV fVS fES a, hmkV fV fVS fES b] at hd
      exact hd
    -- 2. Old vertices `u < tCard` lie in `diskExtVerts (ℓ - 1)` and satisfy apex-neighbor demands.
    have hold_spec : ∀ u (hu : u < pat.tCard),
        fV ⟨u, by wr_omega⟩ ∈ I.diskExtVerts W_ws (ℓ - 1) ∧
        ∀ idx ∈ pat.outMask.getD u [], ∀ (hidx : idx < a + mA),
          I.G.graph.adj.Adj (ap ⟨idx, hidx⟩) (fV ⟨u, by wr_omega⟩) := by
      intro u hu
      rw [sat_conj'] at hold
      have hu_sat := hold _ (List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩)
      obtain ⟨hprev, hout⟩ := hu_sat
      rw [hmk_diskExt fV fVS fES (mkEnv fV fVS fES).vEnv (ℓ - 1) (vSnapBase + u) (by wr_omega) vScr (vScr + 1) (by wr_omega),
          hmkV fV fVS fES ⟨u, by wr_omega⟩] at hprev
      refine ⟨hprev, fun idx hidx_mem hidx_lt => ?_⟩
      rw [sat_conj'] at hout
      have h1 := hout _ (List.mem_map.mpr ⟨idx, hidx_mem, rfl⟩)
      exact (hmk_adjAp fV fVS fES idx hidx_lt ⟨u, by wr_omega⟩ (hprev_sub_cur hprev)).mp h1
    -- 3. New vertices `c < pat.s` lie in `lrCells` in strictly increasing index order.
    have hnew_cell : ∀ c (hc : c < pat.s),
        ∃ k, ∃ hk : k < lrCells.length,
          fV ⟨pat.tCard + c, by wr_omega⟩ ∈ W_ws.cell ⟨(lrCells[k]'hk).1, (hlr_cell k hk).1⟩ ⟨(lrCells[k]'hk).2.1, (hlr_cell k hk).2.1⟩ := by
      intro c hc
      rw [sat_conj'] at hnewLR
      have h1 := hnewLR _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)
      rw [sat_disj] at h1
      obtain ⟨_, hmem, hsat⟩ := h1
      obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hentry
      change (mkEnv fV fVS fES).vEnv (vSnapBase + pat.tCard + c) ∈ (mkEnv fV fVS fES).vsEnv (lrCells[k]'hk).2.2 at hsat
      rw [show vSnapBase + pat.tCard + c = vSnapBase + (pat.tCard + c) by wr_omega,
        hmkV fV fVS fES ⟨pat.tCard + c, by wr_omega⟩, hmk_lr fV fVS fES k hk] at hsat
      exact ⟨k, hk, hsat⟩
    have hnew_ord : ∀ c₁ c₂ (hc₁ : c₁ < pat.s) (hc₂ : c₂ < pat.s), c₁ < c₂ →
        ∀ k₁ k₂ (hk₁ : k₁ < lrCells.length) (hk₂ : k₂ < lrCells.length),
          fV ⟨pat.tCard + c₁, by wr_omega⟩ ∈ W_ws.cell ⟨(lrCells[k₁]'hk₁).1, (hlr_cell k₁ hk₁).1⟩ ⟨(lrCells[k₁]'hk₁).2.1, (hlr_cell k₁ hk₁).2.1⟩ →
          fV ⟨pat.tCard + c₂, by wr_omega⟩ ∈ W_ws.cell ⟨(lrCells[k₂]'hk₂).1, (hlr_cell k₂ hk₂).1⟩ ⟨(lrCells[k₂]'hk₂).2.1, (hlr_cell k₂ hk₂).2.1⟩ →
          k₁ < k₂ := by
      intro c₁ c₂ hc₁ hc₂ hlt k₁ k₂ hk₁ hk₂ hm₁ hm₂
      by_contra hge
      have hk_le : k₂ ≤ k₁ := by wr_omega
      rw [sat_conj'] at hnewOrd
      have hpair := hnewOrd _ (List.mem_flatMap.mpr ⟨c₁, List.mem_range.mpr hc₁,
        List.mem_map.mpr ⟨c₂ - c₁ - 1, List.mem_range.mpr (by wr_omega), rfl⟩⟩)
      rw [show c₁ + 1 + (c₂ - c₁ - 1) = c₂ by wr_omega] at hpair
      rw [sat_conj'] at hpair
      have hbad := hpair _ (List.mem_flatMap.mpr ⟨k₁, List.mem_range.mpr hk₁,
        List.mem_map.mpr ⟨k₂, List.mem_range.mpr (by wr_omega), rfl⟩⟩)
      change ¬ ((mkEnv fV fVS fES).vEnv (vSnapBase + pat.tCard + c₁) ∈ (mkEnv fV fVS fES).vsEnv (lrCells.getD k₁ (0, 0, 0)).2.2 ∧
        (mkEnv fV fVS fES).vEnv (vSnapBase + pat.tCard + c₂) ∈ (mkEnv fV fVS fES).vsEnv (lrCells.getD k₂ (0, 0, 0)).2.2) at hbad
      rw [List.getD_eq_getElem _ _ hk₁, List.getD_eq_getElem _ _ hk₂,
        show vSnapBase + pat.tCard + c₁ = vSnapBase + (pat.tCard + c₁) by wr_omega,
        show vSnapBase + pat.tCard + c₂ = vSnapBase + (pat.tCard + c₂) by wr_omega,
        hmkV fV fVS fES ⟨pat.tCard + c₁, by wr_omega⟩, hmkV fV fVS fES ⟨pat.tCard + c₂, by wr_omega⟩,
        hmk_lr fV fVS fES k₁ hk₁, hmk_lr fV fVS fES k₂ hk₂] at hbad
      exact hbad ⟨hm₁, hm₂⟩
    -- 4. Every edge `k < nEdges` gives a simple path in `I.starG W_ws ℓ` with `support.toFinset = fVS k`.
    have hedge_walk : ∀ k : Fin nEdges,
        let e := edges[k.1]'k.2
        ∃ w : (I.starG W_ws ℓ).adj.Walk (fV ⟨e.1, by have := hall_lt e (List.getElem_mem k.2); wr_omega⟩)
            (fV ⟨e.2, by have := hall_lt e (List.getElem_mem k.2); wr_omega⟩),
          w.IsPath ∧ w.support.toFinset = fVS k ∧
          (∀ wIdx : Fin nVerts, wIdx.1 ≠ e.1 → wIdx.1 ≠ e.2 → fV wIdx ∉ w.support) ∧
          (∀ x ∈ w.support, x ≠ fV ⟨e.1, by have := hall_lt e (List.getElem_mem k.2); wr_omega⟩ →
            x ≠ fV ⟨e.2, by have := hall_lt e (List.getElem_mem k.2); wr_omega⟩ →
            x ∈ PG.D → x ∈ W_ws.diskVerts (ℓ - 1)) := by
      intro k
      wr_set e := edges[k.1]'k.2 with he_def
      have he_lt := hall_lt e (List.getElem_mem k.2)
      rw [sat_conj'] at hpaths
      have hk_sat := hpaths _ (List.mem_map.mpr ⟨k.1, List.mem_range.mpr k.2, rfl⟩)
      rw [List.getD_eq_getElem _ _ k.2, ← he_def] at hk_sat
      obtain ⟨hsp, hinExt, havoid, hpubPrev⟩ := hk_sat
      rw [sat_simplePathForm (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
        (by rw [hmkVS_P]; exact hfVS_sub k) (by rw [hmkES_E]; exact hfES_sub k)] at hsp
      rw [hmkV fV fVS fES ⟨e.1, by wr_omega⟩, hmkV fV fVS fES ⟨e.2, by wr_omega⟩, hmkVS_P, hmkES_E] at hsp
      obtain ⟨_, wC, hwC_path, hwC_P, _⟩ := hsp
      have hP_inExt : ∀ x ∈ fVS k, x ∈ I.diskExtVerts W_ws ℓ := by
        intro x hx
        rw [sat_allV] at hinExt
        have h1 := hinExt x (Finset.mem_range.mp (hfVS_sub k hx))
        rw [sat_impForm] at h1
        have h2 := h1 (by
          change Function.update (mkEnv fV fVS fES).vEnv vScr x vScr ∈ (mkEnv fV fVS fES).vsEnv (vsSnapPBase + k.1)
          rw [Function.update_self, hmkVS_P]; exact hx)
        have hde := hmk_diskExt fV fVS fES (Function.update (mkEnv fV fVS fES).vEnv vScr x) ℓ vScr hℓq (vScr + 1) (vScr + 2) (by wr_omega)
        rw [Function.update_self] at hde
        exact hde.mp h2
      obtain ⟨wS, hwS_sup⟩ := hwalk_to_star wC (fun x hx => hP_inExt x (hwC_P ▸ List.mem_toFinset.mpr hx))
      refine ⟨wS, by rw [SimpleGraph.Walk.isPath_def, hwS_sup]; exact hwC_path.support_nodup,
        by rw [hwS_sup]; exact hwC_P, ?_, ?_⟩
      · intro wIdx h1 h2 hmem
        rw [← he_def] at h1 h2
        rw [sat_conj'] at havoid
        have hnot := havoid (MSO2Formula.neg (.vMem (vSnapBase + wIdx.1) (vsSnapPBase + k.1)))
          (List.mem_filterMap.mpr ⟨wIdx.1, List.mem_range.mpr wIdx.2, by simp [h1, h2]⟩)
        change (mkEnv fV fVS fES).vEnv (vSnapBase + wIdx.1) ∉ (mkEnv fV fVS fES).vsEnv (vsSnapPBase + k.1) at hnot
        rw [hmkV fV fVS fES wIdx, hmkVS_P] at hnot
        exact hnot (hwC_P ▸ List.mem_toFinset.mpr (hwS_sup ▸ hmem))
      · intro x hx hne1 hne2 hxD
        have hne1' : x ≠ fV ⟨e.1, by wr_omega⟩ := hne1
        have hne2' : x ≠ fV ⟨e.2, by wr_omega⟩ := hne2
        have hxP : x ∈ fVS k := hwC_P ▸ List.mem_toFinset.mpr (hwS_sup ▸ hx)
        rw [sat_allV] at hpubPrev
        have h1 := hpubPrev x (Finset.mem_range.mp (hfVS_sub k hxP))
        rw [sat_impForm] at h1
        have h2 := h1 (by
          change Function.update (mkEnv fV fVS fES).vEnv vScr x vScr ∈ (mkEnv fV fVS fES).vsEnv (vsSnapPBase + k.1) ∧
            Function.update (mkEnv fV fVS fES).vEnv vScr x vScr ≠ Function.update (mkEnv fV fVS fES).vEnv vScr x (vSnapBase + e.1) ∧
            Function.update (mkEnv fV fVS fES).vEnv vScr x vScr ≠ Function.update (mkEnv fV fVS fES).vEnv vScr x (vSnapBase + e.2) ∧
            Function.update (mkEnv fV fVS fES).vEnv vScr x vScr ∈ (mkEnv fV fVS fES).vsEnv vsD
          rw [Function.update_self, Function.update_of_ne (show vSnapBase + e.1 ≠ vScr by wr_omega),
            Function.update_of_ne (show vSnapBase + e.2 ≠ vScr by wr_omega),
            hmkVS_P, hmkV fV fVS fES ⟨e.1, by wr_omega⟩, hmkV fV fVS fES ⟨e.2, by wr_omega⟩,
            hmkVS_fixed fV fVS fES vsD (by wr_omega), hD_eq]
          exact ⟨hxP, hne1', hne2', hxD⟩)
        have hdisk_sat := sat_vInDiskForm (C := C) (W := W) (PG := PG) (W_ws := W_ws)
          (env := { mkEnv fV fVS fES with vEnv := Function.update (mkEnv fV fVS fES).vEnv vScr x })
          (ℓ := ℓ - 1) (by wr_omega) (hmk_Part fV fVS fES) hCell_eq (v := vScr)
        dsimp only at hdisk_sat
        rw [Function.update_self] at hdisk_sat
        exact hdisk_sat.mp h2
    choose walkOf hwalkOf using hedge_walk
    -- 5. Construct `H` (from `exists_ambient_of_valid`), `H' = pat.toH'`, and `M_phys : RootedTopoMinor pat.toH' (I.starRooted W_ws ℓ)`!
    obtain ⟨H, hH_roots, hH_inter, hH_size, hH'_sd⟩ := exists_ambient_of_valid hv
    have hphi_ext : ∀ i : Fin nVerts, fV i ∈ I.diskExtVerts W_ws ℓ := fun i => by
      by_cases hi : i.1 < pat.tCard
      · exact hprev_sub_cur (hold_spec i.1 hi).1
      · obtain ⟨k, hk, hmem⟩ := hnew_cell (i.1 - pat.tCard) (by wr_omega)
        have hi_eq : (⟨pat.tCard + (i.1 - pat.tCard), by wr_omega⟩ : Fin nVerts) = i := Fin.ext (by dsimp; wr_omega)
        rw [hi_eq] at hmem
        have hfr := (hlr_cell k hk).2.2.2.1
        have hdisk : fV i ∈ W_ws.diskVerts ℓ := by
          rw [W_ws.mem_diskVerts_iff]
          exact ⟨ℓ, le_rfl, (W_ws.mem_frameVerts_iff ℓ _).mpr ⟨_, _, hfr, hmem⟩⟩
        exact (hdiskExt_iff ℓ _).mpr (Or.inl hdisk)
    have hdiskExt_sub_G : ∀ x ∈ I.diskExtVerts W_ws ℓ, x ∈ I.G.graph.verts := fun x hx => by
      rcases (I.mem_diskExtVerts_iff W_ws ℓ x).mp hx with hxW | ⟨F, hF, _, hxF⟩
      · have hxG0 : x ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W_ws.verts_sub (W_ws.diskVerts_sub_verts ℓ hxW)
        have hxB' : x ∈ I.B'.verts := I.Bstar_verts ▸ I.D.G0_sub.1 hxG0
        have hxGA : x ∈ (I.G.graph.deleteVerts I.A).verts := I.sep.2.2.1.symm ▸ Finset.mem_union_right _ hxB'
        exact (FinSimpleGraph.mem_deleteVerts_verts.mp hxGA).1
      · exact (I.flap_verts_sub_G hF hxF).1
    have hphi_in_star : ∀ i : Fin nVerts, fV i ∈ (I.starRooted W_ws ℓ).graph.verts := fun i =>
      Finset.mem_inter.mpr ⟨hdiskExt_sub_G _ (hphi_ext i), hphi_ext i⟩
    have hedge_idx : ∀ u v, u < v → pat.toH'.graph.adj.Adj u v →
        ∃ k : Fin nEdges, edges[k.1]'k.2 = (u, v) := by
      intro u v hlt hadj
      rw [hall_adj] at hadj
      rcases hadj with h1 | h2
      · obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp h1; exact ⟨⟨k, hk⟩, heq⟩
      · have := hall_lt (v, u) h2; wr_omega
    let phiFn : ℕ → ℕ := fun u => if h : u < nVerts then fV ⟨u, h⟩ else 0
    let varphiFn : (u v : ℕ) → u < v → pat.toH'.graph.adj.Adj u v → (I.starRooted W_ws ℓ).graph.adj.Walk (phiFn u) (phiFn v) :=
      fun u v hlt hadj =>
        let k := (hedge_idx u v hlt hadj).choose
        have hk := (hedge_idx u v hlt hadj).choose_spec
        have hu : u < nVerts := Finset.mem_range.mp (pat.toH'.graph.adj_verts u v hadj).1
        have hv' : v < nVerts := Finset.mem_range.mp (pat.toH'.graph.adj_verts u v hadj).2
        have h1 : fV ⟨(edges[k.1]'k.2).1, _⟩ = phiFn u := by
          dsimp only [phiFn]; rw [dite_eq_left_of_eq_true (eq_true hu)]; congr 1; exact Fin.ext (congrArg Prod.fst hk)
        have h2 : fV ⟨(edges[k.1]'k.2).2, _⟩ = phiFn v := by
          dsimp only [phiFn]; rw [dite_eq_left_of_eq_true (eq_true hv')]; congr 1; exact Fin.ext (congrArg Prod.snd hk)
        (walkOf k).copy h1 h2
    have hvarphi_sup : ∀ u v hlt hadj, (varphiFn u v hlt hadj).support = (walkOf (hedge_idx u v hlt hadj).choose).support :=
      fun _ _ _ _ => SimpleGraph.Walk.support_copy _ _ _
    obtain ⟨M_phys, hM_phi, hM_sup⟩ : ∃ M_phys : RootedTopoMinor pat.toH' (I.starRooted W_ws ℓ),
        M_phys.phi = phiFn ∧ ∀ u v hlt hadj, (M_phys.varphi u v hlt hadj).support = (walkOf (hedge_idx u v hlt hadj).choose).support := ⟨
      { phi := phiFn
        phi_maps := fun u hu => by
          have hlt : u < nVerts := Finset.mem_range.mp hu
          dsimp only [phiFn]; rw [dite_eq_left_of_eq_true (eq_true hlt)]; exact hphi_in_star ⟨u, hlt⟩
        phi_inj := fun u hu v hv' heq => by
          have hu' : u < nVerts := Finset.mem_range.mp hu
          have hv'' : v < nVerts := Finset.mem_range.mp hv'
          dsimp only [phiFn] at heq; rw [dite_eq_left_of_eq_true (eq_true hu'), dite_eq_left_of_eq_true (eq_true hv'')] at heq
          exact congrArg Fin.val (hfV_inj heq)
        phi_roots := fun _ h => by simp [FolioApexSnapPattern.toH'] at h
        varphi := varphiFn
        varphi_isPath := fun u v hlt hadj =>
          (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hwalkOf _).1
        intern_avoid_branch := fun u v hlt hadj w hw hmem => by
          wr_set k := (hedge_idx u v hlt hadj).choose
          have hw_lt : w < nVerts := Finset.mem_range.mp hw
          have hmem' : fV ⟨w, hw_lt⟩ ∈ (walkOf k).support.tail.dropLast := by
            rw [hvarphi_sup u v hlt hadj] at hmem
            dsimp only [phiFn] at hmem; rw [dite_eq_left_of_eq_true (eq_true hw_lt)] at hmem
            exact hmem
          have hne_ends := walk_mem_tail_dropLast_ne (walkOf k) (hwalkOf k).1 hmem'
          have hsup := List.mem_of_mem_tail (List.dropLast_subset _ hmem')
          have hne1 : w ≠ (edges[k.1]'k.2).1 := fun h => hne_ends.1 (by congr 1; exact Fin.ext h)
          have hne2 : w ≠ (edges[k.1]'k.2).2 := fun h => hne_ends.2 (by congr 1; exact Fin.ext h)
          exact (hwalkOf k).2.2.1 ⟨w, hw_lt⟩ hne1 hne2 hsup
        intern_disjoint := fun u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x hx1 hx2 => by
          wr_set k₁ := (hedge_idx u₁ v₁ h1 ha1).choose
          wr_set k₂ := (hedge_idx u₂ v₂ h2 ha2).choose
          have hk₁ := (hedge_idx u₁ v₁ h1 ha1).choose_spec
          have hk₂ := (hedge_idx u₂ v₂ h2 ha2).choose_spec
          have hk_ne : k₁ ≠ k₂ := fun h => hne (by
            have := hk₁.symm.trans ((congrArg (fun idx : Fin nEdges => edges[idx.1]'idx.2) h).trans hk₂)
            exact this)
          rw [hvarphi_sup u₁ v₁ h1 ha1] at hx1
          rw [hvarphi_sup u₂ v₂ h2 ha2] at hx2
          have hne1 := walk_mem_tail_dropLast_ne (walkOf k₁) (hwalkOf k₁).1 hx1
          have hne2 := walk_mem_tail_dropLast_ne (walkOf k₂) (hwalkOf k₂).1 hx2
          have hs1 : x ∈ fVS k₁ := (hwalkOf k₁).2.1 ▸ List.mem_toFinset.mpr (List.mem_of_mem_tail (List.dropLast_subset _ hx1))
          have hs2 : x ∈ fVS k₂ := (hwalkOf k₂).2.1 ▸ List.mem_toFinset.mpr (List.mem_of_mem_tail (List.dropLast_subset _ hx2))
          suffices ∀ a b : Fin nEdges, a.1 < b.1 →
              ∀ y ∈ fVS a, y ∈ fVS b →
                y ≠ fV ⟨(edges[a.1]'a.2).1, by have := hall_lt _ (List.getElem_mem a.2); wr_omega⟩ →
                y ≠ fV ⟨(edges[a.1]'a.2).2, by have := hall_lt _ (List.getElem_mem a.2); wr_omega⟩ →
                y ≠ fV ⟨(edges[b.1]'b.2).1, by have := hall_lt _ (List.getElem_mem b.2); wr_omega⟩ →
                y ≠ fV ⟨(edges[b.1]'b.2).2, by have := hall_lt _ (List.getElem_mem b.2); wr_omega⟩ → False by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk_ne) with hlt | hgt
            · exact this k₁ k₂ hlt x hs1 hs2 hne1.1 hne1.2 hne2.1 hne2.2
            · exact this k₂ k₁ hgt x hs2 hs1 hne2.1 hne2.2 hne1.1 hne1.2
          intro a b hab y hy1 hy2 ha1' ha2' hb1' hb2'
          rw [sat_conj'] at hdisjP
          have hbad := hdisjP _ (List.mem_flatMap.mpr ⟨a.1, List.mem_range.mpr a.2,
            List.mem_map.mpr ⟨b.1 - a.1 - 1, List.mem_range.mpr (by change b.1 - a.1 - 1 < nEdges - (a.1 + 1); wr_omega), rfl⟩⟩)
          rw [show a.1 + 1 + (b.1 - a.1 - 1) = b.1 by wr_omega] at hbad
          change ¬ ∃ z < C.n,
            Function.update (mkEnv fV fVS fES).vEnv vScr z vScr ∈ (mkEnv fV fVS fES).vsEnv (vsSnapPBase + a.1) ∧
            Function.update (mkEnv fV fVS fES).vEnv vScr z vScr ∈ (mkEnv fV fVS fES).vsEnv (vsSnapPBase + b.1) ∧
            Function.update (mkEnv fV fVS fES).vEnv vScr z vScr ≠ Function.update (mkEnv fV fVS fES).vEnv vScr z (vSnapBase + (edges.getD a.1 (0, 0)).1) ∧
            Function.update (mkEnv fV fVS fES).vEnv vScr z vScr ≠ Function.update (mkEnv fV fVS fES).vEnv vScr z (vSnapBase + (edges.getD a.1 (0, 0)).2) ∧
            Function.update (mkEnv fV fVS fES).vEnv vScr z vScr ≠ Function.update (mkEnv fV fVS fES).vEnv vScr z (vSnapBase + (edges.getD b.1 (0, 0)).1) ∧
            Function.update (mkEnv fV fVS fES).vEnv vScr z vScr ≠ Function.update (mkEnv fV fVS fES).vEnv vScr z (vSnapBase + (edges.getD b.1 (0, 0)).2) at hbad
          apply hbad
          refine ⟨y, Finset.mem_range.mp (hfVS_sub a hy1), ?_⟩
          have ha_lt := hall_lt _ (List.getElem_mem a.2)
          have hb_lt := hall_lt _ (List.getElem_mem b.2)
          rw [List.getD_eq_getElem _ _ a.2, List.getD_eq_getElem _ _ b.2, Function.update_self,
            Function.update_of_ne (show vSnapBase + (edges[a.1]'a.2).1 ≠ vScr by wr_omega),
            Function.update_of_ne (show vSnapBase + (edges[a.1]'a.2).2 ≠ vScr by wr_omega),
            Function.update_of_ne (show vSnapBase + (edges[b.1]'b.2).1 ≠ vScr by wr_omega),
            Function.update_of_ne (show vSnapBase + (edges[b.1]'b.2).2 ≠ vScr by wr_omega),
            hmkVS_P fV fVS fES a, hmkVS_P fV fVS fES b,
            hmkV fV fVS fES ⟨(edges[a.1]'a.2).1, by wr_omega⟩, hmkV fV fVS fES ⟨(edges[a.1]'a.2).2, by wr_omega⟩,
            hmkV fV fVS fES ⟨(edges[b.1]'b.2).1, by wr_omega⟩, hmkV fV fVS fES ⟨(edges[b.1]'b.2).2, by wr_omega⟩]
          exact ⟨hy1, hy2, ha1', ha2', hb1', hb2'⟩ }, rfl, hvarphi_sup⟩
    -- 6. Build `P : I.PartialSolution W_ws ℓ η` and verify `I.camera W_ws ℓ η P = patToSnap ...`!
    have hC_eq : pat.toH'.graph.verts \ H.graph.verts = (Finset.range pat.s).image (pat.tCard + ·) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hxV, hxH⟩
        have hge : pat.tCard ≤ x := by
          by_contra hlt
          have hmem : x ∈ pat.toH'.graph.verts ∩ H.graph.verts := by rw [hH_inter, Finset.mem_range]; wr_omega
          exact hxH (Finset.mem_inter.mp hmem).2
        simp only [FolioApexSnapPattern.toH', Finset.mem_range] at hxV
        exact ⟨x - pat.tCard, by wr_omega, by wr_omega⟩
      · rintro ⟨c, hc, rfl⟩
        refine ⟨Finset.mem_range.mpr (by wr_omega), fun hxH => ?_⟩
        have hmem : pat.tCard + c ∈ pat.toH'.graph.verts ∩ H.graph.verts :=
          Finset.mem_inter.mpr ⟨Finset.mem_range.mpr (by wr_omega), hxH⟩
        rw [hH_inter, Finset.mem_range] at hmem; wr_omega
    have hTP_size : (pat.toH'.graph.verts ∩ H.graph.verts).card +
        (pat.toH'.graph.edgePairs.filter fun p => p.1 ∈ H.graph.verts ∧ p.2 ∈ H.graph.verts).card ≤ I.snapBound := by
      rw [hH_inter, Finset.card_range]
      have hcard_e : (pat.toH'.graph.edgePairs.filter fun p => p.1 ∈ H.graph.verts ∧ p.2 ∈ H.graph.verts).card =
          pat.edges.length := by
        have hset : pat.toH'.graph.edgePairs.filter (fun p => p.1 ∈ H.graph.verts ∧ p.2 ∈ H.graph.verts) =
            pat.edges.toFinset := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, FinSimpleGraph.edgePairs, Finset.mem_product, List.mem_toFinset, hall_adj]
          constructor
          · rintro ⟨⟨⟨huV, hvV⟩, hlt, h1 | h2⟩, huH, hvH⟩
            · have hu' : u < pat.tCard := Finset.mem_range.mp (hH_inter ▸ Finset.mem_inter.mpr ⟨huV, huH⟩)
              have hv' : v < pat.tCard := Finset.mem_range.mp (hH_inter ▸ Finset.mem_inter.mpr ⟨hvV, hvH⟩)
              change (u, v) ∈ pat.allEdges at h1
              simp only [FolioApexSnapPattern.allEdges, List.mem_append, List.mem_filterMap, List.mem_range] at h1
              rcases h1 with (he | ⟨c, _, hEq⟩) | ⟨c, _, hEq⟩
              · exact he
              · cases hfc : pat.f.getD c (Sum.inl 0) with
                | inl u' => simp only [hfc] at hEq; injection hEq with hEq'; have := congrArg Prod.snd hEq'; wr_omega
                | inr _ => simp only [hfc] at hEq; cases hEq
              · cases hfc : pat.f.getD c (Sum.inl 0) with
                | inl _ => simp only [hfc] at hEq; cases hEq
                | inr c' =>
                  simp only [hfc] at hEq; split_ifs at hEq
                  injection hEq with hEq'; have := congrArg Prod.snd hEq'; wr_omega
            · have := hall_lt (v, u) h2; wr_omega
          · intro he
            have hlt := hed_lt (u, v) he
            have huI : u ∈ pat.toH'.graph.verts ∩ H.graph.verts := hH_inter ▸ Finset.mem_range.mpr (by wr_omega)
            have hvI : v ∈ pat.toH'.graph.verts ∩ H.graph.verts := hH_inter ▸ Finset.mem_range.mpr hlt.2
            exact ⟨⟨⟨(Finset.mem_inter.mp huI).1, (Finset.mem_inter.mp hvI).1⟩, hlt.1,
              Or.inl (List.mem_append_left _ (List.mem_append_left _ he))⟩,
              (Finset.mem_inter.mp huI).2, (Finset.mem_inter.mp hvI).2⟩
        rw [hset, List.toFinset_card_of_nodup hed_nd]
      rw [hcard_e]; exact htp_le
    let outFn : ℕ → Finset ℕ := fun u =>
      if u < pat.tCard then
        Finset.univ.image (fun j : Fin (a + mA) => ap j) |>.filter fun x =>
          ∃ j : Fin (a + mA), j.1 ∈ pat.outMask.getD u [] ∧ ap j = x
      else ∅
    have hV_split : pat.toH'.graph.verts = Finset.range pat.tCard ∪ (pat.toH'.graph.verts \ H.graph.verts) := by
      rw [hC_eq]; ext x; simp only [FolioApexSnapPattern.toH', Finset.mem_union, Finset.mem_range, Finset.mem_image]
      constructor
      · intro hx; by_cases h : x < pat.tCard; exact Or.inl h; exact Or.inr ⟨x - pat.tCard, by wr_omega, by wr_omega⟩
      · rintro (h | ⟨c, hc, rfl⟩) <;> wr_omega
    have hTC_disj : Disjoint (Finset.range pat.tCard) (pat.toH'.graph.verts \ H.graph.verts) := by
      rw [hC_eq, Finset.disjoint_left]; intro x hx1 hx2
      rw [Finset.mem_range] at hx1; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx2; wr_omega
    have hC_in_W : ∀ c ∈ pat.toH'.graph.verts \ H.graph.verts, M_phys.phi c ∈ W_ws.verts := by
      intro x hx
      rw [hC_eq] at hx; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
      have hc' : c < pat.s := Finset.mem_range.mp hc
      obtain ⟨k, hk, hmem⟩ := hnew_cell c hc'
      rw [hM_phi]; change (if h : pat.tCard + c < nVerts then fV ⟨pat.tCard + c, h⟩ else 0) ∈ W_ws.verts
      rw [dite_eq_left_of_eq_true (eq_true (by wr_omega))]
      exact W_ws.cell_sub_verts _ _ hmem
    have hT_in_prev : ∀ u ∈ Finset.range pat.tCard, M_phys.phi u ∈ I.diskExtVerts W_ws (ℓ - 1) := by
      intro u hu; rw [Finset.mem_range] at hu
      rw [hM_phi]; change (if h : u < nVerts then fV ⟨u, h⟩ else 0) ∈ I.diskExtVerts W_ws (ℓ - 1)
      rw [dite_eq_left_of_eq_true (eq_true (by wr_omega))]
      exact (hold_spec u hu).1
    obtain ⟨P, hP_H, hP_H', hP_phi, hP_out⟩ : ∃ P : I.PartialSolution W_ws ℓ η, P.H = H ∧ P.H' = pat.toH' ∧ P.M_phys.phi = phiFn ∧ P.out = outFn := ⟨
      { H := H
        H' := pat.toH'
        H_size := hH_size
        TP_size := hTP_size
        H'_sd := hH'_sd
        M_phys := M_phys
        out := outFn
        rep_in_prev := (hrep_iff M_phys (Finset.range pat.tCard) (pat.toH'.graph.verts \ H.graph.verts)
            hV_split hTC_disj hC_in_W hT_in_prev).mpr fun u v hlt hadj x hx hx1 hx2 hxD => by
          wr_set k := (hedge_idx u v hlt hadj).choose
          have hk := (hedge_idx u v hlt hadj).choose_spec
          have hu : u < nVerts := Finset.mem_range.mp (pat.toH'.graph.adj_verts u v hadj).1
          have hv : v < nVerts := Finset.mem_range.mp (pat.toH'.graph.adj_verts u v hadj).2
          have hx' : x ∈ (walkOf k).support := by
            rw [hM_sup u v hlt hadj] at hx; exact hx
          have hx1' : x ≠ fV ⟨(edges[k.1]'k.2).1, by have := hall_lt _ (List.getElem_mem k.2); wr_omega⟩ := by
            have hEq : fV ⟨(edges[k.1]'k.2).1, by have := hall_lt _ (List.getElem_mem k.2); wr_omega⟩ = M_phys.phi u := by
              rw [hM_phi]; change _ = if h : u < nVerts then fV ⟨u, h⟩ else 0
              rw [dite_eq_left_of_eq_true (eq_true hu)]; congr 1; exact Fin.ext (congrArg Prod.fst hk)
            exact hEq.symm ▸ hx1
          have hx2' : x ≠ fV ⟨(edges[k.1]'k.2).2, by have := hall_lt _ (List.getElem_mem k.2); wr_omega⟩ := by
            have hEq : fV ⟨(edges[k.1]'k.2).2, by have := hall_lt _ (List.getElem_mem k.2); wr_omega⟩ = M_phys.phi v := by
              rw [hM_phi]; change _ = if h : v < nVerts then fV ⟨v, h⟩ else 0
              rw [dite_eq_left_of_eq_true (eq_true hv)]; congr 1; exact Fin.ext (congrArg Prod.snd hk)
            exact hEq.symm ▸ hx2
          exact (hwalkOf k).2.2.2 x hx' hx1' hx2' hxD
        new_in_lr := fun x hx => by
          rw [hC_eq] at hx; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
          have hc' : c < pat.s := Finset.mem_range.mp hc
          obtain ⟨k, hk, hmem⟩ := hnew_cell c hc'
          rw [hM_phi]; change ∃ i j, _ ∧ _ ∧ (if h : pat.tCard + c < nVerts then fV ⟨pat.tCard + c, h⟩ else 0) ∈ W_ws.cell i j
          rw [dite_eq_left_of_eq_true (eq_true (by wr_omega))]
          exact ⟨⟨(lrCells[k]'hk).1, (hlr_cell k hk).1⟩, ⟨(lrCells[k]'hk).2.1, (hlr_cell k hk).2.1⟩,
            (hlr_cell k hk).2.2.2.1, (hlr_cell k hk).2.2.2.2, hmem⟩
        noose_uniq := fun i j hfr v₁ hv₁ v₂ hv₂ hm₁ hm₂ => by
          have hv1_lt : v₁ < nVerts := Finset.mem_range.mp hv₁
          have hv2_lt : v₂ < nVerts := Finset.mem_range.mp hv₂
          have hm₁' : fV ⟨v₁, hv1_lt⟩ ∈ W_ws.cell i j := by
            rw [hM_phi] at hm₁; change (if h : v₁ < nVerts then fV ⟨v₁, h⟩ else 0) ∈ W_ws.cell i j at hm₁
            rwa [dite_eq_left_of_eq_true (eq_true hv1_lt)] at hm₁
          have hm₂' : fV ⟨v₂, hv2_lt⟩ ∈ W_ws.cell i j := by
            rw [hM_phi] at hm₂; change (if h : v₂ < nVerts then fV ⟨v₂, h⟩ else 0) ∈ W_ws.cell i j at hm₂
            rwa [dite_eq_left_of_eq_true (eq_true hv2_lt)] at hm₂
          have hv1_ge : pat.tCard ≤ v₁ := by
            by_contra hlt; exact hprev_disj_frame i j hfr _ (hold_spec v₁ (by wr_omega)).1 hm₁'
          have hv2_ge : pat.tCard ≤ v₂ := by
            by_contra hlt; exact hprev_disj_frame i j hfr _ (hold_spec v₂ (by wr_omega)).1 hm₂'
          obtain ⟨k₁, hk₁, hc₁⟩ := hnew_cell (v₁ - pat.tCard) (by wr_omega)
          obtain ⟨k₂, hk₂, hc₂⟩ := hnew_cell (v₂ - pat.tCard) (by wr_omega)
          have heq1 : (⟨pat.tCard + (v₁ - pat.tCard), by wr_omega⟩ : Fin nVerts) = ⟨v₁, hv1_lt⟩ := Fin.ext (by dsimp; wr_omega)
          have heq2 : (⟨pat.tCard + (v₂ - pat.tCard), by wr_omega⟩ : Fin nVerts) = ⟨v₂, hv2_lt⟩ := Fin.ext (by dsimp; wr_omega)
          rw [heq1] at hc₁; rw [heq2] at hc₂
          have hp1 : (⟨(lrCells[k₁]'hk₁).1, (hlr_cell k₁ hk₁).1⟩, ⟨(lrCells[k₁]'hk₁).2.1, (hlr_cell k₁ hk₁).2.1⟩) = (i, j) := by
            by_contra hne; exact Finset.disjoint_left.mp (W_ws.cell_disj _ _ _ _ hne) hc₁ hm₁'
          have hp2 : (⟨(lrCells[k₂]'hk₂).1, (hlr_cell k₂ hk₂).1⟩, ⟨(lrCells[k₂]'hk₂).2.1, (hlr_cell k₂ hk₂).2.1⟩) = (i, j) := by
            by_contra hne; exact Finset.disjoint_left.mp (W_ws.cell_disj _ _ _ _ hne) hc₂ hm₂'
          have hk12 : k₁ = k₂ := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := (hlr_ord k₁ k₂ hk₁ hk₂).mp hlt
              rw [hp1, hp2] at this
              exact lt_irrefl _ ((Workspace.frameLt_iff_frameKey_lt hfr hfr).mp this)
            · have := (hlr_ord k₂ k₁ hk₂ hk₁).mp hgt
              rw [hp1, hp2] at this
              exact lt_irrefl _ ((Workspace.frameLt_iff_frameKey_lt hfr hfr).mp this)
          subst hk12
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := hnew_ord (v₁ - pat.tCard) (v₂ - pat.tCard) (by wr_omega) (by wr_omega) (by wr_omega)
              k₁ k₁ hk₁ hk₁ (heq1.symm ▸ hc₁) (heq2.symm ▸ hc₂); wr_omega
          · have := hnew_ord (v₂ - pat.tCard) (v₁ - pat.tCard) (by wr_omega) (by wr_omega) (by wr_omega)
              k₁ k₁ hk₁ hk₁ (heq2.symm ▸ hc₂) (heq1.symm ▸ hc₁); wr_omega
        out_sub := fun u hu x hx => by
          have huT : u < pat.tCard := Finset.mem_range.mp (hH_inter ▸ (Finset.mem_sdiff.mp hu).1)
          simp only [outFn, huT, ↓reduceIte, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hx
          obtain ⟨_, j, hj, rfl⟩ := hx
          rw [hM_phi]; change ap j ∈ I.A ∧ I.G.graph.adj.Adj (ap j) (if h : u < nVerts then fV ⟨u, h⟩ else 0)
          rw [dite_eq_left_of_eq_true (eq_true (by wr_omega))]
          exact ⟨hap_mem j, (hold_spec u huT).2 j.1 hj j.2⟩ }, rfl, rfl, hM_phi, rfl⟩
    refine ⟨P, ?_⟩
    -- Prove `I.camera W_ws ℓ η P = patToSnap I ap hap_mem pat hv_copy`!
    have htL_eq : P.tList = List.range pat.tCard := by
      have hT : P.T_set = Finset.range pat.tCard := by unfold FlpszInstance.PartialSolution.T_set; rw [hP_H, hP_H']; exact hH_inter
      unfold FlpszInstance.PartialSolution.tList
      rw [hT]
      exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
        (Finset.pairwise_sort _ _)
        (List.pairwise_lt_range.imp fun h => le_of_lt h)
        ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) List.nodup_range).mpr fun x => by
          rw [Finset.mem_sort, Finset.mem_range, List.mem_range])
    have hcL_eq : P.cList = (List.range pat.s).map (pat.tCard + ·) := by
      have hC_len : P.cList.length = pat.s := by
        rw [P.cList_length]; unfold FlpszInstance.PartialSolution.C_set; rw [hP_H, hP_H']
        rw [hC_eq, Finset.card_image_of_injective _ (fun _ _ h => by wr_omega), Finset.card_range]
      -- Both lists have length `pat.s`, contain the same elements `tCard + c`, and are strictly sorted by `P.cKey`!
      have hkey_mono : ∀ c₁ c₂ (hc₁ : c₁ < pat.s) (hc₂ : c₂ < pat.s), c₁ < c₂ →
          P.cKey (pat.tCard + c₁) < P.cKey (pat.tCard + c₂) := by
        intro c₁ c₂ hc₁ hc₂ hlt
        obtain ⟨k₁, hk₁, hm₁⟩ := hnew_cell c₁ hc₁
        obtain ⟨k₂, hk₂, hm₂⟩ := hnew_cell c₂ hc₂
        have hklt : k₁ < k₂ := hnew_ord c₁ c₂ hc₁ hc₂ hlt k₁ k₂ hk₁ hk₂ hm₁ hm₂
        have hmem1 : pat.tCard + c₁ ∈ P.C_set := by
          unfold FlpszInstance.PartialSolution.C_set; rw [hP_H, hP_H']
          rw [hC_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hc₁)
        have hmem2 : pat.tCard + c₂ ∈ P.C_set := by
          unfold FlpszInstance.PartialSolution.C_set; rw [hP_H, hP_H']
          rw [hC_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hc₂)
        have hopt1 := P.cellOfOpt_eq_of_mem_cell hmem1 (p := (⟨(lrCells[k₁]'hk₁).1, (hlr_cell k₁ hk₁).1⟩, ⟨(lrCells[k₁]'hk₁).2.1, (hlr_cell k₁ hk₁).2.1⟩))
          (by rw [hP_phi]; change (if h : pat.tCard + c₁ < nVerts then fV ⟨pat.tCard + c₁, h⟩ else 0) ∈ _; rw [dite_eq_left_of_eq_true (eq_true (by wr_omega))]; exact hm₁)
        have hopt2 := P.cellOfOpt_eq_of_mem_cell hmem2 (p := (⟨(lrCells[k₂]'hk₂).1, (hlr_cell k₂ hk₂).1⟩, ⟨(lrCells[k₂]'hk₂).2.1, (hlr_cell k₂ hk₂).2.1⟩))
          (by rw [hP_phi]; change (if h : pat.tCard + c₂ < nVerts then fV ⟨pat.tCard + c₂, h⟩ else 0) ∈ _; rw [dite_eq_left_of_eq_true (eq_true (by wr_omega))]; exact hm₂)
        unfold FlpszInstance.PartialSolution.cKey
        rw [hopt1, hopt2]
        exact (Workspace.frameLt_iff_frameKey_lt (hlr_cell k₁ hk₁).2.2.2.1 (hlr_cell k₂ hk₂).2.2.2.1).mp
          ((hlr_ord k₁ k₂ hk₁ hk₂).mp hklt)
      -- Therefore `P.cList.map P.cKey = ((List.range pat.s).map (pat.tCard + ·)).map P.cKey`!
      have hmap_eq : P.cList.map P.cKey = ((List.range pat.s).map (pat.tCard + ·)).map P.cKey := by
        refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) ?_ ?_ ?_
        · rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          simp only [List.length_map] at hi hj
          simp only [List.getElem_map]
          exact le_of_lt (P.cList_strict_order hi hj hij)
        · rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          simp only [List.length_map, List.length_range] at hi hj
          simp only [List.getElem_map, List.getElem_range]
          exact le_of_lt (hkey_mono i j hi hj hij)
        · refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun k => ?_
          · exact P.cList_nodup.map_on fun u hu v hv h => P.cKey_inj_on_C (P.mem_cList.mp hu) (P.mem_cList.mp hv) h
          · refine ((List.nodup_range.map (fun _ _ h => by wr_omega)).map_on fun u hu v hv h => ?_)
            have huC : u ∈ P.C_set := by
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu; rw [List.mem_range] at hc
              unfold FlpszInstance.PartialSolution.C_set; rw [hP_H, hP_H']
              rw [hC_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hc)
            have hvC : v ∈ P.C_set := by
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv; rw [List.mem_range] at hc
              unfold FlpszInstance.PartialSolution.C_set; rw [hP_H, hP_H']
              rw [hC_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hc)
            exact P.cKey_inj_on_C huC hvC h
          · simp only [List.mem_map, P.mem_cList, List.mem_range]
            constructor
            · rintro ⟨x, hx, rfl⟩
              rw [show P.C_set = pat.toH'.graph.verts \ H.graph.verts by unfold FlpszInstance.PartialSolution.C_set; rw [hP_H, hP_H'], hC_eq] at hx
              obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
              exact ⟨pat.tCard + c, ⟨c, Finset.mem_range.mp hc, rfl⟩, rfl⟩
            · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
              refine ⟨pat.tCard + c, ?_, rfl⟩
              unfold FlpszInstance.PartialSolution.C_set; rw [hP_H, hP_H']
              rw [hC_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hc)
      apply List.ext_getElem (by simp [hC_len])
      intro i h1 h2
      have hkEq : P.cKey (P.cList[i]'h1) = P.cKey (((List.range pat.s).map (pat.tCard + ·))[i]'h2) := by
        have hget := congrArg (fun l => l.getD i 0) hmap_eq
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h1),
            List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h2),
            List.getElem_map, List.getElem_map] at hget
        exact hget
      have hm1 : P.cList[i]'h1 ∈ P.C_set := P.mem_cList.mp (List.getElem_mem h1)
      have hm2 : ((List.range pat.s).map (pat.tCard + ·))[i]'h2 ∈ P.C_set := by
        simp only [List.getElem_map, List.getElem_range]
        unfold FlpszInstance.PartialSolution.C_set; rw [hP_H, hP_H']
        rw [hC_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by simpa using h2))
      exact P.cKey_inj_on_C hm1 hm2 hkEq
    -- Match all fields of `I.camera W_ws ℓ η P` and `patToSnap I ap hap_mem pat hv_copy`!
    have hP_roots : P.H'.roots = ∅ := by rw [hP_H']; rfl
    have hT_eq : (I.camera W_ws ℓ η P).T = (patToSnap I ap hap_mem pat hv).T := by
      ext i; simp only [FlpszInstance.camera, patToSnap, htL_eq, List.length_range]
    have hT'_eq : (I.camera W_ws ℓ η P).T' = (patToSnap I ap hap_mem pat hv).T' := by
      ext i; simp [FlpszInstance.camera, patToSnap, hP_roots]
    have hrho_eq : (I.camera W_ws ℓ η P).rho = (patToSnap I ap hap_mem pat hv).rho := by
      funext i; simp [FlpszInstance.camera, patToSnap, hP_roots]
    have hedges_eq : (I.camera W_ws ℓ η P).edges = (patToSnap I ap hap_mem pat hv).edges := by
      ext e
      simp only [FlpszInstance.camera, patToSnap, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset, List.mem_map, List.mem_attach, Subtype.exists, htL_eq, List.length_range, List.getElem_range]
      constructor
      · rintro ⟨⟨i, j⟩, ⟨hlt, hi, hj, hadj⟩, rfl⟩
        rw [hP_H'] at hadj
        rw [hall_adj] at hadj
        have hi' : i.1 < pat.tCard := hi
        have hj' : j.1 < pat.tCard := hj
        have he : (i.1, j.1) ∈ pat.edges := by
          rcases hadj with h1 | h2
          · change (i.1, j.1) ∈ pat.allEdges at h1
            simp only [FolioApexSnapPattern.allEdges, List.mem_append, List.mem_filterMap, List.mem_range] at h1
            rcases h1 with (he | ⟨c, _, hEq⟩) | ⟨c, _, hEq⟩
            · exact he
            · cases hfc : pat.f.getD c (Sum.inl 0) with
              | inl u' => simp only [hfc] at hEq; injection hEq with hEq'; have := congrArg Prod.snd hEq'; wr_omega
              | inr _ => simp only [hfc] at hEq; cases hEq
            · cases hfc : pat.f.getD c (Sum.inl 0) with
              | inl _ => simp only [hfc] at hEq; cases hEq
              | inr c' =>
                simp only [hfc] at hEq; split_ifs at hEq
                injection hEq with hEq'; have := congrArg Prod.snd hEq'; wr_omega
          · have h2' := hall_lt (j.1, i.1) h2; dsimp at hlt; wr_omega
        exact ⟨(i.1, j.1), he, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        have hlt := hed_lt p hp
        refine ⟨(⟨p.1, by wr_omega⟩, ⟨p.2, by wr_omega⟩), ⟨by dsimp; exact hlt.1, by dsimp; wr_omega, by dsimp; exact hlt.2, ?_⟩, rfl⟩
        rw [hP_H']
        rw [hall_adj]; exact Or.inl (List.mem_append_left _ (List.mem_append_left _ hp))
    have hout_eq : (I.camera W_ws ℓ η P).out = (patToSnap I ap hap_mem pat hv).out := by
      funext i
      simp only [FlpszInstance.camera, patToSnap, htL_eq, List.length_range, List.getElem_range, hP_roots, hP_out,
        Finset.notMem_empty, ↓reduceIte]
      split_ifs with hi
      · ext x
        simp only [outFn, hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨_, h⟩ => h, fun ⟨j, hj, hEq⟩ => ⟨⟨j, hEq⟩, j, hj, hEq⟩⟩
      · rfl
    have hs_eq : (I.camera W_ws ℓ η P).s = (patToSnap I ap hap_mem pat hv).s :=
      Fin.ext (by simp [FlpszInstance.camera, patToSnap, hcL_eq])
    have hf_val_eq : ∀ (c : ℕ) (hc1 : c < (I.camera W_ws ℓ η P).s.1) (hc2 : c < (patToSnap I ap hap_mem pat hv).s.1),
        snapFVal (I.camera W_ws ℓ η P) c hc1 = snapFVal (patToSnap I ap hap_mem pat hv) c hc2 := by
      intro c hc1 hc2
      have hc2' : c < pat.s := hc2
      have hcL : c < P.cList.length := hc1
      have hu_eq : P.cList[c]'hcL = pat.tCard + c := by simp [hcL_eq]
      have hok := hf_ok c hc2'
      cases hfc : pat.f.getD c (Sum.inl 0) with
      | inl u =>
        rw [hfc] at hok; dsimp at hok
        have hu_t : u < P.tList.length := by simp [htL_eq, hok]
        have ht_u : P.tList[u]'hu_t = u := by simp [htL_eq]
        have hadj : P.H'.graph.adj.Adj (P.cList[c]'hcL) (P.tList[u]'hu_t) := by
          rw [hu_eq, ht_u]
          rw [hP_H']
          rw [hall_adj]; right
          change (u, pat.tCard + c) ∈ pat.allEdges
          simp only [FolioApexSnapPattern.allEdges, List.mem_append, List.mem_filterMap, List.mem_range]
          exact Or.inl (Or.inr ⟨c, hc2', by rw [hfc]⟩)
        have hcam_f : (I.camera W_ws ℓ η P).f ⟨c, hc1⟩ = Sum.inl ⟨u, lt_of_lt_of_le hu_t P.tList_length_le⟩ :=
          camera_f_eq_inl_of_adj P ⟨c, hcL⟩ ⟨u, hu_t⟩ hadj
        rw [patToSnap_fVal_inl hap_mem hv hc2 hfc]
        unfold snapFVal; rw [hcam_f]
      | inr c' =>
        rw [hfc] at hok; dsimp at hok
        have hc'L : c' < P.cList.length := by simp [hcL_eq, hok.1]
        have hc'_eq : P.cList[c']'hc'L = pat.tCard + c' := by simp [hcL_eq]
        have hadj : P.H'.graph.adj.Adj (P.cList[c]'hcL) (P.cList[c']'hc'L) := by
          rw [hu_eq, hc'_eq]
          rw [hP_H']
          rw [hall_adj]
          rcases lt_or_gt_of_ne (Ne.symm hok.2.1) with hlt | hgt
          · left; change (pat.tCard + c, pat.tCard + c') ∈ pat.allEdges
            simp only [FolioApexSnapPattern.allEdges, List.mem_append, List.mem_filterMap, List.mem_range]
            exact Or.inr ⟨c, hc2', by rw [hfc]; dsimp only; rw [ite_eq_left_iff.mpr fun h => absurd hlt h]⟩
          · right; change (pat.tCard + c', pat.tCard + c) ∈ pat.allEdges
            simp only [FolioApexSnapPattern.allEdges, List.mem_append, List.mem_filterMap, List.mem_range]
            exact Or.inr ⟨c', hok.1, by rw [hok.2.2]; dsimp only; rw [ite_eq_left_iff.mpr fun h => absurd hgt h]⟩
        have hcam_f : (I.camera W_ws ℓ η P).f ⟨c, hc1⟩ = Sum.inr ⟨c', hc'L⟩ :=
          camera_f_eq_inr_of_adj P ⟨c, hcL⟩ ⟨c', hc'L⟩ hadj
        rw [patToSnap_fVal_inr hap_mem hv hc2 hfc]
        unfold snapFVal; rw [hcam_f]
    exact snap_eq_of_fields _ _ hT_eq hT'_eq hrho_eq hedges_eq hout_eq hs_eq hf_val_eq
  · -- Backward direction (`I.IsRealizable W_ws ℓ η σ → snapRealizableForm.Sat C env`)!
    rintro ⟨P, hcam⟩
    have hT_len : P.tList.length = pat.tCard := by
      have h1 := congrArg (fun σ => σ.T.card) hcam
      have hcardL : (I.camera W_ws ℓ η P).T.card = P.tList.length := by
        simp only [FlpszInstance.camera]
        have hsub : Finset.univ.filter (fun i : Fin I.snapBound => i.1 < P.tList.length) =
            (Finset.range P.tList.length).attach.image fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) P.tList_length_le⟩ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hi => ⟨i.1, hi, rfl⟩, fun ⟨_, h, heq⟩ => heq ▸ h⟩
        rw [hsub, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
      have hcardR : (patToSnap I ap hap_mem pat hv).T.card = pat.tCard := by
        simp only [patToSnap]
        have hsub : Finset.univ.filter (fun i : Fin I.snapBound => i.1 < pat.tCard) =
            (Finset.range pat.tCard).attach.image fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) htM⟩ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hi => ⟨i.1, hi, rfl⟩, fun ⟨_, h, heq⟩ => heq ▸ h⟩
        rw [hsub, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
      wr_omega
    have hC_len : P.cList.length = pat.s := by
      have := congrArg (fun σ => σ.s.1) hcam
      simpa [FlpszInstance.camera, patToSnap] using this
    -- Map `i : Fin nVerts` to the corresponding vertex `vOf i ∈ P.H'.graph.verts`, then `fV i := P.M_phys.phi (vOf i)`!
    let vOf : Fin nVerts → ℕ := fun i =>
      if h : i.1 < pat.tCard then P.tList[i.1]'(by wr_omega)
      else P.cList[i.1 - pat.tCard]'(by wr_omega)
    have hvOf_mem : ∀ i : Fin nVerts, vOf i ∈ P.H'.graph.verts := fun i => by
      dsimp only [vOf]; split_ifs with h
      · exact (Finset.mem_inter.mp (P.mem_tList.mp (List.getElem_mem _))).1
      · exact (Finset.mem_sdiff.mp (P.mem_cList.mp (List.getElem_mem _))).1
    have hvOf_inj : Function.Injective vOf := by
      intro i j hij
      dsimp only [vOf] at hij
      split_ifs at hij with hi hj
      · exact Fin.ext ((List.Nodup.getElem_inj_iff P.tList_nodup).mp hij)
      · have h1 := P.mem_tList.mp (List.getElem_mem (by wr_omega : i.1 < P.tList.length))
        have h2 := P.mem_cList.mp (List.getElem_mem (by wr_omega : j.1 - pat.tCard < P.cList.length))
        exact absurd (Finset.mem_inter.mp (hij ▸ h1)).2 (Finset.mem_sdiff.mp h2).2
      · have h1 := P.mem_cList.mp (List.getElem_mem (by wr_omega : i.1 - pat.tCard < P.cList.length))
        have h2 := P.mem_tList.mp (List.getElem_mem (by wr_omega : j.1 < P.tList.length))
        exact absurd (Finset.mem_inter.mp (hij.symm ▸ h2)).2 (Finset.mem_sdiff.mp h1).2
      · have := (List.Nodup.getElem_inj_iff P.cList_nodup).mp hij
        exact Fin.ext (by wr_omega)
    let fV : Fin nVerts → ℕ := fun i => P.M_phys.phi (vOf i)
    have hfV_inj : Function.Injective fV := fun i j h => hvOf_inj (P.M_phys.phi_inj _ (hvOf_mem i) _ (hvOf_mem j) h)
    have hfV_ext : ∀ i : Fin nVerts, fV i ∈ I.diskExtVerts W_ws ℓ := fun i =>
      (Finset.mem_inter.mp (P.M_phys.phi_maps (vOf i) (hvOf_mem i))).2
    have hfV_lt : ∀ i : Fin nVerts, fV i < C.n := fun i => Finset.mem_range.mp (hDiskExt_sub_C (hfV_ext i))
    -- Helper transporting `σ.f` values cleanly across `hcam` without dependent-type casts!
    have hf_val : ∀ (c : ℕ) (hc1 : c < (I.camera W_ws ℓ η P).s.1) (hc2 : c < (patToSnap I ap hap_mem pat hv).s.1),
        snapFVal (I.camera W_ws ℓ η P) c hc1 = snapFVal (patToSnap I ap hap_mem pat hv) c hc2 :=
      snapFVal_eq_of_eq hcam
    -- Every edge `e = edges[k]` maps to an adjacency `P.H'.graph.adj.Adj (vOf e.1) (vOf e.2)`!
    have hedges_adj : ∀ k : Fin nEdges,
        let e := edges[k.1]'k.2
        P.H'.graph.adj.Adj (vOf ⟨e.1, by have := hall_lt e (List.getElem_mem k.2); wr_omega⟩)
          (vOf ⟨e.2, by have := hall_lt e (List.getElem_mem k.2); wr_omega⟩) := by
      intro k
      wr_set e := edges[k.1]'k.2 with he_def
      have he_mem : e ∈ pat.allEdges := List.getElem_mem k.2
      have he_lt := hall_lt e he_mem
      change P.H'.graph.adj.Adj (vOf ⟨e.1, by wr_omega⟩) (vOf ⟨e.2, by wr_omega⟩)
      simp only [FolioApexSnapPattern.allEdges, List.mem_append, List.mem_filterMap, List.mem_range] at he_mem
      rcases he_mem with (h1 | ⟨c, hc, h2⟩) | ⟨c, hc, h2⟩
      · have hlt := hed_lt e h1
        have hmem_snap : s(⟨e.1, by wr_omega⟩, ⟨e.2, by wr_omega⟩) ∈ (I.camera W_ws ℓ η P).edges := by
          rw [hcam]; simp only [patToSnap, List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
          exact ⟨e, h1, rfl⟩
        simp only [FlpszInstance.camera, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem_snap
        obtain ⟨⟨i, j⟩, ⟨_, hi, hj, hadj⟩, hsym⟩ := hmem_snap
        rw [Sym2.eq_iff] at hsym
        simp only [vOf, show e.1 < pat.tCard by wr_omega, hlt.2, ↓reduceDIte]
        rcases hsym with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · have hi' : i.1 = e.1 := congrArg Fin.val h1'
          have hj' : j.1 = e.2 := congrArg Fin.val h2'
          simpa [hi', hj'] using hadj
        · have hi' : i.1 = e.2 := congrArg Fin.val h1'
          have hj' : j.1 = e.1 := congrArg Fin.val h2'
          simpa [hi', hj'] using hadj.symm
      · cases hfc : pat.f.getD c (Sum.inl 0) with
        | inl u =>
          simp only [hfc] at h2; injection h2 with h2'
          have hu_lt : u < pat.tCard := by have := hf_ok c hc; rw [hfc] at this; exact this
          have hcL : c < (I.camera W_ws ℓ η P).s.1 := by change c < P.cList.length; wr_omega
          have hfv : snapFVal (I.camera W_ws ℓ η P) c hcL = Sum.inl u :=
            (hf_val c hcL hc).trans (patToSnap_fVal_inl hap_mem hv hc hfc)
          unfold snapFVal at hfv
          have hsp := camera_f_spec P c hcL
          cases hcf' : (I.camera W_ws ℓ η P).f ⟨c, hcL⟩ with
          | inl i =>
            rw [hcf'] at hfv hsp
            injection hfv with hi_eq
            obtain ⟨hi_t, hadj⟩ := hsp
            have he1 : e.1 = u := (congrArg Prod.fst h2').symm
            have he2 : e.2 = pat.tCard + c := (congrArg Prod.snd h2').symm
            dsimp only [vOf]
            rw [dite_eq_left_of_eq_true (eq_true (by wr_omega)), dite_eq_right_of_eq_false (eq_false (by wr_omega))]
            convert hadj.symm using 2
            · wr_omega
            · congr 1; wr_omega
          | inr j => rw [hcf'] at hfv; cases hfv
        | inr _ => simp only [hfc] at h2; cases h2
      · cases hfc : pat.f.getD c (Sum.inl 0) with
        | inl _ => simp only [hfc] at h2; cases h2
        | inr c' =>
          simp only [hfc] at h2; split_ifs at h2 with hcc'
          injection h2 with he_eq
          have hc'_lt : c' < pat.s := by have := hf_ok c hc; rw [hfc] at this; exact this.1
          have hcL : c < (I.camera W_ws ℓ η P).s.1 := by change c < P.cList.length; wr_omega
          have hfv : snapFVal (I.camera W_ws ℓ η P) c hcL = Sum.inr c' :=
            (hf_val c hcL hc).trans (patToSnap_fVal_inr hap_mem hv hc hfc)
          unfold snapFVal at hfv
          have hsp := camera_f_spec P c hcL
          cases hcf' : (I.camera W_ws ℓ η P).f ⟨c, hcL⟩ with
          | inl i => rw [hcf'] at hfv; cases hfv
          | inr j =>
            rw [hcf'] at hfv hsp
            injection hfv with hj_eq
            have he1 : e.1 = pat.tCard + c := (congrArg Prod.fst he_eq).symm
            have he2 : e.2 = pat.tCard + c' := (congrArg Prod.snd he_eq).symm
            dsimp only [vOf]
            rw [dite_eq_right_of_eq_false (eq_false (by wr_omega)), dite_eq_right_of_eq_false (eq_false (by wr_omega))]
            convert hsp using 2
            · congr 1; wr_omega
            · congr 1; wr_omega
    have hvarphi_congr : ∀ {u₁ v₁ u₂ v₂ : ℕ} (h1 : u₁ < v₁) (ha1 : P.H'.graph.adj.Adj u₁ v₁)
        (h2 : u₂ < v₂) (ha2 : P.H'.graph.adj.Adj u₂ v₂),
        u₁ = u₂ → v₁ = v₂ → (P.M_phys.varphi u₁ v₁ h1 ha1).support = (P.M_phys.varphi u₂ v₂ h2 ha2).support := by
      rintro _ _ _ _ _ _ _ _ rfl rfl; rfl
    -- Build the `C`-walks `walkC k` from `P.M_phys.varphi` for each edge `k : Fin nEdges`!
    have hwalkC_ex : ∀ k : Fin nEdges,
        let e := edges[k.1]'k.2
        ∃ wC : C.adj.Walk (fV ⟨e.1, by have := hall_lt e (List.getElem_mem k.2); wr_omega⟩)
            (fV ⟨e.2, by have := hall_lt e (List.getElem_mem k.2); wr_omega⟩),
          wC.IsPath ∧
          (∀ x ∈ wC.support, x ∈ I.diskExtVerts W_ws ℓ) ∧
          (∀ x ∈ wC.support.tail.dropLast, ∀ i : Fin nVerts, fV i ≠ x) ∧
          (∀ u v (hlt : u < v) (ha : P.H'.graph.adj.Adj u v),
            ((u = vOf ⟨e.1, by have := hall_lt e (List.getElem_mem k.2); wr_omega⟩ ∧
              v = vOf ⟨e.2, by have := hall_lt e (List.getElem_mem k.2); wr_omega⟩) ∨
             (u = vOf ⟨e.2, by have := hall_lt e (List.getElem_mem k.2); wr_omega⟩ ∧
              v = vOf ⟨e.1, by have := hall_lt e (List.getElem_mem k.2); wr_omega⟩)) →
            ∀ x, x ∈ wC.support ↔ x ∈ (P.M_phys.varphi u v hlt ha).support) := by
      intro k
      wr_set e := edges[k.1]'k.2 with he_def
      have he_lt := hall_lt e (List.getElem_mem k.2)
      let i1 : Fin nVerts := ⟨e.1, by wr_omega⟩
      let i2 : Fin nVerts := ⟨e.2, by wr_omega⟩
      have hadj : P.H'.graph.adj.Adj (vOf i1) (vOf i2) := hedges_adj k
      have hne_v : vOf i1 ≠ vOf i2 := P.H'.graph.adj.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne_v with hlt | hgt
      · obtain ⟨hsup, wC, hwC⟩ := hwalk_from_star (P.M_phys.varphi (vOf i1) (vOf i2) hlt hadj) (hfV_ext i1)
        refine ⟨wC, by rw [SimpleGraph.Walk.isPath_def, hwC]; exact (P.M_phys.varphi_isPath _ _ hlt hadj).support_nodup,
          fun x hx => hsup x (hwC ▸ hx), fun x hx i hi => ?_, fun u v huv ha hpair x => ?_⟩
        · have hx' : x ∈ (P.M_phys.varphi (vOf i1) (vOf i2) hlt hadj).support.tail.dropLast := by
            rw [hwC] at hx; exact hx
          exact P.M_phys.intern_avoid_branch _ _ hlt hadj (vOf i) (hvOf_mem i) (by change P.M_phys.phi (vOf i) = x at hi; rw [hi]; exact hx')
        · rcases hpair with ⟨hu, hv'⟩ | ⟨hu, hv'⟩
          · exact (congrArg (x ∈ ·) (hwC.trans (hvarphi_congr hlt hadj huv ha hu.symm hv'.symm))).to_iff
          · have hu' : u = vOf i2 := hu; have hv'' : v = vOf i1 := hv'; wr_omega
      · obtain ⟨hsup, wC, hwC⟩ := hwalk_from_star (P.M_phys.varphi (vOf i2) (vOf i1) hgt hadj.symm) (hfV_ext i2)
        refine ⟨wC.reverse, by
            rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_reverse, List.nodup_reverse, hwC]
            exact (P.M_phys.varphi_isPath _ _ hgt hadj.symm).support_nodup,
          fun x hx => hsup x (hwC ▸ by simpa [SimpleGraph.Walk.support_reverse] using hx),
          fun x hx i hi => ?_, fun u v huv ha hpair x => ?_⟩
        · have hx_ne := walk_mem_tail_dropLast_ne wC.reverse (by
            rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_reverse, List.nodup_reverse, hwC]
            exact (P.M_phys.varphi_isPath _ _ hgt hadj.symm).support_nodup) hx
          have hx_sup : x ∈ (P.M_phys.varphi (vOf i2) (vOf i1) hgt hadj.symm).support := by
            have h1 : x ∈ wC.support := by
              have := List.mem_of_mem_tail (List.dropLast_subset _ hx)
              simpa [SimpleGraph.Walk.support_reverse] using this
            exact hwC ▸ h1
          have hx_eq : P.M_phys.phi (vOf i) = x := hi
          exact P.M_phys.intern_avoid_branch _ _ hgt hadj.symm (vOf i) (hvOf_mem i)
            (mem_intern_of_mem_support _ (P.M_phys.varphi_isPath _ _ hgt hadj.symm)
              (hx_eq.symm ▸ hx_sup) (by rw [hx_eq]; exact hx_ne.2) (by rw [hx_eq]; exact hx_ne.1))
        · rcases hpair with ⟨hu, hv'⟩ | ⟨hu, hv'⟩
          · have hu' : u = vOf i1 := hu; have hv'' : v = vOf i2 := hv'; wr_omega
          · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
            exact (congrArg (x ∈ ·) (hwC.trans (hvarphi_congr hgt hadj.symm huv ha hu.symm hv'.symm))).to_iff
    choose walkC hwalkC using hwalkC_ex
    let fVS : Fin nEdges → Finset ℕ := fun k => (walkC k).support.toFinset
    let fES : Fin nEdges → Finset (Sym2 ℕ) := fun k => (walkC k).edges.toFinset
    have hfVS_sub : ∀ k : Fin nEdges, fVS k ⊆ Finset.range C.n := fun k x hx =>
      hDiskExt_sub_C ((hwalkC k).2.1 x (List.mem_toFinset.mp hx))
    have hfES_sub : ∀ k : Fin nEdges, fES k ⊆ C.edges := fun k e he => by
      have hmem := List.mem_toFinset.mp he
      have hsub : ∀ {s t : ℕ} (p : C.adj.Walk s t), ∀ e' ∈ p.edges, e' ∈ C.edges := by
        intro s t p
        induction p with
        | nil => intro _ h; simp at h
        | cons hxy _ ih =>
          intro e' he'; rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he'
          rcases he' with rfl | hr; exact hxy.2; exact ih e' hr
      exact hsub (walkC k) e hmem
    have hH'roots : P.H'.roots = ∅ := by
      ext r; simp only [Finset.notMem_empty, iff_false]; intro hr
      have hphi := (P.M_phys.phi_roots r hr).1
      exact Finset.disjoint_left.mp hroots_disj (Finset.mem_inter.mp hphi).1 (Finset.mem_inter.mp hphi).2
    have hT_prev : ∀ u ∈ P.T_set, P.M_phys.phi u ∈ I.diskExtVerts W_ws (ℓ - 1) := fun u hu => by
      have huV : u ∈ P.H'.graph.verts := (Finset.mem_inter.mp hu).1
      have hreal : P.M_phys.phi u ∈ (I.repWitness (I.liftStarTopoMinor W_ws ℓ P.M_phys)).realization.verts :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ huV)
      have hnotC : P.M_phys.phi u ∉ (P.H'.graph.verts \ P.H.graph.verts).image P.M_phys.phi := by
        intro hm; obtain ⟨c, hc, hEq⟩ := Finset.mem_image.mp hm
        have := P.M_phys.phi_inj c (Finset.mem_sdiff.mp hc).1 u huV hEq
        exact (Finset.mem_sdiff.mp hc).2 (this ▸ (Finset.mem_inter.mp hu).2)
      exact (P.rep_in_prev _ hreal hnotC).2
    have hV_split : P.H'.graph.verts = P.T_set ∪ P.C_set := by
      ext x; simp only [FlpszInstance.PartialSolution.T_set, FlpszInstance.PartialSolution.C_set,
        Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun h => by by_cases hH : x ∈ P.H.graph.verts; exact Or.inl ⟨h, hH⟩; exact Or.inr ⟨h, hH⟩,
        fun h => h.elim And.left And.left⟩
    have hC_in_W : ∀ c ∈ P.C_set, P.M_phys.phi c ∈ W_ws.verts := fun c hc => by
      obtain ⟨i, j, _, _, hmem⟩ := P.new_in_lr c hc; exact W_ws.cell_sub_verts i j hmem
    have hint_pub := (hrep_iff P.M_phys P.T_set P.C_set hV_split
      (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
      hC_in_W hT_prev).mp P.rep_in_prev
    refine ⟨fV, hfV_lt, fVS, hfVS_sub, fES, hfES_sub, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sat_conj']; intro φ hφ
      obtain ⟨i, hi, hφ'⟩ := List.mem_flatMap.mp hφ
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hφ'
      rw [List.mem_range] at hi hd
      change i < nVerts at hi; change d < nVerts - (i + 1) at hd
      change (mkEnv fV fVS fES).vEnv (vSnapBase + i) ≠ (mkEnv fV fVS fES).vEnv (vSnapBase + (i + 1 + d))
      rw [hmkV fV fVS fES ⟨i, hi⟩, hmkV fV fVS fES ⟨i + 1 + d, by wr_omega⟩]
      intro hEq; have := congrArg Fin.val (hfV_inj hEq); dsimp at this; wr_omega
    · rw [sat_conj']; intro φ hφ
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hφ; rw [List.mem_range] at hu
      have hu_t : u < P.tList.length := by wr_omega
      have huT : P.tList[u]'hu_t ∈ P.T_set := P.mem_tList.mp (List.getElem_mem hu_t)
      have hv_eq : fV ⟨u, by wr_omega⟩ = P.M_phys.phi (P.tList[u]'hu_t) := by simp [fV, vOf, hu]
      refine ⟨?_, ?_⟩
      · rw [hmk_diskExt fV fVS fES (mkEnv fV fVS fES).vEnv (ℓ - 1) (vSnapBase + u) (by wr_omega) vScr (vScr + 1) (by wr_omega),
            hmkV fV fVS fES ⟨u, by wr_omega⟩, hv_eq]
        exact hT_prev _ huT
      · rw [sat_conj']; intro ψ hψ
        obtain ⟨idx, hidx_mem, rfl⟩ := List.mem_map.mp hψ
        have hidx_lt : idx < a + mA := by
          have hm : pat.outMask.getD u [] ∈ pat.outMask := by
            rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          exact (hout_ok _ hm).2 idx hidx_mem
        rw [hmk_adjAp fV fVS fES idx hidx_lt ⟨u, by wr_omega⟩ (hfV_ext ⟨u, by wr_omega⟩), hv_eq]
        have hout_eq := congrArg (fun σ => σ.out ⟨u, by wr_omega⟩) hcam
        have hmem_out : (⟨ap ⟨idx, hidx_lt⟩, hap_mem ⟨idx, hidx_lt⟩⟩ : {v : ℕ // v ∈ I.A}) ∈
            (I.camera W_ws ℓ η P).out ⟨u, by wr_omega⟩ := by
          rw [hout_eq]; simp only [patToSnap, hu, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨idx, hidx_lt⟩, hidx_mem, rfl⟩
        simp only [FlpszInstance.camera, hu_t, ↓reduceDIte, hH'roots, Finset.notMem_empty, ↓reduceIte,
          Finset.mem_filter, Finset.mem_univ, true_and] at hmem_out
        exact (P.out_sub _ (Finset.mem_sdiff.mpr ⟨huT, by simp [hH'roots]⟩) _ hmem_out).2
    · rw [sat_conj']; intro φ hφ
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hφ; rw [List.mem_range] at hc
      have hcC : P.cList[c]'(by wr_omega) ∈ P.C_set := P.mem_cList.mp (List.getElem_mem (by wr_omega))
      obtain ⟨p, _, hfr, hlr, hmem⟩ := P.cellOfOpt_spec hcC
      obtain ⟨k, hk, hk1, hk2⟩ := hlr_cover p.1 p.2 hfr hlr
      rw [sat_disj]
      refine ⟨_, List.mem_map.mpr ⟨lrCells[k]'hk, List.getElem_mem hk, rfl⟩, ?_⟩
      change (mkEnv fV fVS fES).vEnv (vSnapBase + pat.tCard + c) ∈ (mkEnv fV fVS fES).vsEnv (lrCells[k]'hk).2.2
      rw [show vSnapBase + pat.tCard + c = vSnapBase + (pat.tCard + c) by wr_omega,
        hmkV fV fVS fES ⟨pat.tCard + c, by wr_omega⟩, hmk_lr fV fVS fES k hk]
      have hp1 : (⟨(lrCells[k]'hk).1, (hlr_cell k hk).1⟩ : Fin (2 * q)) = p.1 := Fin.ext hk1
      have hp2 : (⟨(lrCells[k]'hk).2.1, (hlr_cell k hk).2.1⟩ : Fin (2 * q)) = p.2 := Fin.ext hk2
      have hcell_eq : W_ws.cell ⟨(lrCells[k]'hk).1, (hlr_cell k hk).1⟩ ⟨(lrCells[k]'hk).2.1, (hlr_cell k hk).2.1⟩ =
          W_ws.cell p.1 p.2 := congrArg₂ W_ws.cell hp1 hp2
      rw [hcell_eq]
      simpa [fV, vOf, show ¬ pat.tCard + c < pat.tCard by wr_omega] using hmem
    · rw [sat_conj']; intro φ hφ
      obtain ⟨c₁, hc₁, hφ'⟩ := List.mem_flatMap.mp hφ
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hφ'
      rw [List.mem_range] at hc₁ hd
      wr_set c₂ := c₁ + 1 + d
      rw [sat_conj']; intro ψ hψ
      obtain ⟨k₁, hk₁, hψ'⟩ := List.mem_flatMap.mp hψ
      obtain ⟨k₂, hk₂, rfl⟩ := List.mem_map.mp hψ'
      rw [List.mem_range] at hk₁ hk₂
      change k₁ < lrCells.length at hk₁
      have hk₂' : k₂ < lrCells.length := by wr_omega
      change ¬ ((mkEnv fV fVS fES).vEnv (vSnapBase + pat.tCard + c₁) ∈ (mkEnv fV fVS fES).vsEnv (lrCells.getD k₁ (0, 0, 0)).2.2 ∧
        (mkEnv fV fVS fES).vEnv (vSnapBase + pat.tCard + c₂) ∈ (mkEnv fV fVS fES).vsEnv (lrCells.getD k₂ (0, 0, 0)).2.2)
      rw [List.getD_eq_getElem _ _ hk₁, List.getD_eq_getElem _ _ hk₂',
        show vSnapBase + pat.tCard + c₁ = vSnapBase + (pat.tCard + c₁) by wr_omega,
        show vSnapBase + pat.tCard + c₂ = vSnapBase + (pat.tCard + c₂) by wr_omega,
        hmkV fV fVS fES ⟨pat.tCard + c₁, by wr_omega⟩, hmkV fV fVS fES ⟨pat.tCard + c₂, by wr_omega⟩,
        hmk_lr fV fVS fES k₁ hk₁, hmk_lr fV fVS fES k₂ hk₂']
      rintro ⟨hm1, hm2⟩
      have h1 : P.M_phys.phi (P.cList[c₁]'(by wr_omega)) ∈ W_ws.cell ⟨(lrCells[k₁]'hk₁).1, (hlr_cell k₁ hk₁).1⟩ ⟨(lrCells[k₁]'hk₁).2.1, (hlr_cell k₁ hk₁).2.1⟩ := by
        simpa [fV, vOf, show ¬ pat.tCard + c₁ < pat.tCard by wr_omega] using hm1
      have h2 : P.M_phys.phi (P.cList[c₂]'(by wr_omega)) ∈ W_ws.cell ⟨(lrCells[k₂]'hk₂').1, (hlr_cell k₂ hk₂').1⟩ ⟨(lrCells[k₂]'hk₂').2.1, (hlr_cell k₂ hk₂').2.1⟩ := by
        simpa [fV, vOf, show ¬ pat.tCard + c₂ < pat.tCard by wr_omega] using hm2
      have hopt1 := P.cellOfOpt_eq_of_mem_cell (P.mem_cList.mp (List.getElem_mem (by wr_omega : c₁ < P.cList.length)))
        (p := (⟨(lrCells[k₁]'hk₁).1, (hlr_cell k₁ hk₁).1⟩, ⟨(lrCells[k₁]'hk₁).2.1, (hlr_cell k₁ hk₁).2.1⟩)) h1
      have hopt2 := P.cellOfOpt_eq_of_mem_cell (P.mem_cList.mp (List.getElem_mem (by wr_omega : c₂ < P.cList.length)))
        (p := (⟨(lrCells[k₂]'hk₂').1, (hlr_cell k₂ hk₂').1⟩, ⟨(lrCells[k₂]'hk₂').2.1, (hlr_cell k₂ hk₂').2.1⟩)) h2
      have hflt := (P.cList_frameLt (by wr_omega) (by wr_omega) hopt1 hopt2).mp (by wr_omega : c₁ < c₂)
      have hklt := (hlr_ord k₁ k₂ hk₁ hk₂').mpr hflt
      wr_omega
    · rw [sat_conj']; intro φ hφ
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hφ; rw [List.mem_range] at hk
      change k < nEdges at hk
      rw [List.getD_eq_getElem _ _ hk]
      wr_set e := edges[k]'hk with he_def
      have he_lt := hall_lt e (List.getElem_mem hk)
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (simplePathForm vScr (vScr + 1) vsScr (vsSnapPBase + k) (esSnapBase + k)
            (vSnapBase + e.1) (vSnapBase + e.2)).Sat C (mkEnv fV fVS fES)
        rw [sat_simplePathForm (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
          (by rw [hmkVS_P fV fVS fES ⟨k, hk⟩]; exact hfVS_sub ⟨k, hk⟩)
          (by rw [hmkES_E fV fVS fES ⟨k, hk⟩]; exact hfES_sub ⟨k, hk⟩)]
        rw [hmkV fV fVS fES ⟨e.1, by wr_omega⟩, hmkV fV fVS fES ⟨e.2, by wr_omega⟩,
          hmkVS_P fV fVS fES ⟨k, hk⟩, hmkES_E fV fVS fES ⟨k, hk⟩]
        exact ⟨fun h => by have := congrArg Fin.val (hfV_inj h); dsimp at this; wr_omega,
          walkC ⟨k, hk⟩, (hwalkC ⟨k, hk⟩).1, rfl, rfl⟩
      · rw [sat_allV]; intro x _; rw [sat_impForm]
        intro hxP
        change Function.update (mkEnv fV fVS fES).vEnv vScr x vScr ∈ (mkEnv fV fVS fES).vsEnv (vsSnapPBase + k) at hxP
        rw [Function.update_self, hmkVS_P fV fVS fES ⟨k, hk⟩] at hxP
        have hde := hmk_diskExt fV fVS fES (Function.update (mkEnv fV fVS fES).vEnv vScr x) ℓ vScr hℓq (vScr + 1) (vScr + 2) (by wr_omega)
        rw [Function.update_self] at hde
        exact hde.mpr ((hwalkC ⟨k, hk⟩).2.1 x (List.mem_toFinset.mp hxP))
      · rw [sat_conj']; intro ψ hψ
        obtain ⟨w, hw, hEq⟩ := List.mem_filterMap.mp hψ
        rw [List.mem_range] at hw
        change w < nVerts at hw
        simp only [Bool.and_eq_true, decide_eq_true_eq, Option.ite_none_right_eq_some, Option.some.injEq] at hEq
        obtain ⟨⟨hne1, hne2⟩, rfl⟩ := hEq
        change (mkEnv fV fVS fES).vEnv (vSnapBase + w) ∉ (mkEnv fV fVS fES).vsEnv (vsSnapPBase + k)
        rw [hmkV fV fVS fES ⟨w, hw⟩, hmkVS_P fV fVS fES ⟨k, hk⟩]
        intro hmem
        have hsup := List.mem_toFinset.mp hmem
        have hne_end1 : fV ⟨w, hw⟩ ≠ fV ⟨(edges[k]'hk).1, by have := hall_lt (edges[k]'hk) (List.getElem_mem hk); wr_omega⟩ :=
          fun h => hne1 (congrArg Fin.val (hfV_inj h))
        have hne_end2 : fV ⟨w, hw⟩ ≠ fV ⟨(edges[k]'hk).2, by have := hall_lt (edges[k]'hk) (List.getElem_mem hk); wr_omega⟩ :=
          fun h => hne2 (congrArg Fin.val (hfV_inj h))
        let hC_fsg : FinSimpleGraph :=
          { verts := Finset.range C.n, adj := C.adj
            adj_verts := fun u v huv => ⟨Finset.mem_range.mpr ((C.edges_valid _ huv.2).2 _ (Sym2.mem_mk_left _ _)),
              Finset.mem_range.mpr ((C.edges_valid _ huv.2).2 _ (Sym2.mem_mk_right _ _))⟩ }
        exact (hwalkC ⟨k, hk⟩).2.2.1 (fV ⟨w, hw⟩)
          (mem_intern_of_mem_support (G := hC_fsg) (walkC ⟨k, hk⟩) (hwalkC ⟨k, hk⟩).1 hsup hne_end1 hne_end2) ⟨w, hw⟩ rfl
      · rw [sat_allV]; intro x _; rw [sat_impForm]
        rintro ⟨hxP, hne1, hne2, hxD⟩
        change Function.update (mkEnv fV fVS fES).vEnv vScr x vScr ∈ (mkEnv fV fVS fES).vsEnv (vsSnapPBase + k) at hxP
        change Function.update (mkEnv fV fVS fES).vEnv vScr x vScr ≠ Function.update (mkEnv fV fVS fES).vEnv vScr x (vSnapBase + e.1) at hne1
        change Function.update (mkEnv fV fVS fES).vEnv vScr x vScr ≠ Function.update (mkEnv fV fVS fES).vEnv vScr x (vSnapBase + e.2) at hne2
        change Function.update (mkEnv fV fVS fES).vEnv vScr x vScr ∈ (mkEnv fV fVS fES).vsEnv vsD at hxD
        rw [Function.update_self, hmkVS_P fV fVS fES ⟨k, hk⟩] at hxP
        rw [Function.update_self, Function.update_of_ne (show vSnapBase + e.1 ≠ vScr by wr_omega), hmkV fV fVS fES ⟨e.1, by wr_omega⟩] at hne1
        rw [Function.update_self, Function.update_of_ne (show vSnapBase + e.2 ≠ vScr by wr_omega), hmkV fV fVS fES ⟨e.2, by wr_omega⟩] at hne2
        rw [Function.update_self, hmkVS_fixed fV fVS fES vsD (by wr_omega), hD_eq] at hxD
        have hdisk_sat := sat_vInDiskForm (C := C) (W := W) (PG := PG) (W_ws := W_ws)
          (env := { mkEnv fV fVS fES with vEnv := Function.update (mkEnv fV fVS fES).vEnv vScr x })
          (ℓ := ℓ - 1) (by wr_omega) (hmk_Part fV fVS fES) hCell_eq (v := vScr)
        dsimp only at hdisk_sat
        rw [Function.update_self] at hdisk_sat
        apply hdisk_sat.mpr
        have hadj := hedges_adj ⟨k, hk⟩
        have hne_v := P.H'.graph.adj.ne_of_adj hadj
        rcases lt_or_gt_of_ne hne_v with hlt | hgt
        · exact hint_pub _ _ hlt hadj x
            (((hwalkC ⟨k, hk⟩).2.2.2 _ _ hlt hadj (Or.inl ⟨rfl, rfl⟩) x).mp (List.mem_toFinset.mp hxP))
            hne1 hne2 hxD
        · exact hint_pub _ _ hgt hadj.symm x
            (((hwalkC ⟨k, hk⟩).2.2.2 _ _ hgt hadj.symm (Or.inr ⟨rfl, rfl⟩) x).mp (List.mem_toFinset.mp hxP))
            hne2 hne1 hxD
    · rw [sat_conj']; intro φ hφ
      obtain ⟨k₁, hk₁, hφ'⟩ := List.mem_flatMap.mp hφ
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hφ'
      rw [List.mem_range] at hk₁ hd
      change k₁ < nEdges at hk₁; change d < nEdges - (k₁ + 1) at hd
      wr_set k₂ := k₁ + 1 + d
      have hk₂ : k₂ < nEdges := by wr_omega
      have he1_lt := hall_lt (edges[k₁]'hk₁) (List.getElem_mem hk₁)
      have he2_lt := hall_lt (edges[k₂]'hk₂) (List.getElem_mem hk₂)
      rintro ⟨x, _, hx1, hx2, hne11, hne12, hne21, hne22⟩
      change Function.update (mkEnv fV fVS fES).vEnv vScr x vScr ∈ (mkEnv fV fVS fES).vsEnv (vsSnapPBase + k₁) at hx1
      change Function.update (mkEnv fV fVS fES).vEnv vScr x vScr ∈ (mkEnv fV fVS fES).vsEnv (vsSnapPBase + k₂) at hx2
      change Function.update (mkEnv fV fVS fES).vEnv vScr x vScr ≠ Function.update (mkEnv fV fVS fES).vEnv vScr x (vSnapBase + (edges.getD k₁ (0, 0)).1) at hne11
      change Function.update (mkEnv fV fVS fES).vEnv vScr x vScr ≠ Function.update (mkEnv fV fVS fES).vEnv vScr x (vSnapBase + (edges.getD k₁ (0, 0)).2) at hne12
      change Function.update (mkEnv fV fVS fES).vEnv vScr x vScr ≠ Function.update (mkEnv fV fVS fES).vEnv vScr x (vSnapBase + (edges.getD k₂ (0, 0)).1) at hne21
      change Function.update (mkEnv fV fVS fES).vEnv vScr x vScr ≠ Function.update (mkEnv fV fVS fES).vEnv vScr x (vSnapBase + (edges.getD k₂ (0, 0)).2) at hne22
      rw [Function.update_self, hmkVS_P fV fVS fES ⟨k₁, hk₁⟩] at hx1
      rw [Function.update_self, hmkVS_P fV fVS fES ⟨k₂, hk₂⟩] at hx2
      rw [List.getD_eq_getElem _ _ hk₁, Function.update_self, Function.update_of_ne (show vSnapBase + (edges[k₁]'hk₁).1 ≠ vScr by wr_omega), hmkV fV fVS fES ⟨(edges[k₁]'hk₁).1, by wr_omega⟩] at hne11
      rw [List.getD_eq_getElem _ _ hk₁, Function.update_self, Function.update_of_ne (show vSnapBase + (edges[k₁]'hk₁).2 ≠ vScr by wr_omega), hmkV fV fVS fES ⟨(edges[k₁]'hk₁).2, by wr_omega⟩] at hne12
      rw [List.getD_eq_getElem _ _ hk₂, Function.update_self, Function.update_of_ne (show vSnapBase + (edges[k₂]'hk₂).1 ≠ vScr by wr_omega), hmkV fV fVS fES ⟨(edges[k₂]'hk₂).1, by wr_omega⟩] at hne21
      rw [List.getD_eq_getElem _ _ hk₂, Function.update_self, Function.update_of_ne (show vSnapBase + (edges[k₂]'hk₂).2 ≠ vScr by wr_omega), hmkV fV fVS fES ⟨(edges[k₂]'hk₂).2, by wr_omega⟩] at hne22
      let mkOrd (k : Fin nEdges) : ℕ × ℕ :=
        let a := vOf ⟨(edges[k.1]'k.2).1, by have := hall_lt _ (List.getElem_mem k.2); wr_omega⟩
        let b := vOf ⟨(edges[k.1]'k.2).2, by have := hall_lt _ (List.getElem_mem k.2); wr_omega⟩
        if a < b then (a, b) else (b, a)
      have hord_ne : mkOrd ⟨k₁, hk₁⟩ ≠ mkOrd ⟨k₂, hk₂⟩ := by
        intro hEq
        have h12_ne : edges[k₁]'hk₁ ≠ edges[k₂]'hk₂ := fun h => by
          have := (List.Nodup.getElem_inj_iff hall_nd).mp h; wr_omega
        dsimp only [mkOrd] at hEq
        split_ifs at hEq with c1 c2
        · rcases Prod.mk.inj hEq with ⟨a, b⟩
          exact h12_ne (Prod.ext (congrArg Fin.val (hvOf_inj a)) (congrArg Fin.val (hvOf_inj b)))
        · rcases Prod.mk.inj hEq with ⟨a, b⟩
          have ha' : (edges[k₁]'hk₁).1 = (edges[k₂]'hk₂).2 := congrArg Fin.val (hvOf_inj a)
          have hb' : (edges[k₁]'hk₁).2 = (edges[k₂]'hk₂).1 := congrArg Fin.val (hvOf_inj b)
          wr_omega
        · rcases Prod.mk.inj hEq with ⟨a, b⟩
          have ha' : (edges[k₁]'hk₁).2 = (edges[k₂]'hk₂).1 := congrArg Fin.val (hvOf_inj a)
          have hb' : (edges[k₁]'hk₁).1 = (edges[k₂]'hk₂).2 := congrArg Fin.val (hvOf_inj b)
          wr_omega
        · rcases Prod.mk.inj hEq with ⟨a, b⟩
          exact h12_ne (Prod.ext (congrArg Fin.val (hvOf_inj b)) (congrArg Fin.val (hvOf_inj a)))
      have hord_prop : ∀ (k : Fin nEdges) (y : ℕ),
          y ∈ fVS k →
          y ≠ fV ⟨(edges[k.1]'k.2).1, by have := hall_lt _ (List.getElem_mem k.2); wr_omega⟩ →
          y ≠ fV ⟨(edges[k.1]'k.2).2, by have := hall_lt _ (List.getElem_mem k.2); wr_omega⟩ →
          ∃ (hlt : (mkOrd k).1 < (mkOrd k).2) (ha : P.H'.graph.adj.Adj (mkOrd k).1 (mkOrd k).2),
            y ∈ (P.M_phys.varphi (mkOrd k).1 (mkOrd k).2 hlt ha).support.tail.dropLast := by
        intro k y hy hy1 hy2
        have ha := hedges_adj k
        have hne := P.H'.graph.adj.ne_of_adj ha
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmk : mkOrd k = (vOf ⟨(edges[k.1]'k.2).1, by have := hall_lt _ (List.getElem_mem k.2); wr_omega⟩,
              vOf ⟨(edges[k.1]'k.2).2, by have := hall_lt _ (List.getElem_mem k.2); wr_omega⟩) := by
            dsimp only [mkOrd]; rw [ite_eq_left_iff.mpr fun h => absurd hlt h]
          refine ⟨by rw [hmk]; exact hlt, by rw [hmk]; exact ha, ?_⟩
          have hsup := ((hwalkC k).2.2.2 (mkOrd k).1 (mkOrd k).2 (by rw [hmk]; exact hlt) (by rw [hmk]; exact ha)
            (Or.inl ⟨by rw [hmk], by rw [hmk]⟩) y).mp (List.mem_toFinset.mp hy)
          exact mem_intern_of_mem_support _ (P.M_phys.varphi_isPath _ _ _ _) hsup
            (by simpa [hmk, fV] using hy1) (by simpa [hmk, fV] using hy2)
        · have hmk : mkOrd k = (vOf ⟨(edges[k.1]'k.2).2, by have := hall_lt _ (List.getElem_mem k.2); wr_omega⟩,
              vOf ⟨(edges[k.1]'k.2).1, by have := hall_lt _ (List.getElem_mem k.2); wr_omega⟩) := by
            dsimp only [mkOrd]; rw [ite_eq_right_iff.mpr fun h => by wr_omega]
          refine ⟨by rw [hmk]; exact hgt, by rw [hmk]; exact ha.symm, ?_⟩
          have hsup := ((hwalkC k).2.2.2 (mkOrd k).1 (mkOrd k).2 (by rw [hmk]; exact hgt) (by rw [hmk]; exact ha.symm)
            (Or.inr ⟨by rw [hmk], by rw [hmk]⟩) y).mp (List.mem_toFinset.mp hy)
          exact mem_intern_of_mem_support _ (P.M_phys.varphi_isPath _ _ _ _) hsup
            (by simpa [hmk, fV] using hy2) (by simpa [hmk, fV] using hy1)
      obtain ⟨hlt1, ha1, hin1⟩ := hord_prop ⟨k₁, hk₁⟩ x hx1 hne11 hne12
      obtain ⟨hlt2, ha2, hin2⟩ := hord_prop ⟨k₂, hk₂⟩ x hx2 hne21 hne22
      exact P.M_phys.intern_disjoint _ _ hlt1 ha1 _ _ hlt2 ha2 hord_ne x hin1 hin2


/-- **Exact characterization of the redundancy-stamp disjunction of `blockStampBody`:**
for `1 ≤ μ`, `2 ≤ lam`, and a valid workspace `W_ws`, the `stampDisj` subformula of `blockStampBody`
holds at free vertex `0` (`z`) if and only if there exists a `μ`-redundancy stamp `s` for
`(I, W_ws, lam, η, μ)` whose upper-left corner cell of `Frame[lam * s - 1]` contains `z`. -/
public theorem sat_stampDisj_iff {a mA q lam η μ : ℕ} {C : ColoredGraph (a + 1)} {env : MSO2Formula.Env}
    {G_clean : Graph} {W : Wall G_clean (3 * (8 * (q + 2)) + 16) (3 * (8 * (q + 2)) + 16)}
    {PG : PublicGridData W} {I : FlpszInstance} {W_ws : Workspace I.D.plane (2 * q)}
    {vApBase vSnapBase vScr vsComp vsZ vsD vsPartBase vsSnapPBase vsScr esSnapBase : ℕ}
    {ap : Fin (a + mA) → ℕ} (hap_mem : ∀ i, ap i ∈ I.A)
    (hap_surj : ∀ x ∈ I.A, ∃ i : Fin (a + mA), ap i = x)
    (hlam2 : 2 ≤ lam) (hμ1 : 1 ≤ μ)
    (hW_sub_D : W_ws.verts ⊆ PG.D)
    (hPG_sub_G0 : PG.D ⊆ I.D.G0.verts)
    (hFresh_disj_D : ∀ ℓ < q, ∀ x ∈ I.D.G0.verts, x ∈ I.diskExtVerts W_ws ℓ → x ∈ PG.D)
    (hroots_disj : ∀ ℓ < q, Disjoint I.G.roots (I.diskExtVerts W_ws ℓ))
    (hA_disj : ∀ ℓ < q, Disjoint I.A (I.diskExtVerts W_ws ℓ))
    (hv_ap_lt : vApBase + mA ≤ vSnapBase)
    (hv_snap_lt : vSnapBase + I.snapBound + η ≤ vScr)
    (hvs_part_lt : vsPartBase + (8 * (q + 2)) * (8 * (q + 2)) ≤ vsSnapPBase)
    (hvs_snap_lt : vsSnapPBase + (I.snapBound + η) ≤ vsScr)
    (hvs_fixed_lt : vsComp < vsPartBase ∧ vsZ < vsPartBase ∧ vsD < vsPartBase)
    (hComp_eq : ∀ x, x ∈ env.vsEnv vsComp ↔ x ∈ W.compassVerts)
    (hComp_sub : env.vsEnv vsComp ⊆ Finset.range C.n)
    (hZ_eq : env.vsEnv vsZ = PG.Z)
    (hD_eq : env.vsEnv vsD = PG.D)
    (hComp_lt : ∀ x ∈ env.vsEnv vsComp, x < W.compassGraph.n)
    (hAdj_comp : ∀ x ∈ env.vsEnv vsComp, ∀ y ∈ env.vsEnv vsComp,
      C.adj.Adj x y ↔ W.compassGraph.adj.Adj x y)
    (hAdj_I : ∀ ℓ < q, ∀ x ∈ I.diskExtVerts W_ws ℓ, ∀ y ∈ I.diskExtVerts W_ws ℓ,
      C.adj.Adj x y ↔ (I.starG W_ws ℓ).adj.Adj x y)
    (hDiskExt_sub_C : ∀ ℓ < q, I.diskExtVerts W_ws ℓ ⊆ Finset.range C.n)
    (hPart_eq : ∀ (r c : Fin (8 * (q + 2))),
      env.vsEnv (vsPartBase + r.1 * (8 * (q + 2)) + c.1) = PG.Part r c)
    (hCell_eq : ∀ (i j : Fin (2 * q)),
      W_ws.cell i j = PG.Part
        ⟨q + 2 + PG.bi.1 * (2 * q + 4) + (i.1 + 2), by
          have := Nat.mul_le_mul_right (2 * q + 4) (by have := PG.bi.2; wr_omega : PG.bi.1 ≤ 2)
          have := i.2; wr_omega⟩
        ⟨q + 2 + PG.bj.1 * (2 * q + 4) + (j.1 + 2), by
          have := Nat.mul_le_mul_right (2 * q + 4) (by have := PG.bj.2; wr_omega : PG.bj.1 ≤ 2)
          have := j.2; wr_omega⟩)
    (hdiskExt_iff : ∀ ℓ' x, x ∈ I.diskExtVerts W_ws ℓ' ↔
      x ∈ W_ws.diskVerts ℓ' ∨
        (x < W.compassGraph.n ∧ x ∈ W.compassVerts ∧ x ∉ PG.Z ∧
          (omittedCompNbrs W.compassGraph PG.Z x).Nonempty ∧
          omittedCompNbrs W.compassGraph PG.Z x ⊆ W_ws.diskVerts ℓ'))
    (hCol_ap : ∀ i : Fin a, C.color ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = {ap ⟨i.1, by wr_omega⟩})
    (hVar_ap : ∀ j : Fin mA, env.vEnv (vApBase + j.1) = ap ⟨a + j.1, by wr_omega⟩)
    (hAdj_ap : ∀ ℓ < q, ∀ (i : Fin (a + mA)) (x : ℕ), x ∈ I.diskExtVerts W_ws ℓ →
      (C.adj.Adj x (ap i) ↔ I.G.graph.adj.Adj (ap i) x))
    (hAp_lt : ∀ i : Fin (a + mA), ap i < C.n) :
    (disj ((List.range (q / lam + 1 - μ)).map fun idx =>
      let s := idx + 1
      let t0 := lam * s - 1
      let upCell := wsCellVs vsPartBase q PG.bi PG.bj (q - 1 - t0) (q - 1 - t0)
      .and (.vMem 0 upCell)
        (conj ((List.range (μ - 1)).map fun j =>
          let ℓ₁ := lam * (s + j) - 1
          let ℓ₂ := lam * (s + j + 1) - 1
          conj ((allValidSnapPatterns I.snapBound (a + mA) η).map fun pat =>
            iffForm
              (snapRealizableForm a q PG.bi PG.bj vApBase vSnapBase vScr vsComp vsZ vsD
                vsPartBase vsSnapPBase vsScr esSnapBase ℓ₁ pat)
              (snapRealizableForm a q PG.bi PG.bj vApBase vSnapBase vScr vsComp vsZ vsD
                vsPartBase vsSnapPBase vsScr esSnapBase ℓ₂ pat)))))).Sat C env ↔
      ∃ s : ℕ, I.IsRedundantStamp W_ws lam η μ s ∧
        ∃ hlt : q - 1 - (lam * s - 1) < 2 * q,
          env.vEnv 0 ∈ W_ws.cell ⟨q - 1 - (lam * s - 1), hlt⟩ ⟨q - 1 - (lam * s - 1), hlt⟩ := by
  classical
  have hcell_val : ∀ (t0 : ℕ) (ht0 : q - 1 - t0 < 2 * q),
      env.vsEnv (wsCellVs vsPartBase q PG.bi PG.bj (q - 1 - t0) (q - 1 - t0)) =
        W_ws.cell ⟨q - 1 - t0, ht0⟩ ⟨q - 1 - t0, ht0⟩ := by
    intro t0 ht0
    rw [hCell_eq]
    have h1 : PG.bi.1 * (2 * q + 4) ≤ 2 * (2 * q + 4) := Nat.mul_le_mul_right _ (by have := PG.bi.2; wr_omega)
    have h2 : PG.bj.1 * (2 * q + 4) ≤ 2 * (2 * q + 4) := Nat.mul_le_mul_right _ (by have := PG.bj.2; wr_omega)
    have hpeq := hPart_eq
      ⟨q + 2 + PG.bi.1 * (2 * q + 4) + ((q - 1 - t0) + 2), by wr_omega⟩
      ⟨q + 2 + PG.bj.1 * (2 * q + 4) + ((q - 1 - t0) + 2), by wr_omega⟩
    unfold wsCellVs; dsimp only
    have ha : q + 2 + PG.bi.1 * (2 * q + 4) + (q - 1 - t0) + 2 =
        q + 2 + PG.bi.1 * (2 * q + 4) + ((q - 1 - t0) + 2) := by wr_omega
    have hb : q + 2 + PG.bj.1 * (2 * q + 4) + (q - 1 - t0) + 2 =
        q + 2 + PG.bj.1 * (2 * q + 4) + ((q - 1 - t0) + 2) := by wr_omega
    rw [ha, hb, hpeq]
  have halbum_eq_iff : ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → k₁ ≤ q / lam → 1 ≤ k₂ → k₂ ≤ q / lam →
      (I.album W_ws lam η k₁ = I.album W_ws lam η k₂ ↔
        ∀ pat ∈ allValidSnapPatterns I.snapBound (a + mA) η,
          (snapRealizableForm a q PG.bi PG.bj vApBase vSnapBase vScr vsComp vsZ vsD
            vsPartBase vsSnapPBase vsScr esSnapBase (lam * k₁ - 1) pat).Sat C env ↔
          (snapRealizableForm a q PG.bi PG.bj vApBase vSnapBase vScr vsComp vsZ vsD
            vsPartBase vsSnapPBase vsScr esSnapBase (lam * k₂ - 1) pat).Sat C env) := by
    intro k₁ k₂ hk1_1 hk1_le hk2_1 hk2_le
    have hℓ1_ge : 1 ≤ lam * k₁ - 1 := by
      have : 2 ≤ lam * k₁ := by wr_nlinarith
      wr_omega
    have hℓ2_ge : 1 ≤ lam * k₂ - 1 := by
      have : 2 ≤ lam * k₂ := by wr_nlinarith
      wr_omega
    have hℓ1_lt : lam * k₁ - 1 < q := by
      have : lam * k₁ ≤ lam * (q / lam) := Nat.mul_le_mul_left lam hk1_le
      have hdiv := Nat.mul_div_le q lam
      have : 1 ≤ lam * k₁ := by wr_nlinarith
      wr_omega
    have hℓ2_lt : lam * k₂ - 1 < q := by
      have : lam * k₂ ≤ lam * (q / lam) := Nat.mul_le_mul_left lam hk2_le
      have hdiv := Nat.mul_div_le q lam
      have : 1 ≤ lam * k₂ := by wr_nlinarith
      wr_omega
    have hsat1 : ∀ pat (hmem : pat ∈ allValidSnapPatterns I.snapBound (a + mA) η),
        (snapRealizableForm a q PG.bi PG.bj vApBase vSnapBase vScr vsComp vsZ vsD
          vsPartBase vsSnapPBase vsScr esSnapBase (lam * k₁ - 1) pat).Sat C env ↔
        I.IsRealizable W_ws (lam * k₁ - 1) η (patToSnap I ap hap_mem pat (isValid_of_mem_allValidSnapPatterns hmem)) :=
      fun pat hmem => sat_snapRealizableForm hap_mem hℓ1_ge hℓ1_lt hW_sub_D hPG_sub_G0
        (hFresh_disj_D _ hℓ1_lt) (hroots_disj _ hℓ1_lt) (hA_disj _ hℓ1_lt)
        hv_ap_lt hv_snap_lt hvs_part_lt hvs_snap_lt hvs_fixed_lt
        hComp_eq hComp_sub hZ_eq hD_eq hComp_lt hAdj_comp
        (hAdj_I _ hℓ1_lt) (hDiskExt_sub_C _ hℓ1_lt) hPart_eq hCell_eq hdiskExt_iff
        hCol_ap hVar_ap (hAdj_ap _ hℓ1_lt) hAp_lt (isValid_of_mem_allValidSnapPatterns hmem)
    have hsat2 : ∀ pat (hmem : pat ∈ allValidSnapPatterns I.snapBound (a + mA) η),
        (snapRealizableForm a q PG.bi PG.bj vApBase vSnapBase vScr vsComp vsZ vsD
          vsPartBase vsSnapPBase vsScr esSnapBase (lam * k₂ - 1) pat).Sat C env ↔
        I.IsRealizable W_ws (lam * k₂ - 1) η (patToSnap I ap hap_mem pat (isValid_of_mem_allValidSnapPatterns hmem)) :=
      fun pat hmem => sat_snapRealizableForm hap_mem hℓ2_ge hℓ2_lt hW_sub_D hPG_sub_G0
        (hFresh_disj_D _ hℓ2_lt) (hroots_disj _ hℓ2_lt) (hA_disj _ hℓ2_lt)
        hv_ap_lt hv_snap_lt hvs_part_lt hvs_snap_lt hvs_fixed_lt
        hComp_eq hComp_sub hZ_eq hD_eq hComp_lt hAdj_comp
        (hAdj_I _ hℓ2_lt) (hDiskExt_sub_C _ hℓ2_lt) hPart_eq hCell_eq hdiskExt_iff
        hCol_ap hVar_ap (hAdj_ap _ hℓ2_lt) hAp_lt (isValid_of_mem_allValidSnapPatterns hmem)
    have hmem_alb : ∀ k (σ : CanonicalSnapshot I η),
        σ ∈ I.album W_ws lam η k ↔ I.IsRealizable W_ws (lam * k - 1) η σ := fun k σ => by
      simp [FlpszInstance.album, FlpszInstance.snapshotCol, Nat.mul_comm]
    constructor
    · intro hEq pat hmem
      rw [hsat1 pat hmem, hsat2 pat hmem, ← hmem_alb k₁, ← hmem_alb k₂, hEq]
    · intro hiff
      ext σ
      rw [hmem_alb k₁, hmem_alb k₂]
      constructor
      · rintro ⟨P, rfl⟩
        obtain ⟨pat, hmem, hpat⟩ := exists_pat_of_partialSolution P (hroots_disj _ hℓ1_lt) ap hap_mem hap_surj
        rw [← hpat]
        exact (hsat2 pat hmem).mp ((hiff pat hmem).mp ((hsat1 pat hmem).mpr ⟨P, hpat.symm⟩))
      · rintro ⟨P, rfl⟩
        obtain ⟨pat, hmem, hpat⟩ := exists_pat_of_partialSolution P (hroots_disj _ hℓ2_lt) ap hap_mem hap_surj
        rw [← hpat]
        exact (hsat1 pat hmem).mp ((hiff pat hmem).mpr ((hsat2 pat hmem).mpr ⟨P, hpat.symm⟩))
  rw [sat_disj]
  constructor
  · rintro ⟨_, hmem_idx, hsat⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hmem_idx
    rw [List.mem_range] at hidx
    obtain ⟨hz, hall⟩ := hsat
    wr_set s := idx + 1
    have hs1 : 1 ≤ s := by wr_omega
    have hs_le : s + μ - 1 ≤ q / lam := by wr_omega
    have hq_pos : 0 < q := by
      have : 1 ≤ q / lam := by wr_omega
      have := Nat.mul_div_le q lam; wr_nlinarith
    have hlt : q - 1 - (lam * s - 1) < 2 * q := by wr_omega
    refine ⟨s, ⟨hs1, hs_le, ?_⟩, hlt, ?_⟩
    · intro j hj1 hj2
      suffices ∀ k : ℕ, k ≤ μ - 1 → I.album W_ws lam η (s + k) = I.album W_ws lam η s by
        have := this (j - s) (by wr_omega)
        rwa [show s + (j - s) = j by wr_omega] at this
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hstep : I.album W_ws lam η (s + k) = I.album W_ws lam η (s + k + 1) := by
          rw [halbum_eq_iff (s + k) (s + k + 1) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)]
          intro pat hmem
          rw [sat_conj'] at hall
          have hj_sat := hall _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (by wr_omega), rfl⟩)
          rw [sat_conj'] at hj_sat
          have hpat_sat := hj_sat _ (List.mem_map.mpr ⟨pat, hmem, rfl⟩)
          exact sat_iffForm.mp hpat_sat
        exact hstep.symm.trans (ih (by wr_omega))
    · rw [← hcell_val (lam * s - 1) hlt]; exact hz
  · rintro ⟨s, ⟨hs1, hs_le, halbum⟩, hlt, hz⟩
    refine ⟨_, List.mem_map.mpr ⟨s - 1, List.mem_range.mpr (by wr_omega), rfl⟩, ?_, ?_⟩
    · have hs_eq : s - 1 + 1 = s := by wr_omega
      change env.vEnv 0 ∈ env.vsEnv (wsCellVs vsPartBase q PG.bi PG.bj (q - 1 - (lam * (s - 1 + 1) - 1)) (q - 1 - (lam * (s - 1 + 1) - 1)))
      rw [hs_eq, hcell_val (lam * s - 1) hlt]; exact hz
    · rw [sat_conj']; intro φ hφ
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hφ
      rw [List.mem_range] at hj
      rw [sat_conj']; intro ψ hψ
      obtain ⟨pat, hmem, rfl⟩ := List.mem_map.mp hψ
      rw [sat_iffForm]
      have hs_eq : s - 1 + 1 = s := by wr_omega
      simp only [hs_eq]
      have heq : I.album W_ws lam η (s + j) = I.album W_ws lam η (s + j + 1) :=
        (halbum (s + j) (by wr_omega) (by wr_omega)).trans (halbum (s + j + 1) (by wr_omega) (by wr_omega)).symm
      exact (halbum_eq_iff (s + j) (s + j + 1) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)).mp heq pat hmem

end FolioApexMso

end MinorDecomp


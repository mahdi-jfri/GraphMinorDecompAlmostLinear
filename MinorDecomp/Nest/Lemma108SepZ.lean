module

public import MinorDecomp.Nest.Lemma108Side
import MinorDecomp.Wram.FastArithHook

/-!
# The separator from a cut of the flow (a step of `splitEntry`)

The separation step of Lemma 10.8 finds a minimum vertex cut `Z` of fewer than
`k = 2B - 1` vertices between the blue ends of the two gaps, in the network of the inner region at
level `x` with the blue legs. The flow program (`disjointPathsSpec`) returns such a cut, since the
network has no `k` disjoint paths between the blue ends (`no_flow`). The proof of Lemma 10.8 then
deletes the part `Z₂` of `Z` in the region, off both boundary cycles. This file shows that this `Z₂`
separates the boundary cycles, so the program can compute the separation `Sep` from the cut.

* `separateOpenings_of_sep`: the statement of `separateOpenings_menger` (`DiskSplitPrep.lean`)
  for a given cut `Z`, with its proof (copied from there, with the cut given).
* `Drawn.sep_of_cut`, `Drawn.sepOfCut`: the separation `Sep` from any such cut.
-/

namespace MinorDecomp

@[expose] public section

section SeparateOpenings

/-- **Trim a walk from `V_L` to `V_R` to a minimal subpath whose interior avoids `V_L ∪ V_R`:**
given a walk in `G` from `u ∈ V_L` to `v ∈ V_R` (with `Disjoint V_L V_R`), extracts a sub-walk
`w` from some `u' ∈ V_L` to some `v' ∈ V_R` whose support is contained in `p.support` and whose
strictly internal vertices avoid `V_L ∪ V_R`. -/
private lemma l108TrimWalk {G : Graph} {V_L V_R : Finset ℕ}
    (hdisj : Disjoint V_L V_R) {u v : ℕ} (hu : u ∈ V_L) (hv : v ∈ V_R)
    (p : G.adj.Walk u v) :
    ∃ (u' v' : ℕ) (w : G.adj.Walk u' v'),
      u' ∈ V_L ∧ v' ∈ V_R ∧
      (∀ x ∈ w.support, x ∈ p.support) ∧
      (∀ x ∈ w.support, x ≠ u' → x ∉ V_L) ∧
      (∀ x ∈ w.support, x ≠ v' → x ∉ V_R) := by
  classical
  -- Induct on `p.length`:
  induction hlen : p.length using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
    cases p with
    | nil => exact (Finset.disjoint_left.mp hdisj hu hv).elim
    | @cons _ b _ hab rest =>
      by_cases hbL : b ∈ V_L
      · -- Drop the prefix `u → b` and recurse on `rest`!
        obtain ⟨u', v', w, hu', hv', hsub, hnoL, hnoR⟩ :=
          ih rest.length (by simp [← hlen]) hbL hv rest rfl
        exact ⟨u', v', w, hu', hv', fun x hx => List.mem_cons_of_mem _ (hsub x hx), hnoL, hnoR⟩
      · by_cases hbR : b ∈ V_R
        · -- Single edge `u → b`!
          refine ⟨u, b, SimpleGraph.Walk.cons hab .nil, hu, hbR,
            fun x hx => by
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ rest.start_mem_support,
            fun x hx hxa => by
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact (hxa rfl).elim
              · exact hbL,
            fun x hx hxb => by
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact Finset.disjoint_left.mp hdisj hu
              · exact (hxb rfl).elim⟩
        · -- `b ∉ V_L` and `b ∉ V_R`: find the FIRST hit of `V_L ∪ V_R` along `rest`!
          have hfirst : ∀ {x y : ℕ} (q : G.adj.Walk x y), y ∈ V_R →
              (∃ (z : ℕ) (q1 : G.adj.Walk x z) (q2 : G.adj.Walk z y),
                z ∈ V_L ∧ (∀ t ∈ q2.support, t ∈ q.support) ∧ q2.length ≤ q.length) ∨
              (∃ (v' : ℕ) (q1 : G.adj.Walk x v'),
                v' ∈ V_R ∧ (∀ t ∈ q1.support, t ∈ q.support) ∧
                (∀ t ∈ q1.support, t ∉ V_L) ∧ (∀ t ∈ q1.support, t ≠ v' → t ∉ V_R)) := by
            intro x y q
            induction q with
            | @nil x0 =>
              intro hy
              exact Or.inr ⟨x0, .nil, hy, fun _ h => h,
                fun t ht => by
                  simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht
                  subst ht; exact Finset.disjoint_right.mp hdisj hy,
                fun t ht hne => by
                  simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht
                  exact (hne ht).elim⟩
            | @cons x0 x1 y0 h01 q' ihq =>
              intro hy
              by_cases hx0L : x0 ∈ V_L
              · exact Or.inl ⟨x0, .nil, .cons h01 q', hx0L, fun _ h => h, le_rfl⟩
              · by_cases hx0R : x0 ∈ V_R
                · exact Or.inr ⟨x0, .nil, hx0R,
                    fun t ht => by
                      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht
                      subst ht; exact List.mem_cons_self ..,
                    fun t ht => by
                      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht
                      subst ht; exact hx0L,
                    fun t ht hne => by
                      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht
                      exact (hne ht).elim⟩
                · rcases ihq hy with ⟨z, q1, q2, hzL, hsub2, hle2⟩ |
                    ⟨v', q1, hv'R, hsub1, hnoL1, hnoR1⟩
                  · exact Or.inl ⟨z, .cons h01 q1, q2, hzL,
                      fun t ht => List.mem_cons_of_mem _ (hsub2 t ht), by simp; wr_omega⟩
                  · exact Or.inr ⟨v', .cons h01 q1, hv'R,
                      fun t ht => by
                        rcases List.mem_cons.mp ht with rfl | ht'
                        · exact List.mem_cons_self ..
                        · exact List.mem_cons_of_mem _ (hsub1 t ht'),
                      fun t ht => by
                        rcases List.mem_cons.mp ht with rfl | ht'
                        · exact hx0L
                        · exact hnoL1 t ht',
                      fun t ht hne => by
                        rcases List.mem_cons.mp ht with rfl | ht'
                        · exact hx0R
                        · exact hnoR1 t ht' hne⟩
          rcases hfirst rest hv with ⟨z, _, q2, hzL, hsub2, hle2⟩ |
            ⟨v', q1, hv'R, hsub1, hnoL1, hnoR1⟩
          · -- `q2` starts at `z ∈ V_L` and has strictly smaller length than `cons hab rest`!
            obtain ⟨u', v', w, hu', hv', hsubw, hnoL, hnoR⟩ :=
              ih q2.length (by simp [← hlen]; wr_omega) hzL hv q2 rfl
            exact ⟨u', v', w, hu', hv', fun x hx => List.mem_cons_of_mem _ (hsub2 x (hsubw x hx)),
              hnoL, hnoR⟩
          · -- `cons hab q1` goes from `u ∈ V_L` to `v' ∈ V_R` with interior avoiding `V_L ∪ V_R`!
            refine ⟨u, v', .cons hab q1, hu, hv'R,
              fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem _ (hsub1 x hx'),
              fun x hx hxa => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact (hxa rfl).elim
                · exact hnoL1 x hx',
              fun x hx hxv => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact Finset.disjoint_left.mp hdisj hu
                · exact hnoR1 x hx' hxv⟩

/-- **Separate the two openings from a given separator** (Lemma 10.8). This is
`separateOpenings_menger` (`DiskSplitPrep.lean`) with the separator `Z` of `B_L` and `B_R` given
(the flow finds it), and with its proof. If `Z` has fewer than `k` vertices, then
`Z₂ = Z ∩ (V_J \ (V_L ∪ V_R))` separates `V_L` and `V_R` in `G[V_J]`, provided
`V_J ⊆ V_all` contains `k` pairwise disjoint connected inner cycles `L i` and `k` pairwise disjoint
connected inner cycles `R i` that every minimal `(V_L, V_R)`-walk in `G[V_J]` must meet, together
with `k` pairwise disjoint blue-leg walks from `B_L` (and from `B_R`) meeting every `L i` (and
every `R i`). -/
theorem separateOpenings_of_sep {G : Graph} {V_all V_J V_L V_R B_L B_R : Finset ℕ} {k : ℕ}
    (hVJ_sub : V_J ⊆ V_all) (hLR_disj : Disjoint V_L V_R)
    (L R : Fin k → Finset ℕ)
    (hL_sub : ∀ i, L i ⊆ V_J) (hR_sub : ∀ i, R i ⊆ V_J)
    (hL_disj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (hR_disj : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hL_conn : ∀ i, (G.adj.induce (L i : Set ℕ)).Connected)
    (hR_conn : ∀ i, (G.adj.induce (R i : Set ℕ)).Connected)
    -- `k` pairwise disjoint left blue legs (each a subset of `V_all` connected to `B_L` and meeting
    -- every `L i`):
    (legL legR : Fin k → Finset ℕ)
    (hlegL_sub : ∀ j, legL j ⊆ V_all) (hlegR_sub : ∀ j, legR j ⊆ V_all)
    (hlegL_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (legL j₁) (legL j₂))
    (hlegR_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (legR j₁) (legR j₂))
    (hlegL_conn : ∀ j, (G.adj.induce (legL j : Set ℕ)).Connected)
    (hlegR_conn : ∀ j, (G.adj.induce (legR j : Set ℕ)).Connected)
    (hlegL_end : ∀ j, ∃ b ∈ B_L, b ∈ legL j)
    (hlegR_end : ∀ j, ∃ b ∈ B_R, b ∈ legR j)
    (hlegL_hit : ∀ j i, ∃ x ∈ legL j, x ∈ L i)
    (hlegR_hit : ∀ j i, ∃ x ∈ legR j, x ∈ R i)
    -- Every minimal `(V_L, V_R)`-walk in `G[V_J]` (interior off `V_L ∪ V_R`) hits every `L i` and
    -- `R i` strictly internally:
    (hmin_hit : ∀ (u' v' : ℕ) (w : G.adj.Walk u' v'),
      u' ∈ V_L → v' ∈ V_R → (∀ x ∈ w.support, x ∈ V_J) →
      (∀ x ∈ w.support, x ≠ u' → x ∉ V_L) →
      (∀ x ∈ w.support, x ≠ v' → x ∉ V_R) →
      (∀ i : Fin k, ∃ x ∈ w.support, x ≠ u' ∧ x ≠ v' ∧ x ∈ L i) ∧
      (∀ i : Fin k, ∃ x ∈ w.support, x ≠ u' ∧ x ≠ v' ∧ x ∈ R i))
    (Z : Finset ℕ) (hZ_sep : G.IsSeparatorIn V_all B_L B_R Z) (hZ_card : Z.card < k) :
    (Z ∩ (V_J \ (V_L ∪ V_R))).card < k ∧ Z ∩ (V_J \ (V_L ∪ V_R)) ⊆ V_J \ (V_L ∪ V_R) ∧
      G.IsSeparatorIn V_J V_L V_R (Z ∩ (V_J \ (V_L ∪ V_R))) := by
  classical
  let Z₂ : Finset ℕ := Z ∩ (V_J \ (V_L ∪ V_R))
  have hZ2_sub : Z₂ ⊆ V_J \ (V_L ∪ V_R) := Finset.inter_subset_right
  have hZ2_card : Z₂.card < k :=
    lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left) hZ_card
  refine ⟨hZ2_card, hZ2_sub, hZ2_sub.trans Finset.sdiff_subset, ?_⟩
  intro u hu v hv p _ hpV
  by_contra hmiss
  push Not at hmiss
  -- Trim `p` to a minimal `(V_L, V_R)`-walk `w` and simplify to a simple path `wp = w.toPath.1`!
  obtain ⟨u', v', w, hu', hv', hw_sub, hw_noL, hw_noR⟩ := l108TrimWalk hLR_disj hu hv p
  let wp := w.toPath.1
  have hwp_p : wp.IsPath := w.toPath.2
  have hwp_sub : ∀ x ∈ wp.support, x ∈ p.support := fun x hx =>
    hw_sub x (w.support_toPath_subset_support hx)
  have hwp_V : ∀ x ∈ wp.support, x ∈ V_J := fun x hx => hpV x (hwp_sub x hx)
  have hwp_noL : ∀ x ∈ wp.support, x ≠ u' → x ∉ V_L := fun x hx =>
    hw_noL x (w.support_toPath_subset_support hx)
  have hwp_noR : ∀ x ∈ wp.support, x ≠ v' → x ∉ V_R := fun x hx =>
    hw_noR x (w.support_toPath_subset_support hx)
  have hwp_int_notZ : ∀ x ∈ wp.support, x ≠ u' → x ≠ v' → x ∉ Z := fun x hx hxu hxv hxZ => by
    have hxZ2 : x ∈ Z₂ := Finset.mem_inter.mpr ⟨hxZ, Finset.mem_sdiff.mpr ⟨hwp_V x hx, by
      simp [hwp_noL x hx hxu, hwp_noR x hx hxv]⟩⟩
    exact hmiss x (hwp_sub x hx) hxZ2
  -- Since `Z.card < k`, find an intact cycle `iL`, intact cycle `iR`, intact leg `jL`, intact leg
  -- `jR`!
  have hpigeon : ∀ (F : Fin k → Finset ℕ), (∀ a b, a ≠ b → Disjoint (F a) (F b)) →
      ∃ i : Fin k, Disjoint (F i) Z := by
    intro F hFdisj
    by_contra hall; push Not at hall
    have hhit : ∀ i : Fin k, ∃ z ∈ Z, z ∈ F i := fun i => by
      have hnd := hall i; rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨z, hzF, hzZ⟩ := hnd; exact ⟨z, hzZ, hzF⟩
    choose f hfZ hfF using hhit
    have hinj : Function.Injective (fun i : Fin k => (⟨f i, hfZ i⟩ : Z)) := fun a b hab => by
      by_contra hne
      have hfeq : f a = f b := congrArg Subtype.val hab
      exact Finset.disjoint_left.mp (hFdisj a b hne) (hfF a) (hfeq ▸ hfF b)
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard; wr_omega
  obtain ⟨iL, hiL_disj⟩ := hpigeon L hL_disj
  obtain ⟨iR, hiR_disj⟩ := hpigeon R hR_disj
  obtain ⟨jL, hjL_disj⟩ := hpigeon legL hlegL_disj
  obtain ⟨jR, hjR_disj⟩ := hpigeon legR hlegR_disj
  -- Stitch `bL → (legL jL) → xL_hit → (L iL) → xL_w → (interior of wp) → xR_w → (R iR) → xR_hit →
  -- (legR jR) → bR`!
  obtain ⟨hL_hits, hR_hits⟩ := hmin_hit u' v' wp hu' hv' hwp_V hwp_noL hwp_noR
  obtain ⟨xLw, hxLw_supp, hxLw_neu, hxLw_nev, hxLw_L⟩ := hL_hits iL
  obtain ⟨xRw, hxRw_supp, hxRw_neu, hxRw_nev, hxRw_R⟩ := hR_hits iR
  obtain ⟨bL, hbL_B, hbL_leg⟩ := hlegL_end jL
  obtain ⟨bR, hbR_B, hbR_leg⟩ := hlegR_end jR
  obtain ⟨xLh, hxLh_leg, hxLh_L⟩ := hlegL_hit jL iL
  obtain ⟨xRh, hxRh_leg, hxRh_R⟩ := hlegR_hit jR iR
  -- Helper: extract a walk in `G` staying inside `S` from `(G.adj.induce S).Connected`.
  have hconn_walk : ∀ {S : Finset ℕ}, (G.adj.induce (S : Set ℕ)).Connected →
      ∀ {a b : ℕ}, a ∈ S → b ∈ S → ∃ q : G.adj.Walk a b, ∀ t ∈ q.support, t ∈ S := by
    intro S hS a b ha hb
    obtain ⟨q0⟩ := hS.preconnected ⟨a, ha⟩ ⟨b, hb⟩
    let hom : G.adj.induce (S : Set ℕ) →g G.adj := ⟨Subtype.val, fun h => h⟩
    refine ⟨q0.map hom, fun t ht => ?_⟩
    rw [SimpleGraph.Walk.support_map, List.mem_map] at ht
    obtain ⟨x, _, rfl⟩ := ht; exact x.2
  obtain ⟨q1, hq1⟩ := hconn_walk (hlegL_conn jL) hbL_leg hxLh_leg
  obtain ⟨q2, hq2⟩ := hconn_walk (hL_conn iL) hxLh_L hxLw_L
  obtain ⟨q4, hq4⟩ := hconn_walk (hR_conn iR) hxRw_R hxRh_R
  obtain ⟨q5, hq5⟩ := hconn_walk (hlegR_conn jR) hxRh_leg hbR_leg
  -- Because `wp` is a simple path (`hwp_p`), any sub-walk between two internal vertices `xLw, xRw ∈
  -- wp.support \ {u', v'}`
  -- avoids both endpoints `u'` and `v'`!
  have hsub_internal : ∀ {a b : ℕ} (ha : a ∈ wp.support) (hb : b ∈ wp.support),
      a ≠ u' → a ≠ v' → b ≠ u' → b ≠ v' →
      ∃ q3 : G.adj.Walk a b, ∀ t ∈ q3.support, t ∈ wp.support ∧ t ≠ u' ∧ t ≠ v' := by
    intro a b ha hb hau hav hbu hbv
    -- Induct on `wp.IsPath`: dropping `u'` (head) and `v'` (last) leaves a path `wp_mid` containing
    -- both `a` and `b`!
    have hsplit : ∀ {x y : ℕ} (q : G.adj.Walk x y), q.IsPath →
        ∀ {a b : ℕ}, a ∈ q.support → b ∈ q.support → a ≠ x → a ≠ y → b ≠ x → b ≠ y →
        ∃ r : G.adj.Walk a b, ∀ t ∈ r.support, t ∈ q.support ∧ t ≠ x ∧ t ≠ y := by
      intro x y q hqp a b ha hb hax hay hbx hby
      have hnd := hqp.support_nodup
      have hsupp_eq :
          q.support = (q.takeUntil a ha).support ++ (q.dropUntil a ha).support.tail := by
        have h1 := congrArg SimpleGraph.Walk.support (q.take_spec ha)
        rw [SimpleGraph.Walk.support_append] at h1; exact h1.symm
      have hnodup_app : ((q.takeUntil a ha).support ++ (q.dropUntil a ha).support.tail).Nodup :=
        hsupp_eq ▸ hnd
      have hdisj_ht : ∀ t ∈ (q.takeUntil a ha).support, t ∉ (q.dropUntil a ha).support.tail :=
        fun t ht1 ht2 => (List.nodup_append.mp hnodup_app).2.2 t ht1 t ht2 rfl
      have hcons_mem : ∀ {p0 p1 : ℕ} (w0 : G.adj.Walk p0 p1) (t : ℕ),
          t ∈ w0.support → t = p0 ∨ t ∈ w0.support.tail := by
        intro p0 p1 w0 t ht
        cases w0 with
        | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ht; exact Or.inl ht
        | cons _ _ =>
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ht
          rcases ht with rfl | htl; exact Or.inl rfl; exact Or.inr htl
      have hx_in_take : x ∈ (q.takeUntil a ha).support := (q.takeUntil a ha).start_mem_support
      have hx_not_drop : x ∉ (q.dropUntil a ha).support := fun hx => by
        rcases hcons_mem (q.dropUntil a ha) x hx with heq | htail
        · exact hax heq.symm
        · exact hdisj_ht x hx_in_take htail
      have hy_not_take : y ∉ (q.takeUntil a ha).support := fun hy => by
        rcases hcons_mem (q.dropUntil a ha) y (q.dropUntil a ha).end_mem_support with heq | htail
        · exact hay heq.symm
        · exact hdisj_ht y hy htail
      by_cases hb_drop : b ∈ (q.dropUntil a ha).support
      · let r := (q.dropUntil a ha).takeUntil b hb_drop
        have hr_sub_d : ∀ t ∈ r.support, t ∈ (q.dropUntil a ha).support :=
          fun t ht => (q.dropUntil a ha).support_takeUntil_subset_support hb_drop ht
        have hr_sub_q : ∀ t ∈ r.support, t ∈ q.support :=
          fun t ht => q.support_dropUntil_subset_support ha (hr_sub_d t ht)
        have hy_not_r : y ∉ r.support := fun hy => by
          have hd_p : (q.dropUntil a ha).IsPath := hqp.dropUntil ha
          have hd_eq : (q.dropUntil a ha).support =
              r.support ++ ((q.dropUntil a ha).dropUntil b hb_drop).support.tail := by
            have h1 := congrArg SimpleGraph.Walk.support ((q.dropUntil a ha).take_spec hb_drop)
            rw [SimpleGraph.Walk.support_append] at h1; exact h1.symm
          have hnd_d := hd_eq ▸ hd_p.support_nodup
          have hdisj_r := (List.nodup_append.mp hnd_d).2.2
          rcases hcons_mem ((q.dropUntil a ha).dropUntil b hb_drop) y
            ((q.dropUntil a ha).dropUntil b hb_drop).end_mem_support with heq | htl
          · exact hby heq.symm
          · exact hdisj_r y hy y htl rfl
        exact ⟨r, fun t ht => ⟨hr_sub_q t ht, fun htx => hx_not_drop (htx ▸ hr_sub_d t ht),
          fun hty => hy_not_r (hty ▸ ht)⟩⟩
      · have hb_take : b ∈ (q.takeUntil a ha).support := by
          rw [hsupp_eq, List.mem_append] at hb
          rcases hb with h1 | h2
          · exact h1
          · exact (hb_drop (List.mem_of_mem_tail h2)).elim
        let r0 := (q.takeUntil a ha).dropUntil b hb_take
        have hr0_sub_t : ∀ t ∈ r0.support, t ∈ (q.takeUntil a ha).support :=
          fun t ht => (q.takeUntil a ha).support_dropUntil_subset_support hb_take ht
        have hr0_sub_q : ∀ t ∈ r0.support, t ∈ q.support :=
          fun t ht => q.support_takeUntil_subset_support ha (hr0_sub_t t ht)
        have hx_not_r0 : x ∉ r0.support := fun hx => by
          have ht_p : (q.takeUntil a ha).IsPath := hqp.takeUntil ha
          have ht_eq : (q.takeUntil a ha).support =
              ((q.takeUntil a ha).takeUntil b hb_take).support ++ r0.support.tail := by
            have h1 := congrArg SimpleGraph.Walk.support ((q.takeUntil a ha).take_spec hb_take)
            rw [SimpleGraph.Walk.support_append] at h1; exact h1.symm
          have hnd_t := ht_eq ▸ ht_p.support_nodup
          have hdisj_t := (List.nodup_append.mp hnd_t).2.2
          rcases hcons_mem r0 x hx with heq | htl
          · exact hbx heq.symm
          · exact hdisj_t x ((q.takeUntil a ha).takeUntil b hb_take).start_mem_support x htl rfl
        refine ⟨r0.reverse, fun t ht => ?_⟩
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at ht
        exact ⟨hr0_sub_q t ht, fun htx => hx_not_r0 (htx ▸ ht),
          fun hty => hy_not_take (hty ▸ hr0_sub_t t ht)⟩
    exact hsplit wp hwp_p ha hb hau hav hbu hbv
  obtain ⟨q3, hq3⟩ := hsub_internal hxLw_supp hxRw_supp hxLw_neu hxLw_nev hxRw_neu hxRw_nev
  let q_full : G.adj.Walk bL bR := q1.append (q2.append (q3.append (q4.append q5)))
  have hmem_app : ∀ {a b c : ℕ} (w₁ : G.adj.Walk a b) (w₂ : G.adj.Walk b c) (t : ℕ),
      t ∈ (w₁.append w₂).support → t ∈ w₁.support ∨ t ∈ w₂.support := fun w₁ w₂ t ht => by
    rw [SimpleGraph.Walk.support_append, List.mem_append] at ht
    rcases ht with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (List.mem_of_mem_tail h2)
  have hq_full_V : ∀ t ∈ q_full.support, t ∈ V_all := fun t ht => by
    rcases hmem_app _ _ t ht with h1 | ht1
    · exact hlegL_sub jL (hq1 t h1)
    · rcases hmem_app _ _ t ht1 with h2 | ht2
      · exact hVJ_sub (hL_sub iL (hq2 t h2))
      · rcases hmem_app _ _ t ht2 with h3 | ht3
        · exact hVJ_sub (hwp_V t (hq3 t h3).1)
        · rcases hmem_app _ _ t ht3 with h4 | h5
          · exact hVJ_sub (hR_sub iR (hq4 t h4))
          · exact hlegR_sub jR (hq5 t h5)
  have hq_full_notZ : ∀ t ∈ q_full.support, t ∉ Z := fun t ht => by
    rcases hmem_app _ _ t ht with h1 | ht1
    · exact Finset.disjoint_left.mp hjL_disj (hq1 t h1)
    · rcases hmem_app _ _ t ht1 with h2 | ht2
      · exact Finset.disjoint_left.mp hiL_disj (hq2 t h2)
      · rcases hmem_app _ _ t ht2 with h3 | ht3
        · exact hwp_int_notZ t (hq3 t h3).1 (hq3 t h3).2.1 (hq3 t h3).2.2
        · rcases hmem_app _ _ t ht3 with h4 | h5
          · exact Finset.disjoint_left.mp hiR_disj (hq4 t h4)
          · exact Finset.disjoint_left.mp hjR_disj (hq5 t h5)
  obtain ⟨z, hz_supp, hzZ⟩ :=
    (Graph.isSeparatorIn_iff_walk.mp hZ_sep).2 bL hbL_B bR hbR_B q_full hq_full_V
  exact hq_full_notZ z hz_supp hzZ


end SeparateOpenings

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}

namespace Drawn

variable (dr : I.Drawn D)

/-- **The separation from a cut of the flow**: if `Z` separates the blue ends of
the two gaps in the network with fewer than `k = 2B - 1` vertices, then the part of `Z` in the
inner region at level `x`, off both boundary cycles `D_x`, separates the two boundary cycles in the
region. The proof is that of `exists_sep`, with the given cut in place of the cut of Menger's
theorem. -/
theorem sep_of_cut (hBx : 2 * B + 2 ≤ x) {Z : Finset ℕ}
    (hZ : dr.net.IsSeparatorIn dr.VallF (blueEnds I 0) (blueEnds I 1) Z)
    (hc : Z.card < 2 * B - 1) :
    (Z ∩ (dr.VJF \ (dr.rimF opL ∪ dr.rimF opR))).card < 2 * B - 1 ∧
      Z ∩ (dr.VJF \ (dr.rimF opL ∪ dr.rimF opR)) ⊆ dr.VJF \ (dr.rimF opL ∪ dr.rimF opR) ∧
      dr.net.IsSeparatorIn dr.VJF (dr.rimF opL) (dr.rimF opR)
        (Z ∩ (dr.VJF \ (dr.rimF opL ∪ dr.rimF opR))) := by
  classical
  have hlay : ∀ i, lay hBx i < I.lvx := lay_lt hBx
  -- the legs, as legs of `Fin x`
  let jx : Fin (2 * B - 1) → Fin x := fun j => ⟨j.1, by have := j.2; wr_omega⟩
  have hjx : Function.Injective jx := fun a b h => Fin.ext (by simpa [jx] using congrArg Fin.val h)
  have hInsideJ : ∀ o (i : Fin (3 * x + 2)), i ≤ I.lvx → ∀ v,
      v ∈ (dr.pic.Dcyc o i).verts → v ∈ dr.VJF := fun o i hi v hv =>
    dr.mem_VJF.mpr ((dr.mem_regionV_x).mpr
      (Or.inr ⟨o, dr.pic.inside_le hi (dr.pic.Dcyc_sub_inside hv)⟩))
  have hLdisj : ∀ o (i j : Fin (2 * B - 1)), i ≠ j →
      Disjoint (dr.pic.Dcyc o (lay hBx i)).verts.toFinset
        (dr.pic.Dcyc o (lay hBx j)).verts.toFinset := by
    intro o i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    rw [List.mem_toFinset] at hvi hvj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact dr.pic.not_Dcyc_of_lt (show lay hBx i < lay hBx j from
        show i.1 + 2 < j.1 + 2 by wr_omega) (dr.pic.Dcyc_sub_inside hvi) hvj
    · exact dr.pic.not_Dcyc_of_lt (show lay hBx j < lay hBx i from
        show j.1 + 2 < i.1 + 2 by wr_omega) (dr.pic.Dcyc_sub_inside hvj) hvi
  have hLconn : ∀ o (i : Fin (2 * B - 1)),
      (dr.net.adj.induce ((dr.pic.Dcyc o (lay hBx i)).verts.toFinset : Set ℕ)).Connected := by
    intro o i
    rw [List.coe_toFinset]
    exact Cycle.connected_keepEdges (dr.pic.Dcyc_cycle o _).1 fun e he =>
      Or.inl ((dr.mem_regionE_x).mpr (Or.inr ⟨o, dr.pic.inside_le_edges (le_of_lt (hlay i))
        ((dr.pic.Dcyc_in_inside o _).2 e he)⟩))
  have hlegdisj : ∀ o : Fin BandKind.planar.openings, ∀ j₁ j₂ : Fin (2 * B - 1), j₁ ≠ j₂ →
      Disjoint (dr.blueLegPath o (jx j₁)).verts.toFinset
        (dr.blueLegPath o (jx j₂)).verts.toFinset := by
    intro o j₁ j₂ hj
    rw [Finset.disjoint_left]
    intro v h1 h2
    rw [List.mem_toFinset] at h1 h2
    exact blue_disj (fun e => hj (hjx (blueLeg_injective (I := I) o.1 e))) (dr.blueLegPath_sub h1)
      (dr.blueLegPath_sub h2)
  have hlegconn : ∀ o (j : Fin (2 * B - 1)),
      (dr.net.adj.induce ((dr.blueLegPath o (jx j)).verts.toFinset : Set ℕ)).Connected := by
    intro o j
    rw [List.coe_toFinset]
    exact Path.connected_keepEdges (dr.blueLegPath_isPath o _) fun e he => dr.blueLegPath_netE he
  have hleghit : ∀ o (j i : Fin (2 * B - 1)), ∃ v ∈ (dr.blueLegPath o (jx j)).verts.toFinset,
      v ∈ (dr.pic.Dcyc o (lay hBx i)).verts.toFinset := by
    intro o j i
    obtain ⟨a, ha, hD, _⟩ := dr.pic.levels o (dr.blueK o (jx j)) (lay hBx i)
    exact ⟨_, List.mem_toFinset.mpr (dr.mem_blueLegPath_of ha), List.mem_toFinset.mpr hD⟩
  refine separateOpenings_of_sep (G := dr.net) (V_all := dr.VallF)
    (B_L := blueEnds I 0) (B_R := blueEnds I 1)
    (fun v hv => dr.mem_VallF.mpr (Or.inl (dr.mem_VJF.mp hv))) ?_
    (fun i => (dr.pic.Dcyc opL (lay hBx i)).verts.toFinset)
    (fun i => (dr.pic.Dcyc opR (lay hBx i)).verts.toFinset)
    (fun i v hv => hInsideJ _ _ (le_of_lt (hlay i)) v (List.mem_toFinset.mp hv))
    (fun i v hv => hInsideJ _ _ (le_of_lt (hlay i)) v (List.mem_toFinset.mp hv))
    (hLdisj opL) (hLdisj opR) (hLconn opL) (hLconn opR)
    (fun j => (dr.blueLegPath opL (jx j)).verts.toFinset)
    (fun j => (dr.blueLegPath opR (jx j)).verts.toFinset)
    (fun j v hv => dr.mem_VallF.mpr (dr.blueLegPath_netV (List.mem_toFinset.mp hv)))
    (fun j v hv => dr.mem_VallF.mpr (dr.blueLegPath_netV (List.mem_toFinset.mp hv)))
    (hlegdisj opL) (hlegdisj opR) (hlegconn opL) (hlegconn opR)
    (fun j => ⟨_, mem_blueEnds.mpr ⟨jx j, rfl⟩,
      List.mem_toFinset.mpr (dr.blueLegPath_first opL (jx j))⟩)
    (fun j => ⟨_, mem_blueEnds.mpr ⟨jx j, rfl⟩,
      List.mem_toFinset.mpr (dr.blueLegPath_first opR (jx j))⟩)
    (hleghit opL) (hleghit opR) ?_ Z hZ hc
  · rw [Finset.disjoint_left]
    intro v hL hR
    exact dr.pic.inside_disj opL_ne_opR (dr.pic.Dcyc_sub_inside (dr.mem_rimF.mp hL))
      (dr.pic.Dcyc_sub_inside (dr.mem_rimF.mp hR))
  · intro u' v' w hu' hv' hw _ _
    have hu'D := dr.mem_rimF.mp hu'
    have hv'D := dr.mem_rimF.mp hv'
    have hwJ : ∀ z ∈ w.support, z ∈ dr.pic.regionV x := fun z hz => dr.mem_VJF.mp (hw z hz)
    refine ⟨fun i => ?_, fun i => ?_⟩
    · obtain ⟨z, hz, h1, h2, h3⟩ := dr.walk_hits hBx opL i w hu'D
        (fun h => dr.pic.inside_disj opL_ne_opR h (dr.pic.Dcyc_sub_inside hv'D)) hwJ
      exact ⟨z, hz, h1, h2, List.mem_toFinset.mpr h3⟩
    · have hwJ' : ∀ z ∈ w.reverse.support, z ∈ dr.pic.regionV x := fun z hz =>
        hwJ z (by rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz; exact hz)
      obtain ⟨z, hz, h1, h2, h3⟩ := dr.walk_hits hBx opR i w.reverse hv'D
        (fun h => dr.pic.inside_disj opL_ne_opR (dr.pic.Dcyc_sub_inside hu'D) h) hwJ'
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
      exact ⟨z, hz, h2, h1, List.mem_toFinset.mpr h3⟩


/-- The separation `Sep` from a cut `Z` of the flow: `Z₂ = Z ∩ (V(J) \ (D_x^L ∪ D_x^R))`. -/
noncomputable def sepOfCut (hBx : 2 * B + 2 ≤ x) (Z : Finset ℕ)
    (hZ : dr.net.IsSeparatorIn dr.VallF (blueEnds I 0) (blueEnds I 1) Z)
    (hc : Z.card < 2 * B - 1) : dr.Sep :=
  ⟨Z ∩ (dr.VJF \ (dr.rimF opL ∪ dr.rimF opR)), (dr.sep_of_cut hBx hZ hc).1,
    (dr.sep_of_cut hBx hZ hc).2.1, (dr.sep_of_cut hBx hZ hc).2.2⟩

end Drawn

end SplitInput

end

end MinorDecomp

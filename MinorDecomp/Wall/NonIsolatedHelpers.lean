module

public import MinorDecomp.Wall.JumpElim
public import MinorDecomp.Wall.BlockSubtrans
public import MinorDecomp.Nest.KTW44
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Case 1 of `[GSW, Lemma 7.1]`: crossing pair from a non-isolated block

Given `D : OrthTransData` on `s ≥ 16` cycles (`r₀ = 15`), a vertex set `Z ⊆ CI_0.verts`, and a
clean block `[sk .. sk + w' + 39]` avoiding the bad set `𝒴` of `OrthTransData.jump_elim` whose
inner `w'`-path subtransaction `Q_k` (`L = sk + 20 .. R = sk + 20 + w' - 1`, `w' ≥ 2`) is **not**
isolated in `deleteVertsSociety S Z`, this file constructs two vertex-disjoint simple paths
`X1, X2 ⊆ CI_{15}` linking `(pO topL)[xLo 15] ↔ (pO botR)[yHi 15]` and
`(pO topR)[xLo 15] ↔ (pO botL)[yHi 15]` for `topL < topR`, `botL < botR` in `[L - 1 .. R + 1]`.

The proof works completely inside `CI_0` (then extends straight along `pO` to `C 15`):
1. Non-isolation in `deleteVertsSociety S Z` yields a `Z`-avoiding proper `S`-path `W_ext` from
   `a ∈ (X_k ∪ Y_k) \ {xs L, xs R, ys L, ys R}` to `v ∈ S.sites \ (X_k ∪ Y_k)` disjoint from
   `pO L ∪ pO R`.
2. Partitioning `(⋃_j D.innerHVerts j) \ (V(pO L) ∪ V(pO R))` into `InnerSide` (indices in
   `[L .. R]`, all outside `𝒴`) and `OuterSide` (indices `≤ L` or `≥ R`), `TracedMap.ktw_lemma_4_4`
   forces `W_ext` to contain a `Z`-avoiding `CI_0`-jump `J` internally avoiding
   `⋃_j D.innerHVerts j` from `uJ ∈ InnerSide` (`j₁ ∈ [L .. R]`, `j₁ ∉ 𝒴`) to `vJ ∈ OuterSide`.
3. By `D.jump_elim`, `|j₁ - j₂| ≤ 1`, forcing `j₁, j₂ ∈ {b - 1, b, b + 1}` for `b = L` or
   `b = R`, which routes `X2` across `X1 = pO b ∩ CI_{15}` inside `CI_{15}`.
-/

namespace MinorDecomp

namespace Wall

/-! ## Private list/path/walk helpers -/

public lemma path_verts_zero_ni {P : Path} (hne : P.verts ≠ []) :
    P.verts[0]'(List.length_pos_of_ne_nil hne) = P.first := by
  have h0 : ∀ (l : List ℕ) (hl : l ≠ []), l[0]'(List.length_pos_of_ne_nil hl) = l.headD 0 :=
    fun l hl => by cases l with | nil => exact (hl rfl).elim | cons _ _ => rfl
  exact h0 P.verts hne

public lemma path_verts_last_ni {P : Path} (hne : P.verts ≠ []) :
    P.verts[P.verts.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) = P.last := by
  have hgl : ∀ (l : List ℕ) (hl : l ≠ []), l.getLastD 0 = l.getLast hl := by
    intro l
    induction l with
    | nil => intro h; exact (h rfl).elim
    | cons a t ih =>
      intro _
      cases t with
      | nil => rfl
      | cons b t' => exact ih (List.cons_ne_nil b t')
  unfold Path.last
  rw [hgl P.verts hne, List.getLast_eq_getElem]

public lemma path_first_mem_ni {P : Path} (hne : P.verts ≠ []) : P.first ∈ P.verts := by
  rw [← path_verts_zero_ni hne]; exact List.getElem_mem _

public lemma path_last_mem_ni {P : Path} (hne : P.verts ≠ []) : P.last ∈ P.verts := by
  rw [← path_verts_last_ni hne]; exact List.getElem_mem _

public lemma path_adj_step_ni {G : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) (k : ℕ) (hk : k + 1 < P.verts.length) :
    G.adj.Adj (P.verts[k]'(by omega)) (P.verts[k + 1]'hk) := by
  have hke : k < P.edges.length := by have := hP.2.2.1; omega
  obtain ⟨hlt, _, hjo⟩ := hP.2.2.2.2 ⟨k, hke⟩
  have hne : P.verts[k]'(by omega) ≠ P.verts[k + 1]'hk := fun h => by
    have := (hP.2.1.getElem_inj_iff).mp h; omega
  rw [List.getD_eq_getElem P.verts 0 (n := k) (by omega), List.getD_eq_getElem P.verts 0 (n := k + 1) hk] at hjo
  exact ⟨hne, G.edge ⟨P.edges[k]'hke, hlt⟩, List.getElem_mem hlt, hjo⟩

public lemma cycle_adj_rot_ni {G : Graph} {C : Cycle} (hC : C.IsCycleIn G)
    (hL2 : 2 ≤ C.verts.length) (rot k : ℕ) :
    G.adj.Adj ((C.verts.rotate rot)[k % C.verts.length]'(by rw [List.length_rotate]; exact Nat.mod_lt _ (by omega)))
      ((C.verts.rotate rot)[(k + 1) % C.verts.length]'(by rw [List.length_rotate]; exact Nat.mod_lt _ (by omega))) := by
  rw [List.getElem_rotate, List.getElem_rotate]
  have hlen : C.verts.length = C.edges.length := hC.2.1.symm
  let idx := (k % C.verts.length + rot) % C.verts.length
  have hidx_lt : idx < C.edges.length := by rw [← hlen]; exact Nat.mod_lt _ (by omega)
  obtain ⟨hlt, hjo⟩ := hC.2.2.2.2.2 ⟨idx, hidx_lt⟩
  have h1 : C.verts.getD idx 0 = C.verts[idx]'(Nat.mod_lt _ (by omega)) := List.getD_eq_getElem _ _ _
  have h2 : C.verts.getD ((idx + 1) % C.verts.length) 0 =
      C.verts[(idx + 1) % C.verts.length]'(Nat.mod_lt _ (by omega)) := List.getD_eq_getElem _ _ _
  have hnext : (idx + 1) % C.verts.length = ((k + 1) % C.verts.length + rot) % C.verts.length := by
    dsimp only [idx]
    calc ((k % C.verts.length + rot) % C.verts.length + 1) % C.verts.length
        = (k % C.verts.length + rot + 1) % C.verts.length := Nat.mod_add_mod _ _ _
      _ = (k % C.verts.length + (rot + 1)) % C.verts.length := by rw [Nat.add_assoc]
      _ = (k + (rot + 1)) % C.verts.length := Nat.mod_add_mod _ _ _
      _ = (k + 1 + rot) % C.verts.length := by congr 1; omega
      _ = ((k + 1) % C.verts.length + rot) % C.verts.length := (Nat.mod_add_mod _ _ _).symm
  have hne : C.verts[idx]'(Nat.mod_lt _ (by omega)) ≠
      C.verts[(idx + 1) % C.verts.length]'(Nat.mod_lt _ (by omega)) := by
    intro heq
    have hidx_eq := (hC.2.2.1.getElem_inj_iff).mp heq
    have hidx_b : idx < C.verts.length := Nat.mod_lt _ (by omega)
    by_cases hlast : idx + 1 < C.verts.length
    · rw [Nat.mod_eq_of_lt hlast] at hidx_eq; omega
    · have : idx + 1 = C.verts.length := by omega
      rw [this, Nat.mod_self] at hidx_eq; omega
  rw [h1, h2] at hjo
  refine ⟨by simpa only [hnext] using hne, G.edge ⟨C.edges[idx]'hidx_lt, hlt⟩, List.getElem_mem hlt, ?_⟩
  change Joins (G.edge ⟨C.edges[idx]'hidx_lt, hlt⟩) (C.verts[idx]'(Nat.mod_lt _ (by omega))) _
  simpa only [hnext, Fin.getElem_fin] using hjo

public lemma mem_pathInner_iff_ni {α : Type*} [DecidableEq α] {J : List α} (hnd : J.Nodup)
    {u v : α} (hh : J.head? = some u) (ht : J.getLast? = some v) (x : α) :
    x ∈ pathInner J ↔ x ∈ J ∧ x ≠ u ∧ x ≠ v := by
  unfold pathInner
  have hne : J ≠ [] := by intro h; rw [h] at hh; simp at hh
  have h0 : J[0]'(List.length_pos_of_ne_nil hne) = u := by
    rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero] at hh; exact Option.some.inj hh
  have hl : J[J.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) = v := by
    rw [List.getLast?_eq_getLast_of_ne_nil hne, List.getLast_eq_getElem] at ht; exact Option.some.inj ht
  constructor
  · intro hx
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    rw [List.length_dropLast, List.length_tail] at hi
    rw [List.getElem_dropLast, List.getElem_tail]
    have hlt : i + 1 < J.length := by omega
    refine ⟨List.getElem_mem hlt, ?_, ?_⟩
    · intro heq; rw [← h0] at heq; have := (hnd.getElem_inj_iff).mp heq; omega
    · intro heq; rw [← hl] at heq; have := (hnd.getElem_inj_iff).mp heq; omega
  · rintro ⟨hx, hxu, hxv⟩
    rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => hxu (by subst h; exact h0)
    have hkl : k + 1 < J.length := by
      by_contra hge
      exact hxv (by rw [← hl]; congr 1; omega)
    rw [List.mem_iff_getElem]
    refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
    rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega

public lemma isSimplePath_reverse_ni {G : SimpleGraph ℕ} {L : List ℕ}
    (h : IsSimplePath G L) : IsSimplePath G L.reverse := by
  refine ⟨by simpa using h.1, List.nodup_reverse.mpr h.2.1, fun k hk => ?_⟩
  rw [List.length_reverse] at hk
  rw [List.getElem_reverse, List.getElem_reverse]
  have h1 : L.length - 1 - (k + 1) + 1 = L.length - 1 - k := by omega
  have hadj : G.Adj (L[L.length - 1 - (k + 1)]'(by omega)) (L[L.length - 1 - k]'(by omega)) := by
    simpa only [h1] using h.2.2 (L.length - 1 - (k + 1)) (by omega)
  exact hadj.symm

public lemma simplePath_splice_ni {G : SimpleGraph ℕ} {P Q : List ℕ} {m : ℕ}
    (hP : IsSimplePath G P) (hQ : IsSimplePath G Q)
    (hPt : P.getLast? = some m) (hQh : Q.head? = some m)
    (hinter : ∀ x ∈ P, x ∈ Q → x = m) :
    IsSimplePath G (P ++ Q.tail) ∧
    (P ++ Q.tail).head? = P.head? ∧
    (P ++ Q.tail).getLast? = Q.getLast? ∧
    ∀ x, x ∈ P ++ Q.tail ↔ x ∈ P ∨ x ∈ Q := by
  cases hQeq : Q with
  | nil => rw [hQeq] at hQh; simp at hQh
  | cons q0 qs =>
    rw [hQeq] at hQh hQ hinter
    have hq0 : q0 = m := Option.some.inj hQh
    subst q0
    have hneP : P ≠ [] := hP.1
    have hPlast : P[P.length - 1]'(by have := List.length_pos_of_ne_nil hneP; omega) = m := by
      rw [List.getLast?_eq_getLast_of_ne_nil hneP, List.getLast_eq_getElem] at hPt
      exact Option.some.inj hPt
    have hmP : m ∈ P := hPlast ▸ List.getElem_mem _
    obtain ⟨hmqs, hnd_qs⟩ := List.nodup_cons.mp hQ.2.1
    have hdisj : ∀ x ∈ P, x ∉ qs := fun x hxP hxqs =>
      hmqs ((hinter x hxP (List.mem_cons_of_mem _ hxqs)) ▸ hxqs)
    refine ⟨⟨List.append_ne_nil_of_left_ne_nil hneP _,
      List.nodup_append.mpr ⟨hP.2.1, hnd_qs, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩, ?_⟩,
      by simp [List.head?_append_of_ne_nil _ hneP], ?_, fun x => ?_⟩
    · intro k hk
      simp only [List.tail_cons, List.length_append] at hk
      by_cases h1 : k + 1 < P.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact hP.2.2 k h1
      · by_cases h2 : k + 1 = P.length
        · have hkP : k = P.length - 1 := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have h0 : k + 1 - P.length = 0 := by omega
          have heq1 : P[k]'(by omega) = m := by rw [← hPlast]; congr 1
          rw [heq1]; simp only [h0, List.tail_cons]
          exact hQ.2.2 0 (by simp; omega)
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have hidx : k + 1 - P.length = (k - P.length) + 1 := by omega
          have hstep := hQ.2.2 (k - P.length + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at hstep
          simpa only [List.tail_cons, hidx] using hstep
    · cases qs with
      | nil => simp [hPt]
      | cons b bs => simp [List.getLast?_append_of_ne_nil P (List.cons_ne_nil b bs)]
    · simp only [List.tail_cons, List.mem_append, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hmP
        · exact Or.inr h

public lemma shortcut_walk_list {G : SimpleGraph ℕ} :
    ∀ (W : List ℕ), W ≠ [] →
      (∀ k (hk : k + 1 < W.length), G.Adj (W[k]'(by omega)) (W[k + 1]'hk)) →
      ∃ L : List ℕ, IsSimplePath G L ∧ L.head? = W.head? ∧ L.getLast? = W.getLast? ∧
        (∀ x ∈ L, x ∈ W) ∧
        (∀ k (hk : k + 1 < L.length), ∃ (j : ℕ) (hj : j + 1 < W.length),
          L[k]'(by omega) = W[j]'(by omega) ∧ L[k + 1]'hk = W[j + 1]'hj) := by
  have haux : ∀ (n : ℕ) (W : List ℕ), W.length = n → W ≠ [] →
      (∀ k (hk : k + 1 < W.length), G.Adj (W[k]'(by omega)) (W[k + 1]'hk)) →
      ∃ L : List ℕ, IsSimplePath G L ∧ L.head? = W.head? ∧ L.getLast? = W.getLast? ∧
        (∀ x ∈ L, x ∈ W) ∧
        (∀ k (hk : k + 1 < L.length), ∃ (j : ℕ) (hj : j + 1 < W.length),
          L[k]'(by omega) = W[j]'(by omega) ∧ L[k + 1]'hk = W[j + 1]'hj) := by
    intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hlen hne hadj
    by_cases hnd : W.Nodup
    · exact ⟨W, ⟨hne, hnd, hadj⟩, rfl, rfl, fun _ h => h, fun k hk => ⟨k, hk, rfl, rfl⟩⟩
    · have hdup : ∃ (a b : ℕ) (ha : a < W.length) (hb : b < W.length), a < b ∧ W[a]'ha = W[b]'hb := by
        by_contra hno; push Not at hno
        apply hnd; rw [List.nodup_iff_injective_getElem]
        intro ⟨a, ha⟩ ⟨b, hb⟩ hab
        rcases lt_trichotomy a b with h | rfl | h
        · exact (hno a b ha hb h hab).elim
        · rfl
        · exact (hno b a hb ha h hab.symm).elim
      rcases hdup with ⟨a, b, ha, hb, hab, heq⟩
      let W' : List ℕ := W.take (a + 1) ++ W.drop (b + 1)
      have hW'_len : W'.length = W.length - (b - a) := by
        simp [W', List.length_take, List.length_drop]; omega
      have hW'_ne : W' ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hW'_hd : W'.head? = W.head? := by
        cases W with | nil => exact (hne rfl).elim | cons x xs => simp [W']
      have hW'_tl : W'.getLast? = W.getLast? := by
        by_cases hbl : b + 1 < W.length
        · have hdne : W.drop (b + 1) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
          rw [List.getLast?_append_of_ne_nil _ hdne, List.getLast?_eq_getLast_of_ne_nil hdne,
              List.getLast?_eq_getLast_of_ne_nil hne, List.getLast_eq_getElem, List.getLast_eq_getElem]
          simp only [List.length_drop, List.getElem_drop]; congr 2; omega
        · have hbe : b = W.length - 1 := by omega
          have hdnil : W.drop (b + 1) = [] := List.drop_eq_nil_of_le (by omega)
          have htne : W.take (a + 1) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
          simp only [W', hdnil, List.append_nil]
          rw [List.getLast?_eq_getLast_of_ne_nil htne, List.getLast?_eq_getLast_of_ne_nil hne,
              List.getLast_eq_getElem, List.getLast_eq_getElem]
          simp only [List.length_take, List.getElem_take]
          have h1 : min (a + 1) W.length - 1 = a := by omega
          congr 1; simp only [h1]; rw [heq]; congr 1
      have hW'_sub : ∀ x ∈ W', x ∈ W := fun x hx => by
        simp only [W', List.mem_append] at hx
        rcases hx with h1 | h2
        · exact List.mem_of_mem_take h1
        · exact List.mem_of_mem_drop h2
      have hW'_step : ∀ k (hk : k + 1 < W'.length), ∃ (j : ℕ) (hj : j + 1 < W.length),
          W'[k]'(by omega) = W[j]'(by omega) ∧ W'[k + 1]'hk = W[j + 1]'hj := by
        intro k hk
        have htlen : (W.take (a + 1)).length = a + 1 := by simp; omega
        by_cases h1 : k + 1 < a + 1
        · refine ⟨k, by omega, ?_, ?_⟩
          · dsimp only [W']; rw [List.getElem_append_left (by omega), List.getElem_take]
          · dsimp only [W']; rw [List.getElem_append_left (by omega), List.getElem_take]
        · by_cases h2 : k = a
          · refine ⟨b, by omega, ?_, ?_⟩
            · dsimp only [W']; rw [List.getElem_append_left (by omega), List.getElem_take]
              subst h2; exact heq
            · dsimp only [W']; rw [List.getElem_append_right (by omega), List.getElem_drop]
              congr 1; omega
          · refine ⟨b + 1 + (k - (a + 1)), by omega, ?_, ?_⟩
            · dsimp only [W']; rw [List.getElem_append_right (by omega), List.getElem_drop]
              congr 1; omega
            · dsimp only [W']; rw [List.getElem_append_right (by omega), List.getElem_drop]
              congr 1; omega
      have hW'_adj : ∀ k (hk : k + 1 < W'.length), G.Adj (W'[k]'(by omega)) (W'[k + 1]'hk) := by
        intro k hk; obtain ⟨j, hj, h1, h2⟩ := hW'_step k hk; rw [h1, h2]; exact hadj j hj
      obtain ⟨L, hLp, hLh, hLt, hLsub, hLstep⟩ := ih W'.length (by omega) W' rfl hW'_ne hW'_adj
      refine ⟨L, hLp, hLh.trans hW'_hd, hLt.trans hW'_tl, fun x hx => hW'_sub x (hLsub x hx), fun k hk => ?_⟩
      obtain ⟨j', hj', h1, h2⟩ := hLstep k hk
      obtain ⟨j, hj, h3, h4⟩ := hW'_step j' hj'
      exact ⟨j, hj, h1.trans h3, h2.trans h4⟩
  exact fun W => haux W.length W rfl

public lemma list_to_path_in {S : Society} {L : List ℕ}
    (hne : L ≠ []) (hnd : L.Nodup) (hlt : ∀ v ∈ L, v < S.graph.n)
    (E_ok : ℕ → Prop)
    (hsteps : ∀ k (hk : k + 1 < L.length),
      ∃ e : Fin S.graph.m, E_ok e.1 ∧ Joins (S.graph.edge e) (L[k]'(by omega)) (L[k + 1]'hk)) :
    ∃ P : Path,
      P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      P.verts = L ∧
      (∀ e ∈ P.edges, E_ok e) := by
  classical
  let es : List ℕ := List.ofFn fun k : Fin (L.length - 1) =>
    (hsteps k.1 (by have := List.length_pos_of_ne_nil hne; omega)).choose.1
  let P : Path := ⟨L, es⟩
  have hlen : P.edges.length + 1 = P.verts.length := by
    have := List.length_pos_of_ne_nil hne; simp [P, es]; omega
  refine ⟨P, ⟨hne, hnd, hlen, hlt, ?_⟩, rfl, ?_⟩
  · intro ⟨k, hk⟩
    have hk' : k < L.length - 1 := by simpa [P, es] using hk
    have hget : P.edges[k]'hk = (hsteps k (by have := List.length_pos_of_ne_nil hne; omega)).choose.1 := by
      simp [P, es]
    have hlt_e := (hsteps k (by have := List.length_pos_of_ne_nil hne; omega)).choose.2
    refine ⟨hget ▸ hlt_e, hget ▸ hlt_e, ?_⟩
    have hge : S.graph.edge ⟨P.edges[k]'hk, hget ▸ hlt_e⟩ =
        S.graph.edge (hsteps k (by have := List.length_pos_of_ne_nil hne; omega)).choose := by
      congr 1; exact Fin.ext hget
    have hd1 : L.getD k 0 = L[k]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hd2 : L.getD (k + 1) 0 = L[k + 1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    change Joins (S.graph.edge ⟨P.edges[k]'hk, hget ▸ hlt_e⟩) (L.getD k 0) (L.getD (k + 1) 0)
    rw [hge, hd1, hd2]
    exact (hsteps k (by have := List.length_pos_of_ne_nil hne; omega)).choose_spec.2
  · intro e he
    simp only [P, es, List.mem_ofFn] at he
    rcases he with ⟨k, rfl⟩
    exact (hsteps k.1 (by have := List.length_pos_of_ne_nil hne; omega)).choose_spec.1

public lemma simplePath_subpath_between {G : SimpleGraph ℕ} {L : List ℕ}
    (hL : IsSimplePath G L) {a b : ℕ} (ha : a ∈ L) (hb : b ∈ L) :
    ∃ Q : List ℕ, IsSimplePath G Q ∧ Q.head? = some a ∧ Q.getLast? = some b ∧
      ∀ x ∈ Q, x ∈ L := by
  rcases List.mem_iff_getElem.mp ha with ⟨i, hi, rfl⟩
  rcases List.mem_iff_getElem.mp hb with ⟨j, hj, rfl⟩
  have hmk : ∀ p q (hpq : p ≤ q) (hq : q < L.length),
      ∃ Q : List ℕ, IsSimplePath G Q ∧ Q.head? = some (L[p]'(by omega)) ∧
        Q.getLast? = some (L[q]'hq) ∧ ∀ x ∈ Q, x ∈ L := by
    intro p q hpq hq
    let Q := List.ofFn fun d : Fin (q - p + 1) => L[p + d.1]'(by omega)
    refine ⟨Q, ⟨List.ne_nil_of_length_pos (by simp [Q]), ?_, ?_⟩, ?_, ?_, ?_⟩
    · unfold Q; rw [List.nodup_ofFn]; intro x y hxy
      have := (hL.2.1.getElem_inj_iff).mp hxy; exact Fin.ext (by omega)
    · intro k hk; simp only [Q, List.length_ofFn] at hk; simp only [Q, List.getElem_ofFn]
      have h1 : p + (k + 1) = p + k + 1 := by omega
      simpa only [h1] using hL.2.2 (p + k) (by omega)
    · rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (by simp [Q])), List.head_eq_getElem_zero]
      simp [Q]
    · rw [List.getLast?_eq_getLast_of_ne_nil (List.ne_nil_of_length_pos (by simp [Q])), List.getLast_eq_getElem]
      simp only [Q, List.length_ofFn, List.getElem_ofFn]; congr 2; omega
    · intro x hx; simp only [Q, List.mem_ofFn] at hx; rcases hx with ⟨d, rfl⟩; exact List.getElem_mem _
  by_cases hij : i ≤ j
  · exact hmk i j hij hj
  · obtain ⟨Q, hQp, hQh, hQt, hQsub⟩ := hmk j i (by omega) hi
    exact ⟨Q.reverse, isSimplePath_reverse_ni hQp, by rw [List.head?_reverse, hQt],
      by rw [List.getLast?_reverse, hQh], fun x hx => hQsub x (List.mem_reverse.mp hx)⟩

/-! ## Cyclic crossing helpers for `ktw_lemma_4_4` -/

public lemma two_path_crooked_transaction {S : Society} (hS : S.IsValid)
    {P₁ P₂ : Path}
    (hP1 : P₁.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧ ∀ v ∈ P₁.inner, v ∉ S.sites)
    (hP2 : P₂.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧ ∀ v ∈ P₂.inner, v ∉ S.sites)
    (hdisj : ∀ v ∈ P₁.verts, v ∉ P₂.verts)
    (ha : P₁.first ∈ S.sites) (hb : P₁.last ∈ S.sites) (hx : P₂.first ∈ S.sites) (hy : P₂.last ∈ S.sites)
    (hab : P₁.first ≠ P₁.last) (hxy : P₂.first ≠ P₂.last)
    (hcross : (CyclicBetween (S.sites.idxOf P₂.first) (S.sites.idxOf P₂.last) (S.sites.idxOf P₁.first) ∧
               CyclicBetween (S.sites.idxOf P₂.last) (S.sites.idxOf P₂.first) (S.sites.idxOf P₁.last)) ∨
              (CyclicBetween (S.sites.idxOf P₂.first) (S.sites.idxOf P₂.last) (S.sites.idxOf P₁.last) ∧
               CyclicBetween (S.sites.idxOf P₂.last) (S.sites.idxOf P₂.first) (S.sites.idxOf P₁.first))) :
    ({ paths := [P₁, P₂] } : Transaction).IsTransaction S ∧
    ({ paths := [P₁, P₂] } : Transaction).IsCrooked S.sites := by
  have hnd := hS.2.1
  have hax : P₁.first ≠ P₂.first := fun h => hdisj _ (path_first_mem_ni hP1.1.1) (h ▸ path_first_mem_ni hP2.1.1)
  have hay : P₁.first ≠ P₂.last := fun h => hdisj _ (path_first_mem_ni hP1.1.1) (h ▸ path_last_mem_ni hP2.1.1)
  have hbx : P₁.last ≠ P₂.first := fun h => hdisj _ (path_last_mem_ni hP1.1.1) (h ▸ path_first_mem_ni hP2.1.1)
  have hby : P₁.last ≠ P₂.last := fun h => hdisj _ (path_last_mem_ni hP1.1.1) (h ▸ path_last_mem_ni hP2.1.1)
  have hinj : ∀ {u v : ℕ}, u ∈ S.sites → v ∈ S.sites → S.sites.idxOf u = S.sites.idxOf v → u = v :=
    fun hu hv heq => by
      have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hu)
      have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)
      rw [← h1, ← h2]; simp only [heq]
  set ia := S.sites.idxOf P₁.first
  set ib := S.sites.idxOf P₁.last
  set ix := S.sites.idxOf P₂.first
  set iy := S.sites.idxOf P₂.last
  have hia : ia < S.sites.length := List.idxOf_lt_length_iff.mpr ha
  have hib : ib < S.sites.length := List.idxOf_lt_length_iff.mpr hb
  have hix : ix < S.sites.length := List.idxOf_lt_length_iff.mpr hx
  have hiy : iy < S.sites.length := List.idxOf_lt_length_iff.mpr hy
  have hne_ab : ia ≠ ib := fun h => hab (hinj ha hb h)
  have hne_xy : ix ≠ iy := fun h => hxy (hinj hx hy h)
  have hne_ax : ia ≠ ix := fun h => hax (hinj ha hx h)
  have hne_ay : ia ≠ iy := fun h => hay (hinj ha hy h)
  have hne_bx : ib ≠ ix := fun h => hbx (hinj hb hx h)
  have hne_by : ib ≠ iy := fun h => hby (hinj hb hy h)
  have hcb_sym : ∀ {u v w z : ℕ}, u ≠ v → u ≠ w → u ≠ z → v ≠ w → v ≠ z → w ≠ z →
      CyclicBetween u v w → CyclicBetween v u z →
      CyclicBetween w z v ∧ CyclicBetween z w u := by
    intro u v w z huv huw huz hvw hvz hwz h1 h2
    unfold CyclicBetween at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> omega
  have hmk_seg : ∀ (u w : ℕ) (hu : u < S.sites.length) (hw : w < S.sites.length) (huw : u ≠ w),
      ∃ seg : Set ℕ, IsSegment S.sites seg ∧
        ∀ t (ht : t < S.sites.length), S.sites[t]'ht ∈ seg ↔ (t = u ∨ t = w ∨ CyclicBetween u w t) := by
    intro u w hu hw huw
    let len := if u < w then w - u + 1 else S.sites.length - u + w + 1
    have hlen_le : len ≤ S.sites.length := by dsimp only [len]; split_ifs <;> omega
    refine ⟨{v | ∃ j < len, S.sites.getD ((u + j) % S.sites.length) 0 = v}, ⟨u, len, hlen_le, rfl⟩, fun t ht => ?_⟩
    constructor
    · rintro ⟨j, hj, hgj⟩
      have hmod : (u + j) % S.sites.length < S.sites.length := Nat.mod_lt _ (by omega)
      rw [List.getD_eq_getElem _ _ hmod] at hgj
      have hteq : (u + j) % S.sites.length = t := (hnd.getElem_inj_iff).mp hgj
      unfold CyclicBetween; dsimp only [len] at hj
      split_ifs at hj ⊢
      · have : (u + j) % S.sites.length = u + j := Nat.mod_eq_of_lt (by omega); omega
      · by_cases hwrap : u + j < S.sites.length
        · have : (u + j) % S.sites.length = u + j := Nat.mod_eq_of_lt hwrap; omega
        · have : (u + j) % S.sites.length = u + j - S.sites.length := by
            have := Nat.mod_eq_sub_mod (show S.sites.length ≤ u + j by omega)
            rw [this, Nat.mod_eq_of_lt (by omega)]
          omega
    · intro h
      unfold CyclicBetween at h
      have hpos : 0 < S.sites.length := by omega
      dsimp only [len]
      split_ifs at h ⊢
      · refine ⟨t - u, by omega, ?_⟩
        have hm : (u + (t - u)) % S.sites.length = t := by
          rw [show u + (t - u) = t by omega]; exact Nat.mod_eq_of_lt ht
        rw [List.getD_eq_getElem S.sites 0 (n := (u + (t - u)) % S.sites.length) (by omega)]; congr 1
      · by_cases htu : u ≤ t
        · refine ⟨t - u, by omega, ?_⟩
          have hm : (u + (t - u)) % S.sites.length = t := by
            rw [show u + (t - u) = t by omega]; exact Nat.mod_eq_of_lt ht
          rw [List.getD_eq_getElem S.sites 0 (n := (u + (t - u)) % S.sites.length) (by omega)]; congr 1
        · refine ⟨S.sites.length - u + t, by omega, ?_⟩
          have hm : (u + (S.sites.length - u + t)) % S.sites.length = t := by
            rw [show u + (S.sites.length - u + t) = t + S.sites.length by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt ht
          rw [List.getD_eq_getElem S.sites 0 (n := (u + (S.sites.length - u + t)) % S.sites.length) (by omega)]; congr 1
  have hseg_pair : ∃ A B, IsSegment S.sites A ∧ IsSegment S.sites B ∧ Disjoint A B ∧
      ∀ P ∈ ([P₁, P₂] : List Path), (P.first ∈ A ∧ P.last ∈ B) ∨ (P.first ∈ B ∧ P.last ∈ A) := by
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨A, hAs, hAm⟩ := hmk_seg ix ia hix hia hne_ax.symm
      obtain ⟨B, hBs, hBm⟩ := hmk_seg iy ib hiy hib hne_by.symm
      have hAB : Disjoint A B := by
        rw [Set.disjoint_left]; intro v hvA hvB
        have hvS : v ∈ S.sites := by
          rcases hAs with ⟨i, len, _, rfl⟩; rcases hvA with ⟨j, _, rfl⟩
          rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]; exact List.getElem_mem _
        rcases List.mem_iff_getElem.mp hvS with ⟨t, ht, rfl⟩
        have hA := (hAm t ht).mp hvA; have hB := (hBm t ht).mp hvB
        unfold CyclicBetween at h1 h2 hA hB
        split_ifs at h1 h2 hA hB <;> omega
      refine ⟨A, B, hAs, hBs, hAB, fun P hP => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl
      · left; exact ⟨by rw [← List.getElem_idxOf hia]; exact (hAm ia hia).mpr (Or.inr (Or.inl rfl)),
                     by rw [← List.getElem_idxOf hib]; exact (hBm ib hib).mpr (Or.inr (Or.inl rfl))⟩
      · left; exact ⟨by rw [← List.getElem_idxOf hix]; exact (hAm ix hix).mpr (Or.inl rfl),
                     by rw [← List.getElem_idxOf hiy]; exact (hBm iy hiy).mpr (Or.inl rfl)⟩
    · obtain ⟨A, hAs, hAm⟩ := hmk_seg ix ib hix hib hne_bx.symm
      obtain ⟨B, hBs, hBm⟩ := hmk_seg iy ia hiy hia hne_ay.symm
      have hAB : Disjoint A B := by
        rw [Set.disjoint_left]; intro v hvA hvB
        have hvS : v ∈ S.sites := by
          rcases hAs with ⟨i, len, _, rfl⟩; rcases hvA with ⟨j, _, rfl⟩
          rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]; exact List.getElem_mem _
        rcases List.mem_iff_getElem.mp hvS with ⟨t, ht, rfl⟩
        have hA := (hAm t ht).mp hvA; have hB := (hBm t ht).mp hvB
        unfold CyclicBetween at h1 h2 hA hB
        split_ifs at h1 h2 hA hB <;> omega
      refine ⟨A, B, hAs, hBs, hAB, fun P hP => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl
      · right; exact ⟨by rw [← List.getElem_idxOf hia]; exact (hBm ia hia).mpr (Or.inr (Or.inl rfl)),
                      by rw [← List.getElem_idxOf hib]; exact (hAm ib hib).mpr (Or.inr (Or.inl rfl))⟩
      · left; exact ⟨by rw [← List.getElem_idxOf hix]; exact (hAm ix hix).mpr (Or.inl rfl),
                     by rw [← List.getElem_idxOf hiy]; exact (hBm iy hiy).mpr (Or.inl rfl)⟩
  refine ⟨⟨?_, ?_, hseg_pair⟩, ?_⟩
  · intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl <;> assumption
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hne v hvi hvj
    have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
    have hj2 : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
    · exact (hne rfl).elim
    · exact hdisj v hvi hvj
    · exact hdisj v hvj hvi
    · exact (hne rfl).elim
  · intro P hP hcon
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    have hmem_ends : P₁.first ∈ ({ paths := [P₁, P₂] } : Transaction).ends ∧
        P₁.last ∈ ({ paths := [P₁, P₂] } : Transaction).ends ∧
        P₂.first ∈ ({ paths := [P₁, P₂] } : Transaction).ends ∧
        P₂.last ∈ ({ paths := [P₁, P₂] } : Transaction).ends := by
      simp [Transaction.ends]
    rcases hP with rfl | rfl
    · rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨hc1, hc2⟩ := hcb_sym hne_xy hne_ax.symm hne_bx.symm hne_ay.symm hne_by.symm hne_ab h1 h2
        rcases hcon with h | h
        · exact h P₂.last hmem_ends.2.2.2 hc1
        · exact h P₂.first hmem_ends.2.2.1 hc2
      · obtain ⟨hc1, hc2⟩ := hcb_sym hne_xy hne_bx.symm hne_ax.symm hne_by.symm hne_ay.symm hne_ab.symm h1 h2
        rcases hcon with h | h
        · exact h P₂.first hmem_ends.2.2.1 hc2
        · exact h P₂.last hmem_ends.2.2.2 hc1
    · rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hcon with h | h
        · exact h P₁.first hmem_ends.1 h1
        · exact h P₁.last hmem_ends.2.1 h2
      · rcases hcon with h | h
        · exact h P₁.last hmem_ends.2.1 h1
        · exact h P₁.first hmem_ends.1 h2

private lemma idxOf_rotate_ni {Ω₀ : List ℕ} (hnd0 : Ω₀.Nodup) (r : ℕ) {x : ℕ} (hx : x ∈ Ω₀) :
    (Ω₀.rotate r).idxOf x = (Ω₀.idxOf x + Ω₀.length - r % Ω₀.length) % Ω₀.length := by
  have hpos : 0 < Ω₀.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem hx)
  have hlt : Ω₀.idxOf x < Ω₀.length := List.idxOf_lt_length_iff.mpr hx
  have hlt' : (Ω₀.idxOf x + Ω₀.length - r % Ω₀.length) % Ω₀.length < (Ω₀.rotate r).length := by
    rw [List.length_rotate]; exact Nat.mod_lt _ hpos
  have hget : (Ω₀.rotate r)[(Ω₀.idxOf x + Ω₀.length - r % Ω₀.length) % Ω₀.length]'hlt' = x := by
    rw [List.getElem_rotate]
    have hr' : r % Ω₀.length < Ω₀.length := Nat.mod_lt _ hpos
    have hm : ((Ω₀.idxOf x + Ω₀.length - r % Ω₀.length) % Ω₀.length + r) % Ω₀.length = Ω₀.idxOf x := by
      rw [Nat.mod_add_mod]
      have h1 : (Ω₀.idxOf x + Ω₀.length - r % Ω₀.length + r) % Ω₀.length =
          (Ω₀.idxOf x + Ω₀.length - r % Ω₀.length + r % Ω₀.length) % Ω₀.length :=
        (Nat.add_mod_mod _ _ _).symm
      rw [h1, show Ω₀.idxOf x + Ω₀.length - r % Ω₀.length + r % Ω₀.length = Ω₀.idxOf x + Ω₀.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    simp only [hm, List.getElem_idxOf]
  exact (((List.nodup_rotate.mpr hnd0).getElem_inj_iff).mp
    (hget.trans (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.mem_rotate.mpr hx))).symm)).symm

private lemma idxOf_reverse_ni {Ω₀ : List ℕ} (hnd0 : Ω₀.Nodup) {x : ℕ} (hx : x ∈ Ω₀) :
    Ω₀.reverse.idxOf x = Ω₀.length - 1 - Ω₀.idxOf x := by
  have hlt := List.idxOf_lt_length_iff.mpr hx
  have hget : Ω₀.reverse[Ω₀.length - 1 - Ω₀.idxOf x]'(by simp; omega) = x := by
    rw [List.getElem_reverse]
    have : Ω₀.length - 1 - (Ω₀.length - 1 - Ω₀.idxOf x) = Ω₀.idxOf x := by omega
    simp only [this, List.getElem_idxOf]
  exact (((List.nodup_reverse.mpr hnd0).getElem_inj_iff).mp
    (hget.trans (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.mem_reverse.mpr hx))).symm)).symm

private lemma cyclicBetween_of_rot_ord_ni {Ω₀ : List ℕ} (hnd0 : Ω₀.Nodup) (r : ℕ) {u v p q : ℕ}
    (hu : u ∈ Ω₀) (hv : v ∈ Ω₀) (hp : p ∈ Ω₀) (hq : q ∈ Ω₀)
    (hup : (Ω₀.rotate r).idxOf u < (Ω₀.rotate r).idxOf p)
    (hpv : (Ω₀.rotate r).idxOf p < (Ω₀.rotate r).idxOf v)
    (hqout : (Ω₀.rotate r).idxOf q < (Ω₀.rotate r).idxOf u ∨ (Ω₀.rotate r).idxOf v < (Ω₀.rotate r).idxOf q) :
    CyclicBetween (Ω₀.idxOf u) (Ω₀.idxOf v) (Ω₀.idxOf p) ∧
    CyclicBetween (Ω₀.idxOf v) (Ω₀.idxOf u) (Ω₀.idxOf q) := by
  have hpos : 0 < Ω₀.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem hu)
  have hiu := List.idxOf_lt_length_iff.mpr hu; have hiv := List.idxOf_lt_length_iff.mpr hv
  have hip := List.idxOf_lt_length_iff.mpr hp; have hiq := List.idxOf_lt_length_iff.mpr hq
  have hr'_lt : r % Ω₀.length < Ω₀.length := Nat.mod_lt _ hpos
  have hexp : ∀ i < Ω₀.length, (i + Ω₀.length - r % Ω₀.length) % Ω₀.length =
      if r % Ω₀.length ≤ i then i - r % Ω₀.length else i + Ω₀.length - r % Ω₀.length := by
    intro i hi; split_ifs with h
    · rw [show i + Ω₀.length - r % Ω₀.length = (i - r % Ω₀.length) + Ω₀.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [idxOf_rotate_ni hnd0 r hu, idxOf_rotate_ni hnd0 r hp, hexp _ hiu, hexp _ hip] at hup
  rw [idxOf_rotate_ni hnd0 r hp, idxOf_rotate_ni hnd0 r hv, hexp _ hip, hexp _ hiv] at hpv
  rw [idxOf_rotate_ni hnd0 r hq, idxOf_rotate_ni hnd0 r hu, idxOf_rotate_ni hnd0 r hv,
      hexp _ hiq, hexp _ hiu, hexp _ hiv] at hqout
  unfold CyclicBetween; split_ifs at hup hpv hqout ⊢ <;> omega

private lemma cyclicBetween_rev_ni {Ω₀ : List ℕ} (hnd0 : Ω₀.Nodup) {u v p q : ℕ}
    (hu : u ∈ Ω₀) (hv : v ∈ Ω₀) (hp : p ∈ Ω₀) (hq : q ∈ Ω₀)
    (huv : u ≠ v) (hpu : p ≠ u) (hpv : p ≠ v) (hqu : q ≠ u) (hqv : q ≠ v)
    (h1 : CyclicBetween (Ω₀.reverse.idxOf u) (Ω₀.reverse.idxOf v) (Ω₀.reverse.idxOf p))
    (h2 : CyclicBetween (Ω₀.reverse.idxOf v) (Ω₀.reverse.idxOf u) (Ω₀.reverse.idxOf q)) :
    CyclicBetween (Ω₀.idxOf v) (Ω₀.idxOf u) (Ω₀.idxOf p) ∧
    CyclicBetween (Ω₀.idxOf u) (Ω₀.idxOf v) (Ω₀.idxOf q) := by
  rw [idxOf_reverse_ni hnd0 hu, idxOf_reverse_ni hnd0 hv, idxOf_reverse_ni hnd0 hp] at h1
  rw [idxOf_reverse_ni hnd0 hv, idxOf_reverse_ni hnd0 hu, idxOf_reverse_ni hnd0 hq] at h2
  have hiu := List.idxOf_lt_length_iff.mpr hu; have hiv := List.idxOf_lt_length_iff.mpr hv
  have hip := List.idxOf_lt_length_iff.mpr hp; have hiq := List.idxOf_lt_length_iff.mpr hq
  have hinj : ∀ {x y : ℕ}, x ∈ Ω₀ → y ∈ Ω₀ → Ω₀.idxOf x = Ω₀.idxOf y → x = y := fun hx hy he => by
    have h1' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx)
    have h2' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hy)
    rw [← h1', ← h2']; simp only [he]
  have : Ω₀.idxOf u ≠ Ω₀.idxOf v := fun h => huv (hinj hu hv h)
  have : Ω₀.idxOf p ≠ Ω₀.idxOf u := fun h => hpu (hinj hp hu h)
  have : Ω₀.idxOf p ≠ Ω₀.idxOf v := fun h => hpv (hinj hp hv h)
  have : Ω₀.idxOf q ≠ Ω₀.idxOf u := fun h => hqu (hinj hq hu h)
  have : Ω₀.idxOf q ≠ Ω₀.idxOf v := fun h => hqv (hinj hq hv h)
  unfold CyclicBetween at h1 h2 ⊢; split_ifs at h1 h2 ⊢ <;> omega

/-- If `a ∈ (subBankX L R ∪ subBankY L R) \ {xs L, xs R, ys L, ys R}` and
`b ∈ S.sites \ (subBankX L R ∪ subBankY L R)`, then `(a, b)` crosses `(xs L, ys L)` or `(xs R, ys R)`. -/
public lemma bank_escape_crosses_boundary {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsPlanarWithSegments S P X Y)
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {L R_idx : Fin w} (hLR : L.1 < R_idx.1)
    {a b : ℕ}
    (ha : a ∈ D.subBankX L R_idx ∨ a ∈ D.subBankY L R_idx)
    (ha_not : a ≠ D.xs L ∧ a ≠ D.xs R_idx ∧ a ≠ D.ys L ∧ a ≠ D.ys R_idx)
    (hbS : b ∈ S.sites) (hb_not : b ∉ D.subBankX L R_idx ∧ b ∉ D.subBankY L R_idx) :
    ((CyclicBetween (S.sites.idxOf (D.xs L)) (S.sites.idxOf (D.ys L)) (S.sites.idxOf a) ∧
      CyclicBetween (S.sites.idxOf (D.ys L)) (S.sites.idxOf (D.xs L)) (S.sites.idxOf b)) ∨
     (CyclicBetween (S.sites.idxOf (D.xs L)) (S.sites.idxOf (D.ys L)) (S.sites.idxOf b) ∧
      CyclicBetween (S.sites.idxOf (D.ys L)) (S.sites.idxOf (D.xs L)) (S.sites.idxOf a))) ∨
    ((CyclicBetween (S.sites.idxOf (D.xs R_idx)) (S.sites.idxOf (D.ys R_idx)) (S.sites.idxOf a) ∧
      CyclicBetween (S.sites.idxOf (D.ys R_idx)) (S.sites.idxOf (D.xs R_idx)) (S.sites.idxOf b)) ∨
     (CyclicBetween (S.sites.idxOf (D.xs R_idx)) (S.sites.idxOf (D.ys R_idx)) (S.sites.idxOf b) ∧
      CyclicBetween (S.sites.idxOf (D.ys R_idx)) (S.sites.idxOf (D.xs R_idx)) (S.sites.idxOf a))) := by
  have hndS := hS.2.1
  have hLR_lt : L < R_idx := Fin.mk_lt_mk.mpr hLR
  have hseg_no_gap : ∀ {Ω₀ : List ℕ} (hdir : Ω₀ = S.sites ∨ Ω₀ = S.sites.reverse)
      (r : ℕ) (Z_seg : List ℕ) (hZseg : IsSegmentList S.sites Z_seg)
      (hZsub : Z_seg.Sublist (Ω₀.rotate r)) (hZne : Z_seg ≠ [])
      (hnot_wrap : ∀ k (hk : k + 1 < Z_seg.length),
        ¬ ((Ω₀.rotate r).idxOf (Z_seg[k]'(by omega)) = 0 ∧
           (Ω₀.rotate r).idxOf (Z_seg[k + 1]'hk) = (Ω₀.rotate r).length - 1))
      (u : ℕ) (hu : u ∈ Ω₀.rotate r),
      (Ω₀.rotate r).idxOf (Z_seg[0]'(List.length_pos_of_ne_nil hZne)) ≤ (Ω₀.rotate r).idxOf u →
      (Ω₀.rotate r).idxOf u ≤ (Ω₀.rotate r).idxOf (Z_seg[Z_seg.length - 1]'(by have := List.length_pos_of_ne_nil hZne; omega)) →
      u ∈ Z_seg := by
    intro Ω₀ hdir r Z_seg hZseg hZsub hZne hnot_wrap u hu h1 h2
    by_contra huZ
    have hnd0 : Ω₀.Nodup := by
      rcases hdir with rfl | rfl
      · exact hndS
      · exact List.nodup_reverse.mpr hndS
    have hlen0 : Ω₀.length = S.sites.length := by rcases hdir with rfl | rfl <;> simp
    have hpos : 0 < S.sites.length := by
      have : u ∈ Ω₀ := List.mem_rotate.mp hu
      have := List.length_pos_of_ne_nil (List.ne_nil_of_mem this); omega
    let Sk := (Finset.univ : Finset (Fin Z_seg.length)).filter fun k =>
      (Ω₀.rotate r).idxOf (Z_seg[k]) ≤ (Ω₀.rotate r).idxOf u
    have hSk_ne : Sk.Nonempty := ⟨⟨0, List.length_pos_of_ne_nil hZne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
    let k := Sk.max' hSk_ne
    have hk_le : (Ω₀.rotate r).idxOf (Z_seg[k]) ≤ (Ω₀.rotate r).idxOf u :=
      (Finset.mem_filter.mp (Finset.max'_mem Sk hSk_ne)).2
    have hk_lt : (Ω₀.rotate r).idxOf (Z_seg[k]) < (Ω₀.rotate r).idxOf u := lt_of_le_of_ne hk_le fun heq => by
      have h1' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hZsub.subset (List.getElem_mem k.2)))
      have h2' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hu)
      have hsame : u = Z_seg[k] := by
        have hget_eq : (Ω₀.rotate r)[(Ω₀.rotate r).idxOf u]'(List.idxOf_lt_length_iff.mpr hu) =
            (Ω₀.rotate r)[(Ω₀.rotate r).idxOf (Z_seg[k])]'(List.idxOf_lt_length_iff.mpr (hZsub.subset (List.getElem_mem k.2))) := by
          congr 1; exact heq.symm
        exact h2'.symm.trans (hget_eq.trans h1')
      exact huZ (hsame ▸ List.getElem_mem k.2)
    have hk1_lt : k.1 + 1 < Z_seg.length := by
      by_contra hge
      have hk2 := k.2
      have heq : k.1 = Z_seg.length - 1 := by omega
      have hsame : Z_seg[k] = Z_seg[Z_seg.length - 1]'(by have := List.length_pos_of_ne_nil hZne; omega) := by
        rw [Fin.getElem_fin]; congr 1
      rw [hsame] at hk_lt; omega
    have hu_lt : (Ω₀.rotate r).idxOf u < (Ω₀.rotate r).idxOf (Z_seg[k.1 + 1]'hk1_lt) := by
      by_contra hge
      have hle := Finset.le_max' Sk ⟨k.1 + 1, hk1_lt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Fin.getElem_fin]; omega⟩)
      have : k.1 + 1 ≤ k.1 := Fin.le_def.mp hle; omega
    rcases hZseg with ⟨rZ, restZ, hrotZ⟩
    have hlen_Z : Z_seg.length ≤ S.sites.length := by
      have := congrArg List.length hrotZ; simp at this; omega
    have hmem_k : Z_seg[k] ∈ S.sites := by
      have : Z_seg[k] ∈ S.sites.rotate rZ := by rw [← hrotZ]; exact List.mem_append_left _ (List.getElem_mem k.2)
      exact List.mem_rotate.mp this
    have hmem_k1 : Z_seg[k.1 + 1]'hk1_lt ∈ S.sites := by
      have : Z_seg[k.1 + 1]'hk1_lt ∈ S.sites.rotate rZ := by rw [← hrotZ]; exact List.mem_append_left _ (List.getElem_mem hk1_lt)
      exact List.mem_rotate.mp this
    have hidxZ_k : (S.sites.rotate rZ).idxOf (Z_seg[k]) = k.1 := by
      have hget : (S.sites.rotate rZ)[k.1]'(by rw [List.length_rotate]; have := k.2; omega) = Z_seg[k] := by
        simp only [← hrotZ, List.getElem_append_left k.2, Fin.getElem_fin]
      exact (((List.nodup_rotate.mpr hndS).getElem_inj_iff).mp
        (hget.trans (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.mem_rotate.mpr hmem_k))).symm)).symm
    have hidxZ_k1 : (S.sites.rotate rZ).idxOf (Z_seg[k.1 + 1]'hk1_lt) = k.1 + 1 := by
      have hget : (S.sites.rotate rZ)[k.1 + 1]'(by rw [List.length_rotate]; omega) = Z_seg[k.1 + 1]'hk1_lt := by
        simp only [← hrotZ, List.getElem_append_left hk1_lt]
      exact (((List.nodup_rotate.mpr hndS).getElem_inj_iff).mp
        (hget.trans (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.mem_rotate.mpr hmem_k1))).symm)).symm
    have hsucc_S : (S.sites.idxOf (Z_seg[k]) + 1) % S.sites.length = S.sites.idxOf (Z_seg[k.1 + 1]'hk1_lt) := by
      have h1' := idxOf_rotate_ni hndS rZ hmem_k; rw [hidxZ_k] at h1'
      have h2' := idxOf_rotate_ni hndS rZ hmem_k1; rw [hidxZ_k1] at h2'
      have hlt1 := List.idxOf_lt_length_iff.mpr hmem_k
      have hlt2 := List.idxOf_lt_length_iff.mpr hmem_k1
      have hrZ_lt := Nat.mod_lt rZ hpos
      have hexp : ∀ i < S.sites.length, (i + S.sites.length - rZ % S.sites.length) % S.sites.length =
          if rZ % S.sites.length ≤ i then i - rZ % S.sites.length else i + S.sites.length - rZ % S.sites.length := by
        intro i hi; split_ifs with h
        · rw [show i + S.sites.length - rZ % S.sites.length = (i - rZ % S.sites.length) + S.sites.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hexp _ hlt1] at h1'; rw [hexp _ hlt2] at h2'
      split_ifs at h1' h2' <;>
      · by_cases hwrap : S.sites.idxOf (Z_seg[k]) + 1 < S.sites.length
        · rw [Nat.mod_eq_of_lt hwrap]; omega
        · have : S.sites.idxOf (Z_seg[k]) + 1 = S.sites.length := by omega
          rw [this, Nat.mod_self]; omega
    rcases hdir with rfl | rfl
    · have h1' := idxOf_rotate_ni hndS r hmem_k
      have h2' := idxOf_rotate_ni hndS r hmem_k1
      have hlt1 := List.idxOf_lt_length_iff.mpr hmem_k
      have hlt2 := List.idxOf_lt_length_iff.mpr hmem_k1
      have hr_lt := Nat.mod_lt r hpos
      have hexp : ∀ i < S.sites.length, (i + S.sites.length - r % S.sites.length) % S.sites.length =
          if r % S.sites.length ≤ i then i - r % S.sites.length else i + S.sites.length - r % S.sites.length := by
        intro i hi; split_ifs with h
        · rw [show i + S.sites.length - r % S.sites.length = (i - r % S.sites.length) + S.sites.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hexp _ hlt1] at h1'; rw [hexp _ hlt2] at h2'
      by_cases hwrap : S.sites.idxOf (Z_seg[k]) + 1 < S.sites.length
      · rw [Nat.mod_eq_of_lt hwrap] at hsucc_S; split_ifs at h1' h2' <;> omega
      · have : S.sites.idxOf (Z_seg[k]) + 1 = S.sites.length := by omega
        rw [this, Nat.mod_self] at hsucc_S; split_ifs at h1' h2' <;> omega
    · have h1' := idxOf_rotate_ni (List.nodup_reverse.mpr hndS) r (List.mem_reverse.mpr hmem_k)
      have h2' := idxOf_rotate_ni (List.nodup_reverse.mpr hndS) r (List.mem_reverse.mpr hmem_k1)
      rw [idxOf_reverse_ni hndS hmem_k, List.length_reverse] at h1'
      rw [idxOf_reverse_ni hndS hmem_k1, List.length_reverse] at h2'
      have hlt1 := List.idxOf_lt_length_iff.mpr hmem_k
      have hlt2 := List.idxOf_lt_length_iff.mpr hmem_k1
      have hr_lt := Nat.mod_lt r hpos
      have hexp : ∀ i < S.sites.length, (i + S.sites.length - r % S.sites.length) % S.sites.length =
          if r % S.sites.length ≤ i then i - r % S.sites.length else i + S.sites.length - r % S.sites.length := by
        intro i hi; split_ifs with h
        · rw [show i + S.sites.length - r % S.sites.length = (i - r % S.sites.length) + S.sites.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hexp _ (by omega)] at h1'; rw [hexp _ (by omega)] at h2'
      have hnw : ¬ ((S.sites.reverse.rotate r).idxOf (Z_seg[k]) = 0 ∧
          (S.sites.reverse.rotate r).idxOf (Z_seg[k.1 + 1]'hk1_lt) = S.sites.length - 1) := by
        simpa only [List.length_rotate, List.length_reverse, Fin.getElem_fin] using hnot_wrap k.1 hk1_lt
      by_cases hwrap : S.sites.idxOf (Z_seg[k]) + 1 < S.sites.length
      · rw [Nat.mod_eq_of_lt hwrap] at hsucc_S
        split_ifs at h1' h2' <;> omega
      · have : S.sites.idxOf (Z_seg[k]) + 1 = S.sites.length := by omega
        rw [this, Nat.mod_self] at hsucc_S
        split_ifs at h1' h2' <;> omega
  have hcore : ∀ (Ω₀ : List ℕ) (hdir : Ω₀ = S.sites ∨ Ω₀ = S.sites.reverse)
      (r : ℕ) (hsub : (X ++ Y).Sublist (Ω₀.rotate r)),
      (CyclicBetween (Ω₀.idxOf (D.xs L)) (Ω₀.idxOf (D.ys L)) (Ω₀.idxOf a) ∧
       CyclicBetween (Ω₀.idxOf (D.ys L)) (Ω₀.idxOf (D.xs L)) (Ω₀.idxOf b)) ∨
      (CyclicBetween (Ω₀.idxOf (D.xs R_idx)) (Ω₀.idxOf (D.ys R_idx)) (Ω₀.idxOf b) ∧
       CyclicBetween (Ω₀.idxOf (D.ys R_idx)) (Ω₀.idxOf (D.xs R_idx)) (Ω₀.idxOf a)) := by
    intro Ω₀ hdir r hsub
    have hnd0 : Ω₀.Nodup := by
      rcases hdir with rfl | rfl
      · exact hndS
      · exact List.nodup_reverse.mpr hndS
    have hmem0 : ∀ x, x ∈ Ω₀ ↔ x ∈ S.sites := by
      rcases hdir with rfl | rfl
      · exact fun _ => Iff.rfl
      · exact fun _ => List.mem_reverse
    let Ω' := Ω₀.rotate r
    have hnd' : Ω'.Nodup := List.nodup_rotate.mpr hnd0
    have hxL_X := D.xs_mem_X L; have hxR_X := D.xs_mem_X R_idx
    have hyL_Y := D.ys_mem_Y L; have hyR_Y := D.ys_mem_Y R_idx
    have hxL_0 : D.xs L ∈ Ω₀ := (hmem0 _).mpr (isSegmentList_subset hP.2.2.1 _ hxL_X)
    have hxR_0 : D.xs R_idx ∈ Ω₀ := (hmem0 _).mpr (isSegmentList_subset hP.2.2.1 _ hxR_X)
    have hyL_0 : D.ys L ∈ Ω₀ := (hmem0 _).mpr (isSegmentList_subset hP.2.2.2.1 _ hyL_Y)
    have hyR_0 : D.ys R_idx ∈ Ω₀ := (hmem0 _).mpr (isSegmentList_subset hP.2.2.2.1 _ hyR_Y)
    have hb_0 : b ∈ Ω₀ := (hmem0 _).mpr hbS
    have ha_0 : a ∈ Ω₀ := (hmem0 _).mpr (by
      rcases ha with h | h
      · exact isSegmentList_subset hP.2.2.1 _ ((subSlice_sublist X _ _).subset h)
      · exact isSegmentList_subset hP.2.2.2.1 _ ((subSlice_sublist Y _ _).subset h))
    have hxs_lt : X.idxOf (D.xs L) < X.idxOf (D.xs R_idx) := D.xs_idxOf_strictMono hS hP hLR_lt
    have hys_lt : Y.idxOf (D.ys R_idx) < Y.idxOf (D.ys L) := D.ys_idxOf_strictAnti hS hP hLR_lt
    have hlt_xLxR : Ω'.idxOf (D.xs L) < Ω'.idxOf (D.xs R_idx) := by
      have h2 := sublist_idxOf_lt hsub hnd' (i := X.idxOf (D.xs L)) (j := X.idxOf (D.xs R_idx))
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hxL_X; omega)
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hxR_X; omega) hxs_lt
      simpa [List.getElem_append_left (List.idxOf_lt_length_iff.mpr hxL_X),
             List.getElem_append_left (List.idxOf_lt_length_iff.mpr hxR_X)] using h2
    have hlt_xRyR : Ω'.idxOf (D.xs R_idx) < Ω'.idxOf (D.ys R_idx) := by
      have h2 := sublist_idxOf_lt hsub hnd' (i := X.idxOf (D.xs R_idx)) (j := X.length + Y.idxOf (D.ys R_idx))
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hxR_X; omega)
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hyR_Y; omega)
        (by have := List.idxOf_lt_length_iff.mpr hxR_X; omega)
      simp only [List.getElem_append_left (List.idxOf_lt_length_iff.mpr hxR_X),
        List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem_idxOf] at h2
      exact h2
    have hlt_yRyL : Ω'.idxOf (D.ys R_idx) < Ω'.idxOf (D.ys L) := by
      have h2 := sublist_idxOf_lt hsub hnd' (i := X.length + Y.idxOf (D.ys R_idx)) (j := X.length + Y.idxOf (D.ys L))
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hyR_Y; omega)
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hyL_Y; omega) (by omega)
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem_idxOf] at h2
      exact h2
    have ha_pos : (Ω'.idxOf (D.xs L) < Ω'.idxOf a ∧ Ω'.idxOf a < Ω'.idxOf (D.xs R_idx)) ∨
        (Ω'.idxOf (D.ys R_idx) < Ω'.idxOf a ∧ Ω'.idxOf a < Ω'.idxOf (D.ys L)) := by
      rcases ha with haX | haY
      · left
        rcases (mem_subSlice_iff (le_of_lt hxs_lt)
          (List.idxOf_lt_length_iff.mpr hxR_X) a).mp haX with ⟨k, hk1, hk2, hklt, rfl⟩
        have hk_gt : X.idxOf (D.xs L) < k := lt_of_le_of_ne hk1 fun heq =>
          ha_not.1 (by subst heq; exact List.getElem_idxOf _)
        have hk_lt : k < X.idxOf (D.xs R_idx) := lt_of_le_of_ne hk2 fun heq =>
          ha_not.2.1 (by subst heq; exact List.getElem_idxOf _)
        have h1 := sublist_idxOf_lt hsub hnd' (i := X.idxOf (D.xs L)) (j := k)
          (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) hk_gt
        have h2 := sublist_idxOf_lt hsub hnd' (i := k) (j := X.idxOf (D.xs R_idx))
          (by rw [List.length_append]; omega) (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hxR_X; omega) hk_lt
        simp only [List.getElem_append_left hklt, List.getElem_append_left (List.idxOf_lt_length_iff.mpr hxL_X),
          List.getElem_append_left (List.idxOf_lt_length_iff.mpr hxR_X), List.getElem_idxOf] at h1 h2
        exact ⟨h1, h2⟩
      · right
        rcases (mem_subSlice_iff (le_of_lt hys_lt)
          (List.idxOf_lt_length_iff.mpr hyL_Y) a).mp haY with ⟨k, hk1, hk2, hklt, rfl⟩
        have hk_gt : Y.idxOf (D.ys R_idx) < k := lt_of_le_of_ne hk1 fun heq =>
          ha_not.2.2.2 (by subst heq; exact List.getElem_idxOf _)
        have hk_lt : k < Y.idxOf (D.ys L) := lt_of_le_of_ne hk2 fun heq =>
          ha_not.2.2.1 (by subst heq; exact List.getElem_idxOf _)
        have h1 := sublist_idxOf_lt hsub hnd' (i := X.length + Y.idxOf (D.ys R_idx)) (j := X.length + k)
          (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) (by omega)
        have h2 := sublist_idxOf_lt hsub hnd' (i := X.length + k) (j := X.length + Y.idxOf (D.ys L))
          (by rw [List.length_append]; omega) (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hyL_Y; omega) (by omega)
        simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem_idxOf] at h1 h2
        exact ⟨h1, h2⟩
    have hb_out_X : Ω'.idxOf b < Ω'.idxOf (D.xs L) ∨ Ω'.idxOf (D.xs R_idx) < Ω'.idxOf b := by
      by_contra hmid; push Not at hmid
      have hsubX : (D.subBankX L R_idx).Sublist Ω' :=
        ((subSlice_sublist X _ _).trans (List.sublist_append_left X Y)).trans hsub
      have hlenX : (D.subBankX L R_idx).length = X.idxOf (D.xs R_idx) - X.idxOf (D.xs L) + 1 := by
        have := List.idxOf_lt_length_iff.mpr hxR_X
        simp only [OrthTransData.subBankX, subSlice, List.length_take, List.length_drop]; omega
      have hneX : D.subBankX L R_idx ≠ [] := List.ne_nil_of_length_pos (by omega)
      have h0X : (D.subBankX L R_idx)[0]'(List.length_pos_of_ne_nil hneX) = D.xs L := by
        simp [OrthTransData.subBankX, subSlice, List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hxL_X)]
      have hlX : (D.subBankX L R_idx)[(D.subBankX L R_idx).length - 1]'(by omega) = D.xs R_idx := by
        trans X[X.idxOf (D.xs R_idx)]'(List.idxOf_lt_length_iff.mpr hxR_X)
        · simp only [OrthTransData.subBankX, subSlice, List.getElem_take, List.getElem_drop]
          congr 1
          simp only [OrthTransData.subBankX, subSlice, List.length_take, List.length_drop] at hlenX ⊢
          have := List.idxOf_lt_length_iff.mpr hxR_X; omega
        · exact List.getElem_idxOf _
      have hnw : ∀ k (hk : k + 1 < (D.subBankX L R_idx).length),
          ¬ (Ω'.idxOf ((D.subBankX L R_idx)[k]'(by omega)) = 0 ∧
             Ω'.idxOf ((D.subBankX L R_idx)[k + 1]'hk) = Ω'.length - 1) := by
        intro k hk ⟨_, h2⟩
        have hle : Ω'.idxOf ((D.subBankX L R_idx)[k + 1]'hk) ≤ Ω'.idxOf (D.xs R_idx) := by
          by_cases he : k + 1 = (D.subBankX L R_idx).length - 1
          · rw [show (D.subBankX L R_idx)[k + 1]'hk = D.xs R_idx by rw [← hlX]; congr 1]
          · have hlt' := sublist_idxOf_lt hsubX hnd'
              (i := k + 1) (j := (D.subBankX L R_idx).length - 1) hk (by omega) (by omega)
            rw [hlX] at hlt'; exact le_of_lt hlt'
        have hyl_lt : Ω'.idxOf (D.ys L) < Ω'.length := List.idxOf_lt_length_iff.mpr (List.mem_rotate.mpr hyL_0)
        omega
      exact hb_not.1 (hseg_no_gap hdir r _ (subSlice_isSegmentList hP.2.2.1 _ _) hsubX hneX hnw b
        (List.mem_rotate.mpr hb_0) (h0X.symm ▸ hmid.1) (hlX.symm ▸ hmid.2))
    have hb_out_Y : Ω'.idxOf b < Ω'.idxOf (D.ys R_idx) ∨ Ω'.idxOf (D.ys L) < Ω'.idxOf b := by
      by_contra hmid; push Not at hmid
      have hsubY : (D.subBankY L R_idx).Sublist Ω' :=
        ((subSlice_sublist Y _ _).trans (List.sublist_append_right X Y)).trans hsub
      have hlenY : (D.subBankY L R_idx).length = Y.idxOf (D.ys L) - Y.idxOf (D.ys R_idx) + 1 := by
        have := List.idxOf_lt_length_iff.mpr hyL_Y
        simp only [OrthTransData.subBankY, subSlice, List.length_take, List.length_drop]; omega
      have hneY : D.subBankY L R_idx ≠ [] := List.ne_nil_of_length_pos (by omega)
      have h0Y : (D.subBankY L R_idx)[0]'(List.length_pos_of_ne_nil hneY) = D.ys R_idx := by
        simp [OrthTransData.subBankY, subSlice, List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hyR_Y)]
      have hlY : (D.subBankY L R_idx)[(D.subBankY L R_idx).length - 1]'(by omega) = D.ys L := by
        trans Y[Y.idxOf (D.ys L)]'(List.idxOf_lt_length_iff.mpr hyL_Y)
        · simp only [OrthTransData.subBankY, subSlice, List.getElem_take, List.getElem_drop]
          congr 1
          simp only [OrthTransData.subBankY, subSlice, List.length_take, List.length_drop] at hlenY ⊢
          have := List.idxOf_lt_length_iff.mpr hyL_Y; omega
        · exact List.getElem_idxOf _
      have hnw : ∀ k (hk : k + 1 < (D.subBankY L R_idx).length),
          ¬ (Ω'.idxOf ((D.subBankY L R_idx)[k]'(by omega)) = 0 ∧
             Ω'.idxOf ((D.subBankY L R_idx)[k + 1]'hk) = Ω'.length - 1) := by
        intro k hk ⟨h1, _⟩
        have hge : Ω'.idxOf (D.ys R_idx) ≤ Ω'.idxOf ((D.subBankY L R_idx)[k]'(by omega)) := by
          by_cases h0 : k = 0
          · rw [show (D.subBankY L R_idx)[k]'(by omega) = D.ys R_idx by rw [← h0Y]; congr 1]
          · have hlt' := sublist_idxOf_lt hsubY hnd'
              (i := 0) (j := k) (by omega) (by omega) (by omega)
            rw [h0Y] at hlt'; exact le_of_lt hlt'
        omega
      exact hb_not.2 (hseg_no_gap hdir r _ (subSlice_isSegmentList hP.2.2.2.1 _ _) hsubY hneY hnw b
        (List.mem_rotate.mpr hb_0) (h0Y.symm ▸ hmid.1) (hlY.symm ▸ hmid.2))
    by_cases hb_mid : Ω'.idxOf (D.xs R_idx) < Ω'.idxOf b ∧ Ω'.idxOf b < Ω'.idxOf (D.ys R_idx)
    · right
      exact cyclicBetween_of_rot_ord_ni hnd0 r hxR_0 hyR_0 hb_0 ha_0 hb_mid.1 hb_mid.2
        (by rcases ha_pos with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Or.inl h2
            · exact Or.inr h1)
    · left
      exact cyclicBetween_of_rot_ord_ni hnd0 r hxL_0 hyL_0 ha_0 hb_0
        (by change Ω'.idxOf _ < Ω'.idxOf _; rcases ha_pos with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)
        (by change Ω'.idxOf _ < Ω'.idxOf _; rcases ha_pos with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega)
        (by rcases hb_out_X with h | h
            · exact Or.inl h
            · rcases hb_out_Y with h2 | h2
              · omega
              · exact Or.inr h2)
  rcases hP.2.2.2.2.2.1 with ⟨r, hr⟩ | ⟨r, hr⟩
  · rcases hcore S.sites (Or.inl rfl) r hr with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr h)
  · have hxL_S : D.xs L ∈ S.sites := isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X L)
    have hxR_S : D.xs R_idx ∈ S.sites := isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X R_idx)
    have hyL_S : D.ys L ∈ S.sites := isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y L)
    have hyR_S : D.ys R_idx ∈ S.sites := isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y R_idx)
    have ha_S : a ∈ S.sites := by
      rcases ha with h | h
      · exact isSegmentList_subset hP.2.2.1 _ ((subSlice_sublist X _ _).subset h)
      · exact isSegmentList_subset hP.2.2.2.1 _ ((subSlice_sublist Y _ _).subset h)
    have hxL_ne_yL : D.xs L ≠ D.ys L := fun h => Set.disjoint_left.mp hP.2.2.2.2.1 (D.xs_mem_X L) (h ▸ D.ys_mem_Y L)
    have hxR_ne_yR : D.xs R_idx ≠ D.ys R_idx := fun h => Set.disjoint_left.mp hP.2.2.2.2.1 (D.xs_mem_X R_idx) (h ▸ D.ys_mem_Y R_idx)
    have hb_ne_xL : b ≠ D.xs L := fun h => hb_not.1 (h ▸ (mem_subSlice_iff (le_of_lt (D.xs_idxOf_strictMono hS hP hLR_lt))
      (List.idxOf_lt_length_iff.mpr (D.xs_mem_X R_idx)) _).mpr ⟨X.idxOf (D.xs L), le_rfl,
      le_of_lt (D.xs_idxOf_strictMono hS hP hLR_lt), List.idxOf_lt_length_iff.mpr (D.xs_mem_X L), List.getElem_idxOf _⟩)
    have hb_ne_xR : b ≠ D.xs R_idx := fun h => hb_not.1 (h ▸ (mem_subSlice_iff (le_of_lt (D.xs_idxOf_strictMono hS hP hLR_lt))
      (List.idxOf_lt_length_iff.mpr (D.xs_mem_X R_idx)) _).mpr ⟨X.idxOf (D.xs R_idx),
      le_of_lt (D.xs_idxOf_strictMono hS hP hLR_lt), le_rfl, List.idxOf_lt_length_iff.mpr (D.xs_mem_X R_idx), List.getElem_idxOf _⟩)
    have hb_ne_yL : b ≠ D.ys L := fun h => hb_not.2 (h ▸ (mem_subSlice_iff (le_of_lt (D.ys_idxOf_strictAnti hS hP hLR_lt))
      (List.idxOf_lt_length_iff.mpr (D.ys_mem_Y L)) _).mpr ⟨Y.idxOf (D.ys L),
      le_of_lt (D.ys_idxOf_strictAnti hS hP hLR_lt), le_rfl, List.idxOf_lt_length_iff.mpr (D.ys_mem_Y L), List.getElem_idxOf _⟩)
    have hb_ne_yR : b ≠ D.ys R_idx := fun h => hb_not.2 (h ▸ (mem_subSlice_iff (le_of_lt (D.ys_idxOf_strictAnti hS hP hLR_lt))
      (List.idxOf_lt_length_iff.mpr (D.ys_mem_Y L)) _).mpr ⟨Y.idxOf (D.ys R_idx), le_rfl,
      le_of_lt (D.ys_idxOf_strictAnti hS hP hLR_lt), List.idxOf_lt_length_iff.mpr (D.ys_mem_Y R_idx), List.getElem_idxOf _⟩)
    rcases hcore S.sites.reverse (Or.inr rfl) r hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨g1, g2⟩ := cyclicBetween_rev_ni hndS hxL_S hyL_S ha_S hbS hxL_ne_yL ha_not.1 ha_not.2.2.1 hb_ne_xL hb_ne_yL h1 h2
      exact Or.inl (Or.inr ⟨g2, g1⟩)
    · obtain ⟨g1, g2⟩ := cyclicBetween_rev_ni hndS hxR_S hyR_S hbS ha_S hxR_ne_yR hb_ne_xR hb_ne_yR ha_not.2.1 ha_not.2.2.2 h1 h2
      exact Or.inr (Or.inl ⟨g2, g1⟩)

/-- Direct crossing of `(a, D.xs j)` with `(D.xs L, D.ys L)` (for `j < L`) and `(D.xs R_idx, D.ys R_idx)`
(for `R_idx < j`). -/
public lemma bank_crosses_neighbor {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsPlanarWithSegments S P X Y)
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {L R_idx : Fin w} (hLR : L.1 < R_idx.1) {a : ℕ}
    (ha : a ∈ D.subBankX L R_idx ∨ a ∈ D.subBankY L R_idx)
    (ha_not : a ≠ D.xs L ∧ a ≠ D.xs R_idx ∧ a ≠ D.ys L ∧ a ≠ D.ys R_idx) :
    (∀ j : Fin w, j.1 < L.1 →
      (CyclicBetween (S.sites.idxOf (D.xs L)) (S.sites.idxOf (D.ys L)) (S.sites.idxOf a) ∧
       CyclicBetween (S.sites.idxOf (D.ys L)) (S.sites.idxOf (D.xs L)) (S.sites.idxOf (D.xs j))) ∨
      (CyclicBetween (S.sites.idxOf (D.xs L)) (S.sites.idxOf (D.ys L)) (S.sites.idxOf (D.xs j)) ∧
       CyclicBetween (S.sites.idxOf (D.ys L)) (S.sites.idxOf (D.xs L)) (S.sites.idxOf a))) ∧
    (∀ j : Fin w, R_idx.1 < j.1 →
      (CyclicBetween (S.sites.idxOf (D.xs R_idx)) (S.sites.idxOf (D.ys R_idx)) (S.sites.idxOf a) ∧
       CyclicBetween (S.sites.idxOf (D.ys R_idx)) (S.sites.idxOf (D.xs R_idx)) (S.sites.idxOf (D.xs j))) ∨
      (CyclicBetween (S.sites.idxOf (D.xs R_idx)) (S.sites.idxOf (D.ys R_idx)) (S.sites.idxOf (D.xs j)) ∧
       CyclicBetween (S.sites.idxOf (D.ys R_idx)) (S.sites.idxOf (D.xs R_idx)) (S.sites.idxOf a))) := by
  have hndS := hS.2.1
  have hLR_lt : L < R_idx := Fin.mk_lt_mk.mpr hLR
  have ha_S : a ∈ S.sites := by
    rcases ha with h | h
    · exact isSegmentList_subset hP.2.2.1 _ ((subSlice_sublist X _ _).subset h)
    · exact isSegmentList_subset hP.2.2.2.1 _ ((subSlice_sublist Y _ _).subset h)
  have hboth : ∀ (Ω₀ : List ℕ) (hnd0 : Ω₀.Nodup) (hmem0 : ∀ x, x ∈ Ω₀ ↔ x ∈ S.sites)
      (r : ℕ) (hsub : (X ++ Y).Sublist (Ω₀.rotate r)),
      (∀ j : Fin w, j.1 < L.1 →
        CyclicBetween (Ω₀.idxOf (D.xs L)) (Ω₀.idxOf (D.ys L)) (Ω₀.idxOf a) ∧
        CyclicBetween (Ω₀.idxOf (D.ys L)) (Ω₀.idxOf (D.xs L)) (Ω₀.idxOf (D.xs j))) ∧
      (∀ j : Fin w, R_idx.1 < j.1 →
        CyclicBetween (Ω₀.idxOf (D.xs R_idx)) (Ω₀.idxOf (D.ys R_idx)) (Ω₀.idxOf (D.xs j)) ∧
        CyclicBetween (Ω₀.idxOf (D.ys R_idx)) (Ω₀.idxOf (D.xs R_idx)) (Ω₀.idxOf a)) := by
    intro Ω₀ hnd0 hmem0 r hsub
    let Ω' := Ω₀.rotate r
    have hnd' : Ω'.Nodup := List.nodup_rotate.mpr hnd0
    have hxL_X := D.xs_mem_X L; have hxR_X := D.xs_mem_X R_idx
    have hyL_Y := D.ys_mem_Y L; have hyR_Y := D.ys_mem_Y R_idx
    have hxL_0 : D.xs L ∈ Ω₀ := (hmem0 _).mpr (isSegmentList_subset hP.2.2.1 _ hxL_X)
    have hxR_0 : D.xs R_idx ∈ Ω₀ := (hmem0 _).mpr (isSegmentList_subset hP.2.2.1 _ hxR_X)
    have hyL_0 : D.ys L ∈ Ω₀ := (hmem0 _).mpr (isSegmentList_subset hP.2.2.2.1 _ hyL_Y)
    have hyR_0 : D.ys R_idx ∈ Ω₀ := (hmem0 _).mpr (isSegmentList_subset hP.2.2.2.1 _ hyR_Y)
    have ha_0 : a ∈ Ω₀ := (hmem0 _).mpr ha_S
    have hxs_lt : X.idxOf (D.xs L) < X.idxOf (D.xs R_idx) := D.xs_idxOf_strictMono hS hP hLR_lt
    have hys_lt : Y.idxOf (D.ys R_idx) < Y.idxOf (D.ys L) := D.ys_idxOf_strictAnti hS hP hLR_lt
    have hlt_xLxR : Ω'.idxOf (D.xs L) < Ω'.idxOf (D.xs R_idx) := by
      have h2 := sublist_idxOf_lt hsub hnd' (i := X.idxOf (D.xs L)) (j := X.idxOf (D.xs R_idx))
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hxL_X; omega)
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hxR_X; omega) hxs_lt
      simpa [List.getElem_append_left (List.idxOf_lt_length_iff.mpr hxL_X),
             List.getElem_append_left (List.idxOf_lt_length_iff.mpr hxR_X)] using h2
    have hlt_xRyR : Ω'.idxOf (D.xs R_idx) < Ω'.idxOf (D.ys R_idx) := by
      have h2 := sublist_idxOf_lt hsub hnd' (i := X.idxOf (D.xs R_idx)) (j := X.length + Y.idxOf (D.ys R_idx))
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hxR_X; omega)
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hyR_Y; omega)
        (by have := List.idxOf_lt_length_iff.mpr hxR_X; omega)
      simp only [List.getElem_append_left (List.idxOf_lt_length_iff.mpr hxR_X),
        List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem_idxOf] at h2
      exact h2
    have hlt_yRyL : Ω'.idxOf (D.ys R_idx) < Ω'.idxOf (D.ys L) := by
      have h2 := sublist_idxOf_lt hsub hnd' (i := X.length + Y.idxOf (D.ys R_idx)) (j := X.length + Y.idxOf (D.ys L))
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hyR_Y; omega)
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hyL_Y; omega) (by omega)
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem_idxOf] at h2
      exact h2
    have ha_pos : (Ω'.idxOf (D.xs L) < Ω'.idxOf a ∧ Ω'.idxOf a < Ω'.idxOf (D.xs R_idx)) ∨
        (Ω'.idxOf (D.ys R_idx) < Ω'.idxOf a ∧ Ω'.idxOf a < Ω'.idxOf (D.ys L)) := by
      rcases ha with haX | haY
      · left
        rcases (mem_subSlice_iff (le_of_lt hxs_lt)
          (List.idxOf_lt_length_iff.mpr hxR_X) a).mp haX with ⟨k, hk1, hk2, hklt, rfl⟩
        have hk_gt : X.idxOf (D.xs L) < k := lt_of_le_of_ne hk1 fun heq =>
          ha_not.1 (by subst heq; exact List.getElem_idxOf _)
        have hk_lt : k < X.idxOf (D.xs R_idx) := lt_of_le_of_ne hk2 fun heq =>
          ha_not.2.1 (by subst heq; exact List.getElem_idxOf _)
        have h1 := sublist_idxOf_lt hsub hnd' (i := X.idxOf (D.xs L)) (j := k)
          (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) hk_gt
        have h2 := sublist_idxOf_lt hsub hnd' (i := k) (j := X.idxOf (D.xs R_idx))
          (by rw [List.length_append]; omega) (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hxR_X; omega) hk_lt
        simp only [List.getElem_append_left hklt, List.getElem_append_left (List.idxOf_lt_length_iff.mpr hxL_X),
          List.getElem_append_left (List.idxOf_lt_length_iff.mpr hxR_X), List.getElem_idxOf] at h1 h2
        exact ⟨h1, h2⟩
      · right
        rcases (mem_subSlice_iff (le_of_lt hys_lt)
          (List.idxOf_lt_length_iff.mpr hyL_Y) a).mp haY with ⟨k, hk1, hk2, hklt, rfl⟩
        have hk_gt : Y.idxOf (D.ys R_idx) < k := lt_of_le_of_ne hk1 fun heq =>
          ha_not.2.2.2 (by subst heq; exact List.getElem_idxOf _)
        have hk_lt : k < Y.idxOf (D.ys L) := lt_of_le_of_ne hk2 fun heq =>
          ha_not.2.2.1 (by subst heq; exact List.getElem_idxOf _)
        have h1 := sublist_idxOf_lt hsub hnd' (i := X.length + Y.idxOf (D.ys R_idx)) (j := X.length + k)
          (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) (by omega)
        have h2 := sublist_idxOf_lt hsub hnd' (i := X.length + k) (j := X.length + Y.idxOf (D.ys L))
          (by rw [List.length_append]; omega) (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hyL_Y; omega) (by omega)
        simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem_idxOf] at h1 h2
        exact ⟨h1, h2⟩
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hxj_X := D.xs_mem_X j
      have hxj_0 : D.xs j ∈ Ω₀ := (hmem0 _).mpr (isSegmentList_subset hP.2.2.1 _ hxj_X)
      have hlt_jL : Ω'.idxOf (D.xs j) < Ω'.idxOf (D.xs L) := by
        have h2 := sublist_idxOf_lt hsub hnd' (i := X.idxOf (D.xs j)) (j := X.idxOf (D.xs L))
          (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hxj_X; omega)
          (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hxL_X; omega)
          (D.xs_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr hj))
        simpa [List.getElem_append_left (List.idxOf_lt_length_iff.mpr hxj_X),
               List.getElem_append_left (List.idxOf_lt_length_iff.mpr hxL_X)] using h2
      exact cyclicBetween_of_rot_ord_ni hnd0 r hxL_0 hyL_0 ha_0 hxj_0
        (by change Ω'.idxOf _ < Ω'.idxOf _; rcases ha_pos with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)
        (by change Ω'.idxOf _ < Ω'.idxOf _; rcases ha_pos with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega) (Or.inl hlt_jL)
    · have hxj_X := D.xs_mem_X j
      have hxj_0 : D.xs j ∈ Ω₀ := (hmem0 _).mpr (isSegmentList_subset hP.2.2.1 _ hxj_X)
      have hlt_Rj : Ω'.idxOf (D.xs R_idx) < Ω'.idxOf (D.xs j) := by
        have h2 := sublist_idxOf_lt hsub hnd' (i := X.idxOf (D.xs R_idx)) (j := X.idxOf (D.xs j))
          (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hxR_X; omega)
          (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hxj_X; omega)
          (D.xs_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr hj))
        simpa [List.getElem_append_left (List.idxOf_lt_length_iff.mpr hxR_X),
               List.getElem_append_left (List.idxOf_lt_length_iff.mpr hxj_X)] using h2
      have hlt_jyR : Ω'.idxOf (D.xs j) < Ω'.idxOf (D.ys R_idx) := by
        have h2 := sublist_idxOf_lt hsub hnd' (i := X.idxOf (D.xs j)) (j := X.length + Y.idxOf (D.ys R_idx))
          (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hxj_X; omega)
          (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hyR_Y; omega)
          (by have := List.idxOf_lt_length_iff.mpr hxj_X; omega)
        simp only [List.getElem_append_left (List.idxOf_lt_length_iff.mpr hxj_X),
          List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem_idxOf] at h2
        exact h2
      exact cyclicBetween_of_rot_ord_ni hnd0 r hxR_0 hyR_0 hxj_0 ha_0 hlt_Rj hlt_jyR
        (by rcases ha_pos with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Or.inl h2
            · exact Or.inr h1)
  rcases hP.2.2.2.2.2.1 with ⟨r, hr⟩ | ⟨r, hr⟩
  · obtain ⟨hL, hR'⟩ := hboth S.sites hndS (fun _ => Iff.rfl) r hr
    exact ⟨fun j hj => Or.inl (hL j hj), fun j hj => Or.inr (hR' j hj)⟩
  · obtain ⟨hL, hR'⟩ := hboth S.sites.reverse (List.nodup_reverse.mpr hndS) (fun _ => List.mem_reverse) r hr
    have hxL_S : D.xs L ∈ S.sites := isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X L)
    have hxR_S : D.xs R_idx ∈ S.sites := isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X R_idx)
    have hyL_S : D.ys L ∈ S.sites := isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y L)
    have hyR_S : D.ys R_idx ∈ S.sites := isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y R_idx)
    have hxL_ne_yL : D.xs L ≠ D.ys L := fun h => Set.disjoint_left.mp hP.2.2.2.2.1 (D.xs_mem_X L) (h ▸ D.ys_mem_Y L)
    have hxR_ne_yR : D.xs R_idx ≠ D.ys R_idx := fun h => Set.disjoint_left.mp hP.2.2.2.2.1 (D.xs_mem_X R_idx) (h ▸ D.ys_mem_Y R_idx)
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hxj_S : D.xs j ∈ S.sites := isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X j)
      have hne_jL : D.xs j ≠ D.xs L := fun h =>
        ne_of_lt (D.xs_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr hj)) (congrArg (List.idxOf · X) h)
      have hne_jyL : D.xs j ≠ D.ys L := fun h => Set.disjoint_left.mp hP.2.2.2.2.1 (D.xs_mem_X j) (h ▸ D.ys_mem_Y L)
      obtain ⟨g1, g2⟩ := cyclicBetween_rev_ni hndS hxL_S hyL_S ha_S hxj_S hxL_ne_yL ha_not.1 ha_not.2.2.1 hne_jL hne_jyL (hL j hj).1 (hL j hj).2
      exact Or.inr ⟨g2, g1⟩
    · have hxj_S : D.xs j ∈ S.sites := isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X j)
      have hne_jR : D.xs j ≠ D.xs R_idx := fun h =>
        ne_of_gt (D.xs_idxOf_strictMono hS hP (Fin.mk_lt_mk.mpr hj)) (congrArg (List.idxOf · X) h)
      have hne_jyR : D.xs j ≠ D.ys R_idx := fun h => Set.disjoint_left.mp hP.2.2.2.2.1 (D.xs_mem_X j) (h ▸ D.ys_mem_Y R_idx)
      obtain ⟨g1, g2⟩ := cyclicBetween_rev_ni hndS hxR_S hyR_S hxj_S ha_S hxR_ne_yR hne_jR hne_jyR ha_not.2.1 ha_not.2.2.2 (hR' j hj).1 (hR' j hj).2
      exact Or.inl ⟨g2, g1⟩


end Wall

end MinorDecomp

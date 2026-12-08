module

public import MinorDecomp.Wall.Claim13AMaskAlgo
import WordRAM.Std.Bfs
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-Time Word-RAM Escape-Path BFS for Claim 13.A (`[RS95, (9.4)]`)

This file implements and verifies `escapeBfs` (via `escapeScan` and `escapeReconstruct`), a
deterministic `O(n + m + 1)`-time Word-RAM multi-source BFS on the CSR adjacency `(o, nb)` of a
valid graph `G_off`:

Given vertex subsets `S = markSet M_src`, `T = markSet M_tgt`, `B = markSet M_blk` with
`Disjoint S T`, `escapeBfs` finds a simple path `vs` in `G_off` from `T` back to `S` whose
internal vertices avoid `B`, writing `vs` into `pathBuf[0 .. len - 1]` and returning `len ≥ 2`,
or returns `0` certifying that no such path exists in `G_off`.

This single primitive serves both roles inside `[RS95, (9.4)]`:
1. **Dividingness test** (`S = W_sub.insideVerts`, `T = W.verts \ W_sub.verts`, `B = W.verts`):
   returns `0` iff `H_sub` is dividing in `G' = (G \ Z) ∪ W`, and otherwise returns a valid
   `H`-path witness (`GM13.IsHPathWithEnds`).
2. **Spider-forest extension** (`S = W_sub.insideVerts`, `T = (W.verts \ W_sub.verts) ∪ V(F)`,
   `B = W.verts ∪ V(F)`): returns a simple ray from `V(F) ∪ (W \ W_sub)` back to
   `W_sub.insideVerts` internally disjoint from `W ∪ V(F)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

namespace MinorDecomp.Wall

/-! ## 1. Pure edge relation, escape paths, and BFS state -/

/-- Incidence-level adjacency in `G`: some edge of `G` joins `u` and `v`. -/
def hasEdge (G : Graph) (u v : ℕ) : Prop :=
  ∃ e ∈ G.edges, Joins e u v

lemma hasEdge_symm {G : Graph} {u v : ℕ} (h : hasEdge G u v) : hasEdge G v u := by
  rcases h with ⟨e, he, h1 | h2⟩
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h2⟩

lemma hasEdge_lt {G : Graph} (hG : G.IsValid) {u v : ℕ} (h : hasEdge G u v) :
    u < G.n ∧ v < G.n := by
  rcases h with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hG e he
  · exact (hG e he).symm

lemma mem_incNbrList_hasEdge_iff (G : Graph) (u v : ℕ) :
    v ∈ incNbrList G u ↔ hasEdge G u v :=
  mem_incNbrList_iff

lemma hasEdge_iff_exists_fin (G : Graph) (u v : ℕ) :
    hasEdge G u v ↔ ∃ e : Fin G.m, Joins (G.edge e) u v := by
  constructor
  · rintro ⟨e, he, hj⟩
    rcases List.mem_iff_getElem.mp he with ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, hj⟩
  · rintro ⟨e, hj⟩
    exact ⟨G.edge e, List.getElem_mem e.2, hj⟩

/-- A simple path `vs` in `G_off` from `T` back to `S` internally avoiding `B`. -/
def IsEscapePath (G_off : Graph) (S T B : Set ℕ) (vs : List ℕ) : Prop :=
  2 ≤ vs.length ∧
  vs.Nodup ∧
  (∀ v ∈ vs, v < G_off.n) ∧
  vs.headD 0 ∈ T ∧
  vs.getLastD 0 ∈ S ∧
  (∀ i, 0 < i → i + 1 < vs.length → vs.getD i 0 ∉ B ∧ vs.getD i 0 ∉ T ∧ vs.getD i 0 ∉ S) ∧
  (∀ i (hi : i + 1 < vs.length),
    hasEdge G_off (vs[i]'(by wr_omega)) (vs[i + 1]'hi))

/-- A single-step relaxation of neighbor `v` from `u` during `escapeScan`. -/
def escRelax (n u : ℕ) (M_tgt M_blk : List ℕ) (st : List ℕ × List ℕ) (v : ℕ) : List ℕ × List ℕ :=
  if st.1.getD v 0 = n then
    if M_tgt.getD v 0 ≠ 0 then
      (st.1.set v u, st.2)
    else if M_blk.getD v 0 = 0 then
      (st.1.set v u, st.2 ++ [v])
    else st
  else st

/-- Scan a neighbor list `vs` of `u`. -/
def escScan (n u : ℕ) (M_tgt M_blk : List ℕ) (st : List ℕ × List ℕ) (vs : List ℕ) : List ℕ × List ℕ :=
  vs.foldl (escRelax n u M_tgt M_blk) st

lemma escScan_cons (n u : ℕ) (M_tgt M_blk : List ℕ) (st : List ℕ × List ℕ) (v : ℕ) (vs : List ℕ) :
    escScan n u M_tgt M_blk st (v :: vs) =
      escScan n u M_tgt M_blk (escRelax n u M_tgt M_blk st v) vs := rfl

/-- Prefix of seeding sources `0 .. k - 1` into `(par, Qs)`. -/
def escSeedPrefix (n : ℕ) (M_src : List ℕ) : ℕ → List ℕ × List ℕ
  | 0 => (List.replicate n n, [])
  | k + 1 =>
    let (par, Qs) := escSeedPrefix n M_src k
    if M_src.getD k 0 ≠ 0 then (par.set k k, Qs ++ [k]) else (par, Qs)

/-- Pure invariant of the escape-BFS state `(par, Qs)` on graph `G_off`. -/
structure EscGood (G_off : Graph) (M_src M_tgt M_blk : List ℕ) (par Qs : List ℕ) : Prop where
  par_len : par.length = G_off.n
  q_nodup : Qs.Nodup
  q_lt : ∀ x ∈ Qs, x < G_off.n
  q_mem_par : ∀ x ∈ Qs, par.getD x 0 < G_off.n
  q_parent : ∀ x ∈ Qs,
    (x ∈ markSet M_src ∧ par.getD x 0 = x) ∨
    (x ∉ markSet M_src ∧ x ∉ markSet M_tgt ∧ x ∉ markSet M_blk ∧
      par.getD x 0 ∈ Qs ∧ hasEdge G_off (par.getD x 0) x ∧
      Qs.idxOf (par.getD x 0) < Qs.idxOf x)
  nonq_par : ∀ v < G_off.n, v ∉ Qs → par.getD v 0 ≠ G_off.n →
    v ∈ markSet M_tgt ∧ par.getD v 0 ∈ Qs ∧ hasEdge G_off (par.getD v 0) v
  src_in_q : ∀ s ∈ markSet M_src, s ∈ Qs ∧ par.getD s 0 = s

private lemma idxOf_append_left {α : Type*} [BEq α] [LawfulBEq α] {xs ys : List α} {a : α}
    (ha : a ∈ xs) : (xs ++ ys).idxOf a = xs.idxOf a := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.cons_append, List.idxOf_cons]
    by_cases hax : x == a
    · simp [hax]
    · have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | h
        · simp at hax
        · exact h
      simp [hax, ih ha']

private lemma idxOf_append_singleton_self {α : Type*} [BEq α] [LawfulBEq α] {xs : List α} {a : α}
    (ha : a ∉ xs) : (xs ++ [a]).idxOf a = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hne : (x == a) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; exact ha (h ▸ List.mem_cons_self)
    have ha' : a ∉ xs := fun h => ha (List.mem_cons_of_mem x h)
    simp [List.cons_append, List.idxOf_cons, hne, ih ha']

private lemma idxOf_lt_length_of_mem {α : Type*} [BEq α] [LawfulBEq α] {xs : List α} {a : α}
    (ha : a ∈ xs) : xs.idxOf a < xs.length :=
  List.idxOf_lt_length_iff.mpr ha

lemma EscGood.q_length_le {G_off : Graph} {M_src M_tgt M_blk par Qs : List ℕ}
    (hg : EscGood G_off M_src M_tgt M_blk par Qs) : Qs.length ≤ G_off.n :=
  length_le_of_nodup hg.q_nodup hg.q_lt

lemma EscGood.q_length_lt_of_unvisited {G_off : Graph} {M_src M_tgt M_blk par Qs : List ℕ}
    (hg : EscGood G_off M_src M_tgt M_blk par Qs) {v : ℕ} (hv : v < G_off.n)
    (hunv : par.getD v 0 = G_off.n) : Qs.length < G_off.n := by
  have hnot : v ∉ Qs := fun h => (Nat.ne_of_lt (hg.q_mem_par v h)) hunv
  have hle := length_le_of_nodup (List.nodup_cons.2 ⟨hnot, hg.q_nodup⟩)
    (fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exacts [hv, hg.q_lt x hx])
  simpa using hle

lemma EscGood.par_le {G_off : Graph} {M_src M_tgt M_blk par Qs : List ℕ}
    (hg : EscGood G_off M_src M_tgt M_blk par Qs) :
    ∀ v < G_off.n, par.getD v 0 ≤ G_off.n := by
  intro v hv
  by_cases hq : v ∈ Qs
  · exact le_of_lt (hg.q_mem_par v hq)
  · by_cases heq : par.getD v 0 = G_off.n
    · wr_omega
    · exact le_of_lt (hg.q_lt _ (hg.nonq_par v hv hq heq).2.1)

lemma escSeedPrefix_len (n : ℕ) (M_src : List ℕ) (k : ℕ) :
    (escSeedPrefix n M_src k).1.length = n := by
  induction k with
  | zero => simp [escSeedPrefix]
  | succ k ih =>
    simp only [escSeedPrefix]
    split_ifs <;> simp [ih]

lemma escSeedPrefix_props {n : ℕ} (M_src : List ℕ) (_hM : M_src.length = n) (k : ℕ) (hk : k ≤ n) :
    let (par, Qs) := escSeedPrefix n M_src k
    par.length = n ∧ Qs.Nodup ∧ (∀ x ∈ Qs, x < k) ∧
    (∀ v < n, v ∈ Qs ↔ v < k ∧ M_src.getD v 0 ≠ 0) ∧
    (∀ v < n, (v ∈ Qs ∧ par.getD v 0 = v) ∨ (v ∉ Qs ∧ par.getD v 0 = n)) := by
  induction k with
  | zero =>
    refine ⟨by simp, List.nodup_nil, by simp, ?_, ?_⟩
    · intro v _; simp
    · intro v hv; right
      refine ⟨by simp, ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
  | succ k ih =>
    rcases ih (by wr_omega) with ⟨hlen, hnd, hlt, hmem, hpar⟩
    simp only [escSeedPrefix]
    split_ifs with hsrc
    · have hk_not : k ∉ (escSeedPrefix n M_src k).2 := fun h => by have := hlt k h; wr_omega
      refine ⟨by simp [hlen],
        List.nodup_append.2 ⟨hnd, List.nodup_singleton k, fun a ha b hb => by
          simp only [List.mem_singleton] at hb; subst hb; intro heq; exact hk_not (heq ▸ ha)⟩,
        ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · have := hlt x hx; wr_omega
        · simp only [List.mem_singleton] at hx; wr_omega
      · intro v hv
        rw [List.mem_append, List.mem_singleton, hmem v hv]
        constructor
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨by wr_omega, h2⟩
          · exact ⟨Nat.lt_succ_self _, hsrc⟩
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt' | heq
          · exact Or.inl ⟨hlt', h2⟩
          · exact Or.inr heq
      · intro v hv
        by_cases hvk : v = k
        · subst hvk; left
          refine ⟨List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
          rw [getD_set_self (by wr_omega)]
        · rw [getD_set_ne hvk, List.mem_append, List.mem_singleton]
          rcases hpar v hv with ⟨hm, hp⟩ | ⟨hm, hp⟩
          · exact Or.inl ⟨Or.inl hm, hp⟩
          · exact Or.inr ⟨by simp [hm, hvk], hp⟩
    · refine ⟨hlen, hnd, fun x hx => by have := hlt x hx; wr_omega, ?_, hpar⟩
      intro v hv
      rw [hmem v hv]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨by wr_omega, h2⟩
      · intro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt' | heq
        · exact ⟨hlt', h2⟩
        · subst heq; exact (hsrc h2).elim

lemma escSeed_good (G_off : Graph) (M_src M_tgt M_blk : List ℕ)
    (hS : M_src.length = G_off.n) :
    EscGood G_off M_src M_tgt M_blk (escSeedPrefix G_off.n M_src G_off.n).1
      (escSeedPrefix G_off.n M_src G_off.n).2 := by
  rcases escSeedPrefix_props M_src hS G_off.n le_rfl with ⟨hlen, hnd, hlt, hmem, hpar⟩
  refine ⟨hlen, hnd, hlt, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hpar x (hlt x hx) with ⟨_, hp⟩ | ⟨hnot, _⟩
    · rw [hp]; exact hlt x hx
    · exact (hnot hx).elim
  · intro x hx
    left
    have hxlt := hlt x hx
    rcases hpar x hxlt with ⟨_, hp⟩ | ⟨hnot, _⟩
    · exact ⟨⟨by wr_omega, ((hmem x hxlt).mp hx).2⟩, hp⟩
    · exact (hnot hx).elim
  · intro v hv hnot hne
    rcases hpar v hv with ⟨hm, _⟩ | ⟨_, hp⟩
    · exact (hnot hm).elim
    · exact (hne hp).elim
  · intro s ⟨hs1, hs2⟩
    have hlt' : s < G_off.n := by wr_omega
    have hmq : s ∈ (escSeedPrefix G_off.n M_src G_off.n).2 := (hmem s hlt').mpr ⟨hlt', hs2⟩
    rcases hpar s hlt' with ⟨_, hp⟩ | ⟨hnot, _⟩
    · exact ⟨hmq, hp⟩
    · exact (hnot hmq).elim

lemma EscGood.relax {G_off : Graph} {M_src M_tgt M_blk par Qs : List ℕ}
    (hT : M_tgt.length = G_off.n) (hB : M_blk.length = G_off.n)
    (hg : EscGood G_off M_src M_tgt M_blk par Qs) {u v : ℕ}
    (hu : u ∈ Qs) (hv : v < G_off.n) (hadj : hasEdge G_off u v) :
    let st' := escRelax G_off.n u M_tgt M_blk (par, Qs) v
    EscGood G_off M_src M_tgt M_blk st'.1 st'.2 ∧
    (∃ new, st'.2 = Qs ++ new ∧ (∀ x ∈ new, x = v ∧ x ∉ Qs)) ∧
    (v ∈ markSet M_tgt ∨ v ∉ markSet M_blk → st'.1.getD v 0 ≠ G_off.n) ∧
    (v ∉ markSet M_tgt ∧ v ∉ markSet M_blk → v ∈ st'.2) ∧
    (∀ w < G_off.n, par.getD w 0 ≠ G_off.n → st'.1.getD w 0 = par.getD w 0) := by
  have hu_lt : u < G_off.n := hg.q_lt u hu
  have hplen : par.length = G_off.n := hg.par_len
  unfold escRelax
  dsimp only
  split_ifs with hunv htgt hblk
  · have hv_notq : v ∉ Qs := fun h => (Nat.ne_of_lt (hg.q_mem_par v h)) hunv
    have hvT : v ∈ markSet M_tgt := ⟨by wr_omega, htgt⟩
    refine ⟨⟨by simp [hplen], hg.q_nodup, hg.q_lt, ?_, ?_, ?_, ?_⟩,
      ⟨[], by simp, by simp⟩,
      fun _ => by rw [getD_set_self (by wr_omega)]; wr_omega,
      fun h => (h.1 hvT).elim,
      fun w hw hne => by rw [getD_set_ne (by intro h; subst h; exact hne hunv)]⟩
    · intro x hx
      rw [getD_set_ne (by intro h; subst h; exact hv_notq hx)]
      exact hg.q_mem_par x hx
    · intro x hx
      rw [getD_set_ne (by intro h; subst h; exact hv_notq hx)]
      exact hg.q_parent x hx
    · intro w hw hwnot hne
      by_cases hwv : w = v
      · subst hwv; rw [getD_set_self (by wr_omega)]; exact ⟨hvT, hu, hadj⟩
      · rw [getD_set_ne hwv] at hne ⊢; exact hg.nonq_par w hw hwnot hne
    · intro s hs
      rcases hg.src_in_q s hs with ⟨hsq, hsp⟩
      rw [getD_set_ne (by intro h; subst h; exact hv_notq hsq)]
      exact ⟨hsq, hsp⟩
  · have hv_notq : v ∉ Qs := fun h => (Nat.ne_of_lt (hg.q_mem_par v h)) hunv
    have hv_notsrc : v ∉ markSet M_src := fun h => hv_notq (hg.src_in_q v h).1
    have hv_nottgt : v ∉ markSet M_tgt := fun h => htgt h.2
    have hv_notblk : v ∉ markSet M_blk := fun h => h.2 hblk
    have hnd' : (Qs ++ [v]).Nodup := List.nodup_append.2 ⟨hg.q_nodup, List.nodup_singleton v,
      fun a ha b hb => by simp only [List.mem_singleton] at hb; subst hb; intro h; exact hv_notq (h ▸ ha)⟩
    refine ⟨⟨by simp [hplen], hnd', ?_, ?_, ?_, ?_, ?_⟩,
      ⟨[v], rfl, fun x hx => by simp only [List.mem_singleton] at hx; exact ⟨hx, hx ▸ hv_notq⟩⟩,
      fun _ => by rw [getD_set_self (by wr_omega)]; wr_omega,
      fun _ => List.mem_append_right _ (List.mem_singleton_self _),
      fun w hw hne => by rw [getD_set_ne (by intro h; subst h; exact hne hunv)]⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hg.q_lt x hx
      · simp only [List.mem_singleton] at hx; subst hx; exact hv
    · intro x hx
      dsimp only at hx
      rcases List.mem_append.1 hx with hx1 | hx2
      · rw [getD_set_ne (by intro h; subst h; exact hv_notq hx1)]
        exact hg.q_mem_par x hx1
      · simp only [List.mem_singleton] at hx2; subst hx2
        rw [getD_set_self (by wr_omega)]; exact hu_lt
    · intro x hx
      dsimp only at hx
      rcases List.mem_append.1 hx with hx1 | hx2
      · rw [getD_set_ne (by intro h; subst h; exact hv_notq hx1)]
        rcases hg.q_parent x hx1 with h1 | ⟨h1, h2, h3, h4, h5, h6⟩
        · exact Or.inl h1
        · refine Or.inr ⟨h1, h2, h3, List.mem_append_left _ h4, h5, ?_⟩
          rw [idxOf_append_left h4, idxOf_append_left hx1]; exact h6
      · simp only [List.mem_singleton] at hx2; subst hx2
        right
        rw [getD_set_self (by wr_omega), idxOf_append_left hu, idxOf_append_singleton_self hv_notq]
        exact ⟨hv_notsrc, hv_nottgt, hv_notblk, List.mem_append_left _ hu, hadj,
          idxOf_lt_length_of_mem hu⟩
    · intro w hw hwnot hne
      have hwv : w ≠ v := fun h => hwnot (h ▸ List.mem_append_right _ (List.mem_singleton_self _))
      have hwnot' : w ∉ Qs := fun h => hwnot (List.mem_append_left _ h)
      rw [getD_set_ne hwv] at hne ⊢
      rcases hg.nonq_par w hw hwnot' hne with ⟨h1, h2, h3⟩
      exact ⟨h1, List.mem_append_left _ h2, h3⟩
    · intro s hs
      rcases hg.src_in_q s hs with ⟨hsq, hsp⟩
      rw [getD_set_ne (by intro h; subst h; exact hv_notq hsq)]
      exact ⟨List.mem_append_left _ hsq, hsp⟩
  · refine ⟨hg, ⟨[], by simp, by simp⟩, ?_, ?_, fun _ _ _ => rfl⟩
    · rintro (hT' | hB')
      · exact (htgt hT'.2).elim
      · exact (hB' ⟨by wr_omega, hblk⟩).elim
    · rintro ⟨_, hB'⟩; exact (hB' ⟨by wr_omega, hblk⟩).elim
  · refine ⟨hg, ⟨[], by simp, by simp⟩, fun _ => hunv, ?_, fun _ _ _ => rfl⟩
    rintro ⟨hT', _⟩
    by_contra hv_notq
    exact hT' (hg.nonq_par v hv hv_notq hunv).1

lemma escScan_spec {G_off : Graph} {M_src M_tgt M_blk : List ℕ}
    (hT : M_tgt.length = G_off.n) (hB : M_blk.length = G_off.n) {u : ℕ}
    (vs : List ℕ) (hvs : ∀ v ∈ vs, v < G_off.n ∧ hasEdge G_off u v) :
    ∀ {par Qs : List ℕ}, EscGood G_off M_src M_tgt M_blk par Qs → u ∈ Qs →
      let st' := escScan G_off.n u M_tgt M_blk (par, Qs) vs
      EscGood G_off M_src M_tgt M_blk st'.1 st'.2 ∧
      (∃ new, st'.2 = Qs ++ new) ∧
      (∀ v ∈ vs, (v ∈ markSet M_tgt ∨ v ∉ markSet M_blk) → st'.1.getD v 0 ≠ G_off.n) ∧
      (∀ v ∈ vs, v ∉ markSet M_tgt ∧ v ∉ markSet M_blk → v ∈ st'.2) ∧
      (∀ w < G_off.n, par.getD w 0 ≠ G_off.n → st'.1.getD w 0 = par.getD w 0) := by
  induction vs with
  | nil =>
    intro par Qs hg _
    exact ⟨hg, ⟨[], by simp [escScan]⟩, by simp, by simp, fun _ _ _ => rfl⟩
  | cons v vs ih =>
    intro par Qs hg hu
    have hv := hvs v (List.mem_cons_self)
    have hvs' : ∀ y ∈ vs, y < G_off.n ∧ hasEdge G_off u y := fun y hy => hvs y (List.mem_cons_of_mem v hy)
    rcases hg.relax hT hB hu hv.1 hv.2 with ⟨hg1, ⟨new1, hq1, _⟩, h1_par, h1_q, h1_pres⟩
    have hu1 : u ∈ (escRelax G_off.n u M_tgt M_blk (par, Qs) v).2 := by
      rw [hq1]; exact List.mem_append_left _ hu
    rcases ih hvs' hg1 hu1 with ⟨hg2, ⟨new2, hq2⟩, h2_par, h2_q, h2_pres⟩
    refine ⟨hg2, ⟨new1 ++ new2, by rw [escScan_cons, hq2, hq1, List.append_assoc]⟩,
      ?_, ?_, ?_⟩
    · intro y hy hcond
      rcases List.mem_cons.1 hy with rfl | hy
      · have hne1 := h1_par hcond
        rw [escScan_cons, h2_pres y hv.1 hne1]; exact hne1
      · exact h2_par y hy hcond
    · intro y hy hcond
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [escScan_cons, hq2]; exact List.mem_append_left _ (h1_q hcond)
      · exact h2_q y hy hcond
    · intro w hw hne
      rw [escScan_cons, h2_pres w hw (by rw [h1_pres w hw hne]; exact hne),
        h1_pres w hw hne]

/-! ## 2. Completeness & path-reconstruction soundness -/

/-- Pure parent-pointer walk reconstruction starting from `cur` with fuel `fuel`. -/
def escReconstructList (par : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, cur =>
    let p := par.getD cur 0
    if p = cur then [cur]
    else cur :: escReconstructList par fuel p

private lemma escReconstructList_q_sound {G_off : Graph} {M_src M_tgt M_blk par Qs : List ℕ}
    (hg : EscGood G_off M_src M_tgt M_blk par Qs) :
    ∀ (fuel cur : ℕ), cur ∈ Qs → Qs.idxOf cur < fuel →
      let l := escReconstructList par fuel cur
      l ≠ [] ∧
      l.Nodup ∧
      (∀ x ∈ l, x ∈ Qs ∧ Qs.idxOf x ≤ Qs.idxOf cur) ∧
      l.headD 0 = cur ∧
      l.getLastD 0 ∈ markSet M_src ∧
      (∀ i, i + 1 < l.length →
        l.getD i 0 ∉ markSet M_src ∧ l.getD i 0 ∉ markSet M_tgt ∧ l.getD i 0 ∉ markSet M_blk) ∧
      (∀ i (hi : i + 1 < l.length), hasEdge G_off (l[i]'(by wr_omega)) (l[i + 1]'hi)) := by
  intro fuel
  induction fuel with
  | zero => intro cur _ hlt; wr_omega
  | succ fuel ih =>
    intro cur hcur hlt
    simp only [escReconstructList]
    split_ifs with heq
    · rcases hg.q_parent cur hcur with ⟨hsrc, _⟩ | ⟨_, _, _, _, _, hidx⟩
      · refine ⟨List.cons_ne_nil _ _, List.nodup_singleton _, ?_, rfl, hsrc, ?_, ?_⟩
        · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨hcur, le_rfl⟩
        · intro i hi; simp at hi
        · intro i hi; simp at hi
      · rw [heq] at hidx; exact (Nat.lt_irrefl _ hidx).elim
    · rcases hg.q_parent cur hcur with ⟨_, hpeq⟩ | ⟨hns, hnt, hnb, hpq, hadj, hidx⟩
      · exact (heq hpeq).elim
      · have hp_lt : Qs.idxOf (par.getD cur 0) < fuel := by wr_omega
        rcases ih (par.getD cur 0) hpq hp_lt with
          ⟨hne, hnd, hmem, hhead, hlast, hint, hadjs⟩
        have hcur_not : cur ∉ escReconstructList par fuel (par.getD cur 0) := by
          intro h; have := (hmem cur h).2; wr_omega
        refine ⟨List.cons_ne_nil _ _, List.nodup_cons.2 ⟨hcur_not, hnd⟩, ?_, rfl, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨hcur, le_rfl⟩
          · exact ⟨(hmem x hx).1, le_trans (hmem x hx).2 (le_of_lt hidx)⟩
        · cases hl : escReconstructList par fuel (par.getD cur 0) with
          | nil => exact (hne hl).elim
          | cons a as =>
            rw [hl] at hlast
            exact hlast
        · intro i hi
          cases i with
          | zero => exact ⟨hns, hnt, hnb⟩
          | succ i' =>
            have hi' : i' + 1 < (escReconstructList par fuel (par.getD cur 0)).length := by
              simpa using hi
            simpa using hint i' hi'
        · intro i hi
          cases i with
          | zero =>
            obtain ⟨a, as, hl⟩ := List.exists_cons_of_ne_nil hne
            rw [hl] at hhead
            have ha : a = par.getD cur 0 := hhead
            subst ha
            simp only [hl, List.getElem_cons_zero, List.getElem_cons_succ]
            exact hasEdge_symm hadj
          | succ i' =>
            have hi' : i' + 1 < (escReconstructList par fuel (par.getD cur 0)).length := by
              simpa using hi
            exact hadjs i' hi'

theorem escReconstruct_sound {G_off : Graph} {M_src M_tgt M_blk par Qs : List ℕ}
    (hg : EscGood G_off M_src M_tgt M_blk par Qs) {found : ℕ}
    (hf_lt : found < G_off.n) (hf_tgt : found ∈ markSet M_tgt) (hf_vis : par.getD found 0 ≠ G_off.n)
    (hdisj : Disjoint (markSet M_src) (markSet M_tgt)) :
    let u := par.getD found 0
    let vs := found :: escReconstructList par G_off.n u
    IsEscapePath G_off (markSet M_src) (markSet M_tgt) (markSet M_blk) vs ∧
    vs.length ≤ G_off.n := by
  have hf_notq : found ∉ Qs := by
    intro hq
    rcases hg.q_parent found hq with ⟨hs, _⟩ | ⟨_, hnt, _⟩
    · exact Set.disjoint_left.mp hdisj hs hf_tgt
    · exact hnt hf_tgt
  rcases hg.nonq_par found hf_lt hf_notq hf_vis with ⟨_, huq, hadj⟩
  have hu_idx : Qs.idxOf (par.getD found 0) < G_off.n :=
    lt_of_lt_of_le (idxOf_lt_length_of_mem huq) hg.q_length_le
  rcases escReconstructList_q_sound hg G_off.n (par.getD found 0) huq hu_idx with
    ⟨hne, hnd, hmem, hhead, hlast, hint, hadjs⟩
  have hf_notl : found ∉ escReconstructList par G_off.n (par.getD found 0) :=
    fun h => hf_notq (hmem found h).1
  have hnd_all : (found :: escReconstructList par G_off.n (par.getD found 0)).Nodup :=
    List.nodup_cons.2 ⟨hf_notl, hnd⟩
  have hlt_all : ∀ x ∈ found :: escReconstructList par G_off.n (par.getD found 0), x < G_off.n := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hf_lt
    · exact hg.q_lt x (hmem x hx).1
  refine ⟨⟨?_, hnd_all, hlt_all, hf_tgt, ?_, ?_, ?_⟩, length_le_of_nodup hnd_all hlt_all⟩
  · cases hl : escReconstructList par G_off.n (par.getD found 0) with
    | nil => exact (hne hl).elim
    | cons a as => simp
  · cases hl : escReconstructList par G_off.n (par.getD found 0) with
    | nil => exact (hne hl).elim
    | cons a as =>
      rw [hl] at hlast
      exact hlast
  · intro i hi0 hi1
    cases i with
    | zero => wr_omega
    | succ i' =>
      have hi' : i' + 1 < (escReconstructList par G_off.n (par.getD found 0)).length := by
        simpa using hi1
      have h := hint i' hi'
      exact ⟨h.2.2, h.2.1, h.1⟩
  · intro i hi
    cases i with
    | zero =>
      obtain ⟨a, as, hl⟩ := List.exists_cons_of_ne_nil hne
      rw [hl] at hhead
      have ha : a = par.getD found 0 := hhead
      subst ha
      simp only [hl, List.getElem_cons_zero, List.getElem_cons_succ]
      exact hasEdge_symm hadj
    | succ i' =>
      have hi' : i' + 1 < (escReconstructList par G_off.n (par.getD found 0)).length := by
        simpa using hi
      exact hadjs i' hi'

theorem no_escapePath_of_unreached {G_off : Graph} {M_src M_tgt M_blk par Qs : List ℕ}
    (hg : EscGood G_off M_src M_tgt M_blk par Qs)
    (hclosed : ∀ u ∈ Qs, ∀ v ∈ incNbrList G_off u,
      ((v ∈ markSet M_tgt ∨ v ∉ markSet M_blk) → par.getD v 0 ≠ G_off.n) ∧
      ((v ∉ markSet M_tgt ∧ v ∉ markSet M_blk) → v ∈ Qs))
    (hnone : ∀ v < G_off.n, v ∈ markSet M_tgt → par.getD v 0 = G_off.n) :
    ∀ vs, ¬ IsEscapePath G_off (markSet M_src) (markSet M_tgt) (markSet M_blk) vs := by
  intro vs ⟨hlen, _, hlt, hhead, hlast, hint, hadj⟩
  have hmem_back : ∀ k, k < vs.length → 0 < vs.length - 1 - k →
      vs[vs.length - 1 - k]'(by wr_omega) ∈ Qs := by
    intro k
    induction k with
    | zero =>
      intro _ _
      have hidx : vs.length - 1 - 0 = vs.length - 1 := by wr_omega
      have hlast_eq : vs[vs.length - 1]'(by wr_omega) = vs.getLastD 0 := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)]; rfl
      simpa only [hidx, hlast_eq] using (hg.src_in_q _ hlast).1
    | succ k ih =>
      intro hk hpos
      have hu : vs[vs.length - 1 - k]'(by wr_omega) ∈ Qs := ih (by wr_omega) (by wr_omega)
      have ha := hadj (vs.length - 1 - (k + 1)) (by wr_omega)
      have hidx_eq : vs.length - 1 - (k + 1) + 1 = vs.length - 1 - k := by wr_omega
      have ha' : hasEdge G_off (vs[vs.length - 1 - k]'(by wr_omega)) (vs[vs.length - 1 - (k + 1)]'(by wr_omega)) := by
        simpa only [hidx_eq] using hasEdge_symm ha
      have hnbr : vs[vs.length - 1 - (k + 1)]'(by wr_omega) ∈ incNbrList G_off (vs[vs.length - 1 - k]'(by wr_omega)) :=
        (mem_incNbrList_hasEdge_iff G_off _ _).mpr ha'
      have hintk := hint (vs.length - 1 - (k + 1)) hpos (by wr_omega)
      rw [List.getD_eq_getElem _ _ (by wr_omega)] at hintk
      exact (hclosed _ hu _ hnbr).2 ⟨hintk.2.1, hintk.1⟩
  have h1q : vs[1]'(by wr_omega) ∈ Qs := by
    have := hmem_back (vs.length - 2) (by wr_omega) (by wr_omega)
    have hidx : vs.length - 1 - (vs.length - 2) = 1 := by wr_omega
    simpa only [hidx] using this
  have ha0 : hasEdge G_off (vs[1]'(by wr_omega)) (vs[0]'(by wr_omega)) := hasEdge_symm (hadj 0 (by wr_omega))
  have hnbr0 : vs[0]'(by wr_omega) ∈ incNbrList G_off (vs[1]'(by wr_omega)) :=
    (mem_incNbrList_hasEdge_iff G_off _ _).mpr ha0
  have h0eq : vs[0]'(by wr_omega) = vs.headD 0 := by
    cases vs with | nil => simp at hlen | cons a as => rfl
  have h0T : vs[0]'(by wr_omega) ∈ markSet M_tgt := h0eq ▸ hhead
  have h0lt : vs[0]'(by wr_omega) < G_off.n := hlt _ (List.getElem_mem (by wr_omega))
  exact (hclosed _ h1q _ hnbr0).1 (Or.inl h0T) (hnone _ h0lt h0T)

/-! ## 3. Word-RAM Procedure 1: `escapeScan` -/

/-- Scan the neighbors of `u` in `(o, b)`, updating `par` and appending allowed internal vertices
to `q[tl ..]`, returning the new queue tail `tl`. -/
wram_def escapeScan (o, b, n, par, q, mTgt, mBlk, u, tl) {
  lo := mem[o + u]
  hi := mem[o + u + 1]
  v := 0
  for r in lo .. hi {
    v := mem[b + r]
    if mem[par + v] == n {
      if mem[mTgt + v] {
        mem[par + v] := u
      } else {
        if mem[mBlk + v] {
        } else {
          mem[par + v] := u
          mem[q + tl] := v
          tl := tl + 1
        }
      }
    }
  }
  return tl
}

def escapeScanSpec (w : ℕ) :
    Spec (Graph × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (G_off, M_src, M_tgt, M_blk, par, Qs, u) args =>
    ⨆ (o : ℕ) (b : ℕ) (pPar : ℕ) (pQ : ℕ) (pTgt : ℕ) (pBlk : ℕ),
      ⌜args = [o, b, G_off.n, pPar, pQ, pTgt, pBlk, u, Qs.length] ∧
        G_off.IsValid ∧ M_tgt.length = G_off.n ∧ M_blk.length = G_off.n ∧
        EscGood G_off M_src M_tgt M_blk par Qs ∧ u ∈ Qs ∧
        o + G_off.n + 1 < 2 ^ w ∧
        b + start (incNbrList G_off) G_off.n < 2 ^ w ∧
        pPar + G_off.n < 2 ^ w ∧ pQ + G_off.n < 2 ^ w ∧
        pTgt + G_off.n < 2 ^ w ∧ pBlk + G_off.n < 2 ^ w⌝ *
      Assn.adj o b G_off.n (incNbrList G_off) *
      Assn.list pPar par * Assn.list pQ (qcells G_off.n Qs) *
      Assn.list pTgt M_tgt * Assn.list pBlk M_blk
  post := fun (G_off, _M_src, M_tgt, M_blk, par, Qs, u) args tl' =>
    ⨆ (o : ℕ) (b : ℕ) (pPar : ℕ) (pQ : ℕ) (pTgt : ℕ) (pBlk : ℕ),
      let st' := escScan G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u)
      ⌜args = [o, b, G_off.n, pPar, pQ, pTgt, pBlk, u, Qs.length] ∧
        tl' = st'.2.length⌝ *
      Assn.adj o b G_off.n (incNbrList G_off) *
      Assn.list pPar st'.1 * Assn.list pQ (qcells G_off.n st'.2) *
      Assn.list pTgt M_tgt * Assn.list pBlk M_blk

private lemma escScan_take_succ (n u : ℕ) (M_tgt M_blk : List ℕ) (st : List ℕ × List ℕ)
    (vs : List ℕ) {r : ℕ} (hr : r < vs.length) :
    escScan n u M_tgt M_blk st (vs.take (r + 1)) =
      escRelax n u M_tgt M_blk (escScan n u M_tgt M_blk st (vs.take r)) (vs.getD r 0) := by
  rw [escScan, escScan, List.take_add_one, List.getElem?_eq_getElem hr,
    List.getD_eq_getElem _ _ hr, Option.toList_some, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

private def escScanPrefix (n u : ℕ) (M_tgt M_blk : List ℕ) (init : List ℕ × List ℕ) (L : List ℕ) :
    ℕ → List ℕ × List ℕ
  | 0 => init
  | k + 1 => escRelax n u M_tgt M_blk (escScanPrefix n u M_tgt M_blk init L k) (L.getD k 0)

private lemma escScanPrefix_eq_take (n u : ℕ) (M_tgt M_blk : List ℕ) (init : List ℕ × List ℕ)
    (L : List ℕ) : ∀ k ≤ L.length,
    escScanPrefix n u M_tgt M_blk init L k = escScan n u M_tgt M_blk init (L.take k) := by
  intro k
  induction k with
  | zero => intro _; simp [escScanPrefix, escScan]
  | succ k ih =>
    intro hk
    rw [escScanPrefix, ih (by wr_omega), escScan_take_succ _ _ _ _ _ _ (by wr_omega)]

theorem escapeScan_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some escapeScan) :
    Meets w prog f ((escapeScanSpec w).withCost fun (G_off, _, _, _, _, _, u) _ =>
      95 * (incNbrList G_off u).length + 60) := by
  sep_enter ⟨G_off, M_src, M_tgt, M_blk, par, Qs, u⟩ with
    hG hTlen hBlen hgood hu hofit hbfit hparfit hqfit htfit hblfit
  have hu_lt : u < G_off.n := hgood.q_lt u hu
  have hu1_le : u + 1 ≤ G_off.n := by wr_omega
  have hst_u : start (incNbrList G_off) u + (incNbrList G_off u).length =
      start (incNbrList G_off) (u + 1) := (start_succ (incNbrList G_off) u).symm
  have hst_le : start (incNbrList G_off) (u + 1) ≤ start (incNbrList G_off) G_off.n :=
    start_mono (incNbrList G_off) hu1_le
  have hlenT : (targets G_off.n (incNbrList G_off)).length = start (incNbrList G_off) G_off.n :=
    length_targets G_off.n (incNbrList G_off)
  have hlenO : (offsets G_off.n (incNbrList G_off)).length = G_off.n + 1 :=
    length_offsets G_off.n (incNbrList G_off)
  sep_apply (adj_eq o b G_off.n (incNbrList G_off)).symm
  sep_step -- lo := mem[o + u]
  rw [offsets_getElem_eq (incNbrList G_off) (by wr_omega)] at hlo; subst hlo
  sep_step -- hi := mem[o + u + 1]
  rw [offsets_getElem_of_eq (incNbrList G_off) (i := u + 1) (by wr_omega) hu1_le] at hhi; subst hhi
  sep_step -- v := 0
  sep_for (fun r v_t =>
    let st := escScanPrefix G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u)
      (r - start (incNbrList G_off) u)
    ⟨[o, b, G_off.n, pPar, pQ, pTgt, pBlk, u, st.2.length,
      start (incNbrList G_off) u, start (incNbrList G_off) (u + 1), v_t, r],
      start (incNbrList G_off) u ≤ r ∧ r ≤ start (incNbrList G_off) (u + 1),
      80 * (start (incNbrList G_off) (u + 1) - r) + 25,
      [Assn.list o (offsets G_off.n (incNbrList G_off)),
       Assn.list b (targets G_off.n (incNbrList G_off)),
       Assn.list pPar st.1, Assn.list pQ (qcells G_off.n st.2),
       Assn.list pTgt M_tgt, Assn.list pBlk M_blk]⟩) with v_t
  · obtain ⟨idx, rfl⟩ : ∃ idx, r = start (incNbrList G_off) u + idx :=
      ⟨r - start (incNbrList G_off) u, by wr_omega⟩
    have hidx_lt : idx < (incNbrList G_off u).length := by wr_omega
    rw [Nat.add_sub_cancel_left]
    rw [show start (incNbrList G_off) u + idx + 1 - start (incNbrList G_off) u = idx + 1 by wr_omega]
    have htake_vs : ∀ y ∈ (incNbrList G_off u).take idx, y < G_off.n ∧ hasEdge G_off u y := by
      intro y hy
      have hadj := (mem_incNbrList_hasEdge_iff G_off u y).mp (List.mem_of_mem_take hy)
      exact ⟨(hasEdge_lt hG hadj).2, hadj⟩
    have hpre_eq := escScanPrefix_eq_take G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u) idx (by wr_omega)
    have hspec := escScan_spec hTlen hBlen ((incNbrList G_off u).take idx) htake_vs hgood hu
    rw [← hpre_eq] at hspec
    rcases hspec with ⟨hg_cur, _, _, _, _⟩
    have hpar_len := hg_cur.par_len
    have hq_len := length_qcells G_off.n
      (escScanPrefix G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u) idx).2
    have hv_get : (targets G_off.n (incNbrList G_off))[start (incNbrList G_off) u + idx]'(by wr_omega) =
        (incNbrList G_off u).getD idx 0 := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega), targets_getD hu_lt hidx_lt]
    wr_set v_val := (incNbrList G_off u).getD idx 0
    have hv_mem : v_val ∈ incNbrList G_off u := by
      dsimp [v_val]; rw [List.getD_eq_getElem _ _ hidx_lt]; exact List.getElem_mem hidx_lt
    have hv_adj : hasEdge G_off u v_val := (mem_incNbrList_hasEdge_iff G_off u v_val).mp hv_mem
    have hv_lt : v_val < G_off.n := (hasEdge_lt hG hv_adj).2
    have hstep_eq : escScanPrefix G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u) (idx + 1) =
        escRelax G_off.n u M_tgt M_blk
          (escScanPrefix G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u) idx) v_val := rfl
    rw [hstep_eq]
    have hpar_get : (escScanPrefix G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u) idx).1[v_val]'(by wr_omega) =
        (escScanPrefix G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u) idx).1.getD v_val 0 :=
      (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have htgt_get : M_tgt[v_val]'(by wr_omega) = M_tgt.getD v_val 0 :=
      (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hblk_get : M_blk[v_val]'(by wr_omega) = M_blk.getD v_val 0 :=
      (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    sep_step -- v := mem[b + r]
    rw [hv_get] at hv; subst hv
    sep_step -- if mem[par + v] == n
    · have hunv : (escScanPrefix G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u) idx).1.getD v_val 0 = G_off.n := by
        rw [← hpar_get]; exact hcond
      sep_step -- if mem[mTgt + v]
      · have htgt_ne : M_tgt.getD v_val 0 ≠ 0 := by rw [← htgt_get]; exact hcond_1
        have hrel : escRelax G_off.n u M_tgt M_blk
              (escScanPrefix G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u) idx) v_val =
            ((escScanPrefix G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u) idx).1.set v_val u,
             (escScanPrefix G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u) idx).2) := by
          simp only [escRelax, hunv, htgt_ne, ↓reduceIte, ne_eq, not_false_eq_true]
        rw [hrel]
        sep_run
      · have htgt_eq : M_tgt.getD v_val 0 = 0 := by rw [← htgt_get]; exact hcond_1
        sep_step -- if mem[mBlk + v]
        · have hblk_ne : M_blk.getD v_val 0 ≠ 0 := by rw [← hblk_get]; exact hcond_2
          have hrel : escRelax G_off.n u M_tgt M_blk
                (escScanPrefix G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u) idx) v_val =
              escScanPrefix G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u) idx := by
            simp only [escRelax, hunv, htgt_eq, hblk_ne, ↓reduceIte, ne_eq, not_true_eq_false]
          rw [hrel]; sep_run
        · have hblk_eq : M_blk.getD v_val 0 = 0 := by rw [← hblk_get]; exact hcond_2
          have hq_lt := hg_cur.q_length_lt_of_unvisited hv_lt hunv
          have hrel : escRelax G_off.n u M_tgt M_blk
                (escScanPrefix G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u) idx) v_val =
              ((escScanPrefix G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u) idx).1.set v_val u,
               (escScanPrefix G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u) idx).2 ++ [v_val]) := by
            simp only [escRelax, hunv, htgt_eq, hblk_eq, ↓reduceIte, ne_eq, not_true_eq_false]
          have hqapp := qcells_append G_off.n
            (escScanPrefix G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u) idx).2 v_val
          rw [hrel]
          sep_step -- mem[par + v] := u
          sep_step -- mem[q + tl] := v
          sep_step -- tl := tl + 1
    · have hvis : (escScanPrefix G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u) idx).1.getD v_val 0 ≠ G_off.n := by
        rw [← hpar_get]; exact hcond
      have hrel : escRelax G_off.n u M_tgt M_blk
            (escScanPrefix G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u) idx) v_val =
          escScanPrefix G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u) idx := by
        simp only [escRelax, hvis, ↓reduceIte]
      rw [hrel]; sep_run
  · have hfin : escScanPrefix G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u)
        (start (incNbrList G_off) (u + 1) - start (incNbrList G_off) u) =
        escScan G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u) := by
      rw [show start (incNbrList G_off) (u + 1) - start (incNbrList G_off) u =
            (incNbrList G_off u).length by wr_omega,
        escScanPrefix_eq_take _ _ _ _ _ _ _ le_rfl, List.take_length]
    rw [hfin]
    sep_apply (adj_eq o b G_off.n (incNbrList G_off))
    sep_run
  all_goals simp [escScanPrefix]

/-! ## 4. Word-RAM Procedure 2: `escapeReconstruct` -/

/-- Follow parent pointers from `found` back to a source (`par[cur] == cur`), writing the simple
path into `out[0 .. len - 1]` and returning `len`. -/
wram_def escapeReconstruct (par, found, out) {
  cur := found
  len := 0
  p := mem[par + cur]
  while (p == cur) == 0 {
    mem[out + len] := cur
    len := len + 1
    cur := p
    p := mem[par + cur]
  }
  mem[out + len] := cur
  len := len + 1
  return len
}

def escapeReconstructSpec (w : ℕ) :
    Spec (Graph × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (G_off, M_src, M_tgt, M_blk, par, Qs, found) args =>
    ⨆ (pPar : ℕ) (pOut : ℕ),
      ⌜args = [pPar, found, pOut] ∧
        EscGood G_off M_src M_tgt M_blk par Qs ∧
        found < G_off.n ∧ found ∈ markSet M_tgt ∧ par.getD found 0 ≠ G_off.n ∧
        Disjoint (markSet M_src) (markSet M_tgt) ∧
        pPar + G_off.n < 2 ^ w ∧ pOut + G_off.n < 2 ^ w⌝ *
      Assn.list pPar par * Assn.list pOut (List.replicate G_off.n 0)
  post := fun (G_off, _M_src, _M_tgt, _M_blk, par, _Qs, found) args len =>
    ⨆ (pPar : ℕ) (pOut : ℕ),
      let vs := found :: escReconstructList par G_off.n (par.getD found 0)
      ⌜args = [pPar, found, pOut] ∧ len = vs.length⌝ *
      Assn.list pPar par * Assn.list pOut (padList G_off.n vs)

private lemma escReconstructList_eq_of_gt {G_off : Graph} {M_src M_tgt M_blk par Qs : List ℕ}
    (hg : EscGood G_off M_src M_tgt M_blk par Qs) :
    ∀ (f1 f2 cur : ℕ), cur ∈ Qs → Qs.idxOf cur < f1 → Qs.idxOf cur < f2 →
      escReconstructList par f1 cur = escReconstructList par f2 cur := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ h1 _; wr_omega
  | succ f1 ih =>
    intro f2 cur hcur h1 h2
    cases f2 with
    | zero => wr_omega
    | succ f2 =>
      simp only [escReconstructList]
      split_ifs with heq
      · rfl
      · rcases hg.q_parent cur hcur with ⟨_, hp⟩ | ⟨_, _, _, hpq, _, hidx⟩
        · exact (heq hp).elim
        · congr 1
          exact ih f2 (par.getD cur 0) hpq (by wr_omega) (by wr_omega)

private structure EscRecInv (n : ℕ) (par Qs : List ℕ) (found : ℕ) (full : List ℕ)
    (cur : ℕ) (pref : List ℕ) : Prop where
  cur_lt : cur < n
  case : (pref = [] ∧ cur = found) ∨ (pref ≠ [] ∧ cur ∈ Qs)
  split : pref ++ (if pref = [] then full else escReconstructList par n cur) = full

theorem escapeReconstruct_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some escapeReconstruct) :
    Meets w prog f ((escapeReconstructSpec w).withCost fun (G_off, _, _, _, _, _, _) _ =>
      75 * G_off.n + 75) := by
  sep_enter ⟨G_off, M_src, M_tgt, M_blk, par, Qs, found⟩ with
    hgood hf_lt hf_tgt hf_vis hdisj hparfit houtfit
  have hpar_len := hgood.par_len
  have hf_notq : found ∉ Qs := by
    intro hq
    rcases hgood.q_parent found hq with ⟨hs, _⟩ | ⟨_, hnt, _⟩
    · exact Set.disjoint_left.mp hdisj hs hf_tgt
    · exact hnt hf_tgt
  rcases hgood.nonq_par found hf_lt hf_notq hf_vis with ⟨_, huq, _⟩
  have hu_lt : par.getD found 0 < G_off.n := hgood.q_lt _ huq
  have hf_ne_u : par.getD found 0 ≠ found := fun h => hf_notq (h ▸ huq)
  wr_set full := found :: escReconstructList par G_off.n (par.getD found 0)
  have hfull_len : full.length ≤ G_off.n := (escReconstruct_sound hgood hf_lt hf_tgt hf_vis hdisj).2
  have hf_get : par[found]'(by wr_omega) = par.getD found 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  sep_step -- cur := found
  sep_step -- len := 0
  sep_step -- p := mem[par + cur]
  rw [hf_get]
  have hpad0 : List.replicate G_off.n 0 = padList G_off.n [] := by simp [padList_nil]
  sep_apply (congrArg (Assn.list pOut) hpad0)
  have hrec0 : EscRecInv G_off.n par Qs found full found [] :=
    ⟨hf_lt, Or.inl ⟨rfl, rfl⟩, rfl⟩
  sep_while (fun (st : ℕ × List ℕ) =>
    (⟨[pPar, found, pOut, st.1, st.2.length, par.getD st.1 0],
      EscRecInv G_off.n par Qs found full st.1 st.2,
      60 * (G_off.n - st.2.length) + 30,
      [Assn.list pPar par, Assn.list pOut (padList G_off.n st.2)]⟩ : SInv))
    (fun st => G_off.n - st.2.length) from (found, []) with ⟨cur, pref⟩
  · rcases hinv with ⟨hcur_lt, hcase, hsplit⟩
    have hp_ne : par.getD cur 0 ≠ cur := by
      simpa [List.getD_eq_getElem?_getD] using hcond
    have hpref_lt : pref.length < full.length := by
      have hne_rem : (if pref = [] then full else escReconstructList par G_off.n cur) ≠ [] := by
        split_ifs with h0
        · exact List.cons_ne_nil _ _
        · rcases hcase with ⟨h0', _⟩ | ⟨_, hcq⟩
          · exact (h0 h0').elim
          · have hidx := lt_of_lt_of_le (idxOf_lt_length_of_mem hcq) hgood.q_length_le
            exact (escReconstructList_q_sound hgood G_off.n cur hcq hidx).1
      have hlen_eq := congrArg List.length hsplit
      rw [List.length_append] at hlen_eq
      have hpos : 0 < (if pref = [] then full else escReconstructList par G_off.n cur).length :=
        List.length_pos_of_ne_nil hne_rem
      wr_omega
    have hpad_len : (padList G_off.n pref).length = G_off.n := length_padList (by wr_omega)
    have hnext_q : par.getD cur 0 ∈ Qs := by
      rcases hcase with ⟨_, rfl⟩ | ⟨_, hcq⟩
      · exact huq
      · rcases hgood.q_parent cur hcq with ⟨_, hpeq⟩ | ⟨_, _, _, hpq, _, _⟩
        · exact (hp_ne hpeq).elim
        · exact hpq
    have hnext_lt : par.getD cur 0 < G_off.n := hgood.q_lt _ hnext_q
    have hnext_get : par[par.getD cur 0]'(by wr_omega) = par.getD (par.getD cur 0) 0 :=
      (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    sep_step -- mem[out + len] := cur
    sep_step -- len := len + 1
    sep_step -- cur := p
    sep_step -- p := mem[par + cur]
    rw [hnext_get]
    have hpad_step : (padList G_off.n pref).set pref.length cur = padList G_off.n (pref ++ [cur]) :=
      padList_set_append (by wr_omega) cur
    have hsplit_next :
        (pref ++ [cur]) ++
          (if pref ++ [cur] = [] then full else escReconstructList par G_off.n (par.getD cur 0)) =
        full := by
      simp only [List.append_eq_nil_iff, List.cons_ne_nil, and_false, ↓reduceIte]
      rcases hcase with ⟨h0, rfl⟩ | ⟨hne0, hcq⟩
      · subst h0; simp [full]
      · simp only [hne0, ↓reduceIte] at hsplit
        have hidx := lt_of_lt_of_le (idxOf_lt_length_of_mem hcq) hgood.q_length_le
        have hstep_l : escReconstructList par G_off.n cur =
            cur :: escReconstructList par G_off.n (par.getD cur 0) := by
          cases hN : G_off.n with
          | zero => wr_omega
          | succ n' =>
            simp only [escReconstructList, hp_ne, ↓reduceIte]
            congr 1
            rcases hgood.q_parent cur hcq with ⟨_, hpeq⟩ | ⟨_, _, _, hpq, _, hidx'⟩
            · exact (hp_ne hpeq).elim
            · exact escReconstructList_eq_of_gt hgood n' (n' + 1) (par.getD cur 0) hpq
                (by wr_omega) (by wr_omega)
        rw [List.append_assoc, List.singleton_append, ← hstep_l, hsplit]
    have hrec_next : EscRecInv G_off.n par Qs found full (par.getD cur 0) (pref ++ [cur]) :=
      ⟨hnext_lt, Or.inr ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), hnext_q⟩,
        hsplit_next⟩
    subst hlen
    sep_apply (congrArg (Assn.list pOut) hpad_step)
    have hcr : (60 * (↑G_off.n - ↑pref.length) + 30 - 25 : ℤ) =
        (60 * (↑G_off.n - ↑(pref ++ [cur]).length) + 30) + 35 := by
      simp only [List.length_append, List.length_singleton]; push_cast; wr_omega
    rw [hcr, Assn.credits_add]
    have hcr_gc : Assn.credits 35 ≤ Assn.gc := Assn.credits_le_gc (by wr_omega)
    have hrearr :
        (Assn.credits (60 * (↑G_off.n - ↑(pref ++ [cur]).length) + 30) * Assn.credits 35) *
          [Assn.list pPar par, Assn.list pOut (padList G_off.n (pref ++ [cur]))].prod =
        (Assn.credits (60 * (↑G_off.n - ↑(pref ++ [cur]).length) + 30) *
          [Assn.list pPar par, Assn.list pOut (padList G_off.n (pref ++ [cur]))].prod) *
          Assn.credits 35 := by ac_rfl
    rw [hrearr]
    refine Assn.mul_le_mul_of_le (Assn.le_iSup_of (par.getD cur 0, pref ++ [cur]) ?_) hcr_gc
    refine Assn.le_pure_mul (by simp only [List.length_append, List.length_singleton]; wr_omega) ?_
    rw [mul_assoc]
    exact Assn.le_pure_mul ⟨by simp only [List.length_append, List.length_singleton], hrec_next⟩ le_rfl
  · rcases hinv with ⟨hcur_lt, hcase, hsplit⟩
    have hp_eq : par.getD cur 0 = cur := by
      simpa [List.getD_eq_getElem?_getD] using hcond
    have hne0_and_q : pref ≠ [] ∧ cur ∈ Qs := by
      rcases hcase with ⟨_, rfl⟩ | h
      · exact (hf_ne_u hp_eq).elim
      · exact h
    rcases hne0_and_q with ⟨hne0, hcq⟩
    simp only [hne0, ↓reduceIte] at hsplit
    have hlast_eq : escReconstructList par G_off.n cur = [cur] := by
      cases hN : G_off.n with
      | zero => wr_omega
      | succ n' => simp only [escReconstructList, hp_eq, ↓reduceIte]
    rw [hlast_eq] at hsplit
    have hpref_lt : pref.length < G_off.n := by
      have := congrArg List.length hsplit
      rw [List.length_append, List.length_singleton] at this
      wr_omega
    have hpad_len : (padList G_off.n pref).length = G_off.n := length_padList (by wr_omega)
    sep_step -- mem[out + len] := cur
    sep_step -- len := len + 1
    sep_step -- return len
    · have hpad_step : (padList G_off.n pref).set pref.length cur = padList G_off.n full := by
        rw [padList_set_append hpref_lt cur, hsplit]
      rw [hpad_step]
    · have hlen_fin : pref.length + 1 = full.length := by
        have := congrArg List.length hsplit
        rw [List.length_append, List.length_singleton] at this
        exact this
      rw [hlen, hlen_fin]; rfl

/-! ## 5. Word-RAM Procedure 3: `escapeBfs` -/

/-- Pure fill-and-seed prefix for the first loop of `escapeBfs`. -/
def escSeedFill (n : ℕ) (M_src : List ℕ) : ℕ → List ℕ × List ℕ
  | 0 => (List.replicate n 0, [])
  | k + 1 =>
    let (par, Qs) := escSeedFill n M_src k
    if M_src.getD k 0 ≠ 0 then (par.set k k, Qs ++ [k]) else (par.set k n, Qs)

lemma escSeedFill_len (n : ℕ) (M_src : List ℕ) (k : ℕ) :
    (escSeedFill n M_src k).1.length = n := by
  induction k with
  | zero => simp [escSeedFill]
  | succ k ih => simp only [escSeedFill]; split_ifs <;> simp [ih]

lemma escSeedFill_q_eq (n : ℕ) (M_src : List ℕ) (k : ℕ) :
    (escSeedFill n M_src k).2 = (escSeedPrefix n M_src k).2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [escSeedFill, escSeedPrefix, ih]; split_ifs <;> rfl

lemma escSeedFill_par_lt (n : ℕ) (M_src : List ℕ) (hM : M_src.length = n)
    (k : ℕ) (hk : k ≤ n) (x : ℕ) (hx : x < k) :
    (escSeedFill n M_src k).1.getD x 0 = (escSeedPrefix n M_src k).1.getD x 0 := by
  induction k with
  | zero => wr_omega
  | succ k ih =>
    have h1 := escSeedFill_len n M_src k
    have h2 := escSeedPrefix_len n M_src k
    simp only [escSeedFill, escSeedPrefix]
    by_cases hxk : x = k
    · subst hxk
      split_ifs with hsrc
      · rw [getD_set_self (by wr_omega), getD_set_self (by wr_omega)]
      · rw [getD_set_self (by wr_omega)]
        rcases escSeedPrefix_props M_src hM x (by wr_omega) with ⟨_, _, hlt, _, hpar⟩
        rcases hpar x (by wr_omega) with ⟨hm, _⟩ | ⟨_, hp⟩
        · have := hlt x hm; wr_omega
        · exact hp.symm
    · split_ifs
      · rw [getD_set_ne hxk, getD_set_ne hxk, ih (by wr_omega) (by wr_omega)]
      · rw [getD_set_ne hxk, ih (by wr_omega) (by wr_omega)]

lemma escSeedFill_eq_prefix (n : ℕ) (M_src : List ℕ) (hM : M_src.length = n) :
    escSeedFill n M_src n = escSeedPrefix n M_src n := by
  apply Prod.ext
  · refine List.ext_getElem (by rw [escSeedFill_len, escSeedPrefix_len]) fun i hi _ => ?_
    rw [escSeedFill_len] at hi
    rw [← List.getD_eq_getElem _ 0 (by rw [escSeedFill_len]; exact hi),
      ← List.getD_eq_getElem _ 0 (by rw [escSeedPrefix_len]; exact hi)]
    exact escSeedFill_par_lt n M_src hM n le_rfl i hi
  · exact escSeedFill_q_eq n M_src n

/-- Pure loop invariant for the `while hd < tl` loop of `escapeBfs`. -/
structure EscLoopInv (G_off : Graph) (M_src M_tgt M_blk : List ℕ) (hd : ℕ) (par Qs : List ℕ) : Prop where
  good : EscGood G_off M_src M_tgt M_blk par Qs
  hd_le : hd ≤ Qs.length
  done_closed : ∀ u ∈ Qs.take hd, ∀ v ∈ incNbrList G_off u,
    ((v ∈ markSet M_tgt ∨ v ∉ markSet M_blk) → par.getD v 0 ≠ G_off.n) ∧
    ((v ∉ markSet M_tgt ∧ v ∉ markSet M_blk) → v ∈ Qs)

lemma EscLoopInv.step {G_off : Graph} {M_src M_tgt M_blk par Qs : List ℕ} {hd : ℕ}
    (hG : G_off.IsValid) (hT : M_tgt.length = G_off.n) (hB : M_blk.length = G_off.n)
    (hinv : EscLoopInv G_off M_src M_tgt M_blk hd par Qs) (hlt : hd < Qs.length) :
    let u := Qs.getD hd 0
    let st' := escScan G_off.n u M_tgt M_blk (par, Qs) (incNbrList G_off u)
    EscLoopInv G_off M_src M_tgt M_blk (hd + 1) st'.1 st'.2 := by
  intro u st'
  have huq : u ∈ Qs := by
    dsimp [u]; rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
  have hvs : ∀ v ∈ incNbrList G_off u, v < G_off.n ∧ hasEdge G_off u v := fun v hv =>
    let hadj := (mem_incNbrList_hasEdge_iff G_off u v).mp hv
    ⟨(hasEdge_lt hG hadj).2, hadj⟩
  rcases escScan_spec hT hB (incNbrList G_off u) hvs hinv.good huq with
    ⟨hg', ⟨new, hq'⟩, hpar', hq_in', hpres⟩
  refine ⟨hg', by rw [hq', List.length_append]; wr_omega, ?_⟩
  intro w hw v hv
  have htake : st'.2.take (hd + 1) = Qs.take hd ++ [u] := by
    dsimp [st', u]
    rw [hq', List.take_append_of_le_length (by wr_omega), List.take_add_one,
      List.getElem?_eq_getElem hlt, List.getD_eq_getElem _ _ hlt, Option.toList_some]
  rw [htake, List.mem_append, List.mem_singleton] at hw
  rcases hw with hw_old | rfl
  · rcases hinv.done_closed w hw_old v hv with ⟨h1, h2⟩
    have hvlt : v < G_off.n := (hasEdge_lt hG ((mem_incNbrList_hasEdge_iff G_off w v).mp hv)).2
    refine ⟨fun hc => ?_, fun hc => by dsimp [st']; rw [hq']; exact List.mem_append_left _ (h2 hc)⟩
    have hne := h1 hc
    rw [hpres v hvlt hne]; exact hne
  · exact ⟨fun hc => hpar' v hv hc, fun hc => hq_in' v hv hc⟩

/-- Prefix of the target scan `for v in 0 .. n` finding the smallest reached `v ∈ T`. -/
def escFindPrefix (n : ℕ) (M_tgt par : List ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 =>
    let prev := escFindPrefix n M_tgt par k
    if prev = n ∧ M_tgt.getD k 0 ≠ 0 ∧ par.getD k 0 < n then k else prev

lemma escFindPrefix_props (n : ℕ) (M_tgt par : List ℕ) (hT : M_tgt.length = n)
    (hpar_le : ∀ v < n, par.getD v 0 ≤ n) (k : ℕ) (hk : k ≤ n) :
    (escFindPrefix n M_tgt par k = n ∧
      ∀ v < k, v ∈ markSet M_tgt → par.getD v 0 = n) ∨
    (escFindPrefix n M_tgt par k < n ∧
      escFindPrefix n M_tgt par k ∈ markSet M_tgt ∧
      par.getD (escFindPrefix n M_tgt par k) 0 < n) := by
  induction k with
  | zero => left; exact ⟨rfl, fun _ h _ => by wr_omega⟩
  | succ k ih =>
    simp only [escFindPrefix]
    rcases ih (by wr_omega) with ⟨hprev, hnone⟩ | ⟨hlt, htgt, hvis⟩
    · split_ifs with hc
      · right; exact ⟨by wr_omega, ⟨by wr_omega, hc.2.1⟩, hc.2.2⟩
      · left; refine ⟨hprev, fun v hv hvt => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt' | rfl
        · exact hnone v hlt' hvt
        · by_contra hne
          have hle := hpar_le v (by wr_omega)
          exact hc ⟨hprev, hvt.2, by wr_omega⟩
    · rw [ite_eq_right_iff.mpr (fun hc => by wr_omega)]
      right; exact ⟨hlt, htgt, hvis⟩

/-- Multi-source escape-path BFS on CSR `(o, b)` of `G_off`:
uses `2 * n` scratch words (`par` at `work`, `q` at `work + n`), writes the simple path from
`T` back to `S` internally avoiding `B` into `out[0 .. len - 1]`, and returns `len` (`0` iff no
escape path exists). -/
wram_def escapeBfs (scanP recP : ℕ) (o, b, n, mSrc, mTgt, mBlk, work, out) {
  par := work
  q := work + n
  tl := 0
  for i in 0 .. n {
    mem[par + i] := n
    if mem[mSrc + i] {
      mem[par + i] := i
      mem[q + tl] := i
      tl := tl + 1
    }
  }
  hd := 0
  u := 0
  while hd < tl {
    u := mem[q + hd]
    hd := hd + 1
    tl := scanP(o, b, n, par, q, mTgt, mBlk, u, tl)
  }
  found := n
  for v in 0 .. n {
    if found == n {
      if mem[mTgt + v] {
        if mem[par + v] < n {
          found := v
        }
      }
    }
  }
  if found < n {
    len := recP(par, found, out)
    return len
  } else {
    return 0
  }
}

def escapeBfsSpec (w : ℕ) :
    Spec (Graph × List ℕ × List ℕ × List ℕ) where
  pre := fun (G_off, M_src, M_tgt, M_blk) args =>
    ⨆ (o : ℕ) (b : ℕ) (pSrc : ℕ) (pTgt : ℕ) (pBlk : ℕ) (work : ℕ) (out : ℕ),
      ⌜args = [o, b, G_off.n, pSrc, pTgt, pBlk, work, out] ∧
        G_off.IsValid ∧
        M_src.length = G_off.n ∧ M_tgt.length = G_off.n ∧ M_blk.length = G_off.n ∧
        Disjoint (markSet M_src) (markSet M_tgt) ∧
        o + G_off.n + 1 < 2 ^ w ∧
        b + start (incNbrList G_off) G_off.n < 2 ^ w ∧
        pSrc + G_off.n < 2 ^ w ∧ pTgt + G_off.n < 2 ^ w ∧ pBlk + G_off.n < 2 ^ w ∧
        work + G_off.n + G_off.n < 2 ^ w ∧ out + G_off.n < 2 ^ w⌝ *
      Assn.adj o b G_off.n (incNbrList G_off) *
      Assn.list pSrc M_src * Assn.list pTgt M_tgt * Assn.list pBlk M_blk *
      Assn.list work (List.replicate (G_off.n + G_off.n) 0) *
      Assn.list out (List.replicate G_off.n 0)
  post := fun (G_off, M_src, M_tgt, M_blk) args len =>
    ⨆ (o : ℕ) (b : ℕ) (pSrc : ℕ) (pTgt : ℕ) (pBlk : ℕ) (work : ℕ) (out : ℕ)
      (vs : List ℕ),
      ⌜args = [o, b, G_off.n, pSrc, pTgt, pBlk, work, out] ∧
        len = vs.length ∧ vs.length ≤ G_off.n ∧
        (len = 0 → ∀ ws, ¬ IsEscapePath G_off (markSet M_src) (markSet M_tgt) (markSet M_blk) ws) ∧
        (len ≠ 0 → IsEscapePath G_off (markSet M_src) (markSet M_tgt) (markSet M_blk) vs)⌝ *
      Assn.adj o b G_off.n (incNbrList G_off) *
      Assn.list pSrc M_src * Assn.list pTgt M_tgt * Assn.list pBlk M_blk *
      Assn.block work (G_off.n + G_off.n) *
      Assn.list out (padList G_off.n vs)

def escapeBfsCost (n m : ℕ) : ℕ :=
  360 * n + 95 * (m + m) + 260

theorem escapeBfs_meets {w : ℕ} {prog : Program} {f scanP recP : ℕ}
    (hproc : prog.procs[f]? = some (escapeBfs scanP recP))
    (hscan : Meets w prog scanP ((escapeScanSpec w).withCost fun (G_off, _, _, _, _, _, u) _ =>
      95 * (incNbrList G_off u).length + 60))
    (hrec : Meets w prog recP ((escapeReconstructSpec w).withCost fun (G_off, _, _, _, _, _, _) _ =>
      75 * G_off.n + 75)) :
    Meets w prog f ((escapeBfsSpec w).withCost fun (G_off, _, _, _) _ =>
      escapeBfsCost G_off.n G_off.m) := by
  sep_enter ⟨G_off, M_src, M_tgt, M_blk⟩ with
    hG hSlen hTlen hBlen hdisj hofit hbfit hsfit htfit hblfit hwfit houtfit
  have hstart_eq : start (incNbrList G_off) G_off.n = G_off.m + G_off.m :=
    start_incNbrList_eq hG
  sep_apply (list_replicate_split work G_off.n G_off.n)
  sep_apply (congrArg (Assn.list (work + G_off.n)) (qcells_nil G_off.n)).symm
  sep_run -- par := work; q := work + n; tl := 0
  sep_for (fun i =>
    let st := escSeedFill G_off.n M_src i
    ⟨[o, b, G_off.n, pSrc, pTgt, pBlk, work, out,
      work, work + G_off.n, st.2.length, i, 0, 0, 0, 0, 0],
      i ≤ G_off.n,
      60 * (G_off.n - i) + (260 * G_off.n + 95 * (G_off.m + G_off.m) + 190),
      [Assn.adj o b G_off.n (incNbrList G_off),
       Assn.list pSrc M_src, Assn.list pTgt M_tgt, Assn.list pBlk M_blk,
       Assn.list work st.1, Assn.list (work + G_off.n) (qcells G_off.n st.2),
       Assn.list out (List.replicate G_off.n 0)]⟩)
  · have hpar_len : (escSeedFill G_off.n M_src i).1.length = G_off.n := escSeedFill_len G_off.n M_src i
    have hq_len := length_qcells G_off.n (escSeedFill G_off.n M_src i).2
    have hq_eq := escSeedFill_q_eq G_off.n M_src i
    have hq_props := escSeedPrefix_props M_src hSlen i (by wr_omega)
    have hq_lt : (escSeedFill G_off.n M_src i).2.length < G_off.n := by
      rw [hq_eq]
      have hle := length_le_of_nodup hq_props.2.1 hq_props.2.2.1
      wr_omega
    have hsrc_get : M_src[i]'(by wr_omega) = M_src.getD i 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    sep_step -- mem[par + i] := n
    sep_step -- if mem[mSrc + i]
    · have hsrc_ne : M_src.getD i 0 ≠ 0 := by rw [← hsrc_get]; exact hcond
      have hset_par : ((escSeedFill G_off.n M_src i).1.set i G_off.n).set i i =
          (escSeedFill G_off.n M_src i).1.set i i := by simp [List.set_set]
      have hqapp := qcells_append G_off.n (escSeedFill G_off.n M_src i).2 i
      have hnext : escSeedFill G_off.n M_src (i + 1) =
          ((escSeedFill G_off.n M_src i).1.set i i, (escSeedFill G_off.n M_src i).2 ++ [i]) := by
        simp only [escSeedFill, hsrc_ne, ↓reduceIte, ne_eq, not_false_eq_true]
      sep_step -- mem[par + i] := i
      sep_step -- mem[q + tl] := i
      sep_step -- tl := tl + 1
      all_goals (try rw [hnext]); simp [hqapp]
    · have hsrc_eq : M_src.getD i 0 = 0 := by rw [← hsrc_get]; exact hcond
      have hnext : escSeedFill G_off.n M_src (i + 1) =
          ((escSeedFill G_off.n M_src i).1.set i G_off.n, (escSeedFill G_off.n M_src i).2) := by
        simp only [escSeedFill, hsrc_eq, ↓reduceIte, ne_eq, not_true_eq_false]
      rw [hnext]; sep_run
  · have hfill_eq := escSeedFill_eq_prefix G_off.n M_src hSlen
    have hgood0 := escSeed_good G_off M_src M_tgt M_blk hSlen
    have hloop0 : EscLoopInv G_off M_src M_tgt M_blk 0
        (escSeedFill G_off.n M_src G_off.n).1 (escSeedFill G_off.n M_src G_off.n).2 := by
      rw [hfill_eq]
      exact ⟨hgood0, Nat.zero_le _, fun _ hu => by simp at hu⟩
    sep_step -- hd := 0
    sep_step -- u := 0
    sep_while (fun (x : ℕ × List ℕ × List ℕ × ℕ) =>
      (⟨[o, b, G_off.n, pSrc, pTgt, pBlk, work, out,
        work, work + G_off.n, x.2.2.1.length, G_off.n, x.1, x.2.2.2, 0, 0, 0],
        EscLoopInv G_off M_src M_tgt M_blk x.1 x.2.1 x.2.2.1,
        100 * (G_off.n - x.1) +
          95 * (start (incNbrList G_off) G_off.n - degsum (incNbrList G_off) (x.2.2.1.take x.1)) +
          (145 * G_off.n + 160),
        [Assn.adj o b G_off.n (incNbrList G_off),
         Assn.list pSrc M_src, Assn.list pTgt M_tgt, Assn.list pBlk M_blk,
         Assn.list work x.2.1, Assn.list (work + G_off.n) (qcells G_off.n x.2.2.1),
         Assn.list out (List.replicate G_off.n 0)]⟩ : SInv))
      (fun x => G_off.n - x.1)
      from (0, (escSeedFill G_off.n M_src G_off.n).1, (escSeedFill G_off.n M_src G_off.n).2, 0)
      with ⟨hd, par, Qs, u_t⟩
    · have hgood := hinv_1.good
      have hqle := hgood.q_length_le
      have hqlen := length_qcells G_off.n Qs
      have huQ : Qs.getD hd 0 ∈ Qs := by
        rw [List.getD_eq_getElem _ _ hcond]; exact List.getElem_mem hcond
      have hstep := hinv_1.step hG hTlen hBlen hcond
      have hdeg := degsum_take_succ (incNbrList G_off) hcond
      have hvs_u : ∀ v ∈ incNbrList G_off (Qs.getD hd 0), v < G_off.n ∧ hasEdge G_off (Qs.getD hd 0) v :=
        fun v hv => let hadj := (mem_incNbrList_hasEdge_iff G_off _ v).mp hv; ⟨(hasEdge_lt hG hadj).2, hadj⟩
      have hpre : (escScan G_off.n (Qs.getD hd 0) M_tgt M_blk (par, Qs) (incNbrList G_off (Qs.getD hd 0))).2.take (hd + 1) =
          Qs.take (hd + 1) := by
        obtain ⟨new, hnew⟩ := (escScan_spec hTlen hBlen (incNbrList G_off (Qs.getD hd 0)) hvs_u hgood huQ).2.1
        rw [hnew, List.take_append_of_le_length (by wr_omega)]
      have hdeg' := degsum_le (G := incNbrList G_off)
        (hstep.good.q_nodup.sublist (List.take_sublist (hd + 1) _))
        (fun x hx => hstep.good.q_lt x (List.mem_of_mem_take hx))
      rw [hpre] at hdeg'
      sep_step -- u := mem[q + hd]
      rw [qcells_getElem] at hu; subst hu
      sep_step -- hd := hd + 1
      sep_step from (G_off, M_src, M_tgt, M_blk, par, Qs, Qs.getD hd 0) -- tl := scanP(...)
      rw [hpre]; push_cast; wr_omega
    · have hgood := hinv_1.good
      have hpar_len := hgood.par_len
      have hhd_eq : hd = Qs.length := by have := hinv_1.hd_le; wr_omega
      have hhd_le_n : hd ≤ G_off.n := by rw [hhd_eq]; exact hgood.q_length_le
      have hdone : ∀ u ∈ Qs, ∀ v ∈ incNbrList G_off u,
          ((v ∈ markSet M_tgt ∨ v ∉ markSet M_blk) → par.getD v 0 ≠ G_off.n) ∧
          ((v ∉ markSet M_tgt ∧ v ∉ markSet M_blk) → v ∈ Qs) := by
        simpa [hhd_eq, List.take_length] using hinv_1.done_closed
      have hdeg_end := degsum_le (G := incNbrList G_off)
        (hgood.q_nodup.sublist (List.take_sublist hd _))
        (fun x hx => hgood.q_lt x (List.mem_of_mem_take hx))
      sep_step -- found := n
      sep_for (fun v =>
        ⟨[o, b, G_off.n, pSrc, pTgt, pBlk, work, out,
          work, work + G_off.n, Qs.length, G_off.n, hd, u_t,
          escFindPrefix G_off.n M_tgt par v, v, 0],
          v ≤ G_off.n,
          45 * (G_off.n - v) + (75 * G_off.n + 110),
          [Assn.adj o b G_off.n (incNbrList G_off),
           Assn.list pSrc M_src, Assn.list pTgt M_tgt, Assn.list pBlk M_blk,
           Assn.list work par, Assn.list (work + G_off.n) (qcells G_off.n Qs),
           Assn.list out (List.replicate G_off.n 0)]⟩)
      · have htgt_get : M_tgt[v]'(by wr_omega) = M_tgt.getD v 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
        have hpar_get : par[v]'(by wr_omega) = par.getD v 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
        sep_step -- if found == n
        · sep_step -- if mem[mTgt + v]
          · sep_step -- if mem[par + v] < n
            · sep_step -- found := v
              have hfp1 : escFindPrefix G_off.n M_tgt par v = G_off.n := by wr_omega
              have ht1 : M_tgt.getD v 0 ≠ 0 := by wr_omega
              have hp1 : par.getD v 0 < G_off.n := by wr_omega
              have hnext : escFindPrefix G_off.n M_tgt par (v + 1) = v := by
                simp only [escFindPrefix, hfp1, ht1, hp1, ↓reduceIte, ne_eq, not_false_eq_true, and_self]
              rw [hnext]
            · have hnext : escFindPrefix G_off.n M_tgt par (v + 1) = escFindPrefix G_off.n M_tgt par v := by
                simp only [escFindPrefix]
                rw [ite_eq_right_iff.mpr (fun hc => by wr_omega)]
              rw [hnext]; sep_run
          · have hnext : escFindPrefix G_off.n M_tgt par (v + 1) = escFindPrefix G_off.n M_tgt par v := by
              simp only [escFindPrefix]
              rw [ite_eq_right_iff.mpr (fun hc => by wr_omega)]
            rw [hnext]; sep_run
        · have hnext : escFindPrefix G_off.n M_tgt par (v + 1) = escFindPrefix G_off.n M_tgt par v := by
            simp only [escFindPrefix]
            rw [ite_eq_right_iff.mpr (fun hc => by wr_omega)]
          rw [hnext]; sep_run
      · wr_set found := escFindPrefix G_off.n M_tgt par G_off.n
        have hfp := escFindPrefix_props G_off.n M_tgt par hTlen hgood.par_le G_off.n le_rfl
        have hwork_blk : Assn.list work par * Assn.list (work + G_off.n) (qcells G_off.n Qs) ≤
            Assn.block work (G_off.n + G_off.n) := by
          have h1 : Assn.list work par ≤ Assn.block work G_off.n := Assn.list_le_block hpar_len
          have h2 : Assn.list (work + G_off.n) (qcells G_off.n Qs) ≤ Assn.block (work + G_off.n) G_off.n :=
            Assn.list_le_block (length_qcells G_off.n Qs)
          exact le_trans (Assn.mul_le_mul_of_le h1 h2) (le_of_eq (Assn.block_add work G_off.n G_off.n).symm)
        sep_step -- if found < n
        · rcases hfp with ⟨heq, _⟩ | ⟨hf_lt, hf_tgt, hf_vis⟩
          · wr_omega
          · have hf_ne : par.getD found 0 ≠ G_off.n := Nat.ne_of_lt hf_vis
            sep_step from (G_off, M_src, M_tgt, M_blk, par, Qs, found) -- len := recP(...)
            sep_apply hwork_blk
            have hsound := escReconstruct_sound hgood hf_lt hf_tgt hf_ne hdisj
            sep_run
            · exact hsound.2
            · intro _; exact hsound.1
        · rcases hfp with ⟨heq, hnone⟩ | ⟨hf_lt, _, _⟩
          · sep_apply hwork_blk
            have hpad_nil : List.replicate G_off.n 0 = padList G_off.n [] := by simp [padList_nil]
            sep_apply (congrArg (Assn.list out) hpad_nil)
            sep_run
            intro _; exact no_escapePath_of_unreached hgood hdone hnone
          · wr_omega
  · simp only [escapeBfsCost]; push_cast; wr_omega

/-! ## 6. Bridges from `escapeBfs` to GM13 dividingness and `H`-paths -/

/-- If `escapeBfs` certifies no escape path from `H_sub.insideVerts` to `V(H_drawn) \ V(H_sub)`
internally avoiding `V(H_drawn)` in `offWallGraph G we mz`, then `H_sub` is dividing in
`G' = (G \ Z) ∪ H_drawn`! -/
theorem escapeBfs_dividing_of_none {G : Graph} (hG : G.IsValid)
    {H_drawn : GM13.DrawnWall ℕ ℕ} {H_sub : GM13.Wall ℕ ℕ}
    (hHG : H_drawn.graph ≤ G.toGMGraph hG)
    (hsub : H_sub.IsSubwallOf H_drawn.toWall)
    (hsub_V : H_sub.graph.vertexSet ⊆ H_drawn.graph.vertexSet)
    {we mz : List ℕ} {Z : Set ℕ}
    (hWE : ∀ j < G.m, we.getD j 0 ≠ 0 ↔ j ∈ H_drawn.graph.edgeSet)
    (hZ : ∀ v < G.n, mz.getD v 0 ≠ 0 ↔ v ∈ Z)
    (hno : ∀ vs, ¬ IsEscapePath (offWallGraph G we mz)
      H_sub.insideVerts (H_drawn.graph.vertexSet \ H_sub.graph.vertexSet) H_drawn.graph.vertexSet vs) :
    GM13.IsDividingSubwall
      (GM09.subgraphUnion (G.toGMGraph hG) ((G.toGMGraph hG).induce ((G.toGMGraph hG).vertexSet \ Z)) H_drawn.graph)
      H_drawn.toWall H_sub := by
  by_contra hnd
  have hnondiv : GM13.IsNonDividingSubwall
      (GM09.subgraphUnion (G.toGMGraph hG) ((G.toGMGraph hG).induce ((G.toGMGraph hG).vertexSet \ Z)) H_drawn.graph)
      H_drawn.toWall H_sub := by
    unfold GM13.IsDividingSubwall at hnd
    push Not at hnd
    exact ⟨hsub, hnd hsub⟩
  rcases exists_offWall_escape_of_nonDividing hG hHG hWE hZ hnondiv with
    ⟨vs, hne, hnd_vs, hlen, hhead, hlast, hint, hadj⟩
  apply hno vs.reverse
  refine ⟨by simpa using hlen, List.nodup_reverse.mpr hnd_vs, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hv' := List.mem_reverse.mp hv
    rcases List.mem_iff_getElem.mp hv' with ⟨k, hk, rfl⟩
    by_cases hk0 : k + 1 < vs.length
    · rcases hadj k hk0 with ⟨e', hj'⟩
      have hvalid := offWallGraph_isValid hG we mz
      have hhe : hasEdge (offWallGraph G we mz) (vs[k]'hk) (vs[k + 1]'hk0) :=
        (hasEdge_iff_exists_fin _ _ _).mpr ⟨e', hj'⟩
      exact (hasEdge_lt hvalid hhe).1
    · rcases hadj (k - 1) (by wr_omega) with ⟨e', hj'⟩
      have hvalid := offWallGraph_isValid hG we mz
      have hhe : hasEdge (offWallGraph G we mz) (vs[k - 1]'(by wr_omega)) (vs[k]'hk) := by
        have heq : k - 1 + 1 = k := by wr_omega
        exact (hasEdge_iff_exists_fin _ _ _).mpr ⟨e', by simpa only [heq] using hj'⟩
      exact (hasEdge_lt hvalid hhe).2
  · cases hrev : vs.reverse with
    | nil =>
      have hlen0 := congrArg List.length hrev
      simp only [List.length_reverse, List.length_nil] at hlen0
      wr_omega
    | cons a as =>
      have hl : vs.getLastD 0 = a := by
        have h1 : vs.getLastD 0 = vs.getLast hne := by
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne]; rfl
        have h2 : vs.getLast hne = vs.reverse.head (by simp [hne]) :=
          (List.head_reverse (by simp [hne])).symm
        rw [h1, h2]; simp [hrev]
      simpa [List.headD, ← hl] using hlast
  · have h1 : vs.reverse.getLastD 0 = vs.headD 0 := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil (by simp [hne]),
        List.getLast_reverse]
      cases vs with | nil => exact (hne rfl).elim | cons a as => rfl
    rwa [h1]
  · intro i hi0 hi1
    rw [List.length_reverse] at hi1
    have hidx : vs.reverse.getD i 0 = vs[vs.length - 1 - i]'(by wr_omega) := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse]; wr_omega), List.getElem_reverse]
    rw [hidx]
    have hnotW := hint (vs.length - 1 - i) (by wr_omega) (by wr_omega) (by wr_omega)
    exact ⟨hnotW, fun h => hnotW h.1,
      fun h => hnotW (hsub_V h.1)⟩
  · intro i hi
    rw [List.length_reverse] at hi
    rw [List.getElem_reverse, List.getElem_reverse]
    rcases hadj (vs.length - 1 - (i + 1)) (by wr_omega) with ⟨e', hj'⟩
    have heq : vs.length - 1 - (i + 1) + 1 = vs.length - 1 - i := by wr_omega
    exact hasEdge_symm ((hasEdge_iff_exists_fin _ _ _).mpr ⟨e', by simpa only [heq] using hj'⟩)

end MinorDecomp.Wall

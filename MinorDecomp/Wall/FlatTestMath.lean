module

public import MinorDecomp.Grid.WallFlat
public import MinorDecomp.Wram.ComponentsOff
public import MinorDecomp.Wram.Induced
import MinorDecomp.Society.Disk
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematical bridge for the wall flatness test (Section 13)

This file verifies the pure array specifications and society equivalence underlying the linear-time
flatness test of Section 13 of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026):

> For the theorem's flatness test, search from the interior after removing the perimeter. Restore
> the perimeter and induce on these vertices to get the compass. Lemma 8.3 tests its
> opposite-corner paths in linear time and gives its non-vortex cells with their original edge
> copies. Isolated vertices cost one additional scan.

## Main definitions and theorems
* `compHitPrefix` / `compHitList`: marks component IDs of `G - V(per(W))` hit by `W.insideVerts`.
* `compassMarkPrefix` / `compassMarkList`: marks `V(per(W))` and every vertex in a hit component.
* `markSet_compassMarkList`: proves `Wram.markSet (compassMarkList …) = W.compassVerts` from
  `Wram.IsCompOff`.
* `compassInducedSociety`: the renumbered induced subgraph `Wram.inducedGraph G M_comp` equipped
  with the four renumbered corners `[c₀', c₁', c₂', c₃']`.
* `compassInducedSociety_isValid` and `compassInducedSociety_size_le`.
* `compassInducedSociety_hasProperCross_iff` and `compassInducedSociety_hasOrdinaryRendition_iff`:
  `(compassInducedSociety W M_comp).HasOrdinaryRendition ↔ W.IsFlat` and
  `(compassInducedSociety W M_comp).HasProperCross ↔ ¬ W.IsFlat`.
* `scanIdxPrefix`: pure specification of the single-pass scan of `origV` locating each renumbered
  corner.
-/

@[expose] public section

open MinorDecomp.Wram

namespace MinorDecomp

/-! ## Pure models of `markCompass` -/

/-- Prefix state of the first loop of `markCompass`: after scanning vertices `0 .. i - 1`, marks
every component ID `k < n` containing a vertex `u < i` with `M_in[u] ≠ 0`. -/
def compHitPrefix (n : ℕ) (L M_in : List ℕ) : ℕ → List ℕ
  | 0 => List.replicate n 0
  | i + 1 =>
    let prev := compHitPrefix n L M_in i
    if M_in.getD i 0 ≠ 0 then
      let k := L.getD i 0
      if k < n then prev.set k 1 else prev
    else prev

/-- Component-hit mark array after scanning all `n` vertices. -/
def compHitList (n : ℕ) (L M_in : List ℕ) : List ℕ :=
  compHitPrefix n L M_in n

lemma length_compHitPrefix (n : ℕ) (L M_in : List ℕ) (i : ℕ) :
    (compHitPrefix n L M_in i).length = n := by
  induction i with
  | zero => simp [compHitPrefix]
  | succ i ih =>
    simp only [compHitPrefix]
    split_ifs <;> simp [ih]

lemma length_compHitList (n : ℕ) (L M_in : List ℕ) :
    (compHitList n L M_in).length = n :=
  length_compHitPrefix n L M_in n

lemma compHitPrefix_getD_ne_zero_iff (n : ℕ) (L M_in : List ℕ) (i k : ℕ) (hk : k < n) :
    (compHitPrefix n L M_in i).getD k 0 ≠ 0 ↔
      ∃ u < i, M_in.getD u 0 ≠ 0 ∧ L.getD u 0 = k := by
  induction i with
  | zero =>
    rw [compHitPrefix, List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_replicate]
    simp
  | succ i ih =>
    simp only [compHitPrefix]
    have hlen : (compHitPrefix n L M_in i).length = n := length_compHitPrefix n L M_in i
    split_ifs with hmin hlt
    · by_cases heq : L.getD i 0 = k
      · rw [heq, List.getD_eq_getElem _ _ (by simp [hlen, hk]), List.getElem_set_self]
        simp only [ne_eq, one_ne_zero, not_false_eq_true, true_iff]
        exact ⟨i, Nat.lt_succ_self i, hmin, heq⟩
      · rw [List.getD_eq_getElem _ _ (by simp [hlen, hk]), List.getElem_set_ne (by wr_omega),
          ← List.getD_eq_getElem _ 0 (by wr_omega), ih]
        constructor
        · rintro ⟨u, hu, hm, hl⟩; exact ⟨u, by wr_omega, hm, hl⟩
        · rintro ⟨u, hu, hm, hl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt' | rfl
          · exact ⟨u, hlt', hm, hl⟩
          · exact (heq hl).elim
    · rw [ih]
      constructor
      · rintro ⟨u, hu, hm, hl⟩; exact ⟨u, by wr_omega, hm, hl⟩
      · rintro ⟨u, hu, hm, hl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt' | rfl
        · exact ⟨u, hlt', hm, hl⟩
        · wr_omega
    · rw [ih]
      constructor
      · rintro ⟨u, hu, hm, hl⟩; exact ⟨u, by wr_omega, hm, hl⟩
      · rintro ⟨u, hu, hm, hl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt' | rfl
        · exact ⟨u, hlt', hm, hl⟩
        · exact (hmin hm).elim

/-- Prefix state of the second loop of `markCompass`: after scanning vertices `0 .. i - 1`, marks
vertex `u < i` iff `M_per[u] ≠ 0` or (`L[u] < n` and `hit[L[u]] ≠ 0`). -/
def compassMarkPrefix (n : ℕ) (L M_per hit : List ℕ) : ℕ → List ℕ
  | 0 => List.replicate n 0
  | i + 1 =>
    let prev := compassMarkPrefix n L M_per hit i
    if M_per.getD i 0 ≠ 0 then
      prev.set i 1
    else
      let k := L.getD i 0
      if k < n ∧ hit.getD k 0 ≠ 0 then prev.set i 1 else prev

/-- Compass vertex mark array after scanning all `n` vertices. -/
def compassMarkList (n : ℕ) (L M_per hit : List ℕ) : List ℕ :=
  compassMarkPrefix n L M_per hit n

lemma length_compassMarkPrefix (n : ℕ) (L M_per hit : List ℕ) (i : ℕ) :
    (compassMarkPrefix n L M_per hit i).length = n := by
  induction i with
  | zero => simp [compassMarkPrefix]
  | succ i ih =>
    simp only [compassMarkPrefix]
    split_ifs <;> simp [ih]

lemma length_compassMarkList (n : ℕ) (L M_per hit : List ℕ) :
    (compassMarkList n L M_per hit).length = n :=
  length_compassMarkPrefix n L M_per hit n

lemma compassMarkPrefix_getD_ne_zero_iff (n : ℕ) (L M_per hit : List ℕ) (i v : ℕ) (hv : v < n) :
    (compassMarkPrefix n L M_per hit i).getD v 0 ≠ 0 ↔
      v < i ∧ (M_per.getD v 0 ≠ 0 ∨ (L.getD v 0 < n ∧ hit.getD (L.getD v 0) 0 ≠ 0)) := by
  induction i with
  | zero =>
    rw [compassMarkPrefix, List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
    simp
  | succ i ih =>
    simp only [compassMarkPrefix]
    have hlen : (compassMarkPrefix n L M_per hit i).length = n := length_compassMarkPrefix n L M_per hit i
    split_ifs with hm hkh
    · by_cases hvi : v = i
      · subst hvi
        rw [List.getD_eq_getElem _ _ (by simp [hlen, hv]), List.getElem_set_self]
        exact ⟨fun _ => ⟨Nat.lt_succ_self v, Or.inl hm⟩, fun _ => one_ne_zero⟩
      · rw [List.getD_eq_getElem _ _ (by simp [hlen, hv]), List.getElem_set_ne (by wr_omega),
          ← List.getD_eq_getElem _ 0 (by wr_omega), ih]
        constructor <;> rintro ⟨hlt, hcond⟩ <;> exact ⟨by wr_omega, hcond⟩
    · by_cases hvi : v = i
      · subst hvi
        rw [List.getD_eq_getElem _ _ (by simp [hlen, hv]), List.getElem_set_self]
        exact ⟨fun _ => ⟨Nat.lt_succ_self v, Or.inr hkh⟩, fun _ => one_ne_zero⟩
      · rw [List.getD_eq_getElem _ _ (by simp [hlen, hv]), List.getElem_set_ne (by wr_omega),
          ← List.getD_eq_getElem _ 0 (by wr_omega), ih]
        constructor <;> rintro ⟨hlt, hcond⟩ <;> exact ⟨by wr_omega, hcond⟩
    · rw [ih]
      constructor
      · rintro ⟨hlt, hcond⟩; exact ⟨by wr_omega, hcond⟩
      · rintro ⟨hlt, hcond⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
        · exact ⟨hlt', hcond⟩
        · rcases hcond with h1 | h2
          · exact (hm h1).elim
          · exact (hkh h2).elim

/-! ## Equivalence between `markSet (compassMarkList …)` and `W.compassVerts` -/

private lemma offPerAdj_reachable_iff_induce {G : Graph} {h r : ℕ} (W : Wall G h r)
    {u v : ℕ} (hu : u < G.n) (huP : u ∉ W.perimeterVerts)
    (hv : v < G.n) (hvP : v ∉ W.perimeterVerts) :
    Relation.ReflTransGen (Wall.OffPerAdj G W) u v ↔
      (G.adj.induce {w : ℕ | w < G.n ∧ w ∉ W.perimeterVerts}).Reachable
        ⟨u, hu, huP⟩ ⟨v, hv, hvP⟩ := by
  constructor
  · intro hreach
    induction hreach with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail b c _ h_bc ih =>
      exact (ih h_bc.1 h_bc.2.2.1).trans (SimpleGraph.Adj.reachable h_bc.2.2.2.2)
  · intro hreach
    obtain ⟨w⟩ := hreach
    have hgen : ∀ (a b : {w : ℕ | w < G.n ∧ w ∉ W.perimeterVerts}),
        (G.adj.induce {w : ℕ | w < G.n ∧ w ∉ W.perimeterVerts}).Walk a b →
        Relation.ReflTransGen (Wall.OffPerAdj G W) a.1 b.1 := by
      intro a b w0
      induction w0 with
      | nil => exact Relation.ReflTransGen.refl
      | @cons x y z hxy _ ih =>
        exact Relation.ReflTransGen.head ⟨x.2.1, y.2.1, x.2.2, y.2.2, hxy⟩ ih
    exact hgen ⟨u, hu, huP⟩ ⟨v, hv, hvP⟩ w

/-- The vertex set marked by `compassMarkList` from `compOff` on `W.perimeterVerts` and
`W.insideVerts` is precisely `W.compassVerts`. -/
theorem markSet_compassMarkList {G : Graph} {h r c : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r)
    (W : Wall G h r) {M_per M_in L : List ℕ} {N : ℕ → List ℕ}
    (hPerLen : M_per.length = G.n) (hInLen : M_in.length = G.n)
    (hPer : markSet M_per = W.perimeterVerts) (hIn : markSet M_in = W.insideVerts)
    (hCO : IsCompOff G (markSet M_per) c L N) :
    markSet (compassMarkList G.n L M_per (compHitList G.n L M_in)) = W.compassVerts := by
  wr_set hit := compHitList G.n L M_in
  wr_set M_comp := compassMarkList G.n L M_per hit
  have hMlen : M_comp.length = G.n := length_compassMarkList G.n L M_per hit
  rw [hPer] at hCO
  obtain ⟨_, hc_le, _, hL_out, hL_iff, _, _, _⟩ := hCO
  ext v
  constructor
  · rintro ⟨hv_len, hv_nz⟩
    have hv : v < G.n := hMlen ▸ hv_len
    have hcond := (compassMarkPrefix_getD_ne_zero_iff G.n L M_per hit G.n v hv).mp hv_nz
    rcases hcond.2 with hvPer | ⟨hLv_lt, hhit⟩
    · left
      rw [← hPer]
      exact ⟨hPerLen ▸ hv, hvPer⟩
    · by_cases hvP : v ∈ W.perimeterVerts
      · exact Or.inl hvP
      · right
        have hhit_ex := (compHitPrefix_getD_ne_zero_iff G.n L M_in G.n (L.getD v 0) hLv_lt).mp hhit
        obtain ⟨u, hu, huIn, hLu_eq⟩ := hhit_ex
        have hu_mem : u ∈ W.insideVerts := by
          rw [← hIn]; exact ⟨hInLen ▸ hu, huIn⟩
        have huP : u ∉ W.perimeterVerts := hu_mem.2
        have hreach_ind := (hL_iff u hu huP v hv hvP).mp hLu_eq
        exact ⟨hv, hvP, u, hu_mem, (offPerAdj_reachable_iff_induce W hu huP hv hvP).mpr hreach_ind⟩
  · intro hvC
    have hv : v < G.n := W.compassVerts_lt hh hr hvC
    refine ⟨hMlen.symm ▸ hv, (compassMarkPrefix_getD_ne_zero_iff G.n L M_per hit G.n v hv).mpr ⟨hv, ?_⟩⟩
    rcases hvC with hvP | ⟨_, hvP, u, huIn, hreach⟩
    · left
      have hv_mem : v ∈ markSet M_per := hPer.symm ▸ hvP
      exact hv_mem.2
    · right
      have hLv_lt : L.getD v 0 < G.n := lt_of_lt_of_le (hL_out v hv hvP) hc_le
      refine ⟨hLv_lt, (compHitPrefix_getD_ne_zero_iff G.n L M_in G.n (L.getD v 0) hLv_lt).mpr ?_⟩
      have hu : u < G.n := W.verts_lt huIn.1
      have huP : u ∉ W.perimeterVerts := huIn.2
      have hu_mem : u ∈ markSet M_in := hIn.symm ▸ huIn
      have hreach_ind := (offPerAdj_reachable_iff_induce W hu huP hv hvP).mp hreach
      exact ⟨u, hu, hu_mem.2, (hL_iff u hu huP v hv hvP).mpr hreach_ind⟩

/-! ## Renumbered induced compass society and flatness equivalence -/

/-- The renumbered induced compass society `(G[W.compassVerts], [c₀', c₁', c₂', c₃'])` constructed
by `inducedSubgraph` from any mark array `M_comp` with `markSet M_comp = W.compassVerts`. -/
def compassInducedSociety {G : Graph} {h r : ℕ} (W : Wall G h r) (M_comp : List ℕ) : Society where
  graph := inducedGraph G M_comp
  sites :=
    [subNewId (markPred M_comp) (W.corner 0),
     subNewId (markPred M_comp) (W.corner 1),
     subNewId (markPred M_comp) (W.corner 2),
     subNewId (markPred M_comp) (W.corner 3)]

lemma compassInducedSociety_size_le {G : Graph} {h r : ℕ} (W : Wall G h r) (M_comp : List ℕ) :
    (compassInducedSociety W M_comp).size ≤ G.size := by
  have hn : (inducedGraph G M_comp).n ≤ G.n := subOrigV_length_le G.n (markPred M_comp)
  have hm : (inducedGraph G M_comp).m ≤ G.m := by
    rw [inducedGraph, subGraph_m]; exact subOrigE_length_le G (inducedEdgePred M_comp)
  simp only [Society.size, compassInducedSociety, Graph.size]
  wr_omega

private lemma corner_mem_markSet {G : Graph} {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r)
    (W : Wall G h r) {M_comp : List ℕ} (hM : markSet M_comp = W.compassVerts) (k : Fin 4) :
    W.corner k < G.n ∧ markPred M_comp (W.corner k) = true := by
  have hlt : W.corner k < G.n := W.corner_lt hh hr k
  have hmem : W.corner k ∈ W.compassVerts :=
    W.verts_subset_compassVerts (Or.inl ⟨elemWallCorner h r k, elemWallCorner_mem_verts hh hr k, rfl⟩)
  have hms : W.corner k ∈ markSet M_comp := hM.symm ▸ hmem
  exact ⟨hlt, decide_eq_true hms.2⟩

theorem compassInducedSociety_isValid {G : Graph} (hG : G.IsValid) {h r : ℕ} (hh : 2 ≤ h)
    (hr : 2 ≤ r) (W : Wall G h r) {M_comp : List ℕ} (hM : markSet M_comp = W.compassVerts) :
    (compassInducedSociety W M_comp).IsValid := by
  refine ⟨inducedGraph_isValid hG M_comp, ?_, ?_⟩
  · have hinj : ∀ a b : Fin 4,
        subNewId (markPred M_comp) (W.corner a) = subNewId (markPred M_comp) (W.corner b) → a = b := by
      intro a b hab
      obtain ⟨ha_lt, ha_p⟩ := corner_mem_markSet hh hr W hM a
      obtain ⟨hb_lt, hb_p⟩ := corner_mem_markSet hh hr W hM b
      have hveq : W.corner a = W.corner b := by
        calc W.corner a = (subOrigV G.n (markPred M_comp)).getD (subNewId (markPred M_comp) (W.corner a)) 0 :=
              (subOrigV_getD_subNewId ha_lt ha_p).symm
          _ = (subOrigV G.n (markPred M_comp)).getD (subNewId (markPred M_comp) (W.corner b)) 0 := by rw [hab]
          _ = W.corner b := subOrigV_getD_subNewId hb_lt hb_p
      exact W.corner_injective hh hr hveq
    simp only [compassInducedSociety, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, not_false_eq_true, and_true, not_or]
    exact ⟨⟨(fun h => by have := hinj 0 1 h; cases this),
            (fun h => by have := hinj 0 2 h; cases this),
            (fun h => by have := hinj 0 3 h; cases this)⟩,
           ⟨(fun h => by have := hinj 1 2 h; cases this),
            (fun h => by have := hinj 1 3 h; cases this)⟩,
           (fun h => by have := hinj 2 3 h; cases this)⟩
  · intro v hv
    simp only [compassInducedSociety, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact subNewId_lt (corner_mem_markSet hh hr W hM 0).1 (corner_mem_markSet hh hr W hM 0).2
    · exact subNewId_lt (corner_mem_markSet hh hr W hM 1).1 (corner_mem_markSet hh hr W hM 1).2
    · exact subNewId_lt (corner_mem_markSet hh hr W hM 2).1 (corner_mem_markSet hh hr W hM 2).2
    · exact subNewId_lt (corner_mem_markSet hh hr W hM 3).1 (corner_mem_markSet hh hr W hM 3).2

private lemma path_induced_to_compass {G : Graph} (hG : G.IsValid) {h r : ℕ}
    (W : Wall G h r) {M_comp : List ℕ} (hMlen : M_comp.length = G.n)
    (hM : markSet M_comp = W.compassVerts) {Q : Path}
    (hQ : Q.IsPathIn (inducedGraph G M_comp) {v | v < (inducedGraph G M_comp).n}
      {e | e < (inducedGraph G M_comp).m}) :
    let origV := inducedOrigV G M_comp
    let origE := inducedOrigE G M_comp
    let P : Path := ⟨Q.verts.map (fun i => origV.getD i 0), Q.edges.map (fun k => origE.getD k 0)⟩
    P.IsPathIn G W.compassVerts {e | e < G.m} ∧
    P.first = origV.getD Q.first 0 ∧
    P.last = origV.getD Q.last 0 := by
  intro origV origE P
  have hP_ne : P.verts ≠ [] := mt List.map_eq_nil_iff.mp hQ.1
  have hP_nodup : P.verts.Nodup := by
    refine List.Nodup.map_on ?_ hQ.2.1
    intro a ha b hb hab
    have ha_lt : a < (subOrigV G.n (markPred M_comp)).length := hQ.2.2.2.1 a ha
    have hb_lt : b < (subOrigV G.n (markPred M_comp)).length := hQ.2.2.2.1 b hb
    calc a = subNewId (markPred M_comp) (origV.getD a 0) := (subNewId_subOrigV_getD ha_lt).symm
      _ = subNewId (markPred M_comp) (origV.getD b 0) := by rw [hab]
      _ = b := subNewId_subOrigV_getD hb_lt
  have hP_len : P.edges.length + 1 = P.verts.length := by
    simp [P, hQ.2.2.1]
  have hP_verts : ∀ v ∈ P.verts, v ∈ W.compassVerts := by
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    have hi_lt : i < (subOrigV G.n (markPred M_comp)).length := hQ.2.2.2.1 i hi
    obtain ⟨hlt, hpred⟩ := subOrigV_getD_lt_and_pred hi_lt
    rw [← hM]
    exact ⟨hMlen.symm ▸ hlt, of_decide_eq_true hpred⟩
  have hP_edges : ∀ idx : Fin P.edges.length,
      ∃ hm : P.edges[idx] < G.m, P.edges[idx] < G.m ∧
        Joins (G.edge ⟨P.edges[idx], hm⟩) (P.verts.getD idx 0) (P.verts.getD (idx + 1) 0) := by
    intro ⟨i, hi⟩
    have hiQ : i < Q.edges.length := by simpa [P] using hi
    obtain ⟨hk_lt, _, hjoins⟩ := hQ.2.2.2.2 ⟨i, hiQ⟩
    have hback := subGraph_edge_back (P := markPred M_comp) (Q := inducedEdgePred M_comp) hG
      (fun _ h => by simpa [inducedEdgePred] using h) hk_lt
    have hpe : P.edges[i]'hi = origE.getD (Q.edges[i]'hiQ) 0 := by simp [P]
    have hlt_e : P.edges[i]'hi < G.m := hpe ▸ hback.1
    refine ⟨hlt_e, hlt_e, ?_⟩
    have hv1 : P.verts.getD i 0 = origV.getD (Q.verts.getD i 0) 0 := by
      have hiV : i < Q.verts.length := by have := hQ.2.2.1; wr_omega
      rw [List.getD_eq_getElem _ _ (by simp [P, hiV]), List.getD_eq_getElem _ _ hiV]
      simp [P]
    have hv2 : P.verts.getD (i + 1) 0 = origV.getD (Q.verts.getD (i + 1) 0) 0 := by
      have hiV : i + 1 < Q.verts.length := by have := hQ.2.2.1; wr_omega
      rw [List.getD_eq_getElem _ _ (by simp [P, hiV]), List.getD_eq_getElem _ _ hiV]
      simp [P]
    have hedge_eq : G.edge ⟨P.edges[i]'hi, hlt_e⟩ =
        (origV.getD ((inducedGraph G M_comp).edge ⟨Q.edges[i]'hiQ, hk_lt⟩).1 0,
         origV.getD ((inducedGraph G M_comp).edge ⟨Q.edges[i]'hiQ, hk_lt⟩).2 0) := by
      change G.edges[P.edges[i]'hi]'hlt_e = _
      rw [← List.getD_eq_getElem _ (0, 0) hlt_e, hpe]
      have h1 : (origV.getD ((inducedGraph G M_comp).edges.getD (Q.edges[i]'hiQ) (0, 0)).1 0,
                 origV.getD ((inducedGraph G M_comp).edges.getD (Q.edges[i]'hiQ) (0, 0)).2 0) =
                G.edges.getD (origE.getD (Q.edges[i]'hiQ) 0) (0, 0) := hback.2
      rw [← h1]
      have hedg : (inducedGraph G M_comp).edges.getD (Q.edges[i]'hiQ) (0, 0) =
          (inducedGraph G M_comp).edge ⟨Q.edges[i]'hiQ, hk_lt⟩ :=
        List.getD_eq_getElem _ (0, 0) hk_lt
      rw [hedg]
    change Joins (G.edge ⟨P.edges[i]'hi, hlt_e⟩) _ _
    rw [hv1, hv2, hedge_eq]
    rcases hjoins with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; exact ⟨congrArg (fun x => origV.getD x 0) ha, congrArg (fun x => origV.getD x 0) hb⟩
    · right; exact ⟨congrArg (fun x => origV.getD x 0) ha, congrArg (fun x => origV.getD x 0) hb⟩
  have hf : P.first = origV.getD Q.first 0 := by
    cases hqv : Q.verts with
    | nil => exact (hQ.1 hqv).elim
    | cons a l => simp [P, Path.first, hqv]
  have hl : P.last = origV.getD Q.last 0 := by
    have hgd : ∀ l : List ℕ, l ≠ [] →
        (l.map fun i => origV.getD i 0).getLastD 0 = origV.getD (l.getLastD 0) 0 := by
      intro l hl; induction l with
      | nil => exact (hl rfl).elim
      | cons a t ih =>
        cases t with
        | nil => rfl
        | cons b t' => simpa [List.getLastD] using ih (List.cons_ne_nil _ _)
    exact hgd Q.verts hQ.1
  exact ⟨⟨hP_ne, hP_nodup, hP_len, hP_verts, hP_edges⟩, hf, hl⟩

private lemma path_compass_to_induced {G : Graph} {h r : ℕ} (hh : 2 ≤ h)
    (hr : 2 ≤ r) (W : Wall G h r) {M_comp : List ℕ} (hM : markSet M_comp = W.compassVerts)
    {P : Path} (hP : P.IsPathIn G W.compassVerts {e | e < G.m}) :
    ∃ Q : Path,
      Q.verts = P.verts.map (subNewId (markPred M_comp)) ∧
      Q.IsPathIn (inducedGraph G M_comp) {v | v < (inducedGraph G M_comp).n}
        {e | e < (inducedGraph G M_comp).m} ∧
      Q.first = subNewId (markPred M_comp) P.first ∧
      Q.last = subNewId (markPred M_comp) P.last := by
  have hv_mem : ∀ v ∈ P.verts, v < G.n ∧ markPred M_comp v = true := by
    intro v hv
    have hvc := hP.2.2.2.1 v hv
    have hms : v ∈ markSet M_comp := hM.symm ▸ hvc
    exact ⟨W.compassVerts_lt hh hr hvc, decide_eq_true hms.2⟩
  have hstep : ∀ i : Fin P.edges.length,
      ∃ k : ℕ, ∃ hk : k < (inducedGraph G M_comp).m,
        Joins ((inducedGraph G M_comp).edge ⟨k, hk⟩)
          (subNewId (markPred M_comp) (P.verts.getD i 0))
          (subNewId (markPred M_comp) (P.verts.getD (i + 1) 0)) := by
    intro i
    obtain ⟨hm, _, hjoins⟩ := hP.2.2.2.2 i
    have hi1 : i.1 < P.verts.length := by have := hP.2.2.1; wr_omega
    have hi2 : i.1 + 1 < P.verts.length := by have := hP.2.2.1; wr_omega
    have hv1 := hv_mem (P.verts.getD i.1 0) (by rw [List.getD_eq_getElem _ _ hi1]; exact List.getElem_mem hi1)
    have hv2 := hv_mem (P.verts.getD (i.1 + 1) 0) (by rw [List.getD_eq_getElem _ _ hi2]; exact List.getElem_mem hi2)
    have hQpred : inducedEdgePred M_comp (G.edges.getD P.edges[i] (0, 0)) = true := by
      have heq : G.edges.getD P.edges[i] (0, 0) = G.edge ⟨P.edges[i], hm⟩ :=
        List.getD_eq_getElem _ _ hm
      rw [heq]
      simp only [inducedEdgePred, Bool.and_eq_true]
      rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ hv1.2, h2 ▸ hv2.2⟩
      · exact ⟨h1 ▸ hv2.2, h2 ▸ hv1.2⟩
    have hmem_oe : P.edges[i] ∈ subOrigE G (inducedEdgePred M_comp) :=
      mem_subOrigE_iff.mpr ⟨hm, hQpred⟩
    obtain ⟨k, hk_len, hkeq⟩ := List.mem_iff_getElem.mp hmem_oe
    have hk : k < (inducedGraph G M_comp).m := by
      rw [inducedGraph, subGraph_m]; exact hk_len
    refine ⟨k, hk, ?_⟩
    have hedge : (inducedGraph G M_comp).edge ⟨k, hk⟩ =
        (subNewId (markPred M_comp) (G.edge ⟨P.edges[i], hm⟩).1,
         subNewId (markPred M_comp) (G.edge ⟨P.edges[i], hm⟩).2) := by
      change (subEdges G (markPred M_comp) (inducedEdgePred M_comp))[k]'hk = _
      simp only [subEdges, List.getElem_map, hkeq]
      have hgd : G.edges.getD P.edges[i] (0, 0) = G.edge ⟨P.edges[i], hm⟩ :=
        List.getD_eq_getElem _ _ hm
      rw [hgd]
    rw [hedge]
    rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨by rw [h1], by rw [h2]⟩
    · right; exact ⟨by rw [h1], by rw [h2]⟩
  choose ef hef_lt hef_joins using hstep
  let Q : Path := ⟨P.verts.map (subNewId (markPred M_comp)), List.ofFn ef⟩
  have hQ_ne : Q.verts ≠ [] := mt List.map_eq_nil_iff.mp hP.1
  have hQ_nodup : Q.verts.Nodup := by
    refine List.Nodup.map_on ?_ hP.2.1
    intro a ha b hb hab
    obtain ⟨ha_lt, ha_p⟩ := hv_mem a ha
    obtain ⟨hb_lt, hb_p⟩ := hv_mem b hb
    calc a = (subOrigV G.n (markPred M_comp)).getD (subNewId (markPred M_comp) a) 0 :=
          (subOrigV_getD_subNewId ha_lt ha_p).symm
      _ = (subOrigV G.n (markPred M_comp)).getD (subNewId (markPred M_comp) b) 0 := by rw [hab]
      _ = b := subOrigV_getD_subNewId hb_lt hb_p
  have hQ_len : Q.edges.length + 1 = Q.verts.length := by simp [Q, hP.2.2.1]
  have hQ_verts : ∀ v ∈ Q.verts, v < (inducedGraph G M_comp).n := by
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact subNewId_lt (hv_mem u hu).1 (hv_mem u hu).2
  have hQ_edges : ∀ idx : Fin Q.edges.length,
      ∃ hm : Q.edges[idx] < (inducedGraph G M_comp).m, Q.edges[idx] < (inducedGraph G M_comp).m ∧
        Joins ((inducedGraph G M_comp).edge ⟨Q.edges[idx], hm⟩)
          (Q.verts.getD idx 0) (Q.verts.getD (idx + 1) 0) := by
    intro ⟨i, hi⟩
    have hi' : i < P.edges.length := by simpa [Q] using hi
    have hidx : Q.edges[i]'hi = ef ⟨i, hi'⟩ := by simp [Q]
    have hlt_i : Q.edges[i]'hi < (inducedGraph G M_comp).m := hidx ▸ hef_lt ⟨i, hi'⟩
    refine ⟨hlt_i, hlt_i, ?_⟩
    have hv1 : Q.verts.getD i 0 = subNewId (markPred M_comp) (P.verts.getD i 0) := by
      have hiV : i < P.verts.length := by have := hP.2.2.1; wr_omega
      rw [List.getD_eq_getElem _ _ (by simp [Q, hiV]), List.getD_eq_getElem _ _ hiV]
      simp [Q]
    have hv2 : Q.verts.getD (i + 1) 0 = subNewId (markPred M_comp) (P.verts.getD (i + 1) 0) := by
      have hiV : i + 1 < P.verts.length := by have := hP.2.2.1; wr_omega
      rw [List.getD_eq_getElem _ _ (by simp [Q, hiV]), List.getD_eq_getElem _ _ hiV]
      simp [Q]
    have hed : (inducedGraph G M_comp).edge ⟨Q.edges[i]'hi, hlt_i⟩ =
        (inducedGraph G M_comp).edge ⟨ef ⟨i, hi'⟩, hef_lt ⟨i, hi'⟩⟩ := by
      congr 1; exact Fin.ext hidx
    change Joins ((inducedGraph G M_comp).edge ⟨Q.edges[i]'hi, hlt_i⟩) _ _
    rw [hv1, hv2, hed]
    exact hef_joins ⟨i, hi'⟩
  have hf : Q.first = subNewId (markPred M_comp) P.first := by
    cases hpv : P.verts with
    | nil => exact (hP.1 hpv).elim
    | cons a l => simp [Q, Path.first, hpv]
  have hl : Q.last = subNewId (markPred M_comp) P.last := by
    have hgd : ∀ l : List ℕ, l ≠ [] →
        (l.map (subNewId (markPred M_comp))).getLastD 0 = subNewId (markPred M_comp) (l.getLastD 0) := by
      intro l hl; induction l with
      | nil => exact (hl rfl).elim
      | cons a t ih =>
        cases t with
        | nil => rfl
        | cons b t' => simpa [List.getLastD] using ih (List.cons_ne_nil _ _)
    exact hgd P.verts hP.1
  exact ⟨Q, rfl, ⟨hQ_ne, hQ_nodup, hQ_len, hQ_verts, hQ_edges⟩, hf, hl⟩

private lemma crosses_four_iff' {a b c d u₁ u₂ v₁ v₂ : ℕ}
    (hnd : [a, b, c, d].Nodup)
    (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂)
    (hu₁ : u₁ ∈ [a, b, c, d]) (hu₂ : u₂ ∈ [a, b, c, d])
    (hv₁ : v₁ ∈ [a, b, c, d]) (hv₂ : v₂ ∈ [a, b, c, d]) :
    Crosses [a, b, c, d] u₁ u₂ v₁ v₂ ↔
      (((u₁ = a ∧ u₂ = c) ∨ (u₁ = c ∧ u₂ = a)) ∧ ((v₁ = b ∧ v₂ = d) ∨ (v₁ = d ∧ v₂ = b))) ∨
      (((u₁ = b ∧ u₂ = d) ∨ (u₁ = d ∧ u₂ = b)) ∧ ((v₁ = a ∧ v₂ = c) ∨ (v₁ = c ∧ v₂ = a))) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    not_false_eq_true, and_true, not_or] at hnd
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hnd
  have hi_a : ([a, b, c, d] : List ℕ).idxOf a = 0 := List.idxOf_cons_self
  have hi_b : ([a, b, c, d] : List ℕ).idxOf b = 1 := by
    rw [List.idxOf_cons_ne _ hab, List.idxOf_cons_self]
  have hi_c : ([a, b, c, d] : List ℕ).idxOf c = 2 := by
    rw [List.idxOf_cons_ne _ hac, List.idxOf_cons_ne _ hbc, List.idxOf_cons_self]
  have hi_d : ([a, b, c, d] : List ℕ).idxOf d = 3 := by
    rw [List.idxOf_cons_ne _ had, List.idxOf_cons_ne _ hbd, List.idxOf_cons_ne _ hcd, List.idxOf_cons_self]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu₁ hu₂ hv₁ hv₂
  rcases hu₁ with rfl | rfl | rfl | rfl <;> rcases hu₂ with rfl | rfl | rfl | rfl <;>
  rcases hv₁ with rfl | rfl | rfl | rfl <;> rcases hv₂ with rfl | rfl | rfl | rfl <;>
  (try exact (hu rfl).elim) <;> (try exact (hv rfl).elim) <;>
  simp [Crosses, CyclicBetween, hi_a, hi_b, hi_c, hi_d, hab, hac, had, hbc, hbd, hcd,
    Ne.symm hab, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]

/-- The renumbered induced compass society has a cross if and only if `W` has a cross in its
compass. -/
theorem compassInducedSociety_hasCross_iff {G : Graph} (hG : G.IsValid) {h r : ℕ}
    (hh : 2 ≤ h) (hr : 2 ≤ r) (W : Wall G h r) {M_comp : List ℕ}
    (hMlen : M_comp.length = G.n) (hM : markSet M_comp = W.compassVerts) :
    (compassInducedSociety W M_comp).HasCross ↔ W.HasCrossInCompass := by
  have hS := compassInducedSociety_isValid hG hh hr W hM
  have hback_c : ∀ k : Fin 4,
      (inducedOrigV G M_comp).getD (subNewId (markPred M_comp) (W.corner k)) 0 = W.corner k := fun k =>
    subOrigV_getD_subNewId (corner_mem_markSet hh hr W hM k).1 (corner_mem_markSet hh hr W hM k).2
  constructor
  · rintro ⟨Q₁, Q₂, hQ₁, hQ₂, hdisj, hne₁, hne₂, hf₁, hl₁, hf₂, hl₂, hcr⟩
    obtain ⟨hP₁, hfP₁, hlP₁⟩ := path_induced_to_compass hG W hMlen hM hQ₁
    obtain ⟨hP₂, hfP₂, hlP₂⟩ := path_induced_to_compass hG W hMlen hM hQ₂
    have hPdisj : ∀ v ∈ Q₁.verts.map (fun i => (inducedOrigV G M_comp).getD i 0),
        v ∉ Q₂.verts.map (fun i => (inducedOrigV G M_comp).getD i 0) := by
      intro v hv1 hv2
      rw [List.mem_map] at hv1 hv2
      obtain ⟨i1, hi1, rfl⟩ := hv1
      obtain ⟨i2, hi2, heq⟩ := hv2
      have h1_lt : i1 < (subOrigV G.n (markPred M_comp)).length := hQ₁.2.2.2.1 i1 hi1
      have h2_lt : i2 < (subOrigV G.n (markPred M_comp)).length := hQ₂.2.2.2.1 i2 hi2
      have hi_eq : i1 = i2 := by
        calc i1 = subNewId (markPred M_comp) ((inducedOrigV G M_comp).getD i1 0) :=
              (subNewId_subOrigV_getD h1_lt).symm
          _ = subNewId (markPred M_comp) ((inducedOrigV G M_comp).getD i2 0) := by rw [heq]
          _ = i2 := subNewId_subOrigV_getD h2_lt
      exact hdisj i1 hi1 (hi_eq ▸ hi2)
    have hcr' := (crosses_four_iff' hS.2.1 hne₁ hne₂ hf₁ hl₁ hf₂ hl₂).mp hcr
    rcases hcr' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨⟨_, _⟩, ⟨_, _⟩, hP₁, hP₂, hPdisj, ?_, ?_⟩
      · rw [hfP₁, hlP₁]
        rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · left; rw [ha, hb]; exact ⟨hback_c 0, hback_c 2⟩
        · right; rw [ha, hb]; exact ⟨hback_c 2, hback_c 0⟩
      · rw [hfP₂, hlP₂]
        rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · left; rw [ha, hb]; exact ⟨hback_c 1, hback_c 3⟩
        · right; rw [ha, hb]; exact ⟨hback_c 3, hback_c 1⟩
    · refine ⟨⟨_, _⟩, ⟨_, _⟩, hP₂, hP₁, fun v hv2 hv1 => hPdisj v hv1 hv2, ?_, ?_⟩
      · rw [hfP₂, hlP₂]
        rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · left; rw [ha, hb]; exact ⟨hback_c 0, hback_c 2⟩
        · right; rw [ha, hb]; exact ⟨hback_c 2, hback_c 0⟩
      · rw [hfP₁, hlP₁]
        rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · left; rw [ha, hb]; exact ⟨hback_c 1, hback_c 3⟩
        · right; rw [ha, hb]; exact ⟨hback_c 3, hback_c 1⟩
  · rintro ⟨P₁, P₂, hP₁, hP₂, hdisj, hend₁, hend₂⟩
    obtain ⟨Q₁, hQv₁, hQ₁, hfQ₁, hlQ₁⟩ := path_compass_to_induced hh hr W hM hP₁
    obtain ⟨Q₂, hQv₂, hQ₂, hfQ₂, hlQ₂⟩ := path_compass_to_induced hh hr W hM hP₂
    have hQdisj : ∀ v ∈ Q₁.verts, v ∉ Q₂.verts := by
      intro v hv1 hv2
      rw [hQv₁, List.mem_map] at hv1
      rw [hQv₂, List.mem_map] at hv2
      obtain ⟨u1, hu1, rfl⟩ := hv1
      obtain ⟨u2, hu2, heq⟩ := hv2
      have h1c := hP₁.2.2.2.1 u1 hu1
      have h2c := hP₂.2.2.2.1 u2 hu2
      have h1p : markPred M_comp u1 = true :=
        decide_eq_true ((show u1 ∈ markSet M_comp from hM.symm ▸ h1c).2)
      have h2p : markPred M_comp u2 = true :=
        decide_eq_true ((show u2 ∈ markSet M_comp from hM.symm ▸ h2c).2)
      have hu_eq : u1 = u2 := by
        calc u1 = (subOrigV G.n (markPred M_comp)).getD (subNewId (markPred M_comp) u1) 0 :=
              (subOrigV_getD_subNewId (W.compassVerts_lt hh hr h1c) h1p).symm
          _ = (subOrigV G.n (markPred M_comp)).getD (subNewId (markPred M_comp) u2) 0 := by rw [heq]
          _ = u2 := subOrigV_getD_subNewId (W.compassVerts_lt hh hr h2c) h2p
      exact hdisj u1 hu1 (hu_eq ▸ hu2)
    have hnd := hS.2.1
    simp only [compassInducedSociety, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, not_false_eq_true, and_true, not_or] at hnd
    have hne₁ : Q₁.first ≠ Q₁.last := by
      rw [hfQ₁, hlQ₁]
      rcases hend₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
      · exact hnd.1.2.1
      · exact Ne.symm hnd.1.2.1
    have hne₂ : Q₂.first ≠ Q₂.last := by
      rw [hfQ₂, hlQ₂]
      rcases hend₂ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
      · exact hnd.2.1.2
      · exact Ne.symm hnd.2.1.2
    have hf₁ : Q₁.first ∈ (compassInducedSociety W M_comp).sites := by
      rw [hfQ₁]; rcases hend₁ with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> simp [compassInducedSociety]
    have hl₁ : Q₁.last ∈ (compassInducedSociety W M_comp).sites := by
      rw [hlQ₁]; rcases hend₁ with ⟨_, hb⟩ | ⟨_, hb⟩ <;> rw [hb] <;> simp [compassInducedSociety]
    have hf₂ : Q₂.first ∈ (compassInducedSociety W M_comp).sites := by
      rw [hfQ₂]; rcases hend₂ with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> simp [compassInducedSociety]
    have hl₂ : Q₂.last ∈ (compassInducedSociety W M_comp).sites := by
      rw [hlQ₂]; rcases hend₂ with ⟨_, hb⟩ | ⟨_, hb⟩ <;> rw [hb] <;> simp [compassInducedSociety]
    have hcr : Crosses (compassInducedSociety W M_comp).sites Q₁.first Q₁.last Q₂.first Q₂.last := by
      change Crosses [subNewId (markPred M_comp) (W.corner 0),
                      subNewId (markPred M_comp) (W.corner 1),
                      subNewId (markPred M_comp) (W.corner 2),
                      subNewId (markPred M_comp) (W.corner 3)] Q₁.first Q₁.last Q₂.first Q₂.last
      rw [crosses_four_iff' hS.2.1 hne₁ hne₂ hf₁ hl₁ hf₂ hl₂]
      left
      constructor
      · rw [hfQ₁, hlQ₁]
        rcases hend₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨by rw [ha], by rw [hb]⟩
        · exact Or.inr ⟨by rw [ha], by rw [hb]⟩
      · rw [hfQ₂, hlQ₂]
        rcases hend₂ with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨by rw [ha], by rw [hb]⟩
        · exact Or.inr ⟨by rw [ha], by rw [hb]⟩
    exact ⟨Q₁, Q₂, hQ₁, hQ₂, hQdisj, hne₁, hne₂, hf₁, hl₁, hf₂, hl₂, hcr⟩

/-- `compassInducedSociety W M_comp` has a proper cross if and only if `W` is not flat. -/
theorem compassInducedSociety_hasProperCross_iff {G : Graph} (hG : G.IsValid) {h r : ℕ}
    (hh : 2 ≤ h) (hr : 2 ≤ r) (W : Wall G h r) {M_comp : List ℕ}
    (hMlen : M_comp.length = G.n) (hM : markSet M_comp = W.compassVerts) :
    (compassInducedSociety W M_comp).HasProperCross ↔ ¬ W.IsFlat := by
  have hS := compassInducedSociety_isValid hG hh hr W hM
  rw [Society.hasProperCross_iff_hasCross hS,
    compassInducedSociety_hasCross_iff hG hh hr W hMlen hM,
    W.isFlat_iff_no_cross hG hh hr, not_not]

/-- `compassInducedSociety W M_comp` admits an vortex-free disk rendition if and only if `W` is
flat. -/
theorem compassInducedSociety_hasOrdinaryRendition_iff {G : Graph} (hG : G.IsValid) {h r : ℕ}
    (hh : 2 ≤ h) (hr : 2 ≤ r) (W : Wall G h r) {M_comp : List ℕ}
    (hMlen : M_comp.length = G.n) (hM : markSet M_comp = W.compassVerts) :
    (compassInducedSociety W M_comp).HasOrdinaryRendition ↔ W.IsFlat := by
  have hS := compassInducedSociety_isValid hG hh hr W hM
  rw [lemma_8_3_iff hS, compassInducedSociety_hasProperCross_iff hG hh hr W hMlen hM, not_not]

/-! ## Pure model of the four-corner index scan on `origV` -/

/-- Index of `target` within `origV.take i`, or `0` if not yet seen. -/
def scanIdxPrefix (origV : List ℕ) (target : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if origV.getD i 0 = target then i else scanIdxPrefix origV target i

lemma scanIdxPrefix_eq_of_nodup_getD {origV : List ℕ} (hnd : origV.Nodup) {target idx : ℕ}
    (hidx : idx < origV.length) (hget : origV.getD idx 0 = target) :
    ∀ i, idx < i → i ≤ origV.length → scanIdxPrefix origV target i = idx := by
  intro i hlt hle
  induction i with
  | zero => wr_omega
  | succ i ih =>
    simp only [scanIdxPrefix]
    by_cases heq : i = idx
    · subst heq; exact ite_eq_left_iff.mpr (fun h => (h hget).elim)
    · have hne : origV.getD i 0 ≠ target := by
        intro h1
        have hi : i < origV.length := by wr_omega
        rw [List.getD_eq_getElem _ _ hi] at h1
        rw [List.getD_eq_getElem _ _ hidx] at hget
        exact heq ((List.Nodup.getElem_inj_iff hnd).mp (h1.trans hget.symm))
      rw [ite_eq_right_iff.mpr (fun h => (hne h).elim)]
      exact ih (by wr_omega) (by wr_omega)

lemma scanIdxPrefix_subOrigV {n v : ℕ} {P : ℕ → Bool} (hv : v < n) (hP : P v = true) :
    scanIdxPrefix (subOrigV n P) v (subOrigV n P).length = subNewId P v :=
  scanIdxPrefix_eq_of_nodup_getD (subOrigV_nodup n P) (subNewId_lt hv hP)
    (subOrigV_getD_subNewId hv hP) _ (subNewId_lt hv hP) le_rfl

end MinorDecomp

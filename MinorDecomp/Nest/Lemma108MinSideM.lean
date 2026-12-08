module

public import MinorDecomp.Nest.Lemma108MinSide
public import MinorDecomp.Nest.Lemma108MarkOps
public import MinorDecomp.Flow.L108FlowX
import MinorDecomp.Wram.FastArithHook

/-!
# The rounds of the fan cut on masks (a step of `splitEntry`)

The program `l108MinSide` keeps the set `P` of a round as a mask, one word per vertex. This file
says what one round does to the mask, from the answer of `disjointPaths` from the targets `T` to
`P` (`L108AnswerX`).

* `l108Fin M`: the set of a mask, as a `Finset`. Its coercion is `markSet M` (`coe_l108Fin`).
* `L108MinPre`: the hypotheses of `largestMinSourceSide` on masks.
* `L108MinInv G MV MT z k c M`: the state at the start of a round. `M` is the mask of a connected
  set `P ∋ z` in `V_H`, with a cut of at most `k` vertices, and every cut has at least `c`.
  The first round has `c = 1` (`l108_min_first`).
* `L108ExtAns`: the answer of the scan of the edges for a vertex next to the source side.
* `l108_min_step`: one round. The cut `S` of the flow has between `c` and `k` vertices. If it has
  `k`, the source side gives the output `L108MinSideOut`. Otherwise the scan finds a vertex `w`
  next to the source side, and the source side with `w` satisfies the invariant with `c + 1`.
-/

@[expose] public section

namespace MinorDecomp

open Flow

/-! ## The set of a mask -/

/-- The set of the vertices with a nonzero word in the mask `M`. -/
def l108Fin (M : List ℕ) : Finset ℕ :=
  (Finset.range M.length).filter fun v => M.getD v 0 ≠ 0

theorem mem_l108Fin {M : List ℕ} {v : ℕ} : v ∈ l108Fin M ↔ v < M.length ∧ M.getD v 0 ≠ 0 := by
  simp [l108Fin]

theorem coe_l108Fin (M : List ℕ) : ((l108Fin M : Finset ℕ) : Set ℕ) = markSet M := by
  ext v
  simp [mem_l108Fin, markSet]

/-- Setting a nonzero word adds the vertex to the set of the mask. -/
theorem l108Fin_set {M : List ℕ} {v a : ℕ} (hv : v < M.length) (ha : a ≠ 0) :
    l108Fin (M.set v a) = insert v (l108Fin M) := by
  ext u
  simp only [mem_l108Fin, List.length_set, Finset.mem_insert]
  by_cases hu : u = v
  · subst hu
    simp [ha, hv]
  · by_cases hl : u < M.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_set_ne (Ne.symm hu),
        ← List.getD_eq_getElem _ 0 hl]
      simp [hu, hl]
    · simp [hu, hl]

theorem l108Fin_replicate (n : ℕ) : l108Fin (List.replicate n 0) = ∅ := by
  ext v
  simp [mem_l108Fin]

/-- The words of a list without repeats, all below `n`, are at most `n`. -/
theorem l108_nodup_length_le {L : List ℕ} {n : ℕ} (hnd : L.Nodup) (hlt : ∀ v ∈ L, v < n) :
    L.length ≤ n := by
  rw [← List.toFinset_card_of_nodup hnd]
  calc L.toFinset.card ≤ (Finset.range n).card :=
        Finset.card_le_card fun v hv => Finset.mem_range.mpr (hlt v (List.mem_toFinset.mp hv))
    _ = n := Finset.card_range n

/-! ## The hypotheses and the invariant -/

/-- The hypotheses of `largestMinSourceSide` (`DiskSplitPrep.lean`), on the masks `MV` of `V_H`
and `MT` of the targets `T`. -/
structure L108MinPre (G : Graph) (MV MT : List ℕ) (z k : ℕ) : Prop where
  valid : G.IsValid
  lenV : MV.length = G.n
  lenT : MT.length = G.n
  z_mem : z ∈ l108Fin MV
  T_sub : l108Fin MT ⊆ l108Fin MV
  k_pos : 1 ≤ k
  k_le : k ≤ (l108Fin MT).card
  conn : (G.adj.induce ((l108Fin MV : Finset ℕ) : Set ℕ)).Connected

/-- **The state at the start of a round**: `M` is the mask of a connected set `P ∋ z` in `V_H`,
some cut between `T` and `P` has at most `k` vertices, and every cut has at least `c`. -/
structure L108MinInv (G : Graph) (MV MT : List ℕ) (z k c : ℕ) (M : List ℕ) : Prop where
  len : M.length = G.n
  z_mem : z ∈ l108Fin M
  sub : l108Fin M ⊆ l108Fin MV
  conn : (G.adj.induce ((l108Fin M : Finset ℕ) : Set ℕ)).Connected
  sep : ∃ U : Finset ℕ, IsABSeparator G (markSet MV) (markSet MT) (markSet M) (U : Set ℕ) ∧
    U.card ≤ k
  low : ∀ U : Finset ℕ, IsABSeparator G (markSet MV) (markSet MT) (markSet M) (U : Set ℕ) →
    c ≤ U.card

/-- **The first round** has `P = {z}` and `c = 1`: a path joins a target to `z` in `G[V_H]`, so
every cut has a vertex. -/
theorem l108_min_first {G : Graph} {MV MT : List ℕ} {z k : ℕ} (hpre : L108MinPre G MV MT z k) :
    L108MinInv G MV MT z k 1 ((List.replicate G.n 0).set z 1) := by
  have hzn : z < G.n := hpre.lenV ▸ (mem_l108Fin.mp hpre.z_mem).1
  have hP : l108Fin ((List.replicate G.n 0).set z 1) = {z} := by
    rw [l108Fin_set (by simpa using hzn) one_ne_zero, l108Fin_replicate]
    rfl
  have hPm : markSet ((List.replicate G.n 0).set z 1) = (({z} : Finset ℕ) : Set ℕ) := by
    rw [← coe_l108Fin, hP]
  obtain ⟨hsub, hconn, hsep⟩ := l108_round_first (G := G) (T := l108Fin MT) hpre.z_mem
  refine ⟨by simp, by rw [hP]; simp, by rw [hP]; exact hsub, by rw [hP]; exact hconn,
    ⟨{z}, ?_, by simpa using hpre.k_pos⟩, fun U hU => ?_⟩
  · rw [hPm, ← coe_l108Fin, ← coe_l108Fin]
    exact hsep
  · rw [hPm, ← coe_l108Fin, ← coe_l108Fin] at hU
    have hS := isABSeparator_to_isSeparatorIn hU
    obtain ⟨t, ht⟩ : (l108Fin MT).Nonempty := by
      rw [← Finset.card_pos]
      have := hpre.k_le; have := hpre.k_pos; wr_omega
    obtain ⟨w, hw⟩ := l108_conn_walk hpre.conn (hpre.T_sub ht) hpre.z_mem
    have hsub' := w.support_bypass_subset_support
    obtain ⟨y, -, hyU⟩ := hS.2 t ht z (Finset.mem_singleton_self z) w.bypass w.bypass_isPath
      fun y hy => hw y (hsub' hy)
    exact Finset.card_pos.mpr ⟨y, hyU⟩

/-! ## The scan for a vertex next to the source side -/

/-- Edge `e` joins a vertex of the mask `F` to a vertex of the mask `V` off `F`. -/
def l108ExtC (F V : List ℕ) (e : ℕ × ℕ) : Prop :=
  (F.getD e.1 0 ≠ 0 ∧ F.getD e.2 0 = 0 ∧ V.getD e.2 0 ≠ 0) ∨
    (F.getD e.2 0 ≠ 0 ∧ F.getD e.1 0 = 0 ∧ V.getD e.1 0 ≠ 0)

/-- The scan found the vertex `r - 1` on the edge `e`, next to `F` and in `V` off `F`. -/
def l108ExtHit (F V : List ℕ) (e : ℕ × ℕ) (r : ℕ) : Prop :=
  (F.getD e.1 0 ≠ 0 ∧ F.getD e.2 0 = 0 ∧ V.getD e.2 0 ≠ 0 ∧ r = e.2 + 1) ∨
    (F.getD e.2 0 ≠ 0 ∧ F.getD e.1 0 = 0 ∧ V.getD e.1 0 ≠ 0 ∧ r = e.1 + 1)

/-- **The answer of the scan**: `0` when no edge joins `F` to `V` off `F`, and otherwise `w + 1`
for the end `w` off `F` of such an edge. -/
def L108ExtAns (G : Graph) (F V : List ℕ) (r : ℕ) : Prop :=
  (r = 0 ∧ ∀ j < G.m, ¬ l108ExtC F V (G.edges.getD j (0, 0))) ∨
    ∃ j < G.m, l108ExtHit F V (G.edges.getD j (0, 0)) r

/-- **The scan finds a vertex next to the source side** when there is one. -/
theorem l108_ext_found {G : Graph} {F V : List ℕ} {r : ℕ} (hG : G.IsValid) (hF : F.length = G.n)
    (hV : V.length = G.n) (hans : L108ExtAns G F V r)
    (hex : ∃ u ∈ l108Fin F, ∃ w ∈ l108Fin V \ l108Fin F, G.adj.Adj u w) :
    r ≠ 0 ∧ ∃ u ∈ l108Fin F, r - 1 ∈ l108Fin V \ l108Fin F ∧ G.adj.Adj u (r - 1) := by
  rcases hans with ⟨-, hno⟩ | ⟨j, hj, hhit⟩
  · exfalso
    obtain ⟨u, hu, w, hw, hne, e, he, hJ⟩ := hex
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have hgd : G.edges.getD i (0, 0) = G.edges[i] := List.getD_eq_getElem _ _ hi
    obtain ⟨huF, hu0⟩ := mem_l108Fin.mp hu
    obtain ⟨hwV, hwF⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨-, hw0⟩ := mem_l108Fin.mp hwV
    have hw1 : F.getD w 0 = 0 := by
      by_contra h
      exact hwF (mem_l108Fin.mpr ⟨by rw [hF]; exact hV ▸ (mem_l108Fin.mp hwV).1, h⟩)
    apply hno i hi
    rw [hgd]
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1 ▸ hu0, h2 ▸ hw1, h2 ▸ hw0⟩
    · exact Or.inr ⟨h2 ▸ hu0, h1 ▸ hw1, h1 ▸ hw0⟩
  · have hjm : j < G.edges.length := hj
    have hE := hG _ (List.getElem_mem hjm)
    rw [List.getD_eq_getElem _ _ hjm] at hhit
    wr_set e := G.edges[j]
    have hmem : e ∈ G.edges := List.getElem_mem hjm
    rcases hhit with ⟨h1, h2, h3, rfl⟩ | ⟨h1, h2, h3, rfl⟩
    · refine ⟨by wr_omega, e.1, mem_l108Fin.mpr ⟨by rw [hF]; exact hE.1, h1⟩, ?_, ?_⟩
      · rw [Nat.add_sub_cancel]
        exact Finset.mem_sdiff.mpr ⟨mem_l108Fin.mpr ⟨by rw [hV]; exact hE.2, h3⟩,
          fun h => (mem_l108Fin.mp h).2 h2⟩
      · rw [Nat.add_sub_cancel]
        exact ⟨fun h => h1 (h ▸ h2), e, hmem, Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨by wr_omega, e.2, mem_l108Fin.mpr ⟨by rw [hF]; exact hE.2, h1⟩, ?_, ?_⟩
      · rw [Nat.add_sub_cancel]
        exact Finset.mem_sdiff.mpr ⟨mem_l108Fin.mpr ⟨by rw [hV]; exact hE.1, h3⟩,
          fun h => (mem_l108Fin.mp h).2 h2⟩
      · rw [Nat.add_sub_cancel]
        exact ⟨fun h => h1 (h ▸ h2), e, hmem, Or.inr ⟨rfl, rfl⟩⟩

/-! ## One round -/

/-- The mask of the source side: the vertices of `V_H` off `W`, and `S`. -/
theorem l108Fin_source {MV S W : List ℕ} (hSV : ∀ v ∈ S, v ∈ l108Fin MV) :
    l108Fin (l108Put (l108Put MV W 0) S 1) = l108F (l108Fin MV) S.toFinset W.toFinset := by
  ext v
  rw [mem_l108F, mem_l108Fin, l108Put_length, l108Put_length, List.mem_toFinset, List.mem_toFinset]
  constructor
  · rintro ⟨hv, h⟩
    rw [l108Put_getD _ _ _ (by rw [l108Put_length]; exact hv), l108Put_getD _ _ _ hv] at h
    by_cases hS : v ∈ S
    · exact ⟨hSV v hS, Or.inr hS⟩
    · by_cases hW : v ∈ W
      · simp [hS, hW] at h
      · simp only [hS, hW, ite_false] at h
        exact ⟨mem_l108Fin.mpr ⟨hv, h⟩, Or.inl hW⟩
  · rintro ⟨hv, h⟩
    obtain ⟨hvl, hv0⟩ := mem_l108Fin.mp hv
    refine ⟨hvl, ?_⟩
    rw [l108Put_getD _ _ _ (by rw [l108Put_length]; exact hvl), l108Put_getD _ _ _ hvl]
    rcases h with hW | hS
    · by_cases hS : v ∈ S
      · simp [hS]
      · simp only [hS, hW, ite_false]
        exact hv0
    · simp [hS]

/-- **One round**: from the answer of `disjointPaths` from `T` to `P`, the cut
`S` and its side `W`. The cut has between `c` and `k` vertices. With `k`, the source side is the
output. With fewer, the scan finds a vertex `w` next to the source side, and the source side with
`w` satisfies the invariant with `c + 1`. -/
theorem l108_min_step {G : Graph} {MV MT M : List ℕ} {z k c : ℕ} (hpre : L108MinPre G MV MT z k)
    (hinv : L108MinInv G MV MT z k c M) {out : List ℕ}
    (hans : L108AnswerX G (markSet MV) (markSet MT) (markSet M) (k + 1) out) :
    ∃ S W : List ℕ, out = 1 :: encList S ++ encList W ∧ S.Nodup ∧
      c ≤ S.length ∧ S.length ≤ k ∧ (∀ v ∈ S, v < G.n) ∧ (∀ v ∈ W, v < G.n) ∧
      W.length ≤ G.n ∧
      (S.length = k → L108MinSideOut G (l108Fin MV) (l108Fin MT) z k
        (l108Fin (l108Put (l108Put MV W 0) S 1)) S.toFinset) ∧
      (S.length < k → ∀ r, L108ExtAns G (l108Put (l108Put MV W 0) S 1) MV r →
        r ≠ 0 ∧ r - 1 < G.n ∧
          L108MinInv G MV MT z k (c + 1) ((l108Put (l108Put MV W 0) S 1).set (r - 1) 1)) := by
  wr_set V_H := l108Fin MV with hVdef
  wr_set T := l108Fin MT with hTdef
  wr_set P := l108Fin M with hPdef
  have hV : markSet MV = (V_H : Set ℕ) := (coe_l108Fin MV).symm
  have hT : markSet MT = (T : Set ℕ) := (coe_l108Fin MT).symm
  have hPm : markSet M = (P : Set ℕ) := (coe_l108Fin M).symm
  obtain ⟨U, hU, hUk⟩ := hinv.sep
  rw [hV, hT, hPm] at hU
  have hUs := isABSeparator_to_isSeparatorIn hU
  rcases hans with ⟨ps, hps, hlen, -⟩ | ⟨S, W, hSnd, hWnd, -, hsep, ⟨ps, hps, hlen⟩, hside,
    hclose, hout⟩
  · exfalso
    rw [hV, hT, hPm] at hps
    have := Graph.card_le_of_disjointPathsIn_and_separatorIn
      (isDisjointABPaths_to_hasDisjointPathsIn hps) hUs
    wr_omega
  have hSset : {v | v ∈ S} = ((S.toFinset : Finset ℕ) : Set ℕ) := by ext; simp
  have hWset : {v | v ∈ W} = ((W.toFinset : Finset ℕ) : Set ℕ) := by ext; simp
  have hScard : S.toFinset.card = S.length := List.toFinset_card_of_nodup hSnd
  rw [hV, hT, hPm, hSset] at hsep
  rw [hV, hT, hPm] at hps
  rw [hV, hT, hPm, hSset, hWset] at hside
  have hr : L108Round G V_H T P S.toFinset W.toFinset := by
    refine ⟨hsep, ⟨ps, hps, by rw [hlen, hScard]⟩, hside, fun S'' hS'' hc v hv hvS => ?_⟩
    rw [hScard] at hc
    rw [hV, hT, hPm] at hclose
    exact hclose S'' hS'' hc v (List.mem_toFinset.mp hv) (fun h => hvS (List.mem_toFinset.mpr h))
  have hSV : ∀ v ∈ S, v ∈ V_H := fun v hv => hside.1.trans hside.2.1 (by simpa using hv)
  have hWV : ∀ v ∈ W, v ∈ V_H := fun v hv => hside.2.1 (by simpa using hv)
  have hVn : ∀ v ∈ V_H, v < G.n := fun v hv => hpre.lenV ▸ (mem_l108Fin.mp hv).1
  have hcS : c ≤ S.length := by
    have := hinv.low S.toFinset (by rw [hV, hT, hPm]; exact hsep)
    wr_omega
  have hSk : S.length ≤ k := by
    have := Graph.card_le_of_disjointPathsIn_and_separatorIn
      (isDisjointABPaths_to_hasDisjointPathsIn hps) hUs
    wr_omega
  have hWn : ∀ v ∈ W, v < G.n := fun v hv => hVn v (hWV v hv)
  have hF := l108Fin_source (MV := MV) (W := W) hSV
  have hPV : P ⊆ V_H := hinv.sub
  refine ⟨S, W, hout, hSnd, hcS, hSk, fun v hv => hVn v (hSV v hv), hWn,
    l108_nodup_length_le hWnd hWn, fun hk => ?_, fun hk r hext => ?_⟩
  · rw [hF]
    exact hr.out hPV hpre.conn hinv.conn hinv.z_mem (by rw [hScard]; exact hk)
  · have hFl : (l108Put (l108Put MV W 0) S 1).length = G.n := by
      rw [l108Put_length, l108Put_length, hpre.lenV]
    have hex := hr.exists_edge hPV hpre.T_sub hpre.conn hinv.z_mem (by
      rw [hScard]; have : k ≤ T.card := hpre.k_le; wr_omega)
    rw [← hF] at hex
    obtain ⟨hr0, u, hu, hw, hadj⟩ := l108_ext_found hpre.valid hFl hpre.lenV hext hex
    rw [hF] at hu hw
    obtain ⟨hz', hsub', hconn', hsep', hcard', hlow'⟩ :=
      hr.next hPV hpre.conn hinv.conn hinv.z_mem hu hw hadj
    have hwn : r - 1 < G.n := hVn _ (Finset.mem_sdiff.mp hw).1
    have hset : l108Fin ((l108Put (l108Put MV W 0) S 1).set (r - 1) 1) =
        insert (r - 1) (l108F V_H S.toFinset W.toFinset) := by
      rw [l108Fin_set (by rw [hFl]; exact hwn) one_ne_zero, hF]
    have hsetm : markSet ((l108Put (l108Put MV W 0) S 1).set (r - 1) 1) =
        ((insert (r - 1) (l108F V_H S.toFinset W.toFinset) : Finset ℕ) : Set ℕ) := by
      rw [← coe_l108Fin, hset]
    refine ⟨hr0, hwn, ⟨by rw [List.length_set, hFl], by rw [hset]; exact hz',
      by rw [hset]; exact hsub', by rw [hset]; exact hconn',
      ⟨insert (r - 1) S.toFinset, by rw [hsetm, hV, hT]; exact hsep', by wr_omega⟩,
      fun U' hU' => ?_⟩⟩
    rw [hsetm, hV, hT] at hU'
    have := hlow' U' hU'
    wr_omega

end MinorDecomp

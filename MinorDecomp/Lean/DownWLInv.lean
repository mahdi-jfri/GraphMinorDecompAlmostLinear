module

public import MinorDecomp.Lean.DownWLInvBase
import MinorDecomp.Lean.TreeBranch
import MinorDecomp.Lean.SBDSplitFamily
import MinorDecomp.Lean.DownWLTorso
import MinorDecomp.Wram.FastArithHook

/-!
# The invariant of the loop of Lemma 9.9

The loop of Lemma 9.9 (`lem:downwlalgfinallem`) takes the nodes `q[n - 1], …, q[0]` of a
top-down order `q` of the start store `S₀` (`IsTopOrder`), so each node comes after all its
children. Before the turn `i`, the nodes `q[0], …, q[i]` are not reached yet. The prefix `P` of
the paper is the set of the internal nodes not reached yet together with the set `P_s`, which the
program keeps as the flags `ps[x] = 1` (`InP`). The set `P_b` of the paper is the node of the
current turn between its two cases.

At its turn, an internal node `y = q[i]` first takes in its children in `P_s` (Case 2 of the
paper, a chain of contractions). If `y` is not the root, it is then split by the parts of
Lemma 9.6 (Case 3): with one part, the side of `y` towards its parent is well-linked and `y` leaves
`P`; with two or more parts, the new nodes have well-linked sides and `y` goes to `P_s`. A leaf
has nothing to do. Case 1 of the paper is Case 2 with no children in `P_s`.

`DwInv` is the invariant before a turn, and `DwMid` the one between the two cases. The results:

* `DwInv.init`: the invariant holds at the start (the sides of the leaves are single
  hyperedges);
* `DwInv.leaf`: the turn of a leaf;
* `DwInv.case2`: Case 2, with Lemma 9.7 for the merged torso (`merged_unbreakable`);
* `DwMid.one` and `DwMid.split`: Case 3 with one part, and with two or more parts;
* `DwMid.atRoot`: after Case 2 at the root, the decomposition is downwards well-linked and
  `(2^{O(k)}, k)`-unbreakable, with adhesion size at most `2k` (`DwOut`).
-/

public section

namespace MinorDecomp

namespace SBDState

variable {G : HGraph ℕ ℕ}

/-- The unbreakability at the end of Lemma 9.9: Lemma 9.7 with torsos of at most
`2k (2^{2k} + 1)` vertices, that is `2k (2^{2k} + 1) · 3 · 2^{3k} = 2^{O(k)}`. -/
@[expose] def dwBound (k : ℕ) : ℕ := 2 * k * (2 ^ (2 * k) + 1) * 3 * 2 ^ (3 * k)

lemma two_mul_le_dwBound (k : ℕ) : 2 * k ≤ dwBound k := by
  unfold dwBound
  have h1 : 1 ≤ 2 ^ (2 * k) + 1 := Nat.le_add_left 1 _
  have h2 : 1 ≤ 2 ^ (3 * k) := Nat.one_le_two_pow
  calc 2 * k = 2 * k * 1 * 1 * 1 := by ring
    _ ≤ 2 * k * (2 ^ (2 * k) + 1) * 3 * 2 ^ (3 * k) := by gcongr; wr_omega

/-- The input of Lemma 9.9 by node numbers: a valid store `S₀` with adhesion size at most `2k`
and an internal root, a top-down order `q` of its nodes, torsos of multiplicity at most `3` with
`(2k, k)`-unbreakable vertex sets, and semi-internally connected sides towards the parents. -/
structure DwPre (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) (q : List ℕ) : Prop where
  k_pos : 1 ≤ k
  va : S0.ValidAdh G
  adh : ∀ hV : S0.Valid G, hV.toSBD.adhSize ≤ 2 * k
  root_int : S0.nIsLeaf.getD S0.root 0 = 0
  top : S0.IsTopOrder q
  mult : ∀ x < S0.capN, S0.nActive.getD x 0 = 1 → S0.nIsLeaf.getD x 0 = 0 →
    multOf G S0 x ≤ 3
  unbr : ∀ x < S0.capN, S0.nActive.getD x 0 = 1 → S0.nIsLeaf.getD x 0 = 0 →
    G.IsUnbreakableSet (2 * k) k (bagOf G S0 x)
  sic : ∀ x < S0.capN, S0.nActive.getD x 0 = 1 → x ≠ S0.root →
    G.IsSemiInternallyConnected (downSide G S0 x)

/-- The node `x` is in the prefix `P` before the turn `j`: it is an internal node of `S₀` not
reached yet (in `q[0], …, q[j - 1]`), or it is in `P_s` (`ps[x] = 1`). -/
@[expose] def InP (S0 : SBDState) (q : List ℕ) (j : ℕ) (ps : List ℕ) (x : ℕ) : Prop :=
  (x ∈ q.take j ∧ S0.nIsLeaf.getD x 0 = 0) ∨ ps.getD x 0 = 1

/-- What the loop keeps about a node not reached yet: it is as in `S₀`. -/
@[expose] def Unreached (G : HGraph ℕ ℕ) (S0 S : SBDState) (x : ℕ) : Prop :=
  S.nActive.getD x 0 = 1 ∧ S.nIsLeaf.getD x 0 = S0.nIsLeaf.getD x 0 ∧
    bagOf G S x = bagOf G S0 x ∧ multOf G S x = multOf G S0 x ∧
    S.nDeg.getD x 0 = S0.nDeg.getD x 0 ∧ S.nSize.getD x 0 = S0.nSize.getD x 0 ∧
    (x ≠ S0.root → downSide G S x = downSide G S0 x ∧ S.parNode x = S0.parNode x)

/-- The shared input of the loops of Lemmas 9.2 and 9.9. -/
structure LoopPre (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) (q : List ℕ) : Prop where
  k_pos : 1 ≤ k
  va : S0.ValidAdh G
  adh : ∀ hV : S0.Valid G, hV.toSBD.adhSize ≤ 2 * k
  root_int : S0.nIsLeaf.getD S0.root 0 = 0
  top : S0.IsTopOrder q

lemma DwPre.toLoop {k : ℕ} {S0 : SBDState} {q : List ℕ} (hP : DwPre G k S0 q) :
    LoopPre G k S0 q :=
  ⟨hP.k_pos, hP.va, hP.adh, hP.root_int, hP.top⟩

/-- The facts shared by `LoopInv` and `LoopMid`, parameterized by the downward side property
`sideP` and the unbreakability bound `unbrA`. -/
structure LoopCommon (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) (q : List ℕ) (j : ℕ)
    (S : SBDState) (ps : List ℕ) (sideP : Finset ℕ → Prop) (unbrA : ℕ) : Prop where
  va : S.ValidAdh G
  adh : ∀ hV : S.Valid G, hV.toSBD.adhSize ≤ 2 * k
  root : S.root = S0.root
  capN : S.capN = S0.capN
  nodeNext : S0.nodeNext ≤ S.nodeNext
  ps_len : ps.length = S0.capN
  /-- The nodes of `P_s` are internal nodes of `S₀` already reached. -/
  ps_mem : ∀ x, ps.getD x 0 = 1 → x ∈ q ∧ x ∉ q.take j ∧ S0.nIsLeaf.getD x 0 = 0
  /-- Every node outside `P`, other than the root, satisfies `sideP` on its downward side. -/
  side : ∀ x < S.capN, S.nActive.getD x 0 = 1 → x ≠ S.root → ¬ InP S0 q j ps x →
    sideP (downSide G S x)
  /-- Every internal torso is `(unbrA, k)`-unbreakable. -/
  unbr : ∀ x < S.capN, S.nActive.getD x 0 = 1 → S.nIsLeaf.getD x 0 = 0 →
    G.IsUnbreakableSet unbrA k (bagOf G S x)

/-- The facts on a node `x` of `P_s`, parameterized by the extra node property `psProp`. -/
@[expose] def LoopPsNode (k : ℕ) (S0 : SBDState) (q : List ℕ) (j m : ℕ)
    (S : SBDState) (ps : List ℕ) (psProp : SBDState → ℕ → Prop) (x : ℕ) : Prop :=
  S.nIsLeaf.getD x 0 = 0 ∧ x ≠ S.root ∧ S.nDeg.getD x 0 ≤ 2 ^ (2 * k) + 1 ∧
    psProp S x ∧ S.parNode x ∈ q.take m ∧
    ∀ c, S.IsChild x c → ¬ InP S0 q j ps c

/-- **The generic loop invariant before the turn `j - 1`.** -/
structure LoopInv (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) (q : List ℕ) (j : ℕ) (S : SBDState)
    (ps : List ℕ) (sideP : Finset ℕ → Prop) (unbrA : ℕ) (psProp : SBDState → ℕ → Prop) : Prop
    extends LoopCommon G k S0 q j S ps sideP unbrA where
  unr : ∀ x ∈ q.take j, Unreached G S0 S x
  ps_node : ∀ x < S.capN, S.nActive.getD x 0 = 1 → ps.getD x 0 = 1 →
    LoopPsNode k S0 q j j S ps psProp x

/-- **The generic invariant between the two cases of the turn `i`.** -/
structure LoopMid (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) (q : List ℕ) (i : ℕ) (S : SBDState)
    (ps : List ℕ) (sideP : Finset ℕ → Prop) (unbrA : ℕ) (psProp : SBDState → ℕ → Prop) : Prop
    extends LoopCommon G k S0 q (i + 1) S ps sideP unbrA where
  unr : ∀ x ∈ q.take i, Unreached G S0 S x
  y_act : S.nActive.getD (q.getD i 0) 0 = 1
  y_leaf : S.nIsLeaf.getD (q.getD i 0) 0 = 0
  y_side : q.getD i 0 ≠ S0.root → downSide G S (q.getD i 0) = downSide G S0 (q.getD i 0) ∧
    S.parNode (q.getD i 0) = S0.parNode (q.getD i 0)
  y_kids : ∀ c, S.IsChild (q.getD i 0) c → ¬ InP S0 q (i + 1) ps c
  ps_node : ∀ x < S.capN, S.nActive.getD x 0 = 1 → ps.getD x 0 = 1 →
    LoopPsNode k S0 q (i + 1) i S ps psProp x

/-- The facts shared by `DwInv` and `DwMid`. -/
abbrev DwCommon (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) (q : List ℕ) (j : ℕ)
    (S : SBDState) (ps : List ℕ) : Prop :=
  LoopCommon G k S0 q j S ps G.IsWellLinked (dwBound k)

/-- The facts on a node `x` of `P_s` in Lemma 9.9. -/
abbrev PsNode (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) (q : List ℕ) (j m : ℕ)
    (S : SBDState) (ps : List ℕ) (x : ℕ) : Prop :=
  LoopPsNode k S0 q j m S ps (fun S x => G.IsSemiInternallyConnected (downSide G S x)) x

/-- **The invariant before the turn `j - 1`** of Lemma 9.9. -/
abbrev DwInv (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) (q : List ℕ) (j : ℕ) (S : SBDState)
    (ps : List ℕ) : Prop :=
  LoopInv G k S0 q j S ps G.IsWellLinked (dwBound k)
    (fun S x => G.IsSemiInternallyConnected (downSide G S x))

/-- **The invariant between the two cases of the turn `i`** of Lemma 9.9. -/
abbrev DwMid (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) (q : List ℕ) (i : ℕ) (S : SBDState)
    (ps : List ℕ) : Prop :=
  LoopMid G k S0 q i S ps G.IsWellLinked (dwBound k)
    (fun S x => G.IsSemiInternallyConnected (downSide G S x))

/-- **The output of Lemma 9.9 by node numbers**: the store is downwards well-linked, its torsos
have `(2^{O(k)}, k)`-unbreakable vertex sets, and its adhesions have size at most `2k`. -/
@[expose] def DwOut (G : HGraph ℕ ℕ) (k : ℕ) (S : SBDState) : Prop :=
  S.ValidAdh G ∧ (∀ hV : S.Valid G, hV.toSBD.adhSize ≤ 2 * k) ∧
    (∀ x < S.capN, S.nActive.getD x 0 = 1 → x ≠ S.root → G.IsWellLinked (downSide G S x)) ∧
    (∀ x < S.capN, S.nActive.getD x 0 = 1 → S.nIsLeaf.getD x 0 = 0 →
      G.IsUnbreakableSet (dwBound k) k (bagOf G S x))

/-! ## Facts on the order -/

section Order

variable {q : List ℕ}

lemma mem_take_succ {i x : ℕ} (hi : i < q.length) :
    x ∈ q.take (i + 1) ↔ x ∈ q.take i ∨ x = q.getD i 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]
  simp only [Option.toList_some, List.mem_append, List.mem_singleton]

lemma mem_take_mono {i j x : ℕ} (hij : i ≤ j) (hx : x ∈ q.take i) : x ∈ q.take j :=
  (List.take_prefix_take_left hij).subset hx

lemma getD_notMem_take (hnd : q.Nodup) {i : ℕ} (hi : i < q.length) : q.getD i 0 ∉ q.take i := by
  intro hm
  obtain ⟨m, hm', he⟩ := List.mem_iff_getElem.mp hm
  rw [List.length_take] at hm'
  rw [List.getElem_take, List.getD_eq_getElem _ _ hi] at he
  have := (List.Nodup.getElem_inj_iff hnd).mp he
  wr_omega

lemma getD_mem {i : ℕ} (hi : i < q.length) : q.getD i 0 ∈ q := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

lemma mem_take_iff {i x : ℕ} : x ∈ q.take i ↔ ∃ m < i, m < q.length ∧ q.getD m 0 = x := by
  constructor
  · intro hx
    obtain ⟨m, hm, he⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_take] at hm
    refine ⟨m, by wr_omega, by wr_omega, ?_⟩
    rw [List.getElem_take] at he
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact he
  · rintro ⟨m, hm, hmq, rfl⟩
    rw [List.getD_eq_getElem _ _ hmq]
    exact List.mem_iff_getElem.mpr ⟨m, by rw [List.length_take]; wr_omega, by rw [List.getElem_take]⟩

/-- In a top-down order, the parent of a node not reached yet comes before it. -/
lemma IsTopOrder.par_take {S : SBDState} (htop : S.IsTopOrder q) {i x : ℕ}
    (hx : x ∈ q.take i) (hxr : x ≠ S.root) : S.parNode x ∈ q.take i ∧
      ∃ m < i, m < q.length ∧ q.getD m 0 = x ∧ S.parNode x ∈ q.take m := by
  obtain ⟨m, hm, hmq, rfl⟩ := mem_take_iff.mp hx
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, htop.head] at hxr; exact absurd rfl hxr
    · exact h
  have hp := htop.par m hm0 hmq
  exact ⟨mem_take_mono (by wr_omega) hp, m, hm, hmq, rfl, hp⟩

/-- The parent of the node of turn `i`, other than the root, is not reached yet after the turn
`i`. -/
lemma IsTopOrder.par_getD {S : SBDState} (htop : S.IsTopOrder q) {i : ℕ} (hi : i < q.length)
    (hyr : q.getD i 0 ≠ S.root) : S.parNode (q.getD i 0) ∈ q.take i := by
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h, htop.head] at hyr; exact absurd rfl hyr
    · exact h
  exact htop.par i hi0 hi

/-- The parent of a node not reached yet before the turn `i` is not the node of turn `i`. -/
lemma IsTopOrder.par_ne {S : SBDState} (htop : S.IsTopOrder q) {i x : ℕ} (hi : i < q.length)
    (hx : x ∈ q.take i) (hxr : x ≠ S.root) : S.parNode x ≠ q.getD i 0 := by
  intro e
  have h := (htop.par_take hx hxr).1
  rw [e] at h
  exact getD_notMem_take htop.nodup hi h

/-- The nodes of a top-down order are nodes of `S`, numbered below `S.nodeNext`. -/
lemma IsTopOrder.lt_nodeNext {S : SBDState} (htop : S.IsTopOrder q) (hV : S.Valid G) {x : ℕ}
    (hx : x ∈ q) : x < S.capN ∧ S.nActive.getD x 0 = 1 ∧ x < S.nodeNext := by
  obtain ⟨h1, h2⟩ := (htop.mem_iff x).mp hx
  exact ⟨h1, h2, hV.active_lt x h1 h2⟩

end Order

lemma getD_replicate_zero (n x : ℕ) : (List.replicate n 0).getD x 0 = 0 := by
  by_cases h : x < n
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
  · rw [List.getD_eq_default _ _ (by simpa using h)]

lemma getD_set_one {ps : List ℕ} {y x : ℕ} (hy : y < ps.length) :
    (ps.set y 1).getD x 0 = if x = y then 1 else ps.getD x 0 := by
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, List.getD_eq_getElem _ _ (by simpa using hy), List.getElem_set_self]
  · rw [if_neg hxy]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hxy)]

/-! ## Generic transitions of the loop invariant -/

variable {k : ℕ} {S0 : SBDState} {q : List ℕ} {sideP : Finset ℕ → Prop} {unbrA : ℕ}
  {psProp : SBDState → ℕ → Prop}

lemma InP.mono {ps : List ℕ} {j j' x : ℕ} (hjj : j ≤ j') (h : InP S0 q j ps x) : InP S0 q j' ps x := by
  rcases h with ⟨h1, h2⟩ | h
  · exact Or.inl ⟨mem_take_mono hjj h1, h2⟩
  · exact Or.inr h

lemma InP_succ {i : ℕ} {ps : List ℕ} (hi : i < q.length) {x : ℕ} :
    InP S0 q (i + 1) ps x ↔ InP S0 q i ps x ∨ (x = q.getD i 0 ∧ S0.nIsLeaf.getD x 0 = 0) := by
  unfold InP
  rw [mem_take_succ hi]
  tauto

/-- The root is the node of turn `0`, so it is not reached before every turn. -/
lemma LoopPre.root_mem_take (hP : LoopPre G k S0 q) {j : ℕ} (hj : 0 < j) : S0.root ∈ q.take j := by
  rw [← hP.top.head]
  exact mem_take_iff.mpr ⟨0, hj, hP.top.pos, rfl⟩

lemma root_mem_take (hP : DwPre G k S0 q) {j : ℕ} (hj : 0 < j) : S0.root ∈ q.take j :=
  hP.toLoop.root_mem_take hj

/-- **Generic start of the loop.** -/
theorem LoopInv.init (hP : LoopPre G k S0 q)
    (hleaf : ∀ (x : S0.ActiveNode), x.1 ≠ S0.root → S0.nIsLeaf.getD x.1 0 ≠ 0 →
      sideP (downSide G S0 x.1))
    (hunbr : ∀ x < S0.capN, S0.nActive.getD x 0 = 1 → S0.nIsLeaf.getD x 0 = 0 →
      G.IsUnbreakableSet unbrA k (bagOf G S0 x)) :
    LoopInv G k S0 q q.length S0 (List.replicate S0.capN 0) sideP unbrA psProp := by
  have hps : ∀ x, (List.replicate S0.capN 0).getD x 0 ≠ 1 := fun x => by
    rw [getD_replicate_zero]; wr_omega
  refine ⟨⟨hP.va, hP.adh, rfl, rfl, le_rfl, by simp, fun x h => absurd h (hps x), ?_, hunbr⟩,
    ?_, fun x _ _ h => absurd h (hps x)⟩
  · intro x hx hxa hxr hnP
    have hxq : x ∈ q := (hP.top.mem_iff x).mpr ⟨hx, hxa⟩
    have hl : S0.nIsLeaf.getD x 0 ≠ 0 := fun h0 =>
      hnP (Or.inl ⟨by rw [List.take_length]; exact hxq, h0⟩)
    exact hleaf ⟨x, hx, hxa⟩ hxr hl
  · intro x hx
    exact ⟨((hP.top.mem_iff x).mp (by rw [List.take_length] at hx; exact hx)).2,
      rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

variable {i : ℕ} {S : SBDState} {ps : List ℕ}

/-- **Generic turn of a leaf**: nothing changes. -/
theorem LoopInv.leaf (hP : LoopPre G k S0 q)
    (hI : LoopInv G k S0 q (i + 1) S ps sideP unbrA psProp)
    (hi : i < q.length) (hl : S0.nIsLeaf.getD (q.getD i 0) 0 ≠ 0) :
    LoopInv G k S0 q i S ps sideP unbrA psProp := by
  have hsame : ∀ x, InP S0 q (i + 1) ps x → InP S0 q i ps x := by
    intro x hx
    rcases (InP_succ hi).mp hx with h | ⟨rfl, h⟩
    · exact h
    · exact absurd h hl
  refine ⟨⟨hI.va, hI.adh, hI.root, hI.capN, hI.nodeNext, hI.ps_len, fun x hx => ?_,
    fun x hx hxa hxr hn => hI.side x hx hxa hxr (fun h => hn (hsame x h)), hI.unbr⟩,
    fun x hx => hI.unr x (mem_take_mono (by wr_omega) hx), ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hI.ps_mem x hx
    exact ⟨h1, fun h => h2 (mem_take_mono (by wr_omega) h), h3⟩
  · intro x hx hxa hps
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hI.ps_node x hx hxa hps
    refine ⟨p1, p2, p3, p4, ?_, fun c hc h => p6 c hc (InP.mono (by wr_omega) h)⟩
    rcases (mem_take_succ hi).mp p5 with h | h
    · exact h
    · exfalso
      have hV := hI.va.1
      have hroot : S.nIsLeaf.getD S.root 0 = 0 := by
        rw [hI.root, (hI.unr _ (hP.root_mem_take (by wr_omega))).2.1]; exact hP.root_int
      obtain ⟨p, hp, hpl⟩ := hV.parNode_internal hroot ⟨x, hx, hxa⟩ p2
      have hy := (hI.unr _ (mem_take_iff.mpr ⟨i, by wr_omega, hi, rfl⟩)).2.1
      rw [hp, h, hy] at hpl
      exact hl hpl

/-- **Generic Case 2**: contract into `y = q[i]` its children in `P_s`. -/
theorem LoopInv.case2 (hP : LoopPre G k S0 q)
    (hI : LoopInv G k S0 q (i + 1) S ps sideP unbrA psProp)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0) {S1 : SBDState}
    (hc : ContractChain G S (q.getD i 0) (S.psKids (q.getD i 0) ps) S1)
    (hunbr_y : q.getD i 0 < S.capN → S.nActive.getD (q.getD i 0) 0 = 1 →
      S.nIsLeaf.getD (q.getD i 0) 0 = 0 →
      G.IsUnbreakableSet unbrA k (bagOf G S (q.getD i 0) ∪
        ((S.psKids (q.getD i 0) ps).map S.kidOf).toFinset.biUnion (bagOf G S)))
    (hps_keep : ∀ x < S.capN, S.nActive.getD x 0 = 1 → x ≠ q.getD i 0 → ps.getD x 0 = 1 →
      psProp S x → bagOf G S1 x = bagOf G S x → downSide G S1 x = downSide G S x → psProp S1 x) :
    LoopMid G k S0 q i S1 ps sideP unbrA psProp := by
  wr_set y := q.getD i 0 with hy_def
  have hyq : y ∈ q.take (i + 1) := (mem_take_succ hi).mpr (Or.inr rfl)
  have hU := hI.unr y hyq
  have hyS0 := hP.top.lt_nodeNext hP.va.1 (getD_mem hi)
  have hy : y < S.capN := by rw [hI.capN]; exact hyS0.1
  have hya : S.nActive.getD y 0 = 1 := hU.1
  have hyl : S.nIsLeaf.getD y 0 = 0 := hU.2.1.trans hint
  have hV := hI.va.1
  have hok := psKids_ok hV hy hya ps (fun c hc hpsc => (hI.ps_node c hc.1 hc.2.1 hpsc).1)
  have co := hc.facts hI.va hy hya hyl hok
  wr_set K := (S.psKids y ps).map S.kidOf with hK_def
  have hK : ∀ c, c ∈ K ↔ S.IsChild y c ∧ ps.getD c 0 = 1 := mem_psKids_iff hV hy hya ps
  have hKnot : ∀ c ∈ K, c ∉ q.take (i + 1) := fun c hc => (hI.ps_mem c ((hK c).mp hc).2).2.1
  have hyK : y ∉ K := fun h => hKnot y h hyq
  have hcap : S1.capN = S.capN := co.capN_eq
  have hroot1 : S1.root = S.root := co.root_eq
  have hback : ∀ x < S1.capN, S1.nActive.getD x 0 = 1 →
      x < S.capN ∧ S.nActive.getD x 0 = 1 ∧ x ∉ K := fun x hx hxa =>
    ⟨by rw [← hcap]; exact hx, (co.act_back x hxa).1, (co.act_back x hxa).2⟩
  have hunrK : ∀ x ∈ q.take i, x ∉ K ∧ x ≠ y := fun x hx =>
    ⟨fun h => hKnot x h (mem_take_mono (by wr_omega) hx),
      fun e => getD_notMem_take hP.top.nodup hi (by rw [← hy_def, ← e]; exact hx)⟩
  have hchildNotP : ∀ c, S.IsChild y c → c ∉ K → ¬ InP S0 q (i + 1) ps c := by
    rintro c ⟨hcc, hca, hcr, hpc⟩ hcK hin
    have hps : ps.getD c 0 ≠ 1 := fun h => hcK ((hK c).mpr ⟨⟨hcc, hca, hcr, hpc⟩, h⟩)
    rcases hin with ⟨h1, -⟩ | h
    · have hcy : c ≠ y := by
        intro e
        obtain ⟨p, hp, hadj, -⟩ := hV.parNode_spec ⟨c, hcc, hca⟩ hcr
        apply hadj.ne
        exact Subtype.ext (e.trans (hp.trans hpc).symm)
      have hci : c ∈ q.take i := by
        rcases (mem_take_succ hi).mp h1 with h | h
        · exact h
        · exact absurd h hcy
      have hcr0 : c ≠ S0.root := by rw [← hI.root]; exact hcr
      have := (hI.unr c (mem_take_mono (by wr_omega) hci)).2.2.2.2.2.2 hcr0
      rw [this.2] at hpc
      exact hP.top.par_ne hi hci hcr0 hpc
    · exact hps h
  refine ⟨⟨co.validAdh, fun hV1 => (co.adhSize_le hV hV1).trans (hI.adh hV),
    hroot1.trans hI.root, hcap.trans hI.capN, by rw [co.nodeNext_eq]; exact hI.nodeNext,
    hI.ps_len, hI.ps_mem, ?_, ?_⟩, ?_, co.y_act, co.y_leaf, ?_, ?_, ?_⟩
  · intro x hx hxa hxr hn
    obtain ⟨hxS, hxaS, hxK⟩ := hback x hx hxa
    have hxr' : x ≠ S.root := by rw [← hroot1]; exact hxr
    rw [(co.keep_side x hxS hxaS hxK hxr').1]
    exact hI.side x hxS hxaS hxr' hn
  · intro x hx hxa hxl
    obtain ⟨hxS, hxaS, hxK⟩ := hback x hx hxa
    have hxlS : S.nIsLeaf.getD x 0 = 0 := by rw [← (co.keep x hxaS hxK).2]; exact hxl
    by_cases hxy : x = y
    · rw [hxy, co.bag_y]; exact hunbr_y hy hya hyl
    · rw [(co.keep_other x hxS hxaS hxK hxy).1]
      exact hI.unbr x hxS hxaS hxlS
  · intro x hx
    obtain ⟨hxK, hxy⟩ := hunrK x hx
    have hU' := hI.unr x (mem_take_mono (by wr_omega) hx)
    have hxS : x < S.capN := by
      rw [hI.capN]; exact (hP.top.lt_nodeNext hP.va.1 (List.mem_of_mem_take hx)).1
    obtain ⟨k1, k2⟩ := co.keep x hU'.1 hxK
    obtain ⟨b1, b2, b3, b4⟩ := co.keep_other x hxS hU'.1 hxK hxy
    refine ⟨k1, k2.trans hU'.2.1, b1.trans hU'.2.2.1, b2.trans hU'.2.2.2.1,
      b3.trans hU'.2.2.2.2.1, b4.trans hU'.2.2.2.2.2.1, fun hxr0 => ?_⟩
    have hxr : x ≠ S.root := by rw [hI.root]; exact hxr0
    obtain ⟨d1, d2⟩ := co.keep_side x hxS hU'.1 hxK hxr
    obtain ⟨u1, u2⟩ := hU'.2.2.2.2.2.2 hxr0
    refine ⟨d1.trans u1, ?_⟩
    have hpK : S.parNode x ∉ K := by
      rw [u2]
      exact fun h => hKnot _ h (mem_take_mono (by wr_omega) (hP.top.par_take hx hxr0).1)
    rw [d2, if_neg hpK, u2]
  · intro hyr0
    have hyr : y ≠ S.root := by rw [hI.root]; exact hyr0
    obtain ⟨d1, d2⟩ := co.keep_side y hy hya hyK hyr
    obtain ⟨u1, u2⟩ := hU.2.2.2.2.2.2 hyr0
    refine ⟨d1.trans u1, ?_⟩
    have hpK : S.parNode y ∉ K := by
      rw [u2]
      exact fun h => hKnot _ h (mem_take_mono (by wr_omega) (hP.top.par_getD hi hyr0))
    rw [d2, if_neg hpK, u2]
  · rintro c ⟨hcc, hca, hcr, hpc⟩
    obtain ⟨hcS, hcaS, hcK⟩ := hback c hcc hca
    have hcr' : c ≠ S.root := by rw [← hroot1]; exact hcr
    have hpar := (co.keep_side c hcS hcaS hcK hcr').2
    by_cases hm : S.parNode c ∈ K
    · obtain ⟨hch, hps⟩ := (hK _).mp hm
      exact (hI.ps_node _ hch.1 hch.2.1 hps).2.2.2.2.2 c ⟨hcS, hcaS, hcr', rfl⟩
    · rw [if_neg hm] at hpar
      exact hchildNotP c ⟨hcS, hcaS, hcr', hpar.symm.trans hpc⟩ hcK
  · intro x hx hxa hps
    obtain ⟨hxS, hxaS, hxK⟩ := hback x hx hxa
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hI.ps_node x hxS hxaS hps
    have hxy : x ≠ y := fun e => (hI.ps_mem x hps).2.1 (e ▸ hyq)
    obtain ⟨d1, d2⟩ := co.keep_side x hxS hxaS hxK p2
    have hpK : S.parNode x ∉ K := fun h => hKnot _ h p5
    rw [if_neg hpK] at d2
    obtain ⟨b1, -, b3, -⟩ := co.keep_other x hxS hxaS hxK hxy
    refine ⟨(co.keep x hxaS hxK).2.trans p1, by rw [hroot1]; exact p2,
      by rw [b3]; exact p3, hps_keep x hxS hxaS hxy hps p4 b1 d1, ?_, ?_⟩
    · rw [d2]
      rcases (mem_take_succ hi).mp p5 with h | h
      · exact h
      · exfalso
        exact hxK ((hK x).mpr ⟨⟨hxS, hxaS, p2, h⟩, hps⟩)
    · rintro c ⟨hcc, hca, hcr, hpc⟩
      obtain ⟨hcS, hcaS, hcK⟩ := hback c hcc hca
      have hcr' : c ≠ S.root := by rw [← hroot1]; exact hcr
      have hpar := (co.keep_side c hcS hcaS hcK hcr').2
      by_cases hm : S.parNode c ∈ K
      · rw [if_pos hm] at hpar
        exact absurd (hpar.symm.trans hpc) (Ne.symm hxy)
      · rw [if_neg hm] at hpar
        exact p6 c ⟨hcS, hcaS, hcr', hpar.symm.trans hpc⟩

/-- **Generic side transfer from the arena to `G`.** -/
theorem LoopMid.side_biUnion {arenaP : Finset ℕ → Prop}
    (hM : LoopMid G k S0 q i S ps sideP unbrA psProp) (hyr : q.getD i 0 ≠ S0.root)
    {C : Finset ℕ} (hCA : C ⊆ (S.childArena (q.getD i 0)).toFinset) (hC : arenaP C)
    (hbi : ∀ (yN : S.ActiveNode), 2 ≤ S.activeTree.degree yN → C ⊆ S.torsoEdgeSet yN.1 →
      arenaP C → (∀ e ∈ C, sideP (sideOf G S (S.nbrOf e) yN.1)) →
      sideP (C.biUnion fun e => sideOf G S (S.nbrOf e) yN.1)) :
    sideP (C.biUnion fun e => downSide G S (S.nbrOf e)) := by
  wr_set y := q.getD i 0 with hy_def
  have hV := hM.va.1
  have hyr' : y ≠ S.root := by rw [hM.root]; exact hyr
  have hyc : y < S.capN := by
    by_contra h
    have := hM.y_act
    rw [List.getD_eq_default _ _ (by rw [hV.len_nActive]; wr_omega)] at this
    wr_omega
  let yN : S.ActiveNode := ⟨y, hyc, hM.y_act⟩
  have ht : 2 ≤ S.activeTree.degree yN := hV.two_le_degree' yN hM.y_leaf
  obtain ⟨hp0, -, -, -, hcA, -, -, -⟩ := hV.childArena_facts yN hyr' ht
  have hCT : C ⊆ S.torsoEdgeSet y := by
    intro e he; have := hCA he; rw [hcA] at this; exact (Finset.mem_sdiff.mp this).1
  have hkid : ∀ e ∈ C, S.IsChild y (S.nbrOf e) := fun e he =>
    hV.nbrOf_child yN ht (List.mem_toFinset.mp (hCA he))
  have hside : ∀ e ∈ C, downSide G S (S.nbrOf e) = sideOf G S (S.nbrOf e) y := fun e he => by
    rw [downSide_def, (hkid e he).2.2.2]
  have key := hbi yN ht hCT hC fun e he => by
    obtain ⟨h1, h2, h3, -⟩ := hkid e he
    rw [← hside e he]
    exact hM.side _ h1 h2 h3 (hM.y_kids _ (hkid e he))
  rwa [Finset.biUnion_congr rfl hside]

/-- **Generic Case 3 with one part.** -/
theorem LoopMid.one {arenaP : Finset ℕ → Prop}
    (hM : LoopMid G k S0 q i S ps sideP unbrA psProp) (hi : i < q.length)
    (hyr : q.getD i 0 ≠ S0.root) {D : List (List ℕ)}
    (hperm : D.flatten.Perm (S.childArena (q.getD i 0)))
    (hD : ∀ C ∈ D, arenaP C.toFinset) (hlen : D.length ≤ 1)
    (hbi : ∀ (yN : S.ActiveNode) (C : Finset ℕ), 2 ≤ S.activeTree.degree yN →
      C ⊆ S.torsoEdgeSet yN.1 → arenaP C → (∀ e ∈ C, sideP (sideOf G S (S.nbrOf e) yN.1)) →
      sideP (C.biUnion fun e => sideOf G S (S.nbrOf e) yN.1)) :
    LoopInv G k S0 q i S ps sideP unbrA psProp := by
  wr_set y := q.getD i 0 with hy_def
  have hV := hM.va.1
  have hyr' : y ≠ S.root := by rw [hM.root]; exact hyr
  have hyc : y < S.capN := by
    by_contra h
    have := hM.y_act
    rw [List.getD_eq_default _ _ (by rw [hV.len_nActive]; wr_omega)] at this
    wr_omega
  let yN : S.ActiveNode := ⟨y, hyc, hM.y_act⟩
  have ht : 2 ≤ S.activeTree.degree yN := hV.two_le_degree' yN hM.y_leaf
  have hyside : sideP (downSide G S y) := by
    rw [downSide_eq_biUnion hV yN hyr' ht]
    have hA : arenaP (S.childArena y).toFinset := by
      rcases D with _ | ⟨C0, _ | ⟨C1, D⟩⟩
      · exfalso
        obtain ⟨hp0, -, -, -, -, -, -, hl⟩ := hV.childArena_facts yN hyr' ht
        have h1 := (hV.node_dll y hyc hM.y_act).2.1
        have h2 := sbd_node_deg_eq hV yN
        have h3 : (S.childArena y).length = 0 := by
          have := hperm.length_eq; simpa using this.symm
        change S.nDeg.getD y 0 = S.activeTree.degree yN at h2
        change (S.childArena y).length + 1 = (S.nodeHalfEdges y).length at hl
        wr_omega
      · have := hD C0 (List.mem_singleton_self _)
        rwa [List.toFinset_eq_of_perm _ _ (by simpa using hperm)] at this
      · simp at hlen
    have key := hM.side_biUnion hyr Finset.Subset.rfl hA (fun yN ht hCT hC hkids =>
      hbi yN _ ht hCT hC hkids)
    have hside : ∀ e ∈ (S.childArena y).toFinset,
        downSide G S (S.nbrOf e) = sideOf G S (S.nbrOf e) y := fun e he => by
      rw [downSide_def, (hV.nbrOf_child yN ht (List.mem_toFinset.mp he)).2.2.2]
    rwa [Finset.biUnion_congr rfl hside] at key
  refine ⟨⟨hM.va, hM.adh, hM.root, hM.capN, hM.nodeNext, hM.ps_len, fun x hx => ?_, ?_,
    hM.unbr⟩, hM.unr, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hM.ps_mem x hx
    exact ⟨h1, fun h => h2 (mem_take_mono (by wr_omega) h), h3⟩
  · intro x hx hxa hxr hn
    by_cases hxy : x = y
    · rw [hxy]; exact hyside
    · refine hM.side x hx hxa hxr fun h => hn ?_
      rcases (InP_succ hi).mp h with h | ⟨h, -⟩
      · exact h
      · exact absurd h hxy
  · intro x hx hxa hps
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hM.ps_node x hx hxa hps
    exact ⟨p1, p2, p3, p4, p5, fun c hc h => p6 c hc (InP.mono (by wr_omega) h)⟩

/-- The count of the hyperedges of the torso of `t` after the splits: each part of size at
least two becomes one hyperedge, and each other part has one hyperedge. -/
lemma sum_len_filter (D : List (List ℕ)) (hne : ∀ C ∈ D, C ≠ []) :
    (D.map List.length).sum + (D.filter fun C => 2 ≤ C.length).length =
      ((D.filter fun C => 2 ≤ C.length).map List.length).sum + D.length := by
  induction D with
  | nil => simp
  | cons C D ih =>
    have ih' := ih fun C' hC' => hne C' (List.mem_cons_of_mem _ hC')
    have hC : C ≠ [] := hne C (List.mem_cons_self ..)
    have hC1 : 1 ≤ C.length := List.length_pos_of_ne_nil hC
    by_cases h2 : 2 ≤ C.length
    · simp only [List.filter_cons, h2, decide_true, ↓reduceIte, List.map_cons, List.sum_cons,
        List.length_cons]
      wr_omega
    · have h2' : decide (2 ≤ C.length) = false := by simpa using h2
      simp only [List.filter_cons, h2', Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons, List.length_cons]
      wr_omega

/-- **Generic Case 3 with two or more parts.** -/
theorem LoopMid.split {arenaP : Finset ℕ → Prop} (hP : LoopPre G k S0 q)
    (hM : LoopMid G k S0 q i S ps sideP unbrA psProp) (hi : i < q.length)
    (hyr : q.getD i 0 ≠ S0.root) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0)
    {D : List (List ℕ)} (hperm : D.flatten.Perm (S.childArena (q.getD i 0)))
    (hne : ∀ C ∈ D, C ≠ []) (hD : ∀ C ∈ D, arenaP C.toFinset)
    (hDk : D.length ≤ 2 ^ (2 * k)) {S2 : SBDState}
    (hch : SplitChain G S (q.getD i 0) (D.filter fun C => 2 ≤ C.length) S2)
    (hadh2 : ∀ hV2 : S2.Valid G, hV2.toSBD.adhSize ≤ 2 * k)
    (hbi : ∀ (yN : S.ActiveNode) (C : Finset ℕ), 2 ≤ S.activeTree.degree yN →
      C ⊆ S.torsoEdgeSet yN.1 → arenaP C → (∀ e ∈ C, sideP (sideOf G S (S.nbrOf e) yN.1)) →
      sideP (C.biUnion fun e => sideOf G S (S.nbrOf e) yN.1))
    (hy_ps : downSide G S2 (q.getD i 0) = downSide G S (q.getD i 0) → psProp S2 (q.getD i 0))
    (hps_keep : ∀ x < S.capN, S.nActive.getD x 0 = 1 → x ≠ q.getD i 0 → ps.getD x 0 = 1 →
      psProp S x → bagOf G S2 x = bagOf G S x → downSide G S2 x = downSide G S x → psProp S2 x) :
    LoopInv G k S0 q i S2 (ps.set (q.getD i 0) 1) sideP unbrA psProp := by
  wr_set y := q.getD i 0 with hy_def
  wr_set Cs := D.filter fun C => 2 ≤ C.length with hCs_def
  have hV := hM.va.1
  have hyr' : y ≠ S.root := by rw [hM.root]; exact hyr
  have hyS0 := hP.top.lt_nodeNext hP.va.1 (getD_mem hi)
  have hyc : y < S.capN := by rw [hM.capN]; exact hyS0.1
  let yN : S.ActiveNode := ⟨y, hyc, hM.y_act⟩
  have ht : 2 ≤ S.activeTree.degree yN := hV.two_le_degree' yN hM.y_leaf
  obtain ⟨hp0, -, -, hndA, -, -, -, hlA⟩ := hV.childArena_facts yN hyr' ht
  have hsub : ∀ C ∈ Cs, ∀ e ∈ C, e ∈ S.childArena y := fun C hC e he =>
    hperm.subset (List.mem_flatten.mpr ⟨C, (List.mem_filter.mp hC).1, he⟩)
  have hnd : Cs.flatten.Nodup :=
    (List.filter_sublist).flatten.nodup (hperm.nodup_iff.mpr hndA)
  have so := hch.facts hM.va hsub hnd
  have hyps : y < ps.length := by rw [hM.ps_len]; exact hyS0.1
  have hps' : ∀ x, (ps.set y 1).getD x 0 = if x = y then 1 else ps.getD x 0 :=
    fun x => getD_set_one hyps
  have hyN : y < S.nodeNext := hV.active_lt y hyc hM.y_act
  have hcap2 : S2.capN = S.capN := so.capN_eq
  have hroot2 : S2.root = S.root := so.root_eq
  have hnewQ : ∀ i', S.nodeNext + i' ∉ q := by
    intro i' hm
    have := (hP.top.lt_nodeNext hP.va.1 hm).2.2
    have := hM.nodeNext
    wr_omega
  have hnewP : ∀ i', ¬ InP S0 q i (ps.set y 1) (S.nodeNext + i') := by
    intro i' h
    rcases h with ⟨h1, -⟩ | h
    · exact hnewQ i' (List.mem_of_mem_take h1)
    · rw [hps', if_neg (by wr_omega)] at h
      exact hnewQ i' (hM.ps_mem _ h).1
  have hcases : ∀ x < S2.capN, S2.nActive.getD x 0 = 1 →
      (x < S.capN ∧ S.nActive.getD x 0 = 1) ∨ ∃ i' < Cs.length, x = S.nodeNext + i' := by
    intro x hx hxa
    rcases so.act_back x hxa with h | h
    · exact Or.inl ⟨by rw [← hcap2]; exact hx, h⟩
    · exact Or.inr h
  have hP_old : ∀ x, x ≠ y → InP S0 q i (ps.set y 1) x → InP S0 q (i + 1) ps x := by
    intro x hxy h
    rcases h with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨mem_take_mono (by wr_omega) h1, h2⟩
    · rw [hps', if_neg hxy] at h; exact Or.inr h
  have hdeg : S2.nDeg.getD y 0 ≤ 2 ^ (2 * k) + 1 := by
    have h1 := so.nDeg_t
    have h2 : (D.map List.length).sum + Cs.length = (Cs.map List.length).sum + D.length :=
      sum_len_filter D hne
    have h3 : (S.nodeHalfEdges y).length = S.nDeg.getD y 0 := (hV.node_dll y hyc hM.y_act).2.1
    have h4 : D.flatten.length = (D.map List.length).sum := List.length_flatten
    have h5 := hperm.length_eq
    change (S.childArena y).length + 1 = (S.nodeHalfEdges y).length at hlA
    wr_omega
  refine ⟨⟨so.validAdh, hadh2, hroot2.trans hM.root, hcap2.trans hM.capN,
    by rw [so.nodeNext_eq]; have := hM.nodeNext; wr_omega, by rw [List.length_set]; exact hM.ps_len,
    ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [hps'] at hx
    by_cases hxy : x = y
    · rw [hxy]
      exact ⟨getD_mem hi, getD_notMem_take hP.top.nodup hi, hint⟩
    · rw [if_neg hxy] at hx
      obtain ⟨h1, h2, h3⟩ := hM.ps_mem x hx
      exact ⟨h1, fun h => h2 (mem_take_mono (by wr_omega) h), h3⟩
  · intro x hx hxa hxr hn
    rcases hcases x hx hxa with ⟨hxS, hxaS⟩ | ⟨i', hi', rfl⟩
    · have hxy : x ≠ y := by intro e; apply hn; right; rw [hps', if_pos e]
      have hxr' : x ≠ S.root := by rw [← hroot2]; exact hxr
      rw [(so.keep_side x hxS hxaS hxr').1]
      exact hM.side x hxS hxaS hxr' fun h => hn (by
        rcases (InP_succ hi).mp h with h | ⟨h, -⟩
        · rcases h with ⟨h1, h2⟩ | h
          · exact Or.inl ⟨h1, h2⟩
          · right; rw [hps', if_neg hxy]; exact h
        · exact absurd h hxy)
    · obtain ⟨-, -, hd⟩ := so.new_side i' hi'
      rw [hd]
      have hCi : Cs.getD i' [] ∈ Cs := by
        rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi'
      exact hM.side_biUnion hyr (fun e he => List.mem_toFinset.mpr
        (hsub _ hCi e (List.mem_toFinset.mp he))) (hD _ (List.mem_filter.mp hCi).1)
        (fun yN ht hCT hC hkids => hbi yN _ ht hCT hC hkids)
  · intro x hx hxa hxl
    rcases hcases x hx hxa with ⟨hxS, hxaS⟩ | ⟨i', hi', rfl⟩
    · have hxlS : S.nIsLeaf.getD x 0 = 0 := by rw [← (so.keep x hxaS).2]; exact hxl
      by_cases hxy : x = y
      · rw [hxy]
        exact (hM.unbr y hyc hM.y_act hM.y_leaf).mono le_rfl le_rfl so.bag_t
      · rw [(so.keep_other x hxS hxaS hxy).1]
        exact hM.unbr x hxS hxaS hxlS
    · exact (hM.unbr y hyc hM.y_act hM.y_leaf).mono le_rfl le_rfl (so.new_bag i' hi')
  · intro x hx
    have hU := hM.unr x hx
    have hxS : x < S.capN := by
      rw [hM.capN]; exact (hP.top.lt_nodeNext hP.va.1 (List.mem_of_mem_take hx)).1
    have hxy : x ≠ y := fun e => getD_notMem_take hP.top.nodup hi (by rw [← hy_def, ← e]; exact hx)
    obtain ⟨k1, k2⟩ := so.keep x hU.1
    obtain ⟨b1, b2, b3, b4⟩ := so.keep_other x hxS hU.1 hxy
    refine ⟨k1, k2.trans hU.2.1, b1.trans hU.2.2.1, b2.trans hU.2.2.2.1, b3.trans hU.2.2.2.2.1,
      b4.trans hU.2.2.2.2.2.1, fun hxr0 => ?_⟩
    have hxr : x ≠ S.root := by rw [hM.root]; exact hxr0
    obtain ⟨d1, d2⟩ := so.keep_side x hxS hU.1 hxr
    obtain ⟨u1, u2⟩ := hU.2.2.2.2.2.2 hxr0
    refine ⟨d1.trans u1, ?_⟩
    have hpy : S.parNode x ≠ y := by rw [u2]; exact hP.top.par_ne hi hx hxr0
    rw [d2 hpy, u2]
  · intro x hx hxa hps
    have hxold : x < S.capN ∧ S.nActive.getD x 0 = 1 := by
      rcases hcases x hx hxa with h | ⟨i', -, rfl⟩
      · exact h
      · exact absurd hps (fun h => hnewP i' (Or.inr h))
    obtain ⟨hxS, hxaS⟩ := hxold
    have hxN : x < S.nodeNext := hV.active_lt x hxS hxaS
    have hold_kid : ∀ c, S2.IsChild x c → S.nActive.getD c 0 = 1 → S.IsChild x c := by
      rintro c ⟨hcc, hca, hcr, hpc⟩ hcaS
      have hcS : c < S.capN := by rw [← hcap2]; exact hcc
      have hcr' : c ≠ S.root := by rw [← hroot2]; exact hcr
      rcases so.par_new_or c hcS hcaS hcr' with h | h
      · wr_omega
      · exact ⟨hcS, hcaS, hcr', h.symm.trans hpc⟩
    by_cases hxy : x = y
    · rw [hxy]; rw [hxy] at hold_kid
      have hpyy : S.parNode y ≠ y := by
        obtain ⟨p, hp, hadj, -⟩ := hV.parNode_spec yN hyr'
        intro e; apply hadj.ne; exact Subtype.ext (hp.trans e).symm
      obtain ⟨-, s2⟩ := hM.y_side hyr
      obtain ⟨d1, d2⟩ := so.keep_side y hyc hM.y_act hyr'
      refine ⟨(so.keep y hM.y_act).2.trans hM.y_leaf, by rw [hroot2]; exact hyr', hdeg,
        hy_ps d1, by rw [d2 hpyy, s2]; exact hP.top.par_getD hi hyr, ?_⟩
      intro c hc
      rcases hcases c hc.1 hc.2.1 with ⟨-, hcaS⟩ | ⟨i', -, rfl⟩
      · have hcS := hold_kid c hc hcaS
        have := hM.y_kids c hcS
        intro hin
        have hcy : c ≠ y := by
          intro e
          obtain ⟨p, hp, hadj, -⟩ := hV.parNode_spec ⟨c, hcS.1, hcS.2.1⟩ hcS.2.2.1
          apply hadj.ne; exact Subtype.ext (e.trans (hp.trans hcS.2.2.2).symm)
        exact this (hP_old c hcy hin)
      · exact hnewP i'
    · rw [hps', if_neg hxy] at hps
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hM.ps_node x hxS hxaS hps
      obtain ⟨d1, d2⟩ := so.keep_side x hxS hxaS p2
      obtain ⟨b1, -, b3, -⟩ := so.keep_other x hxS hxaS hxy
      have hpy : S.parNode x ≠ y := fun e => getD_notMem_take hP.top.nodup hi
        (by rw [← hy_def, ← e]; exact p5)
      refine ⟨(so.keep x hxaS).2.trans p1, by rw [hroot2]; exact p2, by rw [b3]; exact p3,
        hps_keep x hxS hxaS hxy hps p4 b1 d1, by rw [d2 hpy]; exact p5, ?_⟩
      intro c hc
      rcases hcases c hc.1 hc.2.1 with ⟨-, hcaS⟩ | ⟨i', -, rfl⟩
      · have hcS := hold_kid c hc hcaS
        have := p6 c hcS
        intro hin
        have hcy : c ≠ y := by
          intro e
          have h1 : S.parNode y = x := by rw [← e]; exact hcS.2.2.2
          have h2 := (hM.y_side hyr).2
          rw [h1] at h2
          have h3 := hP.top.par_getD hi hyr
          rw [← h2] at h3
          exact (hM.ps_mem x hps).2.1 (mem_take_mono (by wr_omega) h3)
        exact this (hP_old c hcy hin)
      · exact hnewP i'

/-- **Generic end of the loop**: after Case 2 at the root `q[0]`, every non-root node satisfies
`sideP`. -/
theorem LoopMid.atRoot_side (hP : LoopPre G k S0 q)
    (hM : LoopMid G k S0 q 0 S ps sideP unbrA psProp) :
    ∀ x < S.capN, S.nActive.getD x 0 = 1 → x ≠ S.root → sideP (downSide G S x) := by
  intro x hx hxa hxr
  refine hM.side x hx hxa hxr ?_
  rintro (⟨h1, -⟩ | h)
  · rw [List.take_one] at h1
    have h0 : q.head? = some S0.root := by
      rw [List.head?_eq_getElem?, ← hP.top.head, List.getD_eq_getElem _ _ hP.top.pos,
        List.getElem?_eq_getElem hP.top.pos]
    rw [h0, Option.toList_some, List.mem_singleton] at h1
    exact hxr (h1.trans hM.root.symm)
  · have := (hM.ps_node x hx hxa h).2.2.2.2.1
    simp at this

/-! ## Lemma 9.9 specializations (`DwInv` / `DwMid`) -/

/-- **The start.** Before the first turn, every node is not reached yet, and the nodes outside
`P` are the leaves, whose sides are single hyperedges. -/
theorem DwInv.init (hP : DwPre G k S0 q) :
    DwInv G k S0 q q.length S0 (List.replicate S0.capN 0) :=
  LoopInv.init hP.toLoop (fun x hxr hl => downSide_leaf_wl hP.va.1 x hxr hl)
    (fun x hx hxa hxl => (hP.unbr x hx hxa hxl).mono (two_mul_le_dwBound k) le_rfl Finset.Subset.rfl)

/-- **The turn of a leaf**: nothing changes. -/
theorem DwInv.leaf (hP : DwPre G k S0 q) (hI : DwInv G k S0 q (i + 1) S ps)
    (hi : i < q.length) (hl : S0.nIsLeaf.getD (q.getD i 0) 0 ≠ 0) : DwInv G k S0 q i S ps :=
  LoopInv.leaf hP.toLoop hI hi hl

/-- **Case 2 of Lemma 9.9.** -/
theorem DwInv.case2 (hP : DwPre G k S0 q) (hI : DwInv G k S0 q (i + 1) S ps)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0) {S1 : SBDState}
    (hc : ContractChain G S (q.getD i 0) (S.psKids (q.getD i 0) ps) S1) :
    DwMid G k S0 q i S1 ps :=
  LoopInv.case2 hP.toLoop hI hi hint hc (fun hy hya hyl => by
    wr_set y := q.getD i 0
    have hV := hI.va.1
    have hU := hI.unr y ((mem_take_succ hi).mpr (Or.inr rfl))
    have hyS0 := hP.top.lt_nodeNext hP.va.1 (getD_mem hi)
    have hK := mem_psKids_iff hV hy hya ps
    have hK' : ∀ c ∈ (S.psKids y ps).map S.kidOf, S.IsChild y c ∧ S.nIsLeaf.getD c 0 = 0 ∧
        G.IsSemiInternallyConnected (downSide G S c) ∧
        (bagOf G S c).card ≤ 2 * k * (2 ^ (2 * k) + 1) := by
      intro c hcK
      obtain ⟨hch, hps⟩ := (hK c).mp hcK
      obtain ⟨p1, -, p3, p4, -⟩ := hI.ps_node c hch.1 hch.2.1 hps
      refine ⟨hch, p1, p4, ?_⟩
      calc (bagOf G S c).card ≤ S.nDeg.getD c 0 * (2 * k) :=
            bagOf_card_le hV ⟨c, hch.1, hch.2.1⟩ (hI.adh hV)
        _ ≤ (2 ^ (2 * k) + 1) * (2 * k) := Nat.mul_le_mul_right _ p3
        _ = 2 * k * (2 ^ (2 * k) + 1) := Nat.mul_comm _ _
    have hh : 1 ≤ 2 * k * (2 ^ (2 * k) + 1) := by
      have := hP.k_pos; have : 1 ≤ 2 ^ (2 * k) + 1 := Nat.le_add_left 1 _; wr_nlinarith
    exact merged_unbreakable hV ⟨y, hy, hya⟩ hyl hP.k_pos hh _ hK'
      (hU.2.2.2.1 ▸ hP.mult y hyS0.1 hyS0.2.1 hint)
      (hU.2.2.1 ▸ hP.unbr y hyS0.1 hyS0.2.1 hint) (hI.adh hV))
    (fun _ _ _ _ _ hp _ hd => hd ▸ hp)

/-- The side of `y` is well-linked when `C` is well-linked in the arena. -/
theorem DwMid.side_wl (hM : DwMid G k S0 q i S ps) (hyr : q.getD i 0 ≠ S0.root)
    {C : Finset ℕ} (hCA : C ⊆ (S.childArena (q.getD i 0)).toFinset)
    (hwlC : S.hg.toHGraph.IsWellLinked C) :
    G.IsWellLinked (C.biUnion fun e => downSide G S (S.nbrOf e)) :=
  LoopMid.side_biUnion hM hyr hCA hwlC (fun yN ht hCT hC hkids =>
    wl_biUnion_sides hM.va yN ht hCT hC hkids)

/-- **Case 3 with one part** of Lemma 9.9. -/
theorem DwMid.one (hM : DwMid G k S0 q i S ps) (hi : i < q.length)
    (hyr : q.getD i 0 ≠ S0.root) {D : List (List ℕ)}
    (hperm : D.flatten.Perm (S.childArena (q.getD i 0)))
    (hwl : ∀ C ∈ D, S.hg.toHGraph.IsWellLinked C.toFinset) (hlen : D.length ≤ 1) :
    DwInv G k S0 q i S ps :=
  LoopMid.one hM hi hyr hperm hwl hlen (fun yN _ ht hCT hC hkids =>
    wl_biUnion_sides hM.va yN ht hCT hC hkids)

/-- **Case 3 with two or more parts** of Lemma 9.9. -/
theorem DwMid.split (hP : DwPre G k S0 q) (hM : DwMid G k S0 q i S ps) (hi : i < q.length)
    (hyr : q.getD i 0 ≠ S0.root) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0)
    {D : List (List ℕ)} (hperm : D.flatten.Perm (S.childArena (q.getD i 0)))
    (hne : ∀ C ∈ D, C ≠ []) (hwl : ∀ C ∈ D, S.hg.toHGraph.IsWellLinked C.toFinset)
    (hDk : D.length ≤ 2 ^ (2 * k)) {S2 : SBDState}
    (hch : SplitChain G S (q.getD i 0) (D.filter fun C => 2 ≤ C.length) S2)
    (hadh2 : ∀ hV2 : S2.Valid G, hV2.toSBD.adhSize ≤ 2 * k) :
    DwInv G k S0 q i S2 (ps.set (q.getD i 0) 1) :=
  LoopMid.split hP.toLoop hM hi hyr hint hperm hne hwl hDk hch hadh2
    (fun yN _ ht hCT hC hkids => wl_biUnion_sides hM.va yN ht hCT hC hkids)
    (fun hd => by
      have hyS0 := hP.top.lt_nodeNext hP.va.1 (getD_mem hi)
      rw [hd, (hM.y_side hyr).1]; exact hP.sic _ hyS0.1 hyS0.2.1 hyr)
    (fun _ _ _ _ _ hp _ hd => hd ▸ hp)

/-- **The end of the loop** of Lemma 9.9. -/
theorem DwMid.atRoot (hP : DwPre G k S0 q) (hM : DwMid G k S0 q 0 S ps) : DwOut G k S :=
  ⟨hM.va, hM.adh, hM.atRoot_side hP.toLoop, hM.unbr⟩

end SBDState

end MinorDecomp

module

public import MinorDecomp.Wram.Module
public import MinorDecomp.Torso.Torso
public import WordRAM.Std.Array
public import WordRAM.Module
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-time torso edge builder and edge-membership filter (`TorsoBuildAlgo`)

This file provides two reusable, 100% block-preserving Word-RAM subroutines used by **Lemma 7.1**
(`Lemma71Algo`) and **Lemma 5.1** (`SplitMain`):

1. **`buildTorsoEdges`**: given a valid simple graph `J`, a mark array `markP` for `P ⊆ V(J)` such
   that every component of `J - P` has at most `degBound` neighbours in `P`, and a list `X ⊆ P`,
   computes a duplicate-free simple graph `F_graph` representing `addClique (J.torso P) X.toFinset`
   in `O((degBound + 1) * (J.n + J.m + 1) + X.length ^ 2)` deterministic time and
   `torsoBuildSpace J.n J.m degBound X.length` scratch words.
2. **`markQueryEdgesInF`**: given a simple graph `F_graph` and a valid query graph `G_q` on the
   same vertex set `{0, …, n - 1}`, fills a `0/1` array `inF` of length `G_q.m` with
   `inF[e] ≠ 0 ↔ F_graph.adj.Adj (G_q.edges[e].1) (G_q.edges[e].2)` in
   `O(n + F_graph.m + G_q.m + 1)` deterministic time using a single `O(n)` timestamp array.
3. **`torsoBuildMod`**: linkable `Module String` bundling both routines (depends on `wramGraphMod`
   and `arrayMod`), with `torsoBuildMod_noRand`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## Helpers -/

private lemma tb_getD_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i]'hi := List.getD_eq_getElem l 0 hi

private lemma tb_block_add_eq {a b k m : ℕ} (h : b = a + k) :
    Assn.block a k * Assn.block b m = Assn.block a (k + m) := by
  subst h; exact (Assn.block_add a k m).symm

private lemma tb_block_split (a k m : ℕ) :
    Assn.block a (k + m) = Assn.block a k * Assn.block (a + k) m :=
  Assn.block_add a k m

private lemma tb_list_of_block (a n : ℕ) :
    Assn.block a n ≤ ⨆ buf : List ℕ, ⌜buf.length = n⌝ * Assn.list a buf :=
  Assn.block_le_iff.mpr fun l hl => by
    refine Assn.le_iSup_of l ?_
    rw [Assn.pure_of_holds hl, one_mul]

private lemma tb_incAssn_le_block (o : ℕ) {G : Graph} (hG : G.IsValid) :
    Wram.incAssn o (o + G.n + 1) (o + G.n + 1 + (G.m + G.m)) G ≤
      Assn.block o (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
  rw [Wram.incAssn_eq]
  have h1 : Assn.adj o (o + G.n + 1) G.n (Wram.incNbrList G) ≤
      Assn.block o (G.n + 1 + (G.m + G.m)) := by
    rw [Assn.adj]
    have ha := Assn.list_le_block (a := o) (length_offsets G.n (Wram.incNbrList G))
    have hb : Assn.list (o + G.n + 1) (targets G.n (Wram.incNbrList G)) ≤
        Assn.block (o + (G.n + 1)) (G.m + G.m) := by
      rw [show o + (G.n + 1) = o + G.n + 1 by wr_omega]
      exact Assn.list_le_block (by rw [length_targets, Wram.start_incNbrList_eq hG])
    exact le_trans (Assn.mul_le_mul_of_le ha hb)
      (le_of_eq (Assn.block_add o (G.n + 1) (G.m + G.m)).symm)
  have h2 : Assn.list (o + G.n + 1 + (G.m + G.m)) (targets G.n (Wram.incEidList G)) ≤
      Assn.block (o + (G.n + 1 + (G.m + G.m))) (G.m + G.m) := by
    rw [show o + (G.n + 1 + (G.m + G.m)) = o + G.n + 1 + (G.m + G.m) by wr_omega]
    exact Assn.list_le_block (Wram.length_targets_incEidList hG)
  exact le_trans (Assn.mul_le_mul_of_le h1 h2)
    (le_of_eq (Assn.block_add o (G.n + 1 + (G.m + G.m)) (G.m + G.m)).symm)

private lemma tb_graph_encode_len (G : Graph) : G.encode.length = 2 + 2 * G.m := by
  unfold Graph.encode encPairs; simp [Graph.m, List.length_flatMap]; wr_omega

private lemma tb_list_set_append_right {α : Type*} (l₁ l₂ : List α) (i : ℕ) (x : α)
    (h : l₁.length ≤ i) :
    (l₁ ++ l₂).set i x = l₁ ++ l₂.set (i - l₁.length) x := by
  induction l₁ generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp at h
    | succ k =>
      simp only [List.length_cons] at h
      simp only [List.cons_append, List.set_cons_succ, List.length_cons, Nat.succ_sub_succ_eq_sub]
      exact congrArg (a :: ·) (ih k (by wr_omega))

private lemma tb_edgeCells_set_pair {es : List (ℕ × ℕ)} {buf : List ℕ} {d u v : ℕ}
    (hd : d < es.length) (hbuf : d + d + 1 < buf.length) (he : es[d]'hd = (u, v)) :
    ((edgeCells (es.take d) ++ buf.drop (d + d)).set (d + d) u).set (d + d + 1) v =
      edgeCells (es.take (d + 1)) ++ buf.drop (d + 1 + (d + 1)) := by
  have htake_len : (edgeCells (es.take d)).length = d + d := by
    rw [length_edgeCells, List.length_take_of_le (by wr_omega)]
  have hdrop : buf.drop (d + d) =
      buf[d + d]'(by wr_omega) :: buf[d + d + 1]'hbuf :: buf.drop (d + 1 + (d + 1)) := by
    rw [List.drop_eq_getElem_cons (by wr_omega), List.drop_eq_getElem_cons hbuf]
    have h2 : d + d + 1 + 1 = d + 1 + (d + 1) := by wr_omega
    rw [h2]
  have htake_succ : edgeCells (es.take (d + 1)) = edgeCells (es.take d) ++ [u, v] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hd, Option.toList_some, he]
    simp [edgeCells]
  rw [hdrop, htake_succ]
  have h1 : (edgeCells (es.take d) ++ buf[d + d]'(by wr_omega) :: buf[d + d + 1]'hbuf ::
      buf.drop (d + 1 + (d + 1))).set (d + d) u =
      edgeCells (es.take d) ++ u :: buf[d + d + 1]'hbuf :: buf.drop (d + 1 + (d + 1)) := by
    rw [tb_list_set_append_right _ _ _ _ (by wr_omega), htake_len, Nat.sub_self]; rfl
  have h2 : (edgeCells (es.take d) ++ u :: buf[d + d + 1]'hbuf :: buf.drop (d + 1 + (d + 1))).set
      (d + d + 1) v =
      edgeCells (es.take d) ++ u :: v :: buf.drop (d + 1 + (d + 1)) := by
    rw [tb_list_set_append_right _ _ _ _ (by wr_omega), htake_len,
      show d + d + 1 - (d + d) = 1 by wr_omega]; rfl
  rw [h1, h2, List.append_assoc]; rfl

private lemma tb_edgeCells_append_one {pref : List (ℕ × ℕ)} {buf : List ℕ} {u v : ℕ}
    (hbuf : pref.length + pref.length + 1 < buf.length) :
    ((edgeCells pref ++ buf.drop (pref.length + pref.length)).set (pref.length + pref.length) u).set
      (pref.length + pref.length + 1) v =
      edgeCells (pref ++ [(u, v)]) ++ buf.drop ((pref.length + 1) + (pref.length + 1)) := by
  have hplen : (edgeCells pref).length = pref.length + pref.length := length_edgeCells pref
  have hdrop : buf.drop (pref.length + pref.length) =
      buf[pref.length + pref.length]'(by wr_omega) ::
      buf[pref.length + pref.length + 1]'hbuf ::
      buf.drop ((pref.length + 1) + (pref.length + 1)) := by
    rw [List.drop_eq_getElem_cons (by wr_omega), List.drop_eq_getElem_cons hbuf]
    have h2 : pref.length + pref.length + 1 + 1 = (pref.length + 1) + (pref.length + 1) := by wr_omega
    rw [h2]
  have happ : edgeCells (pref ++ [(u, v)]) = edgeCells pref ++ [u, v] := by
    simp [edgeCells]
  rw [hdrop, happ]
  have h1 : (edgeCells pref ++ buf[pref.length + pref.length]'(by wr_omega) ::
      buf[pref.length + pref.length + 1]'hbuf ::
      buf.drop ((pref.length + 1) + (pref.length + 1))).set (pref.length + pref.length) u =
      edgeCells pref ++ u :: buf[pref.length + pref.length + 1]'hbuf ::
      buf.drop ((pref.length + 1) + (pref.length + 1)) := by
    rw [tb_list_set_append_right _ _ _ _ (by wr_omega), hplen, Nat.sub_self]; rfl
  have h2 : (edgeCells pref ++ u :: buf[pref.length + pref.length + 1]'hbuf ::
      buf.drop ((pref.length + 1) + (pref.length + 1))).set (pref.length + pref.length + 1) v =
      edgeCells pref ++ u :: v :: buf.drop ((pref.length + 1) + (pref.length + 1)) := by
    rw [tb_list_set_append_right _ _ _ _ (by wr_omega), hplen,
      show pref.length + pref.length + 1 - (pref.length + pref.length) = 1 by wr_omega]; rfl
  rw [h1, h2, List.append_assoc]; rfl

/-! ## Pure definitions for candidate torso edges -/

/-- All ordered pairs `(arr.getD a 0, arr.getD (a + 1 + d) 0)` for `a + 1 + d < hi`. -/
def rangePairsFrom (arr : List ℕ) (a hi : ℕ) : List (ℕ × ℕ) :=
  (List.range (hi - (a + 1))).map fun d => (arr.getD a 0, arr.getD (a + 1 + d) 0)

/-- All ordered pairs `(arr.getD a 0, arr.getD b 0)` with `lo ≤ a < b < hi`. -/
def rangePairs (arr : List ℕ) (lo hi : ℕ) : List (ℕ × ℕ) :=
  (List.range (hi - lo)).flatMap fun d => rangePairsFrom arr (lo + d) hi

private lemma rangePairsFrom_length (arr : List ℕ) (a hi : ℕ) :
    (rangePairsFrom arr a hi).length = hi - (a + 1) := by
  simp [rangePairsFrom]

private lemma rangePairs_length_le (arr : List ℕ) (lo hi : ℕ) :
    (rangePairs arr lo hi).length ≤ (hi - lo) * (hi - lo) := by
  unfold rangePairs
  rw [List.length_flatMap]
  have hsum : ∀ n B, (∀ x ∈ List.range n, (rangePairsFrom arr (lo + x) hi).length ≤ B) →
      ((List.range n).map fun d => (rangePairsFrom arr (lo + d) hi).length).sum ≤ n * B := by
    intro n B hB
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have h1 := ih fun x hx => hB x (List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp hx)))
      have h2 := hB k (List.mem_range.mpr (Nat.lt_succ_self k))
      rw [Nat.succ_mul]; wr_omega
  exact hsum (hi - lo) (hi - lo) fun x _ => by rw [rangePairsFrom_length]; wr_omega

private lemma mem_rangePairs_iff {arr : List ℕ} {lo hi : ℕ} (hlo : lo ≤ hi) {e : ℕ × ℕ} :
    e ∈ rangePairs arr lo hi ↔
      ∃ a b, lo ≤ a ∧ a < b ∧ b < hi ∧ e = (arr.getD a 0, arr.getD b 0) := by
  simp only [rangePairs, rangePairsFrom, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    exact ⟨lo + d₁, lo + d₁ + 1 + d₂, by wr_omega, by wr_omega, by wr_omega, rfl⟩
  · rintro ⟨a, b, ha, hab, hb, rfl⟩
    refine ⟨a - lo, by wr_omega, b - (a + 1), by wr_omega, ?_⟩
    have h1 : lo + (a - lo) = a := by wr_omega
    have h2 : a + 1 + (b - (a + 1)) = b := by wr_omega
    rw [h1, h2]

/-- Induced edges of `J` with both endpoints marked in `markP` and distinct. -/
def inducedEdgesOf (J : Graph) (markP : List ℕ) : List (ℕ × ℕ) :=
  J.edges.filter fun e => decide (markP.getD e.1 0 ≠ 0 ∧ markP.getD e.2 0 ≠ 0 ∧ e.1 ≠ e.2)

private lemma inducedEdgesOf_length_le (J : Graph) (markP : List ℕ) :
    (inducedEdgesOf J markP).length ≤ J.m :=
  List.length_filter_le ..

/-- Candidate clique edges across all `c` components of `compOff`. -/
def compCliqueEdges (N : ℕ → List ℕ) (c : ℕ) : List (ℕ × ℕ) :=
  (List.range c).flatMap fun k => rangePairs (targets c N) (start N k) (start N (k + 1))

private lemma targets_getD_eq {c k j : ℕ} {N : ℕ → List ℕ}
    (hk : k < c) (hj : j < (N k).length) :
    (targets c N).getD (start N k + j) 0 = (N k).getD j 0 :=
  WordRAM.Std.targets_getD (n := c) (G := N) hk hj

private lemma compCliqueEdges_length_le {N : ℕ → List ℕ} {c degBound : ℕ}
    (hdeg : ∀ k < c, (N k).length ≤ degBound) :
    (compCliqueEdges N c).length ≤ degBound * start N c := by
  unfold compCliqueEdges
  have haux : ∀ m ≤ c,
      ((List.range m).flatMap fun k => rangePairs (targets c N) (start N k) (start N (k + 1))).length ≤
        degBound * start N m := by
    intro m hm
    induction m with
    | zero => simp [start]
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        start_succ, Nat.mul_add]
      have h1 := ih (by wr_omega)
      have h2 := rangePairs_length_le (targets c N) (start N k) (start N (k + 1))
      have hdiff : start N (k + 1) - start N k = (N k).length := by rw [start_succ]; wr_omega
      rw [hdiff] at h2
      have hd := hdeg k (by wr_omega)
      have h3 : (N k).length * (N k).length ≤ degBound * (N k).length := Nat.mul_le_mul_right _ hd
      have h4 : (rangePairs (targets c N) (start N k) (start N (k + 1))).length ≤
          degBound * (N k).length := h2.trans h3
      rw [start_succ] at h4
      exact Nat.add_le_add h1 h4
  exact haux c le_rfl

/-- Combined candidate graph for `addClique (J.torso P) X.toFinset`. -/
def torsoCandGraph (J : Graph) (markP : List ℕ) (N : ℕ → List ℕ) (c : ℕ) (X : List ℕ) : Graph :=
  ⟨J.n, inducedEdgesOf J markP ++ compCliqueEdges N c ++ rangePairs X 0 X.length⟩

private lemma torsoCandGraph_isValid {J : Graph} {P : Finset ℕ}
    {markP : List ℕ} {L : List ℕ} {N : ℕ → List ℕ} {c : ℕ} {X : List ℕ}
    (hJ : J.IsValid) (hPsub : P ⊆ Finset.range J.n)
    (hO : IsCompOff J (markSet markP) c L N) (hXsub : ∀ x ∈ X, x ∈ P) :
    (torsoCandGraph J markP N c X).IsValid := by
  intro e he
  simp only [torsoCandGraph, List.mem_append] at he
  rcases he with (he | he) | he
  · exact hJ e (List.mem_of_mem_filter he)
  · simp only [compCliqueEdges, List.mem_flatMap, List.mem_range] at he
    rcases he with ⟨k, hk, hpair⟩
    have hst : start N k ≤ start N (k + 1) := by rw [start_succ]; wr_omega
    rcases (mem_rangePairs_iff hst).mp hpair with ⟨a, b, ha, hab, hb, rfl⟩
    have ha' : a - start N k < (N k).length := by rw [start_succ] at hb; wr_omega
    have hb' : b - start N k < (N k).length := by rw [start_succ] at hb; wr_omega
    have hga : (targets c N).getD a 0 = (N k).getD (a - start N k) 0 := by
      have := targets_getD_eq hk ha'; rwa [Nat.add_sub_cancel' ha] at this
    have hgb : (targets c N).getD b 0 = (N k).getD (b - start N k) 0 := by
      have := targets_getD_eq hk hb'; rwa [Nat.add_sub_cancel' (by wr_omega)] at this
    rw [hga, hgb, tb_getD_lt ha', tb_getD_lt hb']
    exact ⟨((hO.2.2.2.2.2.2.2 k hk).2 _).mp (List.getElem_mem ha') |>.1,
           ((hO.2.2.2.2.2.2.2 k hk).2 _).mp (List.getElem_mem hb') |>.1⟩
  · rcases (mem_rangePairs_iff (Nat.zero_le _)).mp he with ⟨a, b, _, hab, hb, rfl⟩
    rw [tb_getD_lt (by wr_omega), tb_getD_lt hb]
    exact ⟨Finset.mem_range.mp (hPsub (hXsub _ (List.getElem_mem (by wr_omega)))),
           Finset.mem_range.mp (hPsub (hXsub _ (List.getElem_mem hb)))⟩

/-- Pure degree bound: if every component off `P` has `≤ degBound` neighbours in `P`, then every
neighbour list `N k` returned by `compOff` has length `≤ degBound`. -/
private lemma compOff_nbr_length_le {J : Graph} {P : Finset ℕ} {markP L : List ℕ}
    {N : ℕ → List ℕ} {c degBound : ℕ}
    (hPsub : P ⊆ Finset.range J.n) (hMlen : markP.length = J.n)
    (hMiff : ∀ u < J.n, markP.getD u 0 ≠ 0 ↔ u ∈ P)
    (hdeg : ∀ (w : ℕ) (hw : w < J.n ∧ w ∉ P), (J.compOffNbr P w hw).card ≤ degBound)
    (hO : IsCompOff J (markSet markP) c L N) :
    ∀ k < c, (N k).length ≤ degBound := by
  intro k hk
  have hms_eq : ∀ u, u ∈ markSet markP ↔ u ∈ P := fun u => by
    simp only [markSet, Set.mem_ofPred_eq, hMlen]
    exact ⟨fun ⟨hu, hne⟩ => (hMiff u hu).mp hne,
      fun huP => ⟨Finset.mem_range.mp (hPsub huP), (hMiff u (Finset.mem_range.mp (hPsub huP))).mpr huP⟩⟩
  obtain ⟨w, hwlt, hwms, hLw⟩ := hO.2.2.2.2.2.1 k hk
  have hwP : w < J.n ∧ w ∉ P := ⟨hwlt, fun h => hwms ((hms_eq w).mpr h)⟩
  rw [← List.toFinset_card_of_nodup (hO.2.2.2.2.2.2.2 k hk).1]
  refine (Finset.card_le_card ?_).trans (hdeg w hwP)
  intro x hx
  obtain ⟨_, hxms, u, hult, hums, hLu, hadj⟩ := ((hO.2.2.2.2.2.2.2 k hk).2 x).mp (List.mem_toFinset.mp hx)
  have huP : u < J.n ∧ u ∉ P := ⟨hult, fun h => hums ((hms_eq u).mpr h)⟩
  have hreach := (hO.2.2.2.2.1 w hwlt hwms u hult hums).mp (hLw.trans hLu.symm)
  have hreachP : (J.adj.induce {z : ℕ | z < J.n ∧ z ∉ P}).Reachable ⟨w, hwP⟩ ⟨u, huP⟩ := by
    have hwalk : ∀ {a b : {z : ℕ // z < J.n ∧ z ∉ markSet markP}},
        (J.adj.induce {z : ℕ | z < J.n ∧ z ∉ markSet markP}).Walk a b →
        (J.adj.induce {z : ℕ | z < J.n ∧ z ∉ P}).Reachable
          ⟨a.1, a.2.1, fun h => a.2.2 ((hms_eq a.1).mpr h)⟩
          ⟨b.1, b.2.1, fun h => b.2.2 ((hms_eq b.1).mpr h)⟩ := by
      intro a b q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        have hstep : (J.adj.induce {z : ℕ | z < J.n ∧ z ∉ P}).Adj
            ⟨a.1, a.2.1, fun h => a.2.2 ((hms_eq a.1).mpr h)⟩
            ⟨b.1, b.2.1, fun h => b.2.2 ((hms_eq b.1).mpr h)⟩ := hab
        exact hstep.reachable.trans ih
    rcases hreach with ⟨q⟩
    exact hwalk q
  exact Graph.mem_compOffNbr_iff.mpr ⟨(hms_eq x).mp hxms, u,
    Graph.mem_compOff_iff.mpr ⟨huP, hreachP⟩, hadj⟩

/-- Pure correctness theorem: when `markP` marks `P ⊆ range J.n`, `(L, N)` satisfies
`IsCompOff J (markSet markP) c L N`, `X ⊆ P`, and `F_graph` is a simple shadow of
`torsoCandGraph J markP N c X`, `F_graph` represents `addClique (J.torso P) X.toFinset` exactly. -/
theorem torsoCandGraph_shadow_correct {J F_graph : Graph} {P : Finset ℕ}
    {markP : List ℕ} {L : List ℕ} {N : ℕ → List ℕ} {c : ℕ} {X : List ℕ} {origE : List ℕ}
    (hJ : J.IsValid)
    (hPsub : P ⊆ Finset.range J.n)
    (hMlen : markP.length = J.n)
    (hMiff : ∀ u < J.n, markP.getD u 0 ≠ 0 ↔ u ∈ P)
    (hO : IsCompOff J (markSet markP) c L N)
    (_hXsub : ∀ x ∈ X, x ∈ P)
    (hsh : IsSimpleShadow (torsoCandGraph J markP N c X) F_graph origE) :
    F_graph.IsSimple ∧
    F_graph.n = J.n ∧
    (F_graph.edges.map fun e => s(e.1, e.2)).Nodup ∧
    (∀ e ∈ F_graph.edges, e.1 ≠ e.2) ∧
    (∀ u v, (addClique (J.torso P) X.toFinset).Adj u v ↔ ∃ e ∈ F_graph.edges, Joins e u v) := by
  wr_set Gc := torsoCandGraph J markP N c X
  have hms_eq : ∀ u, u ∈ markSet markP ↔ u ∈ P := fun u => by
    simp only [markSet, Set.mem_ofPred_eq, hMlen]
    constructor
    · rintro ⟨hu, hne⟩; exact (hMiff u hu).mp hne
    · intro huP
      have hu : u < J.n := Finset.mem_range.mp (hPsub huP)
      exact ⟨hu, (hMiff u hu).mpr huP⟩
  have hadj_Gc : ∀ u v, (addClique (J.torso P) X.toFinset).Adj u v ↔ Gc.adj.Adj u v := by
    intro u v
    constructor
    · intro huv
      rcases huv with ⟨hne, htorso | ⟨huX, hvX⟩⟩
      · rw [Graph.torso_adj_iff] at htorso
        rcases htorso with ⟨_, huP, hvP, hJuv | ⟨w, hwP, huN, hvN⟩⟩
        · obtain ⟨e, heJ, hdir⟩ := hJuv.2
          have hu : u < J.n := Finset.mem_range.mp (hPsub huP)
          have hv : v < J.n := Finset.mem_range.mp (hPsub hvP)
          have he_in : e ∈ inducedEdgesOf J markP := by
            simp only [inducedEdgesOf, List.mem_filter, decide_eq_true_eq]
            rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨heJ, (hMiff _ hu).mpr huP, (hMiff _ hv).mpr hvP, hne⟩
            · exact ⟨heJ, (hMiff _ hv).mpr hvP, (hMiff _ hu).mpr huP, hne.symm⟩
          exact ⟨hne, e, List.mem_append_left _ (List.mem_append_left _ he_in), hdir⟩
        · have hw_notms : w ∉ markSet markP := fun h => hwP.2 ((hms_eq w).mp h)
          wr_set k := L.getD w 0
          have hk : k < c := hO.2.2.2.1 w hwP.1 hw_notms
          have hmemN : ∀ z, z ∈ J.compOffNbr P w hwP → z ∈ N k := by
            intro z hz
            obtain ⟨hzP, w', hw'C, hww'⟩ := Graph.mem_compOffNbr_iff.mp hz
            obtain ⟨hw'P, hreach⟩ := Graph.mem_compOff_iff.mp hw'C
            have hw'_notms : w' ∉ markSet markP := fun h => hw'P.2 ((hms_eq w').mp h)
            have hreach' : (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ markSet markP}).Reachable
                ⟨w, hwP.1, hw_notms⟩ ⟨w', hw'P.1, hw'_notms⟩ := by
              have hwalk : ∀ {a b : {x : ℕ // x < J.n ∧ x ∉ P}},
                  (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ P}).Walk a b →
                  (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ markSet markP}).Reachable
                    ⟨a.1, a.2.1, fun h => a.2.2 ((hms_eq a.1).mp h)⟩
                    ⟨b.1, b.2.1, fun h => b.2.2 ((hms_eq b.1).mp h)⟩ := by
                intro a b q
                induction q with
                | nil => exact SimpleGraph.Reachable.refl _
                | @cons a b c hab _ ih =>
                  have hstep : (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ markSet markP}).Adj
                      ⟨a.1, a.2.1, fun h => a.2.2 ((hms_eq a.1).mp h)⟩
                      ⟨b.1, b.2.1, fun h => b.2.2 ((hms_eq b.1).mp h)⟩ := hab
                  exact hstep.reachable.trans ih
              rcases hreach with ⟨q⟩
              exact hwalk q
            have hLw' : L.getD w' 0 = k :=
              ((hO.2.2.2.2.1 w hwP.1 hw_notms w' hw'P.1 hw'_notms).mpr hreach').symm
            exact ((hO.2.2.2.2.2.2.2 k hk).2 z).mpr
              ⟨Finset.mem_range.mp (hPsub hzP), (hms_eq z).mpr hzP, w', hw'P.1, hw'_notms, hLw', hww'⟩
          rcases List.mem_iff_getElem.mp (hmemN u huN) with ⟨ia, hia, hua⟩
          rcases List.mem_iff_getElem.mp (hmemN v hvN) with ⟨ib, hib, hvb⟩
          have hiab : ia ≠ ib := by intro h; subst h; exact hne (hua.symm.trans hvb)
          have hst : start N k ≤ start N (k + 1) := by rw [start_succ]; wr_omega
          rcases lt_or_gt_of_ne hiab with hlt | hgt
          · have hpair : (u, v) ∈ rangePairs (targets c N) (start N k) (start N (k + 1)) := by
              rw [mem_rangePairs_iff hst]
              refine ⟨start N k + ia, start N k + ib, by wr_omega, by wr_omega, by rw [start_succ]; wr_omega, ?_⟩
              rw [targets_getD_eq hk hia, targets_getD_eq hk hib, tb_getD_lt hia, tb_getD_lt hib, hua, hvb]
            exact ⟨hne, (u, v), List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, hpair⟩)), Or.inl ⟨rfl, rfl⟩⟩
          · have hpair : (v, u) ∈ rangePairs (targets c N) (start N k) (start N (k + 1)) := by
              rw [mem_rangePairs_iff hst]
              refine ⟨start N k + ib, start N k + ia, by wr_omega, by wr_omega, by rw [start_succ]; wr_omega, ?_⟩
              rw [targets_getD_eq hk hib, targets_getD_eq hk hia, tb_getD_lt hib, tb_getD_lt hia, hvb, hua]
            exact ⟨hne, (v, u), List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, hpair⟩)), Or.inr ⟨rfl, rfl⟩⟩
      · rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp huX) with ⟨ia, hia, hua⟩
        rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hvX) with ⟨ib, hib, hvb⟩
        have hiab : ia ≠ ib := by intro h; subst h; exact hne (hua.symm.trans hvb)
        rcases lt_or_gt_of_ne hiab with hlt | hgt
        · have hpair : (u, v) ∈ rangePairs X 0 X.length := by
            rw [mem_rangePairs_iff (Nat.zero_le _)]
            exact ⟨ia, ib, Nat.zero_le _, hlt, hib, by rw [tb_getD_lt hia, tb_getD_lt hib, hua, hvb]⟩
          exact ⟨hne, (u, v), List.mem_append_right _ hpair, Or.inl ⟨rfl, rfl⟩⟩
        · have hpair : (v, u) ∈ rangePairs X 0 X.length := by
            rw [mem_rangePairs_iff (Nat.zero_le _)]
            exact ⟨ib, ia, Nat.zero_le _, hgt, hia, by rw [tb_getD_lt hib, tb_getD_lt hia, hvb, hua]⟩
          exact ⟨hne, (v, u), List.mem_append_right _ hpair, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨hne, e, he, hdir⟩
      simp only [Gc, torsoCandGraph, List.mem_append] at he
      rcases he with (he | he) | he
      · simp only [inducedEdgesOf, List.mem_filter, decide_eq_true_eq] at he
        have heV := hJ e he.1
        rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hne, Or.inl (Graph.torso_adj_iff.mpr ⟨hne, (hMiff _ heV.1).mp he.2.1,
            (hMiff _ heV.2).mp he.2.2.1, Or.inl ⟨hne, e, he.1, Or.inl ⟨rfl, rfl⟩⟩⟩)⟩
        · exact ⟨hne, Or.inl (Graph.torso_adj_iff.mpr ⟨hne, (hMiff _ heV.2).mp he.2.2.1,
            (hMiff _ heV.1).mp he.2.1, Or.inl ⟨hne, e, he.1, Or.inr ⟨rfl, rfl⟩⟩⟩)⟩
      · simp only [compCliqueEdges, List.mem_flatMap, List.mem_range] at he
        rcases he with ⟨k, hk, hpair⟩
        have hst : start N k ≤ start N (k + 1) := by rw [start_succ]; wr_omega
        rcases (mem_rangePairs_iff hst).mp hpair with ⟨a, b, ha, hab, hb, rfl⟩
        have ha' : a - start N k < (N k).length := by rw [start_succ] at hb; wr_omega
        have hb' : b - start N k < (N k).length := by rw [start_succ] at hb; wr_omega
        have hga : (targets c N).getD a 0 = (N k)[a - start N k]'ha' := by
          have := targets_getD_eq hk ha'; rwa [Nat.add_sub_cancel' ha, tb_getD_lt ha'] at this
        have hgb : (targets c N).getD b 0 = (N k)[b - start N k]'hb' := by
          have := targets_getD_eq hk hb'; rwa [Nat.add_sub_cancel' (by wr_omega), tb_getD_lt hb'] at this
        have huN : u ∈ N k := by
          rcases hdir with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · rw [hga]; exact List.getElem_mem ha'
          · rw [hgb]; exact List.getElem_mem hb'
        have hvN : v ∈ N k := by
          rcases hdir with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · rw [hgb]; exact List.getElem_mem hb'
          · rw [hga]; exact List.getElem_mem ha'
        obtain ⟨_, hu_ms, w1, hw1lt, hw1ms, hLw1, hadj1⟩ := ((hO.2.2.2.2.2.2.2 k hk).2 u).mp huN
        obtain ⟨_, hv_ms, w2, hw2lt, hw2ms, hLw2, hadj2⟩ := ((hO.2.2.2.2.2.2.2 k hk).2 v).mp hvN
        have hw1P : w1 < J.n ∧ w1 ∉ P := ⟨hw1lt, fun h => hw1ms ((hms_eq w1).mpr h)⟩
        have hw2P : w2 < J.n ∧ w2 ∉ P := ⟨hw2lt, fun h => hw2ms ((hms_eq w2).mpr h)⟩
        have hreach12 := (hO.2.2.2.2.1 w1 hw1lt hw1ms w2 hw2lt hw2ms).mp (hLw1.trans hLw2.symm)
        have hreachP : (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ P}).Reachable ⟨w1, hw1P⟩ ⟨w2, hw2P⟩ := by
          have hwalk : ∀ {a b : {x : ℕ // x < J.n ∧ x ∉ markSet markP}},
              (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ markSet markP}).Walk a b →
              (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ P}).Reachable
                ⟨a.1, a.2.1, fun h => a.2.2 ((hms_eq a.1).mpr h)⟩
                ⟨b.1, b.2.1, fun h => b.2.2 ((hms_eq b.1).mpr h)⟩ := by
            intro a b q
            induction q with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons a b c hab _ ih =>
              have hstep : (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ P}).Adj
                  ⟨a.1, a.2.1, fun h => a.2.2 ((hms_eq a.1).mpr h)⟩
                  ⟨b.1, b.2.1, fun h => b.2.2 ((hms_eq b.1).mpr h)⟩ := hab
              exact hstep.reachable.trans ih
          rcases hreach12 with ⟨q⟩
          exact hwalk q
        have hw2C : w2 ∈ J.compOff P w1 hw1P := Graph.mem_compOff_iff.mpr ⟨hw2P, hreachP⟩
        refine ⟨hne, Or.inl (Graph.torso_adj_iff.mpr ⟨hne, (hms_eq u).mp hu_ms, (hms_eq v).mp hv_ms,
          Or.inr ⟨w1, hw1P,
            Graph.mem_compOffNbr_iff.mpr ⟨(hms_eq u).mp hu_ms, w1, J.self_mem_compOff hw1P, hadj1⟩,
            Graph.mem_compOffNbr_iff.mpr ⟨(hms_eq v).mp hv_ms, w2, hw2C, hadj2⟩⟩⟩)⟩
      · rcases (mem_rangePairs_iff (Nat.zero_le _)).mp he with ⟨a, b, _, hab, hb, rfl⟩
        have huX : u ∈ X.toFinset := by
          rcases hdir with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · rw [tb_getD_lt (by wr_omega)]; exact List.mem_toFinset.mpr (List.getElem_mem (by wr_omega))
          · rw [tb_getD_lt hb]; exact List.mem_toFinset.mpr (List.getElem_mem hb)
        have hvX : v ∈ X.toFinset := by
          rcases hdir with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · rw [tb_getD_lt hb]; exact List.mem_toFinset.mpr (List.getElem_mem hb)
          · rw [tb_getD_lt (by wr_omega)]; exact List.mem_toFinset.mpr (List.getElem_mem (by wr_omega))
        exact ⟨hne, Or.inr ⟨huX, hvX⟩⟩
  have hF_n : F_graph.n = J.n := hsh.1
  have hF_simple : F_graph.IsSimple := hsh.2.1
  have hF_adj : ∀ u v, F_graph.adj.Adj u v ↔ Gc.adj.Adj u v := fun u v => by rw [hsh.2.2.1]
  refine ⟨hF_simple, hF_n, hF_simple.2.2, hF_simple.2.1, fun u v => ?_⟩
  rw [hadj_Gc u v, ← hF_adj u v]
  constructor
  · rintro ⟨_, e, he, hdir⟩; exact ⟨e, he, hdir⟩
  · rintro ⟨e, he, hdir⟩
    have hne : e.1 ≠ e.2 := hF_simple.2.1 e he
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hne, e, he, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hne.symm, e, he, Or.inr ⟨rfl, rfl⟩⟩

/-! ## Part 1: Clique-pair, induced-edge, and component-clique emitters -/

/-- Emit all pairs `(arr[a], arr[a + 1 + d])` for `d = 0 .. hi - (a + 1) - 1` into `outCur`.
Returns `cnt = hi - (a + 1)`. -/
wram_def tbEmitPairsFrom (arr, a, hi, outCur) {
  u := mem[arr + a]
  cnt := hi - (a + 1)
  for d in 0 .. cnt {
    v := mem[arr + a + 1 + d]
    mem[outCur + d + d] := u
    mem[outCur + d + d + 1] := v
    v := 0
  }
  return cnt
}

/-- Specification of `tbEmitPairsFrom`. -/
def tbEmitPairsFromSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (arr, a, hi) args => ⨆ (arrP : ℕ) (outCur : ℕ),
    let cnt := hi - (a + 1)
    ⌜args = [arrP, a, hi, outCur] ∧ a < hi ∧ hi ≤ arr.length ∧
      outCur + (cnt + cnt) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list arrP arr * Assn.block outCur (cnt + cnt)
  post := fun (arr, a, hi) args ret => ⨆ (arrP : ℕ) (outCur : ℕ),
    ⌜args = [arrP, a, hi, outCur] ∧ ret = hi - (a + 1)⌝ *
    Assn.list arrP arr * Assn.list outCur (edgeCells (rangePairsFrom arr a hi))

theorem tbEmitPairsFrom_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some tbEmitPairsFrom) :
    Meets w p f ((tbEmitPairsFromSpec w).withCost fun x _ => 55 * (x.2.2 - (x.2.1 + 1)) + 35) := by
  sep_enter ⟨arr, a, hi⟩ with ha hhi houtFit hw1
  wr_set cnt := hi - (a + 1)
  wr_set pairs := rangePairsFrom arr a hi
  have hpairs_len : pairs.length = cnt := rangePairsFrom_length arr a hi
  sep_apply tb_list_of_block outCur (cnt + cnt)
  have hbuf0 : buf.length = cnt + cnt := by assumption
  have hbuf_eq0 : Assn.list outCur buf =
      Assn.list outCur (edgeCells (pairs.take 0) ++ buf.drop (0 + 0)) := by simp [edgeCells]
  sep_apply hbuf_eq0
  sep_step -- u := mem[arr + a]
  sep_step with hcnt_eq; subst hcnt_eq -- cnt := hi - (a + 1)
  sep_for (fun d =>
      ⟨[arrP, a, hi, outCur, arr[a]'(by wr_omega), cnt, d, 0],
        d ≤ cnt,
        45 * (cnt - d) + 10,
        [Assn.list arrP arr, Assn.list outCur (edgeCells (pairs.take d) ++ buf.drop (d + d))]⟩)
  · have hlen_cur : (edgeCells (pairs.take d) ++ buf.drop (d + d)).length = cnt + cnt := by
      rw [List.length_append, length_edgeCells, List.length_take_of_le (by wr_omega),
        List.length_drop, hbuf0]; wr_omega
    sep_step with hv_eq; subst hv_eq -- v := mem[arr + a + 1 + d]
    sep_step -- mem[outCur + d + d] := u
    sep_step -- mem[outCur + d + d + 1] := v
    have ha1 : arr[a + d + 1]'(by wr_omega) = arr[a + 1 + d]'(by wr_omega) := by congr 1; wr_omega
    have hpd : pairs[d]'(by wr_omega) = (arr[a]'(by wr_omega), arr[a + 1 + d]'(by wr_omega)) := by
      simp only [pairs, rangePairsFrom, List.getElem_map, List.getElem_range]
      rw [tb_getD_lt (by wr_omega), tb_getD_lt (by wr_omega)]
    rw [ha1, tb_edgeCells_set_pair (by wr_omega : d < pairs.length) (by wr_omega : d + d + 1 < buf.length) hpd]
    sep_step -- v := 0
  · have hdrop_nil : buf.drop (cnt + cnt) = [] := List.drop_eq_nil_of_le (by wr_omega)
    have htake_all : pairs.take cnt = pairs := by rw [← hpairs_len, List.take_length]
    rw [htake_all, hdrop_nil, List.append_nil]
    sep_run

/-- Emit all pairs `(arr[a], arr[b])` with `lo ≤ a < b < hi` into `outCur`.
Returns `cnt = (rangePairs arr lo hi).length`. -/
wram_def tbEmitRange (fromP : ℕ) (arr, lo, hi, outCur) {
  cnt := 0
  len := hi - lo
  for d in 0 .. len {
    k := fromP(arr, lo + d, hi, outCur + cnt + cnt)
    cnt := cnt + k
    k := 0
  }
  return cnt
}

/-- Specification of `tbEmitRange`. -/
def tbEmitRangeSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (arr, lo, hi) args => ⨆ (arrP : ℕ) (outCur : ℕ),
    let es := rangePairs arr lo hi
    ⌜args = [arrP, lo, hi, outCur] ∧ lo ≤ hi ∧ hi ≤ arr.length ∧
      outCur + (es.length + es.length) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list arrP arr * Assn.block outCur (es.length + es.length)
  post := fun (arr, lo, hi) args cnt => ⨆ (arrP : ℕ) (outCur : ℕ),
    let es := rangePairs arr lo hi
    ⌜args = [arrP, lo, hi, outCur] ∧ cnt = es.length⌝ *
    Assn.list arrP arr * Assn.list outCur (edgeCells es)

private lemma rangePairs_prefix_le (arr : List ℕ) (lo hi : ℕ) {d : ℕ} (hd : d ≤ hi - lo) :
    ((List.range d).flatMap fun i => rangePairsFrom arr (lo + i) hi).length ≤
      (rangePairs arr lo hi).length := by
  unfold rangePairs
  have hcat : List.range (hi - lo) = List.range d ++ (List.range (hi - lo - d)).map (d + ·) := by
    have := List.range_add (n := d) (m := hi - lo - d); rwa [Nat.add_sub_cancel' hd] at this
  rw [hcat, List.flatMap_append, List.length_append]; wr_omega

theorem tbEmitRange_meets {w : ℕ} {p : Program} {f fromP : ℕ}
    (hp : p.procs[f]? = some (tbEmitRange fromP))
    (hfrom : Meets w p fromP ((tbEmitPairsFromSpec w).withCost fun x _ =>
      55 * (x.2.2 - (x.2.1 + 1)) + 35)) :
    Meets w p f ((tbEmitRangeSpec w).withCost fun x _ =>
      60 * ((x.2.2 - x.2.1) * (x.2.2 - x.2.1)) + 80 * (x.2.2 - x.2.1) + 50) := by
  sep_enter ⟨arr, lo, hi⟩ with hlo hhi houtFit hw1
  wr_set len := hi - lo
  wr_set es := rangePairs arr lo hi
  sep_step -- cnt := 0
  sep_step -- len := hi - lo
  have hblk0 : Assn.block outCur (es.length + es.length) =
      Assn.list outCur (edgeCells ((List.range 0).flatMap fun i => rangePairsFrom arr (lo + i) hi)) *
      Assn.block (outCur + (edgeCells ((List.range 0).flatMap fun i => rangePairsFrom arr (lo + i) hi)).length)
        (es.length + es.length - (edgeCells ((List.range 0).flatMap fun i => rangePairsFrom arr (lo + i) hi)).length) := by
    simp [edgeCells]
  sep_apply hblk0
  have hring0 : (60 * len + 70) * len = 60 * (len * len) + 70 * len := by ring
  sep_for (fun d =>
      let pref := (List.range d).flatMap fun i => rangePairsFrom arr (lo + i) hi
      ⟨[arrP, lo, hi, outCur, pref.length, len, d, 0],
        d ≤ len,
        (60 * len + 70) * (len - d) + 15,
        [Assn.list arrP arr,
         Assn.list outCur (edgeCells pref),
         Assn.block (outCur + (edgeCells pref).length) (es.length + es.length - (edgeCells pref).length)]⟩)
  · wr_set pref := (List.range d).flatMap fun i => rangePairsFrom arr (lo + i) hi
    have hpref_le : pref.length ≤ es.length := rangePairs_prefix_le arr lo hi (by wr_omega)
    have hnext_eq : ((List.range (d + 1)).flatMap fun i => rangePairsFrom arr (lo + i) hi) =
        pref ++ rangePairsFrom arr (lo + d) hi := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hnext_le : pref.length + (hi - (lo + d + 1)) ≤ es.length := by
      have h1 := rangePairs_prefix_le arr lo hi (d := d + 1) (by wr_omega)
      rw [hnext_eq, List.length_append, rangePairsFrom_length] at h1; exact h1
    have hlen_ec : (edgeCells pref).length = pref.length + pref.length := length_edgeCells pref
    wr_set k := hi - (lo + d + 1)
    have hblk_split : es.length + es.length - (edgeCells pref).length =
        (k + k) + (es.length + es.length - ((pref.length + k) + (pref.length + k))) := by
      rw [hlen_ec]; wr_omega
    rw [hblk_split]
    sep_apply tb_block_split (outCur + (edgeCells pref).length) (k + k)
      (es.length + es.length - ((pref.length + k) + (pref.length + k)))
    have haddr1 : outCur + (edgeCells pref).length = outCur + pref.length + pref.length := by
      rw [hlen_ec]; wr_omega
    rw [haddr1]
    sep_step from (arr, lo + d, hi) with hk_eq -- fromP
    subst hk_eq
    sep_step with hcnt_eq; subst hcnt_eq -- cnt := cnt + k
    rw [← haddr1]
    have hjoin : Assn.list outCur (edgeCells pref) *
        Assn.list (outCur + (edgeCells pref).length) (edgeCells (rangePairsFrom arr (lo + d) hi)) =
        Assn.list outCur (edgeCells ((List.range (d + 1)).flatMap fun i => rangePairsFrom arr (lo + i) hi)) := by
      rw [hnext_eq]; simp only [edgeCells, List.flatMap_append, Assn.list_append]
    sep_apply hjoin
    have hlen_next : (edgeCells ((List.range (d + 1)).flatMap fun i => rangePairsFrom arr (lo + i) hi)).length =
        (pref.length + k) + (pref.length + k) := by
      rw [length_edgeCells, hnext_eq, List.length_append, rangePairsFrom_length]
    have hlen_pnext : ((List.range (d + 1)).flatMap fun i => rangePairsFrom arr (lo + i) hi).length =
        pref.length + k := by
      rw [hnext_eq, List.length_append, rangePairsFrom_length]
    have haddr_next : outCur + (edgeCells pref).length + (k + k) =
        outCur + (edgeCells ((List.range (d + 1)).flatMap fun i => rangePairsFrom arr (lo + i) hi)).length := by
      rw [hlen_ec, hlen_next]; wr_omega
    rw [haddr_next, ← hlen_next, ← hlen_pnext]
    sep_step -- k := 0
  · have hfull : (List.range len).flatMap (fun i => rangePairsFrom arr (lo + i) hi) = es := rfl
    rw [hfull]
    have hsub0 : es.length + es.length - (edgeCells es).length = 0 := by rw [length_edgeCells]; wr_omega
    rw [hsub0, Assn.block_zero]
    sep_run

/-- Emit all edges `(u, v)` of `J` (stored at `ePtr = jPtr + 2`, count `mJ`) with `markP[u] ≠ 0`,
`markP[v] ≠ 0`, and `u ≠ v` into `outCur`. Returns `cnt = (inducedEdgesOf J markP).length`. -/
wram_def tbEmitInduced (ePtr, mJ, markP, outCur) {
  cnt := 0
  for e in 0 .. mJ {
    u := mem[ePtr + e + e]
    v := mem[ePtr + e + e + 1]
    mu := mem[markP + u]
    mv := mem[markP + v]
    if mu {
      if mv {
        if u == v {
          u := u
        } else {
          mem[outCur + cnt + cnt] := u
          mem[outCur + cnt + cnt + 1] := v
          cnt := cnt + 1
        }
      }
    }
    u := 0
    v := 0
    mu := 0
    mv := 0
  }
  return cnt
}

/-- Specification of `tbEmitInduced`. -/
def tbEmitInducedSpec (w : ℕ) : Spec (Graph × List ℕ) where
  pre := fun (J, markP) args => ⨆ (ePtr : ℕ) (mPtr : ℕ) (outCur : ℕ),
    let es := inducedEdgesOf J markP
    ⌜args = [ePtr, J.m, mPtr, outCur] ∧ J.IsValid ∧ markP.length = J.n ∧
      outCur + (es.length + es.length) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list ePtr (edgeCells J.edges) * Assn.list mPtr markP * Assn.block outCur (es.length + es.length)
  post := fun (J, markP) args cnt => ⨆ (ePtr : ℕ) (mPtr : ℕ) (outCur : ℕ),
    let es := inducedEdgesOf J markP
    ⌜args = [ePtr, J.m, mPtr, outCur] ∧ cnt = es.length⌝ *
    Assn.list ePtr (edgeCells J.edges) * Assn.list mPtr markP * Assn.list outCur (edgeCells es)

private lemma tb_edgeCells_getElem_even (es : List (ℕ × ℕ)) {i : ℕ} (hi : i < es.length) :
    (edgeCells es)[i + i]'(by rw [length_edgeCells]; wr_omega) = (es[i]'hi).1 := by
  induction es generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero => simp [edgeCells]
    | succ k =>
      have hk : k < ps.length := by simpa using hi
      have h1 : (edgeCells (p :: ps))[k + 1 + (k + 1)]'(by rw [length_edgeCells]; simp at hi ⊢; wr_omega) =
          (edgeCells ps)[k + k]'(by rw [length_edgeCells]; wr_omega) := by
        simp only [edgeCells, List.flatMap_cons, List.cons_append, List.nil_append]
        have heq : k + 1 + (k + 1) = (k + k) + 2 := by wr_omega
        simp [heq]
      rw [h1, ih hk]; rfl

private lemma tb_edgeCells_getElem_odd (es : List (ℕ × ℕ)) {i : ℕ} (hi : i < es.length) :
    (edgeCells es)[i + i + 1]'(by rw [length_edgeCells]; wr_omega) = (es[i]'hi).2 := by
  induction es generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero => simp [edgeCells]
    | succ k =>
      have hk : k < ps.length := by simpa using hi
      have h1 : (edgeCells (p :: ps))[k + 1 + (k + 1) + 1]'(by rw [length_edgeCells]; simp at hi ⊢; wr_omega) =
          (edgeCells ps)[k + k + 1]'(by rw [length_edgeCells]; wr_omega) := by
        simp only [edgeCells, List.flatMap_cons, List.cons_append, List.nil_append]
        have heq : k + 1 + (k + 1) + 1 = (k + k + 1) + 2 := by wr_omega
        simp [heq]
      rw [h1, ih hk]; rfl

theorem tbEmitInduced_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some tbEmitInduced) :
    Meets w p f ((tbEmitInducedSpec w).withCost fun x _ => 120 * x.1.m + 45) := by
  sep_enter ⟨J, markP⟩ with hJ hMlen houtFit hw1
  wr_set pred : ℕ × ℕ → Bool := fun e => decide (markP.getD e.1 0 ≠ 0 ∧ markP.getD e.2 0 ≠ 0 ∧ e.1 ≠ e.2)
  wr_set es := inducedEdgesOf J markP
  sep_apply tb_list_of_block outCur (es.length + es.length)
  have hbuf0 : buf.length = es.length + es.length := by assumption
  have hbuf_eq0 : Assn.list outCur buf =
      Assn.list outCur (edgeCells ((J.edges.take 0).filter pred) ++ buf.drop (0 + 0)) := by
    simp [edgeCells]
  sep_apply hbuf_eq0
  sep_step -- cnt := 0
  sep_for (fun e =>
      let pref := (J.edges.take e).filter pred
      ⟨[ePtr, J.m, mPtr, outCur, pref.length, e, 0, 0, 0, 0],
        e ≤ J.m,
        105 * (J.m - e) + 15,
        [Assn.list ePtr (edgeCells J.edges),
         Assn.list mPtr markP,
         Assn.list outCur (edgeCells pref ++ buf.drop (pref.length + pref.length))]⟩)
  · wr_set pref := (J.edges.take e).filter pred
    wr_set ei := J.edges[e]'hhi
    have hei_v := hJ ei (List.getElem_mem hhi)
    have hpref_sub : (J.edges.take (e + 1)).filter pred ++ (J.edges.drop (e + 1)).filter pred = es := by
      rw [← List.filter_append, List.take_append_drop]; rfl
    have hstep_take : (J.edges.take (e + 1)).filter pred =
        pref ++ (if pred ei then [ei] else []) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some, List.filter_append]
      congr 1
      change [ei].filter pred = if pred ei then [ei] else []
      rw [List.filter_singleton]; cases pred ei <;> rfl
    have hlen_ec : (edgeCells J.edges).length = J.m + J.m := length_edgeCells J.edges
    have hget_u : (edgeCells J.edges)[e + e]'(by wr_omega) = ei.1 := tb_edgeCells_getElem_even J.edges hhi
    have hget_v : (edgeCells J.edges)[e + e + 1]'(by wr_omega) = ei.2 := tb_edgeCells_getElem_odd J.edges hhi
    have hpref_le : pref.length ≤ es.length := by
      have := congrArg List.length hpref_sub; rw [List.length_append, hstep_take, List.length_append] at this; wr_omega
    have hlen_buf : (edgeCells pref ++ buf.drop (pref.length + pref.length)).length =
        es.length + es.length := by
      rw [List.length_append, length_edgeCells, List.length_drop, hbuf0]; wr_omega
    sep_step with hu_eq; rw [hget_u] at hu_eq; subst hu_eq -- u := mem[ePtr + e + e]
    sep_step with hv_eq; rw [hget_v] at hv_eq; subst hv_eq -- v := mem[ePtr + e + e + 1]
    sep_step with hmu_eq; subst hmu_eq -- mu := mem[markP + u]
    sep_step with hmv_eq; subst hmv_eq -- mv := mem[markP + v]
    sep_step -- if mu
    · sep_step -- if mv
      · sep_step -- if u == v
        · have hpf : pred ei = false := by
            simp only [pred, decide_eq_false_iff_not, not_and, not_not]
            intro _ _; exact hcond_2
          sep_step -- u := u
          sep_step; sep_step; sep_step
          have hnext_eq : (J.edges.take (e + 1)).filter pred = pref := by
            rw [hstep_take, hpf]; simp
          rw [hnext_eq]; sep_step
        · have hpt : pred ei = true := by
            simp only [pred, decide_eq_true_eq, tb_getD_lt (by wr_omega : ei.1 < markP.length),
              tb_getD_lt (by wr_omega : ei.2 < markP.length)]
            exact ⟨hcond, hcond_1, hcond_2⟩
          have hnext_len : pref.length + 1 ≤ es.length := by
            have := congrArg List.length hpref_sub
            rw [List.length_append, hstep_take, hpt, ite_eq_left rfl, List.length_append] at this
            simp at this; wr_omega
          sep_step -- mem[outCur + cnt + cnt] := u
          sep_step -- mem[outCur + cnt + cnt + 1] := v
          sep_step -- cnt := cnt + 1
          sep_step; sep_step; sep_step -- u, v, mu := 0
          rw [tb_edgeCells_append_one (by wr_omega : pref.length + pref.length + 1 < buf.length)]
          have hnext_eq : pref ++ [(ei.1, ei.2)] = (J.edges.take (e + 1)).filter pred := by
            rw [hstep_take, hpt, ite_eq_left rfl]
          have hnext_l : ((J.edges.take (e + 1)).filter pred).length = pref.length + 1 := by
            rw [← hnext_eq, List.length_append]; simp
          rw [hnext_eq, ← hnext_l]
          sep_step; sep_step -- mu := 0; mv := 0
          sep_run
      · have hpf : pred ei = false := by
          simp only [pred, decide_eq_false_iff_not, tb_getD_lt (by wr_omega : ei.2 < markP.length)]
          intro h; exact h.2.1 hcond_1
        sep_step; sep_step; sep_step; sep_step
        have hnext_eq : (J.edges.take (e + 1)).filter pred = pref := by
          rw [hstep_take, hpf]; simp
        rw [hnext_eq]; sep_step
    · have hpf : pred ei = false := by
        simp only [pred, decide_eq_false_iff_not, tb_getD_lt (by wr_omega : ei.1 < markP.length)]
        intro h; exact h.1 hcond
      sep_step; sep_step; sep_step; sep_step
      have hnext_eq : (J.edges.take (e + 1)).filter pred = pref := by
        rw [hstep_take, hpf]; simp
      rw [hnext_eq]; sep_step
  · have hfull : (J.edges.take J.m).filter pred = es := by
      have : J.edges.take J.m = J.edges := List.take_length
      rw [this]; rfl
    rw [hfull]
    have hdrop_nil : buf.drop (es.length + es.length) = [] := List.drop_eq_nil_of_le (by wr_omega)
    rw [hdrop_nil, List.append_nil]
    sep_run

/-- Emit all clique pairs for each component `k = 0 .. c - 1` of `compOff` into `outCur`.
Returns `cnt = (compCliqueEdges N c).length`. -/
wram_def tbEmitCompCliques (rangeP : ℕ) (noff, nlist, c, outCur) {
  cnt := 0
  for k in 0 .. c {
    lo := mem[noff + k]
    hi := mem[noff + k + 1]
    got := rangeP(nlist, lo, hi, outCur + cnt + cnt)
    cnt := cnt + got
    lo := 0
    hi := 0
    got := 0
  }
  return cnt
}

/-- Input bundle for `tbEmitCompCliques`. -/
structure TbCompCliquesInput where
  N : ℕ → List ℕ
  c : ℕ
  degBound : ℕ

/-- Specification of `tbEmitCompCliques`. -/
def tbEmitCompCliquesSpec (w : ℕ) : Spec TbCompCliquesInput where
  pre := fun s args => ⨆ (noff : ℕ) (nlist : ℕ) (outCur : ℕ),
    let es := compCliqueEdges s.N s.c
    ⌜args = [noff, nlist, s.c, outCur] ∧
      (∀ k < s.c, (s.N k).length ≤ s.degBound) ∧
      outCur + (es.length + es.length) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.adj noff nlist s.c s.N * Assn.block outCur (es.length + es.length)
  post := fun s args cnt => ⨆ (noff : ℕ) (nlist : ℕ) (outCur : ℕ),
    let es := compCliqueEdges s.N s.c
    ⌜args = [noff, nlist, s.c, outCur] ∧ cnt = es.length⌝ *
    Assn.adj noff nlist s.c s.N * Assn.list outCur (edgeCells es)

private lemma compCliqueEdges_prefix_le (N : ℕ → List ℕ) (c : ℕ) {k : ℕ} (hk : k ≤ c) :
    ((List.range k).flatMap fun j => rangePairs (targets c N) (start N j) (start N (j + 1))).length ≤
      (compCliqueEdges N c).length := by
  unfold compCliqueEdges
  have hcat : List.range c = List.range k ++ (List.range (c - k)).map (k + ·) := by
    have := List.range_add (n := k) (m := c - k); rwa [Nat.add_sub_cancel' hk] at this
  rw [hcat, List.flatMap_append, List.length_append]; wr_omega

theorem tbEmitCompCliques_meets {w : ℕ} {p : Program} {f rangeP : ℕ}
    (hp : p.procs[f]? = some (tbEmitCompCliques rangeP))
    (hrange : Meets w p rangeP ((tbEmitRangeSpec w).withCost fun x _ =>
      60 * ((x.2.2 - x.2.1) * (x.2.2 - x.2.1)) + 80 * (x.2.2 - x.2.1) + 50)) :
    Meets w p f ((tbEmitCompCliquesSpec w).withCost fun s _ =>
      (60 * s.degBound + 80) * start s.N s.c + 145 * s.c + 50) := by
  sep_enter s with hdeg houtFit hw1
  wr_set es := compCliqueEdges s.N s.c
  sep_apply (adj_eq noff nlist s.c s.N).symm
  sep_step -- cnt := 0
  have hblk0 : Assn.block outCur (es.length + es.length) =
      Assn.list outCur (edgeCells ((List.range 0).flatMap fun j =>
        rangePairs (targets s.c s.N) (start s.N j) (start s.N (j + 1)))) *
      Assn.block (outCur + (edgeCells ((List.range 0).flatMap fun j =>
        rangePairs (targets s.c s.N) (start s.N j) (start s.N (j + 1)))).length)
        (es.length + es.length - (edgeCells ((List.range 0).flatMap fun j =>
          rangePairs (targets s.c s.N) (start s.N j) (start s.N (j + 1)))).length) := by
    simp [edgeCells]
  sep_apply hblk0
  sep_for (fun k =>
      let pref := (List.range k).flatMap fun j =>
        rangePairs (targets s.c s.N) (start s.N j) (start s.N (j + 1))
      ⟨[noff, nlist, s.c, outCur, pref.length, k, 0, 0, 0],
        k ≤ s.c,
        (60 * s.degBound + 80) * (start s.N s.c - start s.N k) + 130 * (s.c - k) + 15,
        [Assn.list noff (offsets s.c s.N),
         Assn.list nlist (targets s.c s.N),
         Assn.list outCur (edgeCells pref),
         Assn.block (outCur + (edgeCells pref).length) (es.length + es.length - (edgeCells pref).length)]⟩)
  · wr_set pref := (List.range k).flatMap fun j =>
      rangePairs (targets s.c s.N) (start s.N j) (start s.N (j + 1))
    wr_set curEs := rangePairs (targets s.c s.N) (start s.N k) (start s.N (k + 1))
    have hpref_le : pref.length ≤ es.length := compCliqueEdges_prefix_le s.N s.c (by wr_omega)
    have hnext_eq : ((List.range (k + 1)).flatMap fun j =>
        rangePairs (targets s.c s.N) (start s.N j) (start s.N (j + 1))) = pref ++ curEs := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hnext_le : pref.length + curEs.length ≤ es.length := by
      have h1 := compCliqueEdges_prefix_le s.N s.c (k := k + 1) (by wr_omega)
      rw [hnext_eq, List.length_append] at h1; exact h1
    have hlen_ec : (edgeCells pref).length = pref.length + pref.length := length_edgeCells pref
    have hlo_len := length_offsets s.c s.N
    have hlo_get : (offsets s.c s.N)[k]'(by wr_omega) = start s.N k := by
      rw [← tb_getD_lt (by wr_omega)]; exact offsets_getD s.N (by wr_omega)
    have hhi_get : (offsets s.c s.N)[k + 1]'(by wr_omega) = start s.N (k + 1) := by
      rw [← tb_getD_lt (by wr_omega)]; exact offsets_getD s.N (by wr_omega)
    have hst_le : start s.N k ≤ start s.N (k + 1) := by rw [start_succ]; wr_omega
    have hst_c : start s.N (k + 1) ≤ start s.N s.c := start_mono s.N (by wr_omega)
    have hblk_split : es.length + es.length - (edgeCells pref).length =
        (curEs.length + curEs.length) +
        (es.length + es.length - ((pref.length + curEs.length) + (pref.length + curEs.length))) := by
      rw [hlen_ec]; wr_omega
    rw [hblk_split]
    sep_apply tb_block_split (outCur + (edgeCells pref).length) (curEs.length + curEs.length)
      (es.length + es.length - ((pref.length + curEs.length) + (pref.length + curEs.length)))
    sep_step with hlo_eq; rw [hlo_get] at hlo_eq; subst hlo_eq -- lo
    sep_step with hhi_eq; rw [hhi_get] at hhi_eq; subst hhi_eq -- hi
    have haddr1 : outCur + (edgeCells pref).length = outCur + pref.length + pref.length := by
      rw [hlen_ec]; wr_omega
    rw [haddr1]
    have htgt_len : start s.N (k + 1) ≤ (targets s.c s.N).length := by rw [length_targets]; exact hst_c
    have hcur_eq : (List.range k).flatMap (fun j =>
        rangePairs (targets s.c s.N) (start s.N j) (start s.N (j + 1))) = pref := rfl
    have hnext_le_es : pref.length +
        (rangePairs (targets s.c s.N) (start s.N k) (start s.N (k + 1))).length ≤ es.length := by
      have h1 : (List.range (k + 1)).flatMap (fun j =>
          rangePairs (targets s.c s.N) (start s.N j) (start s.N (j + 1))) ++
          ((List.range s.c).drop (k + 1)).flatMap (fun j =>
            rangePairs (targets s.c s.N) (start s.N j) (start s.N (j + 1))) = es := by
        rw [← List.flatMap_append]
        have htk : (List.range s.c).take (k + 1) = List.range (k + 1) := by
          rw [List.take_range]; simp [Nat.min_eq_left (by wr_omega : k + 1 ≤ s.c)]
        rw [← htk, List.take_append_drop]; rfl
      have h2 := congrArg List.length h1
      rw [List.length_append, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.length_append, hcur_eq] at h2
      wr_omega
    have hrng_fit : outCur + pref.length + pref.length +
        ((rangePairs (targets s.c s.N) (start s.N k) (start s.N (k + 1))).length +
          (rangePairs (targets s.c s.N) (start s.N k) (start s.N (k + 1))).length) < 2 ^ w := by
      wr_omega
    sep_step from (targets s.c s.N, start s.N k, start s.N (k + 1)) with hgot_eq -- rangeP
    subst hgot_eq
    sep_step with hcnt_eq; subst hcnt_eq -- cnt := cnt + got
    sep_step; sep_step -- zero 2 temps
    rw [← haddr1]
    have hjoin : Assn.list outCur (edgeCells pref) *
        Assn.list (outCur + (edgeCells pref).length) (edgeCells curEs) =
        Assn.list outCur (edgeCells ((List.range (k + 1)).flatMap fun j =>
          rangePairs (targets s.c s.N) (start s.N j) (start s.N (j + 1)))) := by
      rw [hnext_eq]; simp only [edgeCells, List.flatMap_append, Assn.list_append]
    sep_apply hjoin
    have hlen_next : (edgeCells ((List.range (k + 1)).flatMap fun j =>
        rangePairs (targets s.c s.N) (start s.N j) (start s.N (j + 1)))).length =
        (pref.length + curEs.length) + (pref.length + curEs.length) := by
      rw [length_edgeCells, hnext_eq, List.length_append]
    have hlen_pnext : ((List.range (k + 1)).flatMap fun j =>
        rangePairs (targets s.c s.N) (start s.N j) (start s.N (j + 1))).length =
        pref.length + curEs.length := by
      rw [hnext_eq, List.length_append]
    have haddr_next : outCur + (edgeCells pref).length + (curEs.length + curEs.length) =
        outCur + (edgeCells ((List.range (k + 1)).flatMap fun j =>
          rangePairs (targets s.c s.N) (start s.N j) (start s.N (j + 1)))).length := by
      rw [hlen_ec, hlen_next]; wr_omega
    rw [haddr_next, ← hlen_next, ← hlen_pnext]
    sep_step -- got := 0
    have hdiff : start s.N (k + 1) - start s.N k = (s.N k).length := by rw [start_succ]; wr_omega
    have hdk : (s.N k).length ≤ s.degBound := hdeg k hhi
    have hsq : (s.N k).length * (s.N k).length ≤ s.degBound * (s.N k).length :=
      Nat.mul_le_mul_right _ hdk
    have hst_diff : start s.N s.c - start s.N k = (start s.N s.c - start s.N (k + 1)) + (s.N k).length := by
      have := start_mono s.N (by wr_omega : k ≤ s.c); rw [start_succ] at hst_c; wr_omega
    have hmul_split : (60 * s.degBound + 80) * (start s.N s.c - start s.N k) =
        (60 * s.degBound + 80) * (start s.N s.c - start s.N (k + 1)) +
        60 * (s.degBound * (s.N k).length) + 80 * (s.N k).length := by
      rw [hst_diff, Nat.mul_add]; ring
    have hle_k : start s.N k ≤ start s.N s.c := start_mono s.N (by wr_omega)
    have hle_k1 : start s.N (k + 1) ≤ start s.N s.c := start_mono s.N (by wr_omega)
    have hmul_z : (60 * (s.degBound : ℤ) + 80) * ((start s.N s.c : ℤ) - (start s.N k : ℤ)) =
        (60 * (s.degBound : ℤ) + 80) * ((start s.N s.c : ℤ) - (start s.N (k + 1) : ℤ)) +
        60 * ((s.degBound * (s.N k).length : ℕ) : ℤ) + 80 * ((s.N k).length : ℤ) := by
      have hz := congrArg (Nat.cast (R := ℤ)) hmul_split
      push_cast [hle_k, hle_k1] at hz ⊢
      wr_linarith
    rw [hdiff]
    clear * - hmul_z hsq hdk
    wr_omega
  · have hfull : (List.range s.c).flatMap (fun j =>
        rangePairs (targets s.c s.N) (start s.N j) (start s.N (j + 1))) = es := rfl
    rw [hfull]
    have hsub0 : es.length + es.length - (edgeCells es).length = 0 := by rw [length_edgeCells]; wr_omega
    rw [hsub0, Assn.block_zero]
    sep_apply adj_eq noff nlist s.c s.N
    sep_run

/-! ## Part 2: `buildTorsoEdges` -/

/-- Upper bound on candidate edges in `buildTorsoEdges`: `m + degBound * (2 * m) + xLen * xLen`. -/
def torsoCandCap (m degBound xLen : ℕ) : ℕ :=
  m + degBound * (m + m) + xLen * xLen

/-- Scratch space budget (in words) for `buildTorsoEdges`. -/
def torsoBuildSpace (n m degBound xLen : ℕ) : ℕ :=
  let mCap := torsoCandCap m degBound xLen
  (n + 1 + (m + m) + (m + m)) +
  (n + (n + 1) + (m + m) + n + n + 1) +
  (2 + (mCap + mCap)) +
  (n + 1 + (mCap + mCap) + (mCap + mCap)) +
  (2 + (mCap + mCap) + mCap + n)

/-- Stage A2 of `buildTorsoEdges`: emit the candidate torso graph `Gc = torsoCandGraph J markP N c X`
at `gCand` (using `indP`, `compClqP`, `rangeP`), returning `Gc.m`. -/
wram_def tbEmitCand (indP compClqP rangeP : ℕ)
    (jPtr, markP, xPtr, xLen, oN, nbN, c, gCand) {
  n := mem[jPtr]
  m := mem[jPtr + 1]
  mem[gCand] := n
  c1 := indP(jPtr + 2, m, markP, gCand + 2)
  c2 := compClqP(oN, nbN, c, gCand + 2 + c1 + c1)
  c3 := rangeP(xPtr, 0, xLen, gCand + 2 + c1 + c1 + c2 + c2)
  mCand := c1 + c2 + c3
  mem[gCand + 1] := mCand
  return mCand
}

/-- Stage A of `buildTorsoEdges`: run `incBuild` + `compOff` + `tbEmitCand` to build the candidate
torso graph `Gc` at `h + spIncJ + spComp` (returning `Gc.m`) and collapse `incBuild` + `compOff`
scratch into `Assn.block`. -/
wram_def tbBuildCand (incP compP emitCandP : ℕ)
    (jPtr, markP, xPtr, xLen, degBound, h) {
  n := mem[jPtr]
  m := mem[jPtr + 1]
  h1 := incP(jPtr, h)
  c := compP(h, h + n + 1, n, markP, h1)
  gCand := h1 + n + (n + 1) + (m + m) + n + n + 1
  mCand := emitCandP(jPtr, markP, xPtr, xLen, h1 + n, h1 + n + n + 1, c, gCand)
  return mCand
}

/-- Stage B of `buildTorsoEdges`: deduplicate `Gc` at `gCand` via `incBuild` + `simpleShadow`,
copy `G'.encode` to `outPtr`, and collapse scratch into `Assn.block`. -/
wram_def tbShadowAndCopy (incP shadP copyP : ℕ)
    (gCand, n, mCand, incC, outPtr) {
  h2 := incP(gCand, incC)
  h3 := shadP(incC, incC + n + 1, incC + n + 1 + mCand + mCand, n, mCand, h2)
  mOut := mem[h2 + 1]
  tmp := copyP(h2, outPtr, 2 + mOut + mOut)
  return mOut
}

/-- Build the duplicate-free simple graph `F_graph` representing `addClique (J.torso P) X.toFinset`
at `outPtr` (inside a `2 + 2 * torsoCandCap J.m degBound X.length`-word block), returning `F_graph.m`
and leaving all scratch memory as `Assn.block h (torsoBuildSpace ...)`. -/
wram_def buildTorsoEdges (candP shadCopyP : ℕ)
    (jPtr, markP, xPtr, xLen, degBound, outPtr, h) {
  n := mem[jPtr]
  m := mem[jPtr + 1]
  mCap := m + degBound * (m + m) + xLen * xLen
  mCand := candP(jPtr, markP, xPtr, xLen, degBound, h)
  gCand := h + (n + 1 + m + m + m + m) + (n + n + 1 + m + m + n + n + 1)
  incC := gCand + 2 + mCap + mCap
  mOut := shadCopyP(gCand, n, mCand, incC, outPtr)
  return mOut
}

/-- Input bundle for `buildTorsoEdges`. -/
structure TorsoBuildInput where
  J : Graph
  P : Finset ℕ
  markP : List ℕ
  X : List ℕ
  degBound : ℕ
  r : ℕ

/-- Specification of `buildTorsoEdges`. -/
def buildTorsoEdgesSpec (w : ℕ) : Spec TorsoBuildInput where
  pre := fun s args => ⨆ (jPtr : ℕ) (mPtr : ℕ) (xPtr : ℕ) (outPtr : ℕ) (h : ℕ),
    let mCap := torsoCandCap s.J.m s.degBound s.X.length
    let sp := torsoBuildSpace s.J.n s.J.m s.degBound s.X.length
    ⌜args = [jPtr, mPtr, xPtr, s.X.length, s.degBound, outPtr, h] ∧
      s.J.IsValid ∧ s.P ⊆ Finset.range s.J.n ∧
      s.markP.length = s.J.n ∧
      (∀ u < s.J.n, s.markP.getD u 0 ≠ 0 ↔ u ∈ s.P) ∧
      (∀ (w₀ : ℕ) (hw₀ : w₀ < s.J.n ∧ w₀ ∉ s.P), (s.J.compOffNbr s.P w₀ hw₀).card ≤ s.degBound) ∧
      (∀ x ∈ s.X, x ∈ s.P) ∧
      jPtr + s.J.encode.length < 2 ^ w ∧
      outPtr + (2 + 2 * mCap) < 2 ^ w ∧
      h + sp + s.r < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list mPtr s.markP *
    Assn.list xPtr s.X *
    Assn.block outPtr (2 + 2 * mCap) *
    Assn.tank h (sp + s.r)
  post := fun s args mOut => ⨆ (jPtr : ℕ) (mPtr : ℕ) (xPtr : ℕ) (outPtr : ℕ) (h : ℕ)
      (F_graph : Graph),
    let mCap := torsoCandCap s.J.m s.degBound s.X.length
    let sp := torsoBuildSpace s.J.n s.J.m s.degBound s.X.length
    ⌜args = [jPtr, mPtr, xPtr, s.X.length, s.degBound, outPtr, h] ∧
      mOut = F_graph.m ∧ F_graph.m ≤ mCap ∧
      F_graph.IsSimple ∧ F_graph.n = s.J.n ∧
      (F_graph.edges.map fun e => s(e.1, e.2)).Nodup ∧
      (∀ e ∈ F_graph.edges, e.1 ≠ e.2) ∧
      (∀ u v, (addClique (s.J.torso s.P) s.X.toFinset).Adj u v ↔ ∃ e ∈ F_graph.edges, Joins e u v)⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list mPtr s.markP *
    Assn.list xPtr s.X *
    Assn.list outPtr F_graph.encode *
    Assn.block (outPtr + F_graph.encode.length) (2 + 2 * mCap - F_graph.encode.length) *
    Assn.block h sp * Assn.tank (h + sp) s.r

private lemma tb_merge2 {a b k1 k2 k3 : ℕ} (h1 : a + k1 = b) (h2 : k1 + k2 = k3) :
    Assn.block a k1 * Assn.block b k2 ≤ Assn.block a k3 := by
  subst h1; subst h2; exact le_of_eq (tb_block_add_eq rfl)

/-- Specification of `tbBuildCand`. -/
def tbBuildCandSpec (w : ℕ) : Spec TorsoBuildInput where
  pre := fun s args => ⨆ (jPtr : ℕ) (mPtr : ℕ) (xPtr : ℕ) (h : ℕ),
    let mCap := torsoCandCap s.J.m s.degBound s.X.length
    let spPre := (s.J.n + 1 + (s.J.m + s.J.m) + (s.J.m + s.J.m)) +
      (s.J.n + (s.J.n + 1) + (s.J.m + s.J.m) + s.J.n + s.J.n + 1)
    let spCand := 2 + (mCap + mCap)
    ⌜args = [jPtr, mPtr, xPtr, s.X.length, s.degBound, h] ∧
      s.J.IsValid ∧ s.P ⊆ Finset.range s.J.n ∧
      s.markP.length = s.J.n ∧
      (∀ u < s.J.n, s.markP.getD u 0 ≠ 0 ↔ u ∈ s.P) ∧
      (∀ (w₀ : ℕ) (hw₀ : w₀ < s.J.n ∧ w₀ ∉ s.P), (s.J.compOffNbr s.P w₀ hw₀).card ≤ s.degBound) ∧
      (∀ x ∈ s.X, x ∈ s.P) ∧
      jPtr + s.J.encode.length < 2 ^ w ∧
      h + spPre + spCand + s.r < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list mPtr s.markP *
    Assn.list xPtr s.X *
    Assn.tank h (spPre + spCand + s.r)
  post := fun s args mCand => ⨆ (jPtr : ℕ) (mPtr : ℕ) (xPtr : ℕ) (h : ℕ) (Gc : Graph),
    let mCap := torsoCandCap s.J.m s.degBound s.X.length
    let spPre := (s.J.n + 1 + (s.J.m + s.J.m) + (s.J.m + s.J.m)) +
      (s.J.n + (s.J.n + 1) + (s.J.m + s.J.m) + s.J.n + s.J.n + 1)
    let spCand := 2 + (mCap + mCap)
    ⌜args = [jPtr, mPtr, xPtr, s.X.length, s.degBound, h] ∧
      mCand = Gc.m ∧ Gc.m ≤ mCap ∧
      (∃ (c : ℕ) (L : List ℕ) (N : ℕ → List ℕ),
        IsCompOff s.J (markSet s.markP) c L N ∧ Gc = torsoCandGraph s.J s.markP N c s.X) ∧
      Gc.IsValid ∧ Gc.n = s.J.n⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list mPtr s.markP *
    Assn.list xPtr s.X *
    Assn.block h spPre *
    Assn.list (h + spPre) Gc.encode *
    Assn.block (h + spPre + Gc.encode.length) (spCand - Gc.encode.length) *
    Assn.tank (h + spPre + spCand) s.r

/-- Specification of `tbShadowAndCopy`. -/
def tbShadowAndCopySpec (w : ℕ) : Spec (Graph × ℕ × ℕ) where
  pre := fun (Gc, mCap, r) args => ⨆ (gCand : ℕ) (incC : ℕ) (outPtr : ℕ),
    let spIncC := Gc.n + 1 + (mCap + mCap) + (mCap + mCap)
    let spShad := 2 + (mCap + mCap) + mCap + Gc.n
    ⌜args = [gCand, Gc.n, Gc.m, incC, outPtr] ∧
      Gc.IsValid ∧ Gc.m ≤ mCap ∧
      gCand + Gc.encode.length < 2 ^ w ∧
      outPtr + (2 + 2 * mCap) < 2 ^ w ∧
      incC + spIncC + spShad + r < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list gCand Gc.encode *
    Assn.block outPtr (2 + 2 * mCap) *
    Assn.tank incC (spIncC + spShad + r)
  post := fun (Gc, mCap, r) args mOut => ⨆ (gCand : ℕ) (incC : ℕ) (outPtr : ℕ)
      (G' : Graph),
    let spIncC := Gc.n + 1 + (mCap + mCap) + (mCap + mCap)
    let spShad := 2 + (mCap + mCap) + mCap + Gc.n
    ⌜args = [gCand, Gc.n, Gc.m, incC, outPtr] ∧
      mOut = G'.m ∧ G'.m ≤ Gc.m ∧ ∃ origE, IsSimpleShadow Gc G' origE⌝ *
    Assn.list gCand Gc.encode *
    Assn.list outPtr G'.encode *
    Assn.block (outPtr + G'.encode.length) (2 + 2 * mCap - G'.encode.length) *
    Assn.block incC (spIncC + spShad) *
    Assn.tank (incC + spIncC + spShad) r

/-- Input bundle for `tbEmitCand`. -/
structure TbEmitCandInput where
  J : Graph
  P : Finset ℕ
  markP : List ℕ
  X : List ℕ
  N : ℕ → List ℕ
  c : ℕ
  degBound : ℕ

/-- Specification of `tbEmitCand`. -/
def tbEmitCandSpec (w : ℕ) : Spec TbEmitCandInput where
  pre := fun s args => ⨆ (jPtr : ℕ) (mPtr : ℕ) (xPtr : ℕ) (oN : ℕ) (nbN : ℕ) (gCand : ℕ),
    let mCap := torsoCandCap s.J.m s.degBound s.X.length
    let spCand := 2 + (mCap + mCap)
    ⌜args = [jPtr, mPtr, xPtr, s.X.length, oN, nbN, s.c, gCand] ∧
      s.J.IsValid ∧ s.P ⊆ Finset.range s.J.n ∧
      s.markP.length = s.J.n ∧
      (∀ u < s.J.n, s.markP.getD u 0 ≠ 0 ↔ u ∈ s.P) ∧
      (∀ k < s.c, (s.N k).length ≤ s.degBound) ∧
      start s.N s.c ≤ s.J.m + s.J.m ∧
      (∀ x ∈ s.X, x ∈ s.P) ∧
      jPtr + s.J.encode.length < 2 ^ w ∧
      gCand + spCand < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list mPtr s.markP *
    Assn.list xPtr s.X *
    Assn.adj oN nbN s.c s.N *
    Assn.block gCand spCand
  post := fun s args mCand => ⨆ (jPtr : ℕ) (mPtr : ℕ) (xPtr : ℕ) (oN : ℕ) (nbN : ℕ) (gCand : ℕ),
    let mCap := torsoCandCap s.J.m s.degBound s.X.length
    let spCand := 2 + (mCap + mCap)
    let Gc := torsoCandGraph s.J s.markP s.N s.c s.X
    ⌜args = [jPtr, mPtr, xPtr, s.X.length, oN, nbN, s.c, gCand] ∧
      mCand = Gc.m ∧ Gc.m ≤ mCap ∧ Gc.n = s.J.n⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list mPtr s.markP *
    Assn.list xPtr s.X *
    Assn.adj oN nbN s.c s.N *
    Assn.list gCand Gc.encode *
    Assn.block (gCand + Gc.encode.length) (spCand - Gc.encode.length)

set_option maxHeartbeats 600000 in
theorem tbEmitCand_meets {w : ℕ} {p : Program}
    {f indP compClqP rangeP : ℕ}
    (hp : p.procs[f]? = some (tbEmitCand indP compClqP rangeP))
    (hind : Meets w p indP ((tbEmitInducedSpec w).withCost fun x _ => 120 * x.1.m + 45))
    (hcc : Meets w p compClqP ((tbEmitCompCliquesSpec w).withCost fun s _ =>
      (60 * s.degBound + 80) * start s.N s.c + 145 * s.c + 50))
    (hrange : Meets w p rangeP ((tbEmitRangeSpec w).withCost fun x _ =>
      60 * ((x.2.2 - x.2.1) * (x.2.2 - x.2.1)) + 80 * (x.2.2 - x.2.1) + 50)) :
    Meets w p f ((tbEmitCandSpec w).withCost fun s _ =>
      120 * s.J.m + (60 * s.degBound + 80) * start s.N s.c + 145 * s.c +
        60 * (s.X.length * s.X.length) + 80 * s.X.length + 250) := by
  sep_enter s with hJ hPsub hMlen hMiff hdegN hst_le hXsub hjFit hgFit hw4
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set n := s.J.n
  wr_set m := s.J.m
  wr_set mCap := torsoCandCap m s.degBound s.X.length
  wr_set spCand := 2 + (mCap + mCap)
  have hcand_sp : spCand = 1 + (1 + (mCap + mCap)) := by dsimp [spCand]; wr_omega
  rw [hcand_sp]
  sep_apply tb_block_split gCand 1 (1 + (mCap + mCap))
  sep_apply tb_block_split (gCand + 1) 1 (mCap + mCap)
  sep_apply tb_list_of_block gCand 1
  sep_apply tb_list_of_block (gCand + 1) 1
  have hb0 : buf.length = 1 := by assumption
  have hb1 : buf_1.length = 1 := by assumption
  rcases List.length_eq_one_iff.mp hb0 with ⟨z0, rfl⟩
  rcases List.length_eq_one_iff.mp hb1 with ⟨z1, rfl⟩
  sep_apply Assn.list_singleton gCand z0
  sep_apply Assn.list_singleton (gCand + 1) z1
  wr_set es1 := inducedEdgesOf s.J s.markP
  wr_set es2 := compCliqueEdges s.N s.c
  wr_set es3 := rangePairs s.X 0 s.X.length
  have hle1 : es1.length ≤ m := inducedEdgesOf_length_le s.J s.markP
  have hle2 : es2.length ≤ s.degBound * (m + m) :=
    (compCliqueEdges_length_le hdegN).trans (Nat.mul_le_mul_left _ hst_le)
  have hle3 : es3.length ≤ s.X.length * s.X.length := by
    have := rangePairs_length_le s.X 0 s.X.length; simpa using this
  have hsum_le : es1.length + es2.length + es3.length ≤ mCap := by
    dsimp [mCap, torsoCandCap]; wr_omega
  have hJ_enc_len : s.J.encode.length = 2 + 2 * m := tb_graph_encode_len s.J
  have hsum_fit : gCand + 2 +
      ((inducedEdgesOf s.J s.markP).length + (inducedEdgesOf s.J s.markP).length) +
      ((compCliqueEdges s.N s.c).length + (compCliqueEdges s.N s.c).length) +
      ((rangePairs s.X 0 s.X.length).length + (rangePairs s.X 0 s.X.length).length) < 2 ^ w := by
    dsimp [es1, es2, es3] at hsum_le; dsimp [spCand] at hgFit; wr_omega
  have hblk_cand : mCap + mCap =
      (es1.length + es1.length) + ((es2.length + es2.length) + ((es3.length + es3.length) +
        (mCap + mCap - (es1.length + es2.length + es3.length + (es1.length + es2.length + es3.length))))) := by wr_omega
  rw [hblk_cand]
  sep_apply tb_block_split (gCand + 1 + 1) (es1.length + es1.length) _
  sep_apply tb_block_split (gCand + 1 + 1 + (es1.length + es1.length)) (es2.length + es2.length) _
  sep_apply tb_block_split (gCand + 1 + 1 + (es1.length + es1.length) + (es2.length + es2.length))
    (es3.length + es3.length) _
  sep_apply list_encode_eq jPtr s.J
  sep_step with hn_eq; subst hn_eq -- n := mem[jPtr]
  sep_step with hm_eq; subst hm_eq -- m := mem[jPtr + 1]
  sep_step -- mem[gCand] := n
  have hj2 : jPtr + 1 + 1 = jPtr + 2 := by wr_omega
  have hg2 : gCand + 1 + 1 = gCand + 2 := by wr_omega
  rw [hj2, hg2]
  sep_step from (s.J, s.markP) with hc1_eq -- indP
  subst hc1_eq
  rw [← hj2]
  sep_apply (list_encode_eq jPtr s.J).symm
  have ha_c2 : gCand + 2 + (es1.length + es1.length) = gCand + 2 + es1.length + es1.length := by wr_omega
  rw [ha_c2]
  sep_step from ⟨s.N, s.c, s.degBound⟩ with hc2_eq -- compClqP
  subst hc2_eq
  have ha_c3 : gCand + 2 + es1.length + es1.length + (es2.length + es2.length) =
      gCand + 2 + es1.length + es1.length + es2.length + es2.length := by wr_omega
  rw [ha_c3]
  sep_step from (s.X, 0, s.X.length) with hc3_eq -- rangeP
  subst hc3_eq
  sep_step with hmCand_eq; subst hmCand_eq
  sep_step -- mem[gCand + 1] := mCand
  wr_set Gc := torsoCandGraph s.J s.markP s.N s.c s.X
  have hGc_n : n = Gc.n := rfl
  have hGc_m : Gc.m = es1.length + es2.length + es3.length := by
    simp only [Gc, torsoCandGraph, Graph.m, List.length_append]; rfl
  rw [← ha_c3, ← ha_c2, ← hg2]
  have hec_join :
      Assn.list (gCand + 1 + 1) (edgeCells es1) *
      Assn.list (gCand + 1 + 1 + (es1.length + es1.length)) (edgeCells es2) *
      Assn.list (gCand + 1 + 1 + (es1.length + es1.length) + (es2.length + es2.length)) (edgeCells es3) =
      Assn.list (gCand + 1 + 1) (edgeCells Gc.edges) := by
    have h1 : (edgeCells es1).length = es1.length + es1.length := length_edgeCells es1
    have h2 : (edgeCells es2).length = es2.length + es2.length := length_edgeCells es2
    change _ = Assn.list (gCand + 1 + 1) (edgeCells ((es1 ++ es2) ++ es3))
    have hflat : edgeCells ((es1 ++ es2) ++ es3) = (edgeCells es1 ++ edgeCells es2) ++ edgeCells es3 := by
      simp [edgeCells]
    rw [hflat, Assn.list_append, Assn.list_append, List.length_append, h1, h2]
    congr 1; congr 1; wr_omega
  sep_apply hec_join
  rw [← hGc_m]
  have hGc_enc : (gCand ↦ n) * (gCand + 1 ↦ Gc.m) *
      Assn.list (gCand + 1 + 1) (edgeCells Gc.edges) = Assn.list gCand Gc.encode := by
    rw [hGc_n, ← list_encode_eq gCand Gc]
  sep_apply hGc_enc
  have hGc_enc_len : Gc.encode.length = 2 + 2 * Gc.m := tb_graph_encode_len Gc
  have hrem_addr : gCand + 1 + 1 + (es1.length + es1.length) + (es2.length + es2.length) +
      (es3.length + es3.length) = gCand + Gc.encode.length := by wr_omega
  have hrem_sz : mCap + mCap - (Gc.m + Gc.m) = spCand - Gc.encode.length := by
    dsimp [spCand]; wr_omega
  have hGc_m_le : (torsoCandGraph s.J s.markP s.N s.c s.X).m ≤ torsoCandCap s.J.m s.degBound s.X.length := by
    dsimp [mCap, m] at hsum_le; rw [← hGc_m] at hsum_le; exact hsum_le
  rw [hrem_addr, hrem_sz]
  sep_run

set_option maxHeartbeats 600000 in
theorem tbBuildCand_meets {w : ℕ} {p : Program}
    {f incP compP emitCandP Kinc Kcomp : ℕ}
    (hp : p.procs[f]? = some (tbBuildCand incP compP emitCandP))
    (hinc : Meets w p incP ((incBuildSpec w).withCost fun x _ => Kinc * (x.1.size + 1)))
    (hcomp : Meets w p compP ((compOffSpec w).withCost fun x _ => Kcomp * (x.1.size + 1)))
    (hemit : Meets w p emitCandP ((tbEmitCandSpec w).withCost fun s _ =>
      120 * s.J.m + (60 * s.degBound + 80) * start s.N s.c + 145 * s.c +
        60 * (s.X.length * s.X.length) + 80 * s.X.length + 250)) :
    Meets w p f ((tbBuildCandSpec w).withCost fun s _ =>
      (Kinc + Kcomp + 400) * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length)) := by
  sep_enter s with hJ hPsub hMlen hMiff hdeg hXsub hjFit hspFit hw4
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set n := s.J.n
  wr_set m := s.J.m
  wr_set mCap := torsoCandCap m s.degBound s.X.length
  wr_set spIncJ := n + 1 + (m + m) + (m + m)
  wr_set spComp := n + (n + 1) + (m + m) + n + n + 1
  wr_set spCand := 2 + (mCap + mCap)
  have hsp_eq : (spIncJ + spComp) + spCand + s.r = spIncJ + (spComp + (spCand + s.r)) := by wr_omega
  have hJ_enc_len0 : s.J.encode.length = 2 + 2 * m := tb_graph_encode_len s.J
  rw [hsp_eq]
  sep_apply list_encode_eq jPtr s.J
  sep_step with hn_eq; subst hn_eq -- n := mem[jPtr]
  sep_step with hm_eq; subst hm_eq -- m := mem[jPtr + 1]
  sep_apply (list_encode_eq jPtr s.J).symm
  sep_step from (s.J, spComp + (spCand + s.r)) with hh1_eq -- incP
  subst hh1_eq
  have hh1_a : h + n + 1 + (m + m) + (m + m) = h + spIncJ := by dsimp [spIncJ]; wr_omega
  rw [hh1_a]
  sep_apply Wram.incAssn_eq h (h + n + 1) (h + n + 1 + (m + m)) s.J
  sep_step from (s.J, s.markP, spCand + s.r) -- compP
  sep_apply (Wram.incAssn_eq h (h + n + 1) (h + n + 1 + (m + m)) s.J).symm
  sep_apply (show compOffAssn (h + spIncJ) s.J (markSet s.markP) c =
      ⨆ (L : List ℕ) (N : ℕ → List ℕ),
        ⌜IsCompOff s.J (markSet s.markP) c L N ∧ start N c ≤ m + m⌝ *
        Assn.list (h + spIncJ) L *
        Assn.adj (h + spIncJ + n) (h + spIncJ + n + n + 1) c N *
        Assn.block (h + spIncJ + n + (c + 1)) (n - c) *
        Assn.block (h + spIncJ + n + n + 1 + start N c) (m + m - start N c) from rfl)
  have hO : IsCompOff s.J (markSet s.markP) c L N := by assumption
  have hst_le : start N c ≤ m + m := by assumption
  have hdegN : ∀ k < c, (N k).length ≤ s.degBound := compOff_nbr_length_le hPsub hMlen hMiff hdeg hO
  sep_step with hgCand_eq; subst hgCand_eq
  have hgCand_a : h + spIncJ + n + (n + 1) + (m + m) + n + n + 1 = h + spIncJ + spComp := by
    dsimp [spComp]; wr_omega
  rw [hgCand_a]
  sep_apply Assn.tank_take (h + spIncJ + spComp) spCand s.r
  sep_apply Assn.list_le_block (a := h + spIncJ + spComp) (List.length_replicate (n := spCand) (a := 0))
  wr_set eIn : TbEmitCandInput := ⟨s.J, s.P, s.markP, s.X, N, c, s.degBound⟩
  have heIn_fit : h + spIncJ + spComp +
      (2 + (torsoCandCap eIn.J.m eIn.degBound eIn.X.length + torsoCandCap eIn.J.m eIn.degBound eIn.X.length)) < 2 ^ w := by
    dsimp [eIn, spCand, mCap, m] at hspFit ⊢; wr_omega
  sep_step from eIn with hGc_m_le hGc_n -- emitCandP
  wr_set Gc := torsoCandGraph s.J s.markP N c s.X
  have hGc_val : Gc.IsValid := torsoCandGraph_isValid hJ hPsub hO hXsub
  sep_apply tb_incAssn_le_block h hJ
  have hcomp_re :
      Assn.list (h + spIncJ) L *
      Assn.adj (h + spIncJ + n) (h + spIncJ + n + n + 1) c N *
      Assn.block (h + spIncJ + n + (c + 1)) (n - c) *
      Assn.block (h + spIncJ + n + n + 1 + start N c) (m + m - start N c) ≤
      Assn.block (h + spIncJ) (n + (n + 1) + (m + m)) := by
    have hL := Assn.list_le_block (a := h + spIncJ) hO.1
    rw [Assn.adj]
    have hOff := Assn.list_le_block (a := h + spIncJ + n) (length_offsets c N)
    have hTgt := Assn.list_le_block (a := h + spIncJ + n + n + 1) (length_targets c N)
    have hc_le : c ≤ n := hO.2.1
    calc _ ≤ Assn.block (h + spIncJ) n *
            (Assn.block (h + spIncJ + n) (c + 1) * Assn.block (h + spIncJ + n + n + 1) (start N c)) *
            Assn.block (h + spIncJ + n + (c + 1)) (n - c) *
            Assn.block (h + spIncJ + n + n + 1 + start N c) (m + m - start N c) :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le hL (Assn.mul_le_mul_of_le hOff hTgt)) le_rfl) le_rfl
      _ = Assn.block (h + spIncJ) n *
            (Assn.block (h + spIncJ + n) (c + 1) * Assn.block (h + spIncJ + n + (c + 1)) (n - c)) *
            (Assn.block (h + spIncJ + n + n + 1) (start N c) *
              Assn.block (h + spIncJ + n + n + 1 + start N c) (m + m - start N c)) := by ac_rfl
      _ = Assn.block (h + spIncJ) (n + (n + 1) + (m + m)) := by
          have hb1 : Assn.block (h + spIncJ + n) (c + 1) *
              Assn.block (h + spIncJ + n + (c + 1)) (n - c) =
              Assn.block (h + spIncJ + n) (n + 1) := by
            rw [tb_block_add_eq (by wr_omega)]; congr 1; wr_omega
          have hb2 : Assn.block (h + spIncJ + n + n + 1) (start N c) *
              Assn.block (h + spIncJ + n + n + 1 + start N c) (m + m - start N c) =
              Assn.block (h + spIncJ + n + n + 1) (m + m) := by
            rw [tb_block_add_eq (by wr_omega)]; congr 1; wr_omega
          rw [hb1, hb2, tb_block_add_eq (by wr_omega), tb_block_add_eq (by wr_omega)]
  sep_apply hcomp_re
  sep_apply tb_merge2 (a := h) (b := h + spIncJ)
    (k1 := spIncJ) (k2 := n + (n + 1) + (m + m)) (k3 := spIncJ + (n + (n + 1) + (m + m))) rfl rfl
  sep_apply tb_merge2 (a := h) (b := h + spIncJ + n + n + 1 + (m + m))
    (k1 := spIncJ + (n + (n + 1) + (m + m))) (k2 := n + n + 1) (k3 := spIncJ + spComp)
    (by wr_omega) (by dsimp [spComp]; wr_omega)
  have hgc_a2 : h + spIncJ + spComp = h + (spIncJ + spComp) := by wr_omega
  rw [hgc_a2]
  have hGc_ex : ∃ (c : ℕ) (L : List ℕ) (N : ℕ → List ℕ),
      IsCompOff s.J (markSet s.markP) c L N ∧ Gc = torsoCandGraph s.J s.markP N c s.X :=
    ⟨c, L, N, hO, rfl⟩
  sep_run
  have hS_def : (s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length =
      s.degBound * (n + m + 1) + (n + m + 1) + s.X.length * s.X.length := by
    simp [Graph.size, n, m]; ring
  have hKinc_j : Kinc * (s.J.size + 1) ≤
      Kinc * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length) :=
    Nat.mul_le_mul_left Kinc (by wr_nlinarith)
  have hKcomp_j : Kcomp * (s.J.size + 1) ≤
      Kcomp * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length) :=
    Nat.mul_le_mul_left Kcomp (by wr_nlinarith)
  have hcc_le : (60 * s.degBound + 80) * start N c ≤ (120 * s.degBound + 160) * m := by
    have := Nat.mul_le_mul_left (60 * s.degBound + 80) hst_le; wr_linarith
  have hj_le : (120 * s.degBound + 160) * m ≤ 120 * (s.degBound * (n + m + 1)) + 160 * m := by
    wr_nlinarith
  have hc_le_n : c ≤ n := hO.2.1
  have hX_lin : s.X.length ≤ s.X.length * s.X.length + 1 := by wr_nlinarith
  have h1 : (Kinc + Kcomp + 400) * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length) =
      Kinc * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length) +
      Kcomp * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length) +
      400 * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length) := by ring
  dsimp only [eIn] at *
  rw [h1]
  clear * - hS_def hKinc_j hKcomp_j hcc_le hj_le hc_le_n hX_lin
  wr_omega

theorem tbShadowAndCopy_meets {w : ℕ} {p : Program}
    {f incP shadP copyP Kinc : ℕ}
    (hp : p.procs[f]? = some (tbShadowAndCopy incP shadP copyP))
    (hinc : Meets w p incP ((incBuildSpec w).withCost fun x _ => Kinc * (x.1.size + 1)))
    (hshad : Meets w p shadP ((simpleShadowSpec w).withCost fun x _ => simpleShadowCost x.1.n x.1.m))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((tbShadowAndCopySpec w).withCost fun x _ =>
      (Kinc + 300) * (x.1.size + 1) + 100) := by
  sep_enter ⟨Gc, mCap, r⟩ with hGc hGcm hGfit hOfit hIfit hw4
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set spIncC := Gc.n + 1 + (mCap + mCap) + (mCap + mCap)
  wr_set spShad := 2 + (mCap + mCap) + mCap + Gc.n
  wr_set spIncGc := Gc.n + 1 + (Gc.m + Gc.m) + (Gc.m + Gc.m)
  wr_set spShadGc := 1 + 1 + (Gc.m + Gc.m) + Gc.m + Gc.n
  wr_set spRem := spIncC + spShad - spIncGc - spShadGc
  have hsp_rem_ge : spIncGc + spShadGc ≤ spIncC + spShad := by
    dsimp [spIncGc, spShadGc, spIncC, spShad]; wr_omega
  have htk2 : spIncC + spShad + r = spIncGc + (spShadGc + (spRem + r)) := by wr_omega
  have hGc_enc_len0 : Gc.encode.length = 2 + 2 * Gc.m := tb_graph_encode_len Gc
  rw [htk2]
  sep_step from (Gc, spShadGc + (spRem + r)) with hh2_eq -- incP on Gc
  subst hh2_eq
  have hh2_a : incC + Gc.n + 1 + (Gc.m + Gc.m) + (Gc.m + Gc.m) = incC + spIncGc := by
    dsimp [spIncGc]; wr_omega
  rw [hh2_a]
  sep_step from (Gc, spRem + r) -- shadP on Gc
  sep_apply (show simpleShadowAssn (incC + spIncGc) Gc =
      ⨆ (G' : Graph) (origE : List ℕ),
        ⌜IsSimpleShadow Gc G' origE ∧ G'.m ≤ Gc.m⌝ *
        Assn.list (incC + spIncGc) G'.encode *
        Assn.block (incC + spIncGc + 1 + 1 + (G'.m + G'.m)) (Gc.m + Gc.m - (G'.m + G'.m)) *
        Assn.list (incC + spIncGc + 1 + 1 + (Gc.m + Gc.m)) origE *
        Assn.block (incC + spIncGc + 1 + 1 + (Gc.m + Gc.m) + G'.m) (Gc.m - G'.m) *
        Assn.block (incC + spIncGc + 1 + 1 + (Gc.m + Gc.m) + Gc.m) Gc.n from rfl)
  have hsh : IsSimpleShadow Gc G' origE := by assumption
  have hG'm_le : G'.m ≤ Gc.m := by assumption
  sep_apply list_encode_eq (incC + spIncGc) G'
  sep_step -- mOut := mem[h2 + 1]
  sep_apply (list_encode_eq (incC + spIncGc) G').symm
  have hG'enc_len : G'.encode.length = 2 + 2 * G'.m := tb_graph_encode_len G'
  have hout_sp : 2 + 2 * mCap = G'.encode.length + (2 + 2 * mCap - G'.encode.length) := by wr_omega
  rw [hout_sp]
  sep_apply tb_block_split outPtr G'.encode.length (2 + 2 * mCap - G'.encode.length)
  sep_apply tb_list_of_block outPtr G'.encode.length
  have hbuf_out : buf.length = G'.encode.length := by assumption
  sep_step from (G'.encode, buf) -- copyP
  sep_apply tb_incAssn_le_block incC hGc
  sep_apply Assn.list_le_block (a := incC + spIncGc) (tb_graph_encode_len G')
  sep_apply Assn.list_le_block (a := incC + spIncGc + 1 + 1 + (Gc.m + Gc.m)) hsh.2.2.2.1
  sep_apply Assn.tank_take (incC + spIncGc + spShadGc) spRem r
  sep_apply Assn.list_le_block (a := incC + spIncGc + spShadGc) (List.length_replicate (n := spRem) (a := 0))
  sep_apply tb_merge2 (a := incC) (b := incC + spIncGc)
    (k1 := spIncGc) (k2 := 2 + 2 * G'.m) (k3 := spIncGc + (2 + 2 * G'.m)) rfl rfl
  sep_apply tb_merge2 (a := incC) (b := incC + spIncGc + 1 + 1 + (G'.m + G'.m))
    (k1 := spIncGc + (2 + 2 * G'.m)) (k2 := Gc.m + Gc.m - (G'.m + G'.m))
    (k3 := spIncGc + (2 + 2 * Gc.m)) (by wr_omega) (by wr_omega)
  sep_apply tb_merge2 (a := incC) (b := incC + spIncGc + 1 + 1 + (Gc.m + Gc.m))
    (k1 := spIncGc + (2 + 2 * Gc.m)) (k2 := G'.m) (k3 := spIncGc + (2 + 2 * Gc.m) + G'.m) (by wr_omega) rfl
  sep_apply tb_merge2 (a := incC) (b := incC + spIncGc + 1 + 1 + (Gc.m + Gc.m) + G'.m)
    (k1 := spIncGc + (2 + 2 * Gc.m) + G'.m) (k2 := Gc.m - G'.m)
    (k3 := spIncGc + (2 + 2 * Gc.m) + Gc.m) (by wr_omega) (by wr_omega)
  sep_apply tb_merge2 (a := incC) (b := incC + spIncGc + 1 + 1 + (Gc.m + Gc.m) + Gc.m)
    (k1 := spIncGc + (2 + 2 * Gc.m) + Gc.m) (k2 := Gc.n)
    (k3 := spIncGc + spShadGc) (by wr_omega) (by dsimp [spShadGc]; wr_omega)
  sep_apply tb_merge2 (a := incC) (b := incC + spIncGc + spShadGc)
    (k1 := spIncGc + spShadGc) (k2 := spRem) (k3 := spIncC + spShad)
    (by wr_omega) (by wr_omega)
  have htk_a : incC + spIncGc + spShadGc + spRem = incC + spIncC + spShad := by wr_omega
  rw [htk_a]
  have hsh_ex : ∃ origE, IsSimpleShadow Gc G' origE := ⟨origE, hsh⟩
  sep_run
  unfold simpleShadowCost
  have hsz : Gc.size = Gc.n + Gc.m := rfl
  have h1 : (Kinc + 300) * (Gc.size + 1) = Kinc * (Gc.size + 1) + 300 * (Gc.size + 1) := by ring
  rw [hG'enc_len, h1]
  clear * - hG'm_le hsz
  wr_omega

set_option maxHeartbeats 800000 in
theorem buildTorsoEdges_meets {w : ℕ} {p : Program}
    {f candP shadCopyP Kinc Kcomp : ℕ}
    (hp : p.procs[f]? = some (buildTorsoEdges candP shadCopyP))
    (hcand : Meets w p candP ((tbBuildCandSpec w).withCost fun s _ =>
      (Kinc + Kcomp + 400) * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length)))
    (hsc : Meets w p shadCopyP ((tbShadowAndCopySpec w).withCost fun x _ =>
      (Kinc + 300) * (x.1.size + 1) + 100)) :
    Meets w p f ((buildTorsoEdgesSpec w).withCost fun s _ =>
      (4 * Kinc + Kcomp + 1600) * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length)) := by
  sep_enter s with hJ hPsub hMlen hMiff hdeg hXsub hjFit houtFit hspFit hw4
  wr_set n := s.J.n
  wr_set m := s.J.m
  wr_set mCap := torsoCandCap m s.degBound s.X.length
  wr_set spPre := (n + 1 + (m + m) + (m + m)) + (n + (n + 1) + (m + m) + n + n + 1)
  wr_set spCand := 2 + (mCap + mCap)
  wr_set spIncC := n + 1 + (mCap + mCap) + (mCap + mCap)
  wr_set spShad := 2 + (mCap + mCap) + mCap + n
  wr_set sp := torsoBuildSpace n m s.degBound s.X.length
  have hsp_eq : sp + s.r = spPre + spCand + (spIncC + spShad + s.r) := by
    unfold sp torsoBuildSpace; dsimp [spPre, spCand, spIncC, spShad, mCap]; wr_omega
  have hmCap_def : mCap = m + s.degBound * (m + m) + s.X.length * s.X.length := rfl
  have hmCap_fit : m + s.degBound * (m + m) + s.X.length * s.X.length < 2 ^ w := by
    dsimp [mCap, spCand] at houtFit; wr_omega
  have hmCap_fit' : s.J.m + s.degBound * (s.J.m + s.J.m) + s.X.length * s.X.length < 2 ^ w := hmCap_fit
  have hsp_fit_split : h + spPre + spCand + (spIncC + spShad + s.r) < 2 ^ w := by wr_omega
  have hsp_fit_cand : h + spPre + 2 + (m + s.degBound * (m + m) + s.X.length * s.X.length) +
      (m + s.degBound * (m + m) + s.X.length * s.X.length) < 2 ^ w := by
    dsimp [spCand] at hsp_fit_split; wr_omega
  have hsp_fit_cand' : h + spPre + 2 +
      (s.J.m + s.degBound * (s.J.m + s.J.m) + s.X.length * s.X.length) +
      (s.J.m + s.degBound * (s.J.m + s.J.m) + s.X.length * s.X.length) < 2 ^ w := hsp_fit_cand
  rw [hsp_eq]
  sep_apply list_encode_eq jPtr s.J
  sep_step with hn_eq; subst hn_eq -- n
  sep_step with hm_eq; subst hm_eq -- m
  sep_step with hmCap_eq; subst hmCap_eq -- mCap
  sep_apply (list_encode_eq jPtr s.J).symm
  sep_step from { s with r := spIncC + spShad + s.r } with hGc_m_le hGc_ex hGc_val hGc_n -- candP
  rcases hGc_ex with ⟨c, L, N, hO, hGc_eq⟩
  sep_step with hgC_eq; subst hgC_eq -- gCand
  have hgC_a : h + (n + 1 + m + m + m + m) + (n + n + 1 + m + m + n + n + 1) = h + spPre := by
    dsimp [spPre]; wr_omega
  rw [hgC_a]
  sep_step with hincC_eq; subst hincC_eq -- incC
  have hincC_a : h + spPre + 2 +
      (m + s.degBound * (m + m) + s.X.length * s.X.length) +
      (m + s.degBound * (m + m) + s.X.length * s.X.length) = h + spPre + spCand := by
    dsimp [spCand, mCap, torsoCandCap]; wr_omega
  rw [hincC_a]
  have hGc_enc_len : Gc.encode.length = 2 + 2 * Gc.m := tb_graph_encode_len Gc
  have hGc_enc_fit : h + spPre + Gc.encode.length < 2 ^ w := by
    dsimp [spCand, mCap, m] at hsp_fit_split ⊢; wr_omega
  sep_step from (Gc, mCap, s.r) with _ hG'm_le hsh_ex -- shadCopyP
  obtain ⟨origE, hsh⟩ := hsh_ex
  sep_apply Assn.list_le_block (a := h + spPre) hGc_enc_len
  sep_apply tb_merge2 (a := h) (b := h + spPre)
    (k1 := spPre) (k2 := 2 + 2 * Gc.m) (k3 := spPre + (2 + 2 * Gc.m)) rfl rfl
  sep_apply tb_merge2 (a := h) (b := h + spPre + Gc.encode.length)
    (k1 := spPre + (2 + 2 * Gc.m)) (k2 := spCand - Gc.encode.length)
    (k3 := spPre + spCand) (by wr_omega) (by dsimp [spCand, mCap, m, torsoCandCap] at hGc_m_le ⊢; wr_omega)
  sep_apply tb_merge2 (a := h) (b := h + spPre + spCand)
    (k1 := spPre + spCand) (k2 := spIncC + spShad) (k3 := sp)
    (by wr_omega) (by unfold sp torsoBuildSpace; dsimp [spPre, spCand, spIncC, spShad, mCap]; wr_omega)
  have htk_a : h + spPre + spCand + (Gc.n + 1 + (mCap + mCap) + (mCap + mCap)) +
      (2 + (mCap + mCap) + mCap + Gc.n) = h + sp := by
    unfold sp torsoBuildSpace; dsimp [spPre, spCand, mCap, n, m] at hGc_n ⊢; wr_omega
  rw [htk_a]
  obtain ⟨hFs, hFn, hFnd, hFne, hFadj⟩ :=
    torsoCandGraph_shadow_correct hJ hPsub hMlen hMiff hO hXsub (hGc_eq ▸ hsh)
  sep_run
  have hmCap_le : mCap ≤ 2 * (s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length := by
    have hsz : s.J.size = n + m := rfl
    have hmc : mCap = m + s.degBound * (m + m) + s.X.length * s.X.length := rfl
    clear * - hsz hmc; wr_nlinarith
  have hGc_sz : Gc.size + 1 ≤ 3 * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length) := by
    have hszJ : s.J.size = n + m := rfl
    have hszC : Gc.size = n + Gc.m := by dsimp [Graph.size, n]; wr_omega
    clear * - hszJ hszC hGc_m_le hmCap_le; wr_nlinarith
  have hKinc_gc : (Kinc + 300) * (Gc.size + 1) ≤
      3 * (Kinc + 300) * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length) := by
    have := Nat.mul_le_mul_left (Kinc + 300) hGc_sz; wr_linarith
  have hpos : 1 ≤ (s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length := by wr_nlinarith
  have h1 : (4 * Kinc + Kcomp + 1600) * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length) =
      (Kinc + Kcomp + 400) * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length) +
      3 * (Kinc + 300) * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length) +
      300 * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length) := by ring
  clear * - hKinc_gc h1 hpos
  wr_omega

/-! ## Part 3: Linear-time query-edge membership tester `markQueryEdgesInF` -/

/-- Stamp all neighbours of vertex `u` in `F_graph` with `u + 1`. -/
wram_def mqStampF (oF, nbF, u, stamp) {
  lo := mem[oF + u]
  hi := mem[oF + u + 1]
  len := hi - lo
  d := 0
  while d < len {
    v := mem[nbF + lo + d]
    mem[stamp + v] := u + 1
    d := d + 1
    v := 0
  }
  return 0
}

/-- Specification of `mqStampF`. -/
def mqStampFSpec (w : ℕ) : Spec (Graph × ℕ × List ℕ) where
  pre := fun (F_graph, u, stamp) args => ⨆ (oF : ℕ) (nbF : ℕ) (stP : ℕ),
    ⌜args = [oF, nbF, u, stP] ∧ F_graph.IsValid ∧ u < F_graph.n ∧
      stamp.length = F_graph.n ∧ u + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.adj oF nbF F_graph.n (incNbrList F_graph) *
    Assn.list stP stamp
  post := fun (F_graph, u, stamp) args ret => ⨆ (oF : ℕ) (nbF : ℕ) (stP : ℕ) (stamp' : List ℕ),
    ⌜args = [oF, nbF, u, stP] ∧ ret = 0 ∧ stamp'.length = F_graph.n ∧
      (∀ v < F_graph.n, stamp'.getD v 0 = u + 1 ↔
        v ∈ incNbrList F_graph u ∨ stamp.getD v 0 = u + 1) ∧
      (∀ v < F_graph.n, stamp'.getD v 0 ≤ max (stamp.getD v 0) (u + 1))⌝ *
    Assn.adj oF nbF F_graph.n (incNbrList F_graph) *
    Assn.list stP stamp'

theorem mqStampF_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some mqStampF) :
    Meets w p f ((mqStampFSpec w).withCost fun x _ => 50 * (incNbrList x.1 x.2.1).length + 45) := by
  sep_enter ⟨F_graph, u, stamp⟩ with hF hu hstLen hu1Fit hw1
  sep_apply (adj_eq oF nbF F_graph.n (incNbrList F_graph)).symm
  have hlo_len := length_offsets F_graph.n (incNbrList F_graph)
  have hlo_get : (offsets F_graph.n (incNbrList F_graph))[u]'(by wr_omega) = start (incNbrList F_graph) u := by
    rw [← tb_getD_lt (by wr_omega)]; exact offsets_getD _ (by wr_omega)
  have hhi_get : (offsets F_graph.n (incNbrList F_graph))[u + 1]'(by wr_omega) = start (incNbrList F_graph) (u + 1) := by
    rw [← tb_getD_lt (by wr_omega)]; exact offsets_getD _ (by wr_omega)
  wr_set lo := start (incNbrList F_graph) u
  wr_set hi := start (incNbrList F_graph) (u + 1)
  wr_set nbrs := incNbrList F_graph u
  have hdiff : hi - lo = nbrs.length := by dsimp [lo, hi, nbrs]; rw [start_succ]; wr_omega
  sep_step with hlo_eq; rw [hlo_get] at hlo_eq; subst hlo_eq -- lo
  sep_step with hhi_eq; rw [hhi_get] at hhi_eq; subst hhi_eq -- hi
  sep_step; rw [hdiff] -- len
  sep_step -- d := 0
  sep_while (fun st : ℕ × List ℕ =>
      ⟨[oF, nbF, u, stP, lo, hi, nbrs.length, st.1, 0],
        st.1 ≤ nbrs.length ∧ st.2.length = F_graph.n ∧
          (∀ v < F_graph.n, st.2.getD v 0 = u + 1 ↔
            v ∈ nbrs.take st.1 ∨ stamp.getD v 0 = u + 1) ∧
          (∀ v < F_graph.n, st.2.getD v 0 ≤ max (stamp.getD v 0) (u + 1)),
        45 * (nbrs.length - st.1) + 15,
        [Assn.list oF (offsets F_graph.n (incNbrList F_graph)),
         Assn.list nbF (targets F_graph.n (incNbrList F_graph)),
         Assn.list stP st.2]⟩)
    (fun st => nbrs.length - st.1)
    from (0, stamp) with ⟨d, st⟩
  · have hd_lt : d < nbrs.length := hcond
    have hlt_tgt : lo + d < (targets F_graph.n (incNbrList F_graph)).length := by
      rw [length_targets]
      have hmo : start (incNbrList F_graph) (u + 1) ≤ start (incNbrList F_graph) F_graph.n :=
        start_mono (incNbrList F_graph) (Nat.succ_le_of_lt hu)
      rw [start_succ] at hmo
      change start (incNbrList F_graph) u + d < start (incNbrList F_graph) F_graph.n
      change d < (incNbrList F_graph u).length at hd_lt
      wr_omega
    have hv_eq : (targets F_graph.n (incNbrList F_graph))[lo + d]'hlt_tgt = nbrs[d]'hd_lt := by
      rw [← tb_getD_lt hlt_tgt, targets_getD_eq hu hd_lt, tb_getD_lt hd_lt]
    have hv_lt : nbrs[d]'hd_lt < F_graph.n := by
      have hmem : nbrs[d]'hd_lt ∈ incNbrList F_graph u := List.getElem_mem hd_lt
      rcases mem_incNbrList_iff.mp hmem with ⟨e, he, hJ⟩
      have hev := hF e he
      rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩ <;> wr_omega
    sep_step with hv_s; rw [hv_eq] at hv_s; subst hv_s -- v
    sep_step -- mem[stamp + v] := u + 1
    sep_step -- d := d + 1
    sep_step -- v := 0 (auto-closes `SE.loopPost` existential!)
    · intro v hv
      by_cases hveq : v = nbrs[d]'hd_lt
      · subst hveq
        rw [tb_getD_lt (by simp [hinv_1]; wr_omega), List.getElem_set_self]
        simp only [true_iff]
        left
        rw [List.take_add_one, List.getElem?_eq_getElem hd_lt, Option.toList_some,
          List.mem_append, List.mem_singleton]
        right; rfl
      · rw [tb_getD_lt (by simp [hinv_1]; wr_omega), List.getElem_set_ne (by wr_omega),
          ← tb_getD_lt (by wr_omega : v < st.length), hinv_2 v hv,
          List.take_add_one, List.getElem?_eq_getElem hd_lt, Option.toList_some,
          List.mem_append, List.mem_singleton]
        tauto
    · intro v hv
      by_cases hveq : v = nbrs[d]'hd_lt
      · subst hveq
        rw [tb_getD_lt (by simp [hinv_1]; wr_omega), List.getElem_set_self]; wr_omega
      · rw [tb_getD_lt (by simp [hinv_1]; wr_omega), List.getElem_set_ne (by wr_omega),
          ← tb_getD_lt (by wr_omega : v < st.length)]
        exact hinv_3 v hv
  · have hd_eq : d = nbrs.length := by wr_omega
    subst hd_eq
    rw [List.take_length] at hinv_2
    sep_apply adj_eq oF nbF F_graph.n (incNbrList F_graph)
    sep_run

/-- Scan all incident query edges at vertex `u` in `G_q`, setting `inF[eid] := 1` whenever
`stamp[v] == u + 1`. -/
wram_def mqScanQ (oQ, nbQ, ebQ, u, stamp, inF) {
  lo := mem[oQ + u]
  hi := mem[oQ + u + 1]
  len := hi - lo
  d := 0
  while d < len {
    v := mem[nbQ + lo + d]
    sv := mem[stamp + v]
    if sv == u + 1 {
      eid := mem[ebQ + lo + d]
      mem[inF + eid] := 1
      eid := 0
    }
    d := d + 1
    v := 0
    sv := 0
  }
  return 0
}

/-- Specification of `mqScanQ`. -/
def mqScanQSpec (w : ℕ) : Spec (Graph × ℕ × List ℕ × List ℕ) where
  pre := fun (Gq, u, stamp, inF) args => ⨆ (oQ : ℕ) (nbQ : ℕ) (ebQ : ℕ) (stP : ℕ) (inFP : ℕ),
    ⌜args = [oQ, nbQ, ebQ, u, stP, inFP] ∧ Gq.IsValid ∧ u < Gq.n ∧
      stamp.length = Gq.n ∧ inF.length = Gq.m ∧ u + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    incAssn oQ nbQ ebQ Gq * Assn.list stP stamp * Assn.list inFP inF
  post := fun (Gq, u, stamp, inF) args ret => ⨆ (oQ : ℕ) (nbQ : ℕ) (ebQ : ℕ) (stP : ℕ) (inFP : ℕ)
      (inF' : List ℕ),
    ⌜args = [oQ, nbQ, ebQ, u, stP, inFP] ∧ ret = 0 ∧ inF'.length = Gq.m ∧
      (∀ eid < Gq.m, inF'.getD eid 0 ≠ 0 ↔
        inF.getD eid 0 ≠ 0 ∨
        ∃ d, d < (incNbrList Gq u).length ∧
          (incEidList Gq u).getD d 0 = eid ∧ stamp.getD ((incNbrList Gq u).getD d 0) 0 = u + 1)⌝ *
    incAssn oQ nbQ ebQ Gq * Assn.list stP stamp * Assn.list inFP inF'

private lemma tb_incEidList_lt {G : Graph} {u d : ℕ} (hd : d < (incEidList G u).length) :
    (incEidList G u)[d]'hd < G.m := by
  have hmem : (incEidList G u)[d]'hd ∈ incEidList G u := List.getElem_mem hd
  simp only [incEidList, List.mem_map, Prod.exists] at hmem
  rcases hmem with ⟨v, eid, hinc, rfl⟩
  exact (mem_incidences_iff.mp hinc).1

theorem mqScanQ_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some mqScanQ) :
    Meets w p f ((mqScanQSpec w).withCost fun x _ => 95 * (incNbrList x.1 x.2.1).length + 45) := by
  sep_enter ⟨Gq, u, stamp, inF⟩ with hGq hu hstLen hinLen hu1Fit hw1
  sep_apply Wram.incAssn_eq oQ nbQ ebQ Gq
  sep_apply (adj_eq oQ nbQ Gq.n (incNbrList Gq)).symm
  have hlo_len := length_offsets Gq.n (incNbrList Gq)
  have hlo_get : (offsets Gq.n (incNbrList Gq))[u]'(by wr_omega) = start (incNbrList Gq) u := by
    rw [← tb_getD_lt (by wr_omega)]; exact offsets_getD _ (by wr_omega)
  have hhi_get : (offsets Gq.n (incNbrList Gq))[u + 1]'(by wr_omega) = start (incNbrList Gq) (u + 1) := by
    rw [← tb_getD_lt (by wr_omega)]; exact offsets_getD _ (by wr_omega)
  wr_set lo := start (incNbrList Gq) u
  wr_set hi := start (incNbrList Gq) (u + 1)
  wr_set nbrs := incNbrList Gq u
  wr_set eids := incEidList Gq u
  have heids_len : eids.length = nbrs.length := by rw [length_incEidList, length_incNbrList]
  have hdiff : hi - lo = nbrs.length := by dsimp [lo, hi, nbrs]; rw [start_succ]; wr_omega
  sep_step with hlo_eq; rw [hlo_get] at hlo_eq; subst hlo_eq -- lo
  sep_step with hhi_eq; rw [hhi_get] at hhi_eq; subst hhi_eq -- hi
  sep_step; rw [hdiff] -- len
  sep_step -- d := 0
  sep_while (fun st : ℕ × List ℕ =>
      ⟨[oQ, nbQ, ebQ, u, stP, inFP, lo, hi, nbrs.length, st.1, 0, 0, 0],
        st.1 ≤ nbrs.length ∧ st.2.length = Gq.m ∧
          (∀ eid < Gq.m, st.2.getD eid 0 ≠ 0 ↔
            inF.getD eid 0 ≠ 0 ∨
            ∃ k, k < st.1 ∧ eids.getD k 0 = eid ∧ stamp.getD (nbrs.getD k 0) 0 = u + 1),
        90 * (nbrs.length - st.1) + 15,
        [Assn.list oQ (offsets Gq.n (incNbrList Gq)),
         Assn.list nbQ (targets Gq.n (incNbrList Gq)),
         Assn.list ebQ (targets Gq.n (incEidList Gq)),
         Assn.list stP stamp,
         Assn.list inFP st.2]⟩)
    (fun st => nbrs.length - st.1)
    from (0, inF) with ⟨d, cur⟩
  · have hd_lt : d < nbrs.length := hcond
    have hmoQ : start (incNbrList Gq) u + (incNbrList Gq u).length ≤ start (incNbrList Gq) Gq.n := by
      have := start_mono (incNbrList Gq) (Nat.succ_le_of_lt hu); rwa [start_succ] at this
    have hlt_tgt : lo + d < (targets Gq.n (incNbrList Gq)).length := by
      rw [length_targets]
      change start (incNbrList Gq) u + d < start (incNbrList Gq) Gq.n
      change d < (incNbrList Gq u).length at hd_lt; wr_omega
    have hlt_etgt : lo + d < (targets Gq.n (incEidList Gq)).length := by
      rw [length_targets, Wram.start_incEidList_eq]
      change start (incNbrList Gq) u + d < start (incNbrList Gq) Gq.n
      change d < (incNbrList Gq u).length at hd_lt; wr_omega
    have hv_eq : (targets Gq.n (incNbrList Gq))[lo + d]'hlt_tgt = nbrs[d]'hd_lt := by
      rw [← tb_getD_lt hlt_tgt, targets_getD_eq hu hd_lt, tb_getD_lt hd_lt]
    have heid_eq : (targets Gq.n (incEidList Gq))[lo + d]'hlt_etgt = eids[d]'(by wr_omega) := by
      rw [← tb_getD_lt hlt_etgt]
      have hd_e : d < (incEidList Gq u).length := by rw [← show eids.length = (incEidList Gq u).length from rfl]; wr_omega
      have h1 := targets_getD_eq (N := incEidList Gq) hu hd_e
      rw [Wram.start_incEidList_eq] at h1
      change (targets Gq.n (incEidList Gq)).getD (lo + d) 0 = eids.getD d 0 at h1
      rw [h1, tb_getD_lt (by wr_omega)]
    have hv_lt : nbrs[d]'hd_lt < Gq.n := by
      rcases mem_incNbrList_iff.mp (List.getElem_mem hd_lt) with ⟨e, he, hJ⟩
      have hev := hGq e he
      rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩ <;> wr_omega
    have heid_lt : eids[d]'(by wr_omega) < Gq.m :=
      tb_incEidList_lt (by rw [← show eids.length = (incEidList Gq u).length from rfl]; wr_omega)
    sep_step with hv_s; rw [hv_eq] at hv_s; subst hv_s -- v
    sep_step with hsv_s; subst hsv_s -- sv := mem[stamp + v]
    sep_step -- if sv == u + 1
    · have hlt_eb : lo + d < (targets Gq.n (incEidList Gq)).length := by
        rw [Wram.length_targets_incEidList hGq]
        rw [length_targets, Wram.start_incNbrList_eq hGq] at hlt_tgt; exact hlt_tgt
      sep_step -- seq_assoc
      sep_step with heid_s; rw [heid_eq] at heid_s; subst heid_s -- eid
      sep_step -- mem[inF + eid] := 1
      sep_step -- eid := 0
      sep_step -- d := d + 1
      sep_step; sep_step; sep_step -- v := 0; sv := 0 (auto-closes `SE.loopPost`)
      intro eid heid
      by_cases heq : eid = eids[d]'(by wr_omega)
      · rw [heq, tb_getD_lt (by simp [hinv_1]; wr_omega), List.getElem_set_self]
        simp only [ne_eq, one_ne_zero, not_false_eq_true, true_iff]
        right
        refine ⟨d, by wr_omega, tb_getD_lt (by wr_omega), ?_⟩
        rw [tb_getD_lt hd_lt, tb_getD_lt (by wr_omega)]; exact hcond_1
      · rw [tb_getD_lt (by simp [hinv_1]; wr_omega), List.getElem_set_ne (by wr_omega),
          ← tb_getD_lt (by wr_omega : eid < cur.length), hinv_2 eid heid]
        constructor
        · rintro (h0 | ⟨k, hk, h1, h2⟩)
          · exact Or.inl h0
          · exact Or.inr ⟨k, by wr_omega, h1, h2⟩
        · rintro (h0 | ⟨k, hk, h1, h2⟩)
          · exact Or.inl h0
          · by_cases hkd : k = d
            · subst hkd; rw [tb_getD_lt (by wr_omega)] at h1; exact absurd h1.symm heq
            · exact Or.inr ⟨k, by wr_omega, h1, h2⟩
    · sep_step -- nop
      sep_step -- d := d + 1
      sep_step; sep_step -- v := 0; sv := 0 (auto-closes `SE.loopPost`)
      intro eid heid
      rw [hinv_2 eid heid]
      constructor
      · rintro (h0 | ⟨k, hk, h1, h2⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨k, by wr_omega, h1, h2⟩
      · rintro (h0 | ⟨k, hk, h1, h2⟩)
        · exact Or.inl h0
        · by_cases hkd : k = d
          · subst hkd
            rw [tb_getD_lt hd_lt, tb_getD_lt (by wr_omega)] at h2
            exact absurd h2 hcond_1
          · exact Or.inr ⟨k, by wr_omega, h1, h2⟩
  · have hd_eq : d = nbrs.length := by wr_omega
    subst hd_eq
    sep_apply adj_eq oQ nbQ Gq.n (incNbrList Gq)
    sep_apply (Wram.incAssn_eq oQ nbQ ebQ Gq).symm
    sep_run

/-- Scratch space (in words) for `markQueryEdgesInF`. -/
def markQuerySpace (n mF mQ : ℕ) : ℕ :=
  (n + 1 + (mF + mF) + (mF + mF)) +
  (n + 1 + (mQ + mQ) + (mQ + mQ)) + n

/-- Given simple `F_graph` at `fPtr` and valid `G_q` at `qPtr` (same `n`), fill `inF[0..mQ-1]`
with `inF[e] ≠ 0 ↔ F_graph.adj.Adj (G_q.edges[e].1) (G_q.edges[e].2)`. -/
wram_def markQueryEdgesInF (incP fillP stampFP scanQP : ℕ) (fPtr, qPtr, inFPtr, h) {
  n := mem[fPtr]
  mF := mem[fPtr + 1]
  mQ := mem[qPtr + 1]
  h1 := incP(fPtr, h)
  h2 := incP(qPtr, h1)
  tmp := fillP(inFPtr, mQ, 0)
  u := 0
  while u < n {
    t1 := stampFP(h, h + n + 1, u, h2)
    t2 := scanQP(h1, h1 + n + 1, h1 + n + 1 + mQ + mQ, u, h2, inFPtr)
    u := u + 1
    t1 := 0
    t2 := 0
  }
  return 0
}

/-- Input bundle for `markQueryEdgesInF`. -/
structure MarkQueryInput where
  F_graph : Graph
  Gq : Graph
  r : ℕ

/-- Specification of `markQueryEdgesInF`. -/
def markQueryEdgesInFSpec (w : ℕ) : Spec MarkQueryInput where
  pre := fun s args => ⨆ (fPtr : ℕ) (qPtr : ℕ) (inFPtr : ℕ) (h : ℕ),
    let sp := markQuerySpace s.F_graph.n s.F_graph.m s.Gq.m
    ⌜args = [fPtr, qPtr, inFPtr, h] ∧
      s.F_graph.IsSimple ∧ s.Gq.IsValid ∧ s.Gq.n = s.F_graph.n ∧
      fPtr + s.F_graph.encode.length < 2 ^ w ∧
      qPtr + s.Gq.encode.length < 2 ^ w ∧
      inFPtr + s.Gq.m < 2 ^ w ∧
      s.F_graph.n + 1 < 2 ^ w ∧
      h + sp + s.r < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list fPtr s.F_graph.encode *
    Assn.list qPtr s.Gq.encode *
    Assn.block inFPtr s.Gq.m *
    Assn.tank h (sp + s.r)
  post := fun s args ret => ⨆ (fPtr : ℕ) (qPtr : ℕ) (inFPtr : ℕ) (h : ℕ) (inF : List ℕ),
    let sp := markQuerySpace s.F_graph.n s.F_graph.m s.Gq.m
    ⌜args = [fPtr, qPtr, inFPtr, h] ∧ ret = 0 ∧
      inF.length = s.Gq.m ∧
      (∀ eid < s.Gq.m, inF.getD eid 0 ≠ 0 ↔
        s.F_graph.adj.Adj (s.Gq.edges.getD eid (0, 0)).1 (s.Gq.edges.getD eid (0, 0)).2)⌝ *
    Assn.list fPtr s.F_graph.encode *
    Assn.list qPtr s.Gq.encode *
    Assn.list inFPtr inF *
    Assn.block h sp * Assn.tank (h + sp) s.r

private lemma incNbr_eid_iff_joins {G : Graph} {u v eid : ℕ} (heid : eid < G.m) :
    (∃ d, d < (incNbrList G u).length ∧
      (incEidList G u).getD d 0 = eid ∧ (incNbrList G u).getD d 0 = v) ↔
    Joins (G.edges.getD eid (0, 0)) u v := by
  have hmem_pair : (∃ d, d < (incNbrList G u).length ∧
      (incEidList G u).getD d 0 = eid ∧ (incNbrList G u).getD d 0 = v) ↔
      (v, eid) ∈ incidences G u := by
    constructor
    · rintro ⟨d, hd, h1, h2⟩
      have hd' : d < (incidences G u).length := by rwa [length_incNbrList] at hd
      have hd_e : d < (incEidList G u).length := by rwa [length_incEidList]
      rw [tb_getD_lt hd_e] at h1
      rw [tb_getD_lt hd] at h2
      have h1' : ((incidences G u)[d]'hd').2 = eid := by simpa [incEidList] using h1
      have h2' : ((incidences G u)[d]'hd').1 = v := by simpa [incNbrList] using h2
      rw [← h2', ← h1']
      exact List.getElem_mem hd'
    · intro hmem
      rcases List.mem_iff_getElem.mp hmem with ⟨d, hd, hdeq⟩
      have hd' : d < (incNbrList G u).length := by rwa [length_incNbrList]
      have hd_e : d < (incEidList G u).length := by rwa [length_incEidList]
      refine ⟨d, hd', ?_, ?_⟩
      · rw [tb_getD_lt hd_e]; simp only [incEidList, List.getElem_map, hdeq]
      · rw [tb_getD_lt hd']; simp only [incNbrList, List.getElem_map, hdeq]
  rw [hmem_pair, mem_incidences_iff]
  exact ⟨fun h => h.2, fun h => ⟨heid, h⟩⟩

set_option maxHeartbeats 800000 in
theorem markQueryEdgesInF_meets {w : ℕ} {p : Program} {f incP fillP stampFP scanQP Kinc : ℕ}
    (hp : p.procs[f]? = some (markQueryEdgesInF incP fillP stampFP scanQP))
    (hinc : Meets w p incP ((incBuildSpec w).withCost fun x _ => Kinc * (x.1.size + 1)))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hstamp : Meets w p stampFP ((mqStampFSpec w).withCost fun x _ => 50 * (incNbrList x.1 x.2.1).length + 45))
    (hscan : Meets w p scanQP ((mqScanQSpec w).withCost fun x _ => 95 * (incNbrList x.1 x.2.1).length + 45)) :
    Meets w p f ((markQueryEdgesInFSpec w).withCost fun s _ =>
      (2 * Kinc + 500) * (s.F_graph.n + s.F_graph.m + s.Gq.m + 1)) := by
  sep_enter s with hFs hGq hGn hfFit hqFit hinFit hn1Fit hspFit hw4
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hFval : s.F_graph.IsValid := hFs.1
  have hf2Fit : fPtr + 1 + 1 < 2 ^ w := by have := tb_graph_encode_len s.F_graph; wr_omega
  have hq2Fit : qPtr + 1 + 1 < 2 ^ w := by have := tb_graph_encode_len s.Gq; wr_omega
  wr_set n := s.F_graph.n
  wr_set mF := s.F_graph.m
  wr_set mQ := s.Gq.m
  wr_set spF := n + 1 + (mF + mF) + (mF + mF)
  wr_set spQ := n + 1 + (mQ + mQ) + (mQ + mQ)
  wr_set sp := markQuerySpace n mF mQ
  have hsp_eq : sp + s.r = spF + (spQ + (n + s.r)) := by unfold sp markQuerySpace; dsimp [spF, spQ]; wr_omega
  rw [hsp_eq]
  sep_apply list_encode_eq fPtr s.F_graph
  sep_step with hn_eq; subst hn_eq -- n
  sep_step with hmF_eq; subst hmF_eq -- mF
  sep_apply (list_encode_eq fPtr s.F_graph).symm
  sep_apply list_encode_eq qPtr s.Gq
  sep_step with hmQ_eq; subst hmQ_eq -- mQ
  sep_apply (list_encode_eq qPtr s.Gq).symm
  sep_step from (s.F_graph, spQ + (n + s.r)) with hh1_eq -- incP on F
  subst hh1_eq
  have hh1_a : h + n + 1 + (mF + mF) + (mF + mF) = h + spF := by dsimp [spF]; wr_omega
  rw [hh1_a]
  have hGq_sp : s.Gq.n + 1 + (s.Gq.m + s.Gq.m) + (s.Gq.m + s.Gq.m) = spQ := by dsimp [spQ, n, mQ]; wr_omega
  rw [← hGq_sp]
  sep_step from (s.Gq, n + s.r) with hh2_eq -- incP on Gq
  subst hh2_eq
  rw [hGq_sp]
  sep_apply Assn.tank_take (h + spF + spQ) n s.r
  sep_apply tb_list_of_block inFPtr mQ
  have hbuf_mQ : buf.length = mQ := by assumption
  sep_step from (buf, 0) -- fillP(inFPtr, mQ, 0)
  rw [hbuf_mQ]
  sep_step -- u := 0
  sep_apply Wram.incAssn_eq h (h + n + 1) (h + n + 1 + (mF + mF)) s.F_graph
  have hstF_tot : start (incNbrList s.F_graph) n = mF + mF := Wram.start_incNbrList_eq hFval
  have hstQ_tot : start (incNbrList s.Gq) n = mQ + mQ := by rw [← hGn]; exact Wram.start_incNbrList_eq hGq
  have hGq_inc_eq : incAssn (h + spF) (h + spF + s.Gq.n + 1) (h + spF + s.Gq.n + 1 + (s.Gq.m + s.Gq.m)) s.Gq =
      incAssn (h + spF) (h + spF + n + 1) (h + spF + n + 1 + mQ + mQ) s.Gq := by
    congr 1 <;> wr_omega
  sep_apply hGq_inc_eq
  sep_while (fun p : ℕ × List ℕ × List ℕ =>
      let u := p.1
      let st := p.2.1
      let inF := p.2.2
      ⟨[fPtr, qPtr, inFPtr, h, n, mF, mQ, h + spF, h + spF + spQ, 0, u, 0, 0],
        u ≤ n ∧ st.length = n ∧ (∀ v < n, st.getD v 0 ≤ u) ∧
          inF.length = mQ ∧
          (∀ eid < mQ, inF.getD eid 0 ≠ 0 ↔
            ∃ u' < u, ∃ v, Joins (s.Gq.edges.getD eid (0, 0)) u' v ∧ s.F_graph.adj.Adj u' v),
        50 * (start (incNbrList s.F_graph) n - start (incNbrList s.F_graph) u) +
          95 * (start (incNbrList s.Gq) n - start (incNbrList s.Gq) u) + 160 * (n - u) + 15,
        [Assn.list fPtr s.F_graph.encode,
         Assn.list qPtr s.Gq.encode,
         Assn.adj h (h + n + 1) n (incNbrList s.F_graph),
         Assn.list (h + n + 1 + (mF + mF)) (targets n (incEidList s.F_graph)),
         incAssn (h + spF) (h + spF + n + 1) (h + spF + n + 1 + mQ + mQ) s.Gq,
         Assn.list (h + spF + spQ) st,
         Assn.list inFPtr inF,
         Assn.tank (h + spF + spQ + n) s.r]⟩)
    (fun p => n - p.1)
    from (0, List.replicate n 0, List.replicate mQ 0) with ⟨u, st, inF⟩
  · have hu_lt : u < n := hcond
    sep_step from (s.F_graph, u, st) with hst'_l hst'_iff hst'_le -- stampFP
    have hst'_exact : ∀ v < n, stamp'.getD v 0 = u + 1 ↔ v ∈ incNbrList s.F_graph u := by
      intro v hv
      rw [hst'_iff v hv]
      have hlt := hinv_2 v hv
      exact ⟨fun h => h.resolve_right (by wr_omega), Or.inl⟩
    have hGq_u : u < s.Gq.n := by wr_omega
    sep_step from (s.Gq, u, stamp', inF) with hin'_l hin'_iff -- scanQP
    sep_step -- u := u + 1
    sep_step; sep_step -- t1 := 0; t2 := 0 (auto-closes `SE.loopPost`)
    · have hmF_mono := start_mono (incNbrList s.F_graph) (Nat.succ_le_of_lt hu_lt)
      have hmQ_mono := start_mono (incNbrList s.Gq) (Nat.succ_le_of_lt hu_lt)
      have hsuF : start (incNbrList s.F_graph) (u + 1) =
          start (incNbrList s.F_graph) u + (incNbrList s.F_graph u).length := start_succ ..
      have hsuQ : start (incNbrList s.Gq) (u + 1) =
          start (incNbrList s.Gq) u + (incNbrList s.Gq u).length := start_succ ..
      wr_omega
    · intro v hv
      have h1 := hst'_le v hv
      have h2 := hinv_2 v hv
      wr_omega
    · intro eid heid
      rw [hin'_iff eid heid, hinv_4 eid heid]
      constructor
      · rintro (⟨u', hu', v, hJuv, hFuv⟩ | ⟨d, hd, h1, h2⟩)
        · exact ⟨u', by wr_omega, v, hJuv, hFuv⟩
        · wr_set v := (incNbrList s.Gq u).getD d 0
          have hv_lt : v < n := by
            have hmem : v ∈ incNbrList s.Gq u := by
              dsimp only [v]; rw [tb_getD_lt hd]; exact List.getElem_mem hd
            rcases mem_incNbrList_iff.mp hmem with ⟨e, he, hJ⟩
            have hev := hGq e he
            rcases hJ with ⟨_, h2'⟩ | ⟨h1', _⟩ <;> wr_omega
          have hv_F : v ∈ incNbrList s.F_graph u := (hst'_exact v hv_lt).mp h2
          have hne_uv : u ≠ v := by
            intro heq
            rw [← heq] at hv_F
            rcases mem_incNbrList_iff.mp hv_F with ⟨e, he, hJ⟩
            have hll := hFs.2.1 e he
            rcases hJ with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact hll (h1'.trans h2'.symm)
            · exact hll (h2'.trans h1'.symm).symm
          have hFuv : s.F_graph.adj.Adj u v := adj_iff_mem_incNbrList.mpr ⟨hne_uv, hv_F⟩
          have hJuv : Joins (s.Gq.edges.getD eid (0, 0)) u v :=
            (incNbr_eid_iff_joins heid).mp ⟨d, hd, h1, rfl⟩
          exact ⟨u, by wr_omega, v, hJuv, hFuv⟩
      · rintro ⟨u', hu', v, hJuv, hFuv⟩
        by_cases hu'eq : u' = u
        · rw [hu'eq] at hJuv hFuv
          right
          obtain ⟨d, hd, h1, h2⟩ := (incNbr_eid_iff_joins heid).mpr hJuv
          have hv_lt : v < n := (hFval.adj_lt hFuv).2
          have hv_mem : v ∈ incNbrList s.F_graph u := (adj_iff_mem_incNbrList.mp hFuv).2
          exact ⟨d, hd, h1, by rw [h2]; exact (hst'_exact v hv_lt).mpr hv_mem⟩
        · left; exact ⟨u', by wr_omega, v, hJuv, hFuv⟩
  · have hu_eq : u = n := by wr_omega
    subst hu_eq
    sep_apply (Wram.incAssn_eq h (h + n + 1) (h + n + 1 + (mF + mF)) s.F_graph).symm
    sep_apply hGq_inc_eq.symm
    sep_apply tb_incAssn_le_block h hFval
    sep_apply tb_incAssn_le_block (h + spF) hGq
    sep_apply Assn.list_le_block (a := h + spF + spQ) hinv_1
    have hmerge :
        Assn.block h spF *
        Assn.block (h + spF) (s.Gq.n + 1 + (s.Gq.m + s.Gq.m) + (s.Gq.m + s.Gq.m)) *
        Assn.block (h + spF + spQ) n = Assn.block h sp := by
      rw [hGq_sp, tb_block_add_eq (by wr_omega), tb_block_add_eq (by wr_omega)]; rfl
    sep_apply hmerge
    have hsp_a : h + spF + spQ + n = h + sp := by unfold sp markQuerySpace; dsimp [spF, spQ]; wr_omega
    rw [hsp_a]
    sep_run
    intro eid heid
    rw [hinv_4 eid heid]
    constructor
    · rintro ⟨u', _, v, hJuv, hFuv⟩
      rcases hJuv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hFuv
      · rw [h1, h2]; exact hFuv.symm
    · intro hadj
      have he_val := hGq _ (List.getElem_mem heid)
      exact ⟨(s.Gq.edges.getD eid (0, 0)).1, by rw [List.getD_eq_getElem _ _ heid]; wr_omega,
        (s.Gq.edges.getD eid (0, 0)).2, Or.inl ⟨rfl, rfl⟩, hadj⟩
  · have hszF : s.F_graph.size = n + mF := rfl
    have hszQ : s.Gq.size = n + mQ := by simp [Graph.size, hGn, n, mQ]
    have hK1 : Kinc * (n + mF + 1) + Kinc * (n + mQ + 1) ≤
        2 * Kinc * (n + mF + mQ + 1) := by wr_nlinarith
    have hsub0F : start (incNbrList s.F_graph) 0 = 0 := rfl
    have hsub0Q : start (incNbrList s.Gq) 0 = 0 := rfl
    have hdist : (2 * Kinc + 500) * (n + mF + mQ + 1) =
        2 * Kinc * (n + mF + mQ + 1) + 500 * (n + mF + mQ + 1) := by ring
    rw [hszF, hszQ, hstF_tot, hstQ_tot, hsub0F, hsub0Q]
    have hn_e : n = s.F_graph.n := rfl
    have hmF_e : mF = s.F_graph.m := rfl
    have hmQ_e : mQ = s.Gq.m := rfl
    clear * - hK1 hdist hn_e hmF_e hmQ_e
    wr_omega

/-! ## Part 4: Linkable module `torsoBuildMod` -/

/-- Linkable Word-RAM module for `buildTorsoEdges` and `markQueryEdgesInF` (depends on
`wramGraphMod` and `arrayMod`). -/
def torsoBuildMod : Module String :=
  ⟨[("tbEmitPairsFrom", fun _ => tbEmitPairsFrom),
    ("tbEmitRange", fun idx => tbEmitRange (idx "tbEmitPairsFrom")),
    ("tbEmitInduced", fun _ => tbEmitInduced),
    ("tbEmitCompCliques", fun idx => tbEmitCompCliques (idx "tbEmitRange")),
    ("tbEmitCand", fun idx => tbEmitCand (idx "tbEmitInduced") (idx "tbEmitCompCliques")
      (idx "tbEmitRange")),
    ("tbBuildCand", fun idx => tbBuildCand (idx "incBuild") (idx "compOff")
      (idx "tbEmitCand")),
    ("tbShadowAndCopy", fun idx => tbShadowAndCopy (idx "incBuild")
      (idx "simpleShadow") (idx "copy")),
    ("buildTorsoEdges", fun idx => buildTorsoEdges (idx "tbBuildCand") (idx "tbShadowAndCopy")),
    ("mqStampF", fun _ => mqStampF),
    ("mqScanQ", fun _ => mqScanQ),
    ("markQueryEdgesInF", fun idx => markQueryEdgesInF (idx "incBuild") (idx "fill")
      (idx "mqStampF") (idx "mqScanQ"))]⟩

theorem torsoBuildMod_noRand : torsoBuildMod.NoRand := by
  intro q hq idx
  simp only [torsoBuildMod, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [tbEmitPairsFrom, tbEmitRange, tbEmitInduced, tbEmitCompCliques,
    tbEmitCand, tbBuildCand, tbShadowAndCopy, buildTorsoEdges, mqStampF, mqScanQ, markQueryEdgesInF,
    forRange, forUp, Stmt.NoRand]

end MinorDecomp

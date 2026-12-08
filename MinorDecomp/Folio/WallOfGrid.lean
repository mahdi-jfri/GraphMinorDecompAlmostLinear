module

public import MinorDecomp.Folio.ApexGridDefs
public import MinorDecomp.Grid.WallBuild
public import MinorDecomp.Wall.KKRFlatness
public import MinorDecomp.Bridge.GM13Wall
public import MinorDecomp.Planar.Main
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Planar forcing, walls from grid minors, and flat compasses away from `N_Q(y)`

This file formalizes the flat-compass extraction avoiding `N_Q(y)` used in our formalization's
proof of Lemma 14.1 (`RootedMinor`, Section 14, which invokes `[KPS, Theorem 3.8]`).

## Main results
* `wall_of_grid_minor`: extracts a `Wall G H H` (`2 ≤ H`) from `(grid (2 * H) (2 * H)).HasMinor G`.
* `apexGrid_minor_of_completeGraph`: `(Wall.completeGraph (p * p + 1)).HasMinor G → (apexGrid p).HasMinor G`.
* `exists_flat_compass_avoiding_nbrs`: main flat-compass extraction avoiding `N_Q(y)`.
-/

namespace MinorDecomp

/-! ## Section 1: Spanning trees and tree medians -/

private structure LocalTree (V : Finset ℕ) where
  adj : SimpleGraph ℕ
  conn : (adj.induce (V : Set ℕ)).Connected
  acyc : (adj.induce (V : Set ℕ)).IsAcyclic

private lemma exists_localTree (G : SimpleGraph ℕ) {V : Finset ℕ}
    (hconn : (G.induce (V : Set ℕ)).Connected) :
    ∃ T : LocalTree V, T.adj ≤ G := by
  classical
  let allEdges : Finset (Sym2 ℕ) :=
    (V ×ˢ V).image (fun p => s(p.1, p.2)) |>.filter fun e =>
      ∃ u v, e = s(u, v) ∧ u ∈ V ∧ v ∈ V ∧ G.Adj u v
  let graphOf (E : Finset (Sym2 ℕ)) : SimpleGraph ℕ :=
    { Adj := fun u v => u ∈ V ∧ v ∈ V ∧ G.Adj u v ∧ s(u, v) ∈ E
      symm := ⟨fun _ _ ⟨hu, hv, hadj, he⟩ => ⟨hv, hu, hadj.symm, Sym2.eq_swap ▸ he⟩⟩
      loopless := ⟨fun _ ⟨_, _, hadj, _⟩ => G.loopless.irrefl _ hadj⟩ }
  have hall_conn : ((graphOf allEdges).induce (V : Set ℕ)).Connected := by
    have := hconn.nonempty
    refine ⟨fun a b => ?_⟩
    obtain ⟨w⟩ := hconn.preconnected a b
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y _ hxy _ ih =>
      have he : s(x.1, y.1) ∈ allEdges := by
        simp only [allEdges, Finset.mem_filter, Finset.mem_image, Finset.mem_product]
        exact ⟨⟨(x.1, y.1), ⟨x.2, y.2⟩, rfl⟩, x.1, y.1, rfl, x.2, y.2, hxy⟩
      exact (show ((graphOf allEdges).induce (V : Set ℕ)).Adj x y from ⟨x.2, y.2, hxy, he⟩).reachable.trans ih
  have hmin : ∀ (n : ℕ) (E : Finset (Sym2 ℕ)), E.card ≤ n →
      ((graphOf E).induce (V : Set ℕ)).Connected →
      ∃ E', ((graphOf E').induce (V : Set ℕ)).Connected ∧ ((graphOf E').induce (V : Set ℕ)).IsAcyclic := by
    intro n
    induction n with
    | zero =>
      intro E hcard hEconn
      refine ⟨E, hEconn, fun v p hp => ?_⟩
      cases p with
      | nil => exact absurd hp.three_le_length (by simp)
      | cons h _ =>
        have : 0 < E.card := Finset.card_pos.mpr ⟨_, h.2.2.2⟩
        wr_omega
    | succ n ih =>
      intro E hcard hEconn
      by_cases hacyc : ((graphOf E).induce (V : Set ℕ)).IsAcyclic
      · exact ⟨E, hEconn, hacyc⟩
      · unfold SimpleGraph.IsAcyclic at hacyc
        push Not at hacyc
        obtain ⟨v, p, hp⟩ := hacyc
        cases p with
        | nil => exact absurd hp.three_le_length (by simp)
        | @cons _ w _ hvw rest =>
          let e0 : Sym2 ℕ := s(v.1, w.1)
          let E1 := E.erase e0
          have hcard1 : E1.card ≤ n := by
            have := Finset.card_erase_of_mem (s := E) (a := e0) hvw.2.2.2; dsimp only [E1]; wr_omega
          have hnot_rest : s(v, w) ∉ rest.edges := by
            have hnd := hp.edges_nodup; rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd; exact hnd.1
          have hreach_wv : ((graphOf E1).induce (V : Set ℕ)).Reachable w v := by
            suffices ∀ {a b : (V : Set ℕ)} (q : ((graphOf E).induce (V : Set ℕ)).Walk a b),
                s(v, w) ∉ q.edges → ((graphOf E1).induce (V : Set ℕ)).Reachable a b from this rest hnot_rest
            intro a b q
            induction q with
            | nil => intro _; exact SimpleGraph.Reachable.refl _
            | @cons a₁ a₂ _ ha _ ih' =>
              intro hnot
              rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hnot
              push Not at hnot
              have hne_e : s(a₁.1, a₂.1) ≠ e0 := by
                intro heq; apply hnot.1; rw [Sym2.eq_iff] at heq ⊢
                rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩
                · exact Or.inr ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩
              exact (show ((graphOf E1).induce (V : Set ℕ)).Adj a₁ a₂ from
                ⟨ha.1, ha.2.1, ha.2.2.1, Finset.mem_erase.mpr ⟨hne_e, ha.2.2.2⟩⟩).reachable.trans (ih' hnot.2)
          have hE1_conn : ((graphOf E1).induce (V : Set ℕ)).Connected := by
            have := hEconn.nonempty
            refine ⟨fun a b => ?_⟩
            obtain ⟨q⟩ := hEconn.preconnected a b
            induction q with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons a₁ a₂ _ ha _ ihq =>
              by_cases hsame : s(a₁.1, a₂.1) = e0
              · rw [Sym2.eq_iff] at hsame
                rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact ((Subtype.ext h1 : a₁ = v) ▸ (Subtype.ext h2 : a₂ = w) ▸ hreach_wv.symm).trans ihq
                · exact ((Subtype.ext h1 : a₁ = w) ▸ (Subtype.ext h2 : a₂ = v) ▸ hreach_wv).trans ihq
              · exact (show ((graphOf E1).induce (V : Set ℕ)).Adj a₁ a₂ from
                  ⟨ha.1, ha.2.1, ha.2.2.1, Finset.mem_erase.mpr ⟨hsame, ha.2.2.2⟩⟩).reachable.trans ihq
          exact ih E1 hcard1 hE1_conn
  obtain ⟨E', hconn', hacyc'⟩ := hmin allEdges.card allEdges le_rfl hall_conn
  exact ⟨⟨graphOf E', hconn', hacyc'⟩, fun _ _ h => h.2.2.1⟩

/-- Tree median lemma: in any connected finite induced graph `G[V]`, for any three vertices
`a, b, c ∈ V`, there exist a median vertex `m ∈ V` and three simple paths from `m` to `a, b, c`
inside `V` whose vertex sets meet pairwise only at `m`. -/
private lemma exists_tree_median (G : SimpleGraph ℕ) {V : Finset ℕ}
    (hconn : (G.induce (V : Set ℕ)).Connected) {a b c : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) :
    ∃ m ∈ V, ∃ (pa : G.Walk m a) (pb : G.Walk m b) (pc : G.Walk m c),
      pa.IsPath ∧ pb.IsPath ∧ pc.IsPath ∧
      (∀ x ∈ pa.support, x ∈ V) ∧ (∀ x ∈ pb.support, x ∈ V) ∧ (∀ x ∈ pc.support, x ∈ V) ∧
      (∀ x ∈ pa.support, x ∈ pb.support → x = m) ∧
      (∀ x ∈ pa.support, x ∈ pc.support → x = m) ∧
      (∀ x ∈ pb.support, x ∈ pc.support → x = m) := by
  classical
  obtain ⟨T, hTle⟩ := exists_localTree G hconn
  have hisTree : (T.adj.induce (V : Set ℕ)).IsTree := ⟨T.conn, T.acyc⟩
  let va : (V : Set ℕ) := ⟨a, ha⟩
  let vb : (V : Set ℕ) := ⟨b, hb⟩
  let vc : (V : Set ℕ) := ⟨c, hc⟩
  let pab : (T.adj.induce (V : Set ℕ)).Path va vb :=
    ⟨(hisTree.existsUnique_path va vb).choose, (hisTree.existsUnique_path va vb).choose_spec.1⟩
  let pac : (T.adj.induce (V : Set ℕ)).Path va vc :=
    ⟨(hisTree.existsUnique_path va vc).choose, (hisTree.existsUnique_path va vc).choose_spec.1⟩
  -- Take `m` = last vertex of `pab.1.support` that also lies in `pac.1.support`.
  let common := pab.1.support.filter fun z => decide (z ∈ pac.1.support)
  have hva_comm : va ∈ common := by
    simp only [common, List.mem_filter, decide_eq_true_eq]
    exact ⟨SimpleGraph.Walk.start_mem_support _, SimpleGraph.Walk.start_mem_support _⟩
  have hcomm_ne : common ≠ [] := List.ne_nil_of_mem hva_comm
  let vm : (V : Set ℕ) := common.getLast hcomm_ne
  have hvm_comm : vm ∈ common := List.getLast_mem hcomm_ne
  have hvm_pab : vm ∈ pab.1.support := (List.mem_filter.mp hvm_comm).1
  have hvm_pac : vm ∈ pac.1.support := of_decide_eq_true (List.mem_filter.mp hvm_comm).2
  let pa' := (pab.1.takeUntil vm hvm_pab).reverse
  let pb' := pab.1.dropUntil vm hvm_pab
  let pc' := pac.1.dropUntil vm hvm_pac
  have hpa'_path : pa'.IsPath := (pab.2.takeUntil hvm_pab).reverse
  have hpb'_path : pb'.IsPath := pab.2.dropUntil hvm_pab
  have hpc'_path : pc'.IsPath := pac.2.dropUntil hvm_pac
  -- By tree uniqueness, `pab.1.takeUntil vm = pac.1.takeUntil vm`.
  have htake_eq : pab.1.takeUntil vm hvm_pab = pac.1.takeUntil vm hvm_pac :=
    (hisTree.existsUnique_path va vm).unique (pab.2.takeUntil hvm_pab) (pac.2.takeUntil hvm_pac)
  -- Helper: in any path `p`, `p.takeUntil vm` and `p.dropUntil vm` meet ONLY at `vm`.
  have hsplit_meet : ∀ {s t u : (V : Set ℕ)} (p : (T.adj.induce (V : Set ℕ)).Walk s t)
      (hp : p.IsPath) (hu : u ∈ p.support) (z : (V : Set ℕ)),
      z ∈ (p.takeUntil u hu).support → z ∈ (p.dropUntil u hu).support → z = u := by
    intro s t u p hp hu z hz1 hz2
    by_contra hne
    have hnd := hp.support_nodup
    have hcat := p.take_spec hu
    rw [← hcat, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
    have hz_tail : z ∈ (p.dropUntil u hu).support.tail := by
      cases hs : (p.dropUntil u hu).support with
      | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil _)
      | cons h tl =>
        have hh : h = u := by simpa [hs] using SimpleGraph.Walk.head_support (p.dropUntil u hu)
        rw [hs, List.mem_cons] at hz2
        exact hz2.resolve_left (hh ▸ hne)
    exact hnd.2.2 z hz1 z hz_tail rfl
  -- Helper: any `z ≠ vm` in `pb'.support` is NOT in `pac.1.support` (by maximality of `vm` in `pab.1.support`)!
  have hpb_not_pac : ∀ z ∈ pb'.support, z ≠ vm → z ∉ pac.1.support := by
    intro z hz hne hpac
    -- `pab.1.support = (pab.1.takeUntil vm).support ++ pb'.support.tail`.
    -- Thus `common` splits as `(takeUntil.filter ...) ++ (pb'.support.tail.filter ...)`.
    -- Since `z ∈ pb'.support.tail` and `z ∈ pac.1.support`, `z` lies in the right filter, so
    -- `vm = common.getLast` also lies in `pb'.support.tail`, contradicting nodup of `pab.1.support`!
    have hz_tail : z ∈ pb'.support.tail := by
      cases hs : pb'.support with
      | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil _)
      | cons h tl =>
        have hh : h = vm := by simpa [hs] using SimpleGraph.Walk.head_support pb'
        rw [hs, List.mem_cons] at hz
        exact hz.resolve_left (hh ▸ hne)
    have hcat : pab.1.support = (pab.1.takeUntil vm hvm_pab).support ++ pb'.support.tail := by
      conv_lhs => rw [← pab.1.take_spec hvm_pab]
      exact SimpleGraph.Walk.support_append _ _
    let L1 := (pab.1.takeUntil vm hvm_pab).support.filter fun w => decide (w ∈ pac.1.support)
    let L2 := pb'.support.tail.filter fun w => decide (w ∈ pac.1.support)
    have hcomm_eq : common = L1 ++ L2 := by
      simp only [common, L1, L2, hcat, List.filter_append]
    have hL2_ne : L2 ≠ [] := List.ne_nil_of_mem (List.mem_filter.mpr ⟨hz_tail, decide_eq_true hpac⟩)
    have hvm_L2 : vm ∈ L2 := by
      have : vm = (L1 ++ L2).getLast (by rw [← hcomm_eq]; exact hcomm_ne) := by
        simp only [vm, hcomm_eq]
      rw [List.getLast_append_of_ne_nil _ hL2_ne] at this
      exact this ▸ List.getLast_mem hL2_ne
    have hvm_tail : vm ∈ pb'.support.tail := (List.mem_filter.mp hvm_L2).1
    have hnd := pab.2.support_nodup
    rw [hcat, List.nodup_append] at hnd
    exact hnd.2.2 vm (SimpleGraph.Walk.end_mem_support _) vm hvm_tail rfl
  -- Map walks from `T.adj.induce V` to `G` via `Subtype.val`.
  let emb : T.adj.induce (V : Set ℕ) →g G := ⟨Subtype.val, fun h => hTle h⟩
  refine ⟨vm.1, vm.2, pa'.map emb, pb'.map emb, pc'.map emb,
    hpa'_path.map Subtype.val_injective, hpb'_path.map Subtype.val_injective, hpc'_path.map Subtype.val_injective,
    fun x hx => by simp only [SimpleGraph.Walk.support_map, List.mem_map] at hx; obtain ⟨y, _, rfl⟩ := hx; exact y.2,
    fun x hx => by simp only [SimpleGraph.Walk.support_map, List.mem_map] at hx; obtain ⟨y, _, rfl⟩ := hx; exact y.2,
    fun x hx => by simp only [SimpleGraph.Walk.support_map, List.mem_map] at hx; obtain ⟨y, _, rfl⟩ := hx; exact y.2,
    ?_, ?_, ?_⟩
  · intro x hx1 hx2
    simp only [SimpleGraph.Walk.support_map, List.mem_map] at hx1 hx2
    obtain ⟨y₁, hy₁, rfl⟩ := hx1
    obtain ⟨y₂, hy₂, heq⟩ := hx2
    have hy12 : y₁ = y₂ := Subtype.ext heq.symm; subst hy12
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy₁
    exact congrArg Subtype.val (hsplit_meet pab.1 pab.2 hvm_pab y₁ hy₁ hy₂)
  · intro x hx1 hx2
    simp only [SimpleGraph.Walk.support_map, List.mem_map] at hx1 hx2
    obtain ⟨y₁, hy₁, rfl⟩ := hx1
    obtain ⟨y₂, hy₂, heq⟩ := hx2
    have hy12 : y₁ = y₂ := Subtype.ext heq.symm; subst hy12
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, htake_eq] at hy₁
    exact congrArg Subtype.val (hsplit_meet pac.1 pac.2 hvm_pac y₁ hy₁ hy₂)
  · intro x hx1 hx2
    simp only [SimpleGraph.Walk.support_map, List.mem_map] at hx1 hx2
    obtain ⟨y₁, hy₁, rfl⟩ := hx1
    obtain ⟨y₂, hy₂, heq⟩ := hx2
    have hy12 : y₁ = y₂ := Subtype.ext heq.symm; subst hy12
    by_contra hne
    have hy_pac : y₁ ∈ pac.1.support := by
      rw [← pac.1.take_spec hvm_pac, SimpleGraph.Walk.support_append, List.mem_append]
      by_cases h1 : y₁ = vm
      · exact absurd (congrArg Subtype.val h1) hne
      · right
        cases hs : pc'.support with
        | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil _)
        | cons h tl =>
          have hh : h = vm := by simpa [hs] using SimpleGraph.Walk.head_support pc'
          rw [hs, List.mem_cons] at hy₂
          exact hy₂.resolve_left (hh ▸ h1)
    exact hpb_not_pac y₁ hy₁ (fun h => hne (congrArg Subtype.val h)) hy_pac

/-! ## Section 2: Extracting a wall from a `2H × 2H` grid minor -/

/-- Convert a simple walk `w : G.adj.Walk a b` in a valid graph `G` (with `a < G.n`) into a `Path`
with identical vertex list. -/
private noncomputable def walkToPath {G : Graph} (hG : G.IsValid) {a b : ℕ}
    (ha_lt : a < G.n) (w : G.adj.Walk a b) (hw : w.IsPath) :
    { P : Path // P.IsPathIn G {x | x < G.n} {e | e < G.m} ∧
      P.verts = w.support ∧ P.first = a ∧ P.last = b } := by
  classical
  have hsup_lt : ∀ x ∈ w.support, x < G.n := by
    intro x hx
    induction w with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      exact hx ▸ ha_lt
    | @cons u v _ huv rest ih =>
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ha_lt
      · exact ih (hG.adj_lt huv).2 hw.of_cons hx
  have hpick : ∀ (i : Fin w.length),
      ∃ j : Fin G.m, Joins (G.edge j) (w.support.getD i.1 0) (w.support.getD (i.1 + 1) 0) := by
    intro i
    have hlen_s : w.support.length = w.length + 1 := w.length_support
    have hi1 : i.1 < w.support.length := by wr_omega
    have hi2 : i.1 + 1 < w.support.length := by wr_omega
    have hadj : G.adj.Adj (w.getVert i.1) (w.getVert (i.1 + 1)) := w.adj_getVert_succ i.2
    have h1 : w.getVert i.1 = w.support.getD i.1 0 := by
      rw [List.getD_eq_getElem _ _ hi1, w.getVert_eq_support_getElem (by wr_omega)]
    have h2 : w.getVert (i.1 + 1) = w.support.getD (i.1 + 1) 0 := by
      rw [List.getD_eq_getElem _ _ hi2, w.getVert_eq_support_getElem (by wr_omega)]
    rw [h1, h2] at hadj
    rcases hadj with ⟨_, e, he, hj⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
    exact ⟨⟨idx, hidx⟩, hj⟩
  let P : Path := ⟨w.support, List.ofFn fun i : Fin w.length => (hpick i).choose.1⟩
  have hfirst : P.first = a := by
    change w.support.headD 0 = a
    cases hs : w.support with
    | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil w)
    | cons h tl =>
      have hh : h = a := by simpa [hs] using SimpleGraph.Walk.head_support w
      exact hh
  have hlast : P.last = b := by
    change w.support.getLastD 0 = b
    have hne := SimpleGraph.Walk.support_ne_nil w
    have hgl : w.support.getLastD 0 = w.support.getLast hne := by
      generalize w.support = l at hne ⊢
      induction l with
      | nil => exact absurd rfl hne
      | cons x xs ih =>
        cases xs with
        | nil => rfl
        | cons y ys => exact ih (by simp)
    rw [hgl]
    exact SimpleGraph.Walk.getLast_support w
  refine ⟨P, ⟨SimpleGraph.Walk.support_ne_nil w, hw.support_nodup, ?_, hsup_lt, ?_⟩, rfl, hfirst, hlast⟩
  · simp [P, w.length_support]
  · intro i
    have hi : i.1 < w.length := by simpa [P] using i.2
    have heq : P.edges[i] = (hpick ⟨i.1, hi⟩).choose.1 := by
      dsimp only [P]
      exact List.getElem_ofFn i.2
    refine ⟨heq ▸ (hpick ⟨i.1, hi⟩).choose.2, heq ▸ (hpick ⟨i.1, hi⟩).choose.2, ?_⟩
    have hidx : (⟨P.edges[i], heq ▸ (hpick ⟨i.1, hi⟩).choose.2⟩ : Fin G.m) = (hpick ⟨i.1, hi⟩).choose :=
      Fin.ext heq
    rw [hidx]
    exact (hpick ⟨i.1, hi⟩).choose_spec

/-- Membership of `l[i]` in `l.tail.dropLast` for a `Nodup` list `l`. -/
private lemma list_mem_tail_dropLast_iff {l : List ℕ} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l[i]'hi ∈ l.tail.dropLast ↔ 0 < i ∧ i + 1 < l.length := by
  constructor
  · intro hmem
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    rw [List.length_dropLast, List.length_tail] at hk
    rw [List.getElem_dropLast, List.getElem_tail] at hget
    have hk_eq : k + 1 = i := (List.Nodup.getElem_inj_iff hnd).mp hget
    wr_omega
  · rintro ⟨h0, h1⟩
    have hk : i - 1 < l.tail.dropLast.length := by
      rw [List.length_dropLast, List.length_tail]; wr_omega
    have hget : l.tail.dropLast[i - 1]'hk = l[i]'hi := by
      rw [List.getElem_dropLast, List.getElem_tail]; congr 1; wr_omega
    rw [← hget]
    exact List.getElem_mem hk

open Classical in
/-- Every vertex of the elementary `H × H`-wall has degree at most `3` in `elemWallAdj H H`. -/
private lemma elemWallAdj_deg_le_three (H u : ℕ) (hu : u ∈ elemWallVerts H H) :
    ((elemWallVerts H H).filter fun v => (elemWallAdj H H).Adj u v).card ≤ 3 := by
  classical
  obtain ⟨i, j, rfl, hi, hj, _⟩ := mem_elemWallVerts_iff.mp hu
  let v3 : ℕ := if i % 2 = j % 2 then gridVertex (2 * H) (i + 1) j else gridVertex (2 * H) (i - 1) j
  let cands : Finset ℕ := {gridVertex (2 * H) i (j - 1), gridVertex (2 * H) i (j + 1), v3}
  have hsub : ((elemWallVerts H H).filter fun v => (elemWallAdj H H).Adj (gridVertex (2 * H) i j) v) ⊆ cands := by
    intro v hv
    have hadj := (Finset.mem_filter.mp hv).2
    rcases hadj with ⟨i₁, j₁, i₂, j₂, hu', hv', hi₁, hj₁, hi₂, hj₂, _, _, hdir⟩
    obtain ⟨rfl, rfl⟩ := gridVertex_inj hj hj₁ hu'
    rw [hv']
    simp only [cands, Finset.mem_insert, Finset.mem_singleton]
    rcases hdir with ⟨rfl, hs | hs⟩ | ⟨rfl, ⟨hstep, hp⟩ | ⟨hstep, hp⟩⟩
    · right; left; congr 1; wr_omega
    · left; congr 1; wr_omega
    · right; right; dsimp only [v3]; rw [ite_eq_left_iff.mpr fun h => absurd hp h]; congr 1; wr_omega
    · right; right; dsimp only [v3]
      have hne : ¬ (i % 2 = j % 2) := by wr_omega
      rw [ite_eq_right_iff.mpr fun h => absurd h hne]; congr 1; wr_omega
  calc ((elemWallVerts H H).filter fun v => (elemWallAdj H H).Adj (gridVertex (2 * H) i j) v).card
      ≤ cands.card := Finset.card_le_card hsub
    _ ≤ 3 := by
      have h1 := Finset.card_insert_le (gridVertex (2 * H) i (j - 1)) {gridVertex (2 * H) i (j + 1), v3}
      have h2 := Finset.card_insert_le (gridVertex (2 * H) i (j + 1)) {v3}
      simp only [Finset.card_singleton] at h2
      dsimp only [cands]; wr_omega

/-- Extract a `Wall G H H` (`2 ≤ H`) from any `(grid (2 * H) (2 * H)).HasMinor G`. -/
public theorem wall_of_grid_minor {G : Graph} (hG : G.IsValid) {H : ℕ} (hH : 2 ≤ H)
    (hgrid : (grid (2 * H) (2 * H)).HasMinor G) :
    Nonempty (Wall G H H) := by
  classical
  rcases hgrid with ⟨M, hM⟩
  -- Every vertex of `elemWallVerts H H` is a valid vertex of `grid (2 * H) (2 * H)`.
  have hlt_grid : ∀ u ∈ elemWallVerts H H, u < (grid (2 * H) (2 * H)).n := by
    intro u hu
    obtain ⟨i, j, rfl, hi, hj, _⟩ := mem_elemWallVerts_iff.mp hu
    change i * (2 * H) + j < (2 * H) * (2 * H)
    have h1 : (i + 1) * (2 * H) ≤ (2 * H) * (2 * H) := Nat.mul_le_mul_right _ (by wr_omega)
    rw [Nat.succ_mul] at h1; wr_omega
  -- Every edge of `elemWallAdj H H` is an edge of `grid (2 * H) (2 * H)`.
  have hadj_grid : ∀ u v, (elemWallAdj H H).Adj u v → (grid (2 * H) (2 * H)).adj.Adj u v := by
    intro u v ⟨i₁, j₁, i₂, j₂, hu', hv', hi₁, hj₁, hi₂, hj₂, _, _, hdir⟩
    subst hu'; subst hv'
    rw [grid_adj_iff (by wr_omega : i₁ < 2 * H) hj₁ (by wr_omega : i₂ < 2 * H) hj₂]
    rcases hdir with ⟨heq, hs⟩ | ⟨heq, hs⟩
    · exact Or.inl ⟨heq, hs⟩
    · exact Or.inr ⟨heq, hs.imp And.left And.left⟩
  -- Finite branch sets `B u := (M.branch.getD u []).toFinset`.
  let B (u : ℕ) : Finset ℕ := (M.branch.getD u []).toFinset
  have hmem_B : ∀ u x, x ∈ B u ↔ x ∈ M.branchSet u := fun _ _ => List.mem_toFinset
  have hB_conn : ∀ u ∈ elemWallVerts H H, (G.adj.induce (B u : Set ℕ)).Connected := by
    intro u hu
    have hc := hM.2.2.2.1 u (hlt_grid u hu)
    have heq : (B u : Set ℕ) = M.branchSet u := by ext x; exact hmem_B u x
    rwa [heq]
  have hB_disj : ∀ u ∈ elemWallVerts H H, ∀ v ∈ elemWallVerts H H, u ≠ v → Disjoint (B u) (B v) := by
    intro u hu v hv huv
    rw [Finset.disjoint_left]
    intro x hxu hxv
    exact Set.disjoint_left.mp (hM.2.2.2.2.1 u (hlt_grid u hu) v (hlt_grid v hv) huv)
      ((hmem_B u x).mp hxu) ((hmem_B v x).mp hxv)
  -- For each oriented edge `u < v` of `elemWallAdj H H`, choose one joining edge `(a, b)` in `G`.
  have hjoin_pick : ∀ u v : ℕ, u < v → (elemWallAdj H H).Adj u v →
      ∃ p : ℕ × ℕ, p.1 ∈ B u ∧ p.2 ∈ B v ∧ G.adj.Adj p.1 p.2 := by
    intro u v hlt hadj
    have hga := hadj_grid u v hadj
    rcases hga with ⟨_, e, he, hj⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨hm, a, ha, b, hb, hgj⟩ := hM.2.2.2.2.2 ⟨idx, hidx⟩
    have hne_ab : a ≠ b := by
      intro h; subst h
      have hev := grid_isValid (2 * H) (2 * H) _ (List.getElem_mem hidx)
      have hne_e : ((grid (2 * H) (2 * H)).edge ⟨idx, hidx⟩).1 ≠ ((grid (2 * H) (2 * H)).edge ⟨idx, hidx⟩).2 :=
        (grid_isSimple (2 * H) (2 * H)).2.1 _ (List.getElem_mem hidx)
      exact Set.disjoint_left.mp (hM.2.2.2.2.1 _ hev.1 _ hev.2 hne_e) ha hb
    have hGadj : G.adj.Adj a b := ⟨hne_ab, G.edge ⟨M.edge.getD idx 0, hm⟩, List.getElem_mem hm, hgj⟩
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(a, b), (hmem_B u a).mpr (h1 ▸ ha), (hmem_B v b).mpr (h2 ▸ hb), hGadj⟩
    · exact ⟨(b, a), (hmem_B u b).mpr (h2 ▸ hb), (hmem_B v a).mpr (h1 ▸ ha), hGadj.symm⟩
  -- Symmetric endpoint selector `att u v ∈ B u` for any `(elemWallAdj H H).Adj u v`:
  let att (u v : ℕ) (hadj : (elemWallAdj H H).Adj u v) : ℕ :=
    if h : u < v then (hjoin_pick u v h hadj).choose.1
    else (hjoin_pick v u (lt_of_le_of_ne (Nat.le_of_not_lt h) hadj.ne.symm) hadj.symm).choose.2
  have hatt_mem : ∀ u v (hadj : (elemWallAdj H H).Adj u v), att u v hadj ∈ B u := by
    intro u v hadj; dsimp only [att]; split_ifs with h
    · exact (hjoin_pick u v h hadj).choose_spec.1
    · exact (hjoin_pick v u (lt_of_le_of_ne (Nat.le_of_not_lt h) hadj.ne.symm) hadj.symm).choose_spec.2.1
  have hatt_adj : ∀ u v (hadj : (elemWallAdj H H).Adj u v), G.adj.Adj (att u v hadj) (att v u hadj.symm) := by
    intro u v hadj
    dsimp only [att]
    by_cases h1 : u < v
    · have h2 : ¬ v < u := by wr_omega
      simp only [h1, h2, ↓reduceDIte]
      exact (hjoin_pick u v h1 hadj).choose_spec.2.2
    · have h2 : v < u := lt_of_le_of_ne (Nat.le_of_not_lt h1) hadj.ne.symm
      simp only [h1, h2, ↓reduceDIte]
      exact (hjoin_pick v u h2 hadj.symm).choose_spec.2.2.symm
  -- For each `u ∈ elemWallVerts H H`, pick a center `ctr u ∈ B u` and paths `leg u v` from `ctr u`
  -- to `att u v` inside `B u` that pairwise meet ONLY at `ctr u`!
  have hstar : ∀ u ∈ elemWallVerts H H,
      ∃ ctr ∈ B u, ∃ leg : ∀ v, (hv : (elemWallAdj H H).Adj u v) → G.adj.Walk ctr (att u v hv),
        (∀ v hv, (leg v hv).IsPath) ∧
        (∀ v hv, ∀ x ∈ (leg v hv).support, x ∈ B u) ∧
        (∀ v₁ hv₁ v₂ hv₂, v₁ ≠ v₂ → ∀ x ∈ (leg v₁ hv₁).support, x ∈ (leg v₂ hv₂).support → x = ctr) := by
    intro u hu
    let N := (elemWallVerts H H).filter fun v => (elemWallAdj H H).Adj u v
    have hN_card : N.card ≤ 3 := elemWallAdj_deg_le_three H u hu
    have hN_mem : ∀ v, (elemWallAdj H H).Adj u v → v ∈ N := fun v hv => by
      have hv_in : v ∈ elemWallVerts H H := by
        rcases hv with ⟨_, _, i₂, j₂, _, rfl, _, _, hi₂, hj₂, _, hc₂, _⟩
        exact gridVertex_mem_elemWallVerts hi₂ hj₂ hc₂
      exact Finset.mem_filter.mpr ⟨hv_in, hv⟩
    have hN_len : N.toList.length ≤ 3 := by rwa [Finset.length_toList]
    have hN_nd : N.toList.Nodup := N.nodup_toList
    have hN_iff : ∀ v, v ∈ N.toList ↔ v ∈ N := fun v => Finset.mem_toList
    have hconn := hB_conn u hu
    obtain ⟨⟨b₀, hb₀⟩⟩ := hconn.nonempty
    cases hL : N.toList with
    | nil =>
      refine ⟨b₀, hb₀, fun v hv => absurd ((hN_iff v).mpr (hN_mem v hv)) (by rw [hL]; simp),
        fun v hv => absurd ((hN_iff v).mpr (hN_mem v hv)) (by rw [hL]; simp),
        fun v hv => absurd ((hN_iff v).mpr (hN_mem v hv)) (by rw [hL]; simp),
        fun v₁ hv₁ => absurd ((hN_iff v₁).mpr (hN_mem v₁ hv₁)) (by rw [hL]; simp)⟩
    | cons v₁ rest1 =>
      have hv1 : (elemWallAdj H H).Adj u v₁ :=
        (Finset.mem_filter.mp ((hN_iff v₁).mp (hL ▸ List.mem_cons_self ..))).2
      cases rest1 with
      | nil =>
        refine ⟨att u v₁ hv1, hatt_mem u v₁ hv1, fun v hv => ?_, ?_, ?_, ?_⟩
        · have heq : v = v₁ := by
            have := (hN_iff v).mpr (hN_mem v hv); rw [hL, List.mem_singleton] at this; exact this
          subst heq; exact SimpleGraph.Walk.nil
        · intro v hv
          have heq : v = v₁ := by
            have := (hN_iff v).mpr (hN_mem v hv); rw [hL, List.mem_singleton] at this; exact this
          subst heq; exact SimpleGraph.Walk.IsPath.nil
        · intro v hv x hx
          have heq : v = v₁ := by
            have := (hN_iff v).mpr (hN_mem v hv); rw [hL, List.mem_singleton] at this; exact this
          subst heq; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
          exact hx ▸ hatt_mem u v hv
        · intro w₁ hw₁ w₂ hw₂ hne
          have h1 : w₁ = v₁ := by have := (hN_iff w₁).mpr (hN_mem w₁ hw₁); rw [hL, List.mem_singleton] at this; exact this
          have h2 : w₂ = v₁ := by have := (hN_iff w₂).mpr (hN_mem w₂ hw₂); rw [hL, List.mem_singleton] at this; exact this
          exact absurd (h1.trans h2.symm) hne
      | cons v₂ rest2 =>
        have hv2 : (elemWallAdj H H).Adj u v₂ :=
          (Finset.mem_filter.mp ((hN_iff v₂).mp (hL ▸ by simp))).2
        have hne12 : v₁ ≠ v₂ := by
          rw [hL, List.nodup_cons] at hN_nd; exact fun h => hN_nd.1 (h ▸ List.mem_cons_self ..)
        cases rest2 with
        | nil =>
          -- Two neighbors: center = `att u v₁ hv1`, leg to `v₁` is `nil`, leg to `v₂` is simple path in `B u`!
          obtain ⟨w12⟩ := hconn.preconnected ⟨att u v₁ hv1, hatt_mem u v₁ hv1⟩ ⟨att u v₂ hv2, hatt_mem u v₂ hv2⟩
          let emb : G.adj.induce (B u : Set ℕ) →g G.adj := ⟨Subtype.val, fun h => h⟩
          let p12 : G.adj.Walk (att u v₁ hv1) (att u v₂ hv2) := w12.toPath.1.map emb
          have hp12_path : p12.IsPath := w12.toPath.2.map Subtype.val_injective
          have hp12_mem : ∀ x ∈ p12.support, x ∈ B u := fun x hx => by
            simp only [p12, emb, SimpleGraph.Walk.support_map, List.mem_map] at hx
            obtain ⟨y, _, rfl⟩ := hx; exact y.2
          have hmem2 : ∀ v, (elemWallAdj H H).Adj u v → v = v₁ ∨ v = v₂ := fun v hv => by
            have := (hN_iff v).mpr (hN_mem v hv); rw [hL] at this; simpa using this
          let leg2 : ∀ v, (hv : (elemWallAdj H H).Adj u v) → G.adj.Walk (att u v₁ hv1) (att u v hv) := fun v hv =>
            if h : v = v₁ then by subst h; exact SimpleGraph.Walk.nil
            else by have h2 := (hmem2 v hv).resolve_left h; subst h2; exact p12
          refine ⟨att u v₁ hv1, hatt_mem u v₁ hv1, leg2, ?_, ?_, ?_⟩
          · intro v hv; dsimp only [leg2]; split_ifs with h
            · subst h; exact SimpleGraph.Walk.IsPath.nil
            · have h2 := (hmem2 v hv).resolve_left h; subst h2; exact hp12_path
          · intro v hv x hx; dsimp only [leg2] at hx; split_ifs at hx with h
            · subst h; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
              exact hx ▸ hatt_mem u v hv
            · have h2 := (hmem2 v hv).resolve_left h; subst h2; exact hp12_mem x hx
          · intro w₁ hw₁ w₂ hw₂ hne x hx1 hx2
            dsimp only [leg2] at hx1 hx2
            split_ifs at hx1 with h1 <;> split_ifs at hx2 with h2
            · exact absurd (h1.trans h2.symm) hne
            · subst h1; simpa using hx1
            · subst h2; simpa using hx2
            · exact absurd (((hmem2 w₁ hw₁).resolve_left h1).trans ((hmem2 w₂ hw₂).resolve_left h2).symm) hne
        | cons v₃ rest3 =>
          have hrest3 : rest3 = [] := by
            rw [hL] at hN_len
            cases rest3 with
            | nil => rfl
            | cons _ _ => simp at hN_len; wr_omega
          subst hrest3
          have hv3 : (elemWallAdj H H).Adj u v₃ :=
            (Finset.mem_filter.mp ((hN_iff v₃).mp (hL ▸ by simp))).2
          obtain ⟨m, hmB, p1, p2, p3, hp1, hp2, hp3, hV1, hV2, hV3, hm12, hm13, hm23⟩ :=
            exists_tree_median G.adj hconn (hatt_mem u v₁ hv1) (hatt_mem u v₂ hv2) (hatt_mem u v₃ hv3)
          have hmem3 : ∀ v, (elemWallAdj H H).Adj u v → v = v₁ ∨ v = v₂ ∨ v = v₃ := fun v hv => by
            have := (hN_iff v).mpr (hN_mem v hv); rw [hL] at this; simpa using this
          let leg3 : ∀ v, (hv : (elemWallAdj H H).Adj u v) → G.adj.Walk m (att u v hv) := fun v hv =>
            if h1 : v = v₁ then by subst h1; exact p1
            else if h2 : v = v₂ then by subst h2; exact p2
            else by have h3 := ((hmem3 v hv).resolve_left h1).resolve_left h2; subst h3; exact p3
          refine ⟨m, hmB, leg3, ?_, ?_, ?_⟩
          · intro v hv; dsimp only [leg3]; split_ifs with h1 h2
            · subst h1; exact hp1
            · subst h2; exact hp2
            · have h3 := ((hmem3 v hv).resolve_left h1).resolve_left h2; subst h3; exact hp3
          · intro v hv x hx; dsimp only [leg3] at hx; split_ifs at hx with h1 h2
            · subst h1; exact hV1 x hx
            · subst h2; exact hV2 x hx
            · have h3 := ((hmem3 v hv).resolve_left h1).resolve_left h2; subst h3; exact hV3 x hx
          · intro w₁ hw₁ w₂ hw₂ hne x hx1 hx2
            dsimp only [leg3] at hx1 hx2
            split_ifs at hx1 with a1 a2 <;> split_ifs at hx2 with b1 b2
            · exact absurd (a1.trans b1.symm) hne
            · subst a1; subst b2; exact hm12 x hx1 hx2
            · subst a1; have h3 := ((hmem3 w₂ hw₂).resolve_left b1).resolve_left b2; subst h3; exact hm13 x hx1 hx2
            · subst a2; subst b1; exact hm12 x hx2 hx1
            · exact absurd (a2.trans b2.symm) hne
            · subst a2; have h3 := ((hmem3 w₂ hw₂).resolve_left b1).resolve_left b2; subst h3; exact hm23 x hx1 hx2
            · have h3 := ((hmem3 w₁ hw₁).resolve_left a1).resolve_left a2; subst h3; subst b1; exact hm13 x hx2 hx1
            · have h3 := ((hmem3 w₁ hw₁).resolve_left a1).resolve_left a2; subst h3; subst b2; exact hm23 x hx2 hx1
            · have h3a := ((hmem3 w₁ hw₁).resolve_left a1).resolve_left a2
              have h3b := ((hmem3 w₂ hw₂).resolve_left b1).resolve_left b2
              exact absurd (h3a.trans h3b.symm) hne
  -- Assemble `Subdivision (elemWallAdj H H) (elemWallVerts H H) G`!
  let ctr (u : ℕ) : ℕ := if h : u ∈ elemWallVerts H H then (hstar u h).choose else 0
  have hctr_eq : ∀ u (hu : u ∈ elemWallVerts H H), ctr u = (hstar u hu).choose := fun u hu => by
    simp only [ctr, hu, ↓reduceDIte]
  have hctr_mem : ∀ u (hu : u ∈ elemWallVerts H H), ctr u ∈ B u := fun u hu => by
    rw [hctr_eq u hu]; exact (hstar u hu).choose_spec.1
  have hwalk_cast_isPath : ∀ {a₁ a₂ b : ℕ} (h : a₁ = a₂) (w : G.adj.Walk a₂ b),
      (h.symm ▸ w).IsPath ↔ w.IsPath := by rintro a _ b rfl w; rfl
  have hwalk_cast_supp : ∀ {a₁ a₂ b : ℕ} (h : a₁ = a₂) (w : G.adj.Walk a₂ b),
      (h.symm ▸ w).support = w.support := by rintro a _ b rfl w; rfl
  let leg (u : ℕ) (hu : u ∈ elemWallVerts H H) (v : ℕ) (hv : (elemWallAdj H H).Adj u v) :
      G.adj.Walk (ctr u) (att u v hv) :=
    (hctr_eq u hu).symm ▸ (hstar u hu).choose_spec.2.choose v hv
  have hleg_path : ∀ u hu v hv, (leg u hu v hv).IsPath := fun u hu v hv =>
    (hwalk_cast_isPath (hctr_eq u hu) _).mpr ((hstar u hu).choose_spec.2.choose_spec.1 v hv)
  have hleg_mem : ∀ u hu v hv x, x ∈ (leg u hu v hv).support → x ∈ B u := fun u hu v hv x hx => by
    rw [hwalk_cast_supp (hctr_eq u hu)] at hx
    exact (hstar u hu).choose_spec.2.choose_spec.2.1 v hv x hx
  have hleg_meet : ∀ u hu v₁ hv₁ v₂ hv₂, v₁ ≠ v₂ →
      ∀ x ∈ (leg u hu v₁ hv₁).support, x ∈ (leg u hu v₂ hv₂).support → x = ctr u := by
    intro u hu v₁ hv₁ v₂ hv₂ hne x hx1 hx2
    rw [hwalk_cast_supp (hctr_eq u hu)] at hx1 hx2
    rw [hctr_eq u hu]
    exact (hstar u hu).choose_spec.2.choose_spec.2.2 v₁ hv₁ v₂ hv₂ hne x hx1 hx2
  -- For each oriented edge `u < v` of `elemWallAdj H H`, concatenate `leg u v`, `att u v — att v u`, `(leg v u).reverse`.
  have hbuild_edge : ∀ (u v : ℕ) (hu : u ∈ elemWallVerts H H) (hv : v ∈ elemWallVerts H H)
      (hadj : (elemWallAdj H H).Adj u v),
      ∃ P : Path,
        P.IsPathIn G {x | x < G.n} {e | e < G.m} ∧
        P.first = ctr u ∧ P.last = ctr v ∧
        (∀ x ∈ P.verts, x ∈ (leg u hu v hadj).support ∨ x ∈ (leg v hv u hadj.symm).support) ∧
        (∀ x ∈ P.inner, x ≠ ctr u ∧ x ≠ ctr v) := by
    intro u v hu hv hadj
    let w1 := leg u hu v hadj
    let w2 := (leg v hv u hadj.symm).reverse
    let w : G.adj.Walk (ctr u) (ctr v) := w1.append (SimpleGraph.Walk.cons (hatt_adj u v hadj) w2)
    have hw_path : w.IsPath := by
      refine SimpleGraph.Walk.IsPath.mk' ?_
      have hsp : w.support = w1.support ++ w2.support := by
        rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons]
      rw [hsp, List.nodup_append]
      refine ⟨(hleg_path u hu v hadj).support_nodup, (hleg_path v hv u hadj.symm).reverse.support_nodup,
        fun x hx1 y hy2 heq => ?_⟩
      subst heq
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy2
      exact Finset.disjoint_left.mp (hB_disj u hu v hv hadj.ne)
        (hleg_mem u hu v hadj x hx1) (hleg_mem v hv u hadj.symm x hy2)
    have hctr_lt : ctr u < G.n := hM.2.2.1 u (hlt_grid u hu) (ctr u) ((hmem_B u _).mp (hctr_mem u hu))
    obtain ⟨P, hPin, hPv, hPf, hPl⟩ := walkToPath hG hctr_lt w hw_path
    refine ⟨P, hPin, hPf, hPl, ?_, ?_⟩
    · intro x hx
      rw [hPv] at hx
      have hsp : w.support = w1.support ++ w2.support := by
        rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons]
      rw [hsp, List.mem_append] at hx
      rcases hx with h1 | h2
      · exact Or.inl h1
      · right; rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2; exact h2
    · intro x hx
      have hnd := hPin.2.1
      change x ∈ P.verts.tail.dropLast at hx
      constructor
      · intro heq; subst heq
        cases hps : P.verts with
        | nil => exact absurd hps hPin.1
        | cons h tl =>
          have hh : h = ctr u := by simpa [Path.first, hps] using hPf
          rw [hps, List.nodup_cons] at hnd
          rw [hps, List.tail_cons] at hx
          exact hnd.1 (hh ▸ List.mem_of_mem_dropLast hx)
      · intro heq; subst heq
        have hsplit := (List.dropLast_append_getLast hPin.1).symm
        have hgl : P.verts.getLast hPin.1 = ctr v := by
          have hne := hPin.1
          have : P.verts.getLastD 0 = P.verts.getLast hne := by
            generalize P.verts = l at hne ⊢
            induction l with
            | nil => exact absurd rfl hne
            | cons a as ih => cases as with | nil => rfl | cons b bs => exact ih (by simp)
          exact this.symm.trans hPl
        rw [hsplit, List.nodup_append] at hnd
        have hx_dl : ctr v ∈ P.verts.dropLast := by
          cases hps : P.verts with
          | nil => exact absurd hps hPin.1
          | cons h tl =>
            rw [hps, List.tail_cons] at hx
            cases tl with
            | nil => simp at hx
            | cons q qs =>
              rw [List.dropLast_cons_of_ne_nil (by simp)]
              exact List.mem_cons_of_mem h hx
        exact hnd.2.2 (ctr v) hx_dl _ (List.mem_singleton_self _) hgl.symm
  -- Build symmetric `edgePath : Sym2 ℕ → Path` using `Sym2.lift`:
  let epFun (u v : ℕ) : Path :=
    if h : u ∈ elemWallVerts H H ∧ v ∈ elemWallVerts H H ∧ (elemWallAdj H H).Adj u v then
      if u < v then (hbuild_edge u v h.1 h.2.1 h.2.2).choose
      else (hbuild_edge v u h.2.1 h.1 h.2.2.symm).choose
    else ⟨[], []⟩
  have hepFun_symm : ∀ u v, epFun u v = epFun v u := by
    intro u v
    by_cases h : u ∈ elemWallVerts H H ∧ v ∈ elemWallVerts H H ∧ (elemWallAdj H H).Adj u v
    · have h' : v ∈ elemWallVerts H H ∧ u ∈ elemWallVerts H H ∧ (elemWallAdj H H).Adj v u :=
        ⟨h.2.1, h.1, h.2.2.symm⟩
      have hL : epFun u v = if u < v then (hbuild_edge u v h.1 h.2.1 h.2.2).choose
          else (hbuild_edge v u h.2.1 h.1 h.2.2.symm).choose :=
        dite_eq_left_of_eq_true (eq_true h)
      have hR : epFun v u = if v < u then (hbuild_edge v u h.2.1 h.1 h.2.2.symm).choose
          else (hbuild_edge u v h.1 h.2.1 h.2.2).choose :=
        dite_eq_left_of_eq_true (eq_true h')
      rw [hL, hR]
      split_ifs <;> first | rfl | wr_omega | exact absurd (by wr_omega : u = v) h.2.2.ne
    · have h' : ¬ (v ∈ elemWallVerts H H ∧ u ∈ elemWallVerts H H ∧ (elemWallAdj H H).Adj v u) :=
        fun ⟨hv, hu, ha⟩ => h ⟨hu, hv, ha.symm⟩
      have hL : epFun u v = ⟨[], []⟩ := dite_eq_right_of_eq_false (eq_false h)
      have hR : epFun v u = ⟨[], []⟩ := dite_eq_right_of_eq_false (eq_false h')
      rw [hL, hR]
  let ep : Sym2 ℕ → Path := Sym2.lift ⟨epFun, hepFun_symm⟩
  have hep_spec : ∀ u (hu : u ∈ elemWallVerts H H) v (hv : v ∈ elemWallVerts H H)
      (hadj : (elemWallAdj H H).Adj u v),
      (ep s(u, v)).IsPathIn G {x | x < G.n} {e | e < G.m} ∧
      (((ep s(u, v)).first = ctr u ∧ (ep s(u, v)).last = ctr v) ∨
       ((ep s(u, v)).first = ctr v ∧ (ep s(u, v)).last = ctr u)) ∧
      (∀ x ∈ (ep s(u, v)).verts, x ∈ (leg u hu v hadj).support ∨ x ∈ (leg v hv u hadj.symm).support) ∧
      (∀ x ∈ (ep s(u, v)).inner, x ≠ ctr u ∧ x ≠ ctr v) := by
    intro u hu v hv hadj
    have hcond : u ∈ elemWallVerts H H ∧ v ∈ elemWallVerts H H ∧ (elemWallAdj H H).Adj u v := ⟨hu, hv, hadj⟩
    have hep_eq : ep s(u, v) = if u < v then (hbuild_edge u v hu hv hadj).choose
        else (hbuild_edge v u hv hu hadj.symm).choose :=
      dite_eq_left_of_eq_true (eq_true hcond)
    rw [hep_eq]
    split_ifs with hlt
    · obtain ⟨h1, h2, h3, h4, h5⟩ := (hbuild_edge u v hu hv hadj).choose_spec
      exact ⟨h1, Or.inl ⟨h2, h3⟩, h4, h5⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := (hbuild_edge v u hv hu hadj.symm).choose_spec
      exact ⟨h1, Or.inr ⟨h2, h3⟩, fun x hx => (h4 x hx).symm, fun x hx => (h5 x hx).symm⟩
  let S : Subdivision (elemWallAdj H H) (elemWallVerts H H) G :=
    { vertMap := ctr
      edgePath := ep
      vertMap_lt := fun u hu => hM.2.2.1 u (hlt_grid u hu) (ctr u) ((hmem_B u _).mp (hctr_mem u hu))
      vertMap_inj := fun u hu v hv heq => by
        by_contra hne
        exact Finset.disjoint_left.mp (hB_disj u hu v hv hne) (hctr_mem u hu) (heq ▸ hctr_mem v hv)
      edgePath_valid := fun u hu v hv hadj =>
        ⟨(hep_spec u hu v hv hadj).1, (hep_spec u hu v hv hadj).2.1⟩
      edgePath_disjoint := fun u₁ hu₁ v₁ hv₁ h1 u₂ hu₂ v₂ hv₂ h2 hne x hx1 hx2 => by
        have hsp1 := hep_spec u₁ hu₁ v₁ hv₁ h1
        have hsp2 := hep_spec u₂ hu₂ v₂ hv₂ h2
        have hx1_v : x ∈ (ep s(u₁, v₁)).verts := List.mem_of_mem_tail (List.mem_of_mem_dropLast hx1)
        have hne_c1 := hsp1.2.2.2 x hx1
        have hcase : ∀ (a : ℕ) (ha : a ∈ elemWallVerts H H) (b : ℕ) (hab : (elemWallAdj H H).Adj a b)
            (c : ℕ) (hc : c ∈ elemWallVerts H H) (d : ℕ) (hcd : (elemWallAdj H H).Adj c d),
            s(a, b) ≠ s(c, d) → x ≠ ctr a →
            x ∈ (leg a ha b hab).support → x ∈ (leg c hc d hcd).support → False := by
          intro a ha b hab c hc d hcd hne' hxne hxa hxc
          by_cases hac : a = c
          · subst hac
            have hbd : b ≠ d := fun h => hne' (by rw [h])
            exact hxne (hleg_meet a ha b hab d hcd hbd x hxa hxc)
          · exact Finset.disjoint_left.mp (hB_disj a ha c hc hac)
              (hleg_mem a ha b hab x hxa) (hleg_mem c hc d hcd x hxc)
        rcases hsp1.2.2.1 x hx1_v with h1a | h1b
        · rcases hsp2.2.2.1 x hx2 with h2a | h2b
          · exact hcase u₁ hu₁ v₁ h1 u₂ hu₂ v₂ h2 hne hne_c1.1 h1a h2a
          · exact hcase u₁ hu₁ v₁ h1 v₂ hv₂ u₂ h2.symm (fun h => hne (by rw [h, Sym2.eq_swap])) hne_c1.1 h1a h2b
        · rcases hsp2.2.2.1 x hx2 with h2a | h2b
          · exact hcase v₁ hv₁ u₁ h1.symm u₂ hu₂ v₂ h2 (fun h => hne (by rw [Sym2.eq_swap, h])) hne_c1.2 h1b h2a
          · exact hcase v₁ hv₁ u₁ h1.symm v₂ hv₂ u₂ h2.symm
              (fun h => hne (by rw [Sym2.eq_swap, h, Sym2.eq_swap])) hne_c1.2 h1b h2b
      inner_disjoint_verts := fun u hu v hv hadj w hw hx => by
        have hsp := hep_spec u hu v hv hadj
        have hx_v : ctr w ∈ (ep s(u, v)).verts := List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)
        have hne_c := hsp.2.2.2 (ctr w) hx
        rcases hsp.2.2.1 (ctr w) hx_v with h1 | h2
        · by_cases hwu : w = u
          · exact hne_c.1 (hwu ▸ rfl)
          · exact Finset.disjoint_left.mp (hB_disj w hw u hu hwu) (hctr_mem w hw) (hleg_mem u hu v hadj _ h1)
        · by_cases hwv : w = v
          · exact hne_c.2 (hwv ▸ rfl)
          · exact Finset.disjoint_left.mp (hB_disj w hw v hv hwv) (hctr_mem w hw) (hleg_mem v hv u hadj.symm _ h2) }
  exact ⟨Wall.ofSubdivision hH hH S⟩

/-! ## Section 3: Complete graphs, apex grids, and `deleteVertsGraph` -/

/-- Any `K_{p^2 + 1}` minor yields an `apexGrid p` minor (same branch sets). -/
public theorem apexGrid_minor_of_completeGraph {G : Graph} {p : ℕ}
    (hK : (Wall.completeGraph (p * p + 1)).HasMinor G) :
    (apexGrid p).HasMinor G := by
  classical
  rcases hK with ⟨M, hM⟩
  let B (x : ℕ) : Finset ℕ := (M.branch.getD x []).toFinset
  have hmem : ∀ x v, v ∈ B x ↔ v ∈ M.branchSet x := fun _ _ => List.mem_toFinset
  obtain ⟨M', hM', _⟩ := mkMinorModelOfAdj (apexGrid_isValid p) B
    (fun x hx v hv => hM.2.2.1 x hx v ((hmem x v).mp hv))
    (fun x hx => by
      have hc := hM.2.2.2.1 x hx
      have heq : (B x : Set ℕ) = M.branchSet x := by ext v; exact hmem x v
      rwa [heq])
    (fun x hx y hy hxy => by
      rw [Finset.disjoint_left]
      intro v hvx hvy
      exact Set.disjoint_left.mp (hM.2.2.2.2.1 x hx y hy hxy) ((hmem x v).mp hvx) ((hmem y v).mp hvy))
    (fun j => by
      have hev : ((apexGrid p).edge j).1 < p * p + 1 ∧ ((apexGrid p).edge j).2 < p * p + 1 :=
        apexGrid_isValid p _ (List.getElem_mem j.2)
      have hne : ((apexGrid p).edge j).1 ≠ ((apexGrid p).edge j).2 :=
        (apexGrid_isSimple p).2.1 _ (List.getElem_mem j.2)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmemK : ((apexGrid p).edge j) ∈ (Wall.completeGraph (p * p + 1)).edges :=
          Wall.mem_completeGraph_edges_iff.mpr ⟨hlt, hev.2⟩
        obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmemK
        obtain ⟨hm, a, ha, b, hb, hj⟩ := hM.2.2.2.2.2 ⟨idx, hidx⟩
        have ha' : a ∈ M.branchSet ((apexGrid p).edge j).1 := by
          change a ∈ M.branchSet ((Wall.completeGraph (p * p + 1)).edges[idx]'hidx).1 at ha
          rwa [heq] at ha
        have hb' : b ∈ M.branchSet ((apexGrid p).edge j).2 := by
          change b ∈ M.branchSet ((Wall.completeGraph (p * p + 1)).edges[idx]'hidx).2 at hb
          rwa [heq] at hb
        have hab_ne : a ≠ b := fun h => Set.disjoint_left.mp
          (hM.2.2.2.2.1 _ hev.1 _ hev.2 hne) ha' (h ▸ hb')
        exact ⟨a, (hmem _ a).mpr ha', b, (hmem _ b).mpr hb',
          hab_ne, G.edge ⟨M.edge.getD idx 0, hm⟩, List.getElem_mem hm, hj⟩
      · have hmemK : (((apexGrid p).edge j).2, ((apexGrid p).edge j).1) ∈
            (Wall.completeGraph (p * p + 1)).edges :=
          Wall.mem_completeGraph_edges_iff.mpr ⟨hgt, hev.1⟩
        obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmemK
        obtain ⟨hm, a, ha, b, hb, hj⟩ := hM.2.2.2.2.2 ⟨idx, hidx⟩
        have ha' : a ∈ M.branchSet ((apexGrid p).edge j).2 := by
          change a ∈ M.branchSet ((Wall.completeGraph (p * p + 1)).edges[idx]'hidx).1 at ha
          rwa [heq] at ha
        have hb' : b ∈ M.branchSet ((apexGrid p).edge j).1 := by
          change b ∈ M.branchSet ((Wall.completeGraph (p * p + 1)).edges[idx]'hidx).2 at hb
          rwa [heq] at hb
        have hab_ne : b ≠ a := fun h => Set.disjoint_left.mp
          (hM.2.2.2.2.1 _ hev.1 _ hev.2 hne) hb' (h ▸ ha')
        exact ⟨b, (hmem _ b).mpr hb', a, (hmem _ a).mpr ha',
          hab_ne, G.edge ⟨M.edge.getD idx 0, hm⟩, List.getElem_mem hm, Or.symm hj⟩)
  exact ⟨M', hM'⟩

/-- In `deleteVertsGraph Q Z`, vertices of `Z` have no incident edges, so any `apexGrid p`-minor
(`p ≥ 1`) in `deleteVertsGraph Q Z` is completely disjoint from `Z` (hence lifts to `Q - X` when
`X ⊆ Z`). -/
public theorem hasApexGridMinorOff_of_deleteVertsGraph {Q : Graph} {X Z : Finset ℕ} {p : ℕ}
    (hp : 1 ≤ p) (hXZ : X ⊆ Z)
    (hM_ex : (apexGrid p).HasMinor (deleteVertsGraph Q Z)) :
    HasApexGridMinorOff Q X p := by
  classical
  rcases hM_ex with ⟨M, hM⟩
  have hdel_adj : ∀ u v, (deleteVertsGraph Q Z).adj.Adj u v → u ∉ Z ∧ v ∉ Z ∧ Q.adj.Adj u v := by
    intro u v ⟨hne, e, he, hj⟩
    simp only [deleteVertsGraph, List.mem_filter, Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at he
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨he.2.1, he.2.2, hne, e, he.1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨he.2.2, he.2.1, hne, e, he.1, Or.inr ⟨rfl, rfl⟩⟩
  -- Every vertex `x < (apexGrid p).n` has at least one incident edge in `apexGrid p`, so its branch
  -- in `deleteVertsGraph Q Z` cannot meet `Z`!
  have hdisjZ : ∀ x < (apexGrid p).n, Disjoint (M.branchSet x) (Z : Set ℕ) := by
    intro x hx
    rw [Set.disjoint_left]
    intro z hzx hzZ
    -- Pick a neighbor edge `j : Fin (apexGrid p).m` incident to `x`:
    have hex_j : ∃ j : Fin (apexGrid p).m, ((apexGrid p).edge j).1 = x ∨ ((apexGrid p).edge j).2 = x := by
      by_cases hlt : x < p * p
      · have hmem : (x, p * p) ∈ (apexGrid p).edges := by
          simp only [apexGrid, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inr ⟨x, hlt, rfl⟩
        obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨⟨idx, hidx⟩, Or.inl (by change ((apexGrid p).edges[idx]'hidx).1 = x; rw [heq])⟩
      · have hxeq : x = p * p := by change x < p * p + 1 at hx; wr_omega
        have hpos : 0 < p * p := Nat.mul_pos hp hp
        have hmem : (0, p * p) ∈ (apexGrid p).edges := by
          simp only [apexGrid, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inr ⟨0, hpos, rfl⟩
        obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨⟨idx, hidx⟩, Or.inr (by change ((apexGrid p).edges[idx]'hidx).2 = x; rw [heq, hxeq])⟩
    obtain ⟨j, hjx⟩ := hex_j
    obtain ⟨hm, a, ha, b, hb, hj⟩ := hM.2.2.2.2.2 j
    have hev := apexGrid_isValid p _ (List.getElem_mem j.2)
    have hne_e : ((apexGrid p).edge j).1 ≠ ((apexGrid p).edge j).2 :=
      (apexGrid_isSimple p).2.1 _ (List.getElem_mem j.2)
    have hab_ne : a ≠ b := fun h => Set.disjoint_left.mp
      (hM.2.2.2.2.1 _ hev.1 _ hev.2 hne_e) ha (h ▸ hb)
    have hab : (deleteVertsGraph Q Z).adj.Adj a b :=
      ⟨hab_ne, (deleteVertsGraph Q Z).edge ⟨M.edge.getD j 0, hm⟩, List.getElem_mem hm, hj⟩
    have ha_notZ := (hdel_adj a b hab).1
    have hb_notZ := (hdel_adj a b hab).2.1
    -- In `M.branchSet x`, `z` must reach `a` (or `b`), which is distinct from `z`, forcing an edge incident to `z`!
    have hreach_edge : ∀ w ∈ M.branchSet x, w ≠ z → False := by
      intro w hwx hwz
      obtain ⟨pwalk⟩ := (hM.2.2.2.1 x hx).preconnected ⟨z, hzx⟩ ⟨w, hwx⟩
      cases pwalk with
      | nil => exact hwz rfl
      | cons hadj _ => exact (hdel_adj _ _ hadj).1 hzZ
    rcases hjx with h1 | h2
    · exact hreach_edge a (h1 ▸ ha) (fun h => ha_notZ (h ▸ hzZ))
    · exact hreach_edge b (h2 ▸ hb) (fun h => hb_notZ (h ▸ hzZ))
  -- Build the minor model in `Q` with the exact same branches!
  let B (x : ℕ) : Finset ℕ := (M.branch.getD x []).toFinset
  have hmem : ∀ x v, v ∈ B x ↔ v ∈ M.branchSet x := fun _ _ => List.mem_toFinset
  obtain ⟨M', hM', hbset⟩ := mkMinorModelOfAdj (G := Q) (apexGrid_isValid p) B
    (fun x hx v hv => hM.2.2.1 x hx v ((hmem x v).mp hv))
    (fun x hx => by
      have hc := hM.2.2.2.1 x hx
      obtain ⟨⟨v₀, hv₀⟩⟩ := hc.nonempty
      have : Nonempty (B x : Set ℕ) := ⟨⟨v₀, (hmem x v₀).mpr hv₀⟩⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨w⟩ := hc.preconnected ⟨a.1, (hmem x a.1).mp a.2⟩ ⟨b.1, (hmem x b.1).mp b.2⟩
      suffices ∀ {s t : M.branchSet x} (_ : ((deleteVertsGraph Q Z).adj.induce (M.branchSet x)).Walk s t),
          (Q.adj.induce (B x : Set ℕ)).Reachable
            ⟨s.1, (hmem x s.1).mpr s.2⟩ ⟨t.1, (hmem x t.1).mpr t.2⟩ from this w
      intro s t w
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v _ huv _ ih =>
        exact (show (Q.adj.induce (B x : Set ℕ)).Adj ⟨u.1, (hmem x u.1).mpr u.2⟩
          ⟨v.1, (hmem x v.1).mpr v.2⟩ from (hdel_adj u.1 v.1 huv).2.2).reachable.trans ih)
    (fun x hx y hy hxy => by
      rw [Finset.disjoint_left]
      intro v hvx hvy
      exact Set.disjoint_left.mp (hM.2.2.2.2.1 x hx y hy hxy) ((hmem x v).mp hvx) ((hmem y v).mp hvy))
    (fun j => by
      have hev := apexGrid_isValid p _ (List.getElem_mem j.2)
      have hne_e : ((apexGrid p).edge j).1 ≠ ((apexGrid p).edge j).2 :=
        (apexGrid_isSimple p).2.1 _ (List.getElem_mem j.2)
      obtain ⟨hm, a, ha, b, hb, hj⟩ := hM.2.2.2.2.2 j
      have hab_ne : a ≠ b := fun h => Set.disjoint_left.mp
        (hM.2.2.2.2.1 _ hev.1 _ hev.2 hne_e) ha (h ▸ hb)
      have hab : (deleteVertsGraph Q Z).adj.Adj a b :=
        ⟨hab_ne, (deleteVertsGraph Q Z).edge ⟨M.edge.getD j 0, hm⟩, List.getElem_mem hm, hj⟩
      exact ⟨a, (hmem _ a).mpr ha, b, (hmem _ b).mpr hb, (hdel_adj a b hab).2.2⟩)
  refine ⟨M', hM', fun x hx => ?_⟩
  rw [hbset x hx, Set.disjoint_left]
  intro v hv hvX
  exact Set.disjoint_left.mp (hdisjZ x hx) ((hmem x v).mp hv) (hXZ hvX)

/-! ## Section 4: Extracting a flat compass avoiding `N_Q(y)` -/

/-- Lift a minor model in `inducedSubgraph Q (Finset.range Q.n \ Z)` into `deleteVertsGraph Q Z`. -/
private lemma hasMinor_deleteVertsGraph_of_induced {H Q : Graph} (hH : H.IsValid) (hH_s : H.IsSimple)
    (hQ : Q.IsValid) (Z : Finset ℕ)
    (hm : H.HasMinor (inducedSubgraph Q (Finset.range Q.n \ Z))) :
    H.HasMinor (deleteVertsGraph Q Z) := by
  classical
  let U : Finset ℕ := Finset.range Q.n \ Z
  let φ : ℕ → ℕ := fun i => (inducedOrigV Q U).getD i 0
  rcases hm with ⟨M, hM⟩
  let B (x : ℕ) : Finset ℕ := (M.branch.getD x []).toFinset.image φ
  have hmem : ∀ x i, i ∈ (M.branch.getD x []).toFinset ↔ i ∈ M.branchSet x := fun _ _ => List.mem_toFinset
  have hadj_del : ∀ i j, i < (inducedSubgraph Q U).n → j < (inducedSubgraph Q U).n →
      (inducedSubgraph Q U).adj.Adj i j → (deleteVertsGraph Q Z).adj.Adj (φ i) (φ j) := by
    intro i j hi hj hadj
    have hq := (inducedSubgraph_adj_iff hQ hi hj).mp hadj
    have hiU := (inducedOrigV_getD_mem hi).2
    have hjU := (inducedOrigV_getD_mem hj).2
    have hiZ : φ i ∉ Z := (Finset.mem_sdiff.mp hiU).2
    have hjZ : φ j ∉ Z := (Finset.mem_sdiff.mp hjU).2
    rcases hq with ⟨hne, e, he, hjoin⟩
    have he' : e ∈ (deleteVertsGraph Q Z).edges := by
      rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Wall.mem_deleteVertsGraph_edges_of_notMem he (h1.symm ▸ hiZ) (h2.symm ▸ hjZ)
      · exact Wall.mem_deleteVertsGraph_edges_of_notMem he (h1.symm ▸ hjZ) (h2.symm ▸ hiZ)
    exact ⟨hne, e, he', hjoin⟩
  obtain ⟨M', hM', _⟩ := mkMinorModelOfAdj (G := deleteVertsGraph Q Z) hH B
    (fun x hx v hv => by
      rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
      exact (inducedOrigV_getD_mem (hM.2.2.1 x hx i ((hmem x i).mp hi))).1)
    (fun x hx => by
      have hc := hM.2.2.2.1 x hx
      obtain ⟨⟨i₀, hi₀⟩⟩ := hc.nonempty
      have : Nonempty (B x : Set ℕ) := ⟨⟨φ i₀, Finset.mem_image_of_mem _ ((hmem x i₀).mpr hi₀)⟩⟩
      refine ⟨fun a b => ?_⟩
      rcases Finset.mem_image.mp a.2 with ⟨ia, hia, haeq⟩
      rcases Finset.mem_image.mp b.2 with ⟨ib, hib, hbeq⟩
      obtain ⟨w⟩ := hc.preconnected ⟨ia, (hmem x ia).mp hia⟩ ⟨ib, (hmem x ib).mp hib⟩
      suffices ∀ {s t : M.branchSet x} (_ : ((inducedSubgraph Q U).adj.induce (M.branchSet x)).Walk s t),
          ((deleteVertsGraph Q Z).adj.induce (B x : Set ℕ)).Reachable
            ⟨φ s.1, Finset.mem_image_of_mem _ ((hmem x s.1).mpr s.2)⟩
            ⟨φ t.1, Finset.mem_image_of_mem _ ((hmem x t.1).mpr t.2)⟩ by
        simpa [Subtype.ext_iff, haeq, hbeq] using this w
      intro s t w
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v _ huv _ ih =>
        exact (show ((deleteVertsGraph Q Z).adj.induce (B x : Set ℕ)).Adj
          ⟨φ u.1, Finset.mem_image_of_mem _ ((hmem x u.1).mpr u.2)⟩
          ⟨φ v.1, Finset.mem_image_of_mem _ ((hmem x v.1).mpr v.2)⟩ from
          hadj_del u.1 v.1 (hM.2.2.1 x hx u.1 u.2) (hM.2.2.1 x hx v.1 v.2) huv).reachable.trans ih)
    (fun x hx y hy hxy => by
      rw [Finset.disjoint_left]
      intro v hvx hvy
      rcases Finset.mem_image.mp hvx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hvy with ⟨b, hb, hba⟩
      have haM := (hmem x a).mp ha
      have hbM := (hmem y b).mp hb
      have hab : a = b := by
        have h1 := inducedNewId_origV_getD (hM.2.2.1 x hx a haM)
        have h2 := inducedNewId_origV_getD (hM.2.2.1 y hy b hbM)
        dsimp only [φ] at hba; rw [← h1, ← h2, hba]
      subst hab
      exact Set.disjoint_left.mp (hM.2.2.2.2.1 x hx y hy hxy) haM hbM)
    (fun j => by
      have hev := hH _ (List.getElem_mem j.2)
      have hne_e := hH_s.2.1 _ (List.getElem_mem j.2)
      obtain ⟨hm, a, ha, b, hb, hj⟩ := hM.2.2.2.2.2 j
      have hab_ne : a ≠ b := fun h => Set.disjoint_left.mp
        (hM.2.2.2.2.1 _ hev.1 _ hev.2 hne_e) ha (h ▸ hb)
      have hab : (inducedSubgraph Q U).adj.Adj a b :=
        ⟨hab_ne, (inducedSubgraph Q U).edge ⟨M.edge.getD j 0, hm⟩, List.getElem_mem hm, hj⟩
      exact ⟨φ a, Finset.mem_image_of_mem _ ((hmem _ a).mpr ha),
        φ b, Finset.mem_image_of_mem _ ((hmem _ b).mpr hb),
        hadj_del a b (hM.2.2.1 _ hev.1 a ha) (hM.2.2.1 _ hev.2 b hb) hab⟩)
  exact ⟨M', hM'⟩

/-- `deleteVertsGraph (deleteVertsGraph G Z₁) Z₂` has the exact same edges as `deleteVertsGraph G (Z₁ ∪ Z₂)`. -/
private lemma deleteVertsGraph_nested_eq (G : Graph) (Z₁ Z₂ : Finset ℕ) :
    deleteVertsGraph (deleteVertsGraph G Z₁) Z₂ = deleteVertsGraph G (Z₁ ∪ Z₂) := by
  simp only [deleteVertsGraph, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro e _
  by_cases h1 : e.1 ∈ Z₁ <;> by_cases h2 : e.2 ∈ Z₁ <;> by_cases h3 : e.1 ∈ Z₂ <;> by_cases h4 : e.2 ∈ Z₂ <;>
    simp [h1, h2, h3, h4]

/-- Vertices of a wall in `deleteVertsGraph Q Z` are disjoint from `Z` (every wall vertex has
degree ≥ 2, hence cannot be isolated in `deleteVertsGraph Q Z`). -/
private lemma wall_verts_disjoint_delete {Q : Graph} {Z : Finset ℕ} {h r : ℕ}
    (_hh : 2 ≤ h) (hr : 2 ≤ r) (W : Wall (deleteVertsGraph Q Z) h r) :
    Disjoint W.verts (Z : Set ℕ) := by
  have hdel_notZ : ∀ u v, (deleteVertsGraph Q Z).adj.Adj u v → u ∉ Z ∧ v ∉ Z := by
    intro u v ⟨_, e, he, hj⟩
    simp only [deleteVertsGraph, List.mem_filter, Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at he
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨he.2.1, he.2.2⟩
    · exact ⟨he.2.2, he.2.1⟩
  have hpath_notZ : ∀ (P : Path), P.IsPathIn (deleteVertsGraph Q Z) {x | x < Q.n} {e | e < (deleteVertsGraph Q Z).m} →
      P.first ≠ P.last → ∀ x ∈ P.verts, x ∉ Z := by
    intro P hP hne x hx hxZ
    have hlen2 : 2 ≤ P.verts.length := by
      cases hv : P.verts with
      | nil => exact absurd hv hP.1
      | cons a as =>
        cases as with
        | nil => exact absurd (by simp [Path.first, Path.last, hv]) hne
        | cons _ _ => simp
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
    have hedge : ∃ k : Fin P.edges.length,
        P.verts[idx]'hidx = P.verts.getD k.1 0 ∨ P.verts[idx]'hidx = P.verts.getD (k.1 + 1) 0 := by
      by_cases h0 : idx < P.edges.length
      · exact ⟨⟨idx, h0⟩, Or.inl (by rw [List.getD_eq_getElem _ _ hidx])⟩
      · have hpos : 0 < P.edges.length := by have := hP.2.2.1; wr_omega
        have heq : idx = P.edges.length := by have := hP.2.2.1; wr_omega
        exact ⟨⟨P.edges.length - 1, by wr_omega⟩, Or.inr (by
          rw [show P.edges.length - 1 + 1 = idx by wr_omega, List.getD_eq_getElem _ _ hidx])⟩
    obtain ⟨k, hk⟩ := hedge
    obtain ⟨hm, _, hj⟩ := hP.2.2.2.2 k
    let ek := (deleteVertsGraph Q Z).edge ⟨P.edges[k], hm⟩
    have he_mem : ek.1 ∉ Z ∧ ek.2 ∉ Z := by
      have hmem : ek ∈ (deleteVertsGraph Q Z).edges := List.getElem_mem hm
      simp only [deleteVertsGraph, List.mem_filter, Bool.not_eq_true', Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at hmem
      exact hmem.2
    rcases hk with hEq | hEq <;> rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact he_mem.1 (by change ((deleteVertsGraph Q Z).edge ⟨P.edges[k], hm⟩).1 ∈ Z; rw [h1, ← hEq]; exact hxZ)
    · exact he_mem.2 (by change ((deleteVertsGraph Q Z).edge ⟨P.edges[k], hm⟩).2 ∈ Z; rw [h2, ← hEq]; exact hxZ)
    · exact he_mem.2 (by change ((deleteVertsGraph Q Z).edge ⟨P.edges[k], hm⟩).2 ∈ Z; rw [h2, ← hEq]; exact hxZ)
    · exact he_mem.1 (by change ((deleteVertsGraph Q Z).edge ⟨P.edges[k], hm⟩).1 ∈ Z; rw [h1, ← hEq]; exact hxZ)
  rw [Set.disjoint_left]
  intro x hx
  rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hx⟩
  · -- Every vertex `u ∈ elemWallVerts h r` (`2 ≤ h, 2 ≤ r`) has at least one neighbor in `elemWallAdj h r`!
    obtain ⟨i, j, rfl, hi, hj, hc⟩ := mem_elemWallVerts_iff.mp hu
    have hex_nb : ∃ v ∈ elemWallVerts h r, (elemWallAdj h r).Adj (gridVertex (2 * r) i j) v := by
      by_cases hj0 : j + 1 < 2 * r ∧ isElemWallCorner h r i (j + 1) = false
      · refine ⟨gridVertex (2 * r) i (j + 1), gridVertex_mem_elemWallVerts hi hj0.1 hj0.2,
          i, j, i, j + 1, rfl, rfl, hi, hj, hi, hj0.1, hc, hj0.2, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      · have hjge2 : 2 ≤ j := by
          by_contra hlt2; push Not at hlt2
          apply hj0; refine ⟨by wr_omega, ?_⟩
          rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> wr_omega
        have hcprev : isElemWallCorner h r i (j - 1) = false := by
          rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> wr_omega
        refine ⟨gridVertex (2 * r) i (j - 1), gridVertex_mem_elemWallVerts hi (by wr_omega) hcprev,
          i, j, i, j - 1, rfl, rfl, hi, hj, hi, by wr_omega, hc, hcprev, Or.inl ⟨rfl, Or.inr (by wr_omega)⟩⟩
    obtain ⟨v, hv, hadj⟩ := hex_nb
    have hval := W.subdiv.edgePath_valid _ hu v hv hadj
    have hne : (W.subdiv.edgePath s(gridVertex (2 * r) i j, v)).first ≠
        (W.subdiv.edgePath s(gridVertex (2 * r) i j, v)).last := by
      have huv_ne : W.subdiv.vertMap (gridVertex (2 * r) i j) ≠ W.subdiv.vertMap v :=
        fun h => hadj.ne (W.subdiv.vertMap_inj _ hu v hv h)
      rcases hval.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2]]
      · exact huv_ne
      · exact huv_ne.symm
    have hmem_v : W.subdiv.vertMap (gridVertex (2 * r) i j) ∈
        (W.subdiv.edgePath s(gridVertex (2 * r) i j, v)).verts := by
      have hne_l := hval.1.1
      rcases hval.2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [← h1]; cases hvs : (W.subdiv.edgePath s(gridVertex (2 * r) i j, v)).verts with
        | nil => exact absurd hvs hne_l
        | cons a _ => simp [Path.first, hvs]
      · rw [← h2]; change (W.subdiv.edgePath s(_, _)).verts.getLastD 0 ∈ _
        have : ∀ l : List ℕ, l ≠ [] → l.getLastD 0 ∈ l := fun l hl => by
          induction l with | nil => exact absurd rfl hl | cons a as ih =>
            cases as with | nil => simp | cons b bs => exact List.mem_cons_of_mem a (ih (by simp))
        exact this _ hne_l
    exact hpath_notZ _ hval.1 hne _ hmem_v
  · have hval := W.subdiv.edgePath_valid u hu v hv hadj
    have huv_ne : W.subdiv.vertMap u ≠ W.subdiv.vertMap v :=
      fun h => hadj.ne (W.subdiv.vertMap_inj u hu v hv h)
    have hne : (W.subdiv.edgePath s(u, v)).first ≠ (W.subdiv.edgePath s(u, v)).last := by
      rcases hval.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2]]
      · exact huv_ne
      · exact huv_ne.symm
    exact hpath_notZ _ hval.1 hne x hx

/-- Compass of a wall in `deleteVertsGraph Q Z` is disjoint from `Z`. -/
private lemma compassVerts_disjoint_delete {Q : Graph} {Z : Finset ℕ} {h r : ℕ}
    (hh : 2 ≤ h) (hr : 2 ≤ r) (W : Wall (deleteVertsGraph Q Z) h r) :
    Disjoint W.compassVerts (Z : Set ℕ) := by
  have hW_disj := wall_verts_disjoint_delete hh hr W
  rw [Set.disjoint_left]
  intro x hx hxZ
  rcases hx with hper | ⟨_, _, u, hu, hreach⟩
  · exact Set.disjoint_left.mp hW_disj (W.perimeterVerts_subset_verts hh hr hper) hxZ
  · cases hreach with
    | refl => exact Set.disjoint_left.mp hW_disj hu.1 hxZ
    | tail _ hstep =>
      rcases hstep.2.2.2.2 with ⟨_, e, he, hj⟩
      simp only [deleteVertsGraph, List.mem_filter, Bool.not_eq_true', Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at he
      rcases hj with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact he.2.2 hxZ
      · exact he.2.1 hxZ

set_option maxHeartbeats 800000 in
/-- **Flat compass away from `N_Q(y)` (the apex-or-folio step of Lemma 14.1):**
Given a valid graph `Q`, `X ⊆ V(Q)`, marker vertex `y < Q.n` (`y ∉ X`), `p ≥ 2`, and even
`h_comp ≥ 4`, set `H_flat = p * (h_comp + 4) + 4` and `H_big = claim13AHeight (p^2 + 1) H_flat`.
If `Q - X` has no `apexGrid p` minor (`¬ HasApexGridMinorOff Q X p`) and
`tw(Q - (X ∪ {y})) > planarForcingBound ((2 * H_big)^2)`, then there exist `A_wall ⊆ V(Q) \ (X ∪ {y})`
with `|A_wall| ≤ (p^2 + 1).choose 2` and a flat wall
`W : Wall (deleteVertsGraph Q (insert y X ∪ A_wall)) h_comp h_comp` whose compass is disjoint from
`X ∪ {y} ∪ A_wall` and completely avoids `N_Q(y)`. -/
public theorem exists_flat_compass_avoiding_nbrs {Q : Graph} (hQ : Q.IsValid)
    {X : Finset ℕ} (_hX : X ⊆ Finset.range Q.n) {y p h_comp : ℕ}
    (hy : y < Q.n) (hyX : y ∉ X) (hp : 2 ≤ p) (hhc : 4 ≤ h_comp) (hhc_even : Even h_comp)
    (hnoApex : ¬ HasApexGridMinorOff Q X p)
    (htw : (inducedSubgraph Q (Finset.range Q.n \ insert y X)).TreewidthGt
      (planarForcingBound ((2 * claim13AHeight (p * p + 1) (p * (h_comp + 4) + 4)) ^ 2))) :
    ∃ (A_wall : Finset ℕ) (W : Wall (deleteVertsGraph Q (insert y X ∪ A_wall)) h_comp h_comp),
      A_wall ⊆ Finset.range Q.n \ insert y X ∧
      A_wall.card ≤ (p * p + 1).choose 2 ∧
      W.IsFlat ∧
      Disjoint W.compassVerts ((insert y X ∪ A_wall) : Set ℕ) ∧
      ∀ v ∈ W.compassVerts, ¬ Q.adj.Adj y v := by
  classical
  wr_set s := h_comp + 4
  have hs_even : Even s := by obtain ⟨k, hk⟩ := hhc_even; exact ⟨k + 2, by wr_omega⟩
  wr_set H_flat := p * s + 4
  wr_set H_big := claim13AHeight (p * p + 1) H_flat
  have hH_big_ge : 3 ≤ H_big := claim13AHeight_ge_three _ _
  have hH_flat_ge : 3 ≤ H_flat := by wr_omega
  -- Step 1: Planar forcing (`grid_minor_of_treewidthGt`) → `2 H_big × 2 H_big` grid minor in `L - X`.
  have hL_valid := inducedSubgraph_isValid hQ (Finset.range Q.n \ insert y X)
  have htw' : (inducedSubgraph Q (Finset.range Q.n \ insert y X)).TreewidthGt
      (planarForcingBound ((2 * H_big) * (2 * H_big))) := by
    simpa [sq] using htw
  have hgrid_L := grid_minor_of_treewidthGt hL_valid htw'
  have hgrid_del := hasMinor_deleteVertsGraph_of_induced (grid_isValid _ _) (grid_isSimple _ _)
    hQ (insert y X) hgrid_L
  -- Step 2: Extract `W_big : Wall (deleteVertsGraph Q (insert y X)) H_big H_big`.
  have hQ1_valid := deleteVertsGraph_isValid hQ (insert y X)
  obtain ⟨W_big⟩ := wall_of_grid_minor hQ1_valid (by wr_omega : 2 ≤ H_big) hgrid_del
  -- Step 3: No `K_{p^2 + 1}` minor in `deleteVertsGraph Q (insert y X)`, so apply `claim_13_A`!
  have hnoKp : ¬ (Wall.completeGraph (p * p + 1)).HasMinor (deleteVertsGraph Q (insert y X)) := by
    intro hK
    exact hnoApex (hasApexGridMinorOff_of_deleteVertsGraph (by wr_omega)
      (Finset.subset_insert y X) (apexGrid_minor_of_completeGraph hK))
  obtain ⟨A_raw, W_sub, hdisjA, hA_lt, hA_card, _, _, hW_flat, _, _⟩ :=
    claim_13_A hQ1_valid hH_flat_ge hnoKp W_big
  let A_wall : Finset ℕ := A_raw \ insert y X
  have hA_sub : A_wall ⊆ Finset.range Q.n \ insert y X := fun v hv => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hA_lt v h1), h2⟩
  have hA_wall_card : A_wall.card ≤ (p * p + 1).choose 2 :=
    le_trans (Finset.card_le_card Finset.sdiff_subset) hA_card
  have h0_lt : 0 < (p * p + 1) ^ 2 := by positivity
  let W0_raw := (W_sub ⟨0, h0_lt⟩).toDeleteVerts (hdisjA ⟨0, h0_lt⟩)
  have hW0_raw_flat : W0_raw.IsFlat := hW_flat ⟨0, h0_lt⟩
  have hunion_eq : insert y X ∪ A_wall = insert y X ∪ A_raw := by
    ext v; simp [A_wall]
  have hgraph_eq : deleteVertsGraph (deleteVertsGraph Q (insert y X)) A_raw =
      deleteVertsGraph Q (insert y X ∪ A_wall) := by
    rw [deleteVertsGraph_nested_eq, hunion_eq]
  -- Cast `W0_raw` across `hgraph_eq` into `G_clean := deleteVertsGraph Q (insert y X ∪ A_wall)`.
  have hcast : ∀ {G₁ G₂ : Graph} (heq : G₁ = G₂) {h' r' : ℕ} (W' : Wall G₁ h' r'),
      W'.IsFlat → ∃ W'' : Wall G₂ h' r', W''.IsFlat := by
    rintro G₁ _ rfl _ _ W' hf; exact ⟨W', hf⟩
  wr_set G_clean := deleteVertsGraph Q (insert y X ∪ A_wall) with hGclean_def
  have hGclean_valid : G_clean.IsValid := deleteVertsGraph_isValid hQ _
  obtain ⟨W0, hW0_flat⟩ := hcast hgraph_eq W0_raw hW0_raw_flat
  -- Step 4: Extract `p × p` strictly interior proper subwalls `W_ij` of height `h_comp` inside `W0`.
  have hnc_shift : ∀ (a b : Fin p) (i j : ℕ), i < h_comp → j < 2 * h_comp →
      isElemWallCorner h_comp h_comp i j = false →
      isElemWallCorner H_flat H_flat (2 + a.1 * s + i) (2 + 2 * b.1 * s + j) = false := by
    intro a b i j hi hj _
    rw [isElemWallCorner_eq_false_iff]
    have ha_le : a.1 + 1 ≤ p := a.2
    have hb_le : b.1 + 1 ≤ p := b.2
    have h1 : (a.1 + 1) * s ≤ p * s := Nat.mul_le_mul_right s ha_le
    have h2 : (b.1 + 1) * s ≤ p * s := Nat.mul_le_mul_right s hb_le
    rw [Nat.succ_mul] at h1 h2
    split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> wr_omega
  have hmul2 : ∀ k : ℕ, 2 * k * s = 2 * (k * s) := fun k => mul_assoc 2 k s
  have hsucc1 : ∀ k : ℕ, (k + 1) * s = k * s + s := fun k => by ring
  have hsucc2 : ∀ k : ℕ, 2 * (k + 1) * s = 2 * (k * s) + 2 * s := fun k => by ring
  have hpar_shift : ∀ (a b : Fin p), (2 + a.1 * s) % 2 = (2 + 2 * b.1 * s) % 2 := by
    intro a b; obtain ⟨k, hk⟩ := hs_even
    rw [show a.1 * s = 2 * (a.1 * k) by rw [hk]; ring,
      show 2 * b.1 * s = 2 * (b.1 * s) by ring]; wr_omega
  have hrh_shift : ∀ (a : Fin p), 2 + a.1 * s + h_comp + 1 ≤ H_flat := by
    intro a
    have h1 : (a.1 + 1) * s ≤ p * s := Nat.mul_le_mul_right s a.2
    rw [hsucc1] at h1; wr_omega
  have hjr_shift : ∀ (b : Fin p), 2 + 2 * b.1 * s + 2 * h_comp + 2 ≤ 2 * H_flat := by
    intro b
    have h2 : (b.1 + 1) * s ≤ p * s := Nat.mul_le_mul_right s b.2
    rw [hsucc1] at h2; rw [hmul2]; wr_omega
  let Wij (a b : Fin p) : Wall G_clean h_comp h_comp :=
    W0.properSubwall h_comp h_comp (2 + a.1 * s) (2 + 2 * b.1 * s)
      (by wr_omega) (by wr_omega) (hpar_shift a b) (by have := hrh_shift a; wr_omega)
      (by have := hjr_shift b; wr_omega) (hnc_shift a b)
  have hWij_strict : ∀ a b : Fin p, (Wij a b).IsStrictlyInteriorProperSubwall W0 := by
    intro a b
    have hprop := W0.properSubwall_isProperSubwall h_comp h_comp (2 + a.1 * s) (2 + 2 * b.1 * s)
      (by wr_omega) (by wr_omega) (hpar_shift a b) (by have := hrh_shift a; wr_omega)
      (by have := hjr_shift b; wr_omega) (hnc_shift a b)
    exact ⟨2 + a.1 * s, 2 + 2 * b.1 * s, hpar_shift a b, by wr_omega, by wr_omega, hrh_shift a, hjr_shift b,
      fun i j hi hj hc => ⟨hnc_shift a b i j hi hj hc,
        W0.properSubwall_vertMap h_comp h_comp (2 + a.1 * s) (2 + 2 * b.1 * s) _ _ _ _ _ _ hj⟩,
      fun i₁ j₁ i₂ j₂ he =>
        W0.properSubwall_edgePath h_comp h_comp (2 + a.1 * s) (2 + 2 * b.1 * s) _ _ _ _ _ _ he.2.1 he.2.2.2.1⟩
  have hWij_flat_div : ∀ a b : Fin p, (Wij a b).IsFlat ∧ (Wij a b).IsDividing W0 := fun a b =>
    hW0_flat.strictlyInteriorProperSubwall_flat_and_dividing hGclean_valid
      (by wr_omega) (by wr_omega) hH_flat_ge hH_flat_ge (hWij_strict a b)
  -- Either some `(a, b)` has `Wij a b`'s compass completely avoiding `N_Q(y)`, or ALL `p × p` hit `N_Q(y)`!
  by_cases hgood : ∃ a b : Fin p, ∀ v ∈ (Wij a b).compassVerts, ¬ Q.adj.Adj y v
  · obtain ⟨a, b, havoid⟩ := hgood
    exact ⟨A_wall, Wij a b, hA_sub, hA_wall_card, (hWij_flat_div a b).1,
      by simpa only [Finset.coe_union, Finset.coe_insert] using
        compassVerts_disjoint_delete (by wr_omega) (by wr_omega) (Wij a b), havoid⟩
  · -- Contradiction: every `(Wij a b).compassVerts` meets `N_Q(y)` → build `HasApexGridMinorOff Q X p`!
    exfalso
    push Not at hgood
    apply hnoApex
    -- Pairwise disjointness of `Wij a b` vertices (distinct coordinate rectangles!).
    have hWij_coords : ∀ (a b : Fin p) (x : ℕ), x ∈ (Wij a b).verts →
        (∃ r c, 2 + a.1 * s ≤ r ∧ r < 2 + a.1 * s + h_comp ∧
          2 + 2 * b.1 * s ≤ c ∧ c < 2 + 2 * b.1 * s + 2 * h_comp ∧
          isElemWallCorner H_flat H_flat r c = false ∧
          x = W0.subdiv.vertMap (gridVertex (2 * H_flat) r c)) ∨
        (∃ r₁ c₁ r₂ c₂,
          2 + a.1 * s ≤ r₁ ∧ r₁ < 2 + a.1 * s + h_comp ∧
          2 + 2 * b.1 * s ≤ c₁ ∧ c₁ < 2 + 2 * b.1 * s + 2 * h_comp ∧
          2 + a.1 * s ≤ r₂ ∧ r₂ < 2 + a.1 * s + h_comp ∧
          2 + 2 * b.1 * s ≤ c₂ ∧ c₂ < 2 + 2 * b.1 * s + 2 * h_comp ∧
          isElemWallEdge H_flat H_flat r₁ c₁ r₂ c₂ ∧
          x ∈ (W0.subdiv.edgePath s(gridVertex (2 * H_flat) r₁ c₁, gridVertex (2 * H_flat) r₂ c₂)).verts) := by
      intro a b x hx
      rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hx⟩
      · obtain ⟨i, j, rfl, hi, hj, hc⟩ := mem_elemWallVerts_iff.mp hu
        left
        exact ⟨2 + a.1 * s + i, 2 + 2 * b.1 * s + j, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
          hnc_shift a b i j hi hj hc,
          W0.properSubwall_vertMap h_comp h_comp _ _ _ _ _ _ _ _ hj⟩
      · rcases hadj with ⟨i₁, j₁, i₂, j₂, rfl, rfl, hi₁, hj₁, hi₂, hj₂, hc₁, hc₂, hdir⟩
        right
        have he : isElemWallEdge H_flat H_flat (2 + a.1 * s + i₁) (2 + 2 * b.1 * s + j₁)
            (2 + a.1 * s + i₂) (2 + 2 * b.1 * s + j₂) := by
          refine ⟨by have := hrh_shift a; wr_omega, by have := hjr_shift b; wr_omega,
            by have := hrh_shift a; wr_omega, by have := hjr_shift b; wr_omega,
            hnc_shift a b i₁ j₁ hi₁ hj₁ hc₁, hnc_shift a b i₂ j₂ hi₂ hj₂ hc₂, ?_⟩
          rcases hdir with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
          · exact Or.inl ⟨rfl, by wr_omega⟩
          · refine Or.inr ⟨rfl, ?_⟩
            have hpar := hpar_shift a b
            rcases hs with ⟨rfl, hp'⟩ | ⟨rfl, hp'⟩
            · exact Or.inl ⟨by wr_omega, by wr_omega⟩
            · exact Or.inr ⟨by wr_omega, by wr_omega⟩
        refine ⟨2 + a.1 * s + i₁, 2 + 2 * b.1 * s + j₁, 2 + a.1 * s + i₂, 2 + 2 * b.1 * s + j₂,
          by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, he, ?_⟩
        rw [← W0.properSubwall_edgePath h_comp h_comp (2 + a.1 * s) (2 + 2 * b.1 * s) _ _ _ _ _ _ hj₁ hj₂]
        exact hx
    -- Helper: disjointness of wall vertices belonging to disjoint coordinate sets `C₁, C₂ ⊆ elemWallVerts H_flat H_flat`.
    have hdisj_of_coords : ∀ (C₁ C₂ : Set (ℕ × ℕ)),
        (∀ p ∈ C₁, p.1 < H_flat ∧ p.2 < 2 * H_flat ∧ isElemWallCorner H_flat H_flat p.1 p.2 = false) →
        (∀ p ∈ C₂, p.1 < H_flat ∧ p.2 < 2 * H_flat ∧ isElemWallCorner H_flat H_flat p.1 p.2 = false) →
        Disjoint C₁ C₂ →
        ∀ x, ((∃ p ∈ C₁, x = W0.subdiv.vertMap (gridVertex (2 * H_flat) p.1 p.2)) ∨
              (∃ p ∈ C₁, ∃ q ∈ C₁, (elemWallAdj H_flat H_flat).Adj (gridVertex (2 * H_flat) p.1 p.2)
                (gridVertex (2 * H_flat) q.1 q.2) ∧
                x ∈ (W0.subdiv.edgePath s(gridVertex (2 * H_flat) p.1 p.2, gridVertex (2 * H_flat) q.1 q.2)).verts)) →
             ((∃ p ∈ C₂, x = W0.subdiv.vertMap (gridVertex (2 * H_flat) p.1 p.2)) ∨
              (∃ p ∈ C₂, ∃ q ∈ C₂, (elemWallAdj H_flat H_flat).Adj (gridVertex (2 * H_flat) p.1 p.2)
                (gridVertex (2 * H_flat) q.1 q.2) ∧
                x ∈ (W0.subdiv.edgePath s(gridVertex (2 * H_flat) p.1 p.2, gridVertex (2 * H_flat) q.1 q.2)).verts)) →
             False := by
      intro C₁ C₂ hC1 hC2 hCdisj x hx1 hx2
      have hv_in : ∀ (C : Set (ℕ × ℕ)) (hC : ∀ p ∈ C, p.1 < H_flat ∧ p.2 < 2 * H_flat ∧ isElemWallCorner H_flat H_flat p.1 p.2 = false)
          {p} (hp : p ∈ C), gridVertex (2 * H_flat) p.1 p.2 ∈ elemWallVerts H_flat H_flat :=
        fun C hC p hp => gridVertex_mem_elemWallVerts (hC p hp).1 (hC p hp).2.1 (hC p hp).2.2
      have hne_gv : ∀ p ∈ C₁, ∀ q ∈ C₂, gridVertex (2 * H_flat) p.1 p.2 ≠ gridVertex (2 * H_flat) q.1 q.2 := by
        intro p hp q hq heq
        obtain ⟨h1, h2⟩ := gridVertex_inj (hC1 p hp).2.1 (hC2 q hq).2.1 heq
        exact Set.disjoint_left.mp hCdisj hp (Prod.ext h1 h2 ▸ hq)
      have hinner_or_end : ∀ (u v : ℕ), u ∈ elemWallVerts H_flat H_flat → v ∈ elemWallVerts H_flat H_flat →
          (elemWallAdj H_flat H_flat).Adj u v →
          ∀ z ∈ (W0.subdiv.edgePath s(u, v)).verts,
            z = W0.subdiv.vertMap u ∨ z = W0.subdiv.vertMap v ∨ z ∈ (W0.subdiv.edgePath s(u, v)).inner := by
        intro u v hu hv hadj z hz
        have hval := W0.subdiv.edgePath_valid u hu v hv hadj
        by_cases hzf : z = (W0.subdiv.edgePath s(u, v)).first
        · rcases hval.2 with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inl (hzf.trans h1)
          · exact Or.inr (Or.inl (hzf.trans h1))
        · by_cases hzl : z = (W0.subdiv.edgePath s(u, v)).last
          · rcases hval.2 with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact Or.inr (Or.inl (hzl.trans h2))
            · exact Or.inl (hzl.trans h2)
          · right; right
            cases hvs : (W0.subdiv.edgePath s(u, v)).verts with
            | nil => exact absurd hvs hval.1.1
            | cons hd tl =>
              have hhd : hd = (W0.subdiv.edgePath s(u, v)).first := by simp [Path.first, hvs]
              rw [hvs, List.mem_cons] at hz
              have hztl := hz.resolve_left (hhd ▸ hzf)
              cases tl with
              | nil => cases hztl
              | cons q' qs' =>
                have hgl : (q' :: qs').getLast (by simp) = (W0.subdiv.edgePath s(u, v)).last := by
                  have hgl_eq : ∀ l : List ℕ, (hl : l ≠ []) → l.getLast hl = l.getLastD 0 := fun l hl => by
                    induction l with | nil => exact absurd rfl hl | cons a as ih =>
                      cases as with | nil => rfl | cons b bs => exact ih (by simp)
                  change (q' :: qs').getLast _ = (W0.subdiv.edgePath s(u, v)).verts.getLastD 0
                  rw [hvs, ← hgl_eq (hd :: q' :: qs') (by simp)]
                  exact (List.getLast_cons (by simp)).symm
                have hsp := (List.dropLast_append_getLast (l := q' :: qs') (by simp)).symm
                rw [hsp, List.mem_append, List.mem_singleton] at hztl
                change z ∈ (W0.subdiv.edgePath s(u, v)).verts.tail.dropLast
                rw [hvs, List.tail_cons]
                exact hztl.resolve_right (hgl ▸ hzl)
      rcases hx1 with ⟨p1, hp1, rfl⟩ | ⟨p1, hp1, q1, hq1, ha1, hx1⟩
      · rcases hx2 with ⟨p2, hp2, heq⟩ | ⟨p2, hp2, q2, hq2, ha2, hx2⟩
        · exact hne_gv p1 hp1 p2 hp2 (W0.subdiv.vertMap_inj _ (hv_in C₁ hC1 hp1) _ (hv_in C₂ hC2 hp2) heq)
        · rcases hinner_or_end _ _ (hv_in C₂ hC2 hp2) (hv_in C₂ hC2 hq2) ha2 _ hx2 with h | h | h
          · exact hne_gv p1 hp1 p2 hp2 (W0.subdiv.vertMap_inj _ (hv_in C₁ hC1 hp1) _ (hv_in C₂ hC2 hp2) h)
          · exact hne_gv p1 hp1 q2 hq2 (W0.subdiv.vertMap_inj _ (hv_in C₁ hC1 hp1) _ (hv_in C₂ hC2 hq2) h)
          · exact W0.subdiv.inner_disjoint_verts _ (hv_in C₂ hC2 hp2) _ (hv_in C₂ hC2 hq2) ha2 _ (hv_in C₁ hC1 hp1) h
      · rcases hinner_or_end _ _ (hv_in C₁ hC1 hp1) (hv_in C₁ hC1 hq1) ha1 x hx1 with rfl | rfl | hin1
        · rcases hx2 with ⟨p2, hp2, heq⟩ | ⟨p2, hp2, q2, hq2, ha2, hx2⟩
          · exact hne_gv p1 hp1 p2 hp2 (W0.subdiv.vertMap_inj _ (hv_in C₁ hC1 hp1) _ (hv_in C₂ hC2 hp2) heq)
          · rcases hinner_or_end _ _ (hv_in C₂ hC2 hp2) (hv_in C₂ hC2 hq2) ha2 _ hx2 with h | h | h
            · exact hne_gv p1 hp1 p2 hp2 (W0.subdiv.vertMap_inj _ (hv_in C₁ hC1 hp1) _ (hv_in C₂ hC2 hp2) h)
            · exact hne_gv p1 hp1 q2 hq2 (W0.subdiv.vertMap_inj _ (hv_in C₁ hC1 hp1) _ (hv_in C₂ hC2 hq2) h)
            · exact W0.subdiv.inner_disjoint_verts _ (hv_in C₂ hC2 hp2) _ (hv_in C₂ hC2 hq2) ha2 _ (hv_in C₁ hC1 hp1) h
        · rcases hx2 with ⟨p2, hp2, heq⟩ | ⟨p2, hp2, q2, hq2, ha2, hx2⟩
          · exact hne_gv q1 hq1 p2 hp2 (W0.subdiv.vertMap_inj _ (hv_in C₁ hC1 hq1) _ (hv_in C₂ hC2 hp2) heq)
          · rcases hinner_or_end _ _ (hv_in C₂ hC2 hp2) (hv_in C₂ hC2 hq2) ha2 _ hx2 with h | h | h
            · exact hne_gv q1 hq1 p2 hp2 (W0.subdiv.vertMap_inj _ (hv_in C₁ hC1 hq1) _ (hv_in C₂ hC2 hp2) h)
            · exact hne_gv q1 hq1 q2 hq2 (W0.subdiv.vertMap_inj _ (hv_in C₁ hC1 hq1) _ (hv_in C₂ hC2 hq2) h)
            · exact W0.subdiv.inner_disjoint_verts _ (hv_in C₂ hC2 hp2) _ (hv_in C₂ hC2 hq2) ha2 _ (hv_in C₁ hC1 hq1) h
        · rcases hx2 with ⟨p2, hp2, rfl⟩ | ⟨p2, hp2, q2, hq2, ha2, hx2⟩
          · exact W0.subdiv.inner_disjoint_verts _ (hv_in C₁ hC1 hp1) _ (hv_in C₁ hC1 hq1) ha1 _ (hv_in C₂ hC2 hp2) hin1
          · have hne_e : s(gridVertex (2 * H_flat) p1.1 p1.2, gridVertex (2 * H_flat) q1.1 q1.2) ≠
                s(gridVertex (2 * H_flat) p2.1 p2.2, gridVertex (2 * H_flat) q2.1 q2.2) := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨h', _⟩ | ⟨h', _⟩
              · exact hne_gv p1 hp1 p2 hp2 h'
              · exact hne_gv p1 hp1 q2 hq2 h'
            exact W0.subdiv.edgePath_disjoint _ (hv_in C₁ hC1 hp1) _ (hv_in C₁ hC1 hq1) ha1
              _ (hv_in C₂ hC2 hp2) _ (hv_in C₂ hC2 hq2) ha2 hne_e x hin1 hx2
    -- Deduce `Wij a b` vertices are pairwise disjoint for `(a, b) ≠ (a', b')`, hence compasses are pairwise disjoint!
    have hWij_disj_verts : ∀ a₁ b₁ a₂ b₂ : Fin p, (a₁, b₁) ≠ (a₂, b₂) →
        Disjoint (Wij a₁ b₁).verts (Wij a₂ b₂).verts := by
      intro a₁ b₁ a₂ b₂ hne
      rw [Set.disjoint_left]
      intro x hx1 hx2
      let C (a b : Fin p) : Set (ℕ × ℕ) :=
        {q | 2 + a.1 * s ≤ q.1 ∧ q.1 < 2 + a.1 * s + h_comp ∧
             2 + 2 * b.1 * s ≤ q.2 ∧ q.2 < 2 + 2 * b.1 * s + 2 * h_comp}
      have hC_ok : ∀ a b : Fin p, ∀ q ∈ C a b, q.1 < H_flat ∧ q.2 < 2 * H_flat ∧
          isElemWallCorner H_flat H_flat q.1 q.2 = false := by
        intro a b q ⟨h1, h2, h3, h4⟩
        have ha := hrh_shift a; have hb := hjr_shift b
        refine ⟨by wr_omega, by wr_omega, ?_⟩
        rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> wr_omega
      have hC_disj : Disjoint (C a₁ b₁) (C a₂ b₂) := by
        rw [Set.disjoint_left]; intro q ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
        by_cases ha : a₁.1 = a₂.1
        · have hb : b₁.1 ≠ b₂.1 := fun h => hne (Prod.ext (Fin.ext ha) (Fin.ext h))
          simp only [hmul2] at h3 h4 k3 k4
          rcases lt_or_gt_of_ne hb with hlt | hgt
          · have : (b₁.1 + 1) * s ≤ b₂.1 * s := Nat.mul_le_mul_right s hlt; rw [hsucc1] at this; wr_omega
          · have : (b₂.1 + 1) * s ≤ b₁.1 * s := Nat.mul_le_mul_right s hgt; rw [hsucc1] at this; wr_omega
        · rcases lt_or_gt_of_ne ha with hlt | hgt
          · have : (a₁.1 + 1) * s ≤ a₂.1 * s := Nat.mul_le_mul_right s hlt; rw [hsucc1] at this; wr_omega
          · have : (a₂.1 + 1) * s ≤ a₁.1 * s := Nat.mul_le_mul_right s hgt; rw [hsucc1] at this; wr_omega
      have htoC : ∀ a b, x ∈ (Wij a b).verts →
          (∃ q ∈ C a b, x = W0.subdiv.vertMap (gridVertex (2 * H_flat) q.1 q.2)) ∨
          (∃ q₁ ∈ C a b, ∃ q₂ ∈ C a b,
            (elemWallAdj H_flat H_flat).Adj (gridVertex (2 * H_flat) q₁.1 q₁.2) (gridVertex (2 * H_flat) q₂.1 q₂.2) ∧
            x ∈ (W0.subdiv.edgePath s(gridVertex (2 * H_flat) q₁.1 q₁.2, gridVertex (2 * H_flat) q₂.1 q₂.2)).verts) := by
        intro a b hx
        rcases hWij_coords a b x hx with ⟨r, c, h1, h2, h3, h4, _, rfl⟩ |
          ⟨r₁, c₁, r₂, c₂, h1, h2, h3, h4, k1, k2, k3, k4, he, hxv⟩
        · exact Or.inl ⟨(r, c), ⟨h1, h2, h3, h4⟩, rfl⟩
        · exact Or.inr ⟨(r₁, c₁), ⟨h1, h2, h3, h4⟩, (r₂, c₂), ⟨k1, k2, k3, k4⟩,
            ⟨r₁, c₁, r₂, c₂, rfl, rfl, he⟩, hxv⟩
      exact hdisj_of_coords (C a₁ b₁) (C a₂ b₂) (hC_ok a₁ b₁) (hC_ok a₂ b₂) hC_disj x
        (htoC a₁ b₁ hx1) (htoC a₂ b₂ hx2)
    have hWij_disj_comp : ∀ a₁ b₁ a₂ b₂ : Fin p, (a₁, b₁) ≠ (a₂, b₂) →
        Disjoint (Wij a₁ b₁).compassVerts (Wij a₂ b₂).compassVerts := fun a₁ b₁ a₂ b₂ hne =>
      Wall.pairwise_disjoint_compassVerts (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
        (hWij_flat_div a₁ b₁).2 (hWij_flat_div a₂ b₂).2 (hWij_disj_verts a₁ b₁ a₂ b₂ hne)
    -- Now define each grid branch `Branch(a, b)` for `(a, b) : Fin p × Fin p`:
    -- coordinate block `R(a, b) = [1 + a * s, (a + 1) * s] × [2 * b * s, 2 * (b + 1) * s - 1]`
    -- plus the compass `(Wij a b).compassVerts`, plus internal vertices of the right-join edge
    -- (when `b + 1 < p`) and down-join edge (when `a + 1 < p`)!
    let R (a b : Fin p) : Set (ℕ × ℕ) :=
      {q | 1 + a.1 * s ≤ q.1 ∧ q.1 ≤ (a.1 + 1) * s ∧
           2 * b.1 * s ≤ q.2 ∧ q.2 < 2 * (b.1 + 1) * s}
    have hR_ok : ∀ a b : Fin p, ∀ q ∈ R a b, q.1 < H_flat ∧ q.2 < 2 * H_flat ∧
        isElemWallCorner H_flat H_flat q.1 q.2 = false := by
      intro a b q ⟨h1, h2, h3, h4⟩
      have ha : (a.1 + 1) * s ≤ p * s := Nat.mul_le_mul_right s a.2
      have hb : (b.1 + 1) * s ≤ p * s := Nat.mul_le_mul_right s b.2
      rw [hmul2] at h3 h4
      refine ⟨by wr_omega, by wr_omega, ?_⟩
      rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> wr_omega
    have hR_disj : ∀ a₁ b₁ a₂ b₂ : Fin p, (a₁, b₁) ≠ (a₂, b₂) → Disjoint (R a₁ b₁) (R a₂ b₂) := by
      intro a₁ b₁ a₂ b₂ hne
      rw [Set.disjoint_left]; intro q ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
      simp only [hmul2] at h3 h4 k3 k4
      by_cases ha : a₁.1 = a₂.1
      · have hb : b₁.1 ≠ b₂.1 := fun h => hne (Prod.ext (Fin.ext ha) (Fin.ext h))
        rcases lt_or_gt_of_ne hb with hlt | hgt
        · have : (b₁.1 + 1) * s ≤ b₂.1 * s := Nat.mul_le_mul_right s hlt; wr_omega
        · have : (b₂.1 + 1) * s ≤ b₁.1 * s := Nat.mul_le_mul_right s hgt; wr_omega
      · rcases lt_or_gt_of_ne ha with hlt | hgt
        · have : (a₁.1 + 1) * s ≤ a₂.1 * s := Nat.mul_le_mul_right s hlt; wr_omega
        · have : (a₂.1 + 1) * s ≤ a₁.1 * s := Nat.mul_le_mul_right s hgt; wr_omega
    -- Right-join edge from `(a, b)` to `(a, b + 1)`: horizontal edge at row `2 + a * s`, cols `2 * (b + 1) * s - 1` to `2 * (b + 1) * s`.
    let rightEdge (a b : Fin p) : Sym2 ℕ :=
      s(gridVertex (2 * H_flat) (2 + a.1 * s) (2 * (b.1 + 1) * s - 1),
        gridVertex (2 * H_flat) (2 + a.1 * s) (2 * (b.1 + 1) * s))
    -- Down-join edge from `(a, b)` to `(a + 1, b)`: vertical edge at col `2 * b * s`, rows `(a + 1) * s` to `(a + 1) * s + 1`.
    -- Note `(a + 1) * s` is EVEN (since `s` is even) and `2 * b * s` is EVEN, so vertical edge ALWAYS exists!
    let downEdge (a b : Fin p) : Sym2 ℕ :=
      s(gridVertex (2 * H_flat) ((a.1 + 1) * s) (2 * b.1 * s),
        gridVertex (2 * H_flat) ((a.1 + 1) * s + 1) (2 * b.1 * s))
    have hright_adj : ∀ (a b : Fin p) (hb : b.1 + 1 < p),
        (elemWallAdj H_flat H_flat).Adj
          (gridVertex (2 * H_flat) (2 + a.1 * s) (2 * (b.1 + 1) * s - 1))
          (gridVertex (2 * H_flat) (2 + a.1 * s) (2 * (b.1 + 1) * s)) := by
      intro a b hb
      have hpos : 0 < 2 * (b.1 + 1) * s := Nat.mul_pos (by wr_omega) (by wr_omega)
      have h1 : (2 + a.1 * s, 2 * (b.1 + 1) * s - 1) ∈ R a b := by
        refine ⟨by wr_omega, ?_, ?_, ?_⟩
        · rw [hsucc1]; wr_omega
        · rw [hmul2, hsucc2]; wr_omega
        · wr_omega
      have h2 : (2 + a.1 * s, 2 * (b.1 + 1) * s) ∈ R a ⟨b.1 + 1, hb⟩ := by
        refine ⟨by wr_omega, ?_, le_rfl, ?_⟩
        · rw [hsucc1]; wr_omega
        · change 2 * (b.1 + 1) * s < 2 * ((b.1 + 1) + 1) * s
          rw [hsucc2 (b.1 + 1), hmul2]; wr_omega
      have hk1 := hR_ok a b _ h1
      have hk2 := hR_ok a ⟨b.1 + 1, hb⟩ _ h2
      exact ⟨2 + a.1 * s, 2 * (b.1 + 1) * s - 1, 2 + a.1 * s, 2 * (b.1 + 1) * s, rfl, rfl,
        hk1.1, hk1.2.1, hk2.1, hk2.2.1, hk1.2.2, hk2.2.2, Or.inl ⟨rfl, Or.inl (by wr_omega)⟩⟩
    have hdown_adj : ∀ (a b : Fin p) (ha : a.1 + 1 < p),
        (elemWallAdj H_flat H_flat).Adj
          (gridVertex (2 * H_flat) ((a.1 + 1) * s) (2 * b.1 * s))
          (gridVertex (2 * H_flat) ((a.1 + 1) * s + 1) (2 * b.1 * s)) := by
      intro a b ha
      have h1 : ((a.1 + 1) * s, 2 * b.1 * s) ∈ R a b := by
        refine ⟨?_, le_rfl, le_rfl, ?_⟩
        · rw [hsucc1]; wr_omega
        · rw [hmul2, hsucc2]; wr_omega
      have h2 : ((a.1 + 1) * s + 1, 2 * b.1 * s) ∈ R ⟨a.1 + 1, ha⟩ b := by
        refine ⟨by change 1 + (a.1 + 1) * s ≤ (a.1 + 1) * s + 1; wr_omega, ?_, le_rfl, ?_⟩
        · change (a.1 + 1) * s + 1 ≤ ((a.1 + 1) + 1) * s; rw [hsucc1 (a.1 + 1)]; wr_omega
        · rw [hmul2, hsucc2]; wr_omega
      have hk1 := hR_ok a b _ h1
      have hk2 := hR_ok ⟨a.1 + 1, ha⟩ b _ h2
      obtain ⟨ks, hks⟩ := hs_even
      have hev1 : ((a.1 + 1) * s) % 2 = 0 := by
        rw [show (a.1 + 1) * s = 2 * ((a.1 + 1) * ks) by rw [hks]; ring]; wr_omega
      have hev2 : (2 * b.1 * s) % 2 = 0 := by
        rw [show 2 * b.1 * s = 2 * (b.1 * s) by ring]; wr_omega
      exact ⟨(a.1 + 1) * s, 2 * b.1 * s, (a.1 + 1) * s + 1, 2 * b.1 * s, rfl, rfl,
        hk1.1, hk1.2.1, hk2.1, hk2.2.1, hk1.2.2, hk2.2.2, Or.inr ⟨rfl, Or.inl ⟨rfl, by wr_omega⟩⟩⟩
    -- Define the finite vertex sets `RVerts a b` and `BBlock a b` inside `Finset.range Q.n`:
    let RVerts (a b : Fin p) : Finset ℕ :=
      (Finset.range Q.n).filter fun x =>
        (∃ q ∈ R a b, x = W0.subdiv.vertMap (gridVertex (2 * H_flat) q.1 q.2)) ∨
        (∃ q₁ ∈ R a b, ∃ q₂ ∈ R a b,
          (elemWallAdj H_flat H_flat).Adj (gridVertex (2 * H_flat) q₁.1 q₁.2) (gridVertex (2 * H_flat) q₂.1 q₂.2) ∧
          x ∈ (W0.subdiv.edgePath s(gridVertex (2 * H_flat) q₁.1 q₁.2, gridVertex (2 * H_flat) q₂.1 q₂.2)).verts)
    let connRight (a b : Fin p) : Finset ℕ :=
      if b.1 + 1 < p then (W0.subdiv.edgePath (rightEdge a b)).inner.toFinset else ∅
    let connDown (a b : Fin p) : Finset ℕ :=
      if a.1 + 1 < p then (W0.subdiv.edgePath (downEdge a b)).inner.toFinset else ∅
    let compFin (a b : Fin p) : Finset ℕ :=
      (Finset.range Q.n).filter fun x => x ∈ (Wij a b).compassVerts
    let BBlock (a b : Fin p) : Finset ℕ :=
      compFin a b ∪ RVerts a b ∪ connRight a b ∪ connDown a b
    -- Helper: every vertex in `RVerts a b`, `connRight a b`, `connDown a b` lies in `W0.verts` and `< Q.n`.
    have hRVerts_sub_W0 : ∀ a b x, x ∈ RVerts a b → x ∈ W0.verts := by
      intro a b x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨q, hq, rfl⟩ | ⟨q₁, hq₁, q₂, hq₂, ha, hxv⟩
      · exact Or.inl ⟨_, gridVertex_mem_elemWallVerts (hR_ok a b q hq).1 (hR_ok a b q hq).2.1 (hR_ok a b q hq).2.2, rfl⟩
      · exact Or.inr ⟨_, gridVertex_mem_elemWallVerts (hR_ok a b q₁ hq₁).1 (hR_ok a b q₁ hq₁).2.1 (hR_ok a b q₁ hq₁).2.2,
          _, gridVertex_mem_elemWallVerts (hR_ok a b q₂ hq₂).1 (hR_ok a b q₂ hq₂).2.1 (hR_ok a b q₂ hq₂).2.2, ha, hxv⟩
    have hWij_sub_RVerts : ∀ a b x, x ∈ (Wij a b).verts → x ∈ RVerts a b := by
      intro a b x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Wij a b).verts_lt hx), ?_⟩
      rcases hWij_coords a b x hx with ⟨r, c, h1, h2, h3, h4, _, rfl⟩ |
        ⟨r₁, c₁, r₂, c₂, h1, h2, h3, h4, k1, k2, k3, k4, he, hxv⟩
      · left; refine ⟨(r, c), ⟨by wr_omega, ?_, by wr_omega, ?_⟩, rfl⟩
        · rw [hsucc1]; wr_omega
        · rw [hmul2] at h4; rw [hsucc2]; wr_omega
      · right; refine ⟨(r₁, c₁), ⟨by wr_omega, ?_, by wr_omega, ?_⟩, (r₂, c₂), ⟨by wr_omega, ?_, by wr_omega, ?_⟩,
          ⟨r₁, c₁, r₂, c₂, rfl, rfl, he⟩, hxv⟩
        · rw [hsucc1]; wr_omega
        · rw [hmul2] at h4; rw [hsucc2]; wr_omega
        · rw [hsucc1]; wr_omega
        · rw [hmul2] at k4; rw [hsucc2]; wr_omega
    have hconnR_sub_W0 : ∀ a b x, x ∈ connRight a b → x ∈ W0.verts ∧ x ∉ (Wij a b).verts ∧
        ∀ a' b', x ∉ RVerts a' b' := by
      intro a b x hx
      dsimp only [connRight] at hx
      split_ifs at hx with hb
      · rw [List.mem_toFinset] at hx
        have hadj := hright_adj a b hb
        have hu1 : gridVertex (2 * H_flat) (2 + a.1 * s) (2 * (b.1 + 1) * s - 1) ∈ elemWallVerts H_flat H_flat := by
          rcases hadj with ⟨i₁, j₁, _, _, h1, _, hi₁, hj₁, _, _, hc₁, _, _⟩
          rw [h1]; exact gridVertex_mem_elemWallVerts hi₁ hj₁ hc₁
        have hu2 : gridVertex (2 * H_flat) (2 + a.1 * s) (2 * (b.1 + 1) * s) ∈ elemWallVerts H_flat H_flat := by
          rcases hadj with ⟨_, _, i₂, j₂, _, h2, _, _, hi₂, hj₂, _, hc₂, _⟩
          rw [h2]; exact gridVertex_mem_elemWallVerts hi₂ hj₂ hc₂
        have hxW0 : x ∈ W0.verts := Or.inr ⟨_, hu1, _, hu2, hadj, List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)⟩
        have hnotR : ∀ a' b', x ∉ RVerts a' b' := by
          intro a' b' hxR
          rcases (Finset.mem_filter.mp hxR).2 with ⟨q, hq, rfl⟩ | ⟨q₁, hq₁, q₂, hq₂, ha', hxv⟩
          · exact W0.subdiv.inner_disjoint_verts _ hu1 _ hu2 hadj _
              (gridVertex_mem_elemWallVerts (hR_ok a' b' q hq).1 (hR_ok a' b' q hq).2.1 (hR_ok a' b' q hq).2.2) hx
          · have hne_e : rightEdge a b ≠
                s(gridVertex (2 * H_flat) q₁.1 q₁.2, gridVertex (2 * H_flat) q₂.1 q₂.2) := by
              intro heq; rw [Sym2.eq_iff] at heq
              have hq1_lt := (hR_ok a' b' q₁ hq₁).2.1
              have hq2_lt := (hR_ok a' b' q₂ hq₂).2.1
              have hpos : 0 < 2 * (b.1 + 1) * s := Nat.mul_pos (by wr_omega) (by wr_omega)
              have hb_le : (b.1 + 1) * s ≤ p * s := Nat.mul_le_mul_right s b.2
              have hcol1_lt : 2 * (b.1 + 1) * s - 1 < 2 * H_flat := by rw [hmul2]; wr_omega
              have hcol2_lt : 2 * (b.1 + 1) * s < 2 * H_flat := by rw [hmul2]; wr_omega
              rcases heq with ⟨he1, he2⟩ | ⟨he1, he2⟩
              · have hc1 := (gridVertex_inj hcol1_lt hq1_lt he1).2
                have hc2 := (gridVertex_inj hcol2_lt hq2_lt he2).2
                have hq1_hi : q₁.2 < 2 * (b'.1 + 1) * s := hq₁.2.2.2
                have hq1_lo : 2 * b'.1 * s ≤ q₁.2 := hq₁.2.2.1
                have hq2_hi : q₂.2 < 2 * (b'.1 + 1) * s := hq₂.2.2.2
                have hq2_lo : 2 * b'.1 * s ≤ q₂.2 := hq₂.2.2.1
                rw [hsucc2] at hc1 hc2 hq1_hi hq2_hi hpos
                rw [hmul2] at hq1_lo hq2_lo
                have hlt1 : b.1 + 1 ≤ b'.1 + 1 := by
                  by_contra h; push Not at h
                  have : (b'.1 + 1) * s ≤ b.1 * s := Nat.mul_le_mul_right s (by wr_omega)
                  rw [hsucc1] at this; wr_omega
                have hlt2 : b'.1 ≤ b.1 := by
                  by_contra h; push Not at h
                  have : (b.1 + 1) * s ≤ b'.1 * s := Nat.mul_le_mul_right s (by wr_omega)
                  rw [hsucc1] at this; wr_omega
                have hb_eq : b' = b := Fin.ext (by wr_omega)
                subst hb_eq; wr_omega
              · have hc1 := (gridVertex_inj hcol1_lt hq2_lt he1).2
                have hc2 := (gridVertex_inj hcol2_lt hq1_lt he2).2
                have hq1_hi : q₁.2 < 2 * (b'.1 + 1) * s := hq₁.2.2.2
                have hq1_lo : 2 * b'.1 * s ≤ q₁.2 := hq₁.2.2.1
                have hq2_hi : q₂.2 < 2 * (b'.1 + 1) * s := hq₂.2.2.2
                have hq2_lo : 2 * b'.1 * s ≤ q₂.2 := hq₂.2.2.1
                rw [hsucc2] at hc1 hc2 hq1_hi hq2_hi hpos
                rw [hmul2] at hq1_lo hq2_lo
                have hlt1 : b.1 + 1 ≤ b'.1 + 1 := by
                  by_contra h; push Not at h
                  have : (b'.1 + 1) * s ≤ b.1 * s := Nat.mul_le_mul_right s (by wr_omega)
                  rw [hsucc1] at this; wr_omega
                have hlt2 : b'.1 ≤ b.1 := by
                  by_contra h; push Not at h
                  have : (b.1 + 1) * s ≤ b'.1 * s := Nat.mul_le_mul_right s (by wr_omega)
                  rw [hsucc1] at this; wr_omega
                have hb_eq : b' = b := Fin.ext (by wr_omega)
                subst hb_eq; wr_omega
            exact W0.subdiv.edgePath_disjoint _ hu1 _ hu2 hadj
              _ (gridVertex_mem_elemWallVerts (hR_ok a' b' q₁ hq₁).1 (hR_ok a' b' q₁ hq₁).2.1 (hR_ok a' b' q₁ hq₁).2.2)
              _ (gridVertex_mem_elemWallVerts (hR_ok a' b' q₂ hq₂).1 (hR_ok a' b' q₂ hq₂).2.1 (hR_ok a' b' q₂ hq₂).2.2)
              ha' hne_e x hx hxv
        exact ⟨hxW0, fun h => hnotR a b (hWij_sub_RVerts a b x h), hnotR⟩
      · simp at hx
    have hconnD_sub_W0 : ∀ a b x, x ∈ connDown a b → x ∈ W0.verts ∧ x ∉ (Wij a b).verts ∧
        ∀ a' b', x ∉ RVerts a' b' := by
      intro a b x hx
      dsimp only [connDown] at hx
      split_ifs at hx with ha
      · rw [List.mem_toFinset] at hx
        have hadj := hdown_adj a b ha
        have hu1 : gridVertex (2 * H_flat) ((a.1 + 1) * s) (2 * b.1 * s) ∈ elemWallVerts H_flat H_flat := by
          rcases hadj with ⟨i₁, j₁, _, _, h1, _, hi₁, hj₁, _, _, hc₁, _, _⟩
          rw [h1]; exact gridVertex_mem_elemWallVerts hi₁ hj₁ hc₁
        have hu2 : gridVertex (2 * H_flat) ((a.1 + 1) * s + 1) (2 * b.1 * s) ∈ elemWallVerts H_flat H_flat := by
          rcases hadj with ⟨_, _, i₂, j₂, _, h2, _, _, hi₂, hj₂, _, hc₂, _⟩
          rw [h2]; exact gridVertex_mem_elemWallVerts hi₂ hj₂ hc₂
        have hxW0 : x ∈ W0.verts := Or.inr ⟨_, hu1, _, hu2, hadj, List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)⟩
        have hnotR : ∀ a' b', x ∉ RVerts a' b' := by
          intro a' b' hxR
          rcases (Finset.mem_filter.mp hxR).2 with ⟨q, hq, rfl⟩ | ⟨q₁, hq₁, q₂, hq₂, ha', hxv⟩
          · exact W0.subdiv.inner_disjoint_verts _ hu1 _ hu2 hadj _
              (gridVertex_mem_elemWallVerts (hR_ok a' b' q hq).1 (hR_ok a' b' q hq).2.1 (hR_ok a' b' q hq).2.2) hx
          · have hne_e : downEdge a b ≠
                s(gridVertex (2 * H_flat) q₁.1 q₁.2, gridVertex (2 * H_flat) q₂.1 q₂.2) := by
              intro heq; rw [Sym2.eq_iff] at heq
              have hq1_lt := (hR_ok a' b' q₁ hq₁).2.1
              have hq2_lt := (hR_ok a' b' q₂ hq₂).2.1
              have hcol_lt : 2 * b.1 * s < 2 * H_flat := by have := hjr_shift b; wr_omega
              rcases heq with ⟨he1, he2⟩ | ⟨he1, he2⟩
              · have hr1 := (gridVertex_inj hcol_lt hq1_lt he1).1
                have hr2 := (gridVertex_inj hcol_lt hq2_lt he2).1
                have : 1 + a'.1 * s ≤ q₁.1 := hq₁.1
                have : q₁.1 ≤ (a'.1 + 1) * s := hq₁.2.1
                have : 1 + a'.1 * s ≤ q₂.1 := hq₂.1
                have : q₂.1 ≤ (a'.1 + 1) * s := hq₂.2.1
                have hlt1 : a.1 + 1 ≤ a'.1 + 1 := by
                  by_contra h; push Not at h
                  have : (a'.1 + 1) * s ≤ a.1 * s := Nat.mul_le_mul_right s (by wr_omega)
                  rw [Nat.succ_mul] at *; wr_omega
                have hlt2 : a'.1 ≤ a.1 := by
                  by_contra h; push Not at h
                  have : (a.1 + 1) * s ≤ a'.1 * s := Nat.mul_le_mul_right s (by wr_omega)
                  wr_omega
                have ha_eq : a' = a := Fin.ext (by wr_omega)
                subst ha_eq; wr_omega
              · have hr1 := (gridVertex_inj hcol_lt hq2_lt he1).1
                have hr2 := (gridVertex_inj hcol_lt hq1_lt he2).1
                have : 1 + a'.1 * s ≤ q₁.1 := hq₁.1
                have : q₁.1 ≤ (a'.1 + 1) * s := hq₁.2.1
                have : 1 + a'.1 * s ≤ q₂.1 := hq₂.1
                have : q₂.1 ≤ (a'.1 + 1) * s := hq₂.2.1
                have hlt1 : a.1 + 1 ≤ a'.1 + 1 := by
                  by_contra h; push Not at h
                  have : (a'.1 + 1) * s ≤ a.1 * s := Nat.mul_le_mul_right s (by wr_omega)
                  rw [hsucc1] at *; wr_omega
                have hlt2 : a'.1 ≤ a.1 := by
                  by_contra h; push Not at h
                  have : (a.1 + 1) * s ≤ a'.1 * s := Nat.mul_le_mul_right s (by wr_omega)
                  wr_omega
                have ha_eq : a' = a := Fin.ext (by wr_omega)
                subst ha_eq; wr_omega
            exact W0.subdiv.edgePath_disjoint _ hu1 _ hu2 hadj
              _ (gridVertex_mem_elemWallVerts (hR_ok a' b' q₁ hq₁).1 (hR_ok a' b' q₁ hq₁).2.1 (hR_ok a' b' q₁ hq₁).2.2)
              _ (gridVertex_mem_elemWallVerts (hR_ok a' b' q₂ hq₂).1 (hR_ok a' b' q₂ hq₂).2.1 (hR_ok a' b' q₂ hq₂).2.2)
              ha' hne_e x hx hxv
        exact ⟨hxW0, fun h => hnotR a b (hWij_sub_RVerts a b x h), hnotR⟩
      · simp at hx
    -- Helper: `connRight a₁ b₁` and `connDown a₂ b₂` are disjoint from each other and from different `(a', b')`.
    have hRVerts_disj : ∀ a₁ b₁ a₂ b₂ : Fin p, (a₁, b₁) ≠ (a₂, b₂) →
        Disjoint (RVerts a₁ b₁) (RVerts a₂ b₂) := by
      intro a₁ b₁ a₂ b₂ hne
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hdisj_of_coords (R a₁ b₁) (R a₂ b₂) (hR_ok a₁ b₁) (hR_ok a₂ b₂)
        (hR_disj a₁ b₁ a₂ b₂ hne) x (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
    have hcomp_disj_R_other : ∀ a₁ b₁ a₂ b₂ : Fin p, (a₁, b₁) ≠ (a₂, b₂) →
        Disjoint (compFin a₁ b₁) (RVerts a₂ b₂) := by
      intro a₁ b₁ a₂ b₂ hne
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxC := (Finset.mem_filter.mp hx1).2
      have hxW0 := hRVerts_sub_W0 a₂ b₂ x hx2
      have hnotW1 : x ∉ (Wij a₁ b₁).verts := fun h =>
        Finset.disjoint_left.mp (hRVerts_disj a₁ b₁ a₂ b₂ hne) (hWij_sub_RVerts a₁ b₁ x h) hx2
      exact Set.disjoint_left.mp (hWij_flat_div a₁ b₁).2.2 hxC ⟨hxW0, hnotW1⟩
    have hcomp_disj_connR : ∀ a₁ b₁ a₂ b₂ : Fin p, Disjoint (compFin a₁ b₁) (connRight a₂ b₂) := by
      intro a₁ b₁ a₂ b₂
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxC := (Finset.mem_filter.mp hx1).2
      obtain ⟨hxW0, _, hnotR⟩ := hconnR_sub_W0 a₂ b₂ x hx2
      exact Set.disjoint_left.mp (hWij_flat_div a₁ b₁).2.2 hxC
        ⟨hxW0, fun h => hnotR a₁ b₁ (hWij_sub_RVerts a₁ b₁ x h)⟩
    have hcomp_disj_connD : ∀ a₁ b₁ a₂ b₂ : Fin p, Disjoint (compFin a₁ b₁) (connDown a₂ b₂) := by
      intro a₁ b₁ a₂ b₂
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxC := (Finset.mem_filter.mp hx1).2
      obtain ⟨hxW0, _, hnotR⟩ := hconnD_sub_W0 a₂ b₂ x hx2
      exact Set.disjoint_left.mp (hWij_flat_div a₁ b₁).2.2 hxC
        ⟨hxW0, fun h => hnotR a₁ b₁ (hWij_sub_RVerts a₁ b₁ x h)⟩
    -- Pairwise disjointness of connector edge interiors:
    have hconnR_disj_R : ∀ a₁ b₁ a₂ b₂ : Fin p, (a₁, b₁) ≠ (a₂, b₂) →
        Disjoint (connRight a₁ b₁) (connRight a₂ b₂) := by
      intro a₁ b₁ a₂ b₂ hne
      rw [Finset.disjoint_left]; intro x hx1 hx2
      dsimp only [connRight] at hx1 hx2
      split_ifs at hx1 with hb1; swap; simp at hx1
      split_ifs at hx2 with hb2; swap; simp at hx2
      rw [List.mem_toFinset] at hx1 hx2
      have ha1 := hright_adj a₁ b₁ hb1; have ha2 := hright_adj a₂ b₂ hb2
      have hne_e : rightEdge a₁ b₁ ≠ rightEdge a₂ b₂ := by
        intro heq; rw [Sym2.eq_iff] at heq
        have hpos1 : 0 < 2 * (b₁.1 + 1) * s := Nat.mul_pos (by wr_omega) (by wr_omega)
        have hpos2 : 0 < 2 * (b₂.1 + 1) * s := Nat.mul_pos (by wr_omega) (by wr_omega)
        have hb1_le : (b₁.1 + 1) * s ≤ p * s := Nat.mul_le_mul_right s b₁.2
        have hb2_le : (b₂.1 + 1) * s ≤ p * s := Nat.mul_le_mul_right s b₂.2
        have hlt1a : 2 * (b₁.1 + 1) * s - 1 < 2 * H_flat := by rw [hmul2]; wr_omega
        have hlt1b : 2 * (b₁.1 + 1) * s < 2 * H_flat := by rw [hmul2]; wr_omega
        have hlt2a : 2 * (b₂.1 + 1) * s - 1 < 2 * H_flat := by rw [hmul2]; wr_omega
        have hlt2b : 2 * (b₂.1 + 1) * s < 2 * H_flat := by rw [hmul2]; wr_omega
        rcases heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · obtain ⟨hr, hc⟩ := gridVertex_inj hlt1b hlt2b e2
          have ha_eq : a₁.1 = a₂.1 := by
            have : a₁.1 * s = a₂.1 * s := by wr_omega
            exact Nat.eq_of_mul_eq_mul_right (by wr_omega : 0 < s) this
          have hb_eq : b₁.1 = b₂.1 := by
            rw [hmul2, hmul2] at hc
            have : (b₁.1 + 1) * s = (b₂.1 + 1) * s := by wr_omega
            have := Nat.eq_of_mul_eq_mul_right (by wr_omega : 0 < s) this; wr_omega
          exact hne (Prod.ext (Fin.ext ha_eq) (Fin.ext hb_eq))
        · obtain ⟨_, hc1⟩ := gridVertex_inj hlt1a hlt2b e1
          obtain ⟨_, hc2⟩ := gridVertex_inj hlt1b hlt2a e2
          wr_omega
      rcases ha1 with ⟨i1, j1, i1', j1', p1, p1', hi1, hj1, hi1', hj1', hc1, hc1', _⟩
      rcases ha2 with ⟨i2, j2, i2', j2', p2, p2', hi2, hj2, hi2', hj2', hc2, hc2', _⟩
      exact W0.subdiv.edgePath_disjoint
        _ (p1 ▸ gridVertex_mem_elemWallVerts hi1 hj1 hc1)
        _ (p1' ▸ gridVertex_mem_elemWallVerts hi1' hj1' hc1') (hright_adj a₁ b₁ hb1)
        _ (p2 ▸ gridVertex_mem_elemWallVerts hi2 hj2 hc2)
        _ (p2' ▸ gridVertex_mem_elemWallVerts hi2' hj2' hc2') (hright_adj a₂ b₂ hb2)
        hne_e x hx1 (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx2))
    have hconnD_disj_D : ∀ a₁ b₁ a₂ b₂ : Fin p, (a₁, b₁) ≠ (a₂, b₂) →
        Disjoint (connDown a₁ b₁) (connDown a₂ b₂) := by
      intro a₁ b₁ a₂ b₂ hne
      rw [Finset.disjoint_left]; intro x hx1 hx2
      dsimp only [connDown] at hx1 hx2
      split_ifs at hx1 with ha1; swap; simp at hx1
      split_ifs at hx2 with ha2; swap; simp at hx2
      rw [List.mem_toFinset] at hx1 hx2
      have hd1 := hdown_adj a₁ b₁ ha1; have hd2 := hdown_adj a₂ b₂ ha2
      have hne_e : downEdge a₁ b₁ ≠ downEdge a₂ b₂ := by
        intro heq; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · obtain ⟨hr, hc⟩ := gridVertex_inj (by have := hjr_shift b₁; wr_omega) (by have := hjr_shift b₂; wr_omega) e1
          have ha_eq : a₁.1 = a₂.1 := by
            have := Nat.eq_of_mul_eq_mul_right (by wr_omega : 0 < s) hr; wr_omega
          have hb_eq : b₁.1 = b₂.1 := by
            rw [hmul2, hmul2] at hc
            have : b₁.1 * s = b₂.1 * s := by wr_omega
            exact Nat.eq_of_mul_eq_mul_right (by wr_omega : 0 < s) this
          exact hne (Prod.ext (Fin.ext ha_eq) (Fin.ext hb_eq))
        · obtain ⟨hr1, _⟩ := gridVertex_inj (by have := hjr_shift b₁; wr_omega) (by have := hjr_shift b₂; wr_omega) e1
          obtain ⟨hr2, _⟩ := gridVertex_inj (by have := hjr_shift b₁; wr_omega) (by have := hjr_shift b₂; wr_omega) e2
          wr_omega
      rcases hd1 with ⟨i1, j1, i1', j1', p1, p1', hi1, hj1, hi1', hj1', hc1, hc1', _⟩
      rcases hd2 with ⟨i2, j2, i2', j2', p2, p2', hi2, hj2, hi2', hj2', hc2, hc2', _⟩
      exact W0.subdiv.edgePath_disjoint
        _ (p1 ▸ gridVertex_mem_elemWallVerts hi1 hj1 hc1)
        _ (p1' ▸ gridVertex_mem_elemWallVerts hi1' hj1' hc1') (hdown_adj a₁ b₁ ha1)
        _ (p2 ▸ gridVertex_mem_elemWallVerts hi2 hj2 hc2)
        _ (p2' ▸ gridVertex_mem_elemWallVerts hi2' hj2' hc2') (hdown_adj a₂ b₂ ha2)
        hne_e x hx1 (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx2))
    have hconnR_disj_D : ∀ a₁ b₁ a₂ b₂ : Fin p, Disjoint (connRight a₁ b₁) (connDown a₂ b₂) := by
      intro a₁ b₁ a₂ b₂
      rw [Finset.disjoint_left]; intro x hx1 hx2
      dsimp only [connRight] at hx1; dsimp only [connDown] at hx2
      split_ifs at hx1 with hb1; swap; simp at hx1
      split_ifs at hx2 with ha2; swap; simp at hx2
      rw [List.mem_toFinset] at hx1 hx2
      have hr1 := hright_adj a₁ b₁ hb1; have hd2 := hdown_adj a₂ b₂ ha2
      have hne_e : rightEdge a₁ b₁ ≠ downEdge a₂ b₂ := by
        intro heq; rw [Sym2.eq_iff] at heq
        have hb1_le : (b₁.1 + 1) * s ≤ p * s := Nat.mul_le_mul_right s b₁.2
        have hlt1a : 2 * (b₁.1 + 1) * s - 1 < 2 * H_flat := by rw [hmul2]; wr_omega
        have hlt1b : 2 * (b₁.1 + 1) * s < 2 * H_flat := by rw [hmul2]; wr_omega
        have hlt2 : 2 * b₂.1 * s < 2 * H_flat := by have := hjr_shift b₂; wr_omega
        rcases heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · obtain ⟨r1, _⟩ := gridVertex_inj hlt1a hlt2 e1
          obtain ⟨r2, _⟩ := gridVertex_inj hlt1b hlt2 e2
          wr_omega
        · obtain ⟨r1, _⟩ := gridVertex_inj hlt1a hlt2 e1
          obtain ⟨r2, _⟩ := gridVertex_inj hlt1b hlt2 e2
          wr_omega
      rcases hr1 with ⟨i1, j1, i1', j1', p1, p1', hi1, hj1, hi1', hj1', hc1, hc1', _⟩
      rcases hd2 with ⟨i2, j2, i2', j2', p2, p2', hi2, hj2, hi2', hj2', hc2, hc2', _⟩
      exact W0.subdiv.edgePath_disjoint
        _ (p1 ▸ gridVertex_mem_elemWallVerts hi1 hj1 hc1)
        _ (p1' ▸ gridVertex_mem_elemWallVerts hi1' hj1' hc1') (hright_adj a₁ b₁ hb1)
        _ (p2 ▸ gridVertex_mem_elemWallVerts hi2 hj2 hc2)
        _ (p2' ▸ gridVertex_mem_elemWallVerts hi2' hj2' hc2') (hdown_adj a₂ b₂ ha2)
        hne_e x hx1 (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx2))
    -- Now assemble the `apexGrid p` minor model in `Q` off `X`:
    -- Branch `a * p + b` (`a < p, b < p`) := `BBlock ⟨a, ha⟩ ⟨b, hb⟩`, Branch `p * p` := `{y}`!
    let B (k : ℕ) : Finset ℕ :=
      if h : k < p * p then
        BBlock ⟨k / p, Nat.div_lt_of_lt_mul (by wr_linarith)⟩ ⟨k % p, Nat.mod_lt k (by wr_omega)⟩
      else {y}
    have hB_grid : ∀ (a b : Fin p), B (a.1 * p + b.1) = BBlock a b := by
      intro a b
      have hlt : a.1 * p + b.1 < p * p := by
        have h1 : (a.1 + 1) * p ≤ p * p := Nat.mul_le_mul_right p a.2
        rw [Nat.succ_mul] at h1; wr_omega
      simp only [B, hlt, ↓reduceDIte]
      have hd : (a.1 * p + b.1) / p = a.1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by wr_omega : 0 < p),
          Nat.div_eq_of_lt b.2, Nat.zero_add]
      have hm : (a.1 * p + b.1) % p = b.1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
      congr 1 <;> exact Fin.ext (by assumption)
    -- Every `BBlock a b` is disjoint from `insert y X` and contained in `Finset.range Q.n`!
    have hW0_disj := wall_verts_disjoint_delete (by wr_omega) (by wr_omega) W0
    have hBBlock_sub_lt : ∀ a b v, v ∈ BBlock a b → v < Q.n ∧ v ∉ insert y X := by
      intro a b v hv
      rcases Finset.mem_union.mp hv with hv1 | hvD
      · rcases Finset.mem_union.mp hv1 with hv2 | hvR
        · rcases Finset.mem_union.mp hv2 with hvC | hvRV
          · have h1 := Finset.mem_filter.mp hvC
            have hdisj := compassVerts_disjoint_delete (by wr_omega) (by wr_omega) (Wij a b)
            exact ⟨Finset.mem_range.mp h1.1, fun h => Set.disjoint_left.mp hdisj h1.2 (Finset.mem_union_left _ h)⟩
          · have hW := hRVerts_sub_W0 a b v hvRV
            exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hvRV).1,
              fun h => Set.disjoint_left.mp hW0_disj hW (Finset.mem_union_left _ h)⟩
        · have hW := (hconnR_sub_W0 a b v hvR).1
          exact ⟨W0.verts_lt hW, fun h => Set.disjoint_left.mp hW0_disj hW (Finset.mem_union_left _ h)⟩
      · have hW := (hconnD_sub_W0 a b v hvD).1
        exact ⟨W0.verts_lt hW, fun h => Set.disjoint_left.mp hW0_disj hW (Finset.mem_union_left _ h)⟩
    -- Helper: `G_clean.adj ≤ Q.adj`.
    have hGclean_le_Q : G_clean.adj ≤ Q.adj := fun u v ⟨hne, e, he, hj⟩ => by
      simp only [G_clean, deleteVertsGraph, List.mem_filter] at he
      exact ⟨hne, e, he.1, hj⟩
    -- Helper: path in `G_clean` gives reachability in `Q[S]` when all vertices lie in `S`.
    have hpath_reach_Q : ∀ {S : Finset ℕ} (P : Path),
        P.IsPathIn G_clean {x | x < Q.n} {e | e < G_clean.m} →
        ∀ (hPS : ∀ x ∈ P.verts, x ∈ S),
        ∀ u (hu : u ∈ P.verts) v (hv : v ∈ P.verts),
        (Q.adj.induce (S : Set ℕ)).Reachable ⟨u, hPS u hu⟩ ⟨v, hPS v hv⟩ := by
      intro S P hP hPS
      have hidx_reach : ∀ (k : ℕ) (hk : k < P.verts.length),
          (Q.adj.induce (S : Set ℕ)).Reachable
            ⟨P.verts[0]'(List.length_pos_of_ne_nil hP.1), hPS _ (List.getElem_mem _)⟩
            ⟨P.verts[k]'hk, hPS _ (List.getElem_mem hk)⟩ := by
        intro k
        induction k with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ k ih =>
          intro hk
          have hk' : k < P.edges.length := by have := hP.2.2.1; wr_omega
          obtain ⟨hm, _, hj⟩ := hP.2.2.2.2 ⟨k, hk'⟩
          dsimp only at hj
          have hne_kv : P.verts[k]'(by wr_omega) ≠ P.verts[k + 1]'hk := fun h => by
            have := (List.Nodup.getElem_inj_iff hP.2.1).mp h; wr_omega
          rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hk] at hj
          have hadj : G_clean.adj.Adj (P.verts[k]'(by wr_omega)) (P.verts[k + 1]'hk) :=
            ⟨hne_kv, G_clean.edge ⟨P.edges[k]'hk', hm⟩, List.getElem_mem hm, hj⟩
          exact (ih (by wr_omega)).trans (show (Q.adj.induce (S : Set ℕ)).Adj _ _ from hGclean_le_Q hadj).reachable
      intro u hu v hv
      obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp hu
      obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hv
      exact (hidx_reach iu hiu).symm.trans (hidx_reach iv hiv)
    -- Helper: connectivity of `BBlock a b` in `Q`!
    have hBBlock_conn : ∀ a b : Fin p, Q.IsConnectedSet (BBlock a b : Set ℕ) := by
      intro a b
      -- Anchor vertex `v0 = W0.subdiv.vertMap (gridVertex (2 * H_flat) (2 + a * s) (2 + 2 * b * s)) = (Wij a b).corner 0`.
      let q0 : ℕ × ℕ := (2 + a.1 * s, 2 + 2 * b.1 * s)
      have hq0_R : q0 ∈ R a b := by
        dsimp only [q0]
        refine ⟨by wr_omega, by rw [hsucc1]; wr_omega, by wr_omega, by rw [hmul2, hsucc2]; wr_omega⟩
      let v0 : ℕ := W0.subdiv.vertMap (gridVertex (2 * H_flat) q0.1 q0.2)
      have hv0_RV : v0 ∈ RVerts a b :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W0.subdiv.vertMap_lt _
          (gridVertex_mem_elemWallVerts (hR_ok a b q0 hq0_R).1 (hR_ok a b q0 hq0_R).2.1 (hR_ok a b q0 hq0_R).2.2)),
          Or.inl ⟨q0, hq0_R, rfl⟩⟩
      have hv0_BB : v0 ∈ BBlock a b :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv0_RV))
      have : Nonempty (BBlock a b : Set ℕ) := ⟨⟨v0, hv0_BB⟩⟩
      -- (1) Every coordinate vertex in `R a b` reaches `v0` inside `RVerts a b ⊆ BBlock a b`:
      have hR_step : ∀ (r₁ c₁ r₂ c₂ : ℕ) (h1 : (r₁, c₁) ∈ R a b) (h2 : (r₂, c₂) ∈ R a b),
          (elemWallAdj H_flat H_flat).Adj (gridVertex (2 * H_flat) r₁ c₁) (gridVertex (2 * H_flat) r₂ c₂) →
          (Q.adj.induce (BBlock a b : Set ℕ)).Reachable
            ⟨W0.subdiv.vertMap (gridVertex (2 * H_flat) r₁ c₁),
              Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W0.subdiv.vertMap_lt _
                  (gridVertex_mem_elemWallVerts (hR_ok a b _ h1).1 (hR_ok a b _ h1).2.1 (hR_ok a b _ h1).2.2)),
                  Or.inl ⟨(r₁, c₁), h1, rfl⟩⟩)))⟩
            ⟨W0.subdiv.vertMap (gridVertex (2 * H_flat) r₂ c₂),
              Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W0.subdiv.vertMap_lt _
                  (gridVertex_mem_elemWallVerts (hR_ok a b _ h2).1 (hR_ok a b _ h2).2.1 (hR_ok a b _ h2).2.2)),
                  Or.inl ⟨(r₂, c₂), h2, rfl⟩⟩)))⟩ := by
        intro r₁ c₁ r₂ c₂ h1 h2 hadj
        have hval := W0.subdiv.edgePath_valid _
          (gridVertex_mem_elemWallVerts (hR_ok a b _ h1).1 (hR_ok a b _ h1).2.1 (hR_ok a b _ h1).2.2)
          _ (gridVertex_mem_elemWallVerts (hR_ok a b _ h2).1 (hR_ok a b _ h2).2.1 (hR_ok a b _ h2).2.2) hadj
        have hPS : ∀ x ∈ (W0.subdiv.edgePath s(gridVertex (2 * H_flat) r₁ c₁, gridVertex (2 * H_flat) r₂ c₂)).verts,
            x ∈ BBlock a b := fun x hx =>
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hval.1.2.2.2.1 x hx),
              Or.inr ⟨(r₁, c₁), h1, (r₂, c₂), h2, hadj, hx⟩⟩)))
        have hfl_mem : ∀ (P : Path), P.verts ≠ [] → P.first ∈ P.verts ∧ P.last ∈ P.verts := fun P hne => by
          constructor
          · cases hv : P.verts with | nil => exact absurd hv hne | cons x _ => simp [Path.first, hv]
          · change P.verts.getLastD 0 ∈ P.verts
            generalize P.verts = l at hne ⊢
            induction l with | nil => exact absurd rfl hne | cons x xs ih =>
              cases xs with | nil => simp | cons y ys => exact List.mem_cons_of_mem x (ih (by simp))
        obtain ⟨hf, hl⟩ := hfl_mem _ hval.1.1
        rcases hval.2 with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · have hr := hpath_reach_Q _ hval.1 hPS _ hf _ hl
          simpa [he1, he2] using hr
        · have hr := hpath_reach_Q _ hval.1 hPS _ hl _ hf
          simpa [he1, he2] using hr
      -- Horizontal reachability within any row of `R a b`:
      have hR_horiz : ∀ r c₁ c₂ (h1 : (r, c₁) ∈ R a b) (h2 : (r, c₂) ∈ R a b),
          (Q.adj.induce (BBlock a b : Set ℕ)).Reachable
            ⟨W0.subdiv.vertMap (gridVertex (2 * H_flat) r c₁),
              Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W0.subdiv.vertMap_lt _
                  (gridVertex_mem_elemWallVerts (hR_ok a b _ h1).1 (hR_ok a b _ h1).2.1 (hR_ok a b _ h1).2.2)),
                  Or.inl ⟨(r, c₁), h1, rfl⟩⟩)))⟩
            ⟨W0.subdiv.vertMap (gridVertex (2 * H_flat) r c₂),
              Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W0.subdiv.vertMap_lt _
                  (gridVertex_mem_elemWallVerts (hR_ok a b _ h2).1 (hR_ok a b _ h2).2.1 (hR_ok a b _ h2).2.2)),
                  Or.inl ⟨(r, c₂), h2, rfl⟩⟩)))⟩ := by
        have hinc : ∀ d r c (h1 : (r, c) ∈ R a b) (h2 : (r, c + d) ∈ R a b),
            (Q.adj.induce (BBlock a b : Set ℕ)).Reachable
              ⟨W0.subdiv.vertMap (gridVertex (2 * H_flat) r c),
                Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W0.subdiv.vertMap_lt _
                    (gridVertex_mem_elemWallVerts (hR_ok a b _ h1).1 (hR_ok a b _ h1).2.1 (hR_ok a b _ h1).2.2)),
                    Or.inl ⟨(r, c), h1, rfl⟩⟩)))⟩
              ⟨W0.subdiv.vertMap (gridVertex (2 * H_flat) r (c + d)),
                Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W0.subdiv.vertMap_lt _
                    (gridVertex_mem_elemWallVerts (hR_ok a b _ h2).1 (hR_ok a b _ h2).2.1 (hR_ok a b _ h2).2.2)),
                    Or.inl ⟨(r, c + d), h2, rfl⟩⟩)))⟩ := by
          intro d
          induction d with
          | zero => intro r c _ _; exact SimpleGraph.Reachable.refl _
          | succ d ih =>
            intro r c h1 h2
            have hm : (r, c + d) ∈ R a b := ⟨h1.1, h1.2.1, by have := h1.2.2.1; wr_omega, by have := h2.2.2.2; wr_omega⟩
            have hadj : (elemWallAdj H_flat H_flat).Adj
                (gridVertex (2 * H_flat) r (c + d)) (gridVertex (2 * H_flat) r (c + d + 1)) :=
              ⟨r, c + d, r, c + d + 1, rfl, rfl, (hR_ok a b _ hm).1, (hR_ok a b _ hm).2.1,
                (hR_ok a b _ h2).1, (hR_ok a b _ h2).2.1, (hR_ok a b _ hm).2.2, (hR_ok a b _ h2).2.2,
                Or.inl ⟨rfl, Or.inl rfl⟩⟩
            exact (ih r c h1 hm).trans (hR_step r (c + d) r (c + d + 1) hm h2 hadj)
        intro r c₁ c₂ h1 h2
        rcases le_total c₁ c₂ with hle | hle
        · have heq : c₁ + (c₂ - c₁) = c₂ := by wr_omega
          have := hinc (c₂ - c₁) r c₁ h1 (heq.symm ▸ h2)
          simpa [heq] using this
        · have heq : c₂ + (c₁ - c₂) = c₁ := by wr_omega
          have := (hinc (c₁ - c₂) r c₂ h2 (heq.symm ▸ h1)).symm
          simpa [heq] using this
      -- Vertical reachability between consecutive rows `r` and `r + 1` in `R a b` (using `c = 2 * b * s + (r % 2)`):
      have hR_vert_all : ∀ q (hq : q ∈ R a b),
          (Q.adj.induce (BBlock a b : Set ℕ)).Reachable
            ⟨W0.subdiv.vertMap (gridVertex (2 * H_flat) q.1 q.2),
              Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W0.subdiv.vertMap_lt _
                  (gridVertex_mem_elemWallVerts (hR_ok a b q hq).1 (hR_ok a b q hq).2.1 (hR_ok a b q hq).2.2)),
                  Or.inl ⟨q, hq, rfl⟩⟩)))⟩
            ⟨v0, hv0_BB⟩ := by
        -- First show every `(r, 2 * b * s)` in `R a b` reaches `(1 + a * s, 2 * b * s)` by induction on `r - (1 + a * s)`.
        have hbase_R : (1 + a.1 * s, 2 * b.1 * s) ∈ R a b :=
          ⟨le_rfl, by rw [hsucc1]; wr_omega, le_rfl, by rw [hmul2, hsucc2]; wr_omega⟩
        have hdown_col : ∀ d (hd : (1 + a.1 * s + d, 2 * b.1 * s) ∈ R a b),
            (Q.adj.induce (BBlock a b : Set ℕ)).Reachable
              ⟨W0.subdiv.vertMap (gridVertex (2 * H_flat) (1 + a.1 * s) (2 * b.1 * s)),
                Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W0.subdiv.vertMap_lt _
                    (gridVertex_mem_elemWallVerts (hR_ok a b _ hbase_R).1
                      (hR_ok a b _ hbase_R).2.1 (hR_ok a b _ hbase_R).2.2)),
                    Or.inl ⟨_, hbase_R, rfl⟩⟩)))⟩
              ⟨W0.subdiv.vertMap (gridVertex (2 * H_flat) (1 + a.1 * s + d) (2 * b.1 * s)),
                Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W0.subdiv.vertMap_lt _
                    (gridVertex_mem_elemWallVerts (hR_ok a b _ hd).1 (hR_ok a b _ hd).2.1 (hR_ok a b _ hd).2.2)),
                    Or.inl ⟨_, hd, rfl⟩⟩)))⟩ := by
          intro d
          induction d with
          | zero => intro _; exact SimpleGraph.Reachable.refl _
          | succ d ih =>
            intro hd
            let r := 1 + a.1 * s + d
            let c := 2 * b.1 * s + r % 2
            have hr0 : (r, 2 * b.1 * s) ∈ R a b := ⟨by wr_omega, by have := hd.2.1; wr_omega, le_rfl, hd.2.2.2⟩
            have hrc : (r, c) ∈ R a b := ⟨by wr_omega, by have := hd.2.1; wr_omega, by wr_omega, by dsimp only [c]; rw [hmul2, hsucc2]; wr_omega⟩
            have hrc1 : (r + 1, c) ∈ R a b := ⟨by wr_omega, hd.2.1, by wr_omega, by dsimp only [c]; rw [hmul2, hsucc2]; wr_omega⟩
            have hadj : (elemWallAdj H_flat H_flat).Adj
                (gridVertex (2 * H_flat) r c) (gridVertex (2 * H_flat) (r + 1) c) :=
              ⟨r, c, r + 1, c, rfl, rfl, (hR_ok a b _ hrc).1, (hR_ok a b _ hrc).2.1,
                (hR_ok a b _ hrc1).1, (hR_ok a b _ hrc1).2.1, (hR_ok a b _ hrc).2.2, (hR_ok a b _ hrc1).2.2,
                Or.inr ⟨rfl, Or.inl ⟨rfl, by dsimp [c]; rw [hmul2]; wr_omega⟩⟩⟩
            exact (((ih hr0).trans (hR_horiz r (2 * b.1 * s) c hr0 hrc)).trans
              (hR_step r c (r + 1) c hrc hrc1 hadj)).trans (hR_horiz (r + 1) c (2 * b.1 * s) hrc1 hd)
        have hq0_reach : (Q.adj.induce (BBlock a b : Set ℕ)).Reachable
            ⟨W0.subdiv.vertMap (gridVertex (2 * H_flat) (1 + a.1 * s) (2 * b.1 * s)),
              Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W0.subdiv.vertMap_lt _
                  (gridVertex_mem_elemWallVerts (hR_ok a b _ hbase_R).1
                    (hR_ok a b _ hbase_R).2.1 (hR_ok a b _ hbase_R).2.2)),
                  Or.inl ⟨_, hbase_R, rfl⟩⟩)))⟩ ⟨v0, hv0_BB⟩ := by
          have h12 : 1 + a.1 * s + 1 = 2 + a.1 * s := by wr_omega
          have h1 : (2 + a.1 * s, 2 * b.1 * s) ∈ R a b := ⟨by wr_omega, by rw [hsucc1]; wr_omega, le_rfl, by rw [hmul2, hsucc2]; wr_omega⟩
          have hd1 := hdown_col 1 (h12.symm ▸ h1)
          exact (by simpa [h12] using hd1 : (Q.adj.induce (BBlock a b : Set ℕ)).Reachable _ _).trans
            (hR_horiz (2 + a.1 * s) (2 * b.1 * s) (2 + 2 * b.1 * s) h1 hq0_R)
        intro q hq
        have hq_base : (q.1, 2 * b.1 * s) ∈ R a b := ⟨hq.1, hq.2.1, le_rfl, by rw [hmul2, hsucc2]; wr_omega⟩
        have heq : 1 + a.1 * s + (q.1 - (1 + a.1 * s)) = q.1 := by have := hq.1; wr_omega
        have hstep1 := hR_horiz q.1 q.2 (2 * b.1 * s) hq hq_base
        have hstep2 := hdown_col (q.1 - (1 + a.1 * s)) (heq.symm ▸ hq_base)
        exact (hstep1.trans (by simpa [heq] using hstep2.symm)).trans hq0_reach
      -- (2) Every `x ∈ RVerts a b` reaches `v0` in `BBlock a b`:
      have hRV_reach : ∀ x (hx : x ∈ RVerts a b),
          (Q.adj.induce (BBlock a b : Set ℕ)).Reachable
            ⟨x, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))⟩ ⟨v0, hv0_BB⟩ := by
        intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨q, hq, hEq⟩ | ⟨q₁, hq₁, q₂, hq₂, hadj, hxv⟩
        · have : (⟨x, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))⟩ : (BBlock a b : Set ℕ)) =
              ⟨W0.subdiv.vertMap (gridVertex (2 * H_flat) q.1 q.2),
                Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W0.subdiv.vertMap_lt _
                    (gridVertex_mem_elemWallVerts (hR_ok a b q hq).1 (hR_ok a b q hq).2.1 (hR_ok a b q hq).2.2)),
                    Or.inl ⟨q, hq, rfl⟩⟩)))⟩ := Subtype.ext hEq
          rw [this]; exact hR_vert_all q hq
        · have hval := W0.subdiv.edgePath_valid _
            (gridVertex_mem_elemWallVerts (hR_ok a b q₁ hq₁).1 (hR_ok a b q₁ hq₁).2.1 (hR_ok a b q₁ hq₁).2.2)
            _ (gridVertex_mem_elemWallVerts (hR_ok a b q₂ hq₂).1 (hR_ok a b q₂ hq₂).2.1 (hR_ok a b q₂ hq₂).2.2) hadj
          have hPS : ∀ z ∈ (W0.subdiv.edgePath s(gridVertex (2 * H_flat) q₁.1 q₁.2, gridVertex (2 * H_flat) q₂.1 q₂.2)).verts,
              z ∈ BBlock a b := fun z hz =>
            Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hval.1.2.2.2.1 z hz),
                Or.inr ⟨q₁, hq₁, q₂, hq₂, hadj, hz⟩⟩)))
          have hf_mem : (W0.subdiv.edgePath s(gridVertex (2 * H_flat) q₁.1 q₁.2, gridVertex (2 * H_flat) q₂.1 q₂.2)).first ∈
              (W0.subdiv.edgePath s(gridVertex (2 * H_flat) q₁.1 q₁.2, gridVertex (2 * H_flat) q₂.1 q₂.2)).verts := by
            cases hv : (W0.subdiv.edgePath s(gridVertex (2 * H_flat) q₁.1 q₁.2, gridVertex (2 * H_flat) q₂.1 q₂.2)).verts with
            | nil => exact absurd hv hval.1.1
            | cons h _ => simp [Path.first, hv]
          have hr1 := hpath_reach_Q _ hval.1 hPS x hxv _ hf_mem
          rcases hval.2 with ⟨hf, _⟩ | ⟨hf, _⟩
          · have hr1' : (Q.adj.induce (BBlock a b : Set ℕ)).Reachable
                ⟨x, hPS x hxv⟩ ⟨W0.subdiv.vertMap (gridVertex (2 * H_flat) q₁.1 q₁.2),
                  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W0.subdiv.vertMap_lt _
                      (gridVertex_mem_elemWallVerts (hR_ok a b q₁ hq₁).1 (hR_ok a b q₁ hq₁).2.1 (hR_ok a b q₁ hq₁).2.2)),
                      Or.inl ⟨q₁, hq₁, rfl⟩⟩)))⟩ := by simpa [hf] using hr1
            exact hr1'.trans (hR_vert_all q₁ hq₁)
          · have hr1' : (Q.adj.induce (BBlock a b : Set ℕ)).Reachable
                ⟨x, hPS x hxv⟩ ⟨W0.subdiv.vertMap (gridVertex (2 * H_flat) q₂.1 q₂.2),
                  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W0.subdiv.vertMap_lt _
                      (gridVertex_mem_elemWallVerts (hR_ok a b q₂ hq₂).1 (hR_ok a b q₂ hq₂).2.1 (hR_ok a b q₂ hq₂).2.2)),
                      Or.inl ⟨q₂, hq₂, rfl⟩⟩)))⟩ := by simpa [hf] using hr1
            exact hr1'.trans (hR_vert_all q₂ hq₂)
      -- (3) Every `x ∈ compFin a b` reaches `v0` in `BBlock a b`:
      have hComp_reach : ∀ x (hx : x ∈ compFin a b),
          (Q.adj.induce (BBlock a b : Set ℕ)).Reachable
            ⟨x, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))⟩ ⟨v0, hv0_BB⟩ := by
        intro x hx
        have hxC := (Finset.mem_filter.mp hx).2
        rcases hxC with hper | ⟨_, _, u, hu, hreach⟩
        · have hxRV := hWij_sub_RVerts a b x ((Wij a b).perimeterVerts_subset_verts (by wr_omega) (by wr_omega) hper)
          exact hRV_reach x hxRV
        · -- Follow `hreach` back to `u ∈ (Wij a b).insideVerts ⊆ RVerts a b` (all vertices along `hreach` are in `compFin a b`)!
          have hlift : ∀ z, Relation.ReflTransGen (Wall.OffPerAdj G_clean (Wij a b)) u z →
              ∀ (hzB : z ∈ BBlock a b),
              (Q.adj.induce (BBlock a b : Set ℕ)).Reachable ⟨z, hzB⟩ ⟨v0, hv0_BB⟩ := by
            intro z hz
            induction hz with
            | refl =>
              intro hzB
              have huRV := hWij_sub_RVerts a b u hu.1
              exact hRV_reach u huRV
            | @tail c d hpre hstep ih =>
              intro hdB
              have hcC : c ∈ (Wij a b).compassVerts := by
                cases hpre with
                | refl => exact Or.inr ⟨(Wij a b).verts_lt hu.1, hu.2, u, hu, Relation.ReflTransGen.refl⟩
                | tail hpre' hs' => exact Or.inr ⟨hs'.2.1, hs'.2.2.2.1, u, hu, hpre'.tail hs'⟩
              have hcB : c ∈ BBlock a b :=
                Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hstep.1, hcC⟩)))
              have hadj : (Q.adj.induce (BBlock a b : Set ℕ)).Adj ⟨d, hdB⟩ ⟨c, hcB⟩ :=
                (hGclean_le_Q hstep.2.2.2.2).symm
              exact hadj.reachable.trans (ih hcB)
          exact hlift x hreach _
      -- (4) Helper for connector path interiors (`connRight`, `connDown`): every internal vertex
      -- reaches the start endpoint in `R a b` along the prefix of the edge path!
      have hinner_reach_start : ∀ (P : Path) (u₀ v₁ : ℕ),
          P.IsPathIn G_clean {x | x < Q.n} {e | e < G_clean.m} →
          ((P.first = u₀ ∧ P.last = v₁) ∨ (P.first = v₁ ∧ P.last = u₀)) →
          u₀ ∈ RVerts a b → (∀ z ∈ P.inner, z ∈ BBlock a b) →
          ∀ x (hx : x ∈ P.inner) (hxB : x ∈ BBlock a b),
          (Q.adj.induce (BBlock a b : Set ℕ)).Reachable ⟨x, hxB⟩ ⟨v0, hv0_BB⟩ := by
        intro P u₀ v₁ hP hend hu₀ hint x hx hxB
        -- Either `P.first = u₀` (walk backwards from `x` to index 0) or `P.last = u₀` (walk forwards to last index)!
        have hx_in : x ∈ P.verts := List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx_in
        obtain ⟨hidx_pos, hidx_lt⟩ := (list_mem_tail_dropLast_iff hP.2.1 hidx).mp hx
        have hmem_inner : ∀ k (hk0 : 0 < k) (hk1 : k + 1 < P.verts.length), P.verts[k]'(by wr_omega) ∈ P.inner :=
          fun k hk0 hk1 => (list_mem_tail_dropLast_iff hP.2.1 (by wr_omega)).mpr ⟨hk0, hk1⟩
        have hstep_adj : ∀ k (hk : k + 1 < P.verts.length),
            Q.adj.Adj (P.verts[k]'(by wr_omega)) (P.verts[k + 1]'hk) := by
          intro k hk
          have hk' : k < P.edges.length := by have := hP.2.2.1; wr_omega
          obtain ⟨hm, _, hj⟩ := hP.2.2.2.2 ⟨k, hk'⟩
          dsimp only at hj
          have hne_kv : P.verts[k]'(by wr_omega) ≠ P.verts[k + 1]'hk := fun h => by
            have := (List.Nodup.getElem_inj_iff hP.2.1).mp h; wr_omega
          rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hk] at hj
          exact hGclean_le_Q ⟨hne_kv, G_clean.edge ⟨P.edges[k]'hk', hm⟩, List.getElem_mem hm, hj⟩
        rcases hend with ⟨hf, _⟩ | ⟨_, hl⟩
        · have h0_eq : P.verts[0]'(List.length_pos_of_ne_nil hP.1) = u₀ := by
            have h0 : ∀ (l : List ℕ) (hl : 0 < l.length), l[0]'hl = l.headD 0 := fun l hl => by
              cases l with | nil => simp at hl | cons _ _ => rfl
            exact (h0 P.verts _).trans hf
          have hback : ∀ k (hk : k + 1 < P.verts.length) (hkB : P.verts[k]'(by wr_omega) ∈ BBlock a b),
              (Q.adj.induce (BBlock a b : Set ℕ)).Reachable ⟨P.verts[k]'(by wr_omega), hkB⟩ ⟨v0, hv0_BB⟩ := by
            intro k
            induction k with
            | zero =>
              intro _ hkB
              have : (⟨P.verts[0]'(List.length_pos_of_ne_nil hP.1), hkB⟩ : (BBlock a b : Set ℕ)) =
                  ⟨u₀, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hu₀))⟩ :=
                Subtype.ext h0_eq
              rw [this]; exact hRV_reach u₀ hu₀
            | succ k ih =>
              intro hk hkB
              have hkB' : P.verts[k]'(by wr_omega) ∈ BBlock a b := by
                by_cases hk0 : k = 0
                · subst hk0; rw [h0_eq]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hu₀))
                · exact hint _ (hmem_inner k (by wr_omega) (by wr_omega))
              have hadj : (Q.adj.induce (BBlock a b : Set ℕ)).Adj ⟨P.verts[k + 1]'(by wr_omega), hkB⟩
                  ⟨P.verts[k]'(by wr_omega), hkB'⟩ := (hstep_adj k (by wr_omega)).symm
              exact hadj.reachable.trans (ih (by wr_omega) hkB')
          exact hback idx hidx_lt hxB
        · have hlast_eq : P.verts[P.verts.length - 1]'(by have := List.length_pos_of_ne_nil hP.1; wr_omega) = u₀ := by
            have hne := hP.1
            have : ∀ l : List ℕ, (hl : l ≠ []) → l.getLast hl = l.getLastD 0 := fun l hl => by
              induction l with | nil => exact absurd rfl hl | cons c cs ih =>
                cases cs with | nil => rfl | cons d ds => exact ih (by simp)
            rw [← List.getLast_eq_getElem hne, this _ hne]; exact hl
          have hfwd : ∀ d (hd : d < P.verts.length)
              (hdB : P.verts[P.verts.length - 1 - d]'(by wr_omega) ∈ BBlock a b),
              (Q.adj.induce (BBlock a b : Set ℕ)).Reachable
                ⟨P.verts[P.verts.length - 1 - d]'(by wr_omega), hdB⟩ ⟨v0, hv0_BB⟩ := by
            intro d
            induction d with
            | zero =>
              intro _ hdB
              have : (⟨P.verts[P.verts.length - 1 - 0]'(by wr_omega), hdB⟩ : (BBlock a b : Set ℕ)) =
                  ⟨u₀, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hu₀))⟩ :=
                Subtype.ext (by simpa using hlast_eq)
              rw [this]; exact hRV_reach u₀ hu₀
            | succ d ih =>
              intro hd hdB
              have hnext : P.verts.length - 1 - (d + 1) + 1 = P.verts.length - 1 - d := by wr_omega
              have hdB' : P.verts[P.verts.length - 1 - d]'(by wr_omega) ∈ BBlock a b := by
                by_cases hd0 : d = 0
                · subst hd0
                  have : P.verts[P.verts.length - 1 - 0]'(by wr_omega) = u₀ := by simpa using hlast_eq
                  rw [this]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hu₀))
                · exact hint _ (hmem_inner (P.verts.length - 1 - d) (by wr_omega) (by wr_omega))
              have hadj : (Q.adj.induce (BBlock a b : Set ℕ)).Adj
                  ⟨P.verts[P.verts.length - 1 - (d + 1)]'(by wr_omega), hdB⟩
                  ⟨P.verts[P.verts.length - 1 - d]'(by wr_omega), hdB'⟩ := by
                have h := hstep_adj (P.verts.length - 1 - (d + 1)) (by wr_omega)
                simpa [hnext] using h
              exact hadj.reachable.trans (ih (by wr_omega) hdB')
          have hidx_eq : P.verts.length - 1 - (P.verts.length - 1 - idx) = idx := by wr_omega
          have := hfwd (P.verts.length - 1 - idx) (by wr_omega) (by simpa [hidx_eq] using hxB)
          simpa [hidx_eq] using this
      -- Put all 4 pieces together!
      have hall : ∀ x : (BBlock a b : Set ℕ),
          (Q.adj.induce (BBlock a b : Set ℕ)).Reachable x ⟨v0, hv0_BB⟩ := by
        intro x
        rcases Finset.mem_union.mp x.2 with hx1 | hxD
        · rcases Finset.mem_union.mp hx1 with hx2 | hxR
          · rcases Finset.mem_union.mp hx2 with hxC | hxRV
            · exact hComp_reach x.1 hxC
            · exact hRV_reach x.1 hxRV
          · dsimp only [connRight] at hxR
            split_ifs at hxR with hb; swap; simp at hxR
            rw [List.mem_toFinset] at hxR
            have hadj := hright_adj a b hb
            have hq1_R : (2 + a.1 * s, 2 * (b.1 + 1) * s - 1) ∈ R a b := by
              have hpos : 0 < 2 * (b.1 + 1) * s := Nat.mul_pos (by wr_omega) (by wr_omega)
              refine ⟨by wr_omega, by rw [hsucc1]; wr_omega, by rw [hmul2, hsucc2]; wr_omega, by wr_omega⟩
            have hu0_RV : W0.subdiv.vertMap (gridVertex (2 * H_flat) (2 + a.1 * s) (2 * (b.1 + 1) * s - 1)) ∈ RVerts a b :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W0.subdiv.vertMap_lt _
                (gridVertex_mem_elemWallVerts (hR_ok a b _ hq1_R).1 (hR_ok a b _ hq1_R).2.1 (hR_ok a b _ hq1_R).2.2)),
                Or.inl ⟨_, hq1_R, rfl⟩⟩
            rcases hadj with ⟨i1, j1, i2, j2, p1, p2, hi1, hj1, hi2, hj2, hc1, hc2, _⟩
            have hval := W0.subdiv.edgePath_valid _ (p1 ▸ gridVertex_mem_elemWallVerts hi1 hj1 hc1)
              _ (p2 ▸ gridVertex_mem_elemWallVerts hi2 hj2 hc2) (hright_adj a b hb)
            exact hinner_reach_start _ _ _ hval.1 hval.2 hu0_RV
              (fun z hz => Finset.mem_union_left _ (Finset.mem_union_right _
                (by simp only [connRight, hb, ↓reduceIte, List.mem_toFinset]; exact hz))) x.1 hxR x.2
        · dsimp only [connDown] at hxD
          split_ifs at hxD with ha; swap; simp at hxD
          rw [List.mem_toFinset] at hxD
          have hadj := hdown_adj a b ha
          have hq1_R : ((a.1 + 1) * s, 2 * b.1 * s) ∈ R a b :=
            ⟨by rw [hsucc1]; wr_omega, le_rfl, le_rfl, by rw [hmul2, hsucc2]; wr_omega⟩
          have hu0_RV : W0.subdiv.vertMap (gridVertex (2 * H_flat) ((a.1 + 1) * s) (2 * b.1 * s)) ∈ RVerts a b :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W0.subdiv.vertMap_lt _
              (gridVertex_mem_elemWallVerts (hR_ok a b _ hq1_R).1 (hR_ok a b _ hq1_R).2.1 (hR_ok a b _ hq1_R).2.2)),
              Or.inl ⟨_, hq1_R, rfl⟩⟩
          rcases hadj with ⟨i1, j1, i2, j2, p1, p2, hi1, hj1, hi2, hj2, hc1, hc2, _⟩
          have hval := W0.subdiv.edgePath_valid _ (p1 ▸ gridVertex_mem_elemWallVerts hi1 hj1 hc1)
            _ (p2 ▸ gridVertex_mem_elemWallVerts hi2 hj2 hc2) (hdown_adj a b ha)
          exact hinner_reach_start _ _ _ hval.1 hval.2 hu0_RV
            (fun z hz => Finset.mem_union_right _
              (by simp only [connDown, ha, ↓reduceIte, List.mem_toFinset]; exact hz)) x.1 hxD x.2
      exact ⟨fun x₁ x₂ => (hall x₁).trans (hall x₂).symm⟩
    -- Pairwise disjointness of `BBlock a₁ b₁` and `BBlock a₂ b₂` for `(a₁, b₁) ≠ (a₂, b₂)`:
    have hBBlock_disj : ∀ a₁ b₁ a₂ b₂ : Fin p, (a₁, b₁) ≠ (a₂, b₂) →
        Disjoint (BBlock a₁ b₁) (BBlock a₂ b₂) := by
      intro a₁ b₁ a₂ b₂ hne
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hC12 : Disjoint (compFin a₁ b₁) (compFin a₂ b₂) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        exact Set.disjoint_left.mp (hWij_disj_comp a₁ b₁ a₂ b₂ hne)
          (Finset.mem_filter.mp hz1).2 (Finset.mem_filter.mp hz2).2
      rcases Finset.mem_union.mp hx1 with hx1 | hx1D
      · rcases Finset.mem_union.mp hx1 with hx1 | hx1R
        · rcases Finset.mem_union.mp hx1 with hx1C | hx1RV
          · rcases Finset.mem_union.mp hx2 with hx2 | hx2D
            · rcases Finset.mem_union.mp hx2 with hx2 | hx2R
              · rcases Finset.mem_union.mp hx2 with hx2C | hx2RV
                · exact Finset.disjoint_left.mp hC12 hx1C hx2C
                · exact Finset.disjoint_left.mp (hcomp_disj_R_other a₁ b₁ a₂ b₂ hne) hx1C hx2RV
              · exact Finset.disjoint_left.mp (hcomp_disj_connR a₁ b₁ a₂ b₂) hx1C hx2R
            · exact Finset.disjoint_left.mp (hcomp_disj_connD a₁ b₁ a₂ b₂) hx1C hx2D
          · rcases Finset.mem_union.mp hx2 with hx2 | hx2D
            · rcases Finset.mem_union.mp hx2 with hx2 | hx2R
              · rcases Finset.mem_union.mp hx2 with hx2C | hx2RV
                · exact Finset.disjoint_left.mp (hcomp_disj_R_other a₂ b₂ a₁ b₁ hne.symm) hx2C hx1RV
                · exact Finset.disjoint_left.mp (hRVerts_disj a₁ b₁ a₂ b₂ hne) hx1RV hx2RV
              · exact (hconnR_sub_W0 a₂ b₂ x hx2R).2.2 a₁ b₁ hx1RV
            · exact (hconnD_sub_W0 a₂ b₂ x hx2D).2.2 a₁ b₁ hx1RV
        · rcases Finset.mem_union.mp hx2 with hx2 | hx2D
          · rcases Finset.mem_union.mp hx2 with hx2 | hx2R
            · rcases Finset.mem_union.mp hx2 with hx2C | hx2RV
              · exact Finset.disjoint_left.mp (hcomp_disj_connR a₂ b₂ a₁ b₁) hx2C hx1R
              · exact (hconnR_sub_W0 a₁ b₁ x hx1R).2.2 a₂ b₂ hx2RV
            · exact Finset.disjoint_left.mp (hconnR_disj_R a₁ b₁ a₂ b₂ hne) hx1R hx2R
          · exact Finset.disjoint_left.mp (hconnR_disj_D a₁ b₁ a₂ b₂) hx1R hx2D
      · rcases Finset.mem_union.mp hx2 with hx2 | hx2D
        · rcases Finset.mem_union.mp hx2 with hx2 | hx2R
          · rcases Finset.mem_union.mp hx2 with hx2C | hx2RV
            · exact Finset.disjoint_left.mp (hcomp_disj_connD a₂ b₂ a₁ b₁) hx2C hx1D
            · exact (hconnD_sub_W0 a₁ b₁ x hx1D).2.2 a₂ b₂ hx2RV
          · exact Finset.disjoint_left.mp (hconnR_disj_D a₂ b₂ a₁ b₁) hx2R hx1D
        · exact Finset.disjoint_left.mp (hconnD_disj_D a₁ b₁ a₂ b₂ hne) hx1D hx2D
    -- Helper: extract a joining edge in `Q` between `BBlock a₁ b₁` and `BBlock a₂ b₂` along a
    -- connecting path `P` whose ends lie in `RVerts a₁ b₁` and `RVerts a₂ b₂` and whose inner verts lie in `BBlock a₁ b₁`.
    have hpath_join : ∀ (a₁ b₁ a₂ b₂ : Fin p) (P : Path) (u₁ u₂ : ℕ),
        P.IsPathIn G_clean {x | x < Q.n} {e | e < G_clean.m} →
        ((P.first = u₁ ∧ P.last = u₂) ∨ (P.first = u₂ ∧ P.last = u₁)) →
        u₁ ≠ u₂ → u₁ ∈ BBlock a₁ b₁ → u₂ ∈ BBlock a₂ b₂ →
        (∀ z ∈ P.inner, z ∈ BBlock a₁ b₁) →
        ∃ x ∈ BBlock a₁ b₁, ∃ w ∈ BBlock a₂ b₂, Q.adj.Adj x w := by
      intro a₁ b₁ a₂ b₂ P u₁ u₂ hP hend hne hu1 hu2 hint
      have hlen2 : 2 ≤ P.verts.length := by
        cases hv : P.verts with
        | nil => exact absurd hv hP.1
        | cons h tl =>
          cases tl with
          | nil =>
            exfalso; rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hne (h1.symm.trans (by simpa [Path.first, Path.last, hv] using h2))
            · exact hne (h2.symm.trans (by simpa [Path.first, Path.last, hv] using h1))
          | cons _ _ => simp
      have hstep_adj : ∀ k (hk : k + 1 < P.verts.length),
          Q.adj.Adj (P.verts[k]'(by wr_omega)) (P.verts[k + 1]'hk) := by
        intro k hk
        have hk' : k < P.edges.length := by have := hP.2.2.1; wr_omega
        obtain ⟨hm, _, hj⟩ := hP.2.2.2.2 ⟨k, hk'⟩
        dsimp only at hj
        have hne_kv : P.verts[k]'(by wr_omega) ≠ P.verts[k + 1]'hk := fun h => by
          have := (List.Nodup.getElem_inj_iff hP.2.1).mp h; wr_omega
        rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hk] at hj
        exact hGclean_le_Q ⟨hne_kv, G_clean.edge ⟨P.edges[k]'hk', hm⟩, List.getElem_mem hm, hj⟩
      have h0_eq : P.verts[0]'(by wr_omega) = P.first := by
        have h0 : ∀ (l : List ℕ) (hl : 0 < l.length), l[0]'hl = l.headD 0 := fun l hl => by
          cases l with | nil => simp at hl | cons _ _ => rfl
        exact h0 P.verts _
      have hlast_eq : P.verts[P.verts.length - 1]'(by wr_omega) = P.last := by
        have hne' := hP.1
        have : ∀ l : List ℕ, (hl : l ≠ []) → l.getLast hl = l.getLastD 0 := fun l hl => by
          induction l with | nil => exact absurd rfl hl | cons c cs ih =>
            cases cs with | nil => rfl | cons d ds => exact ih (by simp)
        rw [← List.getLast_eq_getElem hne', this _ hne']; rfl
      rcases hend with ⟨hf, hl⟩ | ⟨hf, hl⟩
      · -- Edge from `P.verts[len - 2]` to `P.verts[len - 1] = u₂`:
        have hprev_in : P.verts[P.verts.length - 2]'(by wr_omega) ∈ BBlock a₁ b₁ := by
          by_cases h2 : P.verts.length = 2
          · have : P.verts[P.verts.length - 2]'(by wr_omega) = u₁ := by
              rw [← hf, ← h0_eq]; congr 1; wr_omega
            rwa [this]
          · exact hint _ ((list_mem_tail_dropLast_iff hP.2.1 (by wr_omega)).mpr ⟨by wr_omega, by wr_omega⟩)
        have hadj := hstep_adj (P.verts.length - 2) (by wr_omega)
        have h2 : P.verts[P.verts.length - 2 + 1]'(by wr_omega) = u₂ := by
          rw [← hl, ← hlast_eq]; congr 1; wr_omega
        exact ⟨_, hprev_in, u₂, hu2, h2 ▸ hadj⟩
      · -- Edge from `P.verts[0] = u₂` to `P.verts[1]`:
        have h1_in : P.verts[1]'(by wr_omega) ∈ BBlock a₁ b₁ := by
          by_cases h2 : P.verts.length = 2
          · have : P.verts[1]'(by wr_omega) = u₁ := by
              rw [← hl, ← hlast_eq]; congr 1; wr_omega
            rwa [this]
          · exact hint _ ((list_mem_tail_dropLast_iff hP.2.1 (by wr_omega)).mpr ⟨by wr_omega, by wr_omega⟩)
        have hadj := (hstep_adj 0 (by wr_omega)).symm
        rw [h0_eq, hf] at hadj
        exact ⟨_, h1_in, u₂, hu2, hadj⟩
    -- Build the `apexGrid p` minor model in `Q`!
    obtain ⟨M_apex, hM_apex, hbset⟩ := mkMinorModelOfAdj (G := Q) (apexGrid_isValid p) B
      (fun x hx v hv => by
        dsimp only [B] at hv
        split_ifs at hv with hlt
        · exact (hBBlock_sub_lt _ _ v hv).1
        · rw [Finset.mem_singleton] at hv; exact hv ▸ hy)
      (fun x hx => by
        dsimp only [B]
        split_ifs with hlt
        · exact hBBlock_conn _ _
        · have : Nonempty (({y} : Finset ℕ) : Set ℕ) := ⟨⟨y, Finset.mem_singleton_self y⟩⟩
          exact ⟨fun a b => by
            have ha := Finset.mem_singleton.mp a.2
            have hb := Finset.mem_singleton.mp b.2
            rw [Subtype.ext (ha.trans hb.symm)]⟩)
      (fun x hx y' hy' hxy => by
        dsimp only [B]
        split_ifs with hx1 hy1
        · apply hBBlock_disj
          intro heq
          have h1 : x / p = y' / p := congrArg (fun z : Fin p × Fin p => z.1.1) heq
          have h2 : x % p = y' % p := congrArg (fun z : Fin p × Fin p => z.2.1) heq
          exact hxy (by rw [← Nat.div_add_mod x p, ← Nat.div_add_mod y' p, h1, h2])
        · rw [Finset.disjoint_singleton_right]
          exact fun h => (hBBlock_sub_lt _ _ y h).2 (Finset.mem_insert_self y X)
        · rw [Finset.disjoint_singleton_left]
          exact fun h => (hBBlock_sub_lt _ _ y h).2 (Finset.mem_insert_self y X)
        · change x < p * p + 1 at hx; change y' < p * p + 1 at hy'; wr_omega)
      (fun j => by
        have hmem := List.getElem_mem j.2
        change ((apexGrid p).edge j) ∈ (apexGrid p).edges at hmem
        simp only [apexGrid, List.mem_append, List.mem_map, List.mem_range] at hmem
        rcases hmem with hgrid_e | ⟨v, hv, heq⟩
        · rw [mem_grid_edges_iff] at hgrid_e
          rcases hgrid_e with ⟨r, hr, c, hc, heq⟩ | ⟨r, hr, c, hc, heq⟩
          · -- Horizontal grid edge `(r, c) — (r, c + 1)`:
            have h1 : ((apexGrid p).edge j).1 = r * p + c := congrArg Prod.fst heq
            have h2 : ((apexGrid p).edge j).2 = r * p + (c + 1) := congrArg Prod.snd heq
            rw [h1, h2, hB_grid ⟨r, hr⟩ ⟨c, by wr_omega⟩, hB_grid ⟨r, hr⟩ ⟨c + 1, hc⟩]
            have hadj := hright_adj ⟨r, hr⟩ ⟨c, by wr_omega⟩ hc
            have hpos : 0 < 2 * (c + 1) * s := Nat.mul_pos (by wr_omega) (by wr_omega)
            have hq1_R : (2 + r * s, 2 * (c + 1) * s - 1) ∈ R ⟨r, hr⟩ ⟨c, by wr_omega⟩ := by
              dsimp only [R]; exact ⟨by wr_omega, by rw [hsucc1]; wr_omega, by rw [hmul2, hsucc2]; wr_omega, by wr_omega⟩
            have hq2_R : (2 + r * s, 2 * (c + 1) * s) ∈ R ⟨r, hr⟩ ⟨c + 1, hc⟩ := by
              dsimp only [R]
              exact ⟨by wr_omega, by rw [hsucc1]; wr_omega, le_rfl,
                by rw [hsucc2 (c + 1), hmul2]; wr_omega⟩
            rcases hadj with ⟨i1, j1, i2, j2, p1, p2, hi1, hj1, hi2, hj2, hc1, hc2, _⟩
            have hu1_v := p1 ▸ gridVertex_mem_elemWallVerts hi1 hj1 hc1
            have hu2_v := p2 ▸ gridVertex_mem_elemWallVerts hi2 hj2 hc2
            have hval := W0.subdiv.edgePath_valid _ hu1_v _ hu2_v (hright_adj ⟨r, hr⟩ ⟨c, by wr_omega⟩ hc)
            have hne_u : W0.subdiv.vertMap (gridVertex (2 * H_flat) (2 + r * s) (2 * (c + 1) * s - 1)) ≠
                W0.subdiv.vertMap (gridVertex (2 * H_flat) (2 + r * s) (2 * (c + 1) * s)) :=
              fun h => (hright_adj ⟨r, hr⟩ ⟨c, by wr_omega⟩ hc).ne (W0.subdiv.vertMap_inj _ hu1_v _ hu2_v h)
            exact hpath_join ⟨r, hr⟩ ⟨c, by wr_omega⟩ ⟨r, hr⟩ ⟨c + 1, hc⟩ _ _ _ hval.1 hval.2 hne_u
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W0.subdiv.vertMap_lt _ hu1_v), Or.inl ⟨_, hq1_R, rfl⟩⟩))))
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W0.subdiv.vertMap_lt _ hu2_v), Or.inl ⟨_, hq2_R, rfl⟩⟩))))
              (fun z hz => Finset.mem_union_left _ (Finset.mem_union_right _
                (by simp only [connRight, hc, ↓reduceIte, List.mem_toFinset]; exact hz)))
          · -- Vertical grid edge `(r, c) — (r + 1, c)`:
            have h1 : ((apexGrid p).edge j).1 = r * p + c := congrArg Prod.fst heq
            have h2 : ((apexGrid p).edge j).2 = (r + 1) * p + c := congrArg Prod.snd heq
            rw [h1, h2, hB_grid ⟨r, by wr_omega⟩ ⟨c, hc⟩, hB_grid ⟨r + 1, hr⟩ ⟨c, hc⟩]
            have hadj := hdown_adj ⟨r, by wr_omega⟩ ⟨c, hc⟩ hr
            have hq1_R : ((r + 1) * s, 2 * c * s) ∈ R ⟨r, by wr_omega⟩ ⟨c, hc⟩ := by
              dsimp only [R]; exact ⟨by rw [hsucc1]; wr_omega, le_rfl, le_rfl, by rw [hmul2, hsucc2]; wr_omega⟩
            have hq2_R : ((r + 1) * s + 1, 2 * c * s) ∈ R ⟨r + 1, hr⟩ ⟨c, hc⟩ := by
              dsimp only [R]
              exact ⟨by wr_omega, by rw [hsucc1 (r + 1)]; wr_omega, le_rfl, by rw [hmul2, hsucc2]; wr_omega⟩
            rcases hadj with ⟨i1, j1, i2, j2, p1, p2, hi1, hj1, hi2, hj2, hc1, hc2, _⟩
            have hu1_v := p1 ▸ gridVertex_mem_elemWallVerts hi1 hj1 hc1
            have hu2_v := p2 ▸ gridVertex_mem_elemWallVerts hi2 hj2 hc2
            have hval := W0.subdiv.edgePath_valid _ hu1_v _ hu2_v (hdown_adj ⟨r, by wr_omega⟩ ⟨c, hc⟩ hr)
            have hne_u : W0.subdiv.vertMap (gridVertex (2 * H_flat) ((r + 1) * s) (2 * c * s)) ≠
                W0.subdiv.vertMap (gridVertex (2 * H_flat) ((r + 1) * s + 1) (2 * c * s)) :=
              fun h => (hdown_adj ⟨r, by wr_omega⟩ ⟨c, hc⟩ hr).ne (W0.subdiv.vertMap_inj _ hu1_v _ hu2_v h)
            exact hpath_join ⟨r, by wr_omega⟩ ⟨c, hc⟩ ⟨r + 1, hr⟩ ⟨c, hc⟩ _ _ _ hval.1 hval.2 hne_u
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W0.subdiv.vertMap_lt _ hu1_v), Or.inl ⟨_, hq1_R, rfl⟩⟩))))
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (W0.subdiv.vertMap_lt _ hu2_v), Or.inl ⟨_, hq2_R, rfl⟩⟩))))
              (fun z hz => Finset.mem_union_right _
                (by simp only [connDown, hr, ↓reduceIte, List.mem_toFinset]; exact hz))
        · -- Apex edge `(v, p * p)`:
          have h1 : ((apexGrid p).edge j).1 = v := (congrArg Prod.fst heq).symm
          have h2 : ((apexGrid p).edge j).2 = p * p := (congrArg Prod.snd heq).symm
          rw [h1, h2]
          let a : Fin p := ⟨v / p, Nat.div_lt_of_lt_mul (by wr_linarith)⟩
          let b : Fin p := ⟨v % p, Nat.mod_lt v (by wr_omega)⟩
          have hv_eq : B v = BBlock a b := by dsimp only [B, a, b]; simp only [hv, ↓reduceDIte]
          have hap_eq : B (p * p) = {y} := by dsimp only [B]; simp only [lt_irrefl, ↓reduceDIte]
          rw [hv_eq, hap_eq]
          obtain ⟨w, hwC, hwy⟩ := hgood a b
          have hw_lt : w < Q.n := (hQ.adj_lt hwy).2
          have hw_in : w ∈ BBlock a b :=
            Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw_lt, hwC⟩)))
          exact ⟨w, hw_in, y, Finset.mem_singleton_self y, hwy.symm⟩)
    refine ⟨M_apex, hM_apex, fun x hx => ?_⟩
    rw [hbset x hx, Set.disjoint_left]
    intro v hv hvX
    rw [Finset.mem_coe] at hv
    dsimp only [B] at hv
    split_ifs at hv with hlt
    · exact (hBBlock_sub_lt _ _ v hv).2 (Finset.mem_insert_of_mem hvX)
    · rw [Finset.mem_singleton] at hv; exact hyX (hv ▸ hvX)

end MinorDecomp


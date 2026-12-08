module

public import MinorDecomp.Lean.Defs
public import MinorDecomp.Statement.Surface
public import Mathlib.Computability.Partrec
import MinorDecomp.Maps.Surfaces
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import MinorDecomp.Wram.FastArithHook

/-!
# Target statement of Leaf and Seymour (2015), Theorem 1.2

This file states Theorem 1.2 of A. Leaf and P. Seymour, *Tree-width and planar minors*,
J. Combin. Theory Ser. B **111** (2015), 38–53 (author preprint `ark:/88435/pr1837h`, p. 3,
proved as `5.3` on p. 14):

> **1.2.** For every simple planar graph $H$ with $h$ vertices, every graph with no $H$-minor
> has tree-width at most $2^{15h + 8h\log_2(h)}$.

In M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026), Section 15 (`sec:r5n-numerical`) writes this bound as
`b_pl(v) = 2^{15v} v^{8v}` (`planarForcingBound`):

> For a positive integer $v$, define the planar-minor forcing bound by $b_{\rm pl}(v) = 2^{15v} v^{8v}$.
> This is the bound of Leaf and Seymour `[LeafSeymour15, Theorem 1.2]`: every graph of larger
> treewidth contains each prescribed simple planar graph on $v$ vertices as a minor.

The paper uses this bound in Theorem 2.1, Lemma 5.1 / Claim 5.D, Claim 9.E, two steps of the
proof of Lemma 14.1 (the apex-grid exclusion step and the apex-or-folio step), and Section 15.

Main declarations:
- `planarForcingBound`: the computable function `n ↦ 2 ^ (15 * n) * n ^ (8 * n)`, with
  `computable_planarForcingBound`.
- `LeafSeymourStatement`: the formalization of `[LeafSeymour15, Theorem 1.2]` using
  `Graph.TreewidthGt`, `Graph.HasMinor`, and `Graph.EmbedsIn 2 True`.
- `completeGraph`: the complete graph `K_n`.
- Small base cases (`leafSeymour_of_n_le_two`) and minor-model helpers (`Graph.HasMinor.refl`,
  `Graph.HasMinor.trans`, `Graph.HasMinor.of_subgraph`).
-/

namespace MinorDecomp

/-! ## The explicit planar forcing bound `b_pl(n)` -/

@[expose] public section

/-- The explicit planar forcing bound `b_pl(n) = 2^{15n} n^{8n}` of Leaf and Seymour
(JCTB 2015, Theorem 1.2), as used in Section 15 and in the apex-grid exclusion step of
Lemma 14.1. -/
def planarForcingBound (n : ℕ) : ℕ :=
  2 ^ (15 * n) * n ^ (8 * n)

/-- Theorem 1.2 of A. Leaf and P. Seymour, *Tree-width and planar minors*, J. Combin. Theory
Ser. B **111** (2015), 38–53 (p. 3, proved as `5.3`, p. 14):

> **1.2.** For every simple planar graph $H$ with $h$ vertices, every graph with no $H$-minor
> has tree-width at most $2^{15h + 8h\log_2(h)}$.

Equivalently (Claim 15.A1): every valid graph `G` with `G.TreewidthGt (b_pl H.n)`
contains every simple planar graph `H` (`H.EmbedsIn 2 True`) as a minor (`H.HasMinor G`). -/
def LeafSeymourStatement : Prop :=
  ∀ (H G : Graph), H.IsSimple → H.EmbedsIn 2 True → G.IsValid →
    G.TreewidthGt (planarForcingBound H.n) → H.HasMinor G

/-- The complete simple graph `K_m` on vertices `0, …, m - 1`, with edges `(u, v)` for `u < v`. -/
def completeGraph (m : ℕ) : Graph where
  n := m
  edges :=
    (List.range m).flatMap fun u =>
      (List.range m).filterMap fun v => if u < v then some (u, v) else none

end

public section

/-- `planarForcingBound` is computable. -/
theorem computable_planarForcingBound : Computable planarForcingBound := by
  have hpow : Primrec₂ (fun a b : ℕ => a ^ b) := by
    have h1 : Primrec (Nat.unpaired (· ^ ·)) := Primrec.nat_iff.mpr Nat.Primrec.pow
    exact (h1.comp Primrec.encode).of_eq fun ⟨a, b⟩ => by
      simp [Nat.unpaired, Encodable.encode, Encodable.encodeSigma]
  have h15 : Primrec (fun n : ℕ => 15 * n) :=
    Primrec.nat_mul.comp (Primrec.const 15) Primrec.id
  have h8 : Primrec (fun n : ℕ => 8 * n) :=
    Primrec.nat_mul.comp (Primrec.const 8) Primrec.id
  have hpow1 : Primrec (fun n : ℕ => 2 ^ (15 * n)) :=
    hpow.comp (Primrec.const 2) h15
  have hpow2 : Primrec (fun n : ℕ => n ^ (8 * n)) :=
    hpow.comp Primrec.id h8
  exact (Primrec.nat_mul.comp hpow1 hpow2).to_comp

theorem planarForcingBound_pos (n : ℕ) : 0 < planarForcingBound n := by
  unfold planarForcingBound
  rcases n with _ | n
  · decide
  · exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))

theorem planarForcingBound_mono {a b : ℕ} (h : a ≤ b) :
    planarForcingBound a ≤ planarForcingBound b := by
  unfold planarForcingBound
  have h1 : 2 ^ (15 * a) ≤ 2 ^ (15 * b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : a ^ (8 * a) ≤ b ^ (8 * b) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp only [Nat.mul_zero, Nat.pow_zero]
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp
      · exact Nat.one_le_pow _ _ hb
    · calc
        a ^ (8 * a) ≤ b ^ (8 * a) := Nat.pow_le_pow_left h (8 * a)
        _ ≤ b ^ (8 * b) := Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.mul_le_mul h1 h2

/-! ## Complete graphs and treewidth lower bound -/

lemma mem_completeGraph_edges_iff {m : ℕ} {e : ℕ × ℕ} :
    e ∈ (completeGraph m).edges ↔ e.1 < e.2 ∧ e.2 < m := by
  simp only [completeGraph, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨u, hu, v, hv, hif⟩
    split_ifs at hif with huv
    · injection hif with hpair
      rw [← hpair]
      exact ⟨huv, hv⟩
  · rintro ⟨h1, h2⟩
    exact ⟨e.1, by omega, e.2, h2, by simp [h1]⟩

theorem completeGraph_isValid (m : ℕ) : (completeGraph m).IsValid := by
  intro e he
  rw [mem_completeGraph_edges_iff] at he
  exact ⟨by change e.1 < m; omega, he.2⟩

theorem completeGraph_isSimple (m : ℕ) : (completeGraph m).IsSimple := by
  refine ⟨completeGraph_isValid m, ?_, ?_⟩
  · intro e he
    rw [mem_completeGraph_edges_iff] at he
    omega
  · have hnodup_edges : (completeGraph m).edges.Nodup := by
      unfold completeGraph
      dsimp only
      rw [List.nodup_flatMap]
      refine ⟨fun u _ => ?_, ?_⟩
      · refine List.Nodup.filterMap (fun v₁ v₂ a h₁ h₂ => ?_) List.nodup_range
        split_ifs at h₁ h₂ with hu1 hu2
        · simp only [Option.mem_def, Option.some.injEq] at h₁ h₂
          exact congrArg Prod.snd (h₁.trans h₂.symm)
        · simp at h₂
        · simp at h₁
        · simp at h₁
      · exact List.Pairwise.imp_of_mem (fun {u₁ u₂} _ _ hne e he₁ he₂ => by
          simp only [List.mem_filterMap, List.mem_range] at he₁ he₂
          rcases he₁ with ⟨v₁, _, h₁⟩
          rcases he₂ with ⟨v₂, _, h₂⟩
          split_ifs at h₁ h₂
          simp only [Option.some.injEq] at h₁ h₂
          exact hne (congrArg Prod.fst (h₁.trans h₂.symm))) List.nodup_range
    refine (List.nodup_map_iff_inj_on hnodup_edges).mpr fun e₁ he₁ e₂ he₂ hs => ?_
    rw [mem_completeGraph_edges_iff] at he₁ he₂
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · omega

lemma completeGraph_adj_iff {m u v : ℕ} :
    (completeGraph m).adj.Adj u v ↔ u < m ∧ v < m ∧ u ≠ v := by
  constructor
  · rintro ⟨hne, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    · rw [mem_completeGraph_edges_iff] at he
      exact ⟨by omega, by omega, hne⟩
  · rintro ⟨hu, hv, hne⟩
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ⟨hne, (u, v), mem_completeGraph_edges_iff.mpr ⟨h, hv⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hne, (v, u), mem_completeGraph_edges_iff.mpr ⟨h, hu⟩, Or.inr ⟨rfl, rfl⟩⟩

/-! ## Basic minor-model lemmas -/

lemma Graph.HasMinor.refl {G : Graph} (hG : G.IsValid) : G.HasMinor G := by
  refine ⟨⟨List.ofFn (fun x : Fin G.n => [x.1]), List.ofFn (fun j : Fin G.m => j.1)⟩, ?_⟩
  have hbr : ∀ x < G.n,
      (MinorModel.mk (List.ofFn (fun x : Fin G.n => [x.1]))
        (List.ofFn (fun j : Fin G.m => j.1))).branchSet x = {x} := by
    intro x hx
    ext v
    simp [MinorModel.branchSet, List.getD_eq_getElem?_getD, hx]
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩
  · intro x hx v hv
    rw [hbr x hx] at hv; exact hv ▸ hx
  · intro x hx
    rw [hbr x hx]
    refine { preconnected := ?_, nonempty := ⟨⟨x, rfl⟩⟩ }
    rintro ⟨a, rfl⟩ ⟨b, rfl⟩
    exact SimpleGraph.Reachable.refl _
  · intro x hx y hy hne
    rw [hbr x hx, hbr y hy]
    exact Set.disjoint_singleton.mpr hne
  · intro j
    have hget : (List.ofFn (fun j : Fin G.m => j.1)).getD j.1 0 = j.1 := by
      simp [List.getD_eq_getElem?_getD, j.2]
    refine ⟨by rw [hget]; exact j.2, ?_⟩
    have h12 := hG (G.edge j) (List.getElem_mem j.2)
    refine ⟨(G.edge j).1, by rw [hbr _ h12.1]; rfl, (G.edge j).2, by rw [hbr _ h12.2]; rfl, ?_⟩
    have heq : G.edge ⟨(List.ofFn fun j : Fin G.m => j.1).getD j.1 0, by rw [hget]; exact j.2⟩ =
        G.edge j := by
      congr 1; exact Fin.ext hget
    rw [heq]
    exact Or.inl ⟨rfl, rfl⟩

/-- Transitivity of `Graph.HasMinor`: if `H` is a minor of `K` and `K` is a minor of `G`, then
`H` is a minor of `G`. -/
theorem Graph.HasMinor.trans {H K G : Graph} (hH : H.IsValid) (hHK : H.HasMinor K)
    (hKG : K.HasMinor G) : H.HasMinor G := by
  classical
  rcases hHK with ⟨M₁, hlenB₁, hlenE₁, hbd₁, hconn₁, hdisj₁, hedge₁⟩
  rcases hKG with ⟨M₂, hlenB₂, hlenE₂, hbd₂, hconn₂, hdisj₂, hedge₂⟩
  -- For each `x < H.n`, its branch list in `G` is the flatMap of `M₂.branch` over `M₁.branch[x]`.
  let brList : Fin H.n → List ℕ := fun x =>
    (M₁.branch.getD x.1 []).flatMap (fun y => M₂.branch.getD y [])
  have hmem_brList : ∀ (x : Fin H.n) (v : ℕ),
      v ∈ brList x ↔ ∃ y ∈ M₁.branchSet x.1, v ∈ M₂.branchSet y := by
    intro x v
    simp [brList, MinorModel.branchSet, List.mem_flatMap]
  -- For each edge `j` of `H`, compose `M₁.edge[j]` with `M₂.edge`.
  have hedge_comp : ∀ j : Fin H.m,
      ∃ eG : Fin G.m,
        ∃ a ∈ brList ⟨(H.edge j).1, (hH (H.edge j) (List.getElem_mem j.2)).1⟩,
        ∃ b ∈ brList ⟨(H.edge j).2, (hH (H.edge j) (List.getElem_mem j.2)).2⟩,
          Joins (G.edge eG) a b := by
    intro j
    obtain ⟨hj1, u, hu, v, hv, hjoin1⟩ := hedge₁ j
    let k : Fin K.m := ⟨M₁.edge.getD j.1 0, hj1⟩
    obtain ⟨hk2, a, ha, b, hb, hjoin2⟩ := hedge₂ k
    refine ⟨⟨M₂.edge.getD k.1 0, hk2⟩, ?_⟩
    rcases hjoin1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨a, (hmem_brList _ _).mpr ⟨u, hu, h1 ▸ ha⟩,
        b, (hmem_brList _ _).mpr ⟨v, hv, h2 ▸ hb⟩, hjoin2⟩
    · refine ⟨b, (hmem_brList _ _).mpr ⟨u, hu, h2 ▸ hb⟩,
        a, (hmem_brList _ _).mpr ⟨v, hv, h1 ▸ ha⟩, Or.symm hjoin2⟩
  choose fE hfE using hedge_comp
  let M : MinorModel := ⟨List.ofFn brList, List.ofFn (fun j => (fE j).1)⟩
  have hbr : ∀ x : Fin H.n, M.branchSet x.1 = {v | v ∈ brList x} := by
    intro x; ext v; simp [M, MinorModel.branchSet, List.getD_eq_getElem?_getD, x.2]
  refine ⟨M, by simp [M], by simp [M], ?_, ?_, ?_, ?_⟩
  · intro x hx v hv
    rw [hbr ⟨x, hx⟩] at hv
    obtain ⟨y, hy, hvy⟩ := (hmem_brList ⟨x, hx⟩ v).mp hv
    exact hbd₂ y (hbd₁ x hx y hy) v hvy
  · intro x hx
    rw [hbr ⟨x, hx⟩]
    have hx_conn := hconn₁ x hx
    obtain ⟨⟨y₀, hy₀⟩⟩ := hx_conn.nonempty
    obtain ⟨⟨v₀, hv₀⟩⟩ := (hconn₂ y₀ (hbd₁ x hx y₀ hy₀)).nonempty
    have hv₀_mem : v₀ ∈ {v | v ∈ brList ⟨x, hx⟩} :=
      (hmem_brList ⟨x, hx⟩ v₀).mpr ⟨y₀, hy₀, hv₀⟩
    refine { preconnected := ?_, nonempty := ⟨⟨v₀, hv₀_mem⟩⟩ }
    -- Helper: reachability inside `M₂.branchSet y` lifts into `brList x`.
    have hlift_branch : ∀ {y : ℕ} (hy : y ∈ M₁.branchSet x) {u v : ℕ}
        (hu : u ∈ M₂.branchSet y) (hv : v ∈ M₂.branchSet y),
        (G.adj.induce {w | w ∈ brList ⟨x, hx⟩}).Reachable
          ⟨u, (hmem_brList ⟨x, hx⟩ u).mpr ⟨y, hy, hu⟩⟩
          ⟨v, (hmem_brList ⟨x, hx⟩ v).mpr ⟨y, hy, hv⟩⟩ := by
      intro y hy u v hu hv
      have hwalk_lift : ∀ {p₁ p₂ : M₂.branchSet y},
          (G.adj.induce (M₂.branchSet y)).Walk p₁ p₂ →
          (G.adj.induce {w | w ∈ brList ⟨x, hx⟩}).Reachable
            ⟨p₁.1, (hmem_brList ⟨x, hx⟩ p₁.1).mpr ⟨y, hy, p₁.2⟩⟩
            ⟨p₂.1, (hmem_brList ⟨x, hx⟩ p₂.1).mpr ⟨y, hy, p₂.2⟩⟩ := by
        intro p₁ p₂ p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b c hab _ ih =>
          have hstep : (G.adj.induce {w | w ∈ brList ⟨x, hx⟩}).Adj
              ⟨a.1, (hmem_brList ⟨x, hx⟩ a.1).mpr ⟨y, hy, a.2⟩⟩
              ⟨b.1, (hmem_brList ⟨x, hx⟩ b.1).mpr ⟨y, hy, b.2⟩⟩ := hab
          exact hstep.reachable.trans ih
      obtain ⟨p⟩ := (hconn₂ y (hbd₁ x hx y hy)).preconnected ⟨u, hu⟩ ⟨v, hv⟩
      exact hwalk_lift p
    -- Helper: an edge in `K[M₁.branchSet x]` bridges the corresponding `M₂` branch sets in `G`.
    have hbridge : ∀ {y₁ y₂ : ℕ} (hy₁ : y₁ ∈ M₁.branchSet x) (hy₂ : y₂ ∈ M₁.branchSet x),
        K.adj.Adj y₁ y₂ →
        ∀ {u : ℕ} (hu : u ∈ M₂.branchSet y₁) {v : ℕ} (hv : v ∈ M₂.branchSet y₂),
          (G.adj.induce {w | w ∈ brList ⟨x, hx⟩}).Reachable
            ⟨u, (hmem_brList ⟨x, hx⟩ u).mpr ⟨y₁, hy₁, hu⟩⟩
            ⟨v, (hmem_brList ⟨x, hx⟩ v).mpr ⟨y₂, hy₂, hv⟩⟩ := by
      intro y₁ y₂ hy₁ hy₂ hadj u hu v hv
      rcases hadj with ⟨hne, e, he, hjoin⟩
      rw [List.mem_iff_getElem] at he
      rcases he with ⟨idx, hidx, rfl⟩
      obtain ⟨hgm, a, ha, b, hb, hjoinG⟩ := hedge₂ ⟨idx, hidx⟩
      have hadjG : G.adj.Adj a b := by
        refine ⟨?_, G.edge ⟨M₂.edge.getD idx 0, hgm⟩, List.getElem_mem hgm, hjoinG⟩
        intro hab
        have h1lt := hbd₁ x hx y₁ hy₁
        have h2lt := hbd₁ x hx y₂ hy₂
        rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hdisj := hdisj₂ y₁ h1lt y₂ h2lt hne
          exact Set.disjoint_left.mp hdisj (h1 ▸ ha) (hab ▸ h2 ▸ hb)
        · have hdisj := hdisj₂ y₂ h2lt y₁ h1lt hne.symm
          exact Set.disjoint_left.mp hdisj (h1 ▸ ha) (hab ▸ h2 ▸ hb)
      rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ha' : a ∈ M₂.branchSet y₁ := h1 ▸ ha
        have hb' : b ∈ M₂.branchSet y₂ := h2 ▸ hb
        have hstep : (G.adj.induce {w | w ∈ brList ⟨x, hx⟩}).Adj
            ⟨a, (hmem_brList ⟨x, hx⟩ a).mpr ⟨y₁, hy₁, ha'⟩⟩
            ⟨b, (hmem_brList ⟨x, hx⟩ b).mpr ⟨y₂, hy₂, hb'⟩⟩ := hadjG
        exact (hlift_branch hy₁ hu ha').trans (hstep.reachable.trans (hlift_branch hy₂ hb' hv))
      · have ha' : a ∈ M₂.branchSet y₂ := h1 ▸ ha
        have hb' : b ∈ M₂.branchSet y₁ := h2 ▸ hb
        have hstep : (G.adj.induce {w | w ∈ brList ⟨x, hx⟩}).Adj
            ⟨b, (hmem_brList ⟨x, hx⟩ b).mpr ⟨y₁, hy₁, hb'⟩⟩
            ⟨a, (hmem_brList ⟨x, hx⟩ a).mpr ⟨y₂, hy₂, ha'⟩⟩ := hadjG.symm
        exact (hlift_branch hy₁ hu hb').trans (hstep.reachable.trans (hlift_branch hy₂ ha' hv))
    intro ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨y₁, hy₁, huy₁⟩ := (hmem_brList ⟨x, hx⟩ u).mp hu
    obtain ⟨y₂, hy₂, hvy₂⟩ := (hmem_brList ⟨x, hx⟩ v).mp hv
    have hwalk_chain : ∀ {q₁ q₂ : M₁.branchSet x},
        (K.adj.induce (M₁.branchSet x)).Walk q₁ q₂ →
        ∀ {u' : ℕ} (hu' : u' ∈ M₂.branchSet q₁.1) {v' : ℕ} (hv' : v' ∈ M₂.branchSet q₂.1),
          (G.adj.induce {w | w ∈ brList ⟨x, hx⟩}).Reachable
            ⟨u', (hmem_brList ⟨x, hx⟩ u').mpr ⟨q₁.1, q₁.2, hu'⟩⟩
            ⟨v', (hmem_brList ⟨x, hx⟩ v').mpr ⟨q₂.1, q₂.2, hv'⟩⟩ := by
      intro q₁ q₂ p
      induction p with
      | @nil q => intro u' hu' v' hv'; exact hlift_branch q.2 hu' hv'
      | @cons ya yb yc hab _ ih =>
        intro u' hu' v' hv'
        obtain ⟨⟨w, hw⟩⟩ := (hconn₂ yb.1 (hbd₁ x hx yb.1 yb.2)).nonempty
        exact (hbridge ya.2 yb.2 hab hu' hw).trans (ih hw hv')
    obtain ⟨p⟩ := hx_conn.preconnected ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    exact hwalk_chain p huy₁ hvy₂
  · intro x hx y hy hne
    rw [hbr ⟨x, hx⟩, hbr ⟨y, hy⟩]
    refine Set.disjoint_left.mpr fun v hvx hvy => ?_
    obtain ⟨a, hax, hva⟩ := (hmem_brList ⟨x, hx⟩ v).mp hvx
    obtain ⟨b, hby, hvb⟩ := (hmem_brList ⟨y, hy⟩ v).mp hvy
    have hab : a ≠ b := fun h => Set.disjoint_left.mp (hdisj₁ x hx y hy hne) hax (h ▸ hby)
    exact Set.disjoint_left.mp (hdisj₂ a (hbd₁ x hx a hax) b (hbd₁ y hy b hby) hab) hva hvb
  · intro j
    have hget : M.edge.getD j.1 0 = (fE j).1 := by
      simp [M, List.getD_eq_getElem?_getD, j.2]
    refine ⟨by rw [hget]; exact (fE j).2, ?_⟩
    rcases hfE j with ⟨a, ha, b, hb, hjoin⟩
    have h1 := (hH (H.edge j) (List.getElem_mem j.2)).1
    have h2 := (hH (H.edge j) (List.getElem_mem j.2)).2
    refine ⟨a, by rw [hbr ⟨(H.edge j).1, h1⟩]; exact ha,
      b, by rw [hbr ⟨(H.edge j).2, h2⟩]; exact hb, ?_⟩
    have heq : G.edge ⟨M.edge.getD j.1 0, by rw [hget]; exact (fE j).2⟩ = G.edge (fE j) := by
      congr 1; exact Fin.ext hget
    rwa [heq]

/-! ## Small base cases (`H.n ≤ 2`) -/

/-- Any simple graph on `0`, `1`, or `2` vertices satisfies the Leaf–Seymour implication. -/
theorem leafSeymour_of_n_le_two {H G : Graph} (hH : H.IsSimple) (hG : G.IsValid)
    (hn : H.n ≤ 2) (htw : G.TreewidthGt (planarForcingBound H.n)) : H.HasMinor G := by
  have hgt0 : G.TreewidthGt 0 := fun D hD => by
    obtain ⟨t, ht⟩ := htw D hD
    have := planarForcingBound_pos H.n
    exact ⟨t, by omega⟩
  have hGn_pos : 0 < G.n := by
    by_contra h0
    have hGn0 : G.n = 0 := by omega
    have hGe : G.edges = [] := by
      cases h : G.edges with
      | nil => rfl
      | cons e _ =>
        have := hG e (by rw [h]; simp)
        omega
    let D : TreeDecomp := ⟨[[]], []⟩
    have hD : D.IsTreeDecomposition G := by
      refine ⟨by simp [D], by simp [D], ?_, fun _ => rfl, ?_, ?_, ?_, ?_⟩
      · refine ⟨{ preconnected := ?_, nonempty := ⟨⟨0, by simp [D, TreeDecomp.k]⟩⟩ }, ?_⟩
        · intro a b
          have : a = b := Fin.ext (by have := a.2; have := b.2; simp [D, TreeDecomp.k] at *; omega)
          rw [this]
        · intro v p hp
          exact absurd hp.three_le_length (by
            cases p with
            | nil => simp
            | cons hadj _ =>
              simp [D, TreeDecomp.tree] at hadj)
      · intro t v hv
        have ht0 : t.1 = 0 := by have := t.2; simp [D, TreeDecomp.k] at this; omega
        simp [D, TreeDecomp.bag, ht0] at hv
      · intro v hv; omega
      · intro e he; rw [hGe] at he; simp at he
      · intro v hv; omega
    obtain ⟨t, ht⟩ := hgt0 D hD
    have ht0 : t.1 = 0 := by have := t.2; simp [D, TreeDecomp.k] at this; omega
    simp [D, TreeDecomp.bag, ht0] at ht
  rcases Nat.lt_or_eq_of_le hn with hlt2 | hn2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt2) with hlt1 | hn1
    · -- `H.n = 0`: empty model
      have hn0 : H.n = 0 := by omega
      have hHe : H.edges = [] := by
        cases h : H.edges with
        | nil => rfl
        | cons e _ =>
          have := hH.1 e (by rw [h]; simp)
          omega
      refine ⟨⟨[], []⟩, by simp [hn0], by simp [Graph.m, hHe], ?_, ?_, ?_, ?_⟩
      · intro x hx; omega
      · intro x hx; omega
      · intro x hx; omega
      · intro j; simp [Graph.m, hHe] at j; exact Fin.elim0 j
    · -- `H.n = 1`: single vertex `[0]`
      have hHe : H.edges = [] := by
        cases h : H.edges with
        | nil => rfl
        | cons e _ =>
          have hv := hH.1 e (by rw [h]; simp)
          have hne := hH.2.1 e (by rw [h]; simp)
          omega
      refine ⟨⟨[[0]], []⟩, by simp [hn1], by simp [Graph.m, hHe], ?_, ?_, ?_, ?_⟩
      · intro x hx v hv
        have hx0 : x = 0 := by omega
        subst hx0
        simp [MinorModel.branchSet] at hv
        omega
      · intro x hx
        have hx0 : x = 0 := by omega
        subst hx0
        refine { preconnected := ?_, nonempty := ⟨⟨0, by simp [MinorModel.branchSet]⟩⟩ }
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        simp [MinorModel.branchSet] at ha hb
        subst ha; subst hb
        exact SimpleGraph.Reachable.refl _
      · intro x hx y hy hne; omega
      · intro j; simp [Graph.m, hHe] at j; exact Fin.elim0 j
  · -- `H.n = 2`: `G` must have a non-loop edge (else `tw(G) ≤ 0`, contradicting `hgt0`).
    have hex_edge : ∃ j : Fin G.m, (G.edge j).1 ≠ (G.edge j).2 := by
      by_contra hno
      push Not at hno
      -- Build a path tree decomposition of `G` with singleton bags `[0], …, [G.n - 1]`.
      let D : TreeDecomp :=
        ⟨(List.range G.n).map (fun v => [v]),
         (List.range (G.n - 1)).map (fun i => (i, i + 1))⟩
      have hDk : D.k = G.n := by simp [D, TreeDecomp.k]
      have hbag : ∀ t : Fin D.k, D.bag t = {t.1} := by
        intro t
        ext v
        simp [D, TreeDecomp.bag, List.getD_eq_getElem?_getD, show t.1 < G.n by omega]
      have htree_adj : ∀ s t : Fin D.k, D.tree.Adj s t ↔ s.1 + 1 = t.1 ∨ t.1 + 1 = s.1 := by
        intro s t
        constructor
        · rintro ⟨hne, e, he, hjoin⟩
          simp only [D, List.mem_map, List.mem_range] at he
          rcases he with ⟨i, hi, rfl⟩
          rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        · intro h
          refine ⟨by intro heq; rw [heq] at h; omega, ?_⟩
          rcases h with h | h
          · exact ⟨(s.1, s.1 + 1), by
              simp only [D, List.mem_map, List.mem_range]
              exact ⟨s.1, by omega, rfl⟩, Or.inl ⟨rfl, h⟩⟩
          · exact ⟨(t.1, t.1 + 1), by
              simp only [D, List.mem_map, List.mem_range]
              exact ⟨t.1, by omega, rfl⟩, Or.inr ⟨rfl, h⟩⟩
      have hD_tree : D.tree.IsTree := by
        -- Path graph on `Fin D.k` (`D.k = G.n ≥ 1`) is a tree via `SimpleGraph.pathGraph`.
        have hiso : D.tree ≃g SimpleGraph.pathGraph D.k :=
          { toEquiv := Equiv.refl _
            map_rel_iff' := fun {a b} => by
              rw [SimpleGraph.pathGraph_adj, htree_adj]; rfl }
        have : Nonempty (Fin D.k) := ⟨⟨0, by omega⟩⟩
        have hconn : D.tree.Connected := by
          refine { preconnected := ?_, nonempty := this }
          intro a b
          have h0 : ∀ n (hn : n < D.k), D.tree.Reachable ⟨0, by omega⟩ ⟨n, hn⟩ := by
            intro n
            induction n with
            | zero => intro _; exact SimpleGraph.Reachable.refl _
            | succ n ih =>
              intro hn
              exact (ih (by omega)).trans
                (SimpleGraph.Adj.reachable ((htree_adj _ _).mpr (Or.inl rfl)))
          exact (h0 a.1 a.2).symm.trans (h0 b.1 b.2)
        refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩
        -- Count edges of `D.tree`: bijection with `Fin (D.k - 1)` sending `i` to `s(i, i+1)`.
        have hedge_set : D.tree.edgeSet =
            Set.range (fun i : Fin (D.k - 1) =>
              s((⟨i.1, by omega⟩ : Fin D.k), (⟨i.1 + 1, by omega⟩ : Fin D.k))) := by
          ext e
          induction e with
          | _ a b =>
            simp only [SimpleGraph.mem_edgeSet, htree_adj, Set.mem_range]
            constructor
            · rintro (h | h)
              · refine ⟨⟨a.1, by omega⟩, ?_⟩
                rw [Sym2.eq_iff]; left; exact ⟨Fin.ext rfl, Fin.ext h⟩
              · refine ⟨⟨b.1, by omega⟩, ?_⟩
                rw [Sym2.eq_iff]; right; exact ⟨Fin.ext rfl, Fin.ext h⟩
            · rintro ⟨i, hi⟩
              rw [Sym2.eq_iff] at hi
              rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left
                have h1' : i.1 = a.1 := congrArg Fin.val h1
                have h2' : i.1 + 1 = b.1 := congrArg Fin.val h2
                omega
              · right
                have h1' : i.1 = b.1 := congrArg Fin.val h1
                have h2' : i.1 + 1 = a.1 := congrArg Fin.val h2
                omega
        have hinj : Function.Injective (fun i : Fin (D.k - 1) =>
            s((⟨i.1, by omega⟩ : Fin D.k), (⟨i.1 + 1, by omega⟩ : Fin D.k))) := by
          intro i j hij
          rw [Sym2.eq_iff] at hij
          rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact Fin.ext (congrArg (Fin.val : Fin D.k → ℕ) h1)
          · have h1' : i.1 = j.1 + 1 := congrArg (Fin.val : Fin D.k → ℕ) h1
            have h2' : i.1 + 1 = j.1 := congrArg (Fin.val : Fin D.k → ℕ) h2
            omega
        rw [hedge_set, Nat.card_range_of_injective hinj, Nat.card_fin, Nat.card_fin]
        omega
      have hD : D.IsTreeDecomposition G := by
        refine ⟨?_, ?_, hD_tree, fun h => by omega, ?_, ?_, ?_, ?_⟩
        · intro e he
          simp only [D, List.mem_map, List.mem_range] at he
          rcases he with ⟨i, hi, rfl⟩
          exact ⟨by omega, by omega, by omega⟩
        · have hnd : ((List.range (G.n - 1)).map (fun i => s(i, i + 1))).Nodup :=
            List.nodup_range.map (fun a b h => by
              rw [Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩ <;> omega)
          simpa [D, List.map_map, Function.comp_def] using hnd
        · intro t v hv
          rw [hbag t, Finset.mem_singleton] at hv
          omega
        · intro v hv
          exact ⟨⟨v, by omega⟩, by rw [hbag]; simp⟩
        · intro e he
          rw [List.mem_iff_getElem] at he
          rcases he with ⟨idx, hidx, rfl⟩
          have heq := hno ⟨idx, hidx⟩
          have hlt := (hG (G.edge ⟨idx, hidx⟩) (List.getElem_mem hidx)).1
          refine ⟨⟨(G.edge ⟨idx, hidx⟩).1, by omega⟩, ?_, ?_⟩
          · rw [hbag]; exact Finset.mem_singleton.mpr rfl
          · rw [hbag]; exact Finset.mem_singleton.mpr heq.symm
        · intro v hv
          have hv_mem : v ∈ D.bag (⟨v, by omega⟩ : Fin D.k) := by rw [hbag]; simp
          refine { preconnected := ?_, nonempty := ⟨⟨⟨v, by omega⟩, hv_mem⟩⟩ }
          rintro ⟨a, ha⟩ ⟨b, hb⟩
          have ha' : a.1 = v := by
            change v ∈ D.bag a at ha; rw [hbag, Finset.mem_singleton] at ha; exact ha.symm
          have hb' : b.1 = v := by
            change v ∈ D.bag b at hb; rw [hbag, Finset.mem_singleton] at hb; exact hb.symm
          have : (⟨a, ha⟩ : {t : Fin D.k | v ∈ D.bag t}) = ⟨b, hb⟩ :=
            Subtype.ext (Fin.ext (ha'.trans hb'.symm))
          rw [this]
      obtain ⟨t, ht⟩ := hgt0 D hD
      rw [hbag t, Finset.card_singleton] at ht
      omega
    obtain ⟨j₀, hj₀_ne⟩ := hex_edge
    have hlt := hG (G.edge j₀) (List.getElem_mem j₀.2)
    let u₀ := (G.edge j₀).1
    let v₀ := (G.edge j₀).2
    refine ⟨⟨[[u₀], [v₀]], List.replicate H.m j₀.1⟩, by simp [hn2], by simp, ?_, ?_, ?_, ?_⟩
    · intro x hx v hv
      have hx' : x = 0 ∨ x = 1 := by omega
      rcases hx' with rfl | rfl
      · simp [MinorModel.branchSet] at hv; subst hv; exact hlt.1
      · simp [MinorModel.branchSet] at hv; subst hv; exact hlt.2
    · intro x hx
      have hx' : x = 0 ∨ x = 1 := by omega
      rcases hx' with rfl | rfl
      · refine { preconnected := ?_, nonempty := ⟨⟨u₀, by simp [MinorModel.branchSet]⟩⟩ }
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        simp [MinorModel.branchSet] at ha hb; subst ha; subst hb
        exact SimpleGraph.Reachable.refl _
      · refine { preconnected := ?_, nonempty := ⟨⟨v₀, by simp [MinorModel.branchSet]⟩⟩ }
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        simp [MinorModel.branchSet] at ha hb; subst ha; subst hb
        exact SimpleGraph.Reachable.refl _
    · intro x hx y hy hne
      have hx' : x = 0 ∨ x = 1 := by omega
      have hy' : y = 0 ∨ y = 1 := by omega
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact absurd rfl hne
      · refine Set.disjoint_left.mpr fun w hw1 hw2 => ?_
        simp [MinorModel.branchSet] at hw1 hw2
        exact hj₀_ne (hw1.symm.trans hw2)
      · refine Set.disjoint_left.mpr fun w hw1 hw2 => ?_
        simp [MinorModel.branchSet] at hw1 hw2
        exact hj₀_ne (hw2.symm.trans hw1)
      · exact absurd rfl hne
    · intro j
      have hget : (List.replicate H.m j₀.1).getD j.1 0 = j₀.1 := by
        simp [List.getD_eq_getElem?_getD, j.2]
      refine ⟨by rw [hget]; exact j₀.2, ?_⟩
      have he_valid := hH.1 (H.edge j) (List.getElem_mem j.2)
      have he_ne := hH.2.1 (H.edge j) (List.getElem_mem j.2)
      have h1 : (H.edge j).1 = 0 ∨ (H.edge j).1 = 1 := by omega
      have h2 : (H.edge j).2 = 0 ∨ (H.edge j).2 = 1 := by omega
      have heqG : G.edge ⟨(List.replicate H.m j₀.1).getD j.1 0, by rw [hget]; exact j₀.2⟩ =
          G.edge j₀ := by congr 1; exact Fin.ext hget
      rw [heqG]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) he_ne
      · exact ⟨u₀, by simp [MinorModel.branchSet, h1], v₀, by simp [MinorModel.branchSet, h2],
          Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨v₀, by simp [MinorModel.branchSet, h1], u₀, by simp [MinorModel.branchSet, h2],
          Or.inr ⟨rfl, rfl⟩⟩
      · exact absurd (h1.trans h2.symm) he_ne

end

end MinorDecomp

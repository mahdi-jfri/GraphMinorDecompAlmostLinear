module

public import MinorDecomp.Lean.SBDStore
import MinorDecomp.Lean.TreeBranch
import MinorDecomp.Wram.FastArithHook

/-!
# Parent edges of a stored superbranch decomposition

The program of Main Lemma 4.6 visits the nodes of the stored decomposition from the root down,
and contracts the edge from each node to its parent when needed. Going from the root down keeps
the cost linear: when a node `y` is visited, nothing has been merged into `y` yet, so moving `y`
into its parent costs `O(‖torso(y)‖)` in the original decomposition.

The store keeps, for each node `y` other than the root, the tree edge `nParEdge[y]` towards the
root. This file proves the facts about these edges that the program needs:

* `Valid.parEdge_of_side`: an edge `xy` with the root on the side of `x` is the parent edge of
  `y`. So every tree edge is the parent edge of one of its ends (`Valid.exists_parEdge_eq`), and
  different nodes have different parent edges (`Valid.parEdge_inj`).
* `Valid.child_of_half` and `Valid.half_of_child`: the children of `x` are the other ends of the
  half-edges of `x` other than the parent edge of `x`.
* `Valid.mem_of_closed`: a list that contains the root and the children of each of its members
  contains every node.

It also defines `IsTopOrder`, the order in which the program visits the nodes.
-/

public section

namespace MinorDecomp

namespace SBDState

/-- The end of the tree edge `te` other than `y`. -/
@[expose] def otherEnd (S : SBDState) (te y : ℕ) : ℕ :=
  if S.hNode.getD (2 * te) 0 = y then S.hNode.getD (2 * te + 1) 0 else S.hNode.getD (2 * te) 0

/-- The parent of `y`: the other end of its parent edge. -/
@[expose] def parNode (S : SBDState) (y : ℕ) : ℕ :=
  S.otherEnd (S.nParEdge.getD y 0) y

/-- `y` is a child of `x`: an active node other than the root whose parent is `x`. -/
@[expose] def IsChild (S : SBDState) (x y : ℕ) : Prop :=
  y < S.capN ∧ S.nActive.getD y 0 = 1 ∧ y ≠ S.root ∧ S.parNode y = x

/-- `q` lists the active nodes of `S` once each, from the root down: the root comes first, and
every other node comes after its parent. -/
structure IsTopOrder (S : SBDState) (q : List ℕ) : Prop where
  nodup : q.Nodup
  mem_iff : ∀ y, y ∈ q ↔ y < S.capN ∧ S.nActive.getD y 0 = 1
  head : q.getD 0 0 = S.root
  pos : 0 < q.length
  par : ∀ i, 0 < i → i < q.length → S.parNode (q.getD i 0) ∈ q.take i

variable {G : HGraph ℕ ℕ} {S : SBDState}

/-- The root as an active node. -/
@[expose] def Valid.rootN (hV : S.Valid G) : S.ActiveNode :=
  ⟨S.root, lt_of_lt_of_le hV.root_lt hV.nodeNext_le, hV.root_active⟩

/-- The two half-edges of an active tree edge, their tree edge, and their opposite halves. -/
private lemma Valid.half_facts (hV : S.Valid G) {te : ℕ} (hte : S.isActiveTE te) :
    S.hEdge.getD (2 * te) 0 = te ∧ S.hEdge.getD (2 * te + 1) 0 = te ∧
    S.hOpp.getD (2 * te) 0 = 2 * te + 1 ∧ S.hOpp.getD (2 * te + 1) 0 = 2 * te := by
  have h := hV.te_valid te hte
  exact ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- The two halves `hx` and `hy` of an active tree edge `te`, in either order. -/
private lemma Valid.pair_facts (hV : S.Valid G) {te hx hy : ℕ} (hte : S.isActiveTE te)
    (hh : (hx = 2 * te ∧ hy = 2 * te + 1) ∨ (hx = 2 * te + 1 ∧ hy = 2 * te)) :
    S.hEdge.getD hx 0 = te ∧ S.hEdge.getD hy 0 = te ∧ S.hOpp.getD hy 0 = hx ∧
      S.hOpp.getD hx 0 = hy ∧ S.hNode.getD hx 0 ≠ S.hNode.getD hy 0 ∧
      (hy = 2 * te ∨ hy = 2 * te + 1) := by
  have hf := hV.half_facts hte
  have hne := (hV.te_valid te hte).2.2.2.2.1
  rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hf.1, hf.2.1, hf.2.2.2, hf.2.2.1, hne, Or.inr rfl⟩
  · exact ⟨hf.2.1, hf.1, hf.2.2.1, hf.2.2.2, hne.symm, Or.inl rfl⟩

/-- The end of an active tree edge at one of its halves is an active node. -/
lemma Valid.end_active (hV : S.Valid G) {te h : ℕ} (hte : S.isActiveTE te)
    (hh : h = 2 * te ∨ h = 2 * te + 1) :
    S.hNode.getD h 0 < S.capN ∧ S.nActive.getD (S.hNode.getD h 0) 0 = 1 := by
  have := hV.te_valid te hte
  rcases hh with rfl | rfl
  · exact ⟨lt_of_lt_of_le this.1 hV.nodeNext_le, this.2.1⟩
  · exact ⟨lt_of_lt_of_le this.2.2.1 hV.nodeNext_le, this.2.2.2.1⟩

/-- The two ends of an active tree edge are adjacent. -/
lemma Valid.pair_adj (hV : S.Valid G) {te hx hy : ℕ} (hte : S.isActiveTE te)
    (hh : (hx = 2 * te ∧ hy = 2 * te + 1) ∨ (hx = 2 * te + 1 ∧ hy = 2 * te))
    {x y : S.ActiveNode} (hxv : S.hNode.getD hx 0 = x.1) (hyv : S.hNode.getD hy 0 = y.1) :
    S.activeTree.Adj y x := by
  have hne := (hV.pair_facts hte hh).2.2.2.2.1
  refine ⟨fun h => hne (by rw [hxv, hyv, h]), te, hte, ?_⟩
  rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨hxv, hyv⟩
  · exact Or.inl ⟨hyv, hxv⟩

/-- A half-edge of an active tree edge belongs to the list of half-edges of its node. -/
private lemma Valid.mem_half (hV : S.Valid G) {te h : ℕ} (hte : S.isActiveTE te)
    (hh : h = 2 * te ∨ h = 2 * te + 1) {t : ℕ} (ht : t < S.capN)
    (hta : S.nActive.getD t 0 = 1) (hv : S.hNode.getD h 0 = t) : h ∈ S.nodeHalfEdges t := by
  have hf := hV.half_facts hte
  have he : S.hEdge.getD h 0 = te := by rcases hh with rfl | rfl; exacts [hf.1, hf.2.1]
  exact ((hV.node_dll t ht hta).2.2.1 h).mpr ⟨⟨by rw [he]; exact hte, by rw [he]; exact hh⟩, hv⟩

/-- **An edge with the root on the side of one end is the parent edge of the other end.** -/
private lemma Valid.parEdge_of_side (hV : S.Valid G) {te hx hy : ℕ} (hte : S.isActiveTE te)
    (hh : (hx = 2 * te ∧ hy = 2 * te + 1) ∨ (hx = 2 * te + 1 ∧ hy = 2 * te))
    {x y : S.ActiveNode} (hxv : S.hNode.getD hx 0 = x.1) (hyv : S.hNode.getD hy 0 = y.1)
    (hroot : hV.rootN ∈ treeBranch S.activeTree y x) :
    y.1 ≠ S.root ∧ S.nParEdge.getD y.1 0 = te := by
  obtain ⟨-, hey, hoy, -, -, hyh⟩ := hV.pair_facts hte hh
  have hyx : S.activeTree.Adj y x := hV.pair_adj hte hh hxv hyv
  have hy_ne : y.1 ≠ S.root := by
    intro hyr
    have : y = hV.rootN := Subtype.ext hyr
    rw [this] at hroot
    exact self_notMem_treeBranch _ _ _ hroot
  refine ⟨hy_ne, ?_⟩
  obtain ⟨hte', p, hyp, hends, hrootp⟩ := hV.par_nonroot y hy_ne
  have hpx : p = x := by
    by_contra hpx
    exact treeBranch_disjoint_of_ne hV.isTree hyx hyp (Ne.symm hpx) hroot hrootp
  rw [hpx] at hends
  -- The half of the parent edge at `y` and the half of `te` at `y` lead to the same node `x`,
  -- so they are the same half.
  have hf' := hV.half_facts hte'
  obtain ⟨-, -, -, hnopar⟩ := hV.node_dll y.1 y.2.1 y.2.2
  have hy_half : hy ∈ S.nodeHalfEdges y.1 := hV.mem_half hte hyh y.2.1 y.2.2 hyv
  rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hmem' := hV.mem_half hte' (Or.inl rfl) y.2.1 y.2.2 h0
    have heq := hnopar _ hy_half _ hmem' (by rw [hoy, hxv, hf'.2.2.1, h1])
    exact hf'.1.symm.trans ((congrArg (S.hEdge.getD · 0) heq.symm).trans hey)
  · have hmem' := hV.mem_half hte' (Or.inr rfl) y.2.1 y.2.2 h1
    have heq := hnopar _ hy_half _ hmem' (by rw [hoy, hxv, hf'.2.2.2, h0])
    exact hf'.2.1.symm.trans ((congrArg (S.hEdge.getD · 0) heq.symm).trans hey)

/-- Every active tree edge is the parent edge of one of its ends. -/
lemma Valid.exists_parEdge_eq (hV : S.Valid G) {te : ℕ} (hte : S.isActiveTE te) :
    ∃ y : S.ActiveNode, y.1 ≠ S.root ∧ S.nParEdge.getD y.1 0 = te := by
  have hv := hV.te_valid te hte
  let a : S.ActiveNode := ⟨S.hNode.getD (2 * te) 0, lt_of_lt_of_le hv.1 hV.nodeNext_le, hv.2.1⟩
  let b : S.ActiveNode :=
    ⟨S.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le hv.2.2.1 hV.nodeNext_le, hv.2.2.2.1⟩
  have hab : S.activeTree.Adj b a := hV.pair_adj hte (Or.inl ⟨rfl, rfl⟩) (x := a) (y := b) rfl rfl
  rcases mem_treeBranch_or_symm hV.isTree hab hV.rootN with h | h
  · exact ⟨b, hV.parEdge_of_side hte (Or.inl ⟨rfl, rfl⟩) (x := a) (y := b) rfl rfl h⟩
  · exact ⟨a, hV.parEdge_of_side hte (Or.inr ⟨rfl, rfl⟩) (x := b) (y := a) rfl rfl h⟩

/-- The parent edge of a node other than the root, and its parent. -/
lemma Valid.parNode_spec (hV : S.Valid G) (y : S.ActiveNode) (hy : y.1 ≠ S.root) :
    ∃ p : S.ActiveNode, p.1 = S.parNode y.1 ∧ S.activeTree.Adj y p ∧
      hV.rootN ∈ treeBranch S.activeTree y p ∧ S.isActiveTE (S.nParEdge.getD y.1 0) ∧
      ((S.hNode.getD (2 * S.nParEdge.getD y.1 0) 0 = y.1 ∧
          S.hNode.getD (2 * S.nParEdge.getD y.1 0 + 1) 0 = p.1) ∨
        (S.hNode.getD (2 * S.nParEdge.getD y.1 0) 0 = p.1 ∧
          S.hNode.getD (2 * S.nParEdge.getD y.1 0 + 1) 0 = y.1)) := by
  obtain ⟨hte, p, hyp, hends, hroot⟩ := hV.par_nonroot y hy
  refine ⟨p, ?_, hyp, hroot, hte, hends⟩
  unfold parNode otherEnd
  rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · split_ifs
    exact h1.symm
  · have hne : p.1 ≠ y.1 := fun h => hyp.ne (Subtype.ext h).symm
    split_ifs with hc
    · exact absurd (h0.symm.trans hc) hne
    · exact h0.symm

/-- Different nodes have different parent edges. -/
lemma Valid.parEdge_inj (hV : S.Valid G) (y₁ y₂ : S.ActiveNode) (h₁ : y₁.1 ≠ S.root)
    (h₂ : y₂.1 ≠ S.root) (heq : S.nParEdge.getD y₁.1 0 = S.nParEdge.getD y₂.1 0) : y₁ = y₂ := by
  obtain ⟨p₁, -, -, hr₁, -, he₁⟩ := hV.parNode_spec y₁ h₁
  obtain ⟨p₂, -, -, hr₂, -, he₂⟩ := hV.parNode_spec y₂ h₂
  rw [heq] at he₁
  by_contra hne
  have hne' : y₁.1 ≠ y₂.1 := fun h => hne (Subtype.ext h)
  -- The two nodes are the two ends of the same edge, each the parent of the other.
  have hp : p₁ = y₂ ∧ p₂ = y₁ := by
    rcases he₁ with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases he₂ with ⟨c, d⟩ | ⟨c, d⟩
    · exact absurd (a.symm.trans c) hne'
    · exact ⟨Subtype.ext (b.symm.trans d), Subtype.ext (c.symm.trans a)⟩
    · exact ⟨Subtype.ext (a.symm.trans c), Subtype.ext (d.symm.trans b)⟩
    · exact absurd (b.symm.trans d) hne'
  rw [hp.1] at hr₁
  rw [hp.2] at hr₂
  rw [mem_treeBranch_iff] at hr₁ hr₂
  wr_omega

/-- The other end of a half-edge of `x` other than the parent edge of `x` is a child of `x`. -/
lemma Valid.child_of_half (hV : S.Valid G) (x : S.ActiveNode) {h : ℕ}
    (hh : h ∈ S.nodeHalfEdges x.1) (hpe : S.hEdge.getD h 0 ≠ S.nParEdge.getD x.1 0) :
    S.IsChild x.1 (S.hNode.getD (S.hOpp.getD h 0) 0) ∧
      S.nParEdge.getD (S.hNode.getD (S.hOpp.getD h 0) 0) 0 = S.hEdge.getD h 0 := by
  obtain ⟨-, -, hmem, -⟩ := hV.node_dll x.1 x.2.1 x.2.2
  obtain ⟨⟨hte, hhe⟩, hx⟩ := (hmem h).mp hh
  wr_set te := S.hEdge.getD h 0
  have hf := hV.half_facts hte
  have hh2 : (h = 2 * te ∧ S.hOpp.getD h 0 = 2 * te + 1) ∨
      (h = 2 * te + 1 ∧ S.hOpp.getD h 0 = 2 * te) := by
    rcases hhe with h0 | h1
    · exact Or.inl ⟨h0, by rw [h0]; exact hf.2.2.1⟩
    · exact Or.inr ⟨h1, by rw [h1]; exact hf.2.2.2⟩
  have hya := hV.end_active hte (hh2.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
  let y : S.ActiveNode := ⟨S.hNode.getD (S.hOpp.getD h 0) 0, hya.1, hya.2⟩
  have hxy : S.activeTree.Adj y x := hV.pair_adj hte hh2 (x := x) (y := y) hx rfl
  rcases mem_treeBranch_or_symm hV.isTree hxy hV.rootN with hr | hr
  · obtain ⟨hne, hpar⟩ := hV.parEdge_of_side hte hh2 (x := x) (y := y) hx rfl hr
    refine ⟨⟨y.2.1, y.2.2, hne, ?_⟩, hpar⟩
    unfold parNode otherEnd
    rw [hpar]
    have hxy' : x.1 ≠ y.1 := fun e => hxy.ne (Subtype.ext e.symm)
    rcases hh2 with ⟨h0, -⟩ | ⟨h0, h1⟩
    · have hx2 : S.hNode.getD (2 * te) 0 = x.1 := by rw [← h0, hx]
      split_ifs with hc
      · exact absurd (hx2.symm.trans hc) hxy'
      · exact hx2
    · split_ifs with hc
      · rw [← h0, hx]
      · exact absurd (by rw [h1]) hc
  · have hh2' : (S.hOpp.getD h 0 = 2 * te ∧ h = 2 * te + 1) ∨
        (S.hOpp.getD h 0 = 2 * te + 1 ∧ h = 2 * te) :=
      hh2.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)
    obtain ⟨-, hpar⟩ := hV.parEdge_of_side hte hh2' (x := y) (y := x) rfl hx hr
    exact absurd hpar.symm hpe

/-- Every child of `x` is the other end of a half-edge of `x` other than the parent edge
of `x`. -/
lemma Valid.half_of_child (hV : S.Valid G) (x : S.ActiveNode) {y : ℕ} (hy : S.IsChild x.1 y) :
    ∃ h ∈ S.nodeHalfEdges x.1, S.hEdge.getD h 0 ≠ S.nParEdge.getD x.1 0 ∧
      S.hNode.getD (S.hOpp.getD h 0) 0 = y := by
  obtain ⟨hyc, hya, hyr, hpar⟩ := hy
  wr_set yN : S.ActiveNode := ⟨y, hyc, hya⟩
  obtain ⟨p, hp, hadj, -, hte, hends⟩ := hV.parNode_spec yN hyr
  have hpx : p = x := Subtype.ext (hp.trans hpar)
  rw [hpx] at hadj hends
  wr_set te := S.nParEdge.getD y 0
  have hf := hV.half_facts hte
  have hne_par : te ≠ S.nParEdge.getD x.1 0 := by
    by_cases hxr : x.1 = S.root
    · rw [hxr, hV.par_root]; have := hte.1; wr_omega
    · intro heq
      exact hadj.ne (hV.parEdge_inj yN x hyr hxr heq)
  rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine ⟨2 * te + 1, hV.mem_half hte (Or.inr rfl) x.2.1 x.2.2 h1,
      by rw [hf.2.1]; exact hne_par, ?_⟩
    rw [hf.2.2.2, h0]
  · refine ⟨2 * te, hV.mem_half hte (Or.inl rfl) x.2.1 x.2.2 h0,
      by rw [hf.1]; exact hne_par, ?_⟩
    rw [hf.2.2.1, h1]

/-- **A list that contains the root and the children of its members contains every active
node**, by induction on the distance from the root. -/
lemma Valid.mem_of_closed (hV : S.Valid G) {q : List ℕ} (hr : S.root ∈ q)
    (hcl : ∀ x ∈ q, ∀ y, S.IsChild x y → y ∈ q) (y : S.ActiveNode) : y.1 ∈ q := by
  suffices h : ∀ n, ∀ y : S.ActiveNode, S.activeTree.dist hV.rootN y = n → y.1 ∈ q from
    h _ y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y hd
    by_cases hy : y.1 = S.root
    · rw [hy]; exact hr
    obtain ⟨p, hp, -, hroot, -, -⟩ := hV.parNode_spec y hy
    have hlt : S.activeTree.dist hV.rootN p < n := by rw [← hd]; exact hroot
    have hpq := ih _ hlt p rfl
    exact hcl _ hpq _ ⟨y.2.1, y.2.2, hy, hp.symm⟩

end SBDState

end MinorDecomp

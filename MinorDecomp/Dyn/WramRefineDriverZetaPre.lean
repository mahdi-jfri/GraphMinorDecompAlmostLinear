module

public import MinorDecomp.Dyn.WramRefineDriverDfsBridge
public import MinorDecomp.Dyn.WramRefineDriverCfg
public import MinorDecomp.Dyn.WramRefineDriverPrep
import MinorDecomp.Wram.FastArithHook

/-!
# The context of the closure stage of `refRefine`

The closure stage of `refRefine` (`refZetaStage`) reads the arrays of the dynamic structure as a
read-only context `ZetaTDCtx`, and asks that it be valid (`ZetaTDCtx.Valid`). This file builds
the context from the input facts of `refRefine` (`RefDynValid`) and proves it valid.

The context also holds two bounds `maxS` and `maxD` on the values of the dynamic program, so
that the program can add values without overflow. A value `(s, d)` of the program is the size and
the depth sum of a choice of closure pieces below a node. The pieces lie in the components of
distinct appendices, which are disjoint, so `s ≤ n` and `d ≤ n * m`, where `m` is the number of
nodes (`refZetaDPIso_val_le`). The program keeps `d` in two digits of base `cap + 1`. Since
`m ≤ cap`, the high digit of a sum of two values is at most `2 * n`, and the low digit is at most
`cap`. The value of a single appendix piece is at most `c * m`, since a piece has at most `c`
vertices. So every word of the program stays linear in `n` and `cap`.

* `refBagFinGraph_eq`: the edge annotation of a bag is already in canonical form.
* `refClosureRun_rep_facts`: the vertex set and the depth sum of a state of the closure automaton.
* `refZetaDPIso_val_le`: the bounds on the values of the dynamic program.
* `refZetaCtx` and `refZetaCtx_valid`: the context and its validity.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD
open scoped Classical

section RefZetaPre

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges of a bag join two distinct vertices of the bag. An edge `uv` of the annotation of
`t` has `t` as its top edge node, whose bag holds `u` and `v` (`topEdgeNode_spec`). -/
lemma refAnnotated_edges_canonical {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD V}
    (hAT : AT.IsAnnotatedTD G VG) (t : V) :
    ∀ e ∈ AT.edges t, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ AT.bag t := by
  intro e he
  obtain ⟨hD, hE⟩ := hAT
  obtain ⟨u, -, v, -, hu, hv, hadj, rfl, rfl⟩ := (hE t e).mp he
  obtain ⟨⟨hub, hvb⟩, -⟩ := AT.toRootedTD.topEdgeNode_spec hD hu hv hadj
  refine ⟨by simpa using hadj.ne, fun w hw => ?_⟩
  rcases Sym2.mem_iff.mp hw with rfl | rfl
  · exact hub
  · exact hvb

/-- The bag graph of a node is the bag with its edge annotation, unchanged. -/
lemma refBagFinGraph_eq {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD V}
    (hAT : AT.IsAnnotatedTD G VG) (t : V) :
    bagFinGraph (AT.bag t) (AT.edges t) = ⟨AT.bag t, AT.edges t⟩ := by
  have h := bagFinGraph_edges_eq (refAnnotated_edges_canonical hAT t)
  change (⟨AT.bag t, (bagFinGraph (AT.bag t) (AT.edges t)).edges⟩ : FinGraph) = _
  rw [h]

omit [DecidableEq V] in
/-- The depth of a vertex is less than the number of nodes. -/
lemma refDepthFun_le {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) (u : ℕ) : D.depthFun hD u ≤ Fintype.card V := by
  unfold RootedTD.depthFun
  split_ifs
  · exact (depth_lt_card _ _).le
  · exact Nat.zero_le _

/-- A state `p` of the closure automaton at `a` (a member of `reps` by Lemma A.4) is the pair
`(d_T(Y), torso{Y ∪ adh(a)})` for a set `Y` of at most `c` vertices in the component of `a`. Its
depth sum, shifted by the depth of `a`, is the sum of the depths of the vertices of `Y`, so at
most `|Y| * m`. -/
lemma refClosureRun_rep_facts {c : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD V}
    (hAT : AT.IsAnnotatedTD G VG) (a : V) {p : ℕ × FinGraph}
    (hp : p ∈ reps c ((BoundariedTD.ofAnnotatedTD AT).inducedBG
      (ofAnnotatedTD_isBoundariedTD hAT) a) ((BoundariedTD.ofAnnotatedTD AT).inducedSubTD a)
      ((BoundariedTD.ofAnnotatedTD AT).inducedSubTD_isBoundariedTD
        (ofAnnotatedTD_isBoundariedTD hAT) a)) :
    ∃ Y ⊆ AT.component a, Y.card ≤ c ∧ p.2.verts = Y ∪ AT.adhesion a ∧
      p.1 + AT.tree.depth a * Y.card ≤ Y.card * Fintype.card V := by
  rcases p with ⟨p, H⟩
  obtain ⟨Y, hY, rfl, rfl⟩ := mem_reps_iff.mp hp
  have hYc : Y ⊆ AT.component a := by
    have := hY.1
    rwa [ofAnnotatedTD_inducedBG_sdiff_bnd hAT a] at this
  refine ⟨Y, hYc, hY.2.1, ?_, ?_⟩
  · change Y ∪ (BoundariedTD.ofAnnotatedTD AT).bAdhesion a = Y ∪ AT.adhesion a
    rw [ofAnnotatedTD_bAdhesion]
  · dsimp only
    unfold bDepthSum
    calc ∑ u ∈ Y, bDepthFun ((BoundariedTD.ofAnnotatedTD AT).inducedSubTD a)
            ((BoundariedTD.ofAnnotatedTD AT).inducedSubTD_isBoundariedTD
              (ofAnnotatedTD_isBoundariedTD hAT) a) u + AT.tree.depth a * Y.card
          = ∑ u ∈ Y, AT.toRootedTD.depthFun hAT.1 u := by
            rw [Finset.sum_congr rfl fun u hu => depthFun_eq_depth_add_bDepthFun hAT a (hYc hu),
              Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
            ring
      _ ≤ ∑ _u ∈ Y, Fintype.card V := Finset.sum_le_sum fun u _ => refDepthFun_le hAT.1 u
      _ = Y.card * Fintype.card V := by rw [Finset.sum_const, smul_eq_mul]

/-- The components of the appendices of a prefix hold at most `n` vertices in all, since they are
disjoint (`disjoint_component_appendices`) and lie in `range n`. -/
lemma refSum_card_component_le {G : SimpleGraph ℕ} {n : ℕ} {AT : AnnotatedTD V}
    (hAT : AT.IsAnnotatedTD G (Finset.range n)) {Tpref : Finset V}
    (hpref : AT.tree.IsPrefix Tpref) {S : Finset V} (hS : S ⊆ AT.tree.appendices Tpref) :
    ∑ a ∈ S, (AT.component a).card ≤ n := by
  rw [← Finset.card_biUnion fun a ha b hb hab =>
    disjoint_component_appendices hAT.1 hpref (hS ha) (hS hb) hab]
  calc _ ≤ (Finset.range n).card :=
        Finset.card_le_card (Finset.biUnion_subset.mpr fun a _ => component_subset_vg hAT.1 a)
    _ = n := Finset.card_range n

/-- **The values of the closure DP are small.** A finite value `(s, d)` of `zetaDPIso` at a node
of `W ∪ App(W)` has `s ≤ n` and `d ≤ n * m`. By `zetaDP_correct` the value is the size and the
depth sum of a choice of states at the appendices below the node, and each state at `a` adds at
most `|cmp(a)|` to the size and `|cmp(a)| * m` to the depth sum (`refClosureRun_rep_facts`). -/
lemma refZetaDPIso_val_le {c k ℓ n : ℕ} {G : SimpleGraph ℕ} {AT : AnnotatedTD V}
    (hAT : AT.IsAnnotatedTD G (Finset.range n)) (hbin : AT.tree.IsBinary)
    {Tpref : Finset V} (hpref : AT.tree.IsPrefix Tpref) {x : V}
    (hx : x ∈ dpNodes AT.tree Tpref) {q : BKState (2 * k + 1) (c + ℓ)}
    {W' : Finset (Sym2 ℕ)} {s d : ℕ}
    (h : zetaDPIso c k ℓ AT hbin Tpref (refClosureRun c ℓ AT hAT hbin) x q W' = dpVal s d) :
    s ≤ n ∧ d ≤ n * Fintype.card V := by
  unfold zetaDPIso at h
  wr_set S := Finset.univ.filter fun q' => BKCharIso q q'
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.inf_empty] at h
    exact WithTop.top_ne_coe h
  obtain ⟨q', -, hq'⟩ := Finset.exists_mem_eq_inf S hSne
    (fun q' => zetaDP c k ℓ AT hbin Tpref (refClosureRun c ℓ AT hAT hbin) x q' W')
  rw [hq'] at h
  have hrep : ∀ a ∈ AT.tree.appendices Tpref, refClosureRun c ℓ AT hAT hbin a =
      reps c ((BoundariedTD.ofAnnotatedTD AT).inducedBG (ofAnnotatedTD_isBoundariedTD hAT) a)
        ((BoundariedTD.ofAnnotatedTD AT).inducedSubTD a)
        ((BoundariedTD.ofAnnotatedTD AT).inducedSubTD_isBoundariedTD
          (ofAnnotatedTD_isBoundariedTD hAT) a) := fun a _ =>
    lemma_A_4 c ℓ _ (ofAnnotatedTD_isBoundariedTD hAT) hbin a
  obtain ⟨lam, hlam, -, -, hs, hd⟩ :=
    ((zetaDP_correct hAT hbin hpref hrep x hx q' W').2 s d h)
  have hS : appSub AT.tree Tpref x ⊆ AT.tree.appendices Tpref := Finset.inter_subset_left
  have hsum := refSum_card_component_le hAT hpref hS
  -- each state adds at most `|cmp(a)|` to the size and `|cmp(a)| * m` to the depth sum
  have hper : ∀ a ∈ appSub AT.tree Tpref x,
      lambdaSizeAt AT lam a ≤ (AT.component a).card ∧
      (lam a).1 + AT.tree.depth a * lambdaSizeAt AT lam a ≤
        (AT.component a).card * Fintype.card V := by
    intro a ha
    obtain ⟨Y, hYc, -, hverts, hdep⟩ := refClosureRun_rep_facts hAT a (hlam a ha)
    have hsz : lambdaSizeAt AT lam a ≤ Y.card := by
      unfold lambdaSizeAt
      rw [hverts]
      exact Finset.card_le_card fun u hu => by
        obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.mp hu
        rcases Finset.mem_union.mp hu1 with h1 | h1
        · exact h1
        · exact absurd h1 hu2
    have hYle : Y.card ≤ (AT.component a).card := Finset.card_le_card hYc
    refine ⟨hsz.trans hYle, ?_⟩
    calc (lam a).1 + AT.tree.depth a * lambdaSizeAt AT lam a
        ≤ (lam a).1 + AT.tree.depth a * Y.card := by gcongr
      _ ≤ Y.card * Fintype.card V := hdep
      _ ≤ (AT.component a).card * Fintype.card V := Nat.mul_le_mul_right _ hYle
  constructor
  · rw [← hs]
    unfold lambdaSize
    exact (Finset.sum_le_sum fun a ha => (hper a ha).1).trans hsum
  · rw [← hd]
    unfold lambdaDepthSub
    calc _ ≤ ∑ a ∈ appSub AT.tree Tpref x, (AT.component a).card * Fintype.card V :=
          Finset.sum_le_sum fun a ha => (hper a ha).2
      _ = (∑ a ∈ appSub AT.tree Tpref x, (AT.component a).card) * Fintype.card V :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ n * Fintype.card V := Nat.mul_le_mul_right _ hsum

omit [Fintype V] in
/-- The children of a node in the format of `FlatTD.Represents` give them in the format of
`ZetaTDCtx.Valid`: each child set `∅`, `{y}` or `{y, z}` matches the two child slots. -/
lemma refChildren_zetaFormat {cap : ℕ} {nid : V → ℕ} (hinj : Function.Injective nid)
    {ch : Finset V} {l r : ℕ}
    (h00 : l = cap → r = cap → ch = ∅)
    (h10 : l < cap → r = cap → ∃ y : V, nid y = l ∧ ch = {y})
    (h01 : l = cap → r < cap → ∃ z : V, nid z = r ∧ ch = {z})
    (h11 : l < cap → r < cap → ∃ y z : V, y ≠ z ∧ nid y = l ∧ nid z = r ∧ ch = {y, z})
    (hl : l ≤ cap) (hr : r ≤ cap) :
    l ≤ cap ∧ r ≤ cap ∧ (l < cap → r < cap → l ≠ r) ∧ (ch = ∅ → l = cap ∧ r = cap) ∧
    (∀ y : V, ch = {y} → (l = nid y ∧ r = cap) ∨ (l = cap ∧ r = nid y)) ∧
    (∀ y z : V, y ≠ z → ch = {y, z} → (l = nid y ∧ r = nid z) ∨ (l = nid z ∧ r = nid y)) := by
  refine ⟨hl, hr, fun hl' hr' => ?_, ?_⟩
  · obtain ⟨y, z, hyz, hy, hz, -⟩ := h11 hl' hr'
    rw [← hy, ← hz]
    exact fun he => hyz (hinj he)
  rcases Nat.lt_or_ge l cap with hl' | hl' <;> rcases Nat.lt_or_ge r cap with hr' | hr'
  · obtain ⟨y0, z0, hyz0, hy0, hz0, hch⟩ := h11 hl' hr'
    subst hch
    refine ⟨fun h => by simp at h, fun y h => ?_, fun y z _ h => ?_⟩
    · have h1 : y0 ∈ ({y} : Finset V) := h ▸ by simp
      have h2 : z0 ∈ ({y} : Finset V) := h ▸ by simp
      simp only [Finset.mem_singleton] at h1 h2
      exact absurd (h1.trans h2.symm) hyz0
    · have h1 : y0 ∈ ({y, z} : Finset V) := h ▸ by simp
      have h2 : z0 ∈ ({y, z} : Finset V) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl
      · rcases h2 with rfl | rfl
        · exact absurd rfl hyz0
        · exact Or.inl ⟨hy0.symm, hz0.symm⟩
      · rcases h2 with rfl | rfl
        · exact Or.inr ⟨hy0.symm, hz0.symm⟩
        · exact absurd rfl hyz0
  · have hr2 : r = cap := le_antisymm hr hr'
    obtain ⟨y0, hy0, hch⟩ := h10 hl' hr2
    subst hch
    refine ⟨fun h => by simp at h, fun y h => ?_, fun y z hyz h => ?_⟩
    · rw [Finset.singleton_inj] at h
      exact Or.inl ⟨h ▸ hy0.symm, hr2⟩
    · have h1 : y ∈ ({y0} : Finset V) := h ▸ by simp
      have h2 : z ∈ ({y0} : Finset V) := h ▸ by simp
      simp only [Finset.mem_singleton] at h1 h2
      exact absurd (h1.trans h2.symm) hyz
  · have hl2 : l = cap := le_antisymm hl hl'
    obtain ⟨z0, hz0, hch⟩ := h01 hl2 hr'
    subst hch
    refine ⟨fun h => by simp at h, fun y h => ?_, fun y z hyz h => ?_⟩
    · rw [Finset.singleton_inj] at h
      exact Or.inr ⟨hl2, h ▸ hz0.symm⟩
    · have h1 : y ∈ ({z0} : Finset V) := h ▸ by simp
      have h2 : z ∈ ({z0} : Finset V) := h ▸ by simp
      simp only [Finset.mem_singleton] at h1 h2
      exact absurd (h1.trans h2.symm) hyz
  · have hl2 : l = cap := le_antisymm hl hl'
    have hr2 : r = cap := le_antisymm hr hr'
    have hch := h00 hl2 hr2
    subst hch
    refine ⟨fun _ => ⟨hl2, hr2⟩, fun y h => ?_, fun y z _ h => ?_⟩
    · exact absurd h.symm (Finset.singleton_ne_empty y)
    · exact absurd h.symm (Finset.insert_ne_empty y {z})

end RefZetaPre

section RefZetaCtxSec

/-- The configuration of the closure DP of `refRefine` at `k`, for the dynamic structure `h`, with
the appendix marks at `pIsApp`. -/
def refZetaCfgIn (k : ℕ) (h : DynHdr) (pIsApp : ℕ) : RefZetaCfgIn :=
  ⟨k, leanSmallClosureC k, dynEllAut k, h.cap, dynScl k, h.pPar, h.pLeft, h.pRight, h.pBagLen,
    h.pBag, h.pEdges, h.pDep, h.pClState, pIsApp⟩

/-- The read-only context of the closure stage of `refRefine`: the decomposition `D` with its
arrays in the dynamic structure, the prefix `W`, the run of the closure automaton as the repair
map, the appendix marks `isApp`, and the bounds `n` and `n * m` on the values of the DP. -/
noncomputable def refZetaCtx {M k numColors m : ℕ} {φ : MSO2Formula numColors} {h : DynHdr}
    {a : DynTDArrays} {s : ColoredGraph numColors} {D : AnnotatedTD (Fin m)}
    {nid : Fin m → ℕ} {W : Finset (Fin m)} (hv : RefDynValid M k φ h a s D nid W)
    (hpref : D.tree.IsPrefix W) (hne : W.Nonempty) (pIsApp : ℕ) (isApp : List ℕ) :
    ZetaTDCtx (Fin m) where
  c := leanSmallClosureC k
  k := k
  ell := dynEllAut k
  G := s.adj
  VG := Finset.range s.n
  AT := D
  hAT := hv.isAnn
  hbin := hv.isBin
  hW := hv.width_all
  Tpref := W
  hpref := hpref
  hne := hne
  repMap := refClosureRun (leanSmallClosureC k) (dynEllAut k) D hv.isAnn hv.isBin
  nid := nid
  cfg := (refZetaCfgIn k h pIsApp).cfg
  parList := a.par
  leftList := a.left
  rightList := a.right
  blList := a.bagLen
  bagFlat := a.bag
  edgesFlat := a.edges
  depList := a.dep
  clStateFlat := a.clState
  isAppList := isApp
  maxS := s.n
  maxD := s.n * m

/-- **The context of the closure stage is valid.** The arrays come from the exact representation
of `D` (`RefDynValid.clRep`), the bounds on the values of the DP from `refZetaDPIso_val_le`, and
the appendix marks and the depths on `W ∪ App(W)` are given. -/
theorem refZetaCtx_valid {ws M k numColors m : ℕ} {φ : MSO2Formula numColors} {h : DynHdr}
    {a : DynTDArrays} {s : ColoredGraph numColors} {D : AnnotatedTD (Fin m)}
    {nid : Fin m → ℕ} {W : Finset (Fin m)} (hv : RefDynValid M k φ h a s D nid W)
    (hpref : D.tree.IsPrefix W) (hne : W.Nonempty) {pIsApp : ℕ} {isApp : List ℕ}
    (hiL : isApp.length = h.cap)
    (hisApp : ∀ v ∈ dpNodes D.tree W,
      isApp.getD (nid v) 0 = if v ∈ D.tree.appendices W then 1 else 0)
    (hdep : ∀ v ∈ dpNodes D.tree W, a.dep.getD (nid v) 0 = D.tree.depth v)
    (hws1 : leanSmallClosureC k * m + 2 * s.n < 2 ^ ws)
    (hws2 : let cfg := (refZetaCfgIn k h pIsApp).cfg
      cfg.cap * (cfg.tabCap * cfg.Z) + cfg.cap * cfg.clRowW +
        cfg.cap * ((dynEllAut k + 1) * (dynEllAut k + 1)) + zetaCfgScrWords cfg +
        (leanSmallClosureC k + dynEllAut k + 1) * (leanSmallClosureC k + dynEllAut k + 1) + 512 <
        2 ^ ws) :
    (refZetaCtx hv hpref hne pIsApp isApp).Valid ws := by
  have hR := hv.clRep
  have hWS := hR.wellSized
  unfold FlatTD.WellSized at hWS
  obtain ⟨-, hpl, hll, hrl, hbll, hbag, hedg, -, -, -, -, hstl⟩ := hWS
  -- The nodes have distinct ids below `cap`, so `m ≤ cap`, and the high digit of a depth sum
  -- `d ≤ 2 * (n * m)` is at most `2 * n`.
  have hm_cap : m ≤ h.cap := by
    have := Fintype.card_le_of_injective (fun v : Fin m => (⟨nid v, hR.nid_lt v⟩ : Fin h.cap))
      (fun a b hab => hR.nid_inj (congrArg Fin.val hab))
    simpa using this
  have hhi : 2 * (s.n * m) / (h.cap + 1) ≤ 2 * s.n := by
    refine Nat.div_le_of_le_mul ?_
    rw [show 2 * (s.n * m) = 2 * s.n * m by ring, Nat.mul_comm (h.cap + 1)]
    exact Nat.mul_le_mul_left _ (by wr_omega)
  unfold ZetaTDCtx.Valid
  refine ⟨RefZetaCfgIn.cfg_dimsValid rfl, rfl, rfl, rfl, rfl, hR.nid_inj, hR.nid_lt, hpl, hll,
    hrl, hbll, hbag, hedg, hv.dep_len, hstl, hiL, hR.parent_eq, fun v => ?_, fun v => ?_,
    hdep, fun x hx => ?_, hisApp, fun v hv' q W' sv dv hval => ?_, by
      change 2 * s.n < 2 ^ ws; wr_omega, by
      change 2 * (s.n * m) / (h.cap + 1) < 2 ^ ws; wr_omega, hws2⟩
  · obtain ⟨h00, h10, h01, h11, hlle, hrle⟩ := hR.children_eq v
    exact refChildren_zetaFormat hR.nid_inj h00 h10 h01 h11 hlle hrle
  · refine ⟨hR.bagLen_eq v, hR.bag_eq v, ?_, ?_⟩
    · have he := hR.edgeMat_eq v
      rw [refBagFinGraph_eq hv.isAnn v] at he
      exact he
    · exact fun e he => refAnnotated_edges_canonical hv.isAnn v e he
  · refine ⟨hR.state_eq x, fun p hp => ?_⟩
    have hA4 := lemma_A_4 (leanSmallClosureC k) (dynEllAut k) (BoundariedTD.ofAnnotatedTD D)
      (ofAnnotatedTD_isBoundariedTD hv.isAnn) hv.isBin x
    change p ∈ refClosureRun (leanSmallClosureC k) (dynEllAut k) D hv.isAnn hv.isBin x at hp
    simp only [refClosureRun] at hp
    rw [hA4] at hp
    obtain ⟨Y, hYc, hYle, hverts, hdep⟩ := refClosureRun_rep_facts hv.isAnn x hp
    have hcard : p.2.verts.card - (D.adhesion x).card ≤ Y.card := by
      rw [hverts]
      have := Finset.card_union_le Y (D.adhesion x)
      wr_omega
    have h1 : p.1 + D.tree.depth x * (p.2.verts.card - (D.adhesion x).card) ≤
        leanSmallClosureC k * m :=
      calc _ ≤ p.1 + D.tree.depth x * Y.card := by gcongr
        _ ≤ Y.card * Fintype.card (Fin m) := hdep
        _ ≤ leanSmallClosureC k * m := by
          rw [Fintype.card_fin]; exact Nat.mul_le_mul_right _ hYle
    change p.1 + D.tree.depth x * (p.2.verts.card - (D.adhesion x).card) < 2 ^ ws
    wr_omega
  · have := refZetaDPIso_val_le hv.isAnn hv.isBin hpref hv' hval
    rw [Fintype.card_fin] at this
    exact this

end RefZetaCtxSec


/-! ## The order of the closure DP -/

section RefOrderSec

/-- The input of the prep stage of `refRefine` for the prefix `Wl`: the node ids of `Wl`, the
child arrays of the dynamic structure, and the old marks `isApp0`. -/
def refPrepIn (h : DynHdr) (a : DynTDArrays) {m : ℕ} (nid : Fin m → ℕ) (Wl : List (Fin m))
    (isApp0 : List ℕ) : RefPrepIn :=
  ⟨h.cap, Wl.map nid, a.left, a.right, isApp0⟩

variable {M k numColors m : ℕ} {φ : MSO2Formula numColors} {h : DynHdr} {a : DynTDArrays}
  {s : ColoredGraph numColors} {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ} {W : Finset (Fin m)}

/-- The child slots of a node `w` in the format of `ZetaTDCtx.Valid`. -/
lemma refChildSlots (hv : RefDynValid M k φ h a s D nid W) (w : Fin m) :
    let l := a.left.getD (nid w) h.cap
    let r := a.right.getD (nid w) h.cap
    l ≤ h.cap ∧ r ≤ h.cap ∧ (l < h.cap → r < h.cap → l ≠ r) ∧
    (D.tree.children w = ∅ → l = h.cap ∧ r = h.cap) ∧
    (∀ y, D.tree.children w = {y} → (l = nid y ∧ r = h.cap) ∨ (l = h.cap ∧ r = nid y)) ∧
    (∀ y z, y ≠ z → D.tree.children w = {y, z} →
      (l = nid y ∧ r = nid z) ∨ (l = nid z ∧ r = nid y)) := by
  obtain ⟨h00, h10, h01, h11, hlle, hrle⟩ := hv.clRep.children_eq w
  exact refChildren_zetaFormat hv.clRep.nid_inj h00 h10 h01 h11 hlle hrle

/-- A child slot of `w` below `cap` holds a child of `w`. -/
lemma refChild_of_slot (hv : RefDynValid M k φ h a s D nid W) (w : Fin m) {x : ℕ}
    (hx : a.left.getD (nid w) h.cap = x ∨ a.right.getD (nid w) h.cap = x) (hxc : x < h.cap) :
    ∃ y ∈ D.tree.children w, nid y = x := by
  obtain ⟨-, -, -, h0, h1, h2⟩ := refChildSlots hv w
  rcases D.tree.binary_children_cases hv.isBin w with hc | ⟨y, hc⟩ | ⟨y, z, hyz, hc⟩
  · obtain ⟨hl, hr⟩ := h0 hc
    rcases hx with rfl | rfl <;> wr_omega
  · rcases h1 y hc with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rcases hx with rfl | rfl
    · exact ⟨y, by simp [hc], hl.symm⟩
    · wr_omega
    · wr_omega
    · exact ⟨y, by simp [hc], hr.symm⟩
  · rcases h2 y z hyz hc with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rcases hx with rfl | rfl
    · exact ⟨y, by simp [hc], hl.symm⟩
    · exact ⟨z, by simp [hc], hr.symm⟩
    · exact ⟨z, by simp [hc], hl.symm⟩
    · exact ⟨y, by simp [hc], hr.symm⟩

/-- A child of `w` is in one of the child slots of `w`. -/
lemma refSlot_of_child (hv : RefDynValid M k φ h a s D nid W) {w y : Fin m}
    (hy : y ∈ D.tree.children w) :
    a.left.getD (nid w) h.cap = nid y ∨ a.right.getD (nid w) h.cap = nid y := by
  obtain ⟨-, -, -, h0, h1, h2⟩ := refChildSlots hv w
  rcases D.tree.binary_children_cases hv.isBin w with hc | ⟨y', hc⟩ | ⟨y', z', hyz, hc⟩
  · rw [hc] at hy; simp at hy
  · rw [hc, Finset.mem_singleton] at hy
    subst hy
    rcases h1 y hc with ⟨hl, -⟩ | ⟨-, hr⟩
    · exact Or.inl hl
    · exact Or.inr hr
  · rw [hc, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases h2 y' z' hyz hc with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rcases hy with rfl | rfl
    · exact Or.inl hl
    · exact Or.inr hr
    · exact Or.inr hr
    · exact Or.inl hl

/-- A list of node ids, each the id of a node with property `P`, is the list of ids of a list of
such nodes. -/
lemma refLift_list {P : Fin m → Prop} :
    ∀ L : List ℕ, (∀ x ∈ L, ∃ y, P y ∧ nid y = x) →
      ∃ A : List (Fin m), A.map nid = L ∧ ∀ y ∈ A, P y
  | [], _ => ⟨[], rfl, by simp⟩
  | x :: L, hL => by
    obtain ⟨y, hy, rfl⟩ := hL x (by simp)
    obtain ⟨A, hA, hAP⟩ := refLift_list L fun z hz => hL z (by simp [hz])
    refine ⟨y :: A, by simp [hA], fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hy
    · exact hAP z hz

/-- **The appendices that the prep stage lists.** They are the ids of a list `A` of the
appendices of `Wl`, each listed once. -/
theorem refPrepApps_lift (hv : RefDynValid M k φ h a s D nid W) {Wl : List (Fin m)}
    (hWnd : Wl.Nodup) (isApp0 : List ℕ) :
    ∃ A : List (Fin m), A.Nodup ∧ (∀ y, y ∈ A ↔ y ∈ D.tree.appendices Wl.toFinset) ∧
      A.map nid = refPrepApps (refPrepIn h a nid Wl isApp0) := by
  have hinj := hv.clRep.nid_inj
  have hmem : ∀ x ∈ refPrepApps (refPrepIn h a nid Wl isApp0),
      ∃ y, y ∈ D.tree.appendices Wl.toFinset ∧ nid y = x := by
    intro x hx
    obtain ⟨⟨t, htW, hlr⟩, hxc, hxW⟩ := mem_refPrepApps_iff.mp hx
    simp only [refPrepIn, List.mem_map] at htW hxW hlr hxc
    obtain ⟨w, hw, rfl⟩ := htW
    obtain ⟨y, hy, rfl⟩ := refChild_of_slot hv w hlr hxc
    refine ⟨y, (D.tree.mem_appendices_iff).mpr ⟨fun hyW => hxW ⟨y, ?_, rfl⟩, w,
      List.mem_toFinset.mpr hw, (D.tree.mem_children_iff).mp hy⟩, rfl⟩
    exact List.mem_toFinset.mp hyW
  obtain ⟨A, hA, hAP⟩ := refLift_list _ hmem
  have hLnd : (refPrepApps (refPrepIn h a nid Wl isApp0)).Nodup := by
    refine refPrepApps_nodup (parList := a.par) (hWnd.map hinj) (fun t ht c hc hlr => ?_)
      (fun t ht hl => ?_)
    · simp only [refPrepIn, List.mem_map] at ht hlr hc
      obtain ⟨w, -, rfl⟩ := ht
      obtain ⟨y, hy, rfl⟩ := refChild_of_slot hv w hlr hc
      have hp := hv.clRep.parent_eq y
      rw [(D.tree.mem_children_iff).mp hy] at hp
      exact hp
    · simp only [refPrepIn, List.mem_map] at ht hl ⊢
      obtain ⟨w, -, rfl⟩ := ht
      obtain ⟨-, hrle, hne, -⟩ := refChildSlots hv w
      rcases Nat.lt_or_ge (a.right.getD (nid w) h.cap) h.cap with hr | hr
      · exact hne hl hr
      · wr_omega
  refine ⟨A, List.Nodup.of_map nid (hA ▸ hLnd), fun y => ⟨hAP y, fun hy => ?_⟩, hA⟩
  obtain ⟨hyW, w, hwW, hpw⟩ := (D.tree.mem_appendices_iff).mp hy
  have hyL : nid y ∈ refPrepApps (refPrepIn h a nid Wl isApp0) := by
    refine mem_refPrepApps_iff.mpr ⟨⟨nid w, ?_, ?_⟩, hv.clRep.nid_lt y, ?_⟩
    · exact List.mem_map.mpr ⟨w, List.mem_toFinset.mp hwW, rfl⟩
    · exact refSlot_of_child hv ((D.tree.mem_children_iff).mpr hpw)
    · simp only [refPrepIn, List.mem_map, not_exists, not_and]
      intro z hz hzy
      exact hyW (List.mem_toFinset.mpr (hinj hzy ▸ hz))
  rw [← hA, List.mem_map] at hyL
  obtain ⟨y', hy', hyy⟩ := hyL
  exact hinj hyy ▸ hy'

/-- **The order of the closure DP.** The appendices `A` followed by the prefix `Wl`, listed
bottom-up, is a bottom-up order of `W ∪ App(W)`: a child of a node of `Wl` is an appendix, so in
`A`, or it comes earlier in `Wl`. -/
theorem refOrder_bottomUp {Wl A : List (Fin m)} (hW : RefPrefixOk D Wl) (hA : A.Nodup)
    (hAmem : ∀ y, y ∈ A ↔ y ∈ D.tree.appendices Wl.toFinset) :
    IsBottomUpDPOrder D Wl.toFinset (A ++ Wl) := by
  have hAW : ∀ y ∈ A, y ∉ Wl := fun y hy hyW =>
    ((D.tree.mem_appendices_iff).mp ((hAmem y).mp hy)).1 (List.mem_toFinset.mpr hyW)
  refine ⟨List.nodup_append.mpr ⟨hA, hW.nodup, fun y hy z hz hyz => hAW y hy (hyz ▸ hz)⟩,
    fun v => ?_, fun i hi hnot ch hch => ?_⟩
  · simp only [List.mem_append, dpNodes, Finset.mem_union, List.mem_toFinset, hAmem]
    tauto
  · have hiA : A.length ≤ i := by
      by_contra hlt'
      have hlt : i < A.length := Nat.lt_of_not_le hlt'
      rw [List.getElem_append_left hlt] at hnot
      exact hnot ((hAmem _).mp (List.getElem_mem hlt))
    have hj : i - A.length < Wl.length := by rw [List.length_append] at hi; wr_omega
    rw [List.getElem_append_right hiA] at hnot hch
    by_cases hchW : ch ∈ Wl
    · obtain ⟨j, hjl, rfl⟩ := List.getElem_of_mem hchW
      have hjlt := hW.bottomUp j (i - A.length) hjl hj ((D.tree.mem_children_iff).mp hch)
      have hidx : A.length + j < i := by wr_omega
      have hget : (A ++ Wl)[A.length + j]'(by rw [List.length_append]; wr_omega) = Wl[j] := by
        rw [List.getElem_append_right (by wr_omega)]
        simp
      rw [← hget]
      exact List.mem_iff_getElem.mpr ⟨A.length + j, by rw [List.length_take]; wr_omega,
        by rw [List.getElem_take]⟩
    · have hchA : ch ∈ A := (hAmem ch).mpr ((D.tree.mem_appendices_iff).mpr
        ⟨fun h' => hchW (List.mem_toFinset.mp h'), _, List.mem_toFinset.mpr (List.getElem_mem hj),
          (D.tree.mem_children_iff).mp hch⟩)
      have htake : A ⊆ (A ++ Wl).take i := by
        intro y hy
        rw [List.take_append, List.take_of_length_le hiA]
        exact List.mem_append_left _ hy
      exact htake hchA

/-- **The appendix marks after the prep stage.** On `W ∪ App(W)` the mark is `1` exactly at the
appendices. -/
theorem refPrepIsApp_dp (hv : RefDynValid M k φ h a s D nid W) {Wl A : List (Fin m)}
    {isApp0 : List ℕ} (hiL : isApp0.length = h.cap)
    (hAmem : ∀ y, y ∈ A ↔ y ∈ D.tree.appendices Wl.toFinset)
    (hAmap : A.map nid = refPrepApps (refPrepIn h a nid Wl isApp0)) :
    ∀ v ∈ dpNodes D.tree Wl.toFinset,
      (refPrepIsApp (refPrepIn h a nid Wl isApp0)).getD (nid v) 0 =
        if v ∈ D.tree.appendices Wl.toFinset then 1 else 0 := by
  have hinj := hv.clRep.nid_inj
  intro v hv'
  rw [refPrepIsApp_getD hiL (hv.clRep.nid_lt v)]
  simp only [refPrepIn, List.mem_map]
  by_cases hvW : v ∈ Wl
  · have hna : v ∉ D.tree.appendices Wl.toFinset := fun h' =>
      ((D.tree.mem_appendices_iff).mp h').1 (List.mem_toFinset.mpr hvW)
    have hc : ∃ z, z ∈ Wl ∧ nid z = nid v := ⟨v, hvW, rfl⟩
    simp only [hc, hna, ↓reduceIte]
  · have hnW : ¬ ∃ z, z ∈ Wl ∧ nid z = nid v := fun ⟨z, hz, hzv⟩ => hvW (hinj hzv ▸ hz)
    have hva : v ∈ D.tree.appendices Wl.toFinset := by
      rcases Finset.mem_union.mp hv' with h' | h'
      · exact absurd (List.mem_toFinset.mp h') hvW
      · exact h'
    have hvL : nid v ∈ refPrepApps (refPrepIn h a nid Wl isApp0) := by
      rw [← hAmap]; exact List.mem_map_of_mem ((hAmem v).mpr hva)
    simp only [refPrepIn] at hvL
    simp only [hnW, hvL, hva, ↓reduceIte]

/-- The marks of the empty set: a zero array. -/
lemma refMarkSetRep_zero {n : ℕ} {vToX : List ℕ} (hlen : vToX.length = n) :
    MarkSetRep n (List.replicate n 0) [] vToX ∅ := by
  refine ⟨List.length_replicate, hlen, by simp, fun v hv => ?_, List.nodup_nil, by simp,
    fun i hi => absurd hi (by simp)⟩
  rw [List.getD_eq_getElem _ 0 (by rw [List.length_replicate]; exact hv), List.getElem_replicate]
  simp

/-- **The input of the closure stage of `refRefine`.** From the input facts of `refRefine`, the
order `A ++ Wl` of the prep stage, its appendix marks, the depths on `W ∪ App(W)`, the arrays of
the stage, and the word bounds, the closure stage gets its precondition `RefZetaStagePre`. The
prefix has a `c`-small `k`-closure by Lemma 4.2 (`lemma_4_2_unconditional`), since `G` has
treewidth at most `k` and the width of `D` is at most `dynEllAut k`. -/
theorem refZetaStagePre_of_dyn {ws : ℕ} (hv : RefDynValid M k φ h a s D nid W)
    {Wl A : List (Fin m)} (hW : RefPrefixOk D Wl) (hWW : W = Wl.toFinset) (hA : A.Nodup)
    (hAmem : ∀ y, y ∈ A ↔ y ∈ D.tree.appendices Wl.toFinset)
    (htw : TreewidthAtMost s.adj (Finset.range s.n) k)
    {pIsApp : ℕ} {isApp : List ℕ} (hiL : isApp.length = h.cap)
    (hisApp : ∀ v ∈ dpNodes D.tree Wl.toFinset,
      isApp.getD (nid v) 0 = if v ∈ D.tree.appendices Wl.toFinset then 1 else 0)
    (hdep : ∀ v ∈ dpNodes D.tree Wl.toFinset, a.dep.getD (nid v) 0 = D.tree.depth v)
    {tabs0 lens0 selIdx0 lamIdx0 vToX0 : List ℕ}
    (htabs : tabs0.length = h.cap * ((refZetaCfgIn k h pIsApp).cfg.tabCap *
      (refZetaCfgIn k h pIsApp).cfg.Z))
    (hlens : lens0.length = h.cap) (hsel : selIdx0.length = h.cap)
    (hlam : lamIdx0.length = h.cap) (hvToX : vToX0.length = s.n)
    (hws1 : leanSmallClosureC k * m + 2 * s.n + (A ++ Wl).length + 64 < 2 ^ ws)
    (hws2 : let cfg := (refZetaCfgIn k h pIsApp).cfg
      cfg.cap * (cfg.tabCap * cfg.Z) + cfg.cap * cfg.clRowW +
        cfg.cap * ((dynEllAut k + 1) * (dynEllAut k + 1)) + zetaCfgScrWords cfg +
        (leanSmallClosureC k + dynEllAut k + 1) * (leanSmallClosureC k + dynEllAut k + 1) +
        s.n + 512 < 2 ^ ws) :
    RefZetaStagePre ws
      ⟨⟨refZetaCtx hv (hWW ▸ hW.isPrefix)
          (hWW ▸ List.toFinset_nonempty_iff Wl |>.mpr hW.ne) pIsApp isApp,
        A ++ Wl, tabs0, lens0⟩, s.n, selIdx0, lamIdx0, List.replicate s.n 0, vToX0⟩ := by
  subst hWW
  refine ⟨refZetaCtx_valid hv _ _ hiL hisApp hdep (by wr_omega) (by dsimp only at hws2 ⊢; wr_omega),
    refOrder_bottomUp hW hA hAmem, htabs, hlens, hsel, hlam, refMarkSetRep_zero hvToX, rfl, ?_,
    fun v _ x hx => Finset.mem_range.mp (hv.isAnn.1.1 v hx),
    fun a' _ p hp x hx => Finset.mem_range.mp (refClosureRun_verts_mem hv.isAnn hv.isBin a' p hp
      x hx), by change (A ++ Wl).length + 64 < 2 ^ ws; wr_omega, hws2⟩
  have hkl : k ≤ dynEllAut k := by unfold dynEllAut leanDynWidth; wr_omega
  obtain ⟨Y, hY1, hY2⟩ := lemma_4_2_unconditional hkl htw hv.isAnn.1 hv.width_all hW.isPrefix
  refine ⟨Y, hY1, ?_⟩
  have hc : 8 * (dynEllAut k + 1) ^ 4 = leanSmallClosureC k := by
    unfold leanSmallClosureC dynEllAut; rfl
  rw [hc] at hY2
  exact hY2

end RefOrderSec

end MinorDecomp.Dyn

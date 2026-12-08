module

public import MinorDecomp.Dyn.WramZetaNode

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Mathematical Soundness of Top-Down `zetaDP` Traceback (`WramZetaTraceMath`)

Proves the pure existence and inductive soundness lemmas for top-down zero-backpointer traceback
of `zetaDPIso` (`[Dyn2023, Lemma 4.23, App. A.3]`):

* `ZetaAppMatch`, `ZetaOneMatch`, `ZetaTwoMatch`: per-node local match predicates matching the
  concrete Word-RAM check procedures in `WramZetaTrace0.lean` and `WramZetaTrace1.lean`.
* `zetaTraceApp_exists`, `zetaTraceOne_exists`, `zetaTraceTwo_exists`: every entry stored in a
  `ZetaTableRep` of `zetaDPIso` has at least one matching representative / child entry / child pair.
* `TraceChoiceAt`, `zetaTrace_sub_achievable`, and `zetaTrace_root_optimal`: any globally
  consistent traceback `(sel, lam)` rooted at the optimal accepting root entry produces
  `X = lambdaVerts AT Tpref lam` which is a `d_T`-minimal `c`-small `k`-closure of `AT.bags Tpref`
  with `lambdaGraph AT Tpref lam = torso G VG X`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

section ZetaTraceMath

private lemma bkDet_init_iff' {w W : ℕ} {BG : BoundariedGraph} {q : BKState w W} :
    q ∈ (bkAutomatonDet w W).init BG ↔ (bkAutomaton w W).init BG q := by
  simp only [bkAutomatonDet, NondetTDAutomaton.determinize, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma bkDet_trans1_iff' {w W : ℕ} {B X Y : Finset ℕ} {J : Finset (Sym2 ℕ)}
    {qy q : BKState w W} :
    q ∈ (bkAutomatonDet w W).trans B X Y ∅ J {qy} none ↔
      (bkAutomaton w W).trans B X Y ∅ J qy none q := by
  simp only [bkAutomatonDet, NondetTDAutomaton.determinize, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_singleton, exists_eq_left]

private lemma bkDet_trans2_iff' {w W : ℕ} {B X Y Z : Finset ℕ} {J : Finset (Sym2 ℕ)}
    {qy qz q : BKState w W} :
    q ∈ (bkAutomatonDet w W).trans B X Y Z J {qy} (some {qz}) ↔
      (bkAutomaton w W).trans B X Y Z J qy (some qz) q := by
  simp only [bkAutomatonDet, NondetTDAutomaton.determinize, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_singleton, exists_eq_left]
  rw [bkAutomaton_isSymmetric w W B X Z Y J qz qy q, or_self]

/-- Matching condition for an appendix representative `p = (d0, H)` against a target `ZetaEntry`. -/
def ZetaAppMatch (tw W : ℕ) (depU : ℕ) (X : Finset ℕ) (p : ℕ × FinGraph)
    (e : ZetaEntry tw W) : Prop :=
  ∃ hsub : X ⊆ p.2.verts,
    p.2.verts.card - X.card = e.1 ∧
    p.1 + depU * (p.2.verts.card - X.card) = e.2.1 ∧
    p.2.edges ∩ pairFinset X = e.2.2.1 ∧
    ∃ q' ∈ (bkAutomatonDet tw W).init (mkLeafBG p.2.verts X p.2.edges hsub),
      BKCharIso q' e.2.2.2

/-- Matching condition for a 1-child entry `ey` against a parent target `ZetaEntry`. -/
def ZetaOneMatch (tw W : ℕ) (HB : FinGraph) (X Y : Finset ℕ)
    (ey e : ZetaEntry tw W) : Prop :=
  ey.1 = e.1 ∧ ey.2.1 = e.2.1 ∧
  ey.2.2.1 ∩ pairFinset X = e.2.2.1 ∧
  ∃ q' ∈ (bkAutomatonDet tw W).trans HB.verts X Y ∅ (HB.edges ∪ (ey.2.2.1 \ pairFinset X))
    {ey.2.2.2} none, BKCharIso q' e.2.2.2

/-- Matching condition for a 2-child entry pair `(ey, ez)` against a parent target `ZetaEntry`. -/
def ZetaTwoMatch (tw W : ℕ) (HB : FinGraph) (X Y Z : Finset ℕ)
    (ey ez e : ZetaEntry tw W) : Prop :=
  ey.1 + ez.1 = e.1 ∧ ey.2.1 + ez.2.1 = e.2.1 ∧
  (ey.2.2.1 ∪ ez.2.2.1) ∩ pairFinset X = e.2.2.1 ∧
  ∃ q' ∈ (bkAutomatonDet tw W).trans HB.verts X Y Z
    (HB.edges ∪ ((ey.2.2.1 ∪ ez.2.2.1) \ pairFinset X)) {ey.2.2.2} (some {ez.2.2.2}),
    BKCharIso q' e.2.2.2

/-- Existence of a matching representative in `qs` for any entry in an appendix `ZetaTableRep`. -/
lemma zetaTraceApp_exists {V : Type*} [Fintype V] [DecidableEq V]
    {c k ℓ : ℕ} {AT : AnnotatedTD V} {hbin : AT.tree.IsBinary}
    {Tpref : Finset V} {repMap : V → ClosureState}
    {x : V} (hx : x ∈ AT.tree.appendices Tpref)
    {qs : List (ℕ × FinGraph)} (hqs : ClStateRep c ℓ (AT.adhesion x) qs (repMap x))
    {es : List (ZetaEntry (2 * k + 1) (c + ℓ))}
    (hrep : ZetaTableRep (2 * k + 1) (c + ℓ) (AT.adhesion x) es
      (zetaDPIso c k ℓ AT hbin Tpref repMap x))
    {e : ZetaEntry (2 * k + 1) (c + ℓ)} (he : e ∈ es) :
    ∃ p ∈ qs, ZetaAppMatch (2 * k + 1) (c + ℓ) (AT.tree.depth x) (AT.adhesion x) p e := by
  have hval : zetaDPIso c k ℓ AT hbin Tpref repMap x e.2.2.2 e.2.2.1 = dpVal e.1 e.2.1 :=
    (hrep.2.1 e he).2
  rw [zetaDPIso_appendix c k ℓ AT hbin Tpref repMap hx] at hval
  obtain ⟨p, hp, hpeq⟩ := dpVal_eq_inf_witness hval WithTop.coe_ne_top
  rw [Finset.mem_filter] at hp
  rcases hp with ⟨hpR, hsub, hW, q', hq', hiso⟩
  have hsd : (p.2.verts \ AT.adhesion x).card = e.1 ∧
      p.1 + AT.tree.depth x * (p.2.verts \ AT.adhesion x).card = e.2.1 := by
    have hinj := WithTop.coe_injective hpeq
    exact ⟨congrArg (fun z : ℕ ×ₗ ℕ => (ofLex z).1) hinj,
           congrArg (fun z : ℕ ×ₗ ℕ => (ofLex z).2) hinj⟩
  have hcard_sdiff : (p.2.verts \ AT.adhesion x).card = p.2.verts.card - (AT.adhesion x).card :=
    Finset.card_sdiff_of_subset hsub
  rw [hcard_sdiff] at hsd
  refine ⟨p, (hqs.2.1 p).mpr hpR, hsub, hsd.1, hsd.2, hW, q', ?_, bkCharIso_symm hiso⟩
  rwa [mkLeafBG_eq_appendixLeafBG AT x p.2 hsub]

private lemma mem_filter_right {α : Type*} {s : Finset α} {p : α → Prop}
    {inst : DecidablePred p} {a : α} (h : a ∈ @Finset.filter α p inst s) : p a :=
  ((@Finset.mem_filter α p inst s a).mp h).2

/-- Existence of a matching child entry in `esY` for any entry in a 1-child `ZetaTableRep`. -/
lemma zetaTraceOne_exists {V : Type*} [Fintype V] [DecidableEq V]
    {c k ℓ : ℕ} {AT : AnnotatedTD V} {hbin : AT.tree.IsBinary}
    {Tpref : Finset V} {repMap : V → ClosureState}
    {x y : V} (hx : x ∉ AT.tree.appendices Tpref) (h1 : AT.tree.children x = {y})
    {esX esY : List (ZetaEntry (2 * k + 1) (c + ℓ))}
    (hrepX : ZetaTableRep (2 * k + 1) (c + ℓ) (AT.adhesion x) esX
      (zetaDPIso c k ℓ AT hbin Tpref repMap x))
    (hrepY : ZetaTableRep (2 * k + 1) (c + ℓ) (AT.adhesion y) esY
      (zetaDPIso c k ℓ AT hbin Tpref repMap y))
    {e : ZetaEntry (2 * k + 1) (c + ℓ)} (he : e ∈ esX) :
    ∃ ey ∈ esY, ZetaOneMatch (2 * k + 1) (c + ℓ) ⟨AT.bag x, AT.edges x⟩
      (AT.adhesion x) (AT.adhesion y) ey e := by
  have hval : zetaDPIso c k ℓ AT hbin Tpref repMap x e.2.2.2 e.2.2.1 = dpVal e.1 e.2.1 :=
    (hrepX.2.1 e he).2
  rw [zetaDPIso_one_child c k ℓ AT hbin Tpref repMap hx h1] at hval
  obtain ⟨⟨qy, Wy⟩, hp, hpeq⟩ := dpVal_eq_inf_witness hval WithTop.coe_ne_top
  rcases mem_filter_right hp with ⟨hW, q', hq', hiso⟩
  dsimp only at hW hq' hpeq
  obtain ⟨ey, hey, hWy_eq, hqy_iso, hs_eq, hd_eq⟩ := hrepY.2.2 qy Wy e.1 e.2.1 hpeq
  refine ⟨ey, hey, hs_eq, hd_eq, by rw [hWy_eq]; exact hW, q', ?_, bkCharIso_symm hiso⟩
  rw [bkDet_trans1_iff', hWy_eq]
  exact (bkAutomaton_trans_iso_in (oq₂ := none) (oq₂' := none) (bkCharIso_symm hqy_iso) trivial).mp
    (bkDet_trans1_iff'.mp hq')

/-- Existence of a matching child entry pair in `esY × esZ` for a 2-child `ZetaTableRep`. -/
lemma zetaTraceTwo_exists {V : Type*} [Fintype V] [DecidableEq V]
    {c k ℓ : ℕ} {AT : AnnotatedTD V} {hbin : AT.tree.IsBinary}
    {Tpref : Finset V} {repMap : V → ClosureState}
    {x y z : V} (hx : x ∉ AT.tree.appendices Tpref) (hne : y ≠ z)
    (h2 : AT.tree.children x = {y, z})
    {esX esY esZ : List (ZetaEntry (2 * k + 1) (c + ℓ))}
    (hrepX : ZetaTableRep (2 * k + 1) (c + ℓ) (AT.adhesion x) esX
      (zetaDPIso c k ℓ AT hbin Tpref repMap x))
    (hrepY : ZetaTableRep (2 * k + 1) (c + ℓ) (AT.adhesion y) esY
      (zetaDPIso c k ℓ AT hbin Tpref repMap y))
    (hrepZ : ZetaTableRep (2 * k + 1) (c + ℓ) (AT.adhesion z) esZ
      (zetaDPIso c k ℓ AT hbin Tpref repMap z))
    {e : ZetaEntry (2 * k + 1) (c + ℓ)} (he : e ∈ esX) :
    ∃ ey ∈ esY, ∃ ez ∈ esZ,
      ZetaTwoMatch (2 * k + 1) (c + ℓ) ⟨AT.bag x, AT.edges x⟩
        (AT.adhesion x) (AT.adhesion y) (AT.adhesion z) ey ez e := by
  have hval : zetaDPIso c k ℓ AT hbin Tpref repMap x e.2.2.2 e.2.2.1 = dpVal e.1 e.2.1 :=
    (hrepX.2.1 e he).2
  rw [zetaDPIso_two_children c k ℓ AT hbin Tpref repMap hx hne h2] at hval
  obtain ⟨⟨⟨qy, Wy⟩, ⟨qz, Wz⟩⟩, hp, hpeq⟩ := dpVal_eq_inf_witness hval WithTop.coe_ne_top
  rcases mem_filter_right hp with ⟨hW, q', hq', hiso⟩
  dsimp only at hW hq' hpeq
  cases hvy : zetaDPIso c k ℓ AT hbin Tpref repMap y qy Wy using WithTop.recTopCoe with
  | top =>
    rw [hvy, dpAdd_top_left] at hpeq
    exact absurd hpeq WithTop.top_ne_coe
  | coe py =>
    cases hvz : zetaDPIso c k ℓ AT hbin Tpref repMap z qz Wz using WithTop.recTopCoe with
    | top =>
      rw [hvy, hvz, dpAdd_top_right] at hpeq
      exact absurd hpeq WithTop.top_ne_coe
    | coe pz =>
      rw [hvy, hvz] at hpeq
      have hinj := WithTop.coe_injective hpeq
      have hsy_sz : (ofLex py).1 + (ofLex pz).1 = e.1 := congrArg (fun a : ℕ ×ₗ ℕ => (ofLex a).1) hinj
      have hdy_dz : (ofLex py).2 + (ofLex pz).2 = e.2.1 := congrArg (fun a : ℕ ×ₗ ℕ => (ofLex a).2) hinj
      obtain ⟨ey, hey, hWy_eq, hqy_iso, hsy_eq, hdy_eq⟩ := hrepY.2.2 qy Wy (ofLex py).1 (ofLex py).2 hvy
      obtain ⟨ez, hez, hWz_eq, hqz_iso, hsz_eq, hdz_eq⟩ := hrepZ.2.2 qz Wz (ofLex pz).1 (ofLex pz).2 hvz
      refine ⟨ey, hey, ez, hez, by wr_omega, by wr_omega, by rw [hWy_eq, hWz_eq]; exact hW, q', ?_, bkCharIso_symm hiso⟩
      rw [bkDet_trans2_iff', hWy_eq, hWz_eq]
      exact (bkAutomaton_trans_iso_in (oq₂ := some qz) (oq₂' := some ez.2.2.2)
        (bkCharIso_symm hqy_iso) (bkCharIso_symm hqz_iso)).mp (bkDet_trans2_iff'.mp hq')

/-- Local consistency of a traced-back entry assignment `sel : V → ZetaEntry (2k+1) (c+ℓ)` and
appendix representative map `lam : V → ℕ × FinGraph` at node `x ∈ dpNodes AT.tree Tpref`. -/
def TraceChoiceAt {V : Type*} [Fintype V] [DecidableEq V]
    {c k ℓ : ℕ} (AT : AnnotatedTD V)
    (Tpref : Finset V) (repMap : V → ClosureState)
    (sel : V → ZetaEntry (2 * k + 1) (c + ℓ)) (lam : V → ℕ × FinGraph) (x : V) : Prop :=
  if x ∈ AT.tree.appendices Tpref then
    lam x ∈ repMap x ∧
    ZetaAppMatch (2 * k + 1) (c + ℓ) (AT.tree.depth x) (AT.adhesion x) (lam x) (sel x)
  else if AT.tree.children x = ∅ then
    (sel x).1 = 0 ∧ (sel x).2.1 = 0 ∧ (sel x).2.2.1 = ∅ ∧
    ∃ q' ∈ (bkAutomatonDet (2 * k + 1) (c + ℓ)).init (prefixLeafBG AT x),
      BKCharIso q' (sel x).2.2.2
  else
    (∀ y, AT.tree.children x = {y} →
      ZetaOneMatch (2 * k + 1) (c + ℓ) ⟨AT.bag x, AT.edges x⟩
        (AT.adhesion x) (AT.adhesion y) (sel y) (sel x)) ∧
    (∀ y z, y ≠ z → AT.tree.children x = {y, z} →
      ZetaTwoMatch (2 * k + 1) (c + ℓ) ⟨AT.bag x, AT.edges x⟩
        (AT.adhesion x) (AT.adhesion y) (AT.adhesion z) (sel y) (sel z) (sel x))

/-- Soundness of a locally valid traceback on the subtree `dpSubNodes AT.tree Tpref x`:
`lam` is a valid lambda on `appSub x` achieving `(sel x).1, (sel x).2.1` with a run whose root
state is `BKCharIso` to `(sel x).2.2.2` and boundary edge set `(sel x).2.2.1`. -/
theorem zetaTrace_sub_achievable {V : Type*} [Fintype V] [DecidableEq V]
    {c k ℓ : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG) (hbin : AT.tree.IsBinary)
    {Tpref : Finset V} (hpref : AT.tree.IsPrefix Tpref)
    {repMap : V → ClosureState}
    (hrepMap : ∀ a ∈ AT.tree.appendices Tpref,
      repMap a = reps c
        ((BoundariedTD.ofAnnotatedTD AT).inducedBG (ofAnnotatedTD_isBoundariedTD hAT) a)
        ((BoundariedTD.ofAnnotatedTD AT).inducedSubTD a)
        ((BoundariedTD.ofAnnotatedTD AT).inducedSubTD_isBoundariedTD (ofAnnotatedTD_isBoundariedTD hAT) a))
    {sel : V → ZetaEntry (2 * k + 1) (c + ℓ)} {lam : V → ℕ × FinGraph}
    (x : V) (hx : x ∈ dpNodes AT.tree Tpref)
    (htr : ∀ w ∈ dpSubNodes AT.tree Tpref x, TraceChoiceAt AT Tpref repMap sel lam w) :
    ∃ hlam : IsLambdaOn c AT hAT (appSub AT.tree Tpref x) lam,
      (∃ ρ, (bkAutomaton (2 * k + 1) (c + ℓ)).IsRun (lambdaSubTD AT Tpref hpref x hx lam)
          (lambdaSubTD_isBoundariedTD hAT hpref x hx hlam) ρ ∧
        BKCharIso (ρ ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩) (sel x).2.2.2) ∧
      lambdaBndEdges AT Tpref x lam = (sel x).2.2.1 ∧
      lambdaSize AT (appSub AT.tree Tpref x) lam = (sel x).1 ∧
      lambdaDepthSub AT Tpref x lam = (sel x).2.1 := by
  induction hn : (dpSubNodes AT.tree Tpref x).card using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    have hadh_x_sub_bag_x : AT.adhesion x ⊆ AT.bag x := AT.toRootedTD.adhesion_subset_bag x
    have htr_x := htr x (Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩)
    unfold TraceChoiceAt at htr_x
    by_cases hx_app : x ∈ AT.tree.appendices Tpref
    · simp only [hx_app, ↓reduceIte] at htr_x
      rcases htr_x with ⟨hlam_rep, hsub, hs_eq, hd_eq, hW_eq, q', hq', hiso⟩
      have happ_x : appSub AT.tree Tpref x = {x} := appSub_of_mem_appendices hpref hx_app
      have hdp_x : dpSubNodes AT.tree Tpref x = {x} := dpSubNodes_of_mem_appendices hpref hx_app
      have hlam_on : IsLambdaOn c AT hAT (appSub AT.tree Tpref x) lam := by
        intro a ha
        have hax : a = x := Finset.mem_singleton.mp (happ_x ▸ ha)
        subst hax; rwa [← hrepMap a hx_app]
      let rx : {w : V // w ∈ dpSubNodes AT.tree Tpref x} :=
        ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩
      have huniq_sub : ∀ u : {w : V // w ∈ dpSubNodes AT.tree Tpref x}, u = rx := fun u =>
        Subtype.ext (Finset.mem_singleton.mp (hdp_x ▸ u.2))
      have hch_rx : (lambdaSubTD AT Tpref hpref x hx lam).tree.children rx = ∅ := by
        rw [← Finset.image_eq_empty (f := Subtype.val)]
        dsimp only [lambdaSubTD]; rw [dpSubTree_children_eq hpref hx]; simp [rx, hx_app]
      have hsub_rx : (lambdaSubTD AT Tpref hpref x hx lam).tree.subtree rx = {rx} := by
        ext u; simp only [RootedTree.mem_subtree_iff, Finset.mem_singleton]
        exact ⟨fun _ => huniq_sub u, fun h => h ▸ (lambdaSubTD AT Tpref hpref x hx lam).tree.ancestor_refl _⟩
      have hinit_eq : (bkAutomaton (2 * k + 1) (c + ℓ)).init
          ((lambdaSubTD AT Tpref hpref x hx lam).inducedBG
            (lambdaSubTD_isBoundariedTD hAT hpref x hx hlam_on) rx) q' ↔
          (bkAutomaton (2 * k + 1) (c + ℓ)).init (appendixLeafBG AT x (lam x).2 hsub) q' := by
        wr_set TD := lambdaSubTD AT Tpref hpref x hx lam
        wr_set hTD := lambdaSubTD_isBoundariedTD hAT hpref x hx hlam_on
        have hv : (TD.inducedBG hTD rx).verts = (appendixLeafBG AT x (lam x).2 hsub).verts := by
          unfold BoundariedTD.inducedBG RootedTD.bags; dsimp only
          rw [hsub_rx, Finset.singleton_biUnion]
          simp only [TD, rx, lambdaSubTD, hx_app, ↓reduceIte, appendixLeafBG]
        have hb : (TD.inducedBG hTD rx).bnd = (appendixLeafBG AT x (lam x).2 hsub).bnd :=
          lambdaSubTD_bAdhesion hAT hpref x hx hlam_on rx
        apply bkAutomaton_init_congr hv hb
        intro u hu v hv'
        have hu_m : u ∈ (lam x).2.verts := by rw [hv] at hu; exact hu
        have hv_m : v ∈ (lam x).2.verts := by rw [hv] at hv'; exact hv'
        unfold BoundariedTD.inducedBG; dsimp only; rw [hsub_rx]
        simp only [Finset.mem_singleton, exists_eq_left,
          TD, rx, lambdaSubTD, hx_app, ↓reduceIte, Finset.mem_sdiff, mem_pairFinset_iff, appendixLeafBG,
          FinGraph.toSimpleGraph]
        constructor
        · rintro ⟨hne, he, hnadh⟩
          exact ⟨⟨hne, hu_m, hv_m, he⟩, fun h => hnadh ⟨hne, h.1, h.2⟩⟩
        · rintro ⟨⟨hne, _, _, he⟩, hnadh⟩
          exact ⟨hne, he, fun h => hnadh h.2⟩
      refine ⟨hlam_on, ⟨fun _ => q', ⟨?_, ?_, ?_⟩, hiso⟩, ?_, ?_, ?_⟩
      · intro l _
        rw [huniq_sub l]
        have hinit := bkDet_init_iff'.mp hq'
        rw [mkLeafBG_eq_appendixLeafBG AT x (lam x).2 hsub] at hinit
        exact hinit_eq.mpr hinit
      · intro u v huv
        rw [huniq_sub u] at huv
        exact absurd (hch_rx.symm.trans huv) (Finset.singleton_ne_empty v).symm
      · intro u v w _ huvw
        rw [huniq_sub u] at huvw
        exact absurd (hch_rx.symm.trans huvw) (Finset.insert_ne_empty v {w}).symm
      · unfold lambdaBndEdges; rw [happ_x, Finset.singleton_biUnion]; exact hW_eq
      · unfold lambdaSize lambdaSizeAt; rw [happ_x, Finset.sum_singleton]
        rwa [Finset.card_sdiff_of_subset hsub]
      · unfold lambdaDepthSub lambdaSizeAt; rw [happ_x, Finset.sum_singleton]
        rwa [Finset.card_sdiff_of_subset hsub]
    · simp only [hx_app, ↓reduceIte] at htr_x
      have hx_pref : x ∈ Tpref := (Finset.mem_union.mp hx).resolve_right hx_app
      rcases AT.tree.binary_children_cases hbin x with hc0 | ⟨y, hc1⟩ | ⟨y, z, hyz_ne, hc2⟩
      · simp only [hc0, ↓reduceIte] at htr_x
        rcases htr_x with ⟨hs0, hd0, hW0, q', hq', hiso⟩
        have hsub_x : AT.tree.subtree x = {x} := by
          ext u; simp only [RootedTree.mem_subtree_iff, Finset.mem_singleton]
          constructor
          · intro hanc; by_contra hne
            obtain ⟨c', hc', _⟩ := AT.tree.exists_child_anc_of_strict hanc (Ne.symm hne)
            rw [hc0] at hc'; exact Finset.notMem_empty _ hc'
          · intro h; subst h; exact AT.tree.ancestor_refl _
        have happ_x : appSub AT.tree Tpref x = ∅ := by
          ext a; simp only [appSub, hsub_x, Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
          rintro ha rfl; exact hx_app ha
        have hdp_x : dpSubNodes AT.tree Tpref x = {x} := by
          ext u; simp [dpSubNodes, hsub_x, hx]
        have hlam_on : IsLambdaOn c AT hAT (appSub AT.tree Tpref x) lam := by
          intro a ha; rw [happ_x] at ha; exact absurd ha (Finset.notMem_empty _)
        let rx : {w : V // w ∈ dpSubNodes AT.tree Tpref x} :=
          ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩
        have huniq_sub : ∀ u : {w : V // w ∈ dpSubNodes AT.tree Tpref x}, u = rx := fun u =>
          Subtype.ext (Finset.mem_singleton.mp (hdp_x ▸ u.2))
        have hch_rx : (lambdaSubTD AT Tpref hpref x hx lam).tree.children rx = ∅ := by
          rw [← Finset.image_eq_empty (f := Subtype.val)]
          dsimp only [lambdaSubTD]; rw [dpSubTree_children_eq hpref hx, hc0]; simp
        have hsub_rx : (lambdaSubTD AT Tpref hpref x hx lam).tree.subtree rx = {rx} := by
          ext u; simp only [RootedTree.mem_subtree_iff, Finset.mem_singleton]
          exact ⟨fun _ => huniq_sub u, fun h => h ▸ (lambdaSubTD AT Tpref hpref x hx lam).tree.ancestor_refl _⟩
        have hinit_eq : (bkAutomaton (2 * k + 1) (c + ℓ)).init
            ((lambdaSubTD AT Tpref hpref x hx lam).inducedBG
              (lambdaSubTD_isBoundariedTD hAT hpref x hx hlam_on) rx) q' ↔
            (bkAutomaton (2 * k + 1) (c + ℓ)).init (prefixLeafBG AT x) q' := by
          wr_set TD := lambdaSubTD AT Tpref hpref x hx lam
          wr_set hTD := lambdaSubTD_isBoundariedTD hAT hpref x hx hlam_on
          have hv : (TD.inducedBG hTD rx).verts = (prefixLeafBG AT x).verts := by
            unfold BoundariedTD.inducedBG RootedTD.bags; dsimp only
            rw [hsub_rx, Finset.singleton_biUnion]
            simp only [TD, rx, lambdaSubTD, hx_app, ↓reduceIte, prefixLeafBG]
          have hb : (TD.inducedBG hTD rx).bnd = (prefixLeafBG AT x).bnd :=
            lambdaSubTD_bAdhesion hAT hpref x hx hlam_on rx
          apply bkAutomaton_init_congr hv hb
          intro u _ v _
          unfold BoundariedTD.inducedBG; dsimp only; rw [hsub_rx]
          simp only [Finset.mem_singleton, exists_eq_left,
            TD, rx, lambdaSubTD, hx_app, ↓reduceIte, happ_x, Finset.biUnion_empty, Finset.empty_inter,
            Finset.union_empty, prefixLeafBG]
          constructor
          · rintro ⟨hne, he⟩
            refine ⟨hne, ?_, he⟩
            rintro ⟨hu_adh, hv_adh⟩
            obtain ⟨a, _, b, _, ha_VG, hb_VG, hGab, hsym, htop⟩ := (hAT.2 x s(u, v)).mp he
            cases hp : AT.tree.parent x with
            | none => unfold RootedTD.adhesion at hu_adh; rw [hp] at hu_adh; exact Finset.notMem_empty _ hu_adh
            | some p =>
              unfold RootedTD.adhesion at hu_adh hv_adh; rw [hp] at hu_adh hv_adh
              have hsp := AT.toRootedTD.topEdgeNode_spec hAT.1 ha_VG hb_VG hGab
              have hanc := hsp.2 p
                (by rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact (Finset.mem_inter.mp hu_adh).2; exact (Finset.mem_inter.mp hv_adh).2])
                (by rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact (Finset.mem_inter.mp hv_adh).2; exact (Finset.mem_inter.mp hu_adh).2])
              rw [htop] at hanc
              have := AT.tree.depth_le_of_ancestor hanc; have := AT.tree.depth_eq_succ_of_parent hp; wr_omega
          · rintro ⟨hne, _, he⟩; exact ⟨hne, he⟩
        refine ⟨hlam_on, ⟨fun _ => q', ⟨?_, ?_, ?_⟩, hiso⟩, ?_, ?_, ?_⟩
        · intro l _
          rw [huniq_sub l]
          exact hinit_eq.mpr (bkDet_init_iff'.mp hq')
        · intro u v huv
          rw [huniq_sub u] at huv
          exact absurd (hch_rx.symm.trans huv) (Finset.singleton_ne_empty v).symm
        · intro u v w _ huvw
          rw [huniq_sub u] at huvw
          exact absurd (hch_rx.symm.trans huvw) (Finset.insert_ne_empty v {w}).symm
        · rw [hW0]; unfold lambdaBndEdges; rw [happ_x]; simp
        · unfold lambdaSize; rw [happ_x, Finset.sum_empty, hs0]
        · unfold lambdaDepthSub; rw [happ_x, Finset.sum_empty, hd0]
      · have hne0 : AT.tree.children x ≠ ∅ := by rw [hc1]; exact Finset.singleton_ne_empty y
        simp only [hne0, ↓reduceIte] at htr_x
        obtain ⟨hs_eq, hd_eq, hW_eq, q', hq', hiso⟩ := htr_x.1 y hc1
        have hy_ch : y ∈ AT.tree.children x := by rw [hc1]; exact Finset.mem_singleton_self y
        have hpy : AT.tree.parent y = some x := (AT.tree.mem_children_iff).mp hy_ch
        have hanc_xy : AT.tree.Ancestor x y := AT.tree.ancestor_of_parent hpy
        have hy_dp : y ∈ dpNodes AT.tree Tpref := child_mem_dpNodes hpref hx_pref hy_ch
        have hsub_yx : dpSubNodes AT.tree Tpref y ⊂ dpSubNodes AT.tree Tpref x := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
            (AT.tree.mem_subtree_iff).mpr (AT.tree.ancestor_trans hanc_xy
              ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp hw).2))⟩, fun heq => ?_⟩
          have hx_in_y : x ∈ dpSubNodes AT.tree Tpref y :=
            heq ▸ Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩
          have hd1 := AT.tree.depth_eq_succ_of_parent hpy
          have hd2 := AT.tree.depth_le_of_ancestor ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp hx_in_y).2)
          wr_omega
        have hlt_y : (dpSubNodes AT.tree Tpref y).card < m := by
          rw [← hn]; exact Finset.card_lt_card hsub_yx
        obtain ⟨hlam_y, ⟨ρy, hρy_run, hρy_iso⟩, hWy_eq, hsy_eq, hdy_eq⟩ :=
          ih (dpSubNodes AT.tree Tpref y).card hlt_y y hy_dp
            (fun w hw => htr w (hsub_yx.1 hw)) rfl
        have happ_eq : appSub AT.tree Tpref x = appSub AT.tree Tpref y := by
          ext w; simp only [appSub, Finset.mem_inter]
          constructor
          · rintro ⟨hw_app, hw_sub⟩
            have hne_wx : w ≠ x := fun h => hx_app (h ▸ hw_app)
            obtain ⟨c0, hc0_mem, hc0_anc⟩ :=
              AT.tree.exists_child_anc_of_strict ((AT.tree.mem_subtree_iff).mp hw_sub) hne_wx.symm
            rw [hc1, Finset.mem_singleton] at hc0_mem; subst hc0_mem
            exact ⟨hw_app, (AT.tree.mem_subtree_iff).mpr hc0_anc⟩
          · rintro ⟨hw_app, hw_sub⟩
            exact ⟨hw_app, (AT.tree.mem_subtree_iff).mpr
              (AT.tree.ancestor_trans hanc_xy ((AT.tree.mem_subtree_iff).mp hw_sub))⟩
        have hlam_x : IsLambdaOn c AT hAT (appSub AT.tree Tpref x) lam := happ_eq ▸ hlam_y
        have htr_x : (bkAutomaton (2 * k + 1) (c + ℓ)).trans (AT.bag x) (AT.adhesion x) (AT.adhesion y) ∅
            (AT.edges x ∪ ((sel y).2.2.1 \ pairFinset (AT.adhesion x)))
            (ρy ⟨y, Finset.mem_inter.mpr ⟨hy_dp, AT.tree.self_mem_subtree y⟩⟩) none q' :=
          (bkAutomaton_trans_iso_in (oq₂ := none) (oq₂' := none) (bkCharIso_symm hρy_iso) trivial).mp
            (bkDet_trans1_iff'.mp hq')
        have hE_bag : ((appSub AT.tree Tpref x).biUnion fun a => (lam a).2.edges) ∩ pairFinset (AT.bag x) =
            (sel y).2.2.1 := by
          rw [happ_eq, ← hWy_eq]; exact lambdaEdges_inter_bag_parent_eq_bndEdges hAT hpref hx_pref hy_ch hlam_y
        have hW_x : lambdaBndEdges AT Tpref x lam = (sel x).2.2.1 := by
          rw [← hW_eq, ← hE_bag, Finset.inter_assoc,
              Finset.inter_eq_right.mpr (pairFinset_mono hadh_x_sub_bag_x), lambdaBndEdges]
        have hJ_eq : (lambdaSubTD AT Tpref hpref x hx lam).edges
            ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ =
            AT.edges x ∪ ((sel y).2.2.1 \ pairFinset (AT.adhesion x)) := by
          dsimp only [lambdaSubTD]; simp only [hx_app, ↓reduceIte]
          congr 1; rw [← hE_bag, Finset.inter_sdiff_assoc]
        have hdp_sub_y : y ∈ dpSubNodes AT.tree Tpref x :=
          Finset.mem_inter.mpr ⟨hy_dp, (AT.tree.mem_subtree_iff).mpr hanc_xy⟩
        have hrx_ch : (dpSubTree AT.tree Tpref hpref x hx).children
            ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ = {⟨y, hdp_sub_y⟩} := by
          have h1' : ((dpSubTree AT.tree Tpref hpref x hx).children
              ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩).image Subtype.val = {y} := by
            rw [dpSubTree_children_eq hpref hx, hc1]; simp [hx_app]
          ext u; constructor
          · intro hu
            exact Finset.mem_singleton.mpr (Subtype.ext
              (Finset.mem_singleton.mp (h1' ▸ Finset.mem_image_of_mem Subtype.val hu)))
          · intro hu; rw [Finset.mem_singleton.mp hu]
            obtain ⟨u', hu', hval⟩ := Finset.mem_image.mp (h1' ▸ Finset.mem_singleton_self y)
            exact (Subtype.ext hval : u' = ⟨y, hdp_sub_y⟩) ▸ hu'
        have hmem_y : ∀ u : {w : V // w ∈ dpSubNodes AT.tree Tpref x}, u.1 ≠ x →
            u.1 ∈ dpSubNodes AT.tree Tpref y := by
          intro u hne
          obtain ⟨c0, hc0_mem, hc0_anc⟩ := AT.tree.exists_child_anc_of_strict
            ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp u.2).2) hne.symm
          rw [hc1, Finset.mem_singleton] at hc0_mem; subst hc0_mem
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp u.2).1, (AT.tree.mem_subtree_iff).mpr hc0_anc⟩
        have hprops_y := (bkAutomaton_isRun_sub_transfer (k := k) (ℓ := ℓ) hAT hpref hx hy_dp
          hanc_xy hlam_x hlam_y (fun _ _ => rfl)).2
        have hne_yx : y ≠ x := fun h => by have := AT.tree.depth_eq_succ_of_parent hpy; rw [h] at this; wr_omega
        let ρ : {w : V // w ∈ dpSubNodes AT.tree Tpref x} → BKState (2 * k + 1) (c + ℓ) :=
          fun u => if h : u.1 = x then q' else ρy ⟨u.1, hmem_y u h⟩
        have hρ_run : (bkAutomaton (2 * k + 1) (c + ℓ)).IsRun
            (lambdaSubTD AT Tpref hpref x hx lam)
            (lambdaSubTD_isBoundariedTD hAT hpref x hx hlam_x) ρ := by
          refine ⟨?_, ?_, ?_⟩
          · intro l hl
            have hne_l : l.1 ≠ x := fun hEq => by
              have hlx : l = ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ := Subtype.ext hEq
              dsimp only [lambdaSubTD] at hl; rw [hlx, hrx_ch] at hl
              exact Finset.singleton_ne_empty _ hl
            let ly : {w : V // w ∈ dpSubNodes AT.tree Tpref y} := ⟨l.1, hmem_y l hne_l⟩
            have hly_leaf : (lambdaSubTD AT Tpref hpref y hy_dp lam).tree.children ly = ∅ :=
              (hprops_y ly).2.2.2.1.mp (by convert hl using 1)
            simp only [ρ, hne_l, ↓reduceDIte]
            have h1 := ((hprops_y ly).2.2.2.2 hly_leaf (ρy ly)).mpr (hρy_run.1 ly hly_leaf)
            convert h1 using 2
          · intro u v huv
            by_cases hux : u.1 = x
            · have hu_eq : u = ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ := Subtype.ext hux
              have hv_eq : v = ⟨y, hdp_sub_y⟩ := by
                dsimp only [lambdaSubTD] at huv; rw [hu_eq, hrx_ch] at huv
                exact (Finset.singleton_injective huv).symm
              rw [hu_eq, hv_eq]
              simp only [ρ, ↓reduceDIte, hne_yx, lambdaSubTD_bAdhesion hAT hpref x hx hlam_x, hJ_eq]
              simpa [lambdaSubTD, hx_app] using htr_x
            · have hvx : v.1 ≠ x := fun hEq => by
                have hpar := ((dpSubTree AT.tree Tpref hpref x hx).mem_children_iff).mp
                  (huv ▸ Finset.mem_singleton_self v)
                dsimp only [dpSubTree] at hpar; simp [hEq] at hpar
              let uy : {w : V // w ∈ dpSubNodes AT.tree Tpref y} := ⟨u.1, hmem_y u hux⟩
              let vy : {w : V // w ∈ dpSubNodes AT.tree Tpref y} := ⟨v.1, hmem_y v hvx⟩
              have huv_y : (lambdaSubTD AT Tpref hpref y hy_dp lam).tree.children uy = {vy} := by
                have h1' : ((lambdaSubTD AT Tpref hpref y hy_dp lam).tree.children uy).image Subtype.val = {v.1} := by
                  dsimp only [lambdaSubTD]; rw [dpSubTree_children_eq hpref hy_dp uy]
                  have h2' : ((lambdaSubTD AT Tpref hpref x hx lam).tree.children u).image Subtype.val = {v.1} := by
                    rw [huv]; simp
                  dsimp only [lambdaSubTD] at h2'; rw [dpSubTree_children_eq hpref hx u] at h2'; exact h2'
                ext w; constructor
                · intro hw; exact Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp
                    (h1' ▸ Finset.mem_image_of_mem Subtype.val hw)))
                · intro hw; rw [Finset.mem_singleton.mp hw]
                  obtain ⟨w', hw', hval⟩ := Finset.mem_image.mp (h1' ▸ Finset.mem_singleton_self v.1)
                  exact (Subtype.ext hval : w' = vy) ▸ hw'
              simp only [ρ, hux, hvx, ↓reduceDIte]
              have htr' := hρy_run.2.1 uy vy huv_y
              rw [← (hprops_y uy).1, ← (hprops_y uy).2.1, ← (hprops_y vy).2.1, ← (hprops_y uy).2.2.1] at htr'
              exact htr'
          · intro u v w hne_vw huvw
            have hux : u.1 ≠ x := fun hEq => by
              have hu_eq : u = ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ := Subtype.ext hEq
              dsimp only [lambdaSubTD] at huvw; rw [hu_eq, hrx_ch] at huvw
              have hc := congrArg Finset.card huvw
              rw [Finset.card_pair hne_vw, Finset.card_singleton] at hc; wr_omega
            have hvx : v.1 ≠ x := fun hEq => by
              have hpar := ((dpSubTree AT.tree Tpref hpref x hx).mem_children_iff).mp
                (huvw ▸ Finset.mem_insert_self v {w})
              dsimp only [dpSubTree] at hpar; simp [hEq] at hpar
            have hwx : w.1 ≠ x := fun hEq => by
              have hpar := ((dpSubTree AT.tree Tpref hpref x hx).mem_children_iff).mp
                (huvw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
              dsimp only [dpSubTree] at hpar; simp [hEq] at hpar
            let uy : {r : V // r ∈ dpSubNodes AT.tree Tpref y} := ⟨u.1, hmem_y u hux⟩
            let vy : {r : V // r ∈ dpSubNodes AT.tree Tpref y} := ⟨v.1, hmem_y v hvx⟩
            let wy : {r : V // r ∈ dpSubNodes AT.tree Tpref y} := ⟨w.1, hmem_y w hwx⟩
            have huvw_y : (lambdaSubTD AT Tpref hpref y hy_dp lam).tree.children uy = {vy, wy} := by
              have h1' : ((lambdaSubTD AT Tpref hpref y hy_dp lam).tree.children uy).image Subtype.val = {v.1, w.1} := by
                dsimp only [lambdaSubTD]; rw [dpSubTree_children_eq hpref hy_dp uy]
                have h2' : ((lambdaSubTD AT Tpref hpref x hx lam).tree.children u).image Subtype.val = {v.1, w.1} := by
                  rw [huvw]; simp
                dsimp only [lambdaSubTD] at h2'; rw [dpSubTree_children_eq hpref hx u] at h2'; exact h2'
              ext r; constructor
              · intro hr
                have : r.1 ∈ ({v.1, w.1} : Finset V) := h1' ▸ Finset.mem_image_of_mem Subtype.val hr
                simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
                rcases this with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
              · intro hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                rcases hr with rfl | rfl
                · obtain ⟨r', hr', hval⟩ := Finset.mem_image.mp (by rw [h1']; simp : v.1 ∈ _)
                  exact (Subtype.ext hval : r' = vy) ▸ hr'
                · obtain ⟨r', hr', hval⟩ := Finset.mem_image.mp (by rw [h1']; simp : w.1 ∈ _)
                  exact (Subtype.ext hval : r' = wy) ▸ hr'
            simp only [ρ, hux, hvx, hwx, ↓reduceDIte]
            have hne_vywy : vy ≠ wy := fun h => by
              have hval : vy.1 = wy.1 := congrArg Subtype.val h; exact hne_vw (Subtype.ext hval)
            have htr' := hρy_run.2.2 uy vy wy hne_vywy huvw_y
            rw [← (hprops_y uy).1, ← (hprops_y uy).2.1, ← (hprops_y vy).2.1, ← (hprops_y wy).2.1,
                ← (hprops_y uy).2.2.1] at htr'
            exact htr'
        refine ⟨hlam_x, ⟨ρ, hρ_run, by simpa [ρ] using hiso⟩, hW_x, ?_, ?_⟩
        · unfold lambdaSize; rw [happ_eq]; exact hsy_eq.trans hs_eq
        · unfold lambdaDepthSub; rw [happ_eq]; exact hdy_eq.trans hd_eq
      · have hne0 : AT.tree.children x ≠ ∅ := by rw [hc2]; exact Finset.insert_ne_empty y {z}
        simp only [hne0, ↓reduceIte] at htr_x
        obtain ⟨hs_eq, hd_eq, hW_eq, q', hq', hiso⟩ := htr_x.2 y z hyz_ne hc2
        have hy_ch : y ∈ AT.tree.children x := by rw [hc2]; simp
        have hz_ch : z ∈ AT.tree.children x := by rw [hc2]; simp
        have hpy : AT.tree.parent y = some x := (AT.tree.mem_children_iff).mp hy_ch
        have hpz : AT.tree.parent z = some x := (AT.tree.mem_children_iff).mp hz_ch
        have hanc_xy : AT.tree.Ancestor x y := AT.tree.ancestor_of_parent hpy
        have hanc_xz : AT.tree.Ancestor x z := AT.tree.ancestor_of_parent hpz
        have hy_dp : y ∈ dpNodes AT.tree Tpref := child_mem_dpNodes hpref hx_pref hy_ch
        have hz_dp : z ∈ dpNodes AT.tree Tpref := child_mem_dpNodes hpref hx_pref hz_ch
        have hsub_yx : dpSubNodes AT.tree Tpref y ⊂ dpSubNodes AT.tree Tpref x := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
            (AT.tree.mem_subtree_iff).mpr (AT.tree.ancestor_trans hanc_xy
              ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp hw).2))⟩, fun heq => ?_⟩
          have hx_in_y : x ∈ dpSubNodes AT.tree Tpref y :=
            heq ▸ Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩
          have hd1 := AT.tree.depth_eq_succ_of_parent hpy
          have hd2 := AT.tree.depth_le_of_ancestor ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp hx_in_y).2)
          wr_omega
        have hsub_zx : dpSubNodes AT.tree Tpref z ⊂ dpSubNodes AT.tree Tpref x := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
            (AT.tree.mem_subtree_iff).mpr (AT.tree.ancestor_trans hanc_xz
              ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp hw).2))⟩, fun heq => ?_⟩
          have hx_in_z : x ∈ dpSubNodes AT.tree Tpref z :=
            heq ▸ Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩
          have hd1 := AT.tree.depth_eq_succ_of_parent hpz
          have hd2 := AT.tree.depth_le_of_ancestor ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp hx_in_z).2)
          wr_omega
        obtain ⟨hlam_y, ⟨ρy, hρy_run, hρy_iso⟩, hWy_eq, hsy_eq, hdy_eq⟩ :=
          ih (dpSubNodes AT.tree Tpref y).card (by rw [← hn]; exact Finset.card_lt_card hsub_yx)
            y hy_dp (fun w hw => htr w (hsub_yx.1 hw)) rfl
        obtain ⟨hlam_z, ⟨ρz, hρz_run, hρz_iso⟩, hWz_eq, hsz_eq, hdz_eq⟩ :=
          ih (dpSubNodes AT.tree Tpref z).card (by rw [← hn]; exact Finset.card_lt_card hsub_zx)
            z hz_dp (fun w hw => htr w (hsub_zx.1 hw)) rfl
        have hsub_disj : Disjoint (AT.tree.subtree y) (AT.tree.subtree z) := by
          rw [Finset.disjoint_left]
          intro w hwy hwz
          rcases AT.tree.ancestor_total ((AT.tree.mem_subtree_iff).mp hwy) ((AT.tree.mem_subtree_iff).mp hwz) with hyz | hzy
          · have h1 := AT.tree.depth_le_of_ancestor hyz
            have h2 := AT.tree.depth_eq_succ_of_parent hpy
            have h3 := AT.tree.depth_eq_succ_of_parent hpz
            exact hyz_ne (AT.tree.eq_of_ancestor_of_depth_eq hyz (by wr_omega))
          · have h1 := AT.tree.depth_le_of_ancestor hzy
            have h2 := AT.tree.depth_eq_succ_of_parent hpy
            have h3 := AT.tree.depth_eq_succ_of_parent hpz
            exact hyz_ne (AT.tree.eq_of_ancestor_of_depth_eq hzy (by wr_omega)).symm
        have happ_eq : appSub AT.tree Tpref x = appSub AT.tree Tpref y ∪ appSub AT.tree Tpref z := by
          ext w; simp only [appSub, Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro ⟨hw_app, hw_sub⟩
            have hne_wx : w ≠ x := fun h => hx_app (h ▸ hw_app)
            obtain ⟨c0, hc0_mem, hc0_anc⟩ :=
              AT.tree.exists_child_anc_of_strict ((AT.tree.mem_subtree_iff).mp hw_sub) hne_wx.symm
            rw [hc2] at hc0_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hc0_mem
            rcases hc0_mem with rfl | rfl
            · exact Or.inl ⟨hw_app, (AT.tree.mem_subtree_iff).mpr hc0_anc⟩
            · exact Or.inr ⟨hw_app, (AT.tree.mem_subtree_iff).mpr hc0_anc⟩
          · rintro (⟨hw_app, hw_sub⟩ | ⟨hw_app, hw_sub⟩)
            · exact ⟨hw_app, (AT.tree.mem_subtree_iff).mpr
                (AT.tree.ancestor_trans hanc_xy ((AT.tree.mem_subtree_iff).mp hw_sub))⟩
            · exact ⟨hw_app, (AT.tree.mem_subtree_iff).mpr
                (AT.tree.ancestor_trans hanc_xz ((AT.tree.mem_subtree_iff).mp hw_sub))⟩
        have happ_disj : Disjoint (appSub AT.tree Tpref y) (appSub AT.tree Tpref z) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hsub_disj
        have hlam_x : IsLambdaOn c AT hAT (appSub AT.tree Tpref x) lam := by
          intro a ha; rw [happ_eq] at ha
          rcases Finset.mem_union.mp ha with hay | haz
          · exact hlam_y a hay
          · exact hlam_z a haz
        have htr_x : (bkAutomaton (2 * k + 1) (c + ℓ)).trans (AT.bag x) (AT.adhesion x)
            (AT.adhesion y) (AT.adhesion z)
            (AT.edges x ∪ (((sel y).2.2.1 ∪ (sel z).2.2.1) \ pairFinset (AT.adhesion x)))
            (ρy ⟨y, Finset.mem_inter.mpr ⟨hy_dp, AT.tree.self_mem_subtree y⟩⟩)
            (some (ρz ⟨z, Finset.mem_inter.mpr ⟨hz_dp, AT.tree.self_mem_subtree z⟩⟩)) q' :=
          (bkAutomaton_trans_iso_in
            (oq₂ := some (sel z).2.2.2)
            (oq₂' := some (ρz ⟨z, Finset.mem_inter.mpr ⟨hz_dp, AT.tree.self_mem_subtree z⟩⟩))
            (bkCharIso_symm hρy_iso) (bkCharIso_symm hρz_iso)).mp (bkDet_trans2_iff'.mp hq')
        have hE_bag : ((appSub AT.tree Tpref x).biUnion fun a => (lam a).2.edges) ∩ pairFinset (AT.bag x) =
            (sel y).2.2.1 ∪ (sel z).2.2.1 := by
          rw [happ_eq, Finset.union_biUnion, Finset.union_inter_distrib_right,
              lambdaEdges_inter_bag_parent_eq_bndEdges hAT hpref hx_pref hy_ch hlam_y,
              lambdaEdges_inter_bag_parent_eq_bndEdges hAT hpref hx_pref hz_ch hlam_z,
              hWy_eq, hWz_eq]
        have hW_x : lambdaBndEdges AT Tpref x lam = (sel x).2.2.1 := by
          rw [← hW_eq, ← hE_bag, Finset.inter_assoc,
              Finset.inter_eq_right.mpr (pairFinset_mono hadh_x_sub_bag_x), lambdaBndEdges]
        have hJ_eq : (lambdaSubTD AT Tpref hpref x hx lam).edges
            ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ =
            AT.edges x ∪ (((sel y).2.2.1 ∪ (sel z).2.2.1) \ pairFinset (AT.adhesion x)) := by
          dsimp only [lambdaSubTD]; simp only [hx_app, ↓reduceIte]
          congr 1; rw [← hE_bag, Finset.inter_sdiff_assoc]
        have hdp_sub_y : y ∈ dpSubNodes AT.tree Tpref x :=
          Finset.mem_inter.mpr ⟨hy_dp, (AT.tree.mem_subtree_iff).mpr hanc_xy⟩
        have hdp_sub_z : z ∈ dpSubNodes AT.tree Tpref x :=
          Finset.mem_inter.mpr ⟨hz_dp, (AT.tree.mem_subtree_iff).mpr hanc_xz⟩
        have hrx_ch : (dpSubTree AT.tree Tpref hpref x hx).children
            ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ =
            {⟨y, hdp_sub_y⟩, ⟨z, hdp_sub_z⟩} := by
          have h1' : ((dpSubTree AT.tree Tpref hpref x hx).children
              ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩).image Subtype.val = {y, z} := by
            rw [dpSubTree_children_eq hpref hx, hc2]; simp [hx_app]
          ext u; constructor
          · intro hu
            have : u.1 ∈ ({y, z} : Finset V) := h1' ▸ Finset.mem_image_of_mem Subtype.val hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
          · intro hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · obtain ⟨u', hu', hval⟩ := Finset.mem_image.mp (by rw [h1']; simp : y ∈ _)
              exact (Subtype.ext hval : u' = ⟨y, hdp_sub_y⟩) ▸ hu'
            · obtain ⟨u', hu', hval⟩ := Finset.mem_image.mp (by rw [h1']; simp : z ∈ _)
              exact (Subtype.ext hval : u' = ⟨z, hdp_sub_z⟩) ▸ hu'
        have hmem_yz : ∀ u : {w : V // w ∈ dpSubNodes AT.tree Tpref x}, u.1 ≠ x →
            u.1 ∈ dpSubNodes AT.tree Tpref y ∨ u.1 ∈ dpSubNodes AT.tree Tpref z := by
          intro u hne
          obtain ⟨c0, hc0_mem, hc0_anc⟩ := AT.tree.exists_child_anc_of_strict
            ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp u.2).2) hne.symm
          rw [hc2] at hc0_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hc0_mem
          rcases hc0_mem with rfl | rfl
          · exact Or.inl (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp u.2).1, (AT.tree.mem_subtree_iff).mpr hc0_anc⟩)
          · exact Or.inr (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp u.2).1, (AT.tree.mem_subtree_iff).mpr hc0_anc⟩)
        have hprops_y := (bkAutomaton_isRun_sub_transfer (k := k) (ℓ := ℓ) hAT hpref hx hy_dp
          hanc_xy hlam_x hlam_y (fun _ _ => rfl)).2
        have hprops_z := (bkAutomaton_isRun_sub_transfer (k := k) (ℓ := ℓ) hAT hpref hx hz_dp
          hanc_xz hlam_x hlam_z (fun _ _ => rfl)).2
        have hne_yx : y ≠ x := fun h => by have := AT.tree.depth_eq_succ_of_parent hpy; rw [h] at this; wr_omega
        have hne_zx : z ≠ x := fun h => by have := AT.tree.depth_eq_succ_of_parent hpz; rw [h] at this; wr_omega
        have hz_not_y : z ∉ dpSubNodes AT.tree Tpref y := fun h =>
          Finset.disjoint_right.mp hsub_disj (AT.tree.self_mem_subtree z) (Finset.mem_inter.mp h).2
        have hchild_in_y : ∀ {u v : {w : V // w ∈ dpSubNodes AT.tree Tpref x}},
            v ∈ (dpSubTree AT.tree Tpref hpref x hx).children u →
            u.1 ∈ dpSubNodes AT.tree Tpref y → v.1 ∈ dpSubNodes AT.tree Tpref y := by
          intro u v hv hu
          have hpar := (dpSubTree_parent_eq_some hpref hx
            (((dpSubTree AT.tree Tpref hpref x hx).mem_children_iff).mp hv)).2
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp v.2).1,
            (AT.tree.mem_subtree_iff).mpr (AT.tree.ancestor_trans
              ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp hu).2) (AT.tree.ancestor_of_parent hpar))⟩
        have hchild_in_z : ∀ {u v : {w : V // w ∈ dpSubNodes AT.tree Tpref x}},
            v ∈ (dpSubTree AT.tree Tpref hpref x hx).children u →
            u.1 ∈ dpSubNodes AT.tree Tpref z → v.1 ∈ dpSubNodes AT.tree Tpref z := by
          intro u v hv hu
          have hpar := (dpSubTree_parent_eq_some hpref hx
            (((dpSubTree AT.tree Tpref hpref x hx).mem_children_iff).mp hv)).2
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp v.2).1,
            (AT.tree.mem_subtree_iff).mpr (AT.tree.ancestor_trans
              ((AT.tree.mem_subtree_iff).mp (Finset.mem_inter.mp hu).2) (AT.tree.ancestor_of_parent hpar))⟩
        let ρ : {w : V // w ∈ dpSubNodes AT.tree Tpref x} → BKState (2 * k + 1) (c + ℓ) :=
          fun u =>
            if h : u.1 = x then q'
            else if hyu : u.1 ∈ dpSubNodes AT.tree Tpref y then ρy ⟨u.1, hyu⟩
            else ρz ⟨u.1, (hmem_yz u h).resolve_left hyu⟩
        have hρ_run : (bkAutomaton (2 * k + 1) (c + ℓ)).IsRun
            (lambdaSubTD AT Tpref hpref x hx lam)
            (lambdaSubTD_isBoundariedTD hAT hpref x hx hlam_x) ρ := by
          refine ⟨?_, ?_, ?_⟩
          · intro l hl
            have hne_l : l.1 ≠ x := fun hEq => by
              have hlx : l = ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ := Subtype.ext hEq
              dsimp only [lambdaSubTD] at hl; rw [hlx, hrx_ch] at hl
              exact Finset.insert_ne_empty _ _ hl
            by_cases hly : l.1 ∈ dpSubNodes AT.tree Tpref y
            · let ly : {w : V // w ∈ dpSubNodes AT.tree Tpref y} := ⟨l.1, hly⟩
              have hly_leaf : (lambdaSubTD AT Tpref hpref y hy_dp lam).tree.children ly = ∅ :=
                (hprops_y ly).2.2.2.1.mp (by convert hl using 1)
              simp only [ρ, hne_l, hly, ↓reduceDIte]
              have h1 := ((hprops_y ly).2.2.2.2 hly_leaf (ρy ly)).mpr (hρy_run.1 ly hly_leaf)
              convert h1 using 2
            · let lz : {w : V // w ∈ dpSubNodes AT.tree Tpref z} := ⟨l.1, (hmem_yz l hne_l).resolve_left hly⟩
              have hlz_leaf : (lambdaSubTD AT Tpref hpref z hz_dp lam).tree.children lz = ∅ :=
                (hprops_z lz).2.2.2.1.mp (by convert hl using 1)
              simp only [ρ, hne_l, hly, ↓reduceDIte]
              have h1 := ((hprops_z lz).2.2.2.2 hlz_leaf (ρz lz)).mpr (hρz_run.1 lz hlz_leaf)
              convert h1 using 2
          · intro u v huv
            have hux : u.1 ≠ x := fun hEq => by
              have hu_eq : u = ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ := Subtype.ext hEq
              dsimp only [lambdaSubTD] at huv; rw [hu_eq, hrx_ch] at huv
              have hc := congrArg Finset.card huv
              have hne_yz_sub : (⟨y, hdp_sub_y⟩ : {w : V // w ∈ dpSubNodes AT.tree Tpref x}) ≠ ⟨z, hdp_sub_z⟩ :=
                fun h => hyz_ne (congrArg Subtype.val h)
              rw [Finset.card_pair hne_yz_sub, Finset.card_singleton] at hc; wr_omega
            have hvx : v.1 ≠ x := fun hEq => by
              have hpar := ((dpSubTree AT.tree Tpref hpref x hx).mem_children_iff).mp
                (huv ▸ Finset.mem_singleton_self v)
              dsimp only [dpSubTree] at hpar; simp [hEq] at hpar
            by_cases huy : u.1 ∈ dpSubNodes AT.tree Tpref y
            · have hvy : v.1 ∈ dpSubNodes AT.tree Tpref y := hchild_in_y (huv ▸ Finset.mem_singleton_self v) huy
              let uy : {w : V // w ∈ dpSubNodes AT.tree Tpref y} := ⟨u.1, huy⟩
              let vy : {w : V // w ∈ dpSubNodes AT.tree Tpref y} := ⟨v.1, hvy⟩
              have huv_y : (lambdaSubTD AT Tpref hpref y hy_dp lam).tree.children uy = {vy} := by
                have h1' : ((lambdaSubTD AT Tpref hpref y hy_dp lam).tree.children uy).image Subtype.val = {v.1} := by
                  dsimp only [lambdaSubTD]; rw [dpSubTree_children_eq hpref hy_dp uy]
                  have h2' : ((lambdaSubTD AT Tpref hpref x hx lam).tree.children u).image Subtype.val = {v.1} := by
                    rw [huv]; simp
                  dsimp only [lambdaSubTD] at h2'; rw [dpSubTree_children_eq hpref hx u] at h2'; exact h2'
                ext w; constructor
                · intro hw; exact Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp
                    (h1' ▸ Finset.mem_image_of_mem Subtype.val hw)))
                · intro hw; rw [Finset.mem_singleton.mp hw]
                  obtain ⟨w', hw', hval⟩ := Finset.mem_image.mp (h1' ▸ Finset.mem_singleton_self v.1)
                  exact (Subtype.ext hval : w' = vy) ▸ hw'
              simp only [ρ, hux, hvx, huy, hvy, ↓reduceDIte]
              have htr' := hρy_run.2.1 uy vy huv_y
              rw [← (hprops_y uy).1, ← (hprops_y uy).2.1, ← (hprops_y vy).2.1, ← (hprops_y uy).2.2.1] at htr'
              exact htr'
            · have huz : u.1 ∈ dpSubNodes AT.tree Tpref z := (hmem_yz u hux).resolve_left huy
              have hvz : v.1 ∈ dpSubNodes AT.tree Tpref z := hchild_in_z (huv ▸ Finset.mem_singleton_self v) huz
              have hvy : v.1 ∉ dpSubNodes AT.tree Tpref y := fun h =>
                Finset.disjoint_left.mp hsub_disj (Finset.mem_inter.mp h).2 (Finset.mem_inter.mp hvz).2
              let uz : {w : V // w ∈ dpSubNodes AT.tree Tpref z} := ⟨u.1, huz⟩
              let vz : {w : V // w ∈ dpSubNodes AT.tree Tpref z} := ⟨v.1, hvz⟩
              have huv_z : (lambdaSubTD AT Tpref hpref z hz_dp lam).tree.children uz = {vz} := by
                have h1' : ((lambdaSubTD AT Tpref hpref z hz_dp lam).tree.children uz).image Subtype.val = {v.1} := by
                  dsimp only [lambdaSubTD]; rw [dpSubTree_children_eq hpref hz_dp uz]
                  have h2' : ((lambdaSubTD AT Tpref hpref x hx lam).tree.children u).image Subtype.val = {v.1} := by
                    rw [huv]; simp
                  dsimp only [lambdaSubTD] at h2'; rw [dpSubTree_children_eq hpref hx u] at h2'; exact h2'
                ext w; constructor
                · intro hw; exact Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp
                    (h1' ▸ Finset.mem_image_of_mem Subtype.val hw)))
                · intro hw; rw [Finset.mem_singleton.mp hw]
                  obtain ⟨w', hw', hval⟩ := Finset.mem_image.mp (h1' ▸ Finset.mem_singleton_self v.1)
                  exact (Subtype.ext hval : w' = vz) ▸ hw'
              simp only [ρ, hux, hvx, huy, hvy, ↓reduceDIte]
              have htr' := hρz_run.2.1 uz vz huv_z
              rw [← (hprops_z uz).1, ← (hprops_z uz).2.1, ← (hprops_z vz).2.1, ← (hprops_z uz).2.2.1] at htr'
              exact htr'
          · intro u v w hne_vw huvw
            by_cases hux : u.1 = x
            · have hu_eq : u = ⟨x, Finset.mem_inter.mpr ⟨hx, AT.tree.self_mem_subtree x⟩⟩ := Subtype.ext hux
              dsimp only [lambdaSubTD] at huvw; rw [hu_eq, hrx_ch] at huvw
              have hpair : ({v, w} : Finset _) = {⟨y, hdp_sub_y⟩, ⟨z, hdp_sub_z⟩} := huvw.symm
              have hvw_cases : (v = ⟨y, hdp_sub_y⟩ ∧ w = ⟨z, hdp_sub_z⟩) ∨
                  (v = ⟨z, hdp_sub_z⟩ ∧ w = ⟨y, hdp_sub_y⟩) := by
                have hv_m : v ∈ ({⟨y, hdp_sub_y⟩, ⟨z, hdp_sub_z⟩} : Finset _) := by rw [← hpair]; simp
                have hw_m : w ∈ ({⟨y, hdp_sub_y⟩, ⟨z, hdp_sub_z⟩} : Finset _) := by rw [← hpair]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv_m hw_m
                rcases hv_m with rfl | rfl <;> rcases hw_m with rfl | rfl
                · exact absurd rfl hne_vw
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl⟩
                · exact absurd rfl hne_vw
              have hy_in_y : y ∈ dpSubNodes AT.tree Tpref y :=
                Finset.mem_inter.mpr ⟨hy_dp, AT.tree.self_mem_subtree y⟩
              rcases hvw_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · left
                rw [hu_eq]
                simp only [ρ, ↓reduceDIte, hne_yx, hne_zx, hy_in_y, hz_not_y,
                  lambdaSubTD_bAdhesion hAT hpref x hx hlam_x, hJ_eq]
                simpa [lambdaSubTD, hx_app] using htr_x
              · right
                rw [hu_eq]
                simp only [ρ, ↓reduceDIte, hne_yx, hne_zx, hy_in_y, hz_not_y,
                  lambdaSubTD_bAdhesion hAT hpref x hx hlam_x, hJ_eq]
                simpa [lambdaSubTD, hx_app] using htr_x
            · have hvx : v.1 ≠ x := fun hEq => by
                have hpar := ((dpSubTree AT.tree Tpref hpref x hx).mem_children_iff).mp
                  (huvw ▸ Finset.mem_insert_self v {w})
                dsimp only [dpSubTree] at hpar; simp [hEq] at hpar
              have hwx : w.1 ≠ x := fun hEq => by
                have hpar := ((dpSubTree AT.tree Tpref hpref x hx).mem_children_iff).mp
                  (huvw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
                dsimp only [dpSubTree] at hpar; simp [hEq] at hpar
              by_cases huy : u.1 ∈ dpSubNodes AT.tree Tpref y
              · have hvy : v.1 ∈ dpSubNodes AT.tree Tpref y :=
                  hchild_in_y (huvw ▸ Finset.mem_insert_self v {w}) huy
                have hwy : w.1 ∈ dpSubNodes AT.tree Tpref y :=
                  hchild_in_y (huvw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)) huy
                let uy : {r : V // r ∈ dpSubNodes AT.tree Tpref y} := ⟨u.1, huy⟩
                let vy : {r : V // r ∈ dpSubNodes AT.tree Tpref y} := ⟨v.1, hvy⟩
                let wy : {r : V // r ∈ dpSubNodes AT.tree Tpref y} := ⟨w.1, hwy⟩
                have huvw_y : (lambdaSubTD AT Tpref hpref y hy_dp lam).tree.children uy = {vy, wy} := by
                  have h1' : ((lambdaSubTD AT Tpref hpref y hy_dp lam).tree.children uy).image Subtype.val =
                      {v.1, w.1} := by
                    dsimp only [lambdaSubTD]; rw [dpSubTree_children_eq hpref hy_dp uy]
                    have h2' : ((lambdaSubTD AT Tpref hpref x hx lam).tree.children u).image Subtype.val =
                        {v.1, w.1} := by rw [huvw]; simp
                    dsimp only [lambdaSubTD] at h2'; rw [dpSubTree_children_eq hpref hx u] at h2'; exact h2'
                  ext r; constructor
                  · intro hr
                    have : r.1 ∈ ({v.1, w.1} : Finset V) := h1' ▸ Finset.mem_image_of_mem Subtype.val hr
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
                    rcases this with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
                  · intro hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                    rcases hr with rfl | rfl
                    · obtain ⟨r', hr', hval⟩ := Finset.mem_image.mp (by rw [h1']; simp : v.1 ∈ _)
                      exact (Subtype.ext hval : r' = vy) ▸ hr'
                    · obtain ⟨r', hr', hval⟩ := Finset.mem_image.mp (by rw [h1']; simp : w.1 ∈ _)
                      exact (Subtype.ext hval : r' = wy) ▸ hr'
                simp only [ρ, hux, hvx, hwx, huy, hvy, hwy, ↓reduceDIte]
                have hne_vywy : vy ≠ wy := fun h => by
                  have hval : vy.1 = wy.1 := congrArg Subtype.val h; exact hne_vw (Subtype.ext hval)
                have htr' := hρy_run.2.2 uy vy wy hne_vywy huvw_y
                rw [← (hprops_y uy).1, ← (hprops_y uy).2.1, ← (hprops_y vy).2.1, ← (hprops_y wy).2.1,
                    ← (hprops_y uy).2.2.1] at htr'
                exact htr'
              · have huz : u.1 ∈ dpSubNodes AT.tree Tpref z := (hmem_yz u hux).resolve_left huy
                have hvz : v.1 ∈ dpSubNodes AT.tree Tpref z :=
                  hchild_in_z (huvw ▸ Finset.mem_insert_self v {w}) huz
                have hwz : w.1 ∈ dpSubNodes AT.tree Tpref z :=
                  hchild_in_z (huvw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)) huz
                have hvy : v.1 ∉ dpSubNodes AT.tree Tpref y := fun h =>
                  Finset.disjoint_left.mp hsub_disj (Finset.mem_inter.mp h).2 (Finset.mem_inter.mp hvz).2
                have hwy : w.1 ∉ dpSubNodes AT.tree Tpref y := fun h =>
                  Finset.disjoint_left.mp hsub_disj (Finset.mem_inter.mp h).2 (Finset.mem_inter.mp hwz).2
                let uz : {r : V // r ∈ dpSubNodes AT.tree Tpref z} := ⟨u.1, huz⟩
                let vz : {r : V // r ∈ dpSubNodes AT.tree Tpref z} := ⟨v.1, hvz⟩
                let wz : {r : V // r ∈ dpSubNodes AT.tree Tpref z} := ⟨w.1, hwz⟩
                have huvw_z : (lambdaSubTD AT Tpref hpref z hz_dp lam).tree.children uz = {vz, wz} := by
                  have h1' : ((lambdaSubTD AT Tpref hpref z hz_dp lam).tree.children uz).image Subtype.val =
                      {v.1, w.1} := by
                    dsimp only [lambdaSubTD]; rw [dpSubTree_children_eq hpref hz_dp uz]
                    have h2' : ((lambdaSubTD AT Tpref hpref x hx lam).tree.children u).image Subtype.val =
                        {v.1, w.1} := by rw [huvw]; simp
                    dsimp only [lambdaSubTD] at h2'; rw [dpSubTree_children_eq hpref hx u] at h2'; exact h2'
                  ext r; constructor
                  · intro hr
                    have : r.1 ∈ ({v.1, w.1} : Finset V) := h1' ▸ Finset.mem_image_of_mem Subtype.val hr
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
                    rcases this with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
                  · intro hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                    rcases hr with rfl | rfl
                    · obtain ⟨r', hr', hval⟩ := Finset.mem_image.mp (by rw [h1']; simp : v.1 ∈ _)
                      exact (Subtype.ext hval : r' = vz) ▸ hr'
                    · obtain ⟨r', hr', hval⟩ := Finset.mem_image.mp (by rw [h1']; simp : w.1 ∈ _)
                      exact (Subtype.ext hval : r' = wz) ▸ hr'
                simp only [ρ, hux, hvx, hwx, huy, hvy, hwy, ↓reduceDIte]
                have hne_vzwz : vz ≠ wz := fun h => by
                  have hval : vz.1 = wz.1 := congrArg Subtype.val h; exact hne_vw (Subtype.ext hval)
                have htr' := hρz_run.2.2 uz vz wz hne_vzwz huvw_z
                rw [← (hprops_z uz).1, ← (hprops_z uz).2.1, ← (hprops_z vz).2.1, ← (hprops_z wz).2.1,
                    ← (hprops_z uz).2.2.1] at htr'
                exact htr'
        refine ⟨hlam_x, ⟨ρ, hρ_run, by simpa [ρ] using hiso⟩, hW_x, ?_, ?_⟩
        · unfold lambdaSize; rw [happ_eq, Finset.sum_union happ_disj]
          exact (congrArg₂ (· + ·) hsy_eq hsz_eq).trans hs_eq
        · unfold lambdaDepthSub; rw [happ_eq, Finset.sum_union happ_disj]
          exact (congrArg₂ (· + ·) hdy_eq hdz_eq).trans hd_eq

/-- **Root optimality of traced-back `lam` (`[Dyn2023, Lemma 4.23, Step 1]`):**
Any globally consistent traceback `sel, lam` rooted at the DP-optimal accepting root entry
produces `X = lambdaVerts AT Tpref lam` which is a `d_T`-minimal `c`-small `k`-closure of
`AT.bags Tpref` with `lambdaGraph AT Tpref lam = torso G VG X`. -/
theorem zetaTrace_root_optimal {V : Type*} [Fintype V] [DecidableEq V]
    {c k ℓ : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG) (hbin : AT.tree.IsBinary)
    (hW : AT.WidthAtMost ℓ) {Tpref : Finset V} (hpref : AT.tree.IsPrefix Tpref)
    (hne : Tpref.Nonempty)
    {sel : V → ZetaEntry (2 * k + 1) (c + ℓ)} {lam : V → ℕ × FinGraph}
    (htr : ∀ w ∈ dpNodes AT.tree Tpref,
      TraceChoiceAt AT Tpref
        ((closureAutomaton c ℓ).run (closureAutomaton_isSymmetric c ℓ)
          (BoundariedTD.ofAnnotatedTD AT) (ofAnnotatedTD_isBoundariedTD hAT) hbin)
        sel lam w)
    (hroot_val : zetaDPIso c k ℓ AT hbin Tpref
      ((closureAutomaton c ℓ).run (closureAutomaton_isSymmetric c ℓ)
        (BoundariedTD.ofAnnotatedTD AT) (ofAnnotatedTD_isBoundariedTD hAT) hbin)
      AT.tree.root (sel AT.tree.root).2.2.2 (sel AT.tree.root).2.2.1 =
        dpVal (sel AT.tree.root).1 (sel AT.tree.root).2.1)
    (hroot_empty : BKCharIso (sel AT.tree.root).2.2.2 (emptyBKState (2 * k + 1) (c + ℓ))) :
    IsLambdaOn c AT hAT (AT.tree.appendices Tpref) lam ∧
    TreewidthAtMost (lambdaGraph AT Tpref lam) (lambdaVerts AT Tpref lam) (2 * k + 1) ∧
    (∀ u v, (lambdaGraph AT Tpref lam).Adj u v ↔ (torso G VG (lambdaVerts AT Tpref lam)).Adj u v) ∧
    IsWeightMinimal G VG AT.toRootedTD Tpref k c
      (fun v => (AT.toRootedTD.depthFun hAT.1 v : ℤ)) (lambdaVerts AT Tpref lam) := by
  wr_set repMap := (closureAutomaton c ℓ).run (closureAutomaton_isSymmetric c ℓ)
    (BoundariedTD.ofAnnotatedTD AT) (ofAnnotatedTD_isBoundariedTD hAT) hbin
  have hrepMap : ∀ a ∈ AT.tree.appendices Tpref,
      repMap a = reps c
        ((BoundariedTD.ofAnnotatedTD AT).inducedBG (ofAnnotatedTD_isBoundariedTD hAT) a)
        ((BoundariedTD.ofAnnotatedTD AT).inducedSubTD a)
        ((BoundariedTD.ofAnnotatedTD AT).inducedSubTD_isBoundariedTD (ofAnnotatedTD_isBoundariedTD hAT) a) :=
    fun a _ => lemma_A_4 c ℓ (BoundariedTD.ofAnnotatedTD AT) (ofAnnotatedTD_isBoundariedTD hAT) hbin a
  have hr_dp : AT.tree.root ∈ dpNodes AT.tree Tpref :=
    Finset.mem_union_left _ (AT.tree.root_mem_of_isPrefix_nonempty hpref hne)
  have hadh_r : AT.adhesion AT.tree.root = ∅ := by
    unfold RootedTD.adhesion; rw [AT.tree.parent_root]
  obtain ⟨hlam_sub, ⟨ρ, hρ_run, hρ_iso⟩, hWr, hsr, hdr⟩ :=
    zetaTrace_sub_achievable hAT hbin hpref hrepMap AT.tree.root hr_dp
      (fun w hw => htr w (Finset.mem_inter.mp hw).1)
  have hlam : IsLambdaOn c AT hAT (AT.tree.appendices Tpref) lam := appSub_root AT Tpref ▸ hlam_sub
  have hρ_empty : ρ ⟨AT.tree.root, Finset.mem_inter.mpr ⟨hr_dp, AT.tree.self_mem_subtree AT.tree.root⟩⟩ =
      emptyBKState (2 * k + 1) (c + ℓ) :=
    bkCharIso_empty_iff.mp (bkCharIso_trans hρ_iso hroot_empty)
  have htw : TreewidthAtMost (lambdaGraph AT Tpref lam) (lambdaVerts AT Tpref lam) (2 * k + 1) := by
    have hacc := lemma_A_3 (2 * k + 1) (c + ℓ)
      (lambdaSubTD AT Tpref hpref AT.tree.root hr_dp lam)
      (lambdaSubTD_isBoundariedTD hAT hpref AT.tree.root hr_dp hlam_sub)
      (dpSubTree_isBinary hpref hbin AT.tree.root hr_dp)
      (lambdaSubTD_widthAtMost hAT hW hpref AT.tree.root hr_dp hlam_sub)
      hadh_r
    have hBG_eq_verts : (lambdaSubBG AT Tpref AT.tree.root lam
        (adhesion_subset_lambdaSubBG_verts hAT hpref hr_dp hlam_sub)).verts = lambdaVerts AT Tpref lam := by
      simp [lambdaSubBG, lambdaVerts, prefSub_root, appSub_root]
    have hBG_eq_G : (lambdaSubBG AT Tpref AT.tree.root lam
        (adhesion_subset_lambdaSubBG_verts hAT hpref hr_dp hlam_sub)).G = lambdaGraph AT Tpref lam := by
      ext u v; simp [lambdaSubBG, lambdaGraph, prefSub_root, appSub_root, hadh_r]
    rw [hBG_eq_verts, hBG_eq_G] at hacc
    exact hacc.mp ⟨ρ, hρ_run, hρ_empty⟩
  have hW_eq_empty : (sel AT.tree.root).2.2.1 = ∅ := by
    rw [← hWr]; unfold lambdaBndEdges; rw [hadh_r]; simp [pairFinset]
  have hval_dp : zetaDP c k ℓ AT hbin Tpref repMap AT.tree.root
      (emptyBKState (2 * k + 1) (c + ℓ)) ∅ = dpVal (sel AT.tree.root).1 (sel AT.tree.root).2.1 := by
    rw [← zetaDPIso_root_eq_zetaDP,
        ← zetaDPIso_iso_inv c k ℓ AT hbin Tpref repMap AT.tree.root _ _ ∅ hroot_empty,
        ← hW_eq_empty]
    exact hroot_val
  have hcorr := zetaDP_correct hAT hbin hpref hrepMap AT.tree.root hr_dp
    (emptyBKState (2 * k + 1) (c + ℓ)) ∅
  have hmin : ∀ lam' : V → ℕ × FinGraph,
      IsLambdaOn c AT hAT (AT.tree.appendices Tpref) lam' →
      TreewidthAtMost (lambdaGraph AT Tpref lam') (lambdaVerts AT Tpref lam') (2 * k + 1) →
      lambdaSize AT (AT.tree.appendices Tpref) lam < lambdaSize AT (AT.tree.appendices Tpref) lam' ∨
      (lambdaSize AT (AT.tree.appendices Tpref) lam = lambdaSize AT (AT.tree.appendices Tpref) lam' ∧
        lambdaDepth AT Tpref lam ≤ lambdaDepth AT Tpref lam') := by
    intro lam' hlam' htw'
    have hlam'_sub : IsLambdaOn c AT hAT (appSub AT.tree Tpref AT.tree.root) lam' := by
      rwa [appSub_root]
    have hacc' := lemma_A_3 (2 * k + 1) (c + ℓ)
      (lambdaSubTD AT Tpref hpref AT.tree.root hr_dp lam')
      (lambdaSubTD_isBoundariedTD hAT hpref AT.tree.root hr_dp hlam'_sub)
      (dpSubTree_isBinary hpref hbin AT.tree.root hr_dp)
      (lambdaSubTD_widthAtMost hAT hW hpref AT.tree.root hr_dp hlam'_sub)
      hadh_r
    have hBG_eq_verts : (lambdaSubBG AT Tpref AT.tree.root lam'
        (adhesion_subset_lambdaSubBG_verts hAT hpref hr_dp hlam'_sub)).verts = lambdaVerts AT Tpref lam' := by
      simp [lambdaSubBG, lambdaVerts, prefSub_root, appSub_root]
    have hBG_eq_G : (lambdaSubBG AT Tpref AT.tree.root lam'
        (adhesion_subset_lambdaSubBG_verts hAT hpref hr_dp hlam'_sub)).G = lambdaGraph AT Tpref lam' := by
      ext u v; simp [lambdaSubBG, lambdaGraph, prefSub_root, appSub_root, hadh_r]
    rw [hBG_eq_verts, hBG_eq_G] at hacc'
    have hach' : AchievableAt AT hAT Tpref hpref AT.tree.root hr_dp
        (emptyBKState (2 * k + 1) (c + ℓ)) ∅
        (lambdaSize AT (AT.tree.appendices Tpref) lam') (lambdaDepth AT Tpref lam') :=
      ⟨lam', hlam'_sub, hacc'.mpr htw',
        by unfold lambdaBndEdges; rw [hadh_r]; simp [pairFinset],
        by rw [appSub_root], by rw [lambdaDepthSub_root]⟩
    have hle := hcorr.1 _ _ hach'
    have hsr' : lambdaSize AT (AT.tree.appendices Tpref) lam = (sel AT.tree.root).1 := appSub_root AT Tpref ▸ hsr
    have hdr' : lambdaDepth AT Tpref lam = (sel AT.tree.root).2.1 := lambdaDepthSub_root AT Tpref lam ▸ hdr
    rw [hval_dp, ← hsr', ← hdr', dpVal_le_dpVal_iff] at hle
    exact hle
  exact ⟨hlam, htw, (lambda_props hAT hpref hne hlam).2.2.2.2.1,
    (claim_A_7 (c := c) (k := k) hAT hpref hne).1 lam hlam htw hmin⟩

end ZetaTraceMath

end MinorDecomp.Dyn

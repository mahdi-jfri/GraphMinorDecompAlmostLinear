module

public import MinorDecomp.Dyn.WramRefineDriverCoreMath
import MinorDecomp.Wram.FastArithHook

/-!
# The cost of `refRefineCore`

`refRefineCore` gets `K * d.credits` credits: `K` times the work `d.unit` of one node, times the
potential of `D` plus the work `refRefineWork`. Its post gives back `K * d.unit` times the
potential of the new decomposition `D'`. The back of `refRefine` shows that the explored part
`F'` of the closure `X` outside `W` has at most as many nodes as the drop of the potential plus
the slack (`RefBackOut.explored_le`). So the four stages have
`K * d.unit * (|F'| + |W| + 1)` credits.

Each stage costs at most a constant times `d.unit * (|F'| + |W| + 1)`.

* The front works for each node of `W` (`refFrontCost_le`).
* The middle works for each node of the lean decomposition of the torso of `X`, which has at most
  `14 M (|X| + 1)` nodes with `|X| ≤ 3 |W| Mv`, and for each node that the search reaches. These
  are explored or blockages, so at most `2 |F'| + |W| + 1` (`refReach_card_le`,
  `refMidCost_le`).
* The back works for each node of `W`, of `EV` and of the expansion `D_X` (`refBackCost_le`).

The constant is `refCoreK`, and the result that `refRefineCore_meets` uses is
`refCore_cost_le`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD MinorDecomp MinorDecomp.Mso

section RefCoreCost

/-- The constant of the cost of `refRefineCore`, for the constants `Kf` and `Km` of the front and
the middle, `Kg` of the graft, and `K₁` and `K₂` of the two rebuilds. -/
def refCoreK (Kf Km Kg K₁ K₂ : ℕ) : ℕ :=
  40 * (Kf + Km + Kg + K₁ + K₂) + 2000

/-! ## The nodes that the search reaches -/

/-- The search reaches the explored nodes outside `W` and the blockages. There are at most
`|F| + 1` blockages for the exploration `F` (`card_blockages_le`), and `F` has at most
`|F \ W| + |W|` nodes. -/
lemma refReach_card_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph ℕ}
    {VG X : Finset ℕ} {D : RootedTD V} {T : Finset V} (hbin : D.tree.IsBinary)
    (hpref : D.tree.IsPrefix T) (hne : T.Nonempty) :
    ((exploration G VG D T X \ T) ∪ blockages G VG D T X).card ≤
        2 * (exploration G VG D T X \ T).card + T.card + 1 ∧
      (blockages G VG D T X).card ≤ (exploration G VG D T X \ T).card + T.card + 1 := by
  have h1 := card_blockages_le (G := G) (VG := VG) hbin hpref hne X
  have h2 : (exploration G VG D T X).card ≤ (exploration G VG D T X \ T).card + T.card :=
    Finset.card_le_card_sdiff_add_card
  have h3 := Finset.card_union_le (exploration G VG D T X \ T) (blockages G VG D T X)
  wr_omega

/-- The lists `EV` and `BV` of the graft, and the set of the nodes that the search reaches, have
at most `2 |F'| + |W| + 1`, `|F'| + |W| + 1` and `2 |F'| + |W| + 1` elements, for the explored part
`F'` outside `W` (`refReach_card_le`). -/
lemma refGraftPre_card_le {g : RefGraftIn} (hp : RefGraftPre g) :
    g.EV.length ≤ 2 * (exploration g.G (Finset.range g.n) g.D.toRootedTD g.W.toFinset g.X \
        g.W.toFinset).card + g.W.length + 1 ∧
      g.BV.length ≤ (exploration g.G (Finset.range g.n) g.D.toRootedTD g.W.toFinset g.X \
        g.W.toFinset).card + g.W.length + 1 ∧
      (refDfsReach g.G (Finset.range g.n) g.X g.D g.W.toFinset).card ≤
        2 * (exploration g.G (Finset.range g.n) g.D.toRootedTD g.W.toFinset g.X \
          g.W.toFinset).card + g.W.length + 1 := by
  obtain ⟨h1, h2⟩ := refReach_card_le (G := g.G) (VG := Finset.range g.n) (X := g.X) hp.isBin
    hp.pref.isPrefix hp.W_ne
  have hWc : g.W.toFinset.card = g.W.length := List.toFinset_card_of_nodup hp.pref.nodup
  have hEV : g.EV.toFinset = (exploration g.G (Finset.range g.n) g.D.toRootedTD g.W.toFinset g.X \
      g.W.toFinset) ∪ blockages g.G (Finset.range g.n) g.D.toRootedTD g.W.toFinset g.X := by
    ext y
    rw [List.mem_toFinset]
    exact hp.EV_mem y
  have hBV : g.BV.toFinset = blockages g.G (Finset.range g.n) g.D.toRootedTD g.W.toFinset g.X := by
    ext y
    rw [List.mem_toFinset]
    exact hp.BV_mem y
  rw [← List.toFinset_card_of_nodup hp.EV_nodup, ← List.toFinset_card_of_nodup hp.BV_nodup, hEV,
    hBV, refDfsReach_eq]
  wr_omega

/-! ## The work of one node -/

/-- The work of one node, as the size factor times the work of the stages on one node. -/
lemma RefRefineIn.unit_eq (d : RefRefineIn) :
    d.unit = refRefineSizeFactor d.M d.k *
      refRefineNodeWork d.k (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates := by
  unfold RefRefineIn.unit refRefineUnit
  rfl

/-- The size factor, with `2 ^ B` for `B = dynBagCap k` and `L = 9 (2k + 1) + 9 = dynEllAut k`. -/
lemma refSizeFactor_eq (M k : ℕ) :
    refRefineSizeFactor M k = 4 * 2 ^ dynBagCap k *
      ((M + 1) * (refFrontMv k + 1) ^ 2 * (dynEllAut k + 2) ^ 2 * dynEllAut k ^ 2) := by
  unfold refRefineSizeFactor refFrontMv
  have hL : 9 * (2 * k + 1) + 9 = dynEllAut k := by unfold dynEllAut leanDynWidth; ring
  rw [hL, pow_add, show dynBagCap k + 1 = dynEllAut k + 2 from rfl]
  ring

/-- The parts of the size factor that the stages use are at most the work of one node. -/
lemma refSizeFactor_parts_le (M k Q : ℕ) :
    (M + 1) * (refFrontMv k + 1) ^ 2 * (dynEllAut k + 2) ^ 2 * dynEllAut k ^ 2 ≤
        refRefineSizeFactor M k * refRefineNodeWork k Q ∧
      1 ≤ refRefineNodeWork k Q ∧ refRefineNodeWork k Q ≤
        refRefineSizeFactor M k * refRefineNodeWork k Q ∧
      1 ≤ refRefineSizeFactor M k * refRefineNodeWork k Q := by
  have hN : 1 ≤ refRefineNodeWork k Q := by unfold refRefineNodeWork; dsimp only; wr_omega
  have hS : 1 ≤ refRefineSizeFactor M k := by
    unfold refRefineSizeFactor
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨?_, hN, Nat.le_mul_of_pos_left _ hS, Nat.mul_le_mul hS hN⟩
  rw [refSizeFactor_eq, Nat.mul_assoc]
  exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) (Nat.le_mul_of_pos_right _ hN)

/-! ## The front -/

/-- An arithmetic step of `refFrontCost_le`: the closure phase does the work of one node for
each node of `W`. -/
lemma refFront_closure_arith (w a b c t p e f : ℕ) :
    w * (a + b) + c + t + 1 ≤ (a + b + c + t + p + e + f + 1) * (w + 1) := by
  ring_nf
  wr_omega

/-- The front costs at most `32` times the work of one node, for each node of `W` and one more. -/
lemma refFrontCost_le (dF : RefClosurePhaseIn) (Q : ℕ) :
    refFrontCost dF ≤
      32 * (refRefineSizeFactor dF.M dF.k * refRefineNodeWork dF.k Q * (dF.Wl.length + 1)) := by
  obtain ⟨hX, -, hN, -⟩ := refSizeFactor_parts_le dF.M dF.k Q
  have hcl : refClosurePhaseCost dF ≤ refRefineNodeWork dF.k Q * (dF.Wl.length + 1) := by
    unfold refClosurePhaseCost refRefineNodeWork
    exact refFront_closure_arith _ _ _ _ _ _ _ _
  have hL1 : 1 ≤ dynEllAut dF.k := by unfold dynEllAut; wr_omega
  have htor : refFrontTorsoCost dF.M dF.k dF.Wl.length ≤ 28 * ((dF.M + 1) *
      (refFrontMv dF.k + 1) ^ 2 * (dynEllAut dF.k + 2) ^ 2 * dynEllAut dF.k ^ 2 *
        (dF.Wl.length + 1)) := by
    unfold refFrontTorsoCost
    have hT := refTorsoPhaseWords_le (M := dF.M) (w := 2 * dF.k + 1)
      (nX := 3 * dF.Wl.length * refFrontMv dF.k)
      (capRaw := 3 * dF.Wl.length * (refFrontMv dF.k * refFrontMv dF.k))
      (ell := dynEllAut dF.k) (by unfold dynEllAut leanDynWidth; ring)
    generalize refTorsoPhaseWords dF.M (2 * dF.k + 1) (3 * dF.Wl.length * refFrontMv dF.k)
      (3 * dF.Wl.length * (refFrontMv dF.k * refFrontMv dF.k)) = t at hT ⊢
    generalize refFrontMv dF.k = Mv at hT ⊢
    generalize dynEllAut dF.k = L at hL1 hT ⊢
    generalize dF.Wl.length = w at hT ⊢
    generalize dF.M = M at hT ⊢
    have h2 : 3 * w * (Mv * Mv + 1) + (M + 1) * (8 * (L * L)) *
        (3 * w * (Mv * Mv) + 3 * w * Mv + 2) + 1 ≤
        28 * ((M + 1) * (Mv + 1) ^ 2 * (L + 2) ^ 2 * L ^ 2 * (w + 1)) := by
      have hM1 : 1 ≤ M + 1 := Nat.succ_pos M
      have hMv1 : Mv * Mv + 1 ≤ (Mv + 1) ^ 2 := Nat.le.intro (k := 2 * Mv) (by ring)
      have hL2 : 1 ≤ (L + 2) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
      have hLL : 1 ≤ L ^ 2 := Nat.pow_pos hL1
      have hLsq : L * L = L ^ 2 := (sq L).symm
      have hU_ge1 : 1 ≤ (M + 1) * (Mv + 1) ^ 2 * (L + 2) ^ 2 * L ^ 2 * (w + 1) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM1 (Nat.pow_pos (Nat.succ_pos Mv))) hL2) hLL) (Nat.succ_pos w)
      have ha : 3 * w * (Mv * Mv + 1) ≤
          3 * ((M + 1) * (Mv + 1) ^ 2 * (L + 2) ^ 2 * L ^ 2 * (w + 1)) := by
        calc 3 * w * (Mv * Mv + 1)
            = 3 * ((Mv * Mv + 1) * w) := by rw [Nat.mul_assoc, Nat.mul_comm w]
          _ ≤ 3 * ((Mv + 1) ^ 2 * (w + 1)) :=
              Nat.mul_le_mul_left 3 (Nat.mul_le_mul hMv1 (Nat.le_succ w))
          _ ≤ 3 * ((M + 1) * (Mv + 1) ^ 2 * (L + 2) ^ 2 * L ^ 2 * (w + 1)) := by
              refine Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right (w + 1) ?_)
              exact le_trans (Nat.le_mul_of_pos_left _ hM1)
                (Nat.le_mul_of_pos_right _ (Nat.mul_pos hL2 hLL) |>.trans_eq (Nat.mul_assoc _ _ _).symm)
      have hmid : 3 * w * (Mv * Mv) + 3 * w * Mv + 2 ≤ 3 * ((Mv + 1) ^ 2 * (w + 1)) := by
        have : Mv * Mv + Mv ≤ (Mv + 1) ^ 2 := Nat.le.intro (k := Mv + 1) (by ring)
        have h1 : 3 * w * (Mv * Mv) + 3 * w * Mv ≤ 3 * w * (Mv + 1) ^ 2 := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ this
        have h2' : 2 ≤ 3 * (Mv + 1) ^ 2 := Nat.le.intro (k := 3 * Mv ^ 2 + 6 * Mv + 1) (by ring)
        have h3' : 3 * ((Mv + 1) ^ 2 * (w + 1)) = 3 * w * (Mv + 1) ^ 2 + 3 * (Mv + 1) ^ 2 := by
          ring
        wr_omega
      have hb : (M + 1) * (8 * (L * L)) * (3 * w * (Mv * Mv) + 3 * w * Mv + 2) ≤
          24 * ((M + 1) * (Mv + 1) ^ 2 * (L + 2) ^ 2 * L ^ 2 * (w + 1)) := by
        calc (M + 1) * (8 * (L * L)) * (3 * w * (Mv * Mv) + 3 * w * Mv + 2)
            ≤ (M + 1) * (8 * L ^ 2) * (3 * ((Mv + 1) ^ 2 * (w + 1))) := by
              rw [hLsq]; exact Nat.mul_le_mul_left _ hmid
          _ = 24 * ((M + 1) * (Mv + 1) ^ 2 * L ^ 2 * (w + 1)) := by
              have : (M + 1) * (8 * L ^ 2) * (3 * ((Mv + 1) ^ 2 * (w + 1))) =
                  24 * ((M + 1) * (Mv + 1) ^ 2 * L ^ 2 * (w + 1)) := by ring
              exact this
          _ ≤ 24 * ((M + 1) * (Mv + 1) ^ 2 * (L + 2) ^ 2 * L ^ 2 * (w + 1)) := by
              refine Nat.mul_le_mul_left 24 (Nat.mul_le_mul_right (w + 1) (Nat.mul_le_mul_right (L ^ 2) ?_))
              exact Nat.le_mul_of_pos_right _ hL2
      wr_omega
    wr_omega
  have hpref : refFrontPrefCost dF.k dF.Wl.length ≤ 3 * ((dF.M + 1) *
      (refFrontMv dF.k + 1) ^ 2 * (dynEllAut dF.k + 2) ^ 2 * dynEllAut dF.k ^ 2 *
        (dF.Wl.length + 1)) := by
    unfold refFrontPrefCost
    rw [show 9 * (2 * dF.k + 1) + 9 = dynEllAut dF.k by unfold dynEllAut leanDynWidth; ring]
    generalize refFrontMv dF.k = Mv
    generalize dynEllAut dF.k = L at hL1 ⊢
    generalize dF.Wl.length = w
    generalize dF.M = M
    have hLpoly : (L + 1) * ((L + 1) * (L + 1) + 1) + 1 ≤ 3 * ((L + 2) ^ 2 * L ^ 2) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL1
      exact Nat.le.intro (k := 3 * m ^ 4 + 23 * m ^ 3 + 60 * m ^ 2 + 59 * m + 16) (by ring)
    have h1 : 1 ≤ (L + 2) ^ 2 * L ^ 2 :=
      Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos hL1)
    have hbase : w * ((L + 1) * ((L + 1) * (L + 1) + 1) + 1) + 1 ≤
        3 * ((L + 2) ^ 2 * L ^ 2 * (w + 1)) := by
      calc w * ((L + 1) * ((L + 1) * (L + 1) + 1) + 1) + 1
          ≤ w * (3 * ((L + 2) ^ 2 * L ^ 2)) + 3 * ((L + 2) ^ 2 * L ^ 2) :=
            Nat.add_le_add (Nat.mul_le_mul_left w hLpoly) (by wr_omega)
        _ = 3 * ((L + 2) ^ 2 * L ^ 2 * (w + 1)) := by ring
    refine le_trans hbase (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right (w + 1) ?_))
    have hA : 1 ≤ (M + 1) * (Mv + 1) ^ 2 := Nat.mul_pos (Nat.succ_pos M) (Nat.pow_pos (Nat.succ_pos Mv))
    calc (L + 2) ^ 2 * L ^ 2
        ≤ (M + 1) * (Mv + 1) ^ 2 * ((L + 2) ^ 2 * L ^ 2) := Nat.le_mul_of_pos_left _ hA
      _ = (M + 1) * (Mv + 1) ^ 2 * (L + 2) ^ 2 * L ^ 2 := (Nat.mul_assoc _ _ _).symm
  have e1 := Nat.mul_le_mul_right (dF.Wl.length + 1) hX
  have e2 := Nat.mul_le_mul_right (dF.Wl.length + 1) hN
  unfold refFrontCost
  wr_omega

/-! ## The middle -/

/-- The nodes of the lean decomposition of the torso: at most `14 M (|X| + 1)` with
`|X| ≤ 3 |W| Mv`, so at most `42 (M + 1) (Mv + 1) (|W| + 1)`. -/
lemma refMs_le_unit {M Mv ms w x : ℕ} (hms : ms ≤ 14 * M * (x + 1)) (hx : x ≤ 3 * w * Mv) :
    ms ≤ 42 * ((M + 1) * (Mv + 1) * (w + 1)) := by
  have h1 : 14 * M * (x + 1) ≤ 14 * M * (3 * w * Mv + 1) := Nat.mul_le_mul_left _ (by wr_omega)
  have h2 : 14 * M * (3 * w * Mv + 1) ≤ 42 * ((M + 1) * (Mv + 1) * (w + 1)) := by
    ring_nf
    wr_omega
  wr_omega

/-- An arithmetic step of `refMidCost_le`: the expansion works on `2 ^ B` nodes of `D_X` for each
of the `ms ≤ 42 A t` nodes of the lean decomposition, with `A = (M + 1) (Mv + 1)`. -/
lemma refMid_expand_arith {M Mv L P P1 t ms : ℕ} (hL : 1 ≤ L) (hP : 1 ≤ P) (_ht : 1 ≤ t)
    (hP1 : P1 ≤ P) (hms : ms ≤ 42 * ((M + 1) * (Mv + 1) * t)) :
    ms * (L * L + 1) + ms * (P1 * (L + 1) + 1) + 1 ≤
      11 * (4 * P * ((M + 1) * (Mv + 1) ^ 2 * (L + 2) ^ 2 * L ^ 2) * t) + 1 := by
  rw [show (M + 1) * (Mv + 1) ^ 2 * (L + 2) ^ 2 * L ^ 2 =
    (M + 1) * (Mv + 1) * (Mv + 1) * (L + 2) ^ 2 * L ^ 2 by ring]
  have hA : 1 ≤ (M + 1) * (Mv + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  generalize (M + 1) * (Mv + 1) = A at hA hms ⊢
  have ha : 1 ≤ Mv + 1 := by wr_omega
  generalize Mv + 1 = a at ha ⊢
  have h1 : ms * (L * L + 1) + ms * (P1 * (L + 1) + 1) ≤
      42 * (A * t) * (L * L + 1) + 42 * (A * t) * (P * (L + 1) + 1) := by
    gcongr
  have hLpoly : L * L + L + 3 ≤ (L + 2) ^ 2 * L ^ 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
    exact Nat.le.intro (k := m ^ 4 + 8 * m ^ 3 + 21 * m ^ 2 + 21 * m + 4) (by ring)
  have hstep : 42 * (L * L + 1) + 42 * (P * (L + 1) + 1) ≤ 44 * (P * ((L + 2) ^ 2 * L ^ 2)) := by
    have hA1 : L * L + 1 ≤ P * (L * L + 1) := Nat.le_mul_of_pos_left _ hP
    have hA2 : P * (L + 1) + 1 ≤ P * (L + 2) := by
      have : P * (L + 2) = P * (L + 1) + P := by rw [show L + 2 = (L + 1) + 1 from rfl, Nat.mul_add, Nat.mul_one]
      wr_omega
    have hsum : (L * L + 1) + (P * (L + 1) + 1) ≤ P * (L * L + L + 3) := by
      have : P * (L * L + L + 3) = P * (L * L + 1) + P * (L + 2) := by
        rw [← Nat.mul_add]; congr 1; wr_omega
      wr_omega
    calc 42 * (L * L + 1) + 42 * (P * (L + 1) + 1)
        = 42 * ((L * L + 1) + (P * (L + 1) + 1)) := (Nat.mul_add _ _ _).symm
      _ ≤ 42 * (P * (L * L + L + 3)) := Nat.mul_le_mul_left 42 hsum
      _ ≤ 44 * (P * ((L + 2) ^ 2 * L ^ 2)) :=
          Nat.mul_le_mul (by decide) (Nat.mul_le_mul_left P hLpoly)
  have h2 : 42 * (A * t) * (L * L + 1) + 42 * (A * t) * (P * (L + 1) + 1) ≤
      11 * (4 * P * (A * a * (L + 2) ^ 2 * L ^ 2) * t) := by
    calc 42 * (A * t) * (L * L + 1) + 42 * (A * t) * (P * (L + 1) + 1)
        = (A * t) * (42 * (L * L + 1) + 42 * (P * (L + 1) + 1)) := by ring
      _ ≤ (A * t) * (44 * (P * ((L + 2) ^ 2 * L ^ 2))) := Nat.mul_le_mul_left _ hstep
      _ ≤ (A * t) * (44 * (P * (a * ((L + 2) ^ 2 * L ^ 2)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.le_mul_of_pos_left _ ha)))
      _ = 11 * (4 * P * (A * a * (L + 2) ^ 2 * L ^ 2) * t) := by ring
  wr_omega

/-- The middle costs at most `17` times the work of one node, for each node of `W` and of the
explored part `F'` and one more. -/
lemma refMidCost_le (dM : RefMidIn) (Q : ℕ) {w F x : ℕ} (hbs : dM.bs = dynEllAut dM.d.k)
    (hA : dM.A.length ≤ 2 * w)
    (hr : (refDfsReach dM.d.s.adj (Finset.range dM.d.s.n)
      (lambdaVerts dM.d.D dM.d.Wl.toFinset dM.lam) dM.d.D dM.d.Wl.toFinset).card ≤ 2 * F + w + 1)
    (hms : dM.ms ≤ 14 * dM.d.M * (x + 1)) (hx : x ≤ 3 * w * refFrontMv dM.d.k) :
    refMidCost dM ≤
      17 * (refRefineSizeFactor dM.d.M dM.d.k * refRefineNodeWork dM.d.k Q * (F + w + 1)) := by
  obtain ⟨-, hN1, hN, hU1⟩ := refSizeFactor_parts_le dM.d.M dM.d.k Q
  have hpc : refComputeProfCost (leanSmallClosureC dM.d.k) (dynEllAut dM.d.k) ≤
      refRefineNodeWork dM.d.k Q := by
    unfold refRefineNodeWork
    dsimp only
    wr_omega
  -- The expansion: each node of the lean decomposition has `2 ^ B` nodes in `D_X`.
  have hexp : refMidExpandCost dM ≤
      11 * (refRefineSizeFactor dM.d.M dM.d.k * (w + 1)) + 1 := by
    unfold refMidExpandCost
    rw [hbs, refSizeFactor_eq, show dynBagCap dM.d.k = dynEllAut dM.d.k + 1 from rfl]
    exact refMid_expand_arith (by unfold dynEllAut; wr_omega) Nat.one_le_two_pow (by wr_omega)
      (Nat.sub_le _ _) (refMs_le_unit hms hx)
  -- The search: the work of one node for each node that it reaches, and the appendices.
  have hdfs : refMidDfsCost dM ≤ 2 * (refRefineNodeWork dM.d.k Q * (F + w + 1)) + 3 * w + 1 := by
    unfold refMidDfsCost
    have h1 := Nat.mul_le_mul hr hpc
    have h2 : (2 * F + w + 1) * refRefineNodeWork dM.d.k Q ≤
        2 * (refRefineNodeWork dM.d.k Q * (F + w + 1)) := by
      rw [show 2 * (refRefineNodeWork dM.d.k Q * (F + w + 1)) =
        (2 * F + 2 * w + 2) * refRefineNodeWork dM.d.k Q by ring]
      exact Nat.mul_le_mul_right _ (by wr_omega)
    wr_omega
  -- The two parts together.
  generalize refRefineSizeFactor dM.d.M dM.d.k = S at hN hU1 hexp ⊢
  generalize refRefineNodeWork dM.d.k Q = N at hN1 hN hU1 hdfs ⊢
  have e1 : S * (w + 1) ≤ S * N * (F + w + 1) :=
    Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hN1) (by wr_omega)
  have e2 : N * (F + w + 1) ≤ S * N * (F + w + 1) := Nat.mul_le_mul_right _ hN
  have e3 : F + w + 1 ≤ S * N * (F + w + 1) := Nat.le_mul_of_pos_left _ hU1
  unfold refMidCost
  wr_omega

/-! ## The back -/

/-- An arithmetic step of `refBackCost_le`: the graft works on the nodes of `W`, of `EV` and of
`D_X`, with `(B + 1) (B² + 1)` steps for each. -/
lemma refBack_graft_arith {M Mv L P w F e mX ms : ℕ} (hL : 1 ≤ L) (hP : 1 ≤ P)
    (he : e ≤ 2 * F + w + 1) (hmX : mX ≤ (P + 1) * ms)
    (hms : ms ≤ 42 * ((M + 1) * (Mv + 1) * (w + 1))) :
    (w + e + mX) * ((L + 1 + 1) * ((L + 1) * (L + 1) + 1)) + 1 ≤
      40 * (4 * P * ((M + 1) * (Mv + 1) ^ 2 * (L + 2) ^ 2 * L ^ 2) * (F + w + 1)) := by
  rw [show (M + 1) * (Mv + 1) ^ 2 * (L + 2) ^ 2 * L ^ 2 =
    (M + 1) * (Mv + 1) * (Mv + 1) * (L + 2) ^ 2 * L ^ 2 by ring]
  have hms' : ms ≤ 42 * ((M + 1) * (Mv + 1) * (F + w + 1)) :=
    le_trans hms (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by wr_omega)))
  have hwe : w + e ≤ 2 * (F + w + 1) := by wr_omega
  have hT : 1 ≤ F + w + 1 := by wr_omega
  have hA : 1 ≤ (M + 1) * (Mv + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  generalize (M + 1) * (Mv + 1) = A at hA hms' ⊢
  have ha : 1 ≤ Mv + 1 := by wr_omega
  generalize Mv + 1 = a at ha ⊢
  generalize F + w + 1 = T at hms' hwe hT ⊢
  have h1 : (w + e + mX) * ((L + 1 + 1) * ((L + 1) * (L + 1) + 1)) + 1 ≤
      (2 * T + (P + 1) * (42 * (A * T))) * ((L + 1 + 1) * ((L + 1) * (L + 1) + 1)) + 1 := by
    have h := le_trans hmX (Nat.mul_le_mul_left (P + 1) hms')
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by wr_omega)) 1
  have hcoeff : 2 * T + (P + 1) * (42 * (A * T)) ≤ 86 * (P * (A * T)) := by
    have hP1 : P + 1 ≤ 2 * P := by wr_omega
    have hPA : 1 ≤ P * A := Nat.mul_pos hP hA
    have h1' : 2 * T ≤ 2 * (P * (A * T)) := by
      rw [← Nat.mul_assoc P A T]; exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left T hPA)
    have h2' : (P + 1) * (42 * (A * T)) ≤ 84 * (P * (A * T)) := by
      calc (P + 1) * (42 * (A * T)) ≤ (2 * P) * (42 * (A * T)) := Nat.mul_le_mul_right _ hP1
        _ = 84 * (P * (A * T)) := by ring
    wr_omega
  have hLpoly : 86 * ((L + 1 + 1) * ((L + 1) * (L + 1) + 1)) + 1 ≤ 160 * ((L + 2) ^ 2 * L ^ 2) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
    exact Nat.le.intro (k := 160 * m ^ 4 + 1194 * m ^ 3 + 2918 * m ^ 2 + 2378 * m + 149) (by ring)
  have hPAT : 1 ≤ P * (A * T) := Nat.mul_pos hP (Nat.mul_pos hA hT)
  have h2 : (2 * T + (P + 1) * (42 * (A * T))) *
        ((L + 1 + 1) * ((L + 1) * (L + 1) + 1)) + 1 ≤
      40 * (4 * P * (A * a * (L + 2) ^ 2 * L ^ 2) * T) := by
    calc (2 * T + (P + 1) * (42 * (A * T))) * ((L + 1 + 1) * ((L + 1) * (L + 1) + 1)) + 1
        ≤ (86 * (P * (A * T))) * ((L + 1 + 1) * ((L + 1) * (L + 1) + 1)) + P * (A * T) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hcoeff) hPAT
      _ = (P * (A * T)) * (86 * ((L + 1 + 1) * ((L + 1) * (L + 1) + 1)) + 1) := by ring
      _ ≤ (P * (A * T)) * (160 * ((L + 2) ^ 2 * L ^ 2)) := Nat.mul_le_mul_left _ hLpoly
      _ ≤ (P * (A * T)) * (160 * (a * ((L + 2) ^ 2 * L ^ 2))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ ha))
      _ = 40 * (4 * P * (A * a * (L + 2) ^ 2 * L ^ 2) * T) := by ring
  wr_omega

/-- An arithmetic step of `refBackCost_le`: a rebuild works on at most `refBackLen` nodes, with
at most `N + L + 2` steps for each, for the work `N ≥ 1` of one node. -/
lemma refBack_rebuild_arith {M Mv L P N w F e mX ms c : ℕ} (hL : 1 ≤ L) (hP : 1 ≤ P)
    (hN : 1 ≤ N) (hc : c ≤ N) (he : e ≤ 2 * F + w + 1) (hmX : mX ≤ (P + 1) * ms)
    (hms : ms ≤ 42 * ((M + 1) * (Mv + 1) * (w + 1))) :
    (mX + (2 * (L + 1) + 2) * (w + e) + 2) * (c + L + 2) + 1 ≤
      23 * (4 * P * ((M + 1) * (Mv + 1) ^ 2 * (L + 2) ^ 2 * L ^ 2) * N * (F + w + 1)) := by
  rw [show (M + 1) * (Mv + 1) ^ 2 * (L + 2) ^ 2 * L ^ 2 =
    (M + 1) * (Mv + 1) * (Mv + 1) * (L + 2) ^ 2 * L ^ 2 by ring]
  have hms' : ms ≤ 42 * ((M + 1) * (Mv + 1) * (F + w + 1)) :=
    le_trans hms (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by wr_omega)))
  have hwe : w + e ≤ 2 * (F + w + 1) := by wr_omega
  have hT : 1 ≤ F + w + 1 := by wr_omega
  have hA : 1 ≤ (M + 1) * (Mv + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  generalize (M + 1) * (Mv + 1) = A at hA hms' ⊢
  have ha : 1 ≤ Mv + 1 := by wr_omega
  generalize Mv + 1 = a at ha ⊢
  generalize w + e = u at hwe ⊢
  generalize F + w + 1 = T at hms' hwe hT ⊢
  have hmX' : mX ≤ (P + 1) * (42 * A) * T := by
    have h := le_trans hmX (Nat.mul_le_mul_left (P + 1) hms')
    rw [show (P + 1) * (42 * (A * T)) = (P + 1) * (42 * A) * T by ring] at h
    exact h
  have e1 : mX + (2 * (L + 1) + 2) * u + 2 ≤
      ((P + 1) * (42 * A) + (2 * (L + 1) + 2) * 2 + 2) * T := by
    have h3 : (2 * (L + 1) + 2) * u ≤ (2 * (L + 1) + 2) * (2 * T) := Nat.mul_le_mul_left _ hwe
    have h4 : ((P + 1) * (42 * A) + (2 * (L + 1) + 2) * 2 + 2) * T =
        (P + 1) * (42 * A) * T + (2 * (L + 1) + 2) * (2 * T) + 2 * T := by ring
    rw [h4]
    wr_omega
  have hpoly : ((P + 1) * (42 * A) + (2 * (L + 1) + 2) * 2 + 2) * (N + L + 2) + 1 ≤
      23 * (4 * P * (A * a * (L + 2) ^ 2 * L ^ 2) * N) := by
    have hPA : 1 ≤ P * A := Nat.mul_pos hP hA
    have hPAN : 1 ≤ P * A * N := Nat.mul_pos hPA hN
    have hL1' : (P + 1) * (42 * A) + (2 * (L + 1) + 2) * 2 + 2 ≤ (4 * L + 94) * (P * A) := by
      have h1' : (P + 1) * (42 * A) ≤ 84 * (P * A) := by
        calc (P + 1) * (42 * A) ≤ (2 * P) * (42 * A) := Nat.mul_le_mul_right _ (by wr_omega)
          _ = 84 * (P * A) := by ring
      have h2' : (2 * (L + 1) + 2) * 2 + 2 ≤ (4 * L + 10) * (P * A) :=
        le_trans (by wr_omega) (Nat.le_mul_of_pos_right (4 * L + 10) hPA)
      have h3' : 4 * L + 94 = 84 + (4 * L + 10) := by wr_omega
      rw [h3', Nat.add_mul 84, Nat.add_assoc ((P + 1) * (42 * A))]
      exact Nat.add_le_add h1' h2'
    have hN1' : N + L + 2 ≤ (L + 3) * N := by
      have : L + 2 ≤ (L + 2) * N := Nat.le_mul_of_pos_right _ hN
      rw [show (L + 3) * N = N + (L + 2) * N by ring]
      wr_omega
    have hLpoly : (4 * L + 94) * (L + 3) + 1 ≤ 92 * ((L + 2) ^ 2 * L ^ 2) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
      exact Nat.le.intro (k := 92 * m ^ 4 + 736 * m ^ 3 + 2020 * m ^ 2 + 2094 * m + 435) (by ring)
    calc ((P + 1) * (42 * A) + (2 * (L + 1) + 2) * 2 + 2) * (N + L + 2) + 1
        ≤ ((4 * L + 94) * (P * A)) * ((L + 3) * N) + P * A * N :=
          Nat.add_le_add (Nat.mul_le_mul hL1' hN1') hPAN
      _ = (P * A * N) * ((4 * L + 94) * (L + 3) + 1) := by ring
      _ ≤ (P * A * N) * (92 * ((L + 2) ^ 2 * L ^ 2)) := Nat.mul_le_mul_left _ hLpoly
      _ ≤ (P * A * N) * (92 * (a * ((L + 2) ^ 2 * L ^ 2))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ ha))
      _ = 23 * (4 * P * (A * a * (L + 2) ^ 2 * L ^ 2) * N) := by ring
  calc (mX + (2 * (L + 1) + 2) * u + 2) * (c + L + 2) + 1
      ≤ ((P + 1) * (42 * A) + (2 * (L + 1) + 2) * 2 + 2) * T * (N + L + 2) + T :=
        Nat.add_le_add (Nat.mul_le_mul e1 (by wr_omega)) hT
    _ = T * (((P + 1) * (42 * A) + (2 * (L + 1) + 2) * 2 + 2) * (N + L + 2) + 1) := by ring
    _ ≤ T * (23 * (4 * P * (A * a * (L + 2) ^ 2 * L ^ 2) * N)) := Nat.mul_le_mul_left _ hpoly
    _ = 23 * (4 * P * (A * a * (L + 2) ^ 2 * L ^ 2) * N * T) := by ring

/-- The back costs at most `40 Kg + 23 K₁ + 23 K₂ + 900` times the work of one node, for each node
of `W` and of the explored part `F'` and one more. -/
lemma refBackCost_le (dB : RefBackIn) (Kg K₁ K₂ : ℕ) {M w F x ms : ℕ}
    (hW : dB.g.W.length = w) (hEV : dB.g.EV.length ≤ 2 * F + w + 1)
    (hBV : dB.g.BV.length ≤ F + w + 1) (hmX : dB.g.mX ≤ refExpandCap ms (dynEllAut dB.g.k))
    (hms : ms ≤ 14 * M * (x + 1)) (hx : x ≤ 3 * w * refFrontMv dB.g.k)
    (hxv : dB.xToV.length = x) :
    refBackCost Kg K₁ K₂ dB ≤ (40 * Kg + 23 * K₁ + 23 * K₂ + 900) *
      (refRefineSizeFactor M dB.g.k *
        refRefineNodeWork dB.g.k (witnessDTA (dynEllAut dB.g.k) dB.numColors dB.φ).numStates *
          (F + w + 1)) := by
  obtain ⟨hX, hN1, hN, hU1⟩ := refSizeFactor_parts_le M dB.g.k
    (witnessDTA (dynEllAut dB.g.k) dB.numColors dB.φ).numStates
  have hms' := refMs_le_unit hms hx
  have hL1 : 1 ≤ dynEllAut dB.g.k := by unfold dynEllAut; wr_omega
  have hP : 1 ≤ 2 ^ dynBagCap dB.g.k := Nat.one_le_two_pow
  have hmX' : dB.g.mX ≤ (2 ^ dynBagCap dB.g.k + 1) * ms := by rwa [refExpandCap_eq] at hmX
  have hcl : clEvalCost (leanSmallClosureC dB.g.k) (dynEllAut dB.g.k) ≤
      refRefineNodeWork dB.g.k (witnessDTA (dynEllAut dB.g.k) dB.numColors dB.φ).numStates := by
    unfold refRefineNodeWork
    dsimp only
    wr_omega
  have hwit : witEvalCost (dynEllAut dB.g.k)
      (witnessDTA (dynEllAut dB.g.k) dB.numColors dB.φ).numStates ≤
      refRefineNodeWork dB.g.k (witnessDTA (dynEllAut dB.g.k) dB.numColors dB.φ).numStates := by
    unfold refRefineNodeWork
    dsimp only
    wr_omega
  have hgr := refBack_graft_arith hL1 hP hEV hmX' hms'
  have hr1 := refBack_rebuild_arith hL1 hP hN1 hcl hEV hmX' hms'
  have hr2 := refBack_rebuild_arith hL1 hP hN1 hwit hEV hmX' hms'
  rw [← refSizeFactor_eq, show dynEllAut dB.g.k + 1 = dynBagCap dB.g.k from rfl] at hgr hr1 hr2
  have hxS : x ≤ 3 * (refRefineSizeFactor M dB.g.k *
      refRefineNodeWork dB.g.k (witnessDTA (dynEllAut dB.g.k) dB.numColors dB.φ).numStates *
        (F + w + 1)) := by
    have h1 : 3 * w * refFrontMv dB.g.k ≤ 3 * ((M + 1) * (refFrontMv dB.g.k + 1) ^ 2 *
        (dynEllAut dB.g.k + 2) ^ 2 * dynEllAut dB.g.k ^ 2 * (F + w + 1)) := by
      generalize refFrontMv dB.g.k = Mv
      generalize dynEllAut dB.g.k = L at hL1 ⊢
      have hMv : Mv ≤ (Mv + 1) ^ 2 := Nat.le.intro (k := Mv ^ 2 + Mv + 1) (by ring)
      have hpos : 1 ≤ (M + 1) * ((L + 2) ^ 2 * L ^ 2) :=
        Nat.mul_pos (Nat.succ_pos M) (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos hL1))
      have hmid : Mv ≤ (M + 1) * (Mv + 1) ^ 2 * (L + 2) ^ 2 * L ^ 2 := by
        calc Mv ≤ (Mv + 1) ^ 2 := hMv
          _ ≤ (Mv + 1) ^ 2 * ((M + 1) * ((L + 2) ^ 2 * L ^ 2)) := Nat.le_mul_of_pos_right _ hpos
          _ = (M + 1) * (Mv + 1) ^ 2 * (L + 2) ^ 2 * L ^ 2 := by ring
      calc 3 * w * Mv = 3 * (Mv * w) := by rw [Nat.mul_assoc, Nat.mul_comm w]
        _ ≤ 3 * ((M + 1) * (Mv + 1) ^ 2 * (L + 2) ^ 2 * L ^ 2 * (F + w + 1)) :=
            Nat.mul_le_mul_left 3 (Nat.mul_le_mul hmid (by wr_omega))
    have h2 := Nat.mul_le_mul_right (F + w + 1) hX
    wr_omega
  unfold refBackCost refGraftCost RefGraftIn.size refBackLen
  rw [hW, hxv]
  generalize refRefineSizeFactor M dB.g.k = S at hU1 hgr hr1 hr2 hxS ⊢
  generalize refRefineNodeWork dB.g.k
    (witnessDTA (dynEllAut dB.g.k) dB.numColors dB.φ).numStates = N at hN1 hN hU1 hr1 hr2 hxS ⊢
  have e1 : S * (F + w + 1) ≤ S * N * (F + w + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hN1)
  have e2 : F + w + 1 ≤ S * N * (F + w + 1) := Nat.le_mul_of_pos_left _ hU1
  have g1 := Nat.mul_le_mul_left Kg (le_trans hgr (Nat.mul_le_mul_left 40 e1))
  have g2 := Nat.mul_le_mul_left K₁ hr1
  have g3 := Nat.mul_le_mul_left K₂ hr2
  generalize S * N * (F + w + 1) = V at e1 e2 g1 g2 g3 hxS ⊢
  have r1 : Kg * (40 * V) = 40 * (Kg * V) := by ring
  have r2 : K₁ * (23 * V) = 23 * (K₁ * V) := by ring
  have r3 : K₂ * (23 * V) = 23 * (K₂ * V) := by ring
  have r4 : (40 * Kg + 23 * K₁ + 23 * K₂ + 900) * V =
      40 * (Kg * V) + 23 * (K₁ * V) + 23 * (K₂ * V) + 900 * V := by ring
  rw [r1] at g1
  rw [r2] at g2
  rw [r3] at g3
  rw [r4]
  wr_omega

/-! ## The credits -/

/-- **The credits of `refRefineCore` pay for its stages.** For the input `d`, the inputs `dF`,
`dM` and `dB` of the front, the middle and the back, the explored part `F` outside `W`, the number
`x` of vertices of the closure, and the potential `P'` of the new decomposition: the depths, the
three stages, `1000` steps of loads, and the credits `K * d.unit * P'` of the post cost at most
`K * d.credits`. The front works for each node of `W` (`refFrontCost_le`), the middle and the back
for each node of `W` and of the explored part (`refMidCost_le`, `refBackCost_le`), and the drop
of the potential pays for the explored part (`hdrop`). -/
theorem refCore_cost_le {K Kf Km Kg K₁ K₂ : ℕ} (hK : refCoreK Kf Km Kg K₁ K₂ ≤ K)
    {d : RefRefineIn} {dF : RefClosurePhaseIn} {dM : RefMidIn} {dB : RefBackIn} {F x P' : ℕ}
    (hFM : dF.M = d.M) (hFk : dF.k = d.k) (hFW : dF.Wl.length = d.W.length)
    (hMM : dM.d.M = d.M) (hMk : dM.d.k = d.k) (hMbs : dM.bs = dynEllAut d.k)
    (hMA : dM.A.length ≤ 2 * d.W.length)
    (hMr : (refDfsReach dM.d.s.adj (Finset.range dM.d.s.n)
      (lambdaVerts dM.d.D dM.d.Wl.toFinset dM.lam) dM.d.D dM.d.Wl.toFinset).card ≤
        2 * F + d.W.length + 1)
    (hms : dM.ms ≤ 14 * d.M * (x + 1)) (hx : x ≤ 3 * d.W.length * refFrontMv d.k)
    (hBk : dB.g.k = d.k) (hBW : dB.g.W.length = d.W.length)
    (hBEV : dB.g.EV.length ≤ 2 * F + d.W.length + 1) (hBBV : dB.g.BV.length ≤ F + d.W.length + 1)
    (hBmX : dB.g.mX ≤ refExpandCap dM.ms (dynEllAut d.k)) (hBx : dB.xToV.length = x)
    (hBQ : (witnessDTA (dynEllAut dB.g.k) dB.numColors dB.φ).numStates =
      (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates)
    (hWc : d.W.toFinset.card = d.W.length)
    (hdrop : F + P' ≤ tdPotential (leanDynWidth d.k) d.D.toRootedTD +
      refPotSlack d.M d.k d.D.toRootedTD d.W.toFinset) :
    100 * d.W.length + Kf * refFrontCost dF + Km * refMidCost dM + refBackCost Kg K₁ K₂ dB +
        1000 + K * (d.unit * P') ≤ K * d.credits := by
  have hf := refFrontCost_le dF (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates
  rw [hFM, hFk, hFW] at hf
  have hm := refMidCost_le dM (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates
    (w := d.W.length) (F := F) (by rw [hMbs, hMk]) hMA hMr (by rw [hMM]; exact hms)
    (by rw [hMk]; exact hx)
  rw [hMM, hMk] at hm
  have hb := refBackCost_le dB Kg K₁ K₂ (M := d.M) hBW hBEV hBBV (by rw [hBk]; exact hBmX) hms
    (by rw [hBk]; exact hx) hBx
  rw [hBQ, hBk] at hb
  rw [RefRefineIn.unit_eq]
  unfold RefRefineIn.credits
  rw [RefRefineIn.unit_eq]
  unfold refRefineWork
  rw [hWc]
  generalize (witnessDTA (dynEllAut d.k) d.numColors d.φ).numStates = Q at hf hm hb ⊢
  obtain ⟨-, -, -, hU1⟩ := refSizeFactor_parts_le d.M d.k Q
  generalize refRefineSizeFactor d.M d.k * refRefineNodeWork d.k Q = U at hf hm hb hU1 ⊢
  -- The credits are at least `K * U * P'` and `K * U * (F + |W| + 1)`.
  have hc : K * (U * P') + K * (U * (F + d.W.length + 1)) ≤
      K * (U * (tdPotential (leanDynWidth d.k) d.D.toRootedTD +
        (refPotSlack d.M d.k d.D.toRootedTD d.W.toFinset + d.W.length + 1))) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by wr_omega))
  have hwV : U * (d.W.length + 1) ≤ U * (F + d.W.length + 1) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have hTV : F + d.W.length + 1 ≤ U * (F + d.W.length + 1) := Nat.le_mul_of_pos_left _ hU1
  generalize U * (F + d.W.length + 1) = V at hc hf hm hb hwV hTV ⊢
  have f1 : Kf * refFrontCost dF ≤ 32 * (Kf * V) := by
    calc Kf * refFrontCost dF ≤ Kf * (32 * V) := Nat.mul_le_mul_left _ (by wr_omega)
      _ = 32 * (Kf * V) := by ring
  have f2 : Km * refMidCost dM ≤ 17 * (Km * V) := by
    calc Km * refMidCost dM ≤ Km * (17 * V) := Nat.mul_le_mul_left _ hm
      _ = 17 * (Km * V) := by ring
  have f3 : refBackCost Kg K₁ K₂ dB ≤
      40 * (Kg * V) + 23 * (K₁ * V) + 23 * (K₂ * V) + 900 * V := by
    calc refBackCost Kg K₁ K₂ dB ≤ (40 * Kg + 23 * K₁ + 23 * K₂ + 900) * V := hb
      _ = 40 * (Kg * V) + 23 * (K₁ * V) + 23 * (K₂ * V) + 900 * V := by ring
  have f4 : refCoreK Kf Km Kg K₁ K₂ * V ≤ K * V := Nat.mul_le_mul_right _ hK
  have f5 : refCoreK Kf Km Kg K₁ K₂ * V = 40 * (Kf * V) + 40 * (Km * V) + 40 * (Kg * V) +
      40 * (K₁ * V) + 40 * (K₂ * V) + 2000 * V := by
    unfold refCoreK
    ring
  wr_omega

end RefCoreCost

end MinorDecomp.Dyn

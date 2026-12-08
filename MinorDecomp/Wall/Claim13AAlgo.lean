module

public import MinorDecomp.Wall.Claim13AFlatScan
public import MinorDecomp.Wram.Module
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Computability.Primrec.List
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-Time Word-RAM Algorithm for Claim 13.A (`claim:flat-wall`, Section 13)

This file assembles and verifies the complete deterministic parameter-linear Word-RAM program for
**Claim 13.A** (`claim:flat-wall`, Section 13) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

1. **Computability and parameter-linear bounds:**
   - `claim13AT_computable`, `claim13AR_computable`, `claim13AStep_computable`,
     `claim13AJ0_computable`.
   - `claim13ABudget C_disk p G`: explicit combined space and time budget linear in `G.size + 1`.
   - `claim13AConst C_disk p`: explicit computable constant (`claim13AConst_computable`) satisfying
     `claim13ABudget C_disk p G ≤ claim13AConst C_disk p * (G.size + 1)` (`claim13ABudget_le`).
2. **Phase 2 driver (`claim13APhase2`, `claim13APhase2_meets`):**
   Rebuilds the off-wall CSR (`G_off`) and apex-deleted CSR (`G_del = deleteVertsGraph G Z` via
   `offWallGraph_zero_eq_deleteVertsGraph`), then invokes `claim13AFlatScan` to collect up to
   `p ^ 2` flat dividing candidate subwalls and emit live vortex-free disk renditions of their
   strictly interior `h × h` subwalls.
3. **Top-level entry (`claim13AMain`, `claim13ASpec`, `claim13AMain_meets`):**
   ONE deterministic program for all `(p, h)` (zero parameters baked into code), taking
   `[g, p, h, q, t, step, j0, k, l, oh, vh, ov, vv, ohe, hE, ove, vE, bt, hp]`, running:
   - `markWallMasks` (fill `M_W` and `we` from the wall CSR arrays),
   - `claim13APeelLoop` (iterative `[RS95, (9.4)]` spider-forest apex peeling),
   - `claim13APhase2` (flatness testing via `flatTestCore` / `Disk` and interior rendition
     emission).
   Its postcondition directly gives every conclusion of `claim_13_A` when `G` has no `K_p` minor,
   together with explicit live apex encodings (`zList`, `mz`), candidate table (`outTbl`), and live
   vortex-free disk renditions (`flatRenditionsAssn`) for all `p ^ 2` interior `h × h` subwalls.
4. **Linkable module theorem (`claim13A_algo`):**
   Given `DiskContract`, constructs ONE deterministic linkable `Module String`
   (`m.NoRand ∧ m.names.Nodup`) whose entry point meets `claim13ASpec w C_disk` at every word size
   `w`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

namespace MinorDecomp.Wall

local notation "V(" G ")" => _root_.Graph.vertexSet G
local notation "E(" G ")" => _root_.Graph.edgeSet G

private theorem ca_noDebt_block (a n : ℕ) : Assn.NoDebt (Assn.block a n) :=
  Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)

private theorem ca_noDebt_adj (o b n : ℕ) (f : ℕ → List ℕ) : Assn.NoDebt (Assn.adj o b n f) :=
  (Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)

local instance {a n : ℕ} : Affine (Assn.block a n) := ⟨ca_noDebt_block a n⟩
local instance {o b n : ℕ} {f : ℕ → List ℕ} : Affine (Assn.adj o b n f) := ⟨ca_noDebt_adj o b n f⟩

/-! ## 1. Pure Mathematical Bridges and Computability -/

/-- Any graph with at least one vertex contains `K_1` as a minor. -/
lemma completeGraph_one_hasMinor_of_pos {G : Graph} (hn : 0 < G.n) :
    (Wall.completeGraph 1).HasMinor G := by
  refine ⟨⟨[[0]], []⟩, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro x hx v hv
    have hx0 : x = 0 := by change x < 1 at hx; wr_omega
    subst hx0
    simp only [MinorModel.branchSet, List.getD, List.getElem?_cons_zero, Option.getD_some,
      Set.mem_ofPred_eq, List.mem_singleton] at hv
    wr_omega
  · intro x hx
    have hx0 : x = 0 := by change x < 1 at hx; wr_omega
    subst hx0
    have hset : (⟨[[0]], []⟩ : MinorModel).branchSet 0 = {0} := by
      ext v; simp [MinorModel.branchSet]
    rw [Graph.IsConnectedSet, hset]
    have : Nonempty ({0} : Set ℕ) := ⟨⟨0, rfl⟩⟩
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
    have ha0 : a = 0 := ha
    have hb0 : b = 0 := hb
    subst ha0 hb0
    exact SimpleGraph.Reachable.refl _
  · intro x hx y hy hne
    change x < 1 at hx; change y < 1 at hy; wr_omega
  · intro j
    have hm : (Wall.completeGraph 1).m = 0 := rfl
    exact absurd j.2 (by wr_omega)

/-- Any graph containing a `Q × Q` wall with `Q ≥ 2` has at least one vertex. -/
lemma wall_n_pos {G : Graph} {Q : ℕ} (hQ : 2 ≤ Q) (W : Wall G Q Q) : 0 < G.n := by
  have hnc : isElemWallCorner Q Q 0 0 = false := by
    rw [isElemWallCorner_eq_false_iff]
    split_ifs <;> exact ⟨fun ⟨_, h⟩ => by wr_omega, fun ⟨h, _⟩ => by wr_omega⟩
  have hlt := W.subdiv.vertMap_lt _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) hnc)
  wr_omega

open Classical in
/-- From the postconditions of `claim13APeelLoop` and `claim13AFlatScan`, deduce that when `G` has
no `K_p` minor (`2 ≤ p`), all `p ^ 2` candidate slots are filled and their shifted `h × h` interior
subwalls satisfy every conclusion of `claim_13_A`. -/
theorem claim13A_pigeonhole_and_sound {G : Graph} (hG : G.IsValid) {p h : ℕ}
    (_hp2 : 2 ≤ p) (hh : 3 ≤ h)
    (W : Wall G (claim13AHeight p h) (claim13AHeight p h))
    {H_drawn : GM13.DrawnWall ℕ ℕ} {H_sub : Fin (claim13AT p) → GM13.Wall ℕ ℕ}
    (hfig : H_drawn.IsFigure1)
    (hHG : H_drawn.graph ≤ G.toGMGraph hG)
    (hW_V : V(H_drawn.graph) = W.verts)
    (hsub : ∀ a, GM13.IsProperSubwallOf (H_sub a) H_drawn.toWall)
    (hdist : ∀ a b, a ≠ b → claim13AR p ≤ GM13.wallSubgraphDist H_drawn (H_sub a).graph (H_sub b).graph)
    (hmatch : ∀ a,
      (candSubwall W a).verts = V((H_sub a).graph) ∧
      (candSubwall W a).perimeterVerts = V((H_sub a).perimeter) ∧
      (candSubwall W a).insideVerts = (H_sub a).insideVerts ∧
      (candSubwall W a).corner 0 = (H_sub a).corner 3 ∧
      (candSubwall W a).corner 1 = (H_sub a).corner 0 ∧
      (candSubwall W a).corner 2 = (H_sub a).corner 1 ∧
      (candSubwall W a).corner 3 = (H_sub a).corner 2)
    {Z : Finset ℕ} {flatCnt : ℕ}
    (hfc_le : flatCnt ≤ p * p)
    {sel : Fin flatCnt → Fin (claim13AT p)}
    (hsel_mono : StrictMono sel)
    (hsel_good : ∀ i : Fin flatCnt, IsGoodCand hG W H_drawn H_sub Z (sel i))
    (hsel_comp : flatCnt < p * p → ∀ b : Fin (claim13AT p),
      IsGoodCand hG W H_drawn H_sub Z b → ∃ i : Fin flatCnt, sel i = b)
    (hpeel : ¬ (Wall.completeGraph p).HasMinor G →
      Z.card < p.choose 2 ∧
      (Finset.univ.filter fun a : Fin (claim13AT p) =>
        GM13.IsNonDividingSubwall
          (GM09.subgraphUnion (G.toGMGraph hG)
            ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ (Z : Set ℕ)))
            H_drawn.graph)
          H_drawn.toWall (H_sub a)).card < GM13.theorem_9_3_boundK p) :
    ¬ (Wall.completeGraph p).HasMinor G →
      ∃ (hfc : flatCnt = p ^ 2),
        let W_sub : Fin (p ^ 2) → Wall G h h :=
          fun i => candSubwallInterior hh W (sel (i.cast hfc.symm))
        ∃ hdisjZ : ∀ i : Fin (p ^ 2), Disjoint (W_sub i).verts (Z : Set ℕ),
          Pairwise (fun i j : Fin (p ^ 2) => Disjoint (W_sub i).verts (W_sub j).verts) ∧
          (∀ i : Fin (p ^ 2), (W_sub i).IsProperSubwall W) ∧
          (∀ i : Fin (p ^ 2), ((W_sub i).toDeleteVerts (hdisjZ i)).IsFlat) ∧
          (∀ i : Fin (p ^ 2),
            ((W_sub i).toDeleteVerts (hdisjZ i)).compassVerts ∩ W.verts ⊆ (W_sub i).verts) ∧
          Pairwise (fun i j : Fin (p ^ 2) =>
            Disjoint ((W_sub i).toDeleteVerts (hdisjZ i)).compassVerts
                     ((W_sub j).toDeleteVerts (hdisjZ j)).compassVerts) := by
  classical
  intro hnoKp
  obtain ⟨hZ_lt, hndiv_lt⟩ := hpeel hnoKp
  have hpig := claim13A_flat_pigeonhole hG hnoKp W hfig hHG hsub hdist hmatch hZ_lt hndiv_lt
  have hfc_eq : flatCnt = p ^ 2 := by
    by_contra hne
    have hlt : flatCnt < p * p := by rw [sq] at hne; wr_omega
    let A_good := Finset.univ.filter fun a : Fin (claim13AT p) =>
      IsGoodCand hG W H_drawn H_sub Z a
    have hsub_img : A_good ⊆ Finset.univ.image sel := by
      intro b hb
      obtain ⟨i, hi⟩ := hsel_comp hlt b (Finset.mem_filter.mp hb).2
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
    have hcard : A_good.card ≤ flatCnt := by
      calc A_good.card ≤ (Finset.univ.image sel).card := Finset.card_le_card hsub_img
        _ ≤ (Finset.univ : Finset (Fin flatCnt)).card := Finset.card_image_le
        _ = flatCnt := by simp
    have hAg : p ^ 2 ≤ A_good.card :=
      hpig.trans (Finset.card_le_card fun a ha =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩)
    rw [sq] at hAg; wr_omega
  refine ⟨hfc_eq, ?_⟩
  let sel' : Fin (p ^ 2) → Fin (claim13AT p) := fun i => sel (i.cast hfc_eq.symm)
  have hsel'_inj : Function.Injective sel' := fun i j hij => by
    have := hsel_mono.injective hij
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hmatch3 : ∀ a, (candSubwall W a).verts = V((H_sub a).graph) ∧
      (candSubwall W a).perimeterVerts = V((H_sub a).perimeter) ∧
      (candSubwall W a).insideVerts = (H_sub a).insideVerts := fun a =>
    ⟨(hmatch a).1, (hmatch a).2.1, (hmatch a).2.2.1⟩
  exact claim13A_interior_shift_sound hG hh W hHG hW_V hsub hdist hmatch3 hsel'_inj
    (fun i => (hsel_good (i.cast hfc_eq.symm)).1)
    (fun i => (hsel_good (i.cast hfc_eq.symm)).2.1)
    (fun i => (hsel_good (i.cast hfc_eq.symm)).2.2)

/-! ### Computability of Claim 13.A layout parameters -/

private lemma computable_add {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x + g x) :=
  Primrec.nat_add.to_comp.comp hf hg

private lemma computable_sub {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x - g x) :=
  Primrec.nat_sub.to_comp.comp hf hg

private lemma computable_mul {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x * g x) :=
  Primrec.nat_mul.to_comp.comp hf hg

private lemma computable_max {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => max (f x) (g x)) := by
  have hpm : Primrec₂ (max : ℕ → ℕ → ℕ) := by
    have heq : (max : ℕ → ℕ → ℕ) = fun a b => if a ≤ b then b else a := by
      funext a b; exact max_def a b
    rw [Primrec₂, heq]
    exact Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst
  exact hpm.to_comp.comp hf hg

private lemma computable_choose_two : Computable (fun p : ℕ => p.choose 2) := by
  have heq : (fun p : ℕ => p.choose 2) = fun p => p * (p - 1) / 2 := by
    funext p; exact Nat.choose_two_right p
  rw [heq]
  exact Primrec.nat_div.to_comp.comp
    (computable_mul Computable.id (computable_sub Computable.id (Computable.const 1)))
    (Computable.const 2)

theorem claim13AT_computable : Computable claim13AT := by
  have heq : claim13AT = fun p =>
      p * p + GM13.theorem_9_3_boundK p + GM13.theorem_9_1_boundK p + p.choose 2 := by
    funext p; simp only [claim13AT, sq]
  rw [heq]
  exact computable_add
    (computable_add
      (computable_add (computable_mul Computable.id Computable.id) GM13.theorem_9_3_boundK_computable)
      GM13.theorem_9_1_boundK_computable)
    computable_choose_two

theorem claim13AR_computable : Computable claim13AR := by
  unfold claim13AR
  exact computable_max GM13.theorem_9_3_boundR_computable
    (computable_max GM13.theorem_9_1_boundR_computable (Computable.const 1))

theorem claim13AStep_computable : Computable (fun ph : ℕ × ℕ => claim13AStep ph.1 ph.2) := by
  unfold claim13AStep
  exact computable_add
    (computable_add
      (computable_mul (Computable.const 4) Computable.snd)
      (computable_mul (Computable.const 2) (claim13AR_computable.comp Computable.fst)))
    (Computable.const 12)

theorem claim13AJ0_computable : Computable (fun ph : ℕ × ℕ => claim13AJ0 ph.1 ph.2) := by
  unfold claim13AJ0
  exact computable_sub
    (computable_sub
      (computable_mul (Computable.const 2) claim13AHeight_computable)
      (computable_mul (Computable.const 2)
        (computable_add (computable_mul (Computable.const 2) Computable.snd) (Computable.const 3))))
    (computable_add
      (computable_mul (Computable.const 2) (claim13AR_computable.comp Computable.fst))
      (Computable.const 6))

/-! ## 2. Phase 2 Wrapper: `claim13APhase2` -/

/-- Total scratch words required by `claim13APhase2` (excluding live outputs `outTbl`, `outArena`,
and `stateBuf`). -/
def phase2WsSize (n m : ℕ) : ℕ :=
  (2 + (m + m)) + (n + 1 + (m + m) + (m + m)) +
  (2 + (m + m)) + (n + 1 + (m + m) + (m + m)) +
  m + n + n + n + n + n + (n + n) + 4

lemma phase2WsSize_eq (n m : ℕ) : phase2WsSize n m = 9 * n + 13 * m + 10 := by
  unfold phase2WsSize; wr_omega

/-- Phase 2 of Claim 13.A: given the peeled apex set `Z` (in `mz`), rebuild CSRs for `G_off` and
`G_del = deleteVertsGraph G Z`, then invoke `flatScanP` to collect up to `p ^ 2` flat dividing
candidate subwalls and emit live disk renditions of their strictly interior `h × h` subwalls. -/
wram_def claim13APhase2 (buildOffIncP zeroP flatScanP : ℕ)
    (g, n, m, q, h, t, step, j0, p2,
     oh, vh, ov, vv, bt, mW, we, mz,
     p2Ws, outTbl, outArena, stateBuf) {
  m2 := m + m
  gOffBuf := p2Ws
  incOffBuf := gOffBuf + 2 + m2
  oOff := incOffBuf
  bOff := incOffBuf + n + 1
  gDelBuf := incOffBuf + n + 1 + m2 + m2
  incDelBuf := gDelBuf + 2 + m2
  oDel := incDelBuf
  bDel := incDelBuf + n + 1
  zeroE := incDelBuf + n + 1 + m2 + m2
  mSub := zeroE + m
  mPer := mSub + n
  mIn := mPer + n
  mTgt := mIn + n
  pathBuf := mTgt + n
  work := pathBuf + n
  corBuf := work + n + n
  tmp := buildOffIncP(g, n, m, we, mz, gOffBuf, incOffBuf)
  tmp := zeroP(zeroE, m)
  tmp := buildOffIncP(g, n, m, zeroE, mz, gDelBuf, incDelBuf)
  fc := flatScanP(gDelBuf, n, m, q, h, t, step, j0, p2,
    oh, vh, ov, vv, bt, oOff, bOff, oDel, bDel, mW, mz,
    mSub, mPer, mIn, mTgt, work, pathBuf, corBuf, outTbl, outArena, stateBuf)
  return fc
}

def claim13APhase2Cost (C_disk n m t : ℕ) : ℕ :=
  2 * claim13ABuildOffIncCost n m + (40 * m + 35) + claim13AFlatScanCost C_disk n m t + 350

/-- Pointer bundle for `claim13APhase2`. -/
structure Phase2Ptrs where
  g : ℕ
  oh : ℕ
  vh : ℕ
  ov : ℕ
  vv : ℕ
  bt : ℕ
  mW : ℕ
  pWe : ℕ
  pMz : ℕ
  p2Ws : ℕ
  outTbl : ℕ
  outArena : ℕ
  stateBuf : ℕ

/-- Specification of `claim13APhase2`. -/
def claim13APhase2Spec (w C_disk : ℕ) :
    Spec (Σ (_d : FlatScanData), Phase2Ptrs × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun ⟨d, pt, remTail, t_v, step_v, j0_v, stInit, outTbl⟩ args =>
    let Q := claim13AHeight d.p d.h
    let arenaSize := (t_v + d.p * d.p) * flatTestCoreBudgetNM C_disk d.G.n d.G.m
    ⌜args = [pt.g, d.G.n, d.G.m, Q, d.h, t_v, step_v, j0_v, d.p * d.p,
        pt.oh, pt.vh, pt.ov, pt.vv, pt.bt, pt.mW, pt.pWe, pt.pMz,
        pt.p2Ws, pt.outTbl, pt.outArena, pt.stateBuf] ∧
      t_v = claim13AT d.p ∧ step_v = claim13AStep d.p d.h ∧ j0_v = claim13AJ0 d.p d.h ∧
      FlatScanDataValid d ∧
      outTbl.length = 4 * (d.p * d.p) ∧
      pt.g + 1 + 1 + (d.G.m + d.G.m) < 2 ^ w ∧
      pt.oh + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
      pt.vh + start (wallHorizVerts d.W) (Q * (2 * Q - 1)) < 2 ^ w ∧
      pt.ov + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
      pt.vv + start (wallVertVerts d.W) ((Q - 1) * (2 * Q)) < 2 ^ w ∧
      pt.bt + Q * (2 * Q) < 2 ^ w ∧
      pt.mW + d.G.n < 2 ^ w ∧ pt.pWe + d.G.m < 2 ^ w ∧ pt.pMz + d.G.n < 2 ^ w ∧
      pt.p2Ws + phase2WsSize d.G.n d.G.m < 2 ^ w ∧
      pt.outTbl + 4 * (d.p * d.p) < 2 ^ w ∧
      pt.outArena + arenaSize + remTail < 2 ^ w ∧
      pt.stateBuf + 1 < 2 ^ w ∧
      t_v < 2 ^ w ∧ Q < 2 ^ w ∧ 4 * (d.p * d.p) < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list pt.g d.G.encode *
    Assn.adj pt.oh pt.vh (Q * (2 * Q - 1)) (wallHorizVerts d.W) *
    Assn.adj pt.ov pt.vv ((Q - 1) * (2 * Q)) (wallVertVerts d.W) *
    Assn.list pt.bt (wallBranchTable d.W) *
    Assn.list pt.mW d.M_W * Assn.list pt.pWe d.we * Assn.list pt.pMz d.mz *
    Assn.block pt.p2Ws (phase2WsSize d.G.n d.G.m) *
    Assn.list pt.outTbl outTbl * (pt.stateBuf ↦ stInit) *
    Assn.free pt.outArena (arenaSize + remTail)
  post := fun ⟨d, pt, remTail, t_v, step_v, j0_v, _stInit, _outTbl⟩ args flatCnt =>
    let Q := claim13AHeight d.p d.h
    let G_del := deleteVertsGraph d.G d.Z
    let arenaSize := (t_v + d.p * d.p) * flatTestCoreBudgetNM C_disk d.G.n d.G.m
    ⨆ (vEnd : ℕ) (slots : List FlatRendSlot) (outTbl' : List ℕ),
      ⌜args = [pt.g, d.G.n, d.G.m, Q, d.h, t_v, step_v, j0_v, d.p * d.p,
          pt.oh, pt.vh, pt.ov, pt.vv, pt.bt, pt.mW, pt.pWe, pt.pMz,
          pt.p2Ws, pt.outTbl, pt.outArena, pt.stateBuf] ∧
        flatCnt ≤ d.p * d.p ∧
        vEnd ≤ pt.outArena + arenaSize ∧
        outTbl'.length = 4 * (d.p * d.p) ∧
        (∃ (sel : Fin flatCnt → Fin (claim13AT d.p)),
          StrictMono sel ∧
          (∀ i : Fin flatCnt, IsGoodCand d.hG d.W d.H_drawn d.H_sub d.Z (sel i)) ∧
          FlatOutTblValid d.p d.h flatCnt sel slots outTbl' ∧
          (∀ (i : Fin flatCnt) (hi : i.1 < slots.length),
            ∃ hdz_int : Disjoint (candSubwallInterior d.hh d.W (sel i)).verts (d.Z : Set ℕ),
              FlatRendSlotValid w C_disk d.hh d.W d.Z (sel i) hdz_int (slots[i.1]'hi)) ∧
          (flatCnt < d.p * d.p →
            ∀ b : Fin (claim13AT d.p), IsGoodCand d.hG d.W d.H_drawn d.H_sub d.Z b →
              ∃ i : Fin flatCnt, sel i = b))⌝ *
      Assn.list pt.g d.G.encode *
      Assn.adj pt.oh pt.vh (Q * (2 * Q - 1)) (wallHorizVerts d.W) *
      Assn.adj pt.ov pt.vv ((Q - 1) * (2 * Q)) (wallVertVerts d.W) *
      Assn.list pt.bt (wallBranchTable d.W) *
      Assn.list pt.mW d.M_W * Assn.list pt.pWe d.we * Assn.list pt.pMz d.mz *
      Assn.list pt.outTbl outTbl' * (pt.stateBuf ↦ vEnd) *
      flatRenditionsAssn G_del slots * Assn.free vEnd remTail

private def phase2WsUnpacked (p n m : ℕ)
    (M_sub M_per M_in M_tgt pathBuf corBuf : List ℕ) : Assn :=
  let m2 := m + m
  let incOff := p + 2 + m2
  let gDel := incOff + n + 1 + m2 + m2
  let incDel := gDel + 2 + m2
  let zeroE := incDel + n + 1 + m2 + m2
  let mSub := zeroE + m
  let mPer := mSub + n
  let mIn := mPer + n
  let mTgt := mIn + n
  let pPath := mTgt + n
  let pWork := pPath + n
  let pCor := pWork + n + n
  Assn.block p (2 + m2) *
  Assn.block incOff (n + 1 + m2 + m2) *
  Assn.block gDel (2 + m2) *
  Assn.block incDel (n + 1 + m2 + m2) *
  Assn.block zeroE m *
  Assn.list mSub M_sub * Assn.list mPer M_per * Assn.list mIn M_in *
  Assn.list mTgt M_tgt * Assn.list pPath pathBuf *
  Assn.block pWork (n + n) * Assn.list pCor corBuf

private lemma phase2_mul_block_right_le {A C B : Assn} {p len : ℕ}
    (h : ∀ L : List ℕ, L.length = len → A * Assn.list p L * C ≤ B) :
    A * Assn.block p len * C ≤ B := by
  simp only [Assn.block, Assn.mul_iSup, Assn.iSup_mul]
  refine iSup_le fun L => ?_
  have heq : A * (⌜L.length = len⌝ * Assn.list p L) * C = ⌜L.length = len⌝ * (A * Assn.list p L * C) := by ac_rfl
  rw [heq]; exact Assn.pure_mul_le.mpr (h L)

private lemma phase2_mul_block_le {A B : Assn} {p len : ℕ}
    (h : ∀ L : List ℕ, L.length = len → A * Assn.list p L ≤ B) :
    A * Assn.block p len ≤ B := by
  simp only [Assn.block, Assn.mul_iSup]
  refine iSup_le fun L => ?_
  have heq : A * (⌜L.length = len⌝ * Assn.list p L) = ⌜L.length = len⌝ * (A * Assn.list p L) := by ac_rfl
  rw [heq]; exact Assn.pure_mul_le.mpr (h L)

private lemma phase2Ws_unpack (p n m : ℕ) :
    Assn.block p (phase2WsSize n m) ≤
      ⨆ (M_sub : List ℕ) (M_per : List ℕ) (M_in : List ℕ) (M_tgt : List ℕ)
        (pathBuf : List ℕ) (corBuf : List ℕ),
        ⌜M_sub.length = n ∧ M_per.length = n ∧ M_in.length = n ∧
          M_tgt.length = n ∧ pathBuf.length = n ∧ corBuf.length = 4⌝ *
        phase2WsUnpacked p n m M_sub M_per M_in M_tgt pathBuf corBuf := by
  let m2 := m + m
  let incOff := p + 2 + m2
  let gDel := incOff + n + 1 + m2 + m2
  let incDel := gDel + 2 + m2
  let zeroE := incDel + n + 1 + m2 + m2
  let mSub := zeroE + m
  let mPer := mSub + n
  let mIn := mPer + n
  let mTgt := mIn + n
  let pPath := mTgt + n
  let pWork := pPath + n
  let pCor := pWork + n + n
  have hsplit : Assn.block p (phase2WsSize n m) =
      Assn.block p (2 + m2) *
      Assn.block incOff (n + 1 + m2 + m2) *
      Assn.block gDel (2 + m2) *
      Assn.block incDel (n + 1 + m2 + m2) *
      Assn.block zeroE m *
      Assn.block mSub n * Assn.block mPer n * Assn.block mIn n *
      Assn.block mTgt n * Assn.block pPath n *
      Assn.block pWork (n + n) * Assn.block pCor 4 := by
    symm
    repeat (rw [block_merge_eq (by dsimp only [m2, incOff, gDel, incDel, zeroE, mSub, mPer, mIn, mTgt, pPath, pWork, pCor]; wr_omega)])
    exact congrArg (Assn.block p) (by unfold phase2WsSize; wr_omega)
  rw [hsplit]
  refine phase2_mul_block_le fun L6 h6 => ?_
  rw [mul_assoc]
  refine phase2_mul_block_right_le fun L5 h5 => ?_; rw [mul_assoc]
  refine phase2_mul_block_right_le fun L4 h4 => ?_; rw [mul_assoc]
  refine phase2_mul_block_right_le fun L3 h3 => ?_; rw [mul_assoc]
  refine phase2_mul_block_right_le fun L2 h2 => ?_; rw [mul_assoc]
  refine phase2_mul_block_right_le fun L1 h1 => ?_
  refine Assn.le_iSup_of L1 (Assn.le_iSup_of L2 (Assn.le_iSup_of L3 (Assn.le_iSup_of L4
    (Assn.le_iSup_of L5 (Assn.le_iSup_of L6 ?_)))))
  refine Assn.le_pure_mul ⟨h1, h2, h3, h4, h5, h6⟩ ?_
  unfold phase2WsUnpacked; dsimp only [m2, incOff, gDel, incDel, zeroE, mSub, mPer, mIn, mTgt, pPath, pWork, pCor]
  simp only [mul_assoc]; exact le_rfl

private lemma phase2_cost_split_int (C_disk n m t : ℕ) :
    (claim13APhase2Cost C_disk n m t : ℤ) =
      (claim13ABuildOffIncCost n m : ℤ) + (claim13ABuildOffIncCost n m : ℤ) +
      (40 * (m : ℤ) + 35) + (claim13AFlatScanCost C_disk n m t : ℤ) + 350 := by
  unfold claim13APhase2Cost; push_cast; ring

private def claim13APhase2UnpackedSpec (w C_disk : ℕ) :
    Spec (Σ (_d : FlatScanData), Phase2Ptrs × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun ⟨d, pt, remTail, t_v, step_v, j0_v, stInit, outTbl⟩ args =>
    let Q := claim13AHeight d.p d.h
    let arenaSize := (t_v + d.p * d.p) * flatTestCoreBudgetNM C_disk d.G.n d.G.m
    ⨆ (M_sub : List ℕ) (M_per : List ℕ) (M_in : List ℕ) (M_tgt : List ℕ)
      (pathBuf : List ℕ) (corBuf : List ℕ),
      ⌜args = [pt.g, d.G.n, d.G.m, Q, d.h, t_v, step_v, j0_v, d.p * d.p,
          pt.oh, pt.vh, pt.ov, pt.vv, pt.bt, pt.mW, pt.pWe, pt.pMz,
          pt.p2Ws, pt.outTbl, pt.outArena, pt.stateBuf] ∧
        t_v = claim13AT d.p ∧ step_v = claim13AStep d.p d.h ∧ j0_v = claim13AJ0 d.p d.h ∧
        FlatScanDataValid d ∧
        outTbl.length = 4 * (d.p * d.p) ∧
        pt.g + 1 + 1 + (d.G.m + d.G.m) < 2 ^ w ∧
        pt.oh + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
        pt.vh + start (wallHorizVerts d.W) (Q * (2 * Q - 1)) < 2 ^ w ∧
        pt.ov + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
        pt.vv + start (wallVertVerts d.W) ((Q - 1) * (2 * Q)) < 2 ^ w ∧
        pt.bt + Q * (2 * Q) < 2 ^ w ∧
        pt.mW + d.G.n < 2 ^ w ∧ pt.pWe + d.G.m < 2 ^ w ∧ pt.pMz + d.G.n < 2 ^ w ∧
        pt.p2Ws + phase2WsSize d.G.n d.G.m < 2 ^ w ∧
        pt.outTbl + 4 * (d.p * d.p) < 2 ^ w ∧
        pt.outArena + arenaSize + remTail < 2 ^ w ∧
        pt.stateBuf + 1 < 2 ^ w ∧
        t_v < 2 ^ w ∧ Q < 2 ^ w ∧ 4 * (d.p * d.p) < 2 ^ w ∧ 4 < 2 ^ w ∧
        M_sub.length = d.G.n ∧ M_per.length = d.G.n ∧ M_in.length = d.G.n ∧
        M_tgt.length = d.G.n ∧ pathBuf.length = d.G.n ∧ corBuf.length = 4⌝ *
      Assn.list pt.g d.G.encode *
      Assn.adj pt.oh pt.vh (Q * (2 * Q - 1)) (wallHorizVerts d.W) *
      Assn.adj pt.ov pt.vv ((Q - 1) * (2 * Q)) (wallVertVerts d.W) *
      Assn.list pt.bt (wallBranchTable d.W) *
      Assn.list pt.mW d.M_W * Assn.list pt.pWe d.we * Assn.list pt.pMz d.mz *
      Assn.block pt.p2Ws (2 + (d.G.m + d.G.m)) *
      Assn.block (pt.p2Ws + 2 + (d.G.m + d.G.m)) (d.G.n + 1 + (d.G.m + d.G.m) + (d.G.m + d.G.m)) *
      Assn.block (pt.p2Ws + 2 + (d.G.m + d.G.m) + d.G.n + 1 + (d.G.m + d.G.m) + (d.G.m + d.G.m)) (2 + (d.G.m + d.G.m)) *
      Assn.block (pt.p2Ws + 2 + (d.G.m + d.G.m) + d.G.n + 1 + (d.G.m + d.G.m) + (d.G.m + d.G.m) + 2 + (d.G.m + d.G.m)) (d.G.n + 1 + (d.G.m + d.G.m) + (d.G.m + d.G.m)) *
      Assn.block (pt.p2Ws + 2 + (d.G.m + d.G.m) + d.G.n + 1 + (d.G.m + d.G.m) + (d.G.m + d.G.m) + 2 + (d.G.m + d.G.m) + d.G.n + 1 + (d.G.m + d.G.m) + (d.G.m + d.G.m)) d.G.m *
      Assn.list (pt.p2Ws + 2 + (d.G.m + d.G.m) + d.G.n + 1 + (d.G.m + d.G.m) + (d.G.m + d.G.m) + 2 + (d.G.m + d.G.m) + d.G.n + 1 + (d.G.m + d.G.m) + (d.G.m + d.G.m) + d.G.m) M_sub *
      Assn.list (pt.p2Ws + 2 + (d.G.m + d.G.m) + d.G.n + 1 + (d.G.m + d.G.m) + (d.G.m + d.G.m) + 2 + (d.G.m + d.G.m) + d.G.n + 1 + (d.G.m + d.G.m) + (d.G.m + d.G.m) + d.G.m + d.G.n) M_per *
      Assn.list (pt.p2Ws + 2 + (d.G.m + d.G.m) + d.G.n + 1 + (d.G.m + d.G.m) + (d.G.m + d.G.m) + 2 + (d.G.m + d.G.m) + d.G.n + 1 + (d.G.m + d.G.m) + (d.G.m + d.G.m) + d.G.m + d.G.n + d.G.n) M_in *
      Assn.list (pt.p2Ws + 2 + (d.G.m + d.G.m) + d.G.n + 1 + (d.G.m + d.G.m) + (d.G.m + d.G.m) + 2 + (d.G.m + d.G.m) + d.G.n + 1 + (d.G.m + d.G.m) + (d.G.m + d.G.m) + d.G.m + d.G.n + d.G.n + d.G.n) M_tgt *
      Assn.list (pt.p2Ws + 2 + (d.G.m + d.G.m) + d.G.n + 1 + (d.G.m + d.G.m) + (d.G.m + d.G.m) + 2 + (d.G.m + d.G.m) + d.G.n + 1 + (d.G.m + d.G.m) + (d.G.m + d.G.m) + d.G.m + d.G.n + d.G.n + d.G.n + d.G.n) pathBuf *
      Assn.block (pt.p2Ws + 2 + (d.G.m + d.G.m) + d.G.n + 1 + (d.G.m + d.G.m) + (d.G.m + d.G.m) + 2 + (d.G.m + d.G.m) + d.G.n + 1 + (d.G.m + d.G.m) + (d.G.m + d.G.m) + d.G.m + d.G.n + d.G.n + d.G.n + d.G.n + d.G.n) (d.G.n + d.G.n) *
      Assn.list (pt.p2Ws + 2 + (d.G.m + d.G.m) + d.G.n + 1 + (d.G.m + d.G.m) + (d.G.m + d.G.m) + 2 + (d.G.m + d.G.m) + d.G.n + 1 + (d.G.m + d.G.m) + (d.G.m + d.G.m) + d.G.m + d.G.n + d.G.n + d.G.n + d.G.n + d.G.n + d.G.n + d.G.n) corBuf *
      Assn.list pt.outTbl outTbl * (pt.stateBuf ↦ stInit) *
      Assn.free pt.outArena (arenaSize + remTail)
  post := (claim13APhase2Spec w C_disk).post

private lemma phase2_ptr_bounds {p2Ws n m w : ℕ}
    (h4 : 4 < 2 ^ w) (h : p2Ws + (9 * n + 13 * m + 10) < 2 ^ w) :
    2 < 2 ^ w ∧ 1 < 2 ^ w ∧ m + m < 2 ^ w ∧
    p2Ws + 2 < 2 ^ w ∧
    p2Ws + 2 + (m + m) < 2 ^ w ∧
    p2Ws + 2 + (m + m) + n < 2 ^ w ∧
    p2Ws + 2 + (m + m) + n + 1 < 2 ^ w ∧
    p2Ws + 2 + (m + m) + n + 1 + (m + m) < 2 ^ w ∧
    p2Ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) < 2 ^ w ∧
    p2Ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + 2 < 2 ^ w ∧
    p2Ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + 2 + (m + m) < 2 ^ w ∧
    p2Ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + 2 + (m + m) + n < 2 ^ w ∧
    p2Ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + 2 + (m + m) + n + 1 < 2 ^ w ∧
    p2Ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + 2 + (m + m) + n + 1 + (m + m) < 2 ^ w ∧
    p2Ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + 2 + (m + m) + n + 1 + (m + m) + (m + m) < 2 ^ w ∧
    p2Ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + 2 + (m + m) + n + 1 + (m + m) + (m + m) + m < 2 ^ w ∧
    p2Ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + 2 + (m + m) + n + 1 + (m + m) + (m + m) + m + n < 2 ^ w ∧
    p2Ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + 2 + (m + m) + n + 1 + (m + m) + (m + m) + m + n + n < 2 ^ w ∧
    p2Ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + 2 + (m + m) + n + 1 + (m + m) + (m + m) + m + n + n + n < 2 ^ w ∧
    p2Ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + 2 + (m + m) + n + 1 + (m + m) + (m + m) + m + n + n + n + n < 2 ^ w ∧
    p2Ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + 2 + (m + m) + n + 1 + (m + m) + (m + m) + m + n + n + n + n + n < 2 ^ w ∧
    p2Ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + 2 + (m + m) + n + 1 + (m + m) + (m + m) + m + n + n + n + n + n + n < 2 ^ w ∧
    p2Ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + 2 + (m + m) + n + 1 + (m + m) + (m + m) + m + n + n + n + n + n + n + n < 2 ^ w :=
  ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
   by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
   by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

private lemma phase2_post_le {w C_disk : ℕ}
    {d : FlatScanData} {pt : Phase2Ptrs} {remTail t_v step_v j0_v stInit : ℕ} {outTbl : List ℕ}
    {args : List ℕ} {flatCnt : ℕ}
    (vEnd : ℕ) (slots : List FlatRendSlot) (outTbl' : List ℕ)
    (hP : args = [pt.g, d.G.n, d.G.m, claim13AHeight d.p d.h, d.h, t_v, step_v, j0_v, d.p * d.p,
            pt.oh, pt.vh, pt.ov, pt.vv, pt.bt, pt.mW, pt.pWe, pt.pMz,
            pt.p2Ws, pt.outTbl, pt.outArena, pt.stateBuf] ∧
          flatCnt ≤ d.p * d.p ∧
          vEnd ≤ pt.outArena + (t_v + d.p * d.p) * flatTestCoreBudgetNM C_disk d.G.n d.G.m ∧
          outTbl'.length = 4 * (d.p * d.p) ∧
          (∃ (sel : Fin flatCnt → Fin (claim13AT d.p)),
            StrictMono sel ∧
            (∀ i : Fin flatCnt, IsGoodCand d.hG d.W d.H_drawn d.H_sub d.Z (sel i)) ∧
            FlatOutTblValid d.p d.h flatCnt sel slots outTbl' ∧
            (∀ (i : Fin flatCnt) (hi : i.1 < slots.length),
              ∃ hdz_int : Disjoint (candSubwallInterior d.hh d.W (sel i)).verts (d.Z : Set ℕ),
                FlatRendSlotValid w C_disk d.hh d.W d.Z (sel i) hdz_int (slots[i.1]'hi)) ∧
            (flatCnt < d.p * d.p →
              ∀ b : Fin (claim13AT d.p), IsGoodCand d.hG d.W d.H_drawn d.H_sub d.Z b →
                ∃ i : Fin flatCnt, sel i = b)))
    {A : Assn}
    (hA : A ≤
      (Assn.list pt.g d.G.encode *
        Assn.adj pt.oh pt.vh (claim13AHeight d.p d.h * (2 * claim13AHeight d.p d.h - 1)) (wallHorizVerts d.W) *
        Assn.adj pt.ov pt.vv ((claim13AHeight d.p d.h - 1) * (2 * claim13AHeight d.p d.h)) (wallVertVerts d.W) *
        Assn.list pt.bt (wallBranchTable d.W) *
        Assn.list pt.mW d.M_W * Assn.list pt.pWe d.we * Assn.list pt.pMz d.mz *
        Assn.list pt.outTbl outTbl' * (pt.stateBuf ↦ vEnd) *
        flatRenditionsAssn (deleteVertsGraph d.G d.Z) slots * Assn.free vEnd remTail) * Assn.gc) :
    A ≤ (claim13APhase2UnpackedSpec w C_disk).post
        ⟨d, pt, remTail, t_v, step_v, j0_v, stInit, outTbl⟩ args flatCnt * Assn.gc := by
  dsimp only [claim13APhase2UnpackedSpec, claim13APhase2Spec]
  refine hA.trans (Assn.mul_le_mul_of_le ?_ le_rfl)
  refine Assn.le_iSup_of vEnd (Assn.le_iSup_of slots (Assn.le_iSup_of outTbl' ?_))
  exact (Assn.le_pure_mul hP le_rfl).trans (by simp only [mul_assoc]; exact le_rfl)

set_option maxHeartbeats 800000 in
private theorem claim13APhase2_meets_unpacked {w C_disk : ℕ} {prog : Program}
    {f buildOffIncP zeroP flatScanP : ℕ}
    (hproc : prog.procs[f]? = some (claim13APhase2 buildOffIncP zeroP flatScanP))
    (hbuild : Meets w prog buildOffIncP ((claim13ABuildOffIncSpec w).withCost fun (G, _, _) _ =>
      claim13ABuildOffIncCost G.n G.m))
    (hzero : Meets w prog zeroP ((zeroBlockSpec w).withCost fun len _ => 40 * len + 35))
    (hscan : Meets w prog flatScanP ((claim13AFlatScanSpec w C_disk).withCost fun x _ =>
      claim13AFlatScanCost C_disk x.1.G.n x.1.G.m x.2.2.2.2.1)) :
    Meets w prog f ((claim13APhase2UnpackedSpec w C_disk).withCost fun x _ =>
      claim13APhase2Cost C_disk x.1.G.n x.1.G.m x.2.2.2.1) := by
  sep_enter ⟨d, pt, remTail, t_v, step_v, j0_v, stInit, outTbl⟩
    with ht_eq hstep_eq hj0_eq hD hOT hgfit hoh hvh hov hvv hbt hmW hpWe hpMz hp2Ws
      hotFit harenaFit hstFit ht_w hQ_w h4p2_w hw4 hMS hMP hMI hMT hPB hCor
  rcases d with ⟨G, hG, p, h, hh, W, H_drawn, H_sub, we, mz, Z, M_W⟩
  dsimp only at *
  have hD_full : FlatScanDataValid ⟨G, hG, p, h, hh, W, H_drawn, H_sub, we, mz, Z, M_W⟩ := hD
  rcases hD with ⟨hp2, hfig, hHG, hW_V, hweLen, hWE, hmzLen, hZ_iff, hZ_lt, hWlen, hWset,
    hsub, hdist, hmatch⟩
  let Q := claim13AHeight p h
  let G_off := offWallGraph G we mz
  let G_del := deleteVertsGraph G Z
  have hGoff_val : G_off.IsValid := offWallGraph_isValid hG we mz
  have hGoff_m : G_off.m ≤ G.m := offWallGraph_m_le G we mz
  have hGdel_val : G_del.IsValid := fun e he => hG e (List.mem_filter.mp he).1
  have hGdel_eq : offWallGraph G (List.replicate G.m 0) mz = G_del :=
    offWallGraph_zero_eq_deleteVertsGraph hG hZ_iff
  have hGdel_m : G_del.m ≤ G.m := by rw [← hGdel_eq]; exact offWallGraph_m_le G _ _
  have hsz : phase2WsSize G.n G.m = 9 * G.n + 13 * G.m + 10 := phase2WsSize_eq G.n G.m
  obtain ⟨hw2, hw1, hm2_w, h2_w, hincOff_w, hbOff0_w, hbOff_w, hgDel0_w, hgDel_w,
    hincDel0_w, hincDel_w, hbDel0_w, hbDel_w, hzeroE0_w, hzeroE_w,
    hmSub_w, hmPer_w, hmIn_w, hmTgt_w, hpath_w, hwork_w, hcor0_w, hcor_w⟩ :=
    phase2_ptr_bounds hw4 (by rw [← hsz]; exact hp2Ws)
  sep_step; subst hm2
  sep_step -- gOffBuf := p2Ws
  sep_step; subst hincOffBuf
  sep_step; try subst hoOff -- oOff := incOffBuf
  sep_step; subst hbOff
  sep_step; subst hgDelBuf
  sep_step; subst hincDelBuf
  sep_step; try subst hoDel -- oDel := incDelBuf
  sep_step; subst hbDel
  sep_step; subst hzeroE
  sep_step; subst hmSub
  sep_step; subst hmPer
  sep_step; subst hmIn
  sep_step; subst hmTgt
  sep_step; subst pathBuf_1
  sep_step; subst hwork
  sep_step; subst corBuf_1
  sep_step from (G, we, mz) -- buildOffIncP(G_off)
  sep_apply (incAssn_eq _ _ _ G_off)
  sep_step from G.m -- zeroP(zeroE, m)
  have hrep_len : (List.replicate G.m 0).length = G.m := List.length_replicate
  sep_step from (G, List.replicate G.m 0, mz) -- buildOffIncP(G_del)
  sep_apply (congrArg (Assn.list _) (congrArg Graph.encode hGdel_eq))
  sep_apply (congrArg (incAssn _ _ _) hGdel_eq)
  sep_apply (incAssn_eq _ _ _ G_del)
  let p_gOff := pt.p2Ws
  let p_incOff := p_gOff + 2 + (G.m + G.m)
  let p_gDel := p_incOff + G.n + 1 + (G.m + G.m) + (G.m + G.m)
  let p_incDel := p_gDel + 2 + (G.m + G.m)
  let p_zeroE := p_incDel + G.n + 1 + (G.m + G.m) + (G.m + G.m)
  let p_mSub := p_zeroE + G.m
  let p_mPer := p_mSub + G.n
  let p_mIn := p_mPer + G.n
  let p_mTgt := p_mIn + G.n
  let p_path := p_mTgt + G.n
  let p_work := p_path + G.n
  let p_cor := p_work + G.n + G.n
  let fsPt : FlatScanPtrs :=
    ⟨p_gDel, pt.oh, pt.vh, pt.ov, pt.vv, pt.bt,
     p_incOff, p_incOff + G.n + 1, p_incDel, p_incDel + G.n + 1,
     pt.mW, pt.pMz, p_mSub, p_mPer, p_mIn, p_mTgt, p_work, p_path, p_cor,
     pt.outTbl, pt.stateBuf⟩
  let d0 : FlatScanData := ⟨G, hG, p, h, hh, W, H_drawn, H_sub, we, mz, Z, M_W⟩
  have hfsFit : FlatScanPtrsFit w d0 fsPt := by
    refine ⟨?_, hoh, hvh, hov, hvv, hbt, hbOff_w, ?_, hbDel_w, ?_, hmW, hpMz,
      hmPer_w, hmIn_w, hmTgt_w, hpath_w, hcor_w, hwork_w, ?_,
      hotFit, hstFit, by rw [← ht_eq]; exact ht_w, hQ_w, h4p2_w, hw4⟩
    · have hlen : G_del.encode.length = 2 + G_del.m + G_del.m := by
        have := graph_encode_length G_del; wr_omega
      change p_gDel + G_del.encode.length < 2 ^ w
      rw [hlen]
      clear * - hincDel_w hGdel_m
      dsimp only [p_gDel, p_incOff, p_gOff]; wr_omega
    · change p_incOff + G.n + 1 + start (incNbrList G_off) G_off.n < 2 ^ w
      rw [start_incNbrList_eq hGoff_val]
      clear * - hgDel_w hGoff_m
      dsimp only [p_incOff, p_gOff]; wr_omega
    · change p_incDel + G.n + 1 + start (incNbrList G_del) G_del.n < 2 ^ w
      rw [start_incNbrList_eq hGdel_val]
      clear * - hzeroE_w hGdel_m
      dsimp only [p_incDel, p_gDel, p_incOff, p_gOff]; wr_omega
    · change p_cor + 4 < 2 ^ w
      clear * - hp2Ws hsz
      dsimp only [p_cor, p_work, p_path, p_mTgt, p_mIn, p_mPer, p_mSub, p_zeroE,
        p_incDel, p_gDel, p_incOff, p_gOff]; wr_omega
  have hadj_off : Assn.adj p_incOff (p_incOff + G.n + 1) G_off.n (incNbrList G_off) =
      Assn.adj fsPt.oOff fsPt.bOff G.n (incNbrList G_off) := rfl
  have hadj_del : Assn.adj p_incDel (p_incDel + G.n + 1) G_del.n (incNbrList G_del) =
      Assn.adj fsPt.oDel fsPt.bDel G.n (incNbrList G_del) := rfl
  sep_apply hadj_off
  sep_apply hadj_del
  sep_step from ⟨d0, fsPt, pt.outArena, remTail, t_v, step_v, j0_v, stInit,
      M_sub, M_per, M_in, M_tgt, pathBuf, corBuf, outTbl, 0⟩
    with hfc_le hvEnd_le hOT'_len hex_sel
  have htot := phase2_cost_split_int C_disk G.n G.m t_v
  dsimp only [d0] at hfc_le hvEnd_le hOT'_len hex_sel
  clear hbuild hzero hscan hD_full hfsFit hsub hdist hmatch hfig hHG hWE hZ_iff hZ_lt hWset
  refine SE.ret (v := fc) (EvalsTo.reg _)
    (by rfl : (((Expr.reg _).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
  dsimp only [Spec.withCost, Outcome.value]
  refine phase2_post_le (d := d0)
    (pt := pt) (remTail := remTail) (t_v := t_v) (step_v := step_v) (j0_v := j0_v)
    (stInit := stInit) (outTbl := outTbl) vEnd slots outTbl'
    ⟨rfl, hfc_le, hvEnd_le, hOT'_len, hex_sel⟩ ?_
  simp only [List.prod_cons, List.prod_nil, mul_one]
  dsimp only [d0, fsPt]
  sep_entail

theorem claim13APhase2_meets {w C_disk : ℕ} {prog : Program}
    {f buildOffIncP zeroP flatScanP : ℕ}
    (hproc : prog.procs[f]? = some (claim13APhase2 buildOffIncP zeroP flatScanP))
    (hbuild : Meets w prog buildOffIncP ((claim13ABuildOffIncSpec w).withCost fun (G, _, _) _ =>
      claim13ABuildOffIncCost G.n G.m))
    (hzero : Meets w prog zeroP ((zeroBlockSpec w).withCost fun len _ => 40 * len + 35))
    (hscan : Meets w prog flatScanP ((claim13AFlatScanSpec w C_disk).withCost fun x _ =>
      claim13AFlatScanCost C_disk x.1.G.n x.1.G.m x.2.2.2.2.1)) :
    Meets w prog f ((claim13APhase2Spec w C_disk).withCost fun x _ =>
      claim13APhase2Cost C_disk x.1.G.n x.1.G.m x.2.2.2.1) := by
  have hunp := claim13APhase2_meets_unpacked hproc hbuild hzero hscan
  refine hunp.conseq (fun ⟨d, pt, remTail, t_v, step_v, j0_v, stInit, outTbl⟩ args => ?_)
    (fun _ _ _ => by
      calc _ = _ * 1 := (mul_one _).symm
        _ ≤ _ * Assn.gc := Assn.mul_le_mul_of_le le_rfl Assn.one_le_gc)
  refine le_trans ?_ (by
    calc _ = _ * 1 := (mul_one _).symm
      _ ≤ _ * Assn.gc := Assn.mul_le_mul_of_le le_rfl Assn.one_le_gc)
  dsimp only [Spec.withCost, claim13APhase2Spec, claim13APhase2UnpackedSpec]
  have hrot : ∀ (A B C D E F G H I J K L M : Assn),
      A * B * C * D * E * F * G * H * I * J * K * L * M =
      (A * B * C * D * E * F * G * H * J * K * L * M) * I := by intros; ac_rfl
  rw [hrot]
  refine (Assn.mul_le_mul_of_le le_rfl (phase2Ws_unpack pt.p2Ws d.G.n d.G.m)).trans ?_
  simp only [Assn.mul_iSup]
  refine iSup_le fun L1 => iSup_le fun L2 => iSup_le fun L3 =>
    iSup_le fun L4 => iSup_le fun L5 => iSup_le fun L6 => ?_
  simp only [Assn.iSup_mul]
  refine Assn.le_iSup_of L1 (Assn.le_iSup_of L2 (Assn.le_iSup_of L3 (Assn.le_iSup_of L4
    (Assn.le_iSup_of L5 (Assn.le_iSup_of L6 ?_)))))
  have hgrp : ∀ (P Q : Prop) (B C D E F G H I J K L Y : Assn),
      (⌜P⌝ * B * C * D * E * F * G * H * I * J * K * L) * (⌜Q⌝ * Y) =
      ⌜P ∧ Q⌝ * (B * C * D * E * F * G * H * I * J * K * L * Y) := by
    intros; rw [Assn.pure_and]; ac_rfl
  rw [hgrp]
  refine Assn.pure_mul_le.mpr fun ⟨hP, hQ⟩ => ?_
  have hPQ : args = [pt.g, d.G.n, d.G.m, claim13AHeight d.p d.h, d.h, t_v, step_v, j0_v, d.p * d.p,
        pt.oh, pt.vh, pt.ov, pt.vv, pt.bt, pt.mW, pt.pWe, pt.pMz,
        pt.p2Ws, pt.outTbl, pt.outArena, pt.stateBuf] ∧
      t_v = claim13AT d.p ∧ step_v = claim13AStep d.p d.h ∧ j0_v = claim13AJ0 d.p d.h ∧
      FlatScanDataValid d ∧
      outTbl.length = 4 * (d.p * d.p) ∧
      pt.g + 1 + 1 + (d.G.m + d.G.m) < 2 ^ w ∧
      pt.oh + claim13AHeight d.p d.h * (2 * claim13AHeight d.p d.h - 1) + 1 < 2 ^ w ∧
      pt.vh + start (wallHorizVerts d.W) (claim13AHeight d.p d.h * (2 * claim13AHeight d.p d.h - 1)) < 2 ^ w ∧
      pt.ov + (claim13AHeight d.p d.h - 1) * (2 * claim13AHeight d.p d.h) + 1 < 2 ^ w ∧
      pt.vv + start (wallVertVerts d.W) ((claim13AHeight d.p d.h - 1) * (2 * claim13AHeight d.p d.h)) < 2 ^ w ∧
      pt.bt + claim13AHeight d.p d.h * (2 * claim13AHeight d.p d.h) < 2 ^ w ∧
      pt.mW + d.G.n < 2 ^ w ∧ pt.pWe + d.G.m < 2 ^ w ∧ pt.pMz + d.G.n < 2 ^ w ∧
      pt.p2Ws + phase2WsSize d.G.n d.G.m < 2 ^ w ∧
      pt.outTbl + 4 * (d.p * d.p) < 2 ^ w ∧
      pt.outArena + (t_v + d.p * d.p) * flatTestCoreBudgetNM C_disk d.G.n d.G.m + remTail < 2 ^ w ∧
      pt.stateBuf + 1 < 2 ^ w ∧
      t_v < 2 ^ w ∧ claim13AHeight d.p d.h < 2 ^ w ∧ 4 * (d.p * d.p) < 2 ^ w ∧ 4 < 2 ^ w ∧
      L1.length = d.G.n ∧ L2.length = d.G.n ∧ L3.length = d.G.n ∧
      L4.length = d.G.n ∧ L5.length = d.G.n ∧ L6.length = 4 := by
    rcases hP with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18,
      p19, p20, p21, p22, p23⟩
    exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18,
      p19, p20, p21, p22, p23, hQ⟩
  refine le_trans (Assn.le_pure_mul hPQ le_rfl) (le_of_eq ?_)
  unfold phase2WsUnpacked; dsimp only; ac_rfl

/-! ## 3. Parameter-Linear Space/Time Budget and Computable Constant -/

/-- Exact heap space (in words) consumed by `claim13AMain` for parameters `(C_disk, p)` on a graph
with `n` vertices and `m` edges. -/
def claim13ASpaceNM (C_disk p n m : ℕ) : ℕ :=
  let apexMax := p.choose 2
  let p2 := p * p
  let t := claim13AT p
  let k := GM13.theorem_9_3_boundK p
  5 + apexMax + n + 4 * p2 + n + m + 1 +
  peelWsSize n m k + phase2WsSize n m +
  (t + p2) * flatTestCoreBudgetNM C_disk n m

/-- Exact running time upper bound (in steps) of `claim13AMain` for parameters `(C_disk, p)` on a
graph with `n` vertices and `m` edges. -/
def claim13ATimeNM (C_disk p n m : ℕ) : ℕ :=
  let t := claim13AT p
  markWallMasksCost n m + claim13APeelLoopCost n m p + claim13APhase2Cost C_disk n m t + 500

/-- Unified combined space and time budget (in words and steps) for `claim13AMain` on `G`. -/
def claim13ABudgetNM (C_disk p n m : ℕ) : ℕ :=
  claim13ASpaceNM C_disk p n m + claim13ATimeNM C_disk p n m + 100

/-- Unified combined space and time budget of `claim13AMain` on graph `G`. -/
def claim13ABudget (C_disk p : ℕ) (G : Graph) : ℕ :=
  claim13ABudgetNM C_disk p G.n G.m

/-- Explicit computable parameter-linear constant `C(C_disk, p)` such that
`claim13ABudget C_disk p G ≤ claim13AConst C_disk p * (G.size + 1)` for every graph `G`. -/
def claim13AConst (C_disk p : ℕ) : ℕ :=
  claim13ABudgetNM C_disk p 1 1

private lemma affine_le_one_one {a b c n m : ℕ} :
    a * n + b * m + c ≤ (a + b + c) * (n + m + 1) := by
  have h1 : a * n ≤ (a + b + c) * n := Nat.mul_le_mul_right n (by wr_omega)
  have h2 : b * m ≤ (a + b + c) * m := Nat.mul_le_mul_right m (by wr_omega)
  have h3 : c ≤ a + b + c := by wr_omega
  have hmul : (a + b + c) * (n + m + 1) = (a + b + c) * n + (a + b + c) * m + (a + b + c) := by ring
  wr_omega

private lemma peelWsSize_le_one_one (n m k : ℕ) :
    peelWsSize n m k ≤ peelWsSize 1 1 k * (n + m + 1) := by
  have h1 : peelWsSize n m k = (13 + (5 * k + 4)) * n + 6 * m + (13 + 9 * k + 2 * (k * (k + 2))) := by
    unfold peelWsSize; ring
  have h2 : peelWsSize 1 1 k = (13 + (5 * k + 4)) + 6 + (13 + 9 * k + 2 * (k * (k + 2))) := by
    unfold peelWsSize; ring
  rw [h1, h2]; exact affine_le_one_one

private lemma add_le_mul {f₁ f₂ g₁ g₂ K : ℕ}
    (h1 : f₁ ≤ g₁ * K) (h2 : f₂ ≤ g₂ * K) : f₁ + f₂ ≤ (g₁ + g₂) * K := by
  rw [Nat.add_mul]; exact Nat.add_le_add h1 h2

private lemma mul_left_le_mul {c f g K : ℕ}
    (h : f ≤ g * K) : c * f ≤ (c * g) * K := by
  rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c h

private lemma const_le_mul {c n m : ℕ} : c ≤ c * (n + m + 1) :=
  Nat.le_mul_of_pos_right c (Nat.succ_pos _)

private lemma var_n_le_mul {n m : ℕ} : n ≤ 1 * (n + m + 1) := by wr_omega

private lemma var_m_le_mul {n m : ℕ} : m ≤ 1 * (n + m + 1) := by wr_omega

private lemma mul_n_le_mul {c n m : ℕ} : c * n ≤ c * (n + m + 1) :=
  Nat.mul_le_mul_left c (by wr_omega)

private lemma mul_m_le_mul {c n m : ℕ} : c * m ≤ c * (n + m + 1) :=
  Nat.mul_le_mul_left c (by wr_omega)

private lemma nn_le_mul {n m : ℕ} : n + n ≤ 2 * (n + m + 1) := by wr_omega

private lemma mm_le_mul {n m : ℕ} : m + m ≤ 2 * (n + m + 1) := by wr_omega

private lemma nm1_le_mul {n m : ℕ} : n + m + 1 ≤ 3 * (n + m + 1) := by wr_omega

private lemma phase2WsSize_le_one_one (n m : ℕ) :
    phase2WsSize n m ≤ phase2WsSize 1 1 * (n + m + 1) := by
  have h1 : phase2WsSize n m = 9 * n + 13 * m + 10 := phase2WsSize_eq n m
  have h2 : phase2WsSize 1 1 = 9 + 13 + 10 := phase2WsSize_eq 1 1
  rw [h1, h2]; exact affine_le_one_one

private lemma linear_n_le {a c n m : ℕ} :
    a * n + c ≤ (a * 1 + c) * (n + m + 1) := by
  have h1 : a * n + c = a * n + 0 * m + c := by ring
  have h2 : a * 1 + c = a + 0 + c := by ring
  rw [h1, h2]; exact affine_le_one_one

private lemma spiderRebuildMFCost_le (n m k cap : ℕ) :
    spiderRebuildMFCost n k cap ≤ spiderRebuildMFCost 1 k cap * (n + m + 1) := by
  unfold spiderRebuildMFCost
  exact add_le_mul (add_le_mul mul_n_le_mul
    (mul_left_le_mul (add_le_mul (mul_left_le_mul linear_n_le) const_le_mul))) const_le_mul

private lemma spiderFindHitCost_le (n m k cap : ℕ) :
    spiderFindHitCost n k cap ≤ spiderFindHitCost 1 k cap * (n + m + 1) := by
  unfold spiderFindHitCost
  exact add_le_mul (mul_left_le_mul (add_le_mul (mul_left_le_mul linear_n_le) const_le_mul)) const_le_mul

private lemma spiderExtendCost_le (n m k cap : ℕ) :
    spiderExtendCost n k cap ≤ spiderExtendCost 1 k cap * (n + m + 1) := by
  unfold spiderExtendCost spiderExtendCase4Cost spiderDropRayCost
  exact add_le_mul (add_le_mul (add_le_mul (spiderFindHitCost_le n m k cap)
    (add_le_mul (add_le_mul linear_n_le mul_n_le_mul) const_le_mul)) mul_n_le_mul) const_le_mul

private lemma spiderPruneCost_le (n m k cap m' potBound : ℕ) :
    spiderPruneCost n k cap m' potBound ≤ spiderPruneCost 1 k cap m' potBound * (n + m + 1) := by
  unfold spiderPruneCost spiderPruneStepCost spiderDropRayCost
  exact add_le_mul (mul_left_le_mul (add_le_mul
    (add_le_mul (add_le_mul (add_le_mul (add_le_mul const_le_mul const_le_mul) const_le_mul)
      linear_n_le) const_le_mul) const_le_mul)) const_le_mul

private lemma escapeBfsCost_le (n m : ℕ) :
    escapeBfsCost n m ≤ escapeBfsCost 1 1 * (n + m + 1) := by
  unfold escapeBfsCost
  exact add_le_mul (add_le_mul mul_n_le_mul (mul_left_le_mul mm_le_mul)) const_le_mul

private lemma spiderFindApexCost_le_one_one (n m k : ℕ) :
    spiderFindApexCost n m k (k + 2) ≤ spiderFindApexCost 1 1 k (k + 2) * (n + m + 1) := by
  unfold spiderFindApexCost spiderProcessOneStepCost spiderPrepareMasksCost
  refine add_le_mul (add_le_mul (mul_left_le_mul (add_le_mul ?_ const_le_mul)) const_le_mul) const_le_mul
  exact add_le_mul (add_le_mul (add_le_mul (add_le_mul (add_le_mul (add_le_mul (add_le_mul (add_le_mul
    const_le_mul (spiderRebuildMFCost_le n m k (k + 2))) linear_n_le)
    (add_le_mul (mul_left_le_mul nn_le_mul) const_le_mul)) linear_n_le)
    (escapeBfsCost_le n m)) (spiderExtendCost_le n m k (k + 2)))
    (spiderPruneCost_le n m k (k + 2) k (5 * k))) const_le_mul

private lemma claim13ABuildOffIncCost_le (n m : ℕ) :
    claim13ABuildOffIncCost n m ≤ claim13ABuildOffIncCost 1 1 * (n + m + 1) := by
  unfold claim13ABuildOffIncCost; exact add_le_mul (add_le_mul mul_n_le_mul mul_m_le_mul) const_le_mul

private lemma markSubwallMasksCost_le (n m : ℕ) :
    markSubwallMasksCost n m ≤ markSubwallMasksCost 1 1 * (n + m + 1) := by
  unfold markSubwallMasksCost; exact add_le_mul (add_le_mul mul_n_le_mul mul_m_le_mul) const_le_mul

private lemma markWallMasksCost_le (n m : ℕ) :
    markWallMasksCost n m ≤ markWallMasksCost 1 1 * (n + m + 1) := by
  unfold markWallMasksCost; exact add_le_mul (add_le_mul mul_n_le_mul mul_m_le_mul) const_le_mul

private lemma claim13AScanNonDivCost_le (n m t : ℕ) :
    claim13AScanNonDivCost n m t ≤ claim13AScanNonDivCost 1 1 t * (n + m + 1) := by
  unfold claim13AScanNonDivCost claim13AScanNonDivStepCost
  refine add_le_mul (add_le_mul (mul_left_le_mul linear_n_le)
    (mul_left_le_mul (add_le_mul ?_ const_le_mul))) const_le_mul
  exact add_le_mul (add_le_mul (add_le_mul (add_le_mul (add_le_mul (add_le_mul (add_le_mul
    (markSubwallMasksCost_le n m) linear_n_le) linear_n_le)
    (add_le_mul (mul_left_le_mul nn_le_mul) const_le_mul)) linear_n_le)
    (escapeBfsCost_le n m)) (mul_left_le_mul linear_n_le)) const_le_mul

private lemma claim13APeelLoopCost_le (n m p : ℕ) :
    claim13APeelLoopCost n m p ≤ claim13APeelLoopCost 1 1 p * (n + m + 1) := by
  unfold claim13APeelLoopCost claim13APeelRoundCost
  refine add_le_mul (mul_left_le_mul (add_le_mul ?_ const_le_mul)) const_le_mul
  exact add_le_mul (add_le_mul (add_le_mul (claim13ABuildOffIncCost_le n m)
    (claim13AScanNonDivCost_le n m (claim13AT p)))
    (spiderFindApexCost_le_one_one n m (GM13.theorem_9_3_boundK p))) const_le_mul

private lemma flatTestCoreBudgetNM_le (C_disk n m : ℕ) :
    flatTestCoreBudgetNM C_disk n m ≤ flatTestCoreBudgetNM C_disk 1 1 * (n + m + 1) := by
  unfold flatTestCoreBudgetNM; exact mul_left_le_mul nm1_le_mul

private lemma claim13APhase2Cost_le (C_disk n m t : ℕ) :
    claim13APhase2Cost C_disk n m t ≤ claim13APhase2Cost C_disk 1 1 t * (n + m + 1) := by
  unfold claim13APhase2Cost claim13AFlatScanCost claim13AFlatScanStepCost
    claim13AFlatTestAndEmitCost claim13AEmitInteriorCost masksDisjointCost
  refine add_le_mul (add_le_mul (add_le_mul (mul_left_le_mul (claim13ABuildOffIncCost_le n m))
    (add_le_mul mul_m_le_mul const_le_mul))
    (add_le_mul (mul_left_le_mul (add_le_mul ?_ const_le_mul)) const_le_mul)) const_le_mul
  exact add_le_mul (add_le_mul (add_le_mul (add_le_mul (add_le_mul (add_le_mul (add_le_mul (add_le_mul
    (markSubwallMasksCost_le n m) linear_n_le) linear_n_le) linear_n_le)
    (add_le_mul (mul_left_le_mul nn_le_mul) const_le_mul)) linear_n_le) (escapeBfsCost_le n m))
    (add_le_mul (add_le_mul (add_le_mul const_le_mul (flatTestCoreBudgetNM_le C_disk n m))
      (add_le_mul (add_le_mul (add_le_mul (markSubwallMasksCost_le n m) const_le_mul)
        (flatTestCoreBudgetNM_le C_disk n m)) const_le_mul)) const_le_mul)) const_le_mul

/-- **Parameter-linear space and time bound:** for every `C_disk, p` and graph `G`,
`claim13ABudget C_disk p G ≤ claim13AConst C_disk p * (G.size + 1)`. -/
theorem claim13ABudget_le (C_disk p : ℕ) (G : Graph) :
    claim13ABudget C_disk p G ≤ claim13AConst C_disk p * (G.size + 1) := by
  unfold claim13ABudget claim13AConst claim13ABudgetNM claim13ASpaceNM claim13ATimeNM Graph.size
  dsimp only
  refine add_le_mul (add_le_mul ?_ ?_) const_le_mul
  · exact add_le_mul (add_le_mul (add_le_mul (add_le_mul (add_le_mul (add_le_mul (add_le_mul
      (add_le_mul (add_le_mul const_le_mul const_le_mul) var_n_le_mul) const_le_mul)
      var_n_le_mul) var_m_le_mul) const_le_mul)
      (peelWsSize_le_one_one G.n G.m (GM13.theorem_9_3_boundK p)))
      (phase2WsSize_le_one_one G.n G.m))
      (mul_left_le_mul (flatTestCoreBudgetNM_le C_disk G.n G.m))
  · exact add_le_mul (add_le_mul (add_le_mul (markWallMasksCost_le G.n G.m)
      (claim13APeelLoopCost_le G.n G.m p))
      (claim13APhase2Cost_le C_disk G.n G.m (claim13AT p))) const_le_mul

private lemma spiderFindApexCost_11_comp :
    Computable (fun k : ℕ => spiderFindApexCost 1 1 k (k + 2)) := by
  have hk : Computable (fun k : ℕ => k) := Computable.id
  have hcap : Computable (fun k : ℕ => k + 2) := computable_add hk (Computable.const 2)
  have hCov1 : Computable (fun k : ℕ => spiderCoversOneCost (k + 2)) := by
    unfold spiderCoversOneCost
    exact computable_add (computable_mul (Computable.const 85) hcap) (Computable.const 115)
  have hIsCov : Computable (fun k : ℕ => spiderIsCoveredCost k (k + 2)) := by
    unfold spiderIsCoveredCost
    exact computable_add (computable_mul hk (computable_add hCov1 (Computable.const 45)))
      (Computable.const 45)
  have hAllCov : Computable (fun k : ℕ => spiderAllCoveredCost k (k + 2) k) := by
    unfold spiderAllCoveredCost
    exact computable_add (computable_mul hk (computable_add hIsCov (Computable.const 45)))
      (Computable.const 45)
  have hRedSp : Computable (fun k : ℕ => spiderFindRedSpiderCost k (k + 2) k) := by
    unfold spiderFindRedSpiderCost
    exact computable_add (computable_mul hk (computable_add hAllCov (Computable.const 45)))
      (Computable.const 45)
  have hRedLeafRow : Computable (fun k : ℕ => spiderFindRedLeafInRowCost k (k + 2) k) := by
    unfold spiderFindRedLeafInRowCost
    exact computable_add (computable_mul hcap (computable_add hAllCov (Computable.const 45)))
      (Computable.const 55)
  have hRedLeaf : Computable (fun k : ℕ => spiderFindRedLeafCost k (k + 2) k) := by
    unfold spiderFindRedLeafCost
    exact computable_add (computable_mul hk (computable_add hRedLeafRow (Computable.const 65)))
      (Computable.const 55)
  have hErase : Computable (fun k : ℕ => spiderEraseSpiderCost (k + 2)) := by
    unfold spiderEraseSpiderCost
    exact computable_add (computable_mul (Computable.const 110) hcap) (Computable.const 180)
  have hPruneStep : Computable (fun k : ℕ => spiderPruneStepCost 1 k (k + 2) k) := by
    unfold spiderPruneStepCost
    exact computable_add (computable_add (computable_add (computable_add hRedSp hRedLeaf) hErase)
      (Computable.const _)) (Computable.const 120)
  have hPrune : Computable (fun k : ℕ => spiderPruneCost 1 k (k + 2) k (5 * k)) := by
    unfold spiderPruneCost
    exact computable_add (computable_mul
      (computable_add (computable_mul (Computable.const 5) hk) (Computable.const 1))
      (computable_add hPruneStep (Computable.const 45))) (Computable.const 55)
  have hRebuild : Computable (fun k : ℕ => spiderRebuildMFCost 1 k (k + 2)) := by
    unfold spiderRebuildMFCost
    exact computable_add (computable_add (Computable.const _)
      (computable_mul hk (computable_add (computable_mul hcap (Computable.const _))
        (Computable.const 110)))) (Computable.const 120)
  have hFindHit : Computable (fun k : ℕ => spiderFindHitCost 1 k (k + 2)) := by
    unfold spiderFindHitCost
    exact computable_add (computable_mul hk (computable_add
      (computable_mul hcap (Computable.const _)) (Computable.const 120))) (Computable.const 80)
  have hExtend : Computable (fun k : ℕ => spiderExtendCost 1 k (k + 2)) := by
    unfold spiderExtendCost
    exact computable_add (computable_add (computable_add hFindHit (Computable.const _))
      (Computable.const _)) (Computable.const 350)
  have hStep : Computable (fun k : ℕ => spiderProcessOneStepCost 1 1 k (k + 2)) := by
    unfold spiderProcessOneStepCost
    exact computable_add (computable_add (computable_add (computable_add (computable_add
      (computable_add (computable_add (computable_add hIsCov hRebuild) (Computable.const _))
      (Computable.const _)) (Computable.const _)) (Computable.const _)) hExtend) hPrune)
      (Computable.const 350)
  have hCntOcc : Computable (fun k : ℕ => spiderCountLeafOccCost k (k + 2)) := by
    unfold spiderCountLeafOccCost
    exact computable_add (computable_mul hk (computable_add
      (computable_mul (Computable.const 60) hcap) (Computable.const 100))) (Computable.const 60)
  have hScanHD : Computable (fun k : ℕ => spiderScanRowHighDegCost k (k + 2)) := by
    unfold spiderScanRowHighDegCost
    exact computable_add (computable_mul hcap (computable_add hCntOcc (Computable.const 100)))
      (Computable.const 60)
  have hFindHD : Computable (fun k : ℕ => spiderFindHighDegCost k (k + 2)) := by
    unfold spiderFindHighDegCost
    exact computable_add (computable_mul hk (computable_add hScanHD (Computable.const 130)))
      (Computable.const 120)
  unfold spiderFindApexCost
  exact computable_add (computable_add
    (computable_mul hk (computable_add hStep (Computable.const 65))) hFindHD)
    (Computable.const 120)

/-- `claim13AConst C_disk` is computable in `p` (and hence in `(p, h)`). -/
theorem claim13AConst_computable (C_disk : ℕ) :
    Computable (fun p : ℕ => claim13AConst C_disk p) := by
  have hId : Computable (fun p : ℕ => p) := Computable.id
  have hP2 : Computable (fun p : ℕ => p * p) := computable_mul hId hId
  have hCh : Computable (fun p : ℕ => p.choose 2) := computable_choose_two
  have hT : Computable claim13AT := claim13AT_computable
  have hK : Computable GM13.theorem_9_3_boundK := GM13.theorem_9_3_boundK_computable
  have hPeelWs : Computable (fun p : ℕ => peelWsSize 1 1 (GM13.theorem_9_3_boundK p)) := by
    have hbase : Computable (fun p : ℕ =>
        (13 + (5 * GM13.theorem_9_3_boundK p + 4)) + 6 +
        (13 + 9 * GM13.theorem_9_3_boundK p +
          2 * (GM13.theorem_9_3_boundK p * (GM13.theorem_9_3_boundK p + 2)))) :=
      computable_add
        (computable_add
          (computable_add (Computable.const 13)
            (computable_add (computable_mul (Computable.const 5) hK) (Computable.const 4)))
          (Computable.const 6))
        (computable_add
          (computable_add (Computable.const 13) (computable_mul (Computable.const 9) hK))
          (computable_mul (Computable.const 2)
            (computable_mul hK (computable_add hK (Computable.const 2)))))
    exact hbase.of_eq fun p => by unfold peelWsSize; ring
  have hScanND : Computable (fun p : ℕ => claim13AScanNonDivCost 1 1 (claim13AT p)) := by
    unfold claim13AScanNonDivCost
    exact computable_add (computable_add (Computable.const _)
      (computable_mul hT (Computable.const _))) (Computable.const 120)
  have hSp : Computable (fun p : ℕ =>
      spiderFindApexCost 1 1 (GM13.theorem_9_3_boundK p) (GM13.theorem_9_3_boundK p + 2)) :=
    spiderFindApexCost_11_comp.comp hK
  have hPeelLoop : Computable (fun p : ℕ => claim13APeelLoopCost 1 1 p) := by
    unfold claim13APeelLoopCost claim13APeelRoundCost
    exact computable_add (computable_mul hCh (computable_add
      (computable_add (computable_add (computable_add (Computable.const _) hScanND) hSp)
        (Computable.const 460)) (Computable.const 80))) (Computable.const 120)
  have hPhase2 : Computable (fun p : ℕ => claim13APhase2Cost C_disk 1 1 (claim13AT p)) := by
    unfold claim13APhase2Cost claim13AFlatScanCost
    exact computable_add (computable_add (computable_add (Computable.const _) (Computable.const _))
      (computable_add (computable_mul hT (Computable.const _)) (Computable.const 120)))
      (Computable.const 350)
  unfold claim13AConst claim13ABudgetNM claim13ASpaceNM claim13ATimeNM
  dsimp only
  refine computable_add (computable_add ?_ ?_) (Computable.const 100)
  · exact computable_add (computable_add (computable_add (computable_add (computable_add
      (computable_add (computable_add (computable_add (computable_add
        (Computable.const 5) hCh) (Computable.const 1))
        (computable_mul (Computable.const 4) hP2))
        (Computable.const 1)) (Computable.const 1)) (Computable.const 1))
      hPeelWs) (Computable.const _))
      (computable_mul (computable_add hT hP2) (Computable.const _))
  · exact computable_add (computable_add (computable_add (Computable.const _) hPeelLoop) hPhase2)
      (Computable.const 500)

/-! ## 4. Main Entry Procedure `claim13AMain` and Specification `claim13ASpec` -/

/-- **Main Word-RAM entry point for Claim 13.A (`claim:flat-wall`, Section 13).**
ONE deterministic procedure for all `(p, h)`:
- Reads `n, m` from `G.encode` at `g`;
- For `p < 2`, writes an empty apex set and zero flat table into the 5-word header at `hp..hp+4`;
- For `2 ≤ p`, fills wall vertex/edge masks (`markWallP`), runs iterative `[RS95, (9.4)]` spider-forest
  apex peeling (`peelLoopP`), runs Phase 2 (`phase2P`) to select `p ^ 2` flat dividing subwalls and
  emit live vortex-free disk renditions of their strictly interior `h × h` subwalls, writes the
  5-word header `[zCnt, pZList, pMz, flatCnt, pOutTbl]` at `hp..hp+4`, and returns `vEnd`. -/
wram_def claim13AMain (markWallP peelLoopP phase2P : ℕ)
    (g, p, h, q, t, step, j0, k, l,
     oh, vh, ov, vv, ohe, hE, ove, vE, bt, hp) {
  n := mem[g + 0]
  m := mem[g + 1]
  p2 := p * p
  if p < 2 {
    pZList := hp + 5
    pMz := hp + 5
    pOutTbl := pMz + n
    vEnd := pOutTbl + p2 + p2 + p2 + p2
    mem[hp + 0] := 0
    mem[hp + 1] := pZList
    mem[hp + 2] := pMz
    mem[hp + 3] := 0
    mem[hp + 4] := pOutTbl
    return vEnd
  } else {
    apexMax := p * (p - 1) / 2
    hp2 := h + h + 3
    pZList := hp + 5
    pMz := pZList + apexMax
    pOutTbl := pMz + n
    pMW := pOutTbl + p2 + p2 + p2 + p2
    pWe := pMW + n
    stateBuf := pWe + m
    pPeelWs := stateBuf + 1
    cap := k + 2
    k54 := 5 * k + 4
    peelSz := 13 * n + 6 * m + 13 + 9 * k + 2 * (k * cap) + k54 * n
    p2Ws := pPeelWs + peelSz
    p2Sz := 9 * n + 13 * m + 10
    outArena := p2Ws + p2Sz
    tmp := markWallP(n, m, q, oh, vh, ov, vv, ohe, hE, ove, vE, pMW, pWe)
    zCnt := peelLoopP(g, n, m, q, hp2, t, step, j0, k, l, apexMax,
      oh, vh, ov, vv, pWe, pMz, pZList, pMW, pPeelWs)
    flatCnt := phase2P(g, n, m, q, h, t, step, j0, p2,
      oh, vh, ov, vv, bt, pMW, pWe, pMz, p2Ws, pOutTbl, outArena, stateBuf)
    vEnd := mem[stateBuf + 0]
    mem[hp + 0] := zCnt
    mem[hp + 1] := pZList
    mem[hp + 2] := pMz
    mem[hp + 3] := flatCnt
    mem[hp + 4] := pOutTbl
    return vEnd
  }
}

/-- Ghost input bundle for `claim13ASpec`. -/
structure Claim13AInput where
  G : Graph
  hG : G.IsValid
  p : ℕ
  h : ℕ
  hh : 3 ≤ h
  W : Wall G (claim13AHeight p h) (claim13AHeight p h)
  rem : ℕ

/-- **Word-RAM specification of Claim 13.A (`claim:flat-wall`, Section 13).**
Takes a valid graph `G`, parameters `p, h` (`3 ≤ h`), precomputed computable layout parameters
`Q = claim13AHeight p h`, `t = claim13AT p`, `step = claim13AStep p h`, `j0 = claim13AJ0 p h`,
`k = GM13.theorem_9_3_boundK p`, `l = GM13.theorem_7_7_boundL p`, the CSR representation and
branch-vertex table of a `Q × Q` wall `W` in `G`, and a free heap `hp` of size
`claim13ABudget C_disk p G + rem` with matching credit budget `claim13ABudget C_disk p G`.

Outputs at `hp .. hp + 4`:
- `hp + 0 ↦ zCnt`, `hp + 1 ↦ pZList`, `hp + 2 ↦ pMz` (apex set `Z ⊆ V(G)` with `|Z| ≤ p.choose 2`),
- `hp + 3 ↦ flatCnt`, `hp + 4 ↦ pOutTbl` (4-word records `[candIdx, rInt, jInt, slotPtr]` pointing
  to live vortex-free disk renditions `flatRenditionsAssn (deleteVertsGraph G Z) slots`),
and returns `vEnd ≤ hp + claim13ABudget C_disk p G` with remaining `Assn.free vEnd rem`.

Whenever `¬ (Wall.completeGraph p).HasMinor G`, `flatCnt = p ^ 2` and the `p ^ 2` collected interior
`h × h` subwalls `W_sub i = candSubwallInterior hh W (sel (i.cast hfc.symm))` satisfy every
conclusion of `claim_13_A` together with their live vortex-free disk renditions in memory. -/
def claim13ASpec (w C_disk : ℕ) : Spec Claim13AInput where
  pre := fun a args =>
    let Q := claim13AHeight a.p a.h
    let t := claim13AT a.p
    let step := claim13AStep a.p a.h
    let j0 := claim13AJ0 a.p a.h
    let k := GM13.theorem_9_3_boundK a.p
    let l := GM13.theorem_7_7_boundL a.p
    let B := claim13ABudget C_disk a.p a.G
    ⨆ (g : ℕ) (oh : ℕ) (vh : ℕ) (ov : ℕ) (vv : ℕ)
      (ohe : ℕ) (hE : ℕ) (ove : ℕ) (vE : ℕ) (bt : ℕ) (hp : ℕ),
      ⌜args = [g, a.p, a.h, Q, t, step, j0, k, l,
          oh, vh, ov, vv, ohe, hE, ove, vE, bt, hp] ∧
        g + a.G.encode.length < 2 ^ w ∧
        Q < 2 ^ w ∧ t < 2 ^ w ∧ l < 2 ^ w ∧
        oh + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
        vh + start (wallHorizVerts a.W) (Q * (2 * Q - 1)) < 2 ^ w ∧
        ov + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
        vv + start (wallVertVerts a.W) ((Q - 1) * (2 * Q)) < 2 ^ w ∧
        ohe + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
        hE + start (wallHorizEdges a.W) (Q * (2 * Q - 1)) < 2 ^ w ∧
        ove + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
        vE + start (wallVertEdges a.W) ((Q - 1) * (2 * Q)) < 2 ^ w ∧
        bt + Q * (2 * Q) < 2 ^ w ∧
        hp + B + a.rem < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list g a.G.encode *
      Assn.adj oh vh (Q * (2 * Q - 1)) (wallHorizVerts a.W) *
      Assn.adj ov vv ((Q - 1) * (2 * Q)) (wallVertVerts a.W) *
      Assn.adj ohe hE (Q * (2 * Q - 1)) (wallHorizEdges a.W) *
      Assn.adj ove vE ((Q - 1) * (2 * Q)) (wallVertEdges a.W) *
      Assn.list bt (wallBranchTable a.W) *
      Assn.free hp (B + a.rem) * $ (B : ℤ)
  post := fun a args vEnd =>
    let Q := claim13AHeight a.p a.h
    let t := claim13AT a.p
    let step := claim13AStep a.p a.h
    let j0 := claim13AJ0 a.p a.h
    let k := GM13.theorem_9_3_boundK a.p
    let l := GM13.theorem_7_7_boundL a.p
    let B := claim13ABudget C_disk a.p a.G
    ⨆ (g : ℕ) (oh : ℕ) (vh : ℕ) (ov : ℕ) (vv : ℕ)
      (ohe : ℕ) (hE : ℕ) (ove : ℕ) (vE : ℕ) (bt : ℕ) (hp : ℕ)
      (zCnt : ℕ) (pZList : ℕ) (pMz : ℕ) (flatCnt : ℕ) (pOutTbl : ℕ)
      (Z : Finset ℕ) (zList : List ℕ) (mz : List ℕ) (outTbl : List ℕ)
      (slots : List FlatRendSlot),
      ⌜args = [g, a.p, a.h, Q, t, step, j0, k, l,
          oh, vh, ov, vv, ohe, hE, ove, vE, bt, hp] ∧
        vEnd ≤ hp + B ∧
        pZList + zList.length < 2 ^ w ∧ pMz + a.G.n < 2 ^ w ∧ pOutTbl + outTbl.length < 2 ^ w ∧
        zCnt ≤ a.p.choose 2 ∧ Z.card = zCnt ∧ (∀ v ∈ Z, v < a.G.n) ∧
        zList.length = a.p.choose 2 ∧
        (∀ i : Fin zCnt, zList.getD i.1 0 ∈ Z) ∧
        Function.Injective (fun i : Fin zCnt => zList.getD i.1 0) ∧
        mz.length = a.G.n ∧ (∀ v < a.G.n, mz.getD v 0 ≠ 0 ↔ v ∈ Z) ∧
        markSet mz = (Z : Set ℕ) ∧
        flatCnt ≤ a.p * a.p ∧ outTbl.length = 4 * (a.p * a.p) ∧
        ∃ sel : Fin flatCnt → Fin (claim13AT a.p),
          StrictMono sel ∧
          FlatOutTblValid a.p a.h flatCnt sel slots outTbl ∧
          (∀ (i : Fin flatCnt) (hi : i.1 < slots.length),
            ∃ hdz_int : Disjoint (candSubwallInterior a.hh a.W (sel i)).verts (Z : Set ℕ),
              FlatRendSlotValid w C_disk a.hh a.W Z (sel i) hdz_int (slots[i.1]'hi)) ∧
          (¬ (Wall.completeGraph a.p).HasMinor a.G →
            ∃ (hfc : flatCnt = a.p ^ 2),
              let W_sub : Fin (a.p ^ 2) → Wall a.G a.h a.h :=
                fun i => candSubwallInterior a.hh a.W (sel (i.cast hfc.symm))
              ∃ hdisjZ : ∀ i : Fin (a.p ^ 2), Disjoint (W_sub i).verts (Z : Set ℕ),
                Pairwise (fun i j : Fin (a.p ^ 2) => Disjoint (W_sub i).verts (W_sub j).verts) ∧
                (∀ i : Fin (a.p ^ 2), (W_sub i).IsProperSubwall a.W) ∧
                (∀ i : Fin (a.p ^ 2), ((W_sub i).toDeleteVerts (hdisjZ i)).IsFlat) ∧
                (∀ i : Fin (a.p ^ 2),
                  ((W_sub i).toDeleteVerts (hdisjZ i)).compassVerts ∩ a.W.verts ⊆ (W_sub i).verts) ∧
                Pairwise (fun i j : Fin (a.p ^ 2) =>
                  Disjoint ((W_sub i).toDeleteVerts (hdisjZ i)).compassVerts
                           ((W_sub j).toDeleteVerts (hdisjZ j)).compassVerts))⌝ *
      Assn.list g a.G.encode *
      Assn.adj oh vh (Q * (2 * Q - 1)) (wallHorizVerts a.W) *
      Assn.adj ov vv ((Q - 1) * (2 * Q)) (wallVertVerts a.W) *
      Assn.adj ohe hE (Q * (2 * Q - 1)) (wallHorizEdges a.W) *
      Assn.adj ove vE ((Q - 1) * (2 * Q)) (wallVertEdges a.W) *
      Assn.list bt (wallBranchTable a.W) *
      (hp ↦ zCnt) * (hp + 1 ↦ pZList) * (hp + 2 ↦ pMz) *
      (hp + 3 ↦ flatCnt) * (hp + 4 ↦ pOutTbl) *
      Assn.list pZList zList * Assn.list pMz mz * Assn.list pOutTbl outTbl *
      flatRenditionsAssn (deleteVertsGraph a.G Z) slots *
      Assn.free vEnd a.rem

private lemma ca_free_split (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma ca_free_five (hp : ℕ) :
    Assn.free hp 5 = (hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) * (hp + 3 ↦ 0) * (hp + 4 ↦ 0) := by
  simp [Assn.free, Assn.list, mul_assoc]

private lemma ca_free_one (p : ℕ) : Assn.free p 1 = (p ↦ 0) := by
  simp [Assn.free, Assn.list]

private lemma ca_free_le_block (a n : ℕ) : Assn.free a n ≤ Assn.block a n :=
  Assn.list_le_block (List.length_replicate)

private lemma ca_free_eq_list (a n : ℕ) : Assn.free a n = Assn.list a (List.replicate n 0) := rfl

private lemma claim13AMain_post_le {w C_disk : ℕ} {a : Claim13AInput} {args : List ℕ} {vEnd : ℕ}
    (g oh vh ov vv ohe hE ove vE bt hp zCnt pZList pMz flatCnt pOutTbl : ℕ)
    (Z : Finset ℕ) (zList mz outTbl : List ℕ) (slots : List FlatRendSlot)
    (hP : args = [g, a.p, a.h, claim13AHeight a.p a.h, claim13AT a.p, claim13AStep a.p a.h,
          claim13AJ0 a.p a.h, GM13.theorem_9_3_boundK a.p, GM13.theorem_7_7_boundL a.p,
          oh, vh, ov, vv, ohe, hE, ove, vE, bt, hp] ∧
        vEnd ≤ hp + claim13ABudget C_disk a.p a.G ∧
        pZList + zList.length < 2 ^ w ∧ pMz + a.G.n < 2 ^ w ∧ pOutTbl + outTbl.length < 2 ^ w ∧
        zCnt ≤ a.p.choose 2 ∧ Z.card = zCnt ∧ (∀ v ∈ Z, v < a.G.n) ∧
        zList.length = a.p.choose 2 ∧
        (∀ i : Fin zCnt, zList.getD i.1 0 ∈ Z) ∧
        Function.Injective (fun i : Fin zCnt => zList.getD i.1 0) ∧
        mz.length = a.G.n ∧ (∀ v < a.G.n, mz.getD v 0 ≠ 0 ↔ v ∈ Z) ∧
        markSet mz = (Z : Set ℕ) ∧
        flatCnt ≤ a.p * a.p ∧ outTbl.length = 4 * (a.p * a.p) ∧
        ∃ sel : Fin flatCnt → Fin (claim13AT a.p),
          StrictMono sel ∧
          FlatOutTblValid a.p a.h flatCnt sel slots outTbl ∧
          (∀ (i : Fin flatCnt) (hi : i.1 < slots.length),
            ∃ hdz_int : Disjoint (candSubwallInterior a.hh a.W (sel i)).verts (Z : Set ℕ),
              FlatRendSlotValid w C_disk a.hh a.W Z (sel i) hdz_int (slots[i.1]'hi)) ∧
          (¬ (Wall.completeGraph a.p).HasMinor a.G →
            ∃ (hfc : flatCnt = a.p ^ 2),
              let W_sub : Fin (a.p ^ 2) → Wall a.G a.h a.h :=
                fun i => candSubwallInterior a.hh a.W (sel (i.cast hfc.symm))
              ∃ hdisjZ : ∀ i : Fin (a.p ^ 2), Disjoint (W_sub i).verts (Z : Set ℕ),
                Pairwise (fun i j : Fin (a.p ^ 2) => Disjoint (W_sub i).verts (W_sub j).verts) ∧
                (∀ i : Fin (a.p ^ 2), (W_sub i).IsProperSubwall a.W) ∧
                (∀ i : Fin (a.p ^ 2), ((W_sub i).toDeleteVerts (hdisjZ i)).IsFlat) ∧
                (∀ i : Fin (a.p ^ 2),
                  ((W_sub i).toDeleteVerts (hdisjZ i)).compassVerts ∩ a.W.verts ⊆ (W_sub i).verts) ∧
                Pairwise (fun i j : Fin (a.p ^ 2) =>
                  Disjoint ((W_sub i).toDeleteVerts (hdisjZ i)).compassVerts
                           ((W_sub j).toDeleteVerts (hdisjZ j)).compassVerts)))
    {A : Assn}
    (hA : A ≤
      (Assn.list g a.G.encode *
        Assn.adj oh vh (claim13AHeight a.p a.h * (2 * claim13AHeight a.p a.h - 1)) (wallHorizVerts a.W) *
        Assn.adj ov vv ((claim13AHeight a.p a.h - 1) * (2 * claim13AHeight a.p a.h)) (wallVertVerts a.W) *
        Assn.adj ohe hE (claim13AHeight a.p a.h * (2 * claim13AHeight a.p a.h - 1)) (wallHorizEdges a.W) *
        Assn.adj ove vE ((claim13AHeight a.p a.h - 1) * (2 * claim13AHeight a.p a.h)) (wallVertEdges a.W) *
        Assn.list bt (wallBranchTable a.W) *
        (hp ↦ zCnt) * (hp + 1 ↦ pZList) * (hp + 2 ↦ pMz) *
        (hp + 3 ↦ flatCnt) * (hp + 4 ↦ pOutTbl) *
        Assn.list pZList zList * Assn.list pMz mz * Assn.list pOutTbl outTbl *
        flatRenditionsAssn (deleteVertsGraph a.G Z) slots *
        Assn.free vEnd a.rem) * Assn.gc) :
    A ≤ (claim13ASpec w C_disk).post a args vEnd * Assn.gc := by
  dsimp only [claim13ASpec]
  refine hA.trans (Assn.mul_le_mul_of_le ?_ le_rfl)
  refine Assn.le_iSup_of g (Assn.le_iSup_of oh (Assn.le_iSup_of vh (Assn.le_iSup_of ov
    (Assn.le_iSup_of vv (Assn.le_iSup_of ohe (Assn.le_iSup_of hE (Assn.le_iSup_of ove
      (Assn.le_iSup_of vE (Assn.le_iSup_of bt (Assn.le_iSup_of hp (Assn.le_iSup_of zCnt
        (Assn.le_iSup_of pZList (Assn.le_iSup_of pMz (Assn.le_iSup_of flatCnt
          (Assn.le_iSup_of pOutTbl (Assn.le_iSup_of Z (Assn.le_iSup_of zList
            (Assn.le_iSup_of mz (Assn.le_iSup_of outTbl (Assn.le_iSup_of slots ?_))))))))))))))))))))
  exact (Assn.le_pure_mul hP le_rfl).trans (by simp only [mul_assoc]; exact le_rfl)

private lemma ca_peelSz_eq (n m k : ℕ) :
    13 * n + 6 * m + 13 + 9 * k + 2 * (k * (k + 2)) + (5 * k + 4) * n = peelWsSize n m k := by
  unfold peelWsSize; ring

private lemma ca_time_split_int (C_disk p n m : ℕ) :
    (claim13ABudgetNM C_disk p n m : ℤ) =
      (claim13ASpaceNM C_disk p n m : ℤ) + (markWallMasksCost n m : ℤ) +
      (claim13APeelLoopCost n m p : ℤ) +
      (claim13APhase2Cost C_disk n m (claim13AT p) : ℤ) + 600 := by
  unfold claim13ABudgetNM claim13ATimeNM; push_cast; ring

private lemma ca_hide_post {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, Q' = Q → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q := h Q rfl

private lemma ca_main_ptr_bounds {hp apexMax n m p2 k peelSz p2Sz arenaSize rem w : ℕ}
    (hpeel : 13 * n + 6 * m + 13 + 9 * k + 2 * (k * (k + 2)) + (5 * k + 4) * n = peelSz)
    (hp2sz : 9 * n + 13 * m + 10 = p2Sz)
    (hSp : hp + (5 + apexMax + n + 4 * p2 + n + m + 1 + peelSz + p2Sz + arenaSize) + rem < 2 ^ w) :
    (3 < 2 ^ w ∧ 5 < 2 ^ w ∧ 6 < 2 ^ w ∧ 9 < 2 ^ w ∧ 10 < 2 ^ w ∧ 13 < 2 ^ w) ∧
    (hp + 0 < 2 ^ w ∧ hp + 1 < 2 ^ w ∧ hp + 2 < 2 ^ w ∧ hp + 3 < 2 ^ w ∧ hp + 4 < 2 ^ w ∧
     hp + 5 < 2 ^ w ∧ hp + 5 + apexMax < 2 ^ w ∧ hp + 5 + apexMax + n < 2 ^ w) ∧
    (hp + 5 + apexMax + n + p2 < 2 ^ w ∧
     hp + 5 + apexMax + n + p2 + p2 < 2 ^ w ∧
     hp + 5 + apexMax + n + p2 + p2 + p2 < 2 ^ w ∧
     hp + 5 + apexMax + n + p2 + p2 + p2 + p2 < 2 ^ w ∧
     hp + 5 + apexMax + n + 4 * p2 < 2 ^ w ∧
     hp + 5 + apexMax + n + 4 * p2 + n < 2 ^ w ∧
     hp + 5 + apexMax + n + 4 * p2 + n + m < 2 ^ w ∧
     hp + 5 + apexMax + n + 4 * p2 + n + m + 0 < 2 ^ w ∧
     hp + 5 + apexMax + n + 4 * p2 + n + m + 1 < 2 ^ w ∧
     hp + 5 + apexMax + n + 4 * p2 + n + m + 1 + peelSz < 2 ^ w ∧
     hp + 5 + apexMax + n + 4 * p2 + n + m + 1 + peelSz + p2Sz < 2 ^ w) ∧
    (k + 2 < 2 ^ w ∧ 5 * k < 2 ^ w ∧ 5 * k + 4 < 2 ^ w ∧
     13 * n < 2 ^ w ∧ 6 * m < 2 ^ w ∧ 13 * n + 6 * m < 2 ^ w ∧
     13 * n + 6 * m + 13 < 2 ^ w ∧ 9 * k < 2 ^ w ∧
     13 * n + 6 * m + 13 + 9 * k < 2 ^ w ∧
     k * (k + 2) < 2 ^ w ∧ 2 * (k * (k + 2)) < 2 ^ w ∧
     13 * n + 6 * m + 13 + 9 * k + 2 * (k * (k + 2)) < 2 ^ w ∧
     (5 * k + 4) * n < 2 ^ w ∧
     13 * n + 6 * m + 13 + 9 * k + 2 * (k * (k + 2)) + (5 * k + 4) * n < 2 ^ w ∧
     9 * n < 2 ^ w ∧ 13 * m < 2 ^ w ∧ 9 * n + 13 * m < 2 ^ w ∧ 9 * n + 13 * m + 10 < 2 ^ w) := by
  refine ⟨⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩,
    ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩,
    ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
     by wr_omega, by wr_omega, by wr_omega⟩,
    ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
     by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
     by wr_omega, by wr_omega⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem claim13AMain_meets {w C_disk : ℕ} {prog : Program}
    {f markWallP peelLoopP phase2P : ℕ}
    (hproc : prog.procs[f]? = some (claim13AMain markWallP peelLoopP phase2P))
    (hmarkW : Meets w prog markWallP ((markWallMasksSpec w).withCost fun a _ =>
      markWallMasksCost a.G.n a.G.m))
    (hpeel : Meets w prog peelLoopP ((claim13APeelLoopSpec w).withCost fun a _ =>
      claim13APeelLoopCost a.G.n a.G.m a.p))
    (hphase2 : Meets w prog phase2P ((claim13APhase2Spec w C_disk).withCost fun x _ =>
      claim13APhase2Cost C_disk x.1.G.n x.1.G.m x.2.2.2.1)) :
    Meets w prog f (claim13ASpec w C_disk) := by
  sep_enter a with hgfit hQ_w ht_w hl_w hoh hvh hov hvv hohe hhE hove hvE hbt hhpfit hw4
  rcases a with ⟨G, hG, p, h, hh, W, rem⟩
  dsimp only at *
  let Q := claim13AHeight p h
  let t := claim13AT p
  let step := claim13AStep p h
  let j0 := claim13AJ0 p h
  let k := GM13.theorem_9_3_boundK p
  let l := GM13.theorem_7_7_boundL p
  let B := claim13ABudget C_disk p G
  change hp + B + rem < 2 ^ w at hhpfit
  change Q < 2 ^ w at hQ_w
  change t < 2 ^ w at ht_w
  change l < 2 ^ w at hl_w
  have hQ3 : 3 ≤ Q := claim13AHeight_ge_three p h
  have hGenc_len : G.encode.length = 2 + G.m + G.m := by
    have := graph_encode_length G; wr_omega
  have hG0 : G.encode[0]'(by wr_omega) = G.n := by simp [Graph.encode]
  have hG1 : G.encode[1]'(by wr_omega) = G.m := by simp [Graph.encode, encPairs, Graph.m]
  have hB_def : B = claim13ASpaceNM C_disk p G.n G.m + claim13ATimeNM C_disk p G.n G.m + 100 := rfl
  have hSp_le_B : claim13ASpaceNM C_disk p G.n G.m ≤ B := by wr_omega
  have hp2_w : p * p < 2 ^ w := by
    have : 4 * (p * p) ≤ claim13ASpaceNM C_disk p G.n G.m := by unfold claim13ASpaceNM; dsimp only; wr_omega
    wr_omega
  have h4p2_w : 4 * (p * p) < 2 ^ w := by
    have : 4 * (p * p) ≤ claim13ASpaceNM C_disk p G.n G.m := by unfold claim13ASpaceNM; dsimp only; wr_omega
    wr_omega
  have hw2 : 2 < 2 ^ w := by wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step; rw [hG0] at hn; subst hn
  sep_step; rw [hG1] at hm; subst hm
  sep_step -- p2 := p * p
  sep_step -- if p < 2
  · -- Branch `p < 2` (`p = 0` or `p = 1`): empty apex set, empty flat table!
    have hch0 : p.choose 2 = 0 := by
      have : p = 0 ∨ p = 1 := by wr_omega
      rcases this with rfl | rfl <;> rfl
    have hsp_small : 5 + G.n + 4 * (p * p) ≤ B := by
      have : 5 + G.n + 4 * (p * p) ≤ claim13ASpaceNM C_disk p G.n G.m := by
        unfold claim13ASpaceNM; dsimp only; wr_omega
      wr_omega
    have hhp5_w : hp + 5 < 2 ^ w := by wr_omega
    have hmz_w : hp + 5 + G.n < 2 ^ w := by wr_omega
    have hout_w : hp + 5 + G.n + p * p + p * p + p * p + p * p < 2 ^ w := by wr_omega
    wr_set extra := B - (5 + G.n + 4 * (p * p))
    have hfree_eq : B + rem = 5 + (G.n + (4 * (p * p) + (rem + extra))) := by
      dsimp only [extra]; wr_omega
    sep_apply (congrArg (Assn.free hp) hfree_eq)
    sep_apply ca_free_split hp 5 (G.n + (4 * (p * p) + (rem + extra)))
    sep_apply ca_free_split (hp + 5) G.n (4 * (p * p) + (rem + extra))
    sep_apply ca_free_split (hp + 5 + G.n) (4 * (p * p)) (rem + extra)
    sep_apply ca_free_split (hp + 5 + G.n + 4 * (p * p)) rem extra
    sep_apply ca_free_five hp
    sep_apply ca_free_eq_list (hp + 5) G.n
    sep_apply ca_free_eq_list (hp + 5 + G.n) (4 * (p * p))
    sep_step -- pZList := hp + 5
    sep_step -- pMz := hp + 5
    sep_step; subst hpOutTbl
    sep_step -- vEnd := pOutTbl + p2 + p2 + p2 + p2
    have hvEnd_eq : hp + 5 + G.n + p * p + p * p + p * p + p * p = hp + 5 + G.n + 4 * (p * p) := by wr_omega
    rw [hvEnd_eq] at hvEnd; subst hvEnd
    sep_step -- mem[hp + 0] := 0
    sep_step -- mem[hp + 1] := pZList
    sep_step -- mem[hp + 2] := pMz
    sep_step -- mem[hp + 3] := 0
    sep_step -- mem[hp + 4] := pOutTbl
    have hmz_iff : ∀ v < G.n, (List.replicate G.n 0).getD v 0 ≠ 0 ↔ v ∈ (∅ : Finset ℕ) := by
      intro v hv
      rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
      simp
    have hmark_empty : markSet (List.replicate G.n 0) = ((∅ : Finset ℕ) : Set ℕ) := by
      ext v; simp only [markSet, Set.mem_ofPred_eq, List.length_replicate, Finset.coe_empty,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨hv, hne⟩
      rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate] at hne
      exact hne rfl
    have hnoKp_small : ¬ (Wall.completeGraph p).HasMinor G →
        ∃ (hfc : (0 : ℕ) = p ^ 2),
          let W_sub : Fin (p ^ 2) → Wall G h h :=
            fun i => candSubwallInterior hh W (Fin.elim0 (i.cast hfc.symm))
          ∃ hdisjZ : ∀ i : Fin (p ^ 2), Disjoint (W_sub i).verts ((∅ : Finset ℕ) : Set ℕ),
            Pairwise (fun i j : Fin (p ^ 2) => Disjoint (W_sub i).verts (W_sub j).verts) ∧
            (∀ i : Fin (p ^ 2), (W_sub i).IsProperSubwall W) ∧
            (∀ i : Fin (p ^ 2), ((W_sub i).toDeleteVerts (hdisjZ i)).IsFlat) ∧
            (∀ i : Fin (p ^ 2),
              ((W_sub i).toDeleteVerts (hdisjZ i)).compassVerts ∩ W.verts ⊆ (W_sub i).verts) ∧
            Pairwise (fun i j : Fin (p ^ 2) =>
              Disjoint ((W_sub i).toDeleteVerts (hdisjZ i)).compassVerts
                       ((W_sub j).toDeleteVerts (hdisjZ j)).compassVerts) := by
      intro hnoKp
      have hp01 : p = 0 ∨ p = 1 := by wr_omega
      rcases hp01 with rfl | rfl
      · exact ⟨rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      · exact (hnoKp (completeGraph_one_hasMinor_of_pos (wall_n_pos (by wr_omega) W))).elim
    have hB_ge_100 : 100 ≤ B := by wr_omega
    clear hmarkW hpeel hphase2
    refine SE.ret (v := hp + 5 + G.n + 4 * (p * p)) (EvalsTo.reg _)
      (by rfl : (((Expr.reg _).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
    dsimp only [Outcome.value]
    refine claim13AMain_post_le (a := ⟨G, hG, p, h, hh, W, rem⟩)
      g oh vh ov vv ohe hE ove vE bt hp 0 (hp + 5) (hp + 5) 0 (hp + 5 + G.n)
      ∅ [] (List.replicate G.n 0) (List.replicate (4 * (p * p)) 0) []
      ⟨rfl, by change hp + 5 + G.n + 4 * (p * p) ≤ hp + B; wr_omega,
        by simp; wr_omega, by wr_omega, by simp; wr_omega, by wr_omega, rfl,
        fun _ h => by simp at h, by simp [hch0],
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, List.length_replicate, hmz_iff, hmark_empty,
        Nat.zero_le _, List.length_replicate,
        ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ⟨rfl, fun i _ => Fin.elim0 i⟩,
          fun i _ => Fin.elim0 i, hnoKp_small⟩⟩ ?_
    simp only [flatRenditionsAssn, Assn.list_nil, mul_one,
      List.prod_cons, List.prod_nil]
    sep_entail
  · -- Branch `2 ≤ p`: full Claim 13.A algorithm!
    have hp2_ge : 2 ≤ p := by wr_omega
    obtain ⟨H_drawn, H_sub, hfig, hHG, hW_V, hW_E, hsub, _hsub_h, hdist, hmatch⟩ :=
      candSubwalls_gm13_spec hG W
    have hmatch3 : ∀ a : Fin (claim13AT p),
        (candSubwall W a).verts = V((H_sub a).graph) ∧
        (candSubwall W a).perimeterVerts = V((H_sub a).perimeter) ∧
        (candSubwall W a).insideVerts = (H_sub a).insideVerts := fun a =>
      ⟨(hmatch a).1, (hmatch a).2.1, (hmatch a).2.2.1⟩
    wr_set apexMax_v := p.choose 2
    wr_set p2_v := p * p
    wr_set peelSz_v := peelWsSize G.n G.m k
    wr_set p2Sz_v := phase2WsSize G.n G.m
    wr_set arenaSize := (t + p2_v) * flatTestCoreBudgetNM C_disk G.n G.m
    wr_set extraRem := B - claim13ASpaceNM C_disk p G.n G.m
    have hSp_eq : claim13ASpaceNM C_disk p G.n G.m =
        5 + apexMax_v + G.n + 4 * p2_v + G.n + G.m + 1 + peelSz_v + p2Sz_v + arenaSize := by
      unfold claim13ASpaceNM; rfl
    have hB_free_eq : B + rem =
        5 + (apexMax_v + (G.n + (4 * p2_v + (G.n + (G.m + (1 + (peelSz_v + (p2Sz_v + (arenaSize + (extraRem + rem)))))))))) := by
      dsimp only [extraRem]; wr_omega
    -- Carve the single `Assn.free hp (B + rem)` into all buffers
    sep_apply (congrArg (Assn.free hp) hB_free_eq)
    sep_apply ca_free_split hp 5 _
    sep_apply ca_free_split (hp + 5) apexMax_v _
    sep_apply ca_free_split (hp + 5 + apexMax_v) G.n _
    sep_apply ca_free_split (hp + 5 + apexMax_v + G.n) (4 * p2_v) _
    sep_apply ca_free_split (hp + 5 + apexMax_v + G.n + 4 * p2_v) G.n _
    sep_apply ca_free_split (hp + 5 + apexMax_v + G.n + 4 * p2_v + G.n) G.m _
    sep_apply ca_free_split (hp + 5 + apexMax_v + G.n + 4 * p2_v + G.n + G.m) 1 _
    sep_apply ca_free_split (hp + 5 + apexMax_v + G.n + 4 * p2_v + G.n + G.m + 1) peelSz_v _
    sep_apply ca_free_split (hp + 5 + apexMax_v + G.n + 4 * p2_v + G.n + G.m + 1 + peelSz_v) p2Sz_v _
    sep_apply ca_free_five hp
    sep_apply ca_free_eq_list (hp + 5) apexMax_v
    sep_apply ca_free_eq_list (hp + 5 + apexMax_v) G.n
    sep_apply ca_free_eq_list (hp + 5 + apexMax_v + G.n) (4 * p2_v)
    sep_apply ca_free_eq_list (hp + 5 + apexMax_v + G.n + 4 * p2_v) G.n
    sep_apply ca_free_eq_list (hp + 5 + apexMax_v + G.n + 4 * p2_v + G.n) G.m
    sep_apply ca_free_one (hp + 5 + apexMax_v + G.n + 4 * p2_v + G.n + G.m)
    sep_apply ca_free_le_block (hp + 5 + apexMax_v + G.n + 4 * p2_v + G.n + G.m + 1) peelSz_v
    sep_apply ca_free_le_block (hp + 5 + apexMax_v + G.n + 4 * p2_v + G.n + G.m + 1 + peelSz_v) p2Sz_v
    -- Hide the 21-existential postcondition during Calls 1–3 so `sep_step` never traverses it
    refine ca_hide_post fun Q_post hQ_post => ?_
    -- Pre-prove word-fit bounds for pointer and size arithmetic (isolated from `claim13ABudget`)
    have hSp_lt : hp + (5 + apexMax_v + G.n + 4 * p2_v + G.n + G.m + 1 + peelSz_v + p2Sz_v + arenaSize) + (extraRem + rem) < 2 ^ w := by
      have : claim13ASpaceNM C_disk p G.n G.m + extraRem = B := by dsimp only [extraRem]; wr_omega
      rw [← hSp_eq]; wr_omega
    have hvEnd_budget : hp + 5 + apexMax_v + G.n + 4 * p2_v + G.n + G.m + 1 + peelSz_v + p2Sz_v + arenaSize ≤ hp + B := by
      have : 5 + apexMax_v + G.n + 4 * p2_v + G.n + G.m + 1 + peelSz_v + p2Sz_v + arenaSize =
          claim13ASpaceNM C_disk p G.n G.m := hSp_eq.symm
      wr_omega
    have hgfit2 : g + 1 + 1 + (G.m + G.m) < 2 ^ w := by clear * - hgfit hGenc_len; wr_omega
    clear hhpfit hB_def hSp_le_B hB_free_eq
    have hapex_eq : p * (p - 1) / 2 = apexMax_v := (Nat.choose_two_right p).symm
    have hpm1_w : p * (p - 1) < 2 ^ w := by
      have : p * (p - 1) ≤ p * p := Nat.mul_le_mul_left p (Nat.sub_le p 1)
      clear * - this hp2_w; wr_omega
    have hpm1_sub_w : p - 1 < 2 ^ w :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_left (p - 1) (by wr_omega : 0 < p)) hpm1_w
    have hhp2_w : h + h + 3 < 2 ^ w := by
      have := claim13AR0_add_le p h 0 (by unfold claim13AT; positivity)
      clear * - this hQ_w; wr_omega
    have h2h_w : h + h < 2 ^ w := by clear * - hhp2_w; wr_omega
    have hpeel_arith : 13 * G.n + 6 * G.m + 13 + 9 * k + 2 * (k * (k + 2)) + (5 * k + 4) * G.n = peelSz_v :=
      ca_peelSz_eq G.n G.m k
    have hp2_arith : 9 * G.n + 13 * G.m + 10 = p2Sz_v := (phase2WsSize_eq G.n G.m).symm
    obtain ⟨⟨hw3, hw5, hw6, hw9, hw10, hw13⟩,
      ⟨hhp0_w, hhp1_w, hhp2_w', hhp3_w, hhp4_w, hhp5_w, hzList_fit_v, hmz_fit⟩,
      ⟨hout1_w, hout2_w, hout3_w, hout4_w, houtTbl_fit_v, hmW_fit, hwe_fit, hst0_w, hst_fit,
       hpeelWs_fit_v, hp2Ws_fit_v⟩,
      ⟨hcap_w, hk5_w, hk54_w, hn13_1, hm6_1, hnm_1, hnm13_1, hk9_1, hnm13k9_1,
       hkcap_w, hkcap2_w, hpeel_pre, hk54n_w, hn13_w, hn9_w, hm13_1, hnm913_w, hm13_w⟩⟩ :=
      ca_main_ptr_bounds hpeel_arith hp2_arith hSp_lt
    have hzList_fit : (hp + 5) + p.choose 2 < 2 ^ w := hzList_fit_v
    have houtTbl_fit : (hp + 5 + apexMax_v + G.n) + 4 * (p * p) < 2 ^ w := houtTbl_fit_v
    have hpeelWs_fit : (hp + 5 + apexMax_v + G.n + 4 * p2_v + G.n + G.m + 1) + peelWsSize G.n G.m k < 2 ^ w := hpeelWs_fit_v
    have hp2Ws_fit : (hp + 5 + apexMax_v + G.n + 4 * p2_v + G.n + G.m + 1 + peelSz_v) + phase2WsSize G.n G.m < 2 ^ w := hp2Ws_fit_v
    have hzList_len : (List.replicate apexMax_v 0).length = p.choose 2 := List.length_replicate
    have houtTbl_len : (List.replicate (4 * p2_v) 0).length = 4 * (p * p) := List.length_replicate
    -- Step through pointer setup and substitute each local pointer immediately
    sep_step; rw [hapex_eq] at hapexMax; subst hapexMax
    sep_step -- hp2 := h + h + 3
    have hhp2_eq : h + h + 3 = 2 * h + 3 := by wr_omega
    rw [hhp2_eq] at hhp2; subst hhp2
    sep_step -- pZList := hp + 5
    sep_step; try subst hpMz
    sep_step; try subst hpOutTbl
    sep_step; have h4p2_eq : hp + 5 + apexMax_v + G.n + p * p + p * p + p * p + p * p =
        hp + 5 + apexMax_v + G.n + 4 * p2_v := by dsimp only [p2_v]; wr_omega
    rw [h4p2_eq] at hpMW; subst hpMW
    sep_step; try subst hpWe
    sep_step; try subst hstateBuf
    sep_step; try subst hpPeelWs
    sep_step; try subst hcap
    sep_step; try subst hk54
    sep_step; rw [hpeel_arith] at hpeelSz; subst hpeelSz
    sep_step; try subst hp2Ws
    sep_step; rw [hp2_arith] at hp2Sz; subst hp2Sz
    sep_step; try subst houtArena
    -- Call 1: `markWallMasks`
    sep_step from (⟨G, Q, W, List.replicate G.n 0, List.replicate G.m 0⟩ : MarkWallArg)
      with hMW_len hMW_set hWE_len hWE_set
    have hMW_gm : markSet M_W' = V(H_drawn.graph) := by rw [hMW_set, hW_V]
    have hWE_gm : ∀ j < G.m, we'.getD j 0 ≠ 0 ↔ j ∈ E(H_drawn.graph) := by
      intro j hj
      have := Set.ext_iff.mp (hWE_set.trans hW_E.symm) j
      simpa only [markSet, Set.mem_ofPred_eq, hWE_len, hj, true_and] using this
    -- Call 2: `claim13APeelLoop`
    sep_step from (⟨G, hG, p, h, W, H_drawn, H_sub, we', List.replicate apexMax_v 0, M_W'⟩ : PeelLoopArg)
      with hzCnt_le hmz'_len hzList'_len hZ_ex
    rcases hZ_ex with ⟨Z, hZ_lt, hZ_card, hZ_mz, hZ_mark, hZ_mem, hZ_inj, hpeel_noKp⟩
    -- Call 3: `claim13APhase2`
    let d_fs : FlatScanData := ⟨G, hG, p, h, hh, W, H_drawn, H_sub, we', mz', Z, M_W'⟩
    have hD_fs : FlatScanDataValid d_fs :=
      ⟨hp2_ge, hfig, hHG, hW_V, hWE_len, hWE_gm, hmz'_len, hZ_mz, hZ_lt, hMW_len, hMW_gm,
        hsub, hdist, hmatch⟩
    let p2Pt : Phase2Ptrs :=
      ⟨g, oh, vh, ov, vv, bt,
       hp + 5 + apexMax_v + G.n + 4 * p2_v,
       hp + 5 + apexMax_v + G.n + 4 * p2_v + G.n,
       hp + 5 + apexMax_v,
       hp + 5 + apexMax_v + G.n + 4 * p2_v + G.n + G.m + 1 + peelSz_v,
       hp + 5 + apexMax_v + G.n,
       hp + 5 + apexMax_v + G.n + 4 * p2_v + G.n + G.m + 1 + peelSz_v + p2Sz_v,
       hp + 5 + apexMax_v + G.n + 4 * p2_v + G.n + G.m⟩
    have harena_fit2 : p2Pt.outArena + (t + p * p) * flatTestCoreBudgetNM C_disk G.n G.m + (extraRem + rem) < 2 ^ w := by
      change p2Pt.outArena + arenaSize + (extraRem + rem) < 2 ^ w
      dsimp only [p2Pt]; clear * - hSp_lt; wr_omega
    sep_step from ⟨d_fs, p2Pt, extraRem + rem, t, step, j0, 0, List.replicate (4 * p2_v) 0⟩
      with hfc_le hvEnd_le_arena hOT'_len hex_sel
    -- Split `Assn.free vEnd (extraRem + rem)` into `Assn.free vEnd rem` + dropped `extraRem`
    have hfree_end : Assn.free vEnd (extraRem + rem) =
        Assn.free vEnd rem * Assn.free (vEnd + rem) extraRem := by
      rw [Nat.add_comm extraRem rem]; exact ca_free_split vEnd rem extraRem
    sep_apply hfree_end
    -- Read `vEnd := mem[stateBuf + 0]` and write 5-word header
    sep_apply (show (p2Pt.stateBuf ↦ vEnd) =
      ((hp + 5 + apexMax_v + G.n + 4 * p2_v + G.n + G.m) + 0 ↦ vEnd) by simp [p2Pt])
    sep_apply (show (hp ↦ 0) = (hp + 0 ↦ 0) by simp)
    sep_step -- vEnd := mem[stateBuf + 0]
    sep_step -- mem[hp + 0] := zCnt
    sep_step -- mem[hp + 1] := pZList
    sep_step -- mem[hp + 2] := pMz
    sep_step -- mem[hp + 3] := flatCnt
    sep_step -- mem[hp + 4] := pOutTbl
    sep_apply (show (hp + 0 ↦ zCnt) = (hp ↦ zCnt) by simp)
    -- Derive full `claim_13_A` conclusion via `claim13A_pigeonhole_and_sound`
    rcases hex_sel with ⟨sel, hsel_mono, hsel_good, hOT_val, hsl_val, hsel_comp⟩
    have hnoKp_full := claim13A_pigeonhole_and_sound hG hp2_ge hh W hfig hHG hW_V hsub hdist hmatch
      hfc_le hsel_mono hsel_good hsel_comp hpeel_noKp
    have hvEnd_le_B : vEnd ≤ hp + B := by
      dsimp only [p2Pt, d_fs] at hvEnd_le_arena
      change vEnd ≤ hp + 5 + apexMax_v + G.n + 4 * p2_v + G.n + G.m + 1 + peelSz_v + p2Sz_v + arenaSize at hvEnd_le_arena
      clear * - hvEnd_le_arena hvEnd_budget; wr_omega
    have htot_z := ca_time_split_int C_disk p G.n G.m
    have hsp_nn : (0 : ℤ) ≤ (claim13ASpaceNM C_disk p G.n G.m : ℤ) := Nat.cast_nonneg _
    subst hQ_post
    clear hmarkW hpeel hphase2 hD_fs hfig hHG hW_V hW_E hsub hdist hmatch hmatch3 hWE_gm
      hsel_good hsel_comp hpeel_noKp
    refine SE.ret (v := vEnd) (EvalsTo.reg _)
      (by rfl : (((Expr.reg _).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
    dsimp only [Outcome.value]
    refine claim13AMain_post_le (a := ⟨G, hG, p, h, hh, W, rem⟩)
      g oh vh ov vv ohe hE ove vE bt hp
      zCnt (hp + 5) (hp + 5 + apexMax_v) flatCnt (hp + 5 + apexMax_v + G.n)
      Z zList' mz' outTbl' slots
      ⟨rfl, hvEnd_le_B,
        by rw [hzList'_len]; wr_omega, by wr_omega, by rw [hOT'_len]; wr_omega,
        hzCnt_le, hZ_card, hZ_lt, hzList'_len, hZ_mem, hZ_inj,
        hmz'_len, hZ_mz, hZ_mark, hfc_le, hOT'_len,
        ⟨sel, hsel_mono, hOT_val, hsl_val, hnoKp_full⟩⟩ ?_
    simp only [List.prod_cons, List.prod_nil, mul_one]
    sep_entail
    dsimp only [B, claim13ABudget, d_fs, t]
    wr_linarith only [htot_z, hsp_nn]

/-! ## 5. Linkable `Module String` and Main Theorem `claim13A_algo` -/

/-- Self-contained deterministic module for Claim 13.A (prefix `"ca_"`), parameterized only by the
linked name of `flatTestCore` (`ftCoreName`). Link alongside `incMod`, `arrayMod`, and the
`"caft_"`-renamed module from `flatTest_algo hDisk`. -/
def claim13AMod (ftCoreName : String) : Module String :=
  ⟨[("ca_zeroArr", fun _ => zeroArr),
    ("ca_paintMask", fun _ => paintMask),
    ("ca_copySlice", fun _ => copySlice),
    ("ca_copyWithin", fun _ => copyWithin),
    ("ca_copyWithinRev", fun _ => copyWithinRev),
    ("ca_markOffWallSlice", fun _ => markOffWallSlice),
    ("ca_findInSlice", fun _ => findInSlice),
    ("ca_spiderCoversSkip", fun _ => spiderCoversSkip),
    ("ca_markSlice", fun _ => markSlice),
    ("ca_diffMask", fun _ => diffMask),
    ("ca_buildOffWallGraph", fun _ => buildOffWallGraph),
    ("ca_markSubwallHoriz", fun idx => markSubwallHoriz (idx "ca_markSlice")),
    ("ca_markSubwallVert", fun idx => markSubwallVert (idx "ca_markSlice")),
    ("ca_markSubwallMasks", fun idx => markSubwallMasks (idx "ca_zeroArr")
      (idx "ca_markSubwallHoriz") (idx "ca_markSubwallVert") (idx "ca_diffMask")),
    ("ca_markWallMasks", fun idx => markWallMasks (idx "ca_zeroArr") (idx "ca_markSlice")),
    ("ca_masksDisjoint", fun _ => masksDisjoint),
    ("ca_readSubwallCorners", fun _ => readSubwallCorners),
    ("ca_escapeScan", fun _ => escapeScan),
    ("ca_escapeReconstruct", fun _ => escapeReconstruct),
    ("ca_escapeBfs", fun idx => escapeBfs (idx "ca_escapeScan") (idx "ca_escapeReconstruct")),
    ("ca_spiderMarkRow", fun idx => spiderMarkRow (idx "ca_markOffWallSlice")),
    ("ca_spiderRebuildMF", fun idx => spiderRebuildMF (idx "ca_zeroArr") (idx "ca_spiderMarkRow")),
    ("ca_spiderFindHitRow", fun idx => spiderFindHitRow (idx "ca_findInSlice")),
    ("ca_spiderFindHit", fun idx => spiderFindHit (idx "ca_spiderFindHitRow")),
    ("ca_swapPopRaySlot", fun _ => swapPopRaySlot),
    ("ca_spiderDropRay", fun idx => spiderDropRay (idx "ca_swapPopRaySlot")
      (idx "ca_copyWithin") (idx "ca_copyWithinRev")),
    ("ca_spiderExtendCase4", fun idx => spiderExtendCase4 (idx "ca_copySlice")
      (idx "ca_copyWithinRev") (idx "ca_spiderDropRay")),
    ("ca_spiderExtend", fun idx => spiderExtend (idx "ca_copySlice") (idx "ca_copyWithin")
      (idx "ca_copyWithinRev") (idx "ca_spiderFindHit") (idx "ca_spiderExtendCase4")),
    ("ca_spiderCoversOne", fun idx => spiderCoversOne (idx "ca_spiderCoversSkip")),
    ("ca_spiderIsCovered", fun idx => spiderIsCovered (idx "ca_spiderCoversOne")),
    ("ca_spiderAllCovered", fun idx => spiderAllCovered (idx "ca_spiderIsCovered")),
    ("ca_spiderEraseSpider", fun idx => spiderEraseSpider (idx "ca_copyWithin")),
    ("ca_spiderFindRedSpider", fun idx => spiderFindRedundantSpider (idx "ca_spiderAllCovered")),
    ("ca_spiderFindRedLeafInRow", fun idx => spiderFindRedLeafInRow (idx "ca_spiderAllCovered")),
    ("ca_spiderFindRedLeaf", fun idx => spiderFindRedLeaf (idx "ca_spiderFindRedLeafInRow")),
    ("ca_spiderPruneStep", fun idx => spiderPruneStep (idx "ca_spiderFindRedSpider")
      (idx "ca_spiderFindRedLeaf") (idx "ca_spiderEraseSpider") (idx "ca_spiderDropRay")),
    ("ca_spiderPrune", fun idx => spiderPrune (idx "ca_spiderPruneStep")),
    ("ca_spiderPrepareMasks", fun _ => spiderPrepareMasks),
    ("ca_spiderCountLeafOcc", fun idx => spiderCountLeafOcc (idx "ca_findInSlice")),
    ("ca_spiderScanRowHighDeg", fun idx => spiderScanRowHighDeg (idx "ca_spiderCountLeafOcc")),
    ("ca_spiderFindHighDeg", fun idx => spiderFindHighDeg (idx "ca_spiderScanRowHighDeg")),
    ("ca_spiderProcessOneStep", fun idx => spiderProcessOneStep (idx "ca_spiderIsCovered")
      (idx "ca_spiderRebuildMF") (idx "ca_spiderPrepareMasks") (idx "ca_zeroArr")
      (idx "ca_escapeBfs") (idx "ca_spiderExtend") (idx "ca_spiderPrune")),
    ("ca_spiderFindApex", fun idx => spiderFindApex (idx "ca_spiderProcessOneStep")
      (idx "ca_spiderFindHighDeg")),
    ("ca_buildOffInc", fun idx => claim13ABuildOffInc (idx "ca_zeroArr")
      (idx "ca_buildOffWallGraph") (idx "incBuild")),
    ("ca_scanNonDivStep", fun idx => claim13AScanNonDivStep (idx "ca_zeroArr")
      (idx "ca_markSubwallMasks") (idx "ca_diffMask") (idx "ca_escapeBfs") (idx "ca_paintMask")),
    ("ca_scanNonDiv", fun idx => claim13AScanNonDiv (idx "ca_zeroArr") (idx "ca_scanNonDivStep")),
    ("ca_peelApexCall", fun idx => claim13APeelApexCall (idx "ca_spiderFindApex")),
    ("ca_peelApexBranch", fun idx => claim13APeelApexBranch (idx "ca_peelApexCall")),
    ("ca_peelRound", fun idx => claim13APeelRound (idx "ca_buildOffInc")
      (idx "ca_scanNonDiv") (idx "ca_peelApexBranch")),
    ("ca_peelLoop", fun idx => claim13APeelLoop (idx "ca_peelRound")),
    ("ca_emitInterior", fun idx => claim13AEmitInterior (idx "ca_markSubwallMasks")
      (idx "ca_readSubwallCorners") (idx ftCoreName)),
    ("ca_flatTestAndEmit", fun idx => claim13AFlatTestAndEmit (idx "ca_readSubwallCorners")
      (idx ftCoreName) (idx "ca_emitInterior")),
    ("ca_flatScanStep", fun idx => claim13AFlatScanStep (idx "ca_zeroArr")
      (idx "ca_markSubwallMasks") (idx "ca_diffMask") (idx "ca_masksDisjoint")
      (idx "ca_escapeBfs") (idx "ca_flatTestAndEmit")),
    ("ca_flatScan", fun idx => claim13AFlatScan (idx "ca_flatScanStep")),
    ("ca_phase2", fun idx => claim13APhase2 (idx "ca_buildOffInc")
      (idx "ca_zeroArr") (idx "ca_flatScan")),
    ("ca_main", fun idx => claim13AMain (idx "ca_markWallMasks")
      (idx "ca_peelLoop") (idx "ca_phase2"))]⟩

theorem claim13AMod_noRand (ftCoreName : String) : (claim13AMod ftCoreName).NoRand := by
  unfold claim13AMod; wram_no_rand

private def claim13AModNames : List String :=
  ["ca_zeroArr", "ca_paintMask", "ca_copySlice", "ca_copyWithin", "ca_copyWithinRev",
   "ca_markOffWallSlice", "ca_findInSlice", "ca_spiderCoversSkip", "ca_markSlice",
   "ca_diffMask", "ca_buildOffWallGraph", "ca_markSubwallHoriz", "ca_markSubwallVert",
   "ca_markSubwallMasks", "ca_markWallMasks", "ca_masksDisjoint", "ca_readSubwallCorners",
   "ca_escapeScan", "ca_escapeReconstruct", "ca_escapeBfs",
   "ca_spiderMarkRow", "ca_spiderRebuildMF", "ca_spiderFindHitRow", "ca_spiderFindHit",
   "ca_swapPopRaySlot", "ca_spiderDropRay", "ca_spiderExtendCase4", "ca_spiderExtend",
   "ca_spiderCoversOne", "ca_spiderIsCovered", "ca_spiderAllCovered", "ca_spiderEraseSpider",
   "ca_spiderFindRedSpider", "ca_spiderFindRedLeafInRow", "ca_spiderFindRedLeaf",
   "ca_spiderPruneStep", "ca_spiderPrune", "ca_spiderPrepareMasks", "ca_spiderCountLeafOcc",
   "ca_spiderScanRowHighDeg", "ca_spiderFindHighDeg", "ca_spiderProcessOneStep",
   "ca_spiderFindApex", "ca_buildOffInc", "ca_scanNonDivStep", "ca_scanNonDiv",
   "ca_peelApexCall", "ca_peelApexBranch", "ca_peelRound", "ca_peelLoop",
   "ca_emitInterior", "ca_flatTestAndEmit", "ca_flatScanStep", "ca_flatScan",
   "ca_phase2", "ca_main"]

private theorem claim13AMod_names (ftCoreName : String) :
    (claim13AMod ftCoreName).names = claim13AModNames := rfl

private theorem claim13A_base_nodup :
    (claim13AModNames ++ incMod.names ++ arrayMod.names).Nodup := by
  fast_names_nodup

private theorem claim13A_base_not_caft :
    ∀ y ∈ claim13AModNames ++ incMod.names ++ arrayMod.names,
      y.toList.take 5 ≠ "caft_".toList := by
  fast_names_no_prefix

/-- **Parameter-linear Word-RAM algorithm for Claim 13.A (`claim:flat-wall`, Section 13).**
Assuming `DiskContract`, there exist a fixed linear constant `C_disk` and ONE deterministic
linkable `Module String` `m` (`m.NoRand ∧ m.names.Nodup`), independent of `(p, h)`, whose entry
procedure `entry` meets `claim13ASpec w C_disk` at every word size `w`, in parameter-linear space
and time `claim13ABudget C_disk p G ≤ claim13AConst C_disk p * (G.size + 1)` with computable
`claim13AConst`. -/
theorem claim13A_algo (hDisk : DiskContract) :
    ∃ (C_disk : ℕ) (m : Module String) (entry : String),
      m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧
      ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), m.Placed prog idx →
        Meets w prog (idx entry) (claim13ASpec w C_disk) := by
  obtain ⟨C_disk, mFT, coreEntry, _mainEntry, hFTNoRand, hFTNodup, _hCoreIn, _, hFTMeets⟩ :=
    flatTest_algo hDisk
  let mFT' := renameModule (fun s => "caft_" ++ s) mFT
  let mCA := claim13AMod ("caft_" ++ coreEntry)
  let mAll : Module String :=
    ⟨mCA.procs ++ incMod.procs ++ arrayMod.procs ++ mFT'.procs⟩
  have hNoRand : mAll.NoRand := by
    intro q hq idx
    simp only [mAll, List.mem_append] at hq
    rcases hq with ((hq | hq) | hq) | hq
    · exact claim13AMod_noRand _ q hq idx
    · exact incMod_noRand q hq idx
    · exact (by unfold arrayMod; wram_no_rand : arrayMod.NoRand) q hq idx
    · exact renameModule_noRand _ hFTNoRand q hq idx
  have hBaseNodup : (mCA.names ++ incMod.names ++ arrayMod.names).Nodup := by
    rw [claim13AMod_names]; exact claim13A_base_nodup
  have hDisjFT : ∀ x ∈ mCA.names ++ incMod.names ++ arrayMod.names, x ∉ mFT'.names := by
    intro x hx hxf
    rw [claim13AMod_names] at hx
    rw [renameModule_names, List.mem_map] at hxf
    rcases hxf with ⟨s, _, rfl⟩
    have hneq := claim13A_base_not_caft _ hx
    apply hneq
    simp [String.toList_append]
  have hNodup : mAll.names.Nodup := by
    have hnames : mAll.names =
        (mCA.names ++ incMod.names ++ arrayMod.names) ++ mFT'.names := by
      simp [mAll, Module.names, List.map_append, List.append_assoc]
    rw [hnames, List.nodup_append]
    refine ⟨hBaseNodup, renameModule_names_nodup (fun a b h => by simpa using h) hFTNodup,
      fun a ha b hb hab => hDisjFT a ha (hab ▸ hb)⟩
  refine ⟨C_disk, mAll, "ca_main", hNoRand, hNodup,
    by simp [mAll, mCA, claim13AMod, Module.names], ?_⟩
  intro w prog idx hpAll
  have hpCA : mCA.Placed prog idx := fun n b hq => hpAll n b (by simp [mAll, hq])
  have hpInc : incMod.Placed prog idx := fun n b hq => hpAll n b (by simp [mAll, hq])
  have hpArr : arrayMod.Placed prog idx := fun n b hq => hpAll n b (by simp [mAll, hq])
  have hpFT' : mFT'.Placed prog idx := fun n b hq => hpAll n b (by simp [mAll, hq])
  have hpFT : mFT.Placed prog (idx ∘ fun s => "caft_" ++ s) := placed_of_renameModule hpFT'
  by_cases hw : 1 < 2 ^ w
  · have hFTCore : Meets w prog (idx ("caft_" ++ coreEntry)) (flatTestCoreSpec w C_disk) :=
      (hFTMeets w prog (idx ∘ fun s => "caft_" ++ s) hpFT).1
    have hPre := prefixSums_meets (w := w)
      (arrayMod_get hpArr (n := "prefixSums") (s := prefixSums) (by first | mem_step | simp [arrayMod]))
    have hIncBuild := incBuild_meets hw
      (hpInc.get (n := "incBuild")
        (b := fun idx => incBuild (idx "incCount") (idx "prefixSums") (idx "incFill"))
        (by first | mem_step | simp [incMod]))
      (incCount_meets hw (hpInc.get (n := "incCount") (b := fun _ => incCount) (by first | mem_step | simp [incMod])))
      hPre
      (incFill_meets hw (hpInc.get (n := "incFill") (b := fun _ => incFill) (by first | mem_step | simp [incMod])))
    have hZeroArr := zeroArr_meets (w := w)
      (hpCA.get (n := "ca_zeroArr") (b := fun _ => zeroArr) (by first | mem_step | simp [mCA, claim13AMod]))
    have hZeroBlk := zeroBlock_meets (w := w)
      (hpCA.get (n := "ca_zeroArr") (b := fun _ => zeroArr) (by first | mem_step | simp [mCA, claim13AMod]))
    have hPaint := paintMask_meets (w := w)
      (hpCA.get (n := "ca_paintMask") (b := fun _ => paintMask) (by first | mem_step | simp [mCA, claim13AMod]))
    have hCopySl := copySlice_meets (w := w)
      (hpCA.get (n := "ca_copySlice") (b := fun _ => copySlice) (by first | mem_step | simp [mCA, claim13AMod]))
    have hCopyW := copyWithin_meets (w := w)
      (hpCA.get (n := "ca_copyWithin") (b := fun _ => copyWithin) (by first | mem_step | simp [mCA, claim13AMod]))
    have hCopyWR := copyWithinRev_meets (w := w)
      (hpCA.get (n := "ca_copyWithinRev") (b := fun _ => copyWithinRev) (by first | mem_step | simp [mCA, claim13AMod]))
    have hMarkOff := markOffWallSlice_meets (w := w)
      (hpCA.get (n := "ca_markOffWallSlice") (b := fun _ => markOffWallSlice) (by first | mem_step | simp [mCA, claim13AMod]))
    have hFindSl := findInSlice_meets (w := w)
      (hpCA.get (n := "ca_findInSlice") (b := fun _ => findInSlice) (by first | mem_step | simp [mCA, claim13AMod]))
    have hCovSkip := spiderCoversSkip_meets (w := w)
      (hpCA.get (n := "ca_spiderCoversSkip") (b := fun _ => spiderCoversSkip) (by first | mem_step | simp [mCA, claim13AMod]))
    have hMarkSl := markSlice_meets (w := w)
      (hpCA.get (n := "ca_markSlice") (b := fun _ => markSlice) (by first | mem_step | simp [mCA, claim13AMod]))
    have hDiff := diffMask_meets (w := w)
      (hpCA.get (n := "ca_diffMask") (b := fun _ => diffMask) (by first | mem_step | simp [mCA, claim13AMod]))
    have hBuildOff := buildOffWallGraph_meets (w := w)
      (hpCA.get (n := "ca_buildOffWallGraph") (b := fun _ => buildOffWallGraph) (by first | mem_step | simp [mCA, claim13AMod]))
    have hMarkH := markSubwallHoriz_meets
      (hpCA.get (n := "ca_markSubwallHoriz") (b := fun idx => markSubwallHoriz (idx "ca_markSlice"))
        (by first | mem_step | simp [mCA, claim13AMod])) hMarkSl
    have hMarkV := markSubwallVert_meets
      (hpCA.get (n := "ca_markSubwallVert") (b := fun idx => markSubwallVert (idx "ca_markSlice"))
        (by first | mem_step | simp [mCA, claim13AMod])) hMarkSl
    have hMarkSub := markSubwallMasks_meets
      (hpCA.get (n := "ca_markSubwallMasks")
        (b := fun idx => markSubwallMasks (idx "ca_zeroArr") (idx "ca_markSubwallHoriz")
          (idx "ca_markSubwallVert") (idx "ca_diffMask"))
        (by first | mem_step | simp [mCA, claim13AMod])) hZeroArr hMarkH hMarkV hDiff
    have hMarkWall := markWallMasks_meets
      (hpCA.get (n := "ca_markWallMasks")
        (b := fun idx => markWallMasks (idx "ca_zeroArr") (idx "ca_markSlice"))
        (by first | mem_step | simp [mCA, claim13AMod])) hZeroArr hMarkSl
    have hDisj := masksDisjoint_meets (w := w)
      (hpCA.get (n := "ca_masksDisjoint") (b := fun _ => masksDisjoint) (by first | mem_step | simp [mCA, claim13AMod]))
    have hCor := readSubwallCorners_meets (w := w)
      (hpCA.get (n := "ca_readSubwallCorners") (b := fun _ => readSubwallCorners) (by first | mem_step | simp [mCA, claim13AMod]))
    have hEscScan := escapeScan_meets (w := w)
      (hpCA.get (n := "ca_escapeScan") (b := fun _ => escapeScan) (by first | mem_step | simp [mCA, claim13AMod]))
    have hEscRec := escapeReconstruct_meets (w := w)
      (hpCA.get (n := "ca_escapeReconstruct") (b := fun _ => escapeReconstruct) (by first | mem_step | simp [mCA, claim13AMod]))
    have hEscBfs := escapeBfs_meets
      (hpCA.get (n := "ca_escapeBfs")
        (b := fun idx => escapeBfs (idx "ca_escapeScan") (idx "ca_escapeReconstruct"))
        (by first | mem_step | simp [mCA, claim13AMod])) hEscScan hEscRec
    have hSpMarkRow := spiderMarkRow_meets
      (hpCA.get (n := "ca_spiderMarkRow") (b := fun idx => spiderMarkRow (idx "ca_markOffWallSlice"))
        (by first | mem_step | simp [mCA, claim13AMod])) hMarkOff
    have hSpRebuild := spiderRebuildMF_meets
      (hpCA.get (n := "ca_spiderRebuildMF")
        (b := fun idx => spiderRebuildMF (idx "ca_zeroArr") (idx "ca_spiderMarkRow"))
        (by first | mem_step | simp [mCA, claim13AMod])) hZeroArr hSpMarkRow
    have hSpHitRow := spiderFindHitRow_meets
      (hpCA.get (n := "ca_spiderFindHitRow") (b := fun idx => spiderFindHitRow (idx "ca_findInSlice"))
        (by first | mem_step | simp [mCA, claim13AMod])) hFindSl
    have hSpHit := spiderFindHit_meets
      (hpCA.get (n := "ca_spiderFindHit") (b := fun idx => spiderFindHit (idx "ca_spiderFindHitRow"))
        (by first | mem_step | simp [mCA, claim13AMod])) hSpHitRow
    have hSwapPop := swapPopRaySlot_meets (w := w)
      (hpCA.get (n := "ca_swapPopRaySlot") (b := fun _ => swapPopRaySlot) (by first | mem_step | simp [mCA, claim13AMod]))
    have hSpDrop := spiderDropRay_meets
      (hpCA.get (n := "ca_spiderDropRay")
        (b := fun idx => spiderDropRay (idx "ca_swapPopRaySlot") (idx "ca_copyWithin") (idx "ca_copyWithinRev"))
        (by first | mem_step | simp [mCA, claim13AMod])) hSwapPop hCopyW hCopyWR
    have hSpExt4 := spiderExtendCase4_meets
      (hpCA.get (n := "ca_spiderExtendCase4")
        (b := fun idx => spiderExtendCase4 (idx "ca_copySlice") (idx "ca_copyWithinRev") (idx "ca_spiderDropRay"))
        (by first | mem_step | simp [mCA, claim13AMod])) hCopySl hCopyWR hSpDrop
    have hSpExt := spiderExtend_meets
      (hpCA.get (n := "ca_spiderExtend")
        (b := fun idx => spiderExtend (idx "ca_copySlice") (idx "ca_copyWithin")
          (idx "ca_copyWithinRev") (idx "ca_spiderFindHit") (idx "ca_spiderExtendCase4"))
        (by first | mem_step | simp [mCA, claim13AMod])) hCopySl hCopyW hCopyWR hSpHit hSpExt4
    have hSpCovOne := spiderCoversOne_meets
      (hpCA.get (n := "ca_spiderCoversOne") (b := fun idx => spiderCoversOne (idx "ca_spiderCoversSkip"))
        (by first | mem_step | simp [mCA, claim13AMod])) hCovSkip
    have hSpIsCov := spiderIsCovered_meets
      (hpCA.get (n := "ca_spiderIsCovered") (b := fun idx => spiderIsCovered (idx "ca_spiderCoversOne"))
        (by first | mem_step | simp [mCA, claim13AMod])) hSpCovOne
    have hSpAllCov := spiderAllCovered_meets
      (hpCA.get (n := "ca_spiderAllCovered") (b := fun idx => spiderAllCovered (idx "ca_spiderIsCovered"))
        (by first | mem_step | simp [mCA, claim13AMod])) hSpIsCov
    have hSpErase := spiderEraseSpider_meets
      (hpCA.get (n := "ca_spiderEraseSpider") (b := fun idx => spiderEraseSpider (idx "ca_copyWithin"))
        (by first | mem_step | simp [mCA, claim13AMod])) hCopyW
    have hSpRedSp := spiderFindRedSpider_meets
      (hpCA.get (n := "ca_spiderFindRedSpider")
        (b := fun idx => spiderFindRedundantSpider (idx "ca_spiderAllCovered"))
        (by first | mem_step | simp [mCA, claim13AMod])) hSpAllCov
    have hSpRedLeafRow := spiderFindRedLeafInRow_meets
      (hpCA.get (n := "ca_spiderFindRedLeafInRow")
        (b := fun idx => spiderFindRedLeafInRow (idx "ca_spiderAllCovered"))
        (by first | mem_step | simp [mCA, claim13AMod])) hSpAllCov
    have hSpRedLeaf := spiderFindRedLeaf_meets
      (hpCA.get (n := "ca_spiderFindRedLeaf")
        (b := fun idx => spiderFindRedLeaf (idx "ca_spiderFindRedLeafInRow"))
        (by first | mem_step | simp [mCA, claim13AMod])) hSpRedLeafRow
    have hSpPruneStep := spiderPruneStep_meets
      (hpCA.get (n := "ca_spiderPruneStep")
        (b := fun idx => spiderPruneStep (idx "ca_spiderFindRedSpider")
          (idx "ca_spiderFindRedLeaf") (idx "ca_spiderEraseSpider") (idx "ca_spiderDropRay"))
        (by first | mem_step | simp [mCA, claim13AMod])) hSpRedSp hSpRedLeaf hSpErase hSpDrop
    have hSpPrune := spiderPrune_meets
      (hpCA.get (n := "ca_spiderPrune") (b := fun idx => spiderPrune (idx "ca_spiderPruneStep"))
        (by first | mem_step | simp [mCA, claim13AMod])) hSpPruneStep
    have hSpPrep := spiderPrepareMasks_meets (w := w)
      (hpCA.get (n := "ca_spiderPrepareMasks") (b := fun _ => spiderPrepareMasks) (by first | mem_step | simp [mCA, claim13AMod]))
    have hSpCntOcc := spiderCountLeafOcc_meets
      (hpCA.get (n := "ca_spiderCountLeafOcc") (b := fun idx => spiderCountLeafOcc (idx "ca_findInSlice"))
        (by first | mem_step | simp [mCA, claim13AMod])) hFindSl
    have hSpScanHD := spiderScanRowHighDeg_meets
      (hpCA.get (n := "ca_spiderScanRowHighDeg")
        (b := fun idx => spiderScanRowHighDeg (idx "ca_spiderCountLeafOcc"))
        (by first | mem_step | simp [mCA, claim13AMod])) hSpCntOcc
    have hSpFindHD := spiderFindHighDeg_meets
      (hpCA.get (n := "ca_spiderFindHighDeg")
        (b := fun idx => spiderFindHighDeg (idx "ca_spiderScanRowHighDeg"))
        (by first | mem_step | simp [mCA, claim13AMod])) hSpScanHD
    have hSpOneStep := spiderProcessOneStep_meets
      (hpCA.get (n := "ca_spiderProcessOneStep")
        (b := fun idx => spiderProcessOneStep (idx "ca_spiderIsCovered") (idx "ca_spiderRebuildMF")
          (idx "ca_spiderPrepareMasks") (idx "ca_zeroArr") (idx "ca_escapeBfs")
          (idx "ca_spiderExtend") (idx "ca_spiderPrune"))
        (by first | mem_step | simp [mCA, claim13AMod])) hSpIsCov hSpRebuild hSpPrep
        (hpCA.get (n := "ca_zeroArr") (b := fun _ => zeroArr) (by first | mem_step | simp [mCA, claim13AMod]))
        hEscBfs hSpExt hSpPrune
    have hSpFindApex := spiderFindApex_meets
      (hpCA.get (n := "ca_spiderFindApex")
        (b := fun idx => spiderFindApex (idx "ca_spiderProcessOneStep") (idx "ca_spiderFindHighDeg"))
        (by first | mem_step | simp [mCA, claim13AMod])) hSpOneStep hSpFindHD
    have hBuildOffInc := claim13ABuildOffInc_meets
      (hpCA.get (n := "ca_buildOffInc")
        (b := fun idx => claim13ABuildOffInc (idx "ca_zeroArr") (idx "ca_buildOffWallGraph") (idx "incBuild"))
        (by first | mem_step | simp [mCA, claim13AMod])) hZeroBlk hBuildOff hIncBuild
    have hScanNDStep := claim13AScanNonDivStep_meets
      (hpCA.get (n := "ca_scanNonDivStep")
        (b := fun idx => claim13AScanNonDivStep (idx "ca_zeroArr") (idx "ca_markSubwallMasks")
          (idx "ca_diffMask") (idx "ca_escapeBfs") (idx "ca_paintMask"))
        (by first | mem_step | simp [mCA, claim13AMod])) hZeroBlk hMarkSub hDiff hEscBfs hPaint
    have hScanND := claim13AScanNonDiv_meets
      (hpCA.get (n := "ca_scanNonDiv")
        (b := fun idx => claim13AScanNonDiv (idx "ca_zeroArr") (idx "ca_scanNonDivStep"))
        (by first | mem_step | simp [mCA, claim13AMod])) hZeroBlk hScanNDStep
    have hPeelCall := claim13APeelApexCall_meets
      (hpCA.get (n := "ca_peelApexCall") (b := fun idx => claim13APeelApexCall (idx "ca_spiderFindApex"))
        (by first | mem_step | simp [mCA, claim13AMod])) hSpFindApex
    have hPeelBranch := claim13APeelApexBranch_meets
      (hpCA.get (n := "ca_peelApexBranch") (b := fun idx => claim13APeelApexBranch (idx "ca_peelApexCall"))
        (by first | mem_step | simp [mCA, claim13AMod])) hPeelCall
    have hPeelRound := claim13APeelRound_meets
      (hpCA.get (n := "ca_peelRound")
        (b := fun idx => claim13APeelRound (idx "ca_buildOffInc") (idx "ca_scanNonDiv") (idx "ca_peelApexBranch"))
        (by first | mem_step | simp [mCA, claim13AMod])) hBuildOffInc hScanND hPeelBranch
    have hPeelLoop := claim13APeelLoop_meets
      (hpCA.get (n := "ca_peelLoop") (b := fun idx => claim13APeelLoop (idx "ca_peelRound"))
        (by first | mem_step | simp [mCA, claim13AMod])) hPeelRound
    have hEmitInt := claim13AEmitInterior_meets
      (hpCA.get (n := "ca_emitInterior")
        (b := fun idx => claim13AEmitInterior (idx "ca_markSubwallMasks")
          (idx "ca_readSubwallCorners") (idx ("caft_" ++ coreEntry)))
        (by first | mem_step | simp [mCA, claim13AMod])) hMarkSub hCor hFTCore
    have hTestEmit := claim13AFlatTestAndEmit_meets
      (hpCA.get (n := "ca_flatTestAndEmit")
        (b := fun idx => claim13AFlatTestAndEmit (idx "ca_readSubwallCorners")
          (idx ("caft_" ++ coreEntry)) (idx "ca_emitInterior"))
        (by first | mem_step | simp [mCA, claim13AMod])) hCor hFTCore hEmitInt
    have hFlatStep := claim13AFlatScanStep_meets
      (hpCA.get (n := "ca_flatScanStep")
        (b := fun idx => claim13AFlatScanStep (idx "ca_zeroArr") (idx "ca_markSubwallMasks")
          (idx "ca_diffMask") (idx "ca_masksDisjoint") (idx "ca_escapeBfs") (idx "ca_flatTestAndEmit"))
        (by first | mem_step | simp [mCA, claim13AMod])) hZeroBlk hMarkSub hDiff hDisj hEscBfs hTestEmit
    have hFlatScan := claim13AFlatScan_meets
      (hpCA.get (n := "ca_flatScan") (b := fun idx => claim13AFlatScan (idx "ca_flatScanStep"))
        (by first | mem_step | simp [mCA, claim13AMod])) hFlatStep
    have hPhase2 := claim13APhase2_meets
      (hpCA.get (n := "ca_phase2")
        (b := fun idx => claim13APhase2 (idx "ca_buildOffInc") (idx "ca_zeroArr") (idx "ca_flatScan"))
        (by first | mem_step | simp [mCA, claim13AMod])) hBuildOffInc hZeroBlk hFlatScan
    exact claim13AMain_meets
      (hpCA.get (n := "ca_main")
        (b := fun idx => claim13AMain (idx "ca_markWallMasks") (idx "ca_peelLoop") (idx "ca_phase2"))
        (by first | mem_step | simp [mCA, claim13AMod])) hMarkWall hPeelLoop hPhase2
  · have hproc := hpCA.get (n := "ca_main")
      (b := fun idx => claim13AMain (idx "ca_markWallMasks") (idx "ca_peelLoop") (idx "ca_phase2"))
      (by first | mem_step | simp [mCA, claim13AMod])
    sep_enter a with _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw4
    wr_omega

end MinorDecomp.Wall

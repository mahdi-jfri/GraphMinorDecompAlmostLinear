module

public import MinorDecomp.Lean.TubrAlgoPhaseHelpers
public import MinorDecomp.Lean.SBDReplace
import MinorDecomp.Wram.FastArithHook

/-!
# Shared Tree-Sweep Driver for Main Lemma 4.7 (`tubrPhaseSweep`)

Provides one parameterized Word-RAM sweep procedure `tubrPhaseSweep` and one proof
`tubrPhaseSweep_meets` shared by all three torso-refinement phases of **Korhonen, Main Lemma 4.7**
(`the:highlevel:tunbrtounbr`): Phase A (`tubrPhaseMult`), Phase B (`tubrPhaseSmall`), and
Phase C (`tubrPhaseBig`).

## Architecture

- Scratch space is organized as 48 uniform `slot`-word slots `[sc, sc + 48 * slot)`:
  - Slot `0` (`sc`): all-zero `gMarkBuf` of length `S0.hg.capV`.
  - Slots `1..3` (`sc + slot`, `sc + 2 * slot`, `sc + 3 * slot`): all-zero phase buffers (`em`,
    `cntLc`, `used`).
  - Slots `4..8` (`sc + 4 * slot`, `5 * slot` words): sweep scratch (`q`, `l2a`, `edgeIds`,
    `nodeMap`, `qBuf`), hidden behind `Assn.block` in `tubrSweepScr`.
  - Slots `9..47` (`sc + 9 * slot`, `39 * slot` words): phase-local scratch, passed through
    `tubrPhaseSweep` as a single opaque `workAssn : Assn`.
- `tubrPhaseSweep` enumerates active nodes via `tubrRunBfs`, skips leaves and small torsos
  (`nV ≤ 6 * chipH k`, clearing `vMark` via `tubrResetVMark`), and for each large internal torso
  delegates local initialization and refinement (`sbdInit` + optional `hgInit` + `popTriv` +
  `{mult|small|big}`) to a phase-specific `refineOneP`, then lifts vertices (`tubrLiftVertsSafe`),
  swaps `gMark` (`tubrSwapGMark`), and splices via `sbdReplaceNode`.
- Phase differences (`P_old`, `P_new`, `workAssn`, `extraPre`, `sIVal`, `hIVal`, `unitCost`,
  `refineCost`) are passed as plain parameters rather than structure fields, and `sep_while` tracks
  only the 3-component logical state `(idx, SC, hPtrC)` with opaque `Assn.block` scratch slots.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Finset HGraph

/-! ## Shared block-layout & assertion helpers -/

@[irreducible] private def swFrame (A : Assn) : Assn := A

private lemma swFrame_eq (A : Assn) : swFrame A = A := by unfold swFrame; rfl

/-- Sweep-level scratch: all-zero `gMarkBuf` at slot `0` (`sc`) and 5 uninitialized sweep slots
`q, l2a, edgeIds, nodeMap, qBuf` at slots `4..8` (`sc + 4 * slot`). -/
def tubrSweepScr (sc slot capV : ℕ) : Assn :=
  Assn.list sc (List.replicate capV 0) * Assn.block (sc + 4 * slot) (5 * slot)

lemma tubr_blk_split_prefix {a n m : ℕ} (h : n ≤ m) :
    Assn.block a m = Assn.block a n * Assn.block (a + n) (m - n) := by
  rw [← Assn.block_add, Nat.add_sub_cancel' h]

lemma tubr_slot_peel (sc slot j n : ℕ) :
    Assn.block (sc + j * slot) ((n + 1) * slot) =
      Assn.block (sc + j * slot) slot * Assn.block (sc + (j + 1) * slot) (n * slot) := by
  rw [show (n + 1) * slot = slot + n * slot by ring, Assn.block_add,
    show sc + j * slot + slot = sc + (j + 1) * slot by ring]

lemma tubr_list_block_merge {a n m : ℕ} {xs : List ℕ} (hl : xs.length = n) (h : n ≤ m) :
    Assn.list a xs * Assn.block (a + n) (m - n) ≤ Assn.block a m := by
  rw [tubr_blk_split_prefix h]
  exact Assn.mul_le_mul_of_le (Assn.list_le_block hl) le_rfl

lemma tubr_pts1_le_block {a v : ℕ} : (a ↦ v) ≤ Assn.block a 1 := by
  have h : (a ↦ v) = Assn.list a [v] := by simp [Assn.list]
  rw [h]; exact Assn.list_le_block rfl

lemma tubr_pts2_le_block {a v0 v1 : ℕ} : (a ↦ v0) * (a + 1 ↦ v1) ≤ Assn.block a 2 := by
  have h : (a ↦ v0) * (a + 1 ↦ v1) = Assn.list a [v0, v1] := by
    simp [Assn.list]
  rw [h]; exact Assn.list_le_block rfl

lemma tubr_pts3_le_block {a v0 v1 v2 : ℕ} :
    (a ↦ v0) * (a + 1 ↦ v1) * (a + 2 ↦ v2) ≤ Assn.block a 3 := by
  have h : (a ↦ v0) * (a + 1 ↦ v1) * (a + 2 ↦ v2) = Assn.list a [v0, v1, v2] := by
    simp [Assn.list, mul_assoc]
  rw [h]; exact Assn.list_le_block rfl

lemma tubr_pts1_block_merge {a m v : ℕ} (h1 : 1 ≤ m) :
    (a ↦ v) * Assn.block (a + 1) (m - 1) ≤ Assn.block a m := by
  rw [tubr_blk_split_prefix h1]
  exact Assn.mul_le_mul_of_le tubr_pts1_le_block le_rfl

lemma tubr_pts2_block_merge {a m v0 v1 : ℕ} (h2 : 2 ≤ m) :
    (a ↦ v0) * (a + 1 ↦ v1) * Assn.block (a + 2) (m - 2) ≤ Assn.block a m := by
  rw [tubr_blk_split_prefix h2]
  exact Assn.mul_le_mul_of_le tubr_pts2_le_block le_rfl

lemma tubr_pts3_block_merge {a m v0 v1 v2 : ℕ} (h3 : 3 ≤ m) :
    (a ↦ v0) * (a + 1 ↦ v1) * (a + 2 ↦ v2) * Assn.block (a + 3) (m - 3) ≤ Assn.block a m := by
  rw [tubr_blk_split_prefix h3]
  exact Assn.mul_le_mul_of_le tubr_pts3_le_block le_rfl

lemma se_open_block {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {a n : ℕ} {pre post : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ xs : List ℕ, xs.length = n → SE w p names l c (pre ++ Assn.list a xs :: post) s Q) :
    SE w p names l c (pre ++ Assn.block a n :: post) s Q := by
  unfold SE at h ⊢
  refine Tri.mono_pre (Tri.exists_pre fun xs => Tri.pure_pre fun hxs => h xs hxs) fun ρ => ?_
  simp only [List.prod_append, List.prod_cons, Assn.block, Assn.iSup_mul, Assn.mul_iSup]
  exact Assn.iSup_le_iff'.mpr fun xs => Assn.le_iSup_of xs (le_of_eq (by ac_rfl))

lemma se_open_block_at {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {a n : ℕ} {Hs : List Assn} (k : ℕ) (hk : Hs[k]? = some (Assn.block a n))
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ xs : List ℕ, xs.length = n → SE w p names l c (Hs.set k (Assn.list a xs)) s Q) :
    SE w p names l c Hs s Q := by
  obtain ⟨hk_lt, hval⟩ := List.getElem?_eq_some_iff.mp hk
  have hHs : Hs = Hs.take k ++ Assn.block a n :: Hs.drop (k + 1) := by
    rw [← hval, ← List.drop_eq_getElem_cons hk_lt, List.take_append_drop]
  rw [hHs]
  refine se_open_block fun xs hxs => ?_
  have hset : Hs.set k (Assn.list a xs) = Hs.take k ++ Assn.list a xs :: Hs.drop (k + 1) := by
    simp [List.set_eq_take_append_cons_drop, hk_lt]
  rw [← hset]; exact h xs hxs

lemma se_open_pts1_at {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {a : ℕ} {Hs : List Assn} (k : ℕ) (hk : Hs[k]? = some (Assn.block a 1))
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ v : ℕ, SE w p names l c (Hs.set k (a ↦ v)) s Q) :
    SE w p names l c Hs s Q :=
  se_open_block_at k hk fun xs hxs => by
    rcases xs with _ | ⟨v, _ | _⟩ <;> simp at hxs
    simpa [Assn.list] using h v

lemma se_open_pts2_at {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {a : ℕ} {Hs : List Assn} (k : ℕ) (hk : Hs[k]? = some (Assn.block a 2))
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ v0 v1 : ℕ, SE w p names l c (Hs.set k ((a ↦ v0) * (a + 1 ↦ v1))) s Q) :
    SE w p names l c Hs s Q :=
  se_open_block_at k hk fun xs hxs => by
    rcases xs with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;> simp at hxs
    simpa [Assn.list, mul_assoc] using h v0 v1

lemma se_open_pts3_at {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {a : ℕ} {Hs : List Assn} (k : ℕ) (hk : Hs[k]? = some (Assn.block a 3))
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ v0 v1 v2 : ℕ, SE w p names l c (Hs.set k ((a ↦ v0) * (a + 1 ↦ v1) * (a + 2 ↦ v2))) s Q) :
    SE w p names l c Hs s Q :=
  se_open_block_at k hk fun xs hxs => by
    rcases xs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;> simp at hxs
    simpa [Assn.list, mul_assoc] using h v0 v1 v2

lemma se_elim_iSup_at {α : Type*} {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {f : α → Assn} {Hs : List Assn} (k : ℕ) (hk : Hs[k]? = some (⨆ x : α, f x))
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ x : α, SE w p names l c (Hs.set k (f x)) s Q) :
    SE w p names l c Hs s Q := by
  obtain ⟨hk_lt, hval⟩ := List.getElem?_eq_some_iff.mp hk
  have hHs : Hs = Hs.take k ++ (⨆ x : α, f x) :: Hs.drop (k + 1) := by
    rw [← hval, ← List.drop_eq_getElem_cons hk_lt, List.take_append_drop]
  have hset : ∀ x, Hs.set k (f x) = Hs.take k ++ f x :: Hs.drop (k + 1) := fun x => by
    simp [List.set_eq_take_append_cons_drop, hk_lt]
  rw [hHs]; unfold SE at h ⊢
  refine Tri.mono_pre (Tri.exists_pre fun x => hset x ▸ h x) fun ρ => ?_
  simp only [List.prod_append, List.prod_cons, Assn.iSup_mul, Assn.mul_iSup]
  exact Assn.iSup_le_iff'.mpr fun x => Assn.le_iSup_of x (le_of_eq (by ac_rfl))

lemma se_elim_pure_at {P : Prop} {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {A : Assn} {Hs : List Assn} (k : ℕ) (hk : Hs[k]? = some (⌜P⌝ * A))
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : P → SE w p names l c (Hs.set k A) s Q) :
    SE w p names l c Hs s Q := by
  obtain ⟨hk_lt, hval⟩ := List.getElem?_eq_some_iff.mp hk
  have hHs : Hs = Hs.take k ++ (⌜P⌝ * A) :: Hs.drop (k + 1) := by
    rw [← hval, ← List.drop_eq_getElem_cons hk_lt, List.take_append_drop]
  have hset : Hs.set k A = Hs.take k ++ A :: Hs.drop (k + 1) := by
    simp [List.set_eq_take_append_cons_drop, hk_lt]
  rw [hHs]; unfold SE at h ⊢
  refine Tri.mono_pre (Tri.pure_pre fun hP => hset ▸ h hP) fun ρ => ?_
  simp only [List.prod_append, List.prod_cons]
  exact le_of_eq (by ac_rfl)

lemma tubr_blk_split_slots (sc slot j n1 n2 : ℕ) :
    Assn.block (sc + j * slot) ((n1 + n2) * slot) =
      Assn.block (sc + j * slot) (n1 * slot) *
      Assn.block (sc + (j + n1) * slot) (n2 * slot) := by
  have h1 : (n1 + n2) * slot = n1 * slot + n2 * slot := by ring
  have h2 : sc + j * slot + n1 * slot = sc + (j + n1) * slot := by ring
  rw [h1, Assn.block_add, h2]

lemma tubr_rep_split {a m n : ℕ} (h : m ≤ n) :
    Assn.list a (List.replicate n 0) =
      Assn.list a (List.replicate m 0) * Assn.list (a + m) (List.replicate (n - m) 0) := by
  have h1 : List.replicate n 0 = List.replicate m 0 ++ List.replicate (n - m) 0 := by
    rw [← List.replicate_add, Nat.add_sub_of_le h]
  rw [h1, Assn.list_append, List.length_replicate]

/-- Shared phase work scratch assertion: slots `1..3` hold the three all-zero buffers (`em`,
`cntLc`, `used`), and slots `9..47` form one contiguous 39-slot `Assn.block` pool. -/
def tubrWorkAssn (sc slot mE k : ℕ) : Assn :=
  Assn.list (sc + 1 * slot) (List.replicate (12 * mE) 0) *
  Assn.list (sc + 2 * slot) (List.replicate (chipH k + 2) 0) *
  Assn.list (sc + 3 * slot) (List.replicate (3 * mE) 0) *
  Assn.block (sc + 9 * slot) (39 * slot)

lemma tubrWorkAssn_noDebt (sc slot mE k : ℕ) : Assn.NoDebt (tubrWorkAssn sc slot mE k) := by
  unfold tubrWorkAssn
  repeat (first | apply Assn.noDebt_block | apply Assn.noDebt_list | apply Assn.NoDebt.mul)

/-- `sbdAssn` split exposing the 23-word descriptor `L.descP` alongside one opaque frame. -/
private lemma tubr_sbd_split_desc (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      Assn.list L.descP L.descList *
      swFrame (Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
        sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S * sbdArenaAssn L S) := by
  unfold sbdAssn swFrame; ac_rfl

/-- `sbdAssn` split exposing `nIsLeaf`, `nDeg`, and `nSize` alongside one opaque frame. -/
private lemma tubr_sbd_split_nodeMeta (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      Assn.list L.nIsLeafP S.nIsLeaf * Assn.list L.nDegP S.nDeg * Assn.list L.nSizeP S.nSize *
      swFrame (Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
        Assn.list L.nActiveP S.nActive * Assn.list L.nLeafEdgeP S.nLeafEdge *
        Assn.list L.nParEdgeP S.nParEdge * Assn.list L.nEdgeHeadP S.nEdgeHead *
        sbdEdgeAssn L S * sbdAdhAssn L S * sbdArenaAssn L S) := by
  unfold sbdAssn sbdNodeAssn swFrame; ac_rfl

/-! ## Generic torso-sweep postcondition & single-torso refinement spec -/

/-- Generic postcondition of one torso-refinement sweep: every internal separation has order `< k`
and is doubly well-linked, and every internal torso satisfies `P_new`. -/
def TubrSweepPost
    (P_new : ∀ {V E : Type} [DecidableEq V] [DecidableEq E], HGraph V E → Prop)
    (G : HGraph ℕ ℕ) (k : ℕ) (S : SBDState) : Prop :=
  ∃ hVA : S.ValidAdh G,
    (∀ x y : S.ActiveNode, S.activeTree.Adj x y →
      2 ≤ S.activeTree.degree x → 2 ≤ S.activeTree.degree y →
      (hVA.valid.toSBD.adh x y).card < k ∧ G.IsDoublyWellLinked (hVA.valid.toSBD.edgeSide x y)) ∧
    (∀ t : S.ActiveNode, 2 ≤ S.activeTree.degree t → P_new (hVA.valid.toSBD.torso t))

/-- Input bundle for a single-torso refinement helper `refineOneP`. -/
structure TubrRefineIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  SC : SBDState
  t : ℕ
  d : ℕ
  sumI : ℕ
  nV : ℕ
  k : ℕ
  i : ℕ
  r : ℕ
  hPtr : ℕ
  tankRem : ℕ
  l2a : List ℕ
  edgeIds : List ℕ
  vm : List ℕ
  sc : ℕ
  slot : ℕ

/-- Preconditions for `tubrRefineOneSpec`. -/
structure TubrRefineIn.Ok (w : ℕ)
    (P_old : ℕ → ℕ → ∀ {V E : Type} [DecidableEq V] [DecidableEq E], HGraph V E → Prop)
    (extraPre : HGraph ℕ ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (I : TubrRefineIn) : Prop where
  hk : 1 ≤ I.k
  hi1 : 1 ≤ I.i
  hik : I.i ≤ I.k
  hnorm : I.G.IsNormal
  hmult : I.G.multiplicity ≤ 1
  hrk : I.G.rank ≤ I.r
  hr3 : I.r ≤ 3 * chipH I.k
  hVA : I.SC.ValidAdh I.G
  hAd : I.L.AddrsOk I.SC w
  hseps : ∀ x y : I.SC.ActiveNode, I.SC.activeTree.Adj x y →
    2 ≤ I.SC.activeTree.degree x → 2 ≤ I.SC.activeTree.degree y →
    (hVA.valid.toSBD.adh x y).card < I.k ∧ I.G.IsDoublyWellLinked (hVA.valid.toSBD.edgeSide x y)
  ht_cap : I.t < I.SC.capN
  ht_act : I.SC.nActive.getD I.t 0 = 1
  ht_int : I.SC.nIsLeaf.getD I.t 0 = 0
  ht_deg : 2 ≤ I.SC.activeTree.degree ⟨I.t, ht_cap, ht_act⟩
  hd_eq : I.d = I.SC.nDeg.getD I.t 0
  hsum_eq : I.sumI = I.SC.nSize.getD I.t 0 - I.d
  hd3 : 3 ≤ I.d
  hsz_ge_d : I.d ≤ I.SC.nSize.getD I.t 0
  hnV_le_sum : I.nV ≤ I.sumI
  hd_le_3m : I.d ≤ 3 * I.G.edges.card
  hsz_le_3m : I.SC.nSize.getD I.t 0 ≤ 3 * (max I.r I.k + 1) * I.G.edges.card
  hVbig : 6 * chipH I.k < I.nV
  hP_old : P_old I.k I.i (hVA.valid.toSBD.torso ⟨I.t, ht_cap, ht_act⟩)
  hvm0 : I.SC.hg.vMark = List.replicate I.SC.hg.capV 0
  hvm_len : I.vm.length = I.SC.hg.capV
  hcomp : VertCompaction (I.SC.torsoHGraph I.t) I.nV I.l2a I.vm
  hei_nd : (I.edgeIds.take I.d).Nodup
  hei_set : (I.edgeIds.take I.d).toFinset = (I.SC.torsoHGraph I.t).edges
  hl2a_len : I.l2a.length = I.slot
  hei_len : I.edgeIds.length = I.slot
  htank : 150 * (I.d + I.sumI) + 250 * I.k * I.d ≤ I.tankRem
  hwTank : I.hPtr + I.tankRem + 100 < 2 ^ w
  hwSc : I.sc + 48 * I.slot < 2 ^ w
  hwSz : 12 * (max I.r I.k + 1) * I.G.edges.card + 10 < 2 ^ w
  hw28 : 28 < 2 ^ w
  hextra : extraPre I.G I.k I.i I.r I.sc I.slot

/-- Specification of a phase-specific single-torso refinement helper `refineOneP`. -/
def tubrRefineOneSpec (w : ℕ)
    (P_old P_new : ℕ → ℕ → ∀ {V E : Type} [DecidableEq V] [DecidableEq E], HGraph V E → Prop)
    (workAssn : ℕ → ℕ → ℕ → ℕ → Assn)
    (extraPre : HGraph ℕ ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (sIVal hIVal : ℕ → ℕ) : Spec TubrRefineIn where
  pre := fun I args =>
    ⌜args = [I.L.descP, I.t, I.d, I.sumI, I.nV, I.k, I.i, sIVal I.i, hIVal I.i,
        max I.r I.k, I.hPtr, I.sc + 5 * I.slot, I.sc + 6 * I.slot, I.sc, I.slot] ∧
      I.Ok w P_old extraPre⌝ *
    sbdAssn I.L (I.SC.withVMark I.vm) * Assn.tank I.hPtr I.tankRem *
    Assn.list (I.sc + 5 * I.slot) I.l2a * Assn.list (I.sc + 6 * I.slot) I.edgeIds *
    workAssn I.sc I.slot I.G.edges.card I.k
  post := fun I args hPtr' =>
    ⨆ (St' : SBDState) (stL : SBDLayout),
      ⌜args = [I.L.descP, I.t, I.d, I.sumI, I.nV, I.k, I.i, sIVal I.i, hIVal I.i,
          max I.r I.k, I.hPtr, I.sc + 5 * I.slot, I.sc + 6 * I.slot, I.sc, I.slot] ∧
        stL.descP = I.hPtr ∧
        I.hPtr ≤ hPtr' ∧
        hPtr' ≤ I.hPtr + 150 * (I.d + I.sumI) + 250 * I.k * I.d ∧
        stL.AddrsOk St' w ∧
        St'.capVG = I.nV ∧
        St'.nodeNext ≤ 2 * I.d + 1 ∧
        St'.teNext ≤ 2 * I.d + 1 ∧
        St'.adhNext ≤ 1 + 2 * I.sumI + I.d * I.k ∧
        St'.vNext ≤ I.nV + 2 * I.sumI + 2 * (I.d * I.k) ∧
        ∃ hVA_c : St'.ValidAdh (compactHGraph (I.SC.torsoHGraph I.t) (fun av => I.vm.getD av 0 - 1)),
          (∀ x y : St'.ActiveNode, St'.activeTree.Adj x y →
            2 ≤ St'.activeTree.degree x → 2 ≤ St'.activeTree.degree y →
            (hVA_c.valid.toSBD.adh x y).card < I.k ∧
              (compactHGraph (I.SC.torsoHGraph I.t) (fun av => I.vm.getD av 0 - 1)).IsDoublyTriWellLinked
                (hVA_c.valid.toSBD.edgeSide x y)) ∧
          (∀ z : St'.ActiveNode, 2 ≤ St'.activeTree.degree z → P_new I.k I.i (hVA_c.valid.toSBD.torso z))⌝ *
      sbdAssn I.L I.SC * sbdAssn stL St' * Assn.tank hPtr' (I.tankRem - (hPtr' - I.hPtr)) *
      Assn.list (I.sc + 5 * I.slot) I.l2a * Assn.block (I.sc + 6 * I.slot) I.slot *
      workAssn I.sc I.slot I.G.edges.card I.k * Assn.gc

/-! ## Generic sweep procedure `tubrPhaseSweep` and specification -/

/-- Unified tree-sweep procedure for Phases A, B, and C of **Korhonen, Main Lemma 4.7**:
enumerates active nodes of `sbdDescP`, skips leaves and small torsos (`≤ 6 · chipH k` vertices),
and refines each large internal torso via `refineOneP`, `liftVertsP`, `swapGMarkP`, and
`replaceNodeP`, returning the updated tank bump pointer `hPtr`. -/
wram_def tubrPhaseSweep
    (runBfsP scanTorsoP resetVMP refineOneP liftVertsP swapGMarkP replaceNodeP : ℕ)
    (sbdDescP, k, i, sI, hI, hK, rEff, hPtr, sc, slot) {
  qP := sc + 4 * slot
  l2aP := sc + 5 * slot
  edgeIdsP := sc + 6 * slot
  nodeMapP := sc + 7 * slot
  qBufP := sc + 8 * slot
  n := runBfsP(sbdDescP, qP)
  nIsLeafP := mem[sbdDescP + 3]
  nDegP := mem[sbdDescP + 5]
  nSizeP := mem[sbdDescP + 6]
  h6 := 6 * hK
  idx := 0
  while idx < n {
    t := mem[qP + idx]
    isL := mem[nIsLeafP + t]
    if isL == 0 {
      d := mem[nDegP + t]
      sz := mem[nSizeP + t]
      sumI := sz - d
      nV := scanTorsoP(sbdDescP, t, l2aP, edgeIdsP)
      if h6 < nV {
        stDescP := hPtr
        hPtr := refineOneP(sbdDescP, t, d, sumI, nV, k, i, sI, hI, rEff, hPtr, l2aP, edgeIdsP, sc, slot)
        u := liftVertsP(stDescP, l2aP, nV)
        u := swapGMarkP(stDescP, sc)
        u := replaceNodeP(sbdDescP, t, stDescP, nodeMapP, qBufP)
        idx := idx + 1
      } else {
        u := resetVMP(sbdDescP, l2aP, nV)
        idx := idx + 1
      }
    } else {
      idx := idx + 1
    }
  }
  return hPtr
}

/-- Input bundle for `tubrPhaseSweepSpec`. -/
structure TubrSweepIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S0 : SBDState
  k : ℕ
  i : ℕ
  r : ℕ
  hPtr : ℕ
  tankRem : ℕ
  sc : ℕ
  slot : ℕ

/-- Preconditions for `tubrPhaseSweepSpec`. -/
structure TubrSweepIn.Ok (w : ℕ)
    (P_old : ℕ → ℕ → ∀ {V E : Type} [DecidableEq V] [DecidableEq E], HGraph V E → Prop)
    (extraPre : HGraph ℕ ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (I : TubrSweepIn) : Prop where
  hk : 1 ≤ I.k
  hi1 : 1 ≤ I.i
  hik : I.i ≤ I.k
  hnorm : I.G.IsNormal
  hmult : I.G.multiplicity ≤ 1
  hrk : I.G.rank ≤ I.r
  hr3 : I.r ≤ 3 * chipH I.k
  hPre : TubrSweepPost (P_old I.k I.i) I.G I.k I.S0
  hAd : I.L.AddrsOk I.S0 w
  hCaps : TubrSweepCaps I.G I.k I.r w I.S0 I.hPtr I.tankRem
  hcapN_sl : I.S0.capN ≤ I.slot
  hcapV_sl : I.S0.hg.capV ≤ I.slot
  hl2a_sl : 3 * (max I.r I.k + 1) * I.G.edges.card ≤ I.slot
  hnm_sl : 6 * I.G.edges.card + 1 ≤ I.slot
  hwSc : I.sc + 48 * I.slot < 2 ^ w
  hwSz : 12 * (max I.r I.k + 1) * I.G.edges.card + 10 < 2 ^ w
  hw28 : 28 < 2 ^ w
  hextra : extraPre I.G I.k I.i I.r I.sc I.slot

/-- Unified specification of `tubrPhaseSweep`. -/
def tubrPhaseSweepSpec (w : ℕ)
    (P_old P_new : ℕ → ℕ → ∀ {V E : Type} [DecidableEq V] [DecidableEq E], HGraph V E → Prop)
    (workAssn : ℕ → ℕ → ℕ → ℕ → Assn)
    (extraPre : HGraph ℕ ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (sIVal hIVal : ℕ → ℕ) : Spec TubrSweepIn where
  pre := fun I args =>
    ⌜args = [I.L.descP, I.k, I.i, sIVal I.i, hIVal I.i, chipH I.k, max I.r I.k, I.hPtr, I.sc, I.slot] ∧
      I.Ok w P_old extraPre⌝ *
    sbdAssn I.L I.S0 * Assn.tank I.hPtr I.tankRem *
    tubrSweepScr I.sc I.slot I.S0.hg.capV *
    workAssn I.sc I.slot I.G.edges.card I.k
  post := fun I args hPtr' =>
    ⨆ (S' : SBDState),
      ⌜args = [I.L.descP, I.k, I.i, sIVal I.i, hIVal I.i, chipH I.k, max I.r I.k, I.hPtr, I.sc, I.slot] ∧
        TubrSweepPost (P_new I.k I.i) I.G I.k S' ∧
        TubrSweepPoolPost I.G I.k I.r I.S0 S' I.hPtr hPtr' ∧
        I.L.AddrsOk S' w⌝ *
      sbdAssn I.L S' * Assn.tank hPtr' (I.tankRem - (hPtr' - I.hPtr)) *
      tubrSweepScr I.sc I.slot I.S0.hg.capV *
      workAssn I.sc I.slot I.G.edges.card I.k * Assn.gc

/-! ## Unified loop invariant and pure step lemmas -/

private structure SweepInv (w : ℕ)
    (P_old P_new : ℕ → ℕ → ∀ {V E : Type} [DecidableEq V] [DecidableEq E], HGraph V E → Prop)
    (I : TubrSweepIn) (q : List ℕ) (n idx : ℕ) (SC : SBDState) (hPtrC : ℕ) : Prop where
  hidx : idx ≤ n
  hn_le : n ≤ I.S0.capN
  hq_len : q.length = I.S0.capN
  hTop : I.S0.IsTopOrder (q.take n)
  hVA : SC.ValidAdh I.G
  hAd : I.L.AddrsOk SC w
  hCapsEq : SC.capN = I.S0.capN ∧ SC.capTE = I.S0.capTE ∧ SC.capA = I.S0.capA ∧
    SC.capVG = I.S0.capVG ∧ SC.hg.capV = I.S0.hg.capV ∧ SC.hg.capE = I.S0.hg.capE ∧
    SC.hg.capI = I.S0.hg.capI
  hseps : ∀ x y : SC.ActiveNode, SC.activeTree.Adj x y →
    2 ≤ SC.activeTree.degree x → 2 ≤ SC.activeTree.degree y →
    (hVA.valid.toSBD.adh x y).card < I.k ∧ I.G.IsDoublyWellLinked (hVA.valid.toSBD.edgeSide x y)
  hunvis : ∀ j, idx ≤ j → j < n →
    let u := q.getD j 0
    u < I.S0.nodeNext ∧ SC.nActive.getD u 0 = 1 ∧
    SC.nIsLeaf.getD u 0 = I.S0.nIsLeaf.getD u 0 ∧
    SC.nDeg.getD u 0 = I.S0.nDeg.getD u 0 ∧
    SC.nSize.getD u 0 = I.S0.nSize.getD u 0 ∧
    (SC.nIsLeaf.getD u 0 = 0 → SC.torsoHGraph u = I.S0.torsoHGraph u)
  htorsos : ∀ z : SC.ActiveNode, 2 ≤ SC.activeTree.degree z →
    ((∃ j, idx ≤ j ∧ j < n ∧ q.getD j 0 = z.1) ∧ P_old I.k I.i (hVA.valid.toSBD.torso z)) ∨
    P_new I.k I.i (hVA.valid.toSBD.torso z)
  h_nN : SC.nodeNext + 3 * tubrSweepRemDeg I.S0 q idx n ≤ I.S0.nodeNext + 3 * tubrSweepRemDeg I.S0 q 0 n
  h_teN : SC.teNext + 3 * tubrSweepRemDeg I.S0 q idx n ≤ I.S0.teNext + 3 * tubrSweepRemDeg I.S0 q 0 n
  h_adhN : SC.adhNext + 3 * I.k * tubrSweepRemDeg I.S0 q idx n ≤ I.S0.adhNext + 3 * I.k * tubrSweepRemDeg I.S0 q 0 n
  h_vN : SC.vNext + 3 * tubrSweepRemSize I.S0 q idx n + 2 * I.k * tubrSweepRemDeg I.S0 q idx n ≤
    I.S0.vNext + 3 * tubrSweepRemSize I.S0 q 0 n + 2 * I.k * tubrSweepRemDeg I.S0 q 0 n
  h_eN : SC.hg.edgeNext + 9 * tubrSweepRemDeg I.S0 q idx n ≤ I.S0.hg.edgeNext + 9 * tubrSweepRemDeg I.S0 q 0 n
  h_iN : SC.hg.incNext + 6 * I.k * tubrSweepRemDeg I.S0 q idx n + tubrSweepRemSize I.S0 q idx n ≤
    I.S0.hg.incNext + 6 * I.k * tubrSweepRemDeg I.S0 q 0 n + tubrSweepRemSize I.S0 q 0 n
  h_num : SC.hg.numEdges + 6 * tubrSweepRemDeg I.S0 q idx n ≤ I.S0.hg.numEdges + 6 * tubrSweepRemDeg I.S0 q 0 n
  h_tot : SC.hg.totalInc + 6 * I.k * tubrSweepRemDeg I.S0 q idx n + tubrSweepRemSize I.S0 q idx n ≤
    I.S0.hg.totalInc + 6 * I.k * tubrSweepRemDeg I.S0 q 0 n + tubrSweepRemSize I.S0 q 0 n
  h_vDeg : ∀ lv < I.S0.hg.capV,
    SC.hg.vDeg.getD lv 0 + 9 * tubrSweepRemDeg I.S0 q idx n ≤
      I.S0.hg.vDeg.getD lv 0 + 9 * tubrSweepRemDeg I.S0 q 0 n
  h_hPtr_ge : I.hPtr ≤ hPtrC
  h_hPtr : hPtrC + 150 * tubrSweepRemSize I.S0 q idx n + 250 * I.k * tubrSweepRemDeg I.S0 q idx n ≤
    I.hPtr + 150 * tubrSweepRemSize I.S0 q 0 n + 250 * I.k * tubrSweepRemDeg I.S0 q 0 n

private lemma sweep_step_skip {w : ℕ}
    {P_old P_new : ℕ → ℕ → ∀ {V E : Type} [DecidableEq V] [DecidableEq E], HGraph V E → Prop}
    {I : TubrSweepIn} {q : List ℕ} {n idx hPtrC : ℕ} {SC : SBDState}
    (hP_small : ∀ {V E : Type} [DecidableEq V] [DecidableEq E] (H : HGraph V E),
      H.verts.card ≤ 6 * chipH I.k → P_new I.k I.i H)
    (hinv : SweepInv w P_old P_new I q n idx SC hPtrC) (hidx_lt : idx < n)
    (hskip : SC.nIsLeaf.getD (q.getD idx 0) 0 ≠ 0 ∨
      (SC.torsoHGraph (q.getD idx 0)).verts.card ≤ 6 * chipH I.k) :
    SweepInv w P_old P_new I q n (idx + 1) SC hPtrC := by
  have hD_step := tubrSweepRemDeg_step I.S0 q hidx_lt
  have hS_step := tubrSweepRemSize_step I.S0 q hidx_lt
  have hD_le : tubrSweepRemDeg I.S0 q (idx + 1) n ≤ tubrSweepRemDeg I.S0 q idx n := by wr_omega
  have hS_le : tubrSweepRemSize I.S0 q (idx + 1) n ≤ tubrSweepRemSize I.S0 q idx n := by wr_omega
  refine ⟨by wr_omega, hinv.hn_le, hinv.hq_len, hinv.hTop, hinv.hVA, hinv.hAd, hinv.hCapsEq,
    hinv.hseps, fun j hj1 hj2 => hinv.hunvis j (by wr_omega) hj2, ?_,
    by have := hinv.h_nN; wr_omega, by have := hinv.h_teN; wr_omega,
    by have := hinv.h_adhN; have := Nat.mul_le_mul_left (3 * I.k) hD_le; wr_omega,
    by have := hinv.h_vN; have := Nat.mul_le_mul_left (2 * I.k) hD_le; wr_omega,
    by have := hinv.h_eN; wr_omega,
    by have := hinv.h_iN; have := Nat.mul_le_mul_left (6 * I.k) hD_le; wr_omega,
    by have := hinv.h_num; wr_omega,
    by have := hinv.h_tot; have := Nat.mul_le_mul_left (6 * I.k) hD_le; wr_omega,
    fun lv hlv => by have := hinv.h_vDeg lv hlv; wr_omega,
    hinv.h_hPtr_ge,
    by have := hinv.h_hPtr; have := Nat.mul_le_mul_left (250 * I.k) hD_le; wr_omega⟩
  intro z hz
  rcases hinv.htorsos z hz with ⟨⟨j, hj1, hj2, hjeq⟩, hpold⟩ | hok
  · by_cases hji : j = idx
    · subst hji
      rcases hskip with hleaf | hcard
      · have h0 : SC.nIsLeaf.getD z.1 0 = 0 := by
          rcases (hinv.hVA.valid.leaf_flag z).2 with h0 | h1
          · exact h0
          · have := (hinv.hVA.valid.leaf_flag z).1.mp h1; wr_omega
        exact (hleaf (hjeq.symm ▸ h0)).elim
      · right
        let φ := SBDState.torsoHGraph_iso_toSBD_torso hinv.hVA hz
        exact hP_small _ (by rw [φ.card_verts_eq, ← hjeq]; exact hcard)
    · exact Or.inl ⟨⟨j, by wr_omega, hj2, hjeq⟩, hpold⟩
  · exact Or.inr hok

private lemma sweep_sumIntEdgeAdh_le {G : HGraph ℕ ℕ} {k d : ℕ}
    {StL : SBDState} (hVAl : StL.ValidAdh G) (hte_le : StL.teNext ≤ 3 * d)
    (hseps : ∀ x y : StL.ActiveNode, StL.activeTree.Adj x y →
      2 ≤ StL.activeTree.degree x → 2 ≤ StL.activeTree.degree y → (hVAl.valid.toSBD.adh x y).card < k) :
    sumIntEdgeAdh StL StL.teNext ≤ 3 * k * d := by
  have h1 : ∀ m ≤ StL.teNext, sumIntEdgeAdh StL m ≤ m * k := by
    intro m hm
    induction m with
    | zero => simp [sumIntEdgeAdh]
    | succ m ih =>
      have hih := ih (by wr_omega)
      unfold sumIntEdgeAdh
      split_ifs with h
      · have hact : StL.isActiveTE m := ⟨h.1, h.2.1, h.2.2.1⟩
        have hv' := hVAl.valid.te_valid m hact
        have hsll := hVAl.valid.adh_sll m hact
        have hlen_lt : StL.teAdhLen.getD m 0 < k := by
          rw [← hsll.2.1, ← List.length_map (f := fun s => StL.aVert.getD s 0),
            ← List.toFinset_card_of_nodup hsll.2.2.1, hVAl.adh_eq m hact]
          wr_set u : StL.ActiveNode := ⟨StL.hNode.getD (2 * m) 0, lt_of_lt_of_le hv'.1 hVAl.valid.nodeNext_le, hv'.2.1⟩
          wr_set v : StL.ActiveNode := ⟨StL.hNode.getD (2 * m + 1) 0, lt_of_lt_of_le hv'.2.2.1 hVAl.valid.nodeNext_le, hv'.2.2.2.1⟩
          have hadj : StL.activeTree.Adj u v := ⟨fun heq => hv'.2.2.2.2.1 (congrArg Subtype.val heq), m, hact, Or.inl ⟨rfl, rfl⟩⟩
          exact hseps u v hadj (hVAl.valid.deg_ge2_of_isLeaf_zero u h.2.2.2.1)
            (hVAl.valid.deg_ge2_of_isLeaf_zero v h.2.2.2.2)
        calc sumIntEdgeAdh StL m + StL.teAdhLen.getD m 0 ≤ m * k + k := by wr_omega
          _ = (m + 1) * k := by ring
      · exact hih.trans (Nat.mul_le_mul_right k (by wr_omega))
  calc sumIntEdgeAdh StL StL.teNext ≤ StL.teNext * k := h1 StL.teNext le_rfl
    _ ≤ (3 * d) * k := Nat.mul_le_mul_right k hte_le
    _ = 3 * k * d := by ring

private lemma sweep_step_refine {w : ℕ}
    {P_old P_new : ℕ → ℕ → ∀ {V E : Type} [DecidableEq V] [DecidableEq E], HGraph V E → Prop}
    {extraPre : HGraph ℕ ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    {I : TubrSweepIn} {q : List ℕ} {n idx hPtrC hPtr' d nV : ℕ}
    {SC St' S' : SBDState} {l2a vm nodeMap : List ℕ}
    (hP_old_iso : ∀ {V₁ E₁ V₂ E₂ : Type} [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
      {H₁ : HGraph V₁ E₁} {H₂ : HGraph V₂ E₂} {fV : V₁ → V₂} {fE : E₁ → E₂},
      HGraphIso H₁ H₂ fV fE → P_old I.k I.i H₁ → P_old I.k I.i H₂)
    (hP_new_iso : ∀ {V₁ E₁ V₂ E₂ : Type} [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
      {H₁ : HGraph V₁ E₁} {H₂ : HGraph V₂ E₂} {fV : V₁ → V₂} {fE : E₁ → E₂},
      HGraphIso H₁ H₂ fV fE → P_new I.k I.i H₁ → P_new I.k I.i H₂)
    (hOk : I.Ok w P_old extraPre) (hinv : SweepInv w P_old P_new I q n idx SC hPtrC) (hidx_lt : idx < n)
    (hd_eq : d = SC.nDeg.getD (q.getD idx 0) 0)
    (ht_deg : 2 ≤ SC.activeTree.degree ⟨q.getD idx 0,
      lt_of_lt_of_le (hinv.hunvis idx (le_refl _) hidx_lt).1 (hinv.hCapsEq.1 ▸ hOk.hPre.choose.valid.nodeNext_le),
      (hinv.hunvis idx (le_refl _) hidx_lt).2.1⟩)
    (hcomp : VertCompaction (SC.torsoHGraph (q.getD idx 0)) nV l2a vm)
    (hnV1 : 1 ≤ nV)
    (hVA_c : St'.ValidAdh (compactHGraph (SC.torsoHGraph (q.getD idx 0)) (fun av => vm.getD av 0 - 1)))
    (hcapVG' : St'.capVG = nV)
    (hsepsSt : ∀ x y : St'.ActiveNode, St'.activeTree.Adj x y →
      2 ≤ St'.activeTree.degree x → 2 ≤ St'.activeTree.degree y →
      (hVA_c.valid.toSBD.adh x y).card < I.k ∧
        (compactHGraph (SC.torsoHGraph (q.getD idx 0)) (fun av => vm.getD av 0 - 1)).IsDoublyTriWellLinked
          (hVA_c.valid.toSBD.edgeSide x y))
    (htorsosSt : ∀ z : St'.ActiveNode, 2 ≤ St'.activeTree.degree z → P_new I.k I.i (hVA_c.valid.toSBD.torso z))
    (hSt'_nN : St'.nodeNext ≤ 2 * d + 1) (hSt'_teN : St'.teNext ≤ 2 * d + 1)
    (hSt'_vN : St'.vNext ≤ 3 * SC.nSize.getD (q.getD idx 0) 0 + 2 * I.k * d)
    (hd3 : 3 ≤ d)
    (hR : IsReplacedState SC (liftedSBDStateSafe St' l2a nV SC.hg.capV) S' (q.getD idx 0) nodeMap)
    (hVA' : S'.ValidAdh I.G) (hAd' : I.L.AddrsOk S' w)
    (hS'_eN : S'.hg.edgeNext = SC.hg.edgeNext +
      2 * countIntEdges (liftedSBDStateSafe St' l2a nV SC.hg.capV) St'.teNext +
      countLeaves (liftedSBDStateSafe St' l2a nV SC.hg.capV) St'.nodeNext)
    (hS'_iN : S'.hg.incNext = SC.hg.incNext +
      2 * sumIntEdgeAdh (liftedSBDStateSafe St' l2a nV SC.hg.capV) St'.teNext +
      sumLeafDstInc (liftedSBDStateSafe St' l2a nV SC.hg.capV) St'.nodeNext)
    (hS'_num : S'.hg.numEdges = SC.hg.numEdges +
      2 * countIntEdges (liftedSBDStateSafe St' l2a nV SC.hg.capV) St'.teNext)
    (hS'_tot : S'.hg.totalInc ≤ SC.hg.totalInc +
      2 * sumIntEdgeAdh (liftedSBDStateSafe St' l2a nV SC.hg.capV) St'.teNext +
      sumLeafDstInc (liftedSBDStateSafe St' l2a nV SC.hg.capV) St'.nodeNext)
    (hS'_vDeg : ∀ lv < SC.hg.capV, S'.hg.vDeg.getD lv 0 ≤ SC.hg.vDeg.getD lv 0 +
      2 * countIntEdges (liftedSBDStateSafe St' l2a nV SC.hg.capV) St'.teNext +
      countLeaves (liftedSBDStateSafe St' l2a nV SC.hg.capV) St'.nodeNext)
    (hPtr_ge : hPtrC ≤ hPtr')
    (hPtr_step : hPtr' ≤ hPtrC + 150 * SC.nSize.getD (q.getD idx 0) 0 + 250 * I.k * d) :
    SweepInv w P_old P_new I q n (idx + 1) S' hPtr' := by
  wr_set t := q.getD idx 0
  have hunv_t := hinv.hunvis idx (le_refl _) hidx_lt
  have ht_cap : t < SC.capN := lt_of_lt_of_le hunv_t.1 (hinv.hCapsEq.1 ▸ hOk.hPre.choose.valid.nodeNext_le)
  have ht_act : SC.nActive.getD t 0 = 1 := hunv_t.2.1
  let tN : SC.ActiveNode := ⟨t, ht_cap, ht_act⟩
  have hD_step := tubrSweepRemDeg_step I.S0 q hidx_lt
  have hS_step := tubrSweepRemSize_step I.S0 q hidx_lt
  have ht_leaf_sc : SC.nIsLeaf.getD t 0 = 0 := by
    rcases (hinv.hVA.valid.leaf_flag tN).2 with h0 | h1
    · exact h0
    · have hle1 := (hinv.hVA.valid.leaf_flag tN).1.mp h1
      have hge2 : 2 ≤ SC.activeTree.degree tN := ht_deg
      wr_omega
  have ht_leaf0 : I.S0.nIsLeaf.getD t 0 = 0 := by
    dsimp only [t] at ht_leaf_sc ⊢; have := hunv_t.2.2.1; wr_omega
  have ht_deg0 : I.S0.nDeg.getD t 0 = d := by rw [hd_eq, hunv_t.2.2.2.1]
  have ht_sz0 : I.S0.nSize.getD t 0 = SC.nSize.getD t 0 := hunv_t.2.2.2.2.1.symm
  have hsaF_t : SBDState.saF I.S0 t = SC.nSize.getD t 0 := by
    unfold SBDState.saF; simp only [ht_leaf0, ↓reduceIte, ht_sz0]
  dsimp only [t] at ht_leaf0 ht_deg0
  simp only [ht_leaf0, ↓reduceIte, ht_deg0] at hD_step
  rw [hsaF_t] at hS_step
  have ⟨_, hsum_d, _⟩ := torso_d_and_sumInc hinv.hVA ht_deg
  obtain ⟨hseps', htorsos'⟩ := tubr_replace_torso_transfer
    (P_new := P_new I.k I.i) (fun φ h => hP_new_iso φ h)
    hinv.hVA ht_cap ht_act ht_deg hnV1 hcomp hVA_c hcapVG' hinv.hseps hsepsSt htorsosSt hR hVA'
  wr_set StL := liftedSBDStateSafe St' l2a nV SC.hg.capV
  have hnI_le : countIntNodes StL St'.nodeNext ≤ 3 * d := (countIntNodes_le _ _).trans (by wr_omega)
  have hnE_le : countIntEdges StL St'.teNext ≤ 3 * d := (countIntEdges_le _ _).trans (by wr_omega)
  have hnL_le : countLeaves StL St'.nodeNext ≤ 3 * d := (countLeaves_le _ _).trans (by wr_omega)
  have hH_lt : ∀ av ∈ (SC.torsoHGraph t).verts, av < SC.hg.capV := fun av hav => by
    obtain ⟨e, he, hve⟩ := HGraph.mem_verts.mp hav
    rw [SC.torsoHGraph_inc_of_mem he] at hve
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact lt_of_lt_of_le (hinv.hVA.valid.arena_verts_lt _ (hinv.hVA.valid.arena_edge_of_half tN ht_deg h hh).1 av hve).1
      hinv.hVA.valid.vNext_le
  obtain ⟨hVAl, hl_props⟩ := liftedSBDStateSafe_validAdh hnV1 hcomp hVA_c hcapVG' hH_lt
  have hsA_le : sumIntEdgeAdh StL St'.teNext ≤ 3 * I.k * d :=
    sweep_sumIntEdgeAdh_le hVAl (by change St'.teNext ≤ 3 * d; wr_omega) fun u v hadj hu hv => by
      rw [((hl_props hVAl).2.1 u v hadj).2.1]; exact (hsepsSt u v hadj hu hv).1
  have hsDst_le : sumLeafDstInc StL St'.nodeNext ≤ SC.nSize.getD t 0 :=
    (sumLeafDstInc_le_sum_inc hinv.hVA.valid ht_cap ht_act ht_deg hVAl).trans (by
      have : (∑ e ∈ (SC.torsoHGraph t).edges, ((SC.torsoHGraph t).inc e).card) + SC.nDeg.getD t 0 = SC.nSize.getD t 0 := hsum_d
      wr_omega)
  have hmul2k : 2 * I.k * (tubrSweepRemDeg I.S0 q (idx + 1) n + d) =
      2 * I.k * tubrSweepRemDeg I.S0 q (idx + 1) n + 2 * I.k * d := Nat.mul_add _ _ _
  have hmul3k : 3 * I.k * (tubrSweepRemDeg I.S0 q (idx + 1) n + d) =
      3 * I.k * tubrSweepRemDeg I.S0 q (idx + 1) n + 3 * I.k * d := Nat.mul_add _ _ _
  have hmul6k : 6 * I.k * (tubrSweepRemDeg I.S0 q (idx + 1) n + d) =
      6 * I.k * tubrSweepRemDeg I.S0 q (idx + 1) n + 6 * I.k * d := Nat.mul_add _ _ _
  have hmul250k : 250 * I.k * (tubrSweepRemDeg I.S0 q (idx + 1) n + d) =
      250 * I.k * tubrSweepRemDeg I.S0 q (idx + 1) n + 250 * I.k * d := Nat.mul_add _ _ _
  have h23 : 2 * (3 * I.k * d) = 6 * I.k * d := by ring
  have hStL_nN : StL.nodeNext = St'.nodeNext := rfl
  have hStL_teN : StL.teNext = St'.teNext := rfl
  have hStL_vN : StL.vNext = St'.vNext := rfl
  change S'.hg.incNext = SC.hg.incNext + 2 * sumIntEdgeAdh StL St'.teNext + sumLeafDstInc StL St'.nodeNext at hS'_iN
  change S'.hg.totalInc ≤ SC.hg.totalInc + 2 * sumIntEdgeAdh StL St'.teNext + sumLeafDstInc StL St'.nodeNext at hS'_tot
  refine ⟨by wr_omega, hinv.hn_le, hinv.hq_len, hinv.hTop, hVA', hAd',
    ⟨hR.caps.1.trans hinv.hCapsEq.1, hR.caps.2.1.trans hinv.hCapsEq.2.1,
     hR.caps.2.2.1.trans hinv.hCapsEq.2.2.1, hR.caps.2.2.2.1.trans hinv.hCapsEq.2.2.2.1,
     hR.caps.2.2.2.2.1.trans hinv.hCapsEq.2.2.2.2.1, hR.caps.2.2.2.2.2.1.trans hinv.hCapsEq.2.2.2.2.2.1,
     hR.caps.2.2.2.2.2.2.trans hinv.hCapsEq.2.2.2.2.2.2⟩,
    hseps', ?_, ?_,
    by have := hinv.h_nN; have := hR.nodeNext_eq; rw [hStL_nN] at this; wr_omega,
    by have := hinv.h_teN; have := hR.teNext_eq; rw [hStL_teN] at this; wr_omega,
    by have hadhN := hinv.h_adhN; have := hR.adhNext_eq; rw [hStL_teN] at this; rw [hD_step, hmul3k] at hadhN; wr_omega,
    by have hvN := hinv.h_vN; have := hR.vNext_eq; rw [hStL_vN] at this; rw [hD_step, hmul2k, hS_step] at hvN; wr_omega,
    by have := hinv.h_eN; wr_omega,
    by have := hinv.h_iN; rw [hD_step, hmul6k, hS_step] at this; wr_omega,
    by have := hinv.h_num; wr_omega,
    by have := hinv.h_tot; rw [hD_step, hmul6k, hS_step] at this; wr_omega,
    fun lv hlv => by
      have h1 := hS'_vDeg lv (hinv.hCapsEq.2.2.2.2.1.symm ▸ hlv)
      have h2 := hinv.h_vDeg lv hlv; wr_omega,
    hinv.h_hPtr_ge.trans hPtr_ge,
    by have := hinv.h_hPtr; rw [hD_step, hmul250k, hS_step] at this; wr_omega⟩
  · intro j hj1 hj2
    have hu_old := hinv.hunvis j (by wr_omega) hj2
    have hne : q.getD j 0 ≠ t := fun heq => by
      have hlen_q : n ≤ q.length := by have := hinv.hn_le; have := hinv.hq_len; wr_omega
      have := SBDState.eq_of_getD_eq hinv.hTop.nodup hj2 hidx_lt hlen_q heq; wr_omega
    have hu_lt_SC : q.getD j 0 < SC.nodeNext :=
      hinv.hVA.valid.active_lt _ (lt_of_lt_of_le hu_old.1 (hinv.hCapsEq.1 ▸ hOk.hPre.choose.valid.nodeNext_le)) hu_old.2.1
    have hno := hR.node_old (q.getD j 0) hu_lt_SC hne
    refine ⟨hu_old.1, hno.1.trans hu_old.2.1, hno.2.1.trans hu_old.2.2.1,
      hno.2.2.2.1.trans hu_old.2.2.2.1, hno.2.2.2.2.1.trans hu_old.2.2.2.2.1, fun hlf' => ?_⟩
    have hlfC : SC.nIsLeaf.getD (q.getD j 0) 0 = 0 := by rw [← hno.2.1]; exact hlf'
    have hu_cap : q.getD j 0 < SC.capN :=
      lt_of_lt_of_le hu_old.1 (hinv.hCapsEq.1 ▸ hOk.hPre.choose.valid.nodeNext_le)
    have hu_deg : 2 ≤ SC.activeTree.degree ⟨q.getD j 0, hu_cap, hu_old.2.1⟩ :=
      hinv.hVA.valid.deg_ge2_of_isLeaf_zero _ hlfC
    exact (isReplacedState_other_torsoHGraph_eq hinv.hVA.valid ht_cap ht_act ht_deg hVAl.valid hR
      hu_cap hu_old.2.1 hne hu_deg).trans (hu_old.2.2.2.2.2 hlfC)
  · intro z hz
    rcases htorsos' z hz with ⟨u, huz, hune, hudeg, fV, fE, hIso⟩ | hok
    · rcases hinv.htorsos u hudeg with ⟨⟨j, hj1, hj2, hjeq⟩, hpold⟩ | hok_u
      · have hne_j : j ≠ idx := fun h => hune (hjeq.symm.trans (by rw [h]))
        exact Or.inl ⟨⟨j, by wr_omega, hj2, hjeq.trans huz⟩, hP_old_iso hIso hpold⟩
      · exact Or.inr (hP_new_iso hIso hok_u)
    · exact Or.inr hok

private lemma sweep_exit {w : ℕ}
    {P_old P_new : ℕ → ℕ → ∀ {V E : Type} [DecidableEq V] [DecidableEq E], HGraph V E → Prop}
    {extraPre : HGraph ℕ ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    {I : TubrSweepIn} {q : List ℕ} {n hPtrC : ℕ} {SC : SBDState}
    (hOk : I.Ok w P_old extraPre) (hinv : SweepInv w P_old P_new I q n n SC hPtrC) :
    TubrSweepPost (P_new I.k I.i) I.G I.k SC ∧ TubrSweepPoolPost I.G I.k I.r I.S0 SC I.hPtr hPtrC := by
  have hVA0 := hOk.hPre.choose
  have hseps0 := hOk.hPre.choose_spec.1
  have hD0 := tubrSweepRemDeg_le hVA0 hinv.hTop (by have := hinv.hn_le; have := hinv.hq_len; wr_omega)
  have hS0 := tubrSweepRemSize_le hVA0 hOk.hrk
    (fun x y hxy hx hy => (hseps0 x y hxy hx hy).1) hinv.hTop
    (by have := hinv.hn_le; have := hinv.hq_len; wr_omega)
  have hDn : tubrSweepRemDeg I.S0 q n n = 0 := by unfold tubrSweepRemDeg; simp
  have hSn : tubrSweepRemSize I.S0 q n n = 0 := by unfold tubrSweepRemSize; simp
  have h3k := Nat.mul_le_mul_left (3 * I.k) hD0
  have h2k := Nat.mul_le_mul_left (2 * I.k) hD0
  have h6k := Nat.mul_le_mul_left (6 * I.k) hD0
  have h250k := Nat.mul_le_mul_left (250 * I.k) hD0
  have h3k' : 3 * I.k * (3 * I.G.edges.card) = 9 * I.k * I.G.edges.card := by ring
  have h2k' : 2 * I.k * (3 * I.G.edges.card) = 6 * I.k * I.G.edges.card := by ring
  have h6k' : 6 * I.k * (3 * I.G.edges.card) = 18 * I.k * I.G.edges.card := by ring
  have h250k' : 250 * I.k * (3 * I.G.edges.card) = 750 * I.k * I.G.edges.card := by ring
  have h3s' : 3 * (3 * (max I.r I.k + 1) * I.G.edges.card) = 9 * (max I.r I.k + 1) * I.G.edges.card := by ring
  have h150s' : 150 * (3 * (max I.r I.k + 1) * I.G.edges.card) = 450 * (max I.r I.k + 1) * I.G.edges.card := by ring
  refine ⟨⟨hinv.hVA, hinv.hseps, fun z hz => ?_⟩,
    ⟨hinv.hCapsEq,
     by have := hinv.h_nN; rw [hDn] at this; wr_omega,
     by have := hinv.h_teN; rw [hDn] at this; wr_omega,
     by have := hinv.h_adhN; rw [hDn] at this; wr_omega,
     by have := hinv.h_vN; rw [hDn, hSn] at this; wr_omega,
     by have := hinv.h_eN; rw [hDn] at this; wr_omega,
     by have := hinv.h_iN; rw [hDn, hSn] at this; wr_omega,
     by have := hinv.h_num; rw [hDn] at this; wr_omega,
     by have := hinv.h_tot; rw [hDn, hSn] at this; wr_omega,
     fun lv hlv => by have := hinv.h_vDeg lv hlv; rw [hDn] at this; wr_omega,
     hinv.h_hPtr_ge,
     by have := hinv.h_hPtr; rw [hDn, hSn] at this; wr_omega⟩⟩
  rcases hinv.htorsos z hz with ⟨⟨j, hj1, hj2, _⟩, _⟩ | hok
  · wr_omega
  · exact hok

private lemma sweep_rep_bounds {w : ℕ}
    {P_old P_new : ℕ → ℕ → ∀ {V E : Type} [DecidableEq V] [DecidableEq E], HGraph V E → Prop}
    {extraPre : HGraph ℕ ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    {I : TubrSweepIn} {qBfs : List ℕ} {n idx hPtrC d sz : ℕ}
    {SC StL : SBDState}
    (hOk : I.Ok w P_old extraPre) (hinv : SweepInv w P_old P_new I qBfs n idx SC hPtrC)
    (hD0_le : tubrSweepRemDeg I.S0 qBfs 0 n ≤ 3 * I.G.edges.card)
    (hS0_le : tubrSweepRemSize I.S0 qBfs 0 n ≤ 3 * (max I.r I.k + 1) * I.G.edges.card)
    (hD_t : d ≤ tubrSweepRemDeg I.S0 qBfs idx n)
    (hS_t : sz ≤ tubrSweepRemSize I.S0 qBfs idx n)
    (hd_le_3m : d ≤ 3 * I.G.edges.card) (hsz4_w : 4 * sz + 10 < 2 ^ w)
    (hStL_nN_le : StL.nodeNext ≤ 2 * d + 1)
    (hStL_teN_le : StL.teNext ≤ 2 * d + 1)
    (hStL_vN_le : StL.vNext ≤ 3 * sz + 2 * I.k * d)
    (hnI_le2 : countIntNodes StL StL.nodeNext ≤ 2 * d + 1)
    (hnI_le : countIntNodes StL StL.nodeNext ≤ 3 * d)
    (hnE_le : countIntEdges StL StL.teNext ≤ 3 * d)
    (hnL_le : countLeaves StL StL.nodeNext ≤ 3 * d)
    (hsA_le : sumIntEdgeAdh StL StL.teNext ≤ 3 * I.k * d)
    (hsDst_le : sumLeafDstInc StL StL.nodeNext ≤ sz) :
    StL.nodeNext ≤ I.slot ∧
    countIntNodes StL StL.nodeNext ≤ I.slot ∧
    SC.vNext + StL.vNext ≤ SC.hg.capV ∧
    SC.nodeNext + countIntNodes StL StL.nodeNext ≤ SC.capN ∧
    SC.teNext + countIntEdges StL StL.teNext ≤ SC.capTE ∧
    SC.adhNext + sumIntEdgeAdh StL StL.teNext ≤ SC.capA ∧
    SC.hg.edgeNext + 2 * countIntEdges StL StL.teNext + countLeaves StL StL.nodeNext ≤ SC.hg.capE ∧
    SC.hg.incNext + 2 * sumIntEdgeAdh StL StL.teNext + sumLeafDstInc StL StL.nodeNext ≤ SC.hg.capI ∧
    SC.hg.numEdges + 2 * countIntEdges StL StL.teNext + 1 < 2 ^ w ∧
    SC.hg.totalInc + 2 * sumIntEdgeAdh StL StL.teNext + sumLeafDstInc StL StL.nodeNext + 1 < 2 ^ w ∧
    (∀ lv < SC.hg.capV, SC.hg.vDeg.getD lv 0 + 2 * countIntEdges StL StL.teNext + countLeaves StL StL.nodeNext + 1 < 2 ^ w) ∧
    2 * StL.teNext + 2 < 2 ^ w ∧
    sumIntEdgeAdh StL StL.teNext + 1 < 2 ^ w ∧
    sumLeafDstInc StL StL.nodeNext + 1 < 2 ^ w := by
  have h2k_D := Nat.mul_le_mul_left (2 * I.k) hD0_le
  have h3k_D := Nat.mul_le_mul_left (3 * I.k) hD0_le
  have h6k_D := Nat.mul_le_mul_left (6 * I.k) hD0_le
  have h2k_t := Nat.mul_le_mul_left (2 * I.k) hD_t
  have h3k_t := Nat.mul_le_mul_left (3 * I.k) hD_t
  have h6k_t := Nat.mul_le_mul_left (6 * I.k) hD_t
  have h2k' : 2 * I.k * (3 * I.G.edges.card) = 6 * I.k * I.G.edges.card := by ring
  have h3k' : 3 * I.k * (3 * I.G.edges.card) = 9 * I.k * I.G.edges.card := by ring
  have h6k' : 6 * I.k * (3 * I.G.edges.card) = 18 * I.k * I.G.edges.card := by ring
  have h3s' : 3 * (3 * (max I.r I.k + 1) * I.G.edges.card) = 9 * (max I.r I.k + 1) * I.G.edges.card := by ring
  have h23 : 2 * (3 * I.k * d) = 6 * I.k * d := by ring
  refine ⟨by have := hOk.hnm_sl; wr_omega,
    by have := hOk.hnm_sl; wr_omega,
    by rw [hinv.hCapsEq.2.2.2.2.1]; have := hinv.h_vN; have := hOk.hCaps.capV; wr_omega,
    by rw [hinv.hCapsEq.1]; have := hinv.h_nN; have := hOk.hCaps.capN; wr_omega,
    by rw [hinv.hCapsEq.2.1]; have := hinv.h_teN; have := hOk.hCaps.capTE; wr_omega,
    by rw [hinv.hCapsEq.2.2.1]; have := hinv.h_adhN; have := hOk.hCaps.capA; wr_omega,
    by rw [hinv.hCapsEq.2.2.2.2.2.1]; have := hinv.h_eN; have := hOk.hCaps.capE; wr_omega,
    by rw [hinv.hCapsEq.2.2.2.2.2.2]; have := hinv.h_iN; have := hOk.hCaps.capI; wr_omega,
    by have := hinv.h_num; have := hOk.hCaps.wNum; wr_omega,
    by have := hinv.h_tot; have := hOk.hCaps.wTot; wr_omega,
    fun lv hlv => by
      have hlv0 : lv < I.S0.hg.capV := hinv.hCapsEq.2.2.2.2.1 ▸ hlv
      have := hinv.h_vDeg lv hlv0; have := hOk.hCaps.wDeg lv hlv0; wr_omega,
    by have := hOk.hCaps.wTE; have := hinv.h_teN; have := hOk.hCaps.capTE; wr_omega,
    by have := hinv.h_adhN; have := hOk.hCaps.capA; have := hOk.hCaps.wA; wr_omega,
    by wr_omega⟩

/-! ## Unified verification theorem `tubrPhaseSweep_meets` -/

set_option maxHeartbeats 800000 in
/-- **Unified sweep correctness & timing (`tubrPhaseSweep_meets`)**: given a single-torso
refinement procedure `refineOneP` meeting `tubrRefineOneSpec` with per-torso cost `refineCost`,
`tubrPhaseSweep` sweeps all active nodes of `S0` and establishes `TubrSweepPost P_new` and
`TubrSweepPoolPost` in deterministic time `unitCost * (3 * (max r k + 1) * |E(G)|) + 1200 * |E(G)| + 500`. -/
theorem tubrPhaseSweep_meets {w : ℕ} {p : Program}
    {f runBfsP scanTorsoP resetVMP refineOneP liftVertsP swapGMarkP replaceNodeP : ℕ}
    {P_old P_new : ℕ → ℕ → ∀ {V E : Type} [DecidableEq V] [DecidableEq E], HGraph V E → Prop}
    {workAssn : ℕ → ℕ → ℕ → ℕ → Assn}
    {extraPre : HGraph ℕ ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    {sIVal hIVal : ℕ → ℕ}
    {unitCost : ℕ → ℕ → ℕ → ℕ}
    {refineCost : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hP_old_iso_iff : ∀ k i {V₁ E₁ V₂ E₂ : Type} [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
      {H₁ : HGraph V₁ E₁} {H₂ : HGraph V₂ E₂} {fV : V₁ → V₂} {fE : E₁ → E₂},
      HGraphIso H₁ H₂ fV fE → (P_old k i H₁ ↔ P_old k i H₂))
    (hP_new_iso : ∀ k i {V₁ E₁ V₂ E₂ : Type} [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
      {H₁ : HGraph V₁ E₁} {H₂ : HGraph V₂ E₂} {fV : V₁ → V₂} {fE : E₁ → E₂},
      HGraphIso H₁ H₂ fV fE → P_new k i H₁ → P_new k i H₂)
    (hP_small : ∀ k i {V E : Type} [DecidableEq V] [DecidableEq E] (H : HGraph V E),
      H.verts.card ≤ 6 * chipH k → P_new k i H)
    (hUnit_ge : ∀ i k r, 500 ≤ unitCost i k r)
    (hStepCost : ∀ {i k r d sumI nV sz stVN stAN repW : ℕ},
      1 ≤ k → 1 ≤ i → i ≤ k → 3 ≤ d → nV ≤ sumI → d + sumI = sz →
      stVN ≤ nV + 2 * sumI + 2 * (d * k) → stAN ≤ 1 + 2 * sumI + d * k →
      repW ≤ 50 * (nV + 2 * sumI + 2 * (d * k)) + 600 * (2 * d + 1) * max r k + 500 * sz + 4200 * d + 3000 →
      (70 * d + 90 * sumI + 160) + refineCost i k r d sumI nV +
        (60 * stVN + 60 * stAN + 160) + 30 + repW + 350 ≤ unitCost i k r * sz)
    (hp : p.procs[f]? = some (tubrPhaseSweep runBfsP scanTorsoP resetVMP refineOneP
      liftVertsP swapGMarkP replaceNodeP))
    (hBfs : Meets w p runBfsP ((tubrRunBfsSpec w).withCost fun x _ => 100 * x.2.2.1.bfsWork [] + 140))
    (hScan : Meets w p scanTorsoP ((tubrScanTorsoSpec w).withCost fun I _ =>
      70 * (I.S.nodeHalfEdges I.t).length + 90 * torsoRemInc I.S I.t 0 + 160))
    (hRst : Meets w p resetVMP ((tubrResetVMarkSpec w).withCost fun x _ => 40 * x.2.2.2.2.1 + 60))
    (hRefine : Meets w p refineOneP ((tubrRefineOneSpec w P_old P_new workAssn extraPre sIVal hIVal).withCost
      fun I _ => refineCost I.i I.k I.r I.d I.sumI I.nV))
    (hLift : Meets w p liftVertsP ((tubrLiftVertsSafeSpec w).withCost fun I _ =>
      60 * I.St.vNext + 60 * I.St.adhNext + 160))
    (hSwap : Meets w p swapGMarkP ((tubrSwapGMarkSpec w).withCost fun _ _ => 30))
    (hRep : Meets w p replaceNodeP ((sbdReplaceNodeSpec w).withCost fun I _ =>
      replaceNodeWork I.S I.St)) :
    Meets w p f ((tubrPhaseSweepSpec w P_old P_new workAssn extraPre sIVal hIVal).withCost
      fun I _ => unitCost I.i I.k I.r * (3 * (max I.r I.k + 1) * I.G.edges.card) + 1200 * I.G.edges.card + 500) := by
  sep_enter I with hOk
  have hVA0 := hOk.hPre.choose
  have hseps0 := hOk.hPre.choose_spec.1
  have htorsos0 := hOk.hPre.choose_spec.2
  have h1W : 1 < 2 ^ w := by have := hOk.hw28; wr_omega
  have hD0 : I.L.descP + 23 < 2 ^ w := hOk.hAd.descP
  have hScW := hOk.hwSc
  -- Compute slot addresses `qP, l2aP, edgeIdsP, nodeMapP, qBufP`
  sep_step; subst hqP
  sep_step; subst hl2aP
  sep_step; subst hedgeIdsP
  sep_step; subst hnodeMapP
  sep_step; subst hqBufP
  -- Split `tubrSweepScr` into `gMarkBuf` + 5 individual `Assn.block` slots
  have hScrSplit : tubrSweepScr I.sc I.slot I.S0.hg.capV =
      Assn.list I.sc (List.replicate I.S0.hg.capV 0) *
      Assn.block (I.sc + 4 * I.slot) I.slot *
      Assn.block (I.sc + 5 * I.slot) I.slot *
      Assn.block (I.sc + 6 * I.slot) I.slot *
      Assn.block (I.sc + 7 * I.slot) I.slot *
      Assn.block (I.sc + 8 * I.slot) I.slot := by
    unfold tubrSweepScr
    rw [tubr_slot_peel I.sc I.slot 4 4, tubr_slot_peel I.sc I.slot 5 3,
      tubr_slot_peel I.sc I.slot 6 2, tubr_slot_peel I.sc I.slot 7 1,
      show 1 * I.slot = I.slot by ring]
    ac_rfl
  sep_apply hScrSplit
  -- Open prefix `I.S0.capN` of `qP` slot for `tubrRunBfs`
  have hqP_cap : I.sc + 4 * I.slot + I.S0.capN < 2 ^ w := by have := hOk.hcapN_sl; wr_omega
  sep_apply (tubr_blk_split_prefix (a := I.sc + 4 * I.slot) hOk.hcapN_sl)
  refine se_open_block_at 3 rfl fun q0 hq0_len => ?_
  dsimp only [List.set]
  have hVA0_v := hVA0.valid
  have hAd0 := hOk.hAd
  sep_step from (I.G, I.L, I.S0, q0)
  wr_set qBfs := q
  have hqBfs_len : qBfs.length = I.S0.capN := by assumption
  have hn_le : n ≤ I.S0.capN := by assumption
  have hTop0 : I.S0.IsTopOrder (qBfs.take n) := by assumption
  -- Read `nIsLeafP`, `nDegP`, `nSizeP` from `I.L.descP`
  sep_apply (tubr_sbd_split_desc I.L I.S0)
  sep_apply (tubr_sbd_desc_eq I.L)
  sep_step; sep_step; sep_step
  sep_apply (tubr_sbd_desc_eq I.L).symm
  sep_apply (tubr_sbd_split_desc I.L I.S0).symm
  have hh6W : 6 * chipH I.k < 2 ^ w := by have := hOk.hCaps.wH6; wr_omega
  sep_step -- h6 := 6 * hK
  sep_step -- idx := 0
  have hD0_le := tubrSweepRemDeg_le hVA0 hTop0 (by wr_omega)
  have hS0_le := tubrSweepRemSize_le hVA0 hOk.hrk
    (fun x y hxy hx hy => (hseps0 x y hxy hx hy).1) hTop0 (by wr_omega)
  have hInitInv : SweepInv w P_old P_new I qBfs n 0 I.S0 I.hPtr := by
    refine ⟨Nat.zero_le _, hn_le, hqBfs_len, hTop0, hVA0, hOk.hAd,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hseps0, ?_, ?_,
      le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
      fun _ _ => le_rfl, le_rfl, le_rfl⟩
    · intro j _ hj
      have hmem : qBfs.getD j 0 ∈ qBfs.take n := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
        have : qBfs[j]'(by wr_omega) = (qBfs.take n)[j]'(by rw [List.length_take]; wr_omega) := by
          rw [List.getElem_take]
        rw [this]; exact List.getElem_mem _
      have hact := (hTop0.mem_iff _).mp hmem
      exact ⟨hVA0.valid.active_lt _ hact.1 hact.2, hact.2, rfl, rfl, rfl, fun _ => rfl⟩
    · intro z hz
      have hmem : z.1 ∈ qBfs.take n := (hTop0.mem_iff _).mpr ⟨z.2.1, z.2.2⟩
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
      rw [List.length_take, Nat.min_eq_left (by wr_omega)] at hj
      rw [List.getElem_take] at hjeq
      have hget : qBfs.getD j 0 = z.1 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hjeq
      exact Or.inl ⟨⟨j, Nat.zero_le _, hj, hget⟩, htorsos0 z hz⟩
  have hbfs_le : I.S0.bfsWork [] ≤ 6 * I.G.edges.card := hVA0.valid.bfsWork_le
  have hn_le_mE : n ≤ 6 * I.G.edges.card := by
    have h1 : (qBfs.take n).length = I.S0.activeSet.card := by
      rw [← List.toFinset_card_of_nodup hTop0.nodup]
      congr 1; ext x; rw [List.mem_toFinset, hTop0.mem_iff, SBDState.mem_activeSet]
    have h2 : I.S0.activeSet.card ≤ I.S0.bfsWork [] := by
      have hbw : I.S0.bfsWork [] = ∑ t ∈ I.S0.activeSet, (I.S0.nDeg.getD t 0 + 1) := by
        unfold SBDState.bfsWork
        congr 1; ext x; simp [SBDState.mem_activeSet]
      rw [hbw]
      calc I.S0.activeSet.card = ∑ _t ∈ I.S0.activeSet, 1 := by simp
        _ ≤ ∑ t ∈ I.S0.activeSet, (I.S0.nDeg.getD t 0 + 1) := Finset.sum_le_sum fun _ _ => by wr_omega
    rw [List.length_take, Nat.min_eq_left (by wr_omega)] at h1
    wr_omega
  -- Main `while idx < n` loop: 3-component logical state `(idx, SC, hPtrC)` + opaque scratch blocks!
  sep_while (fun (st : (ℕ × SBDState × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) =>
    let idx := st.1.1; let SC := st.1.2.1; let hPtrC := st.1.2.2
    let r := st.2
    (⟨[I.L.descP, I.k, I.i, sIVal I.i, hIVal I.i, chipH I.k, max I.r I.k, hPtrC, I.sc, I.slot,
       I.sc + 4 * I.slot, I.sc + 5 * I.slot, I.sc + 6 * I.slot, I.sc + 7 * I.slot, I.sc + 8 * I.slot,
       n, I.L.nIsLeafP, I.L.nDegP, I.L.nSizeP, 6 * chipH I.k, idx,
       r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2],
      SweepInv w P_old P_new I qBfs n idx SC hPtrC,
      unitCost I.i I.k I.r * tubrSweepRemSize I.S0 qBfs idx n + 95 * (n - idx) + 30,
      [sbdAssn I.L SC,
       Assn.tank hPtrC (I.tankRem - (hPtrC - I.hPtr)),
       Assn.list I.sc (List.replicate I.S0.hg.capV 0),
       Assn.list (I.sc + 4 * I.slot) qBfs,
       Assn.block (I.sc + 5 * I.slot) I.slot,
       Assn.block (I.sc + 6 * I.slot) I.slot,
       Assn.block (I.sc + 7 * I.slot) I.slot,
       Assn.block (I.sc + 8 * I.slot) I.slot,
       Assn.block (I.sc + 4 * I.slot + I.S0.capN) (I.slot - I.S0.capN),
       workAssn I.sc I.slot I.G.edges.card I.k]⟩ : SInv))
    (fun st => n - st.1.1)
    from ((0, I.S0, I.hPtr), (0, 0, 0, 0, 0, 0, 0, 0))
    with ⟨⟨idx, SC, hPtrC⟩, ⟨tO, isLO, dO, szO, sumIO, nVO, stDO, uO⟩⟩
  · -- Loop body: `idx < n`
    have hidx_lt : idx < n := hcond
    have hinv : SweepInv w P_old P_new I qBfs n idx SC hPtrC := hinv
    have hidx_q : idx < qBfs.length := by have := hinv.hn_le; have := hinv.hq_len; wr_omega
    have hunv := hinv.hunvis idx (le_refl _) hidx_lt
    wr_set t := qBfs.getD idx 0
    have ht_cap : t < SC.capN := lt_of_lt_of_le hunv.1 (hinv.hCapsEq.1 ▸ hVA0.valid.nodeNext_le)
    have ht_nL : t < SC.nIsLeaf.length := by rw [hinv.hVA.valid.len_nIsLeaf]; exact ht_cap
    have ht_nD : t < SC.nDeg.length := by rw [hinv.hVA.valid.len_nDeg]; exact ht_cap
    have ht_nS : t < SC.nSize.length := by rw [hinv.hVA.valid.len_nSize]; exact ht_cap
    have hqP_idx : I.sc + 4 * I.slot + idx < 2 ^ w := by wr_omega
    have hidx1_W : idx + 1 < 2 ^ w := by have := hOk.hCaps.wN; wr_omega
    -- Read `t := mem[qP + idx]`
    have ht_elem : qBfs[idx]'hidx_q = t := (List.getD_eq_getElem qBfs 0 hidx_q).symm
    sep_step
    rw [ht_elem]
    -- Read `isL := mem[nIsLeafP + t]`
    have hnLP_t : I.L.nIsLeafP + t < 2 ^ w := by have := hinv.hAd.nIsLeafP; wr_omega
    have hisL_elem : SC.nIsLeaf[t]'ht_nL = SC.nIsLeaf.getD t 0 := (List.getD_eq_getElem SC.nIsLeaf 0 ht_nL).symm
    sep_apply (tubr_sbd_split_nodeMeta I.L SC)
    sep_step
    rw [hisL_elem] at hisL; subst hisL
    sep_apply (tubr_sbd_split_nodeMeta I.L SC).symm
    have hD_step := tubrSweepRemDeg_step I.S0 qBfs hidx_lt
    have hS_step := tubrSweepRemSize_step I.S0 qBfs hidx_lt
    sep_step
    · -- Branch 1: `isL == 0` (internal node `t`)
      have ht_int : SC.nIsLeaf.getD t 0 = 0 := hcond_1
      have ht_deg : 2 ≤ SC.activeTree.degree ⟨t, ht_cap, hunv.2.1⟩ :=
        hinv.hVA.valid.deg_ge2_of_isLeaf_zero ⟨t, ht_cap, hunv.2.1⟩ ht_int
      have ht_leaf0 : I.S0.nIsLeaf.getD t 0 = 0 := by have := hunv.2.2.1; wr_omega
      -- Read `d := mem[nDegP + t]` and `sz := mem[nSizeP + t]`
      have hnDP_t : I.L.nDegP + t < 2 ^ w := by have := hinv.hAd.nDegP; wr_omega
      have hnSP_t : I.L.nSizeP + t < 2 ^ w := by have := hinv.hAd.nSizeP; wr_omega
      have hd_elem : SC.nDeg[t]'ht_nD = SC.nDeg.getD t 0 := (List.getD_eq_getElem SC.nDeg 0 ht_nD).symm
      have hsz_elem : SC.nSize[t]'ht_nS = SC.nSize.getD t 0 := (List.getD_eq_getElem SC.nSize 0 ht_nS).symm
      sep_apply (tubr_sbd_split_nodeMeta I.L SC)
      sep_step
      rw [hd_elem] at hd; subst hd
      sep_step
      rw [hsz_elem] at hsz; subst hsz
      sep_apply (tubr_sbd_split_nodeMeta I.L SC).symm
      wr_set dV := SC.nDeg.getD t 0
      wr_set szV := SC.nSize.getD t 0
      have ⟨hd_card, hsum_d, hnV_le_sum⟩ := torso_d_and_sumInc hinv.hVA ht_deg
      dsimp only at hd_card hsum_d hnV_le_sum
      have hsz_ge_d : dV ≤ szV := by wr_omega
      have hD_t : dV ≤ tubrSweepRemDeg I.S0 qBfs idx n := by
        have h1 : I.S0.nIsLeaf.getD (qBfs.getD idx 0) 0 = 0 := ht_leaf0
        have h2 : I.S0.nDeg.getD (qBfs.getD idx 0) 0 = dV := hunv.2.2.2.1.symm
        simp only [h1, ↓reduceIte, h2] at hD_step; wr_omega
      have hS_step_sz : tubrSweepRemSize I.S0 qBfs idx n = tubrSweepRemSize I.S0 qBfs (idx + 1) n + szV := by
        have hsaF : SBDState.saF I.S0 (qBfs.getD idx 0) = szV := by
          have h1 : I.S0.nIsLeaf.getD (qBfs.getD idx 0) 0 = 0 := ht_leaf0
          have h2 : I.S0.nSize.getD (qBfs.getD idx 0) 0 = szV := hunv.2.2.2.2.1.symm
          unfold SBDState.saF; simp only [h1, ↓reduceIte, h2]
        rw [hsaF] at hS_step; exact hS_step
      have hS_t : szV ≤ tubrSweepRemSize I.S0 qBfs idx n := by wr_omega
      have hd_le_3m : dV ≤ 3 * I.G.edges.card :=
        hD_t.trans ((tubrSweepRemDeg_mono_left I.S0 qBfs 0 idx n (Nat.zero_le idx)).trans hD0_le)
      have hsz_le_3m : szV ≤ 3 * (max I.r I.k + 1) * I.G.edges.card :=
        hS_t.trans ((tubrSweepRemSize_mono_left I.S0 qBfs 0 idx n (Nat.zero_le idx)).trans hS0_le)
      have hsz4_w : 4 * szV + 10 < 2 ^ w := by
        have := hOk.hwSz
        have : 4 * (3 * (max I.r I.k + 1) * I.G.edges.card) = 12 * (max I.r I.k + 1) * I.G.edges.card := by ring
        wr_omega
      sep_step -- sumI := sz - d
      -- Open `l2aP` and `edgeIdsP` blocks for `scanTorsoP`
      refine se_open_block_at 4 rfl fun l2a0 hl2a0 => ?_
      dsimp only [List.set]
      refine se_open_block_at 5 rfl fun ei0 hei0 => ?_
      dsimp only [List.set]
      have hscan_he_len : (SC.nodeHalfEdges t).length = dV :=
        (hinv.hVA.valid.node_dll t ht_cap hunv.2.1).2.1
      have hscan_l2aL : (SC.torsoHGraph t).verts.card ≤ l2a0.length := by
        rw [hl2a0]; exact hnV_le_sum.trans ((by wr_omega : _ ≤ szV).trans (hsz_le_3m.trans hOk.hl2a_sl))
      have hscan_eiL : (SC.nodeHalfEdges t).length ≤ ei0.length := by
        rw [hei0, hscan_he_len]
        have : dV ≤ 3 * (max I.r I.k + 1) * I.G.edges.card := by
          calc dV ≤ 3 * I.G.edges.card := hd_le_3m
            _ ≤ 3 * (max I.r I.k + 1) * I.G.edges.card := Nat.mul_le_mul_right _ (by wr_omega)
        exact this.trans hOk.hl2a_sl
      have hl2aP_W : I.sc + 5 * I.slot + l2a0.length < 2 ^ w := by rw [hl2a0]; wr_omega
      have heiP_W : I.sc + 6 * I.slot + ei0.length < 2 ^ w := by rw [hei0]; wr_omega
      have hscan_dW : (SC.nodeHalfEdges t).length + 1 < 2 ^ w := by
        rw [hscan_he_len]; wr_omega
      have hscan_vW : (SC.torsoHGraph t).verts.card + 1 < 2 ^ w := by
        have : (SC.torsoHGraph t).verts.card ≤ szV := hnV_le_sum.trans (by wr_omega); wr_omega
      let scanIn : TubrScanIn := ⟨I.G, I.L, SC, t, l2a0, ei0⟩
      have hscan_VA : scanIn.S.ValidAdh scanIn.G := hinv.hVA
      have hscan_act : scanIn.S.nActive.getD scanIn.t 0 = 1 := hunv.2.1
      have hscan_Ad : scanIn.L.AddrsOk scanIn.S w := hinv.hAd
      have hscan_vm0 : scanIn.S.hg.vMark = List.replicate scanIn.S.hg.capV 0 := hinv.hVA.valid.hg_valid.vMark_zero
      have hscan_remInc : torsoRemInc SC t 0 = szV - dV := by
        rw [torsoRemInc_zero_eq hinv.hVA ht_deg]; dsimp only; wr_omega
      sep_step from scanIn
      wr_set l2a1 := l2a'; wr_set vm1 := vm'; wr_set ei1 := edgeIds'
      have hnV_eq : nV = (SC.torsoHGraph t).verts.card := by assumption
      have hl2a1_len : l2a1.length = I.slot := (by assumption : l2a1.length = l2a0.length).trans hl2a0
      have hei1_len : ei1.length = I.slot := (by assumption : ei1.length = ei0.length).trans hei0
      have hvm_len : vm1.length = SC.hg.capV := by assumption
      have hei1_nd : (ei1.take dV).Nodup := by rwa [← hscan_he_len]
      have hei1_set : (ei1.take dV).toFinset = (SC.torsoHGraph t).edges := by rwa [← hscan_he_len]
      have hcomp : VertCompaction (SC.torsoHGraph t) nV l2a1 vm1 := by rwa [hnV_eq]
      have hnV_le_sumI : nV ≤ szV - dV := by rw [hnV_eq]; wr_omega
      sep_step
      · -- Sub-branch 1a: `6 * chipH k < nV` — refine & replace!
        have hVbig : 6 * chipH I.k < nV := hcond_2
        have hd3 : 3 ≤ dV :=
          deg_ge3_of_verts_gt_six_chipH hOk.hk hinv.hVA hOk.hrk hOk.hr3
            (fun x y hxy hx hy => (hinv.hseps x y hxy hx hy).1) ht_deg (by rw [hcomp.card_verts]; exact hVbig)
        have hnV1 : 1 ≤ nV := by have := (chipH_bounds hOk.hk).1; wr_omega
        sep_step -- stDescP := hPtr
        -- Recover `P_old` for `t` from `I.S0` using `SC.torsoHGraph t = I.S0.torsoHGraph t`!
        have hP_old_t : P_old I.k I.i (hinv.hVA.valid.toSBD.torso ⟨t, ht_cap, hunv.2.1⟩) := by
          have ht0_cap : t < I.S0.capN := lt_of_lt_of_le hunv.1 hVA0.valid.nodeNext_le
          have hmem0 : t ∈ qBfs.take n := by
            rw [List.mem_iff_getElem]
            exact ⟨idx, by rw [List.length_take, Nat.min_eq_left (by wr_omega)]; exact hidx_lt,
              by rw [List.getElem_take]; exact ht_elem⟩
          have ht0_act : I.S0.nActive.getD t 0 = 1 := ((hTop0.mem_iff _).mp hmem0).2
          have ht0_deg : 2 ≤ I.S0.activeTree.degree ⟨t, ht0_cap, ht0_act⟩ :=
            hVA0.valid.deg_ge2_of_isLeaf_zero _ ht_leaf0
          have hth_eq : SC.torsoHGraph t = I.S0.torsoHGraph t := hunv.2.2.2.2.2 ht_int
          have hIso0 := SBDState.torsoHGraph_iso_toSBD_torso hVA0 ht0_deg
          have hIsoC := SBDState.torsoHGraph_iso_toSBD_torso hinv.hVA ht_deg
          have hP0 : P_old I.k I.i (I.S0.torsoHGraph t) :=
            (hP_old_iso_iff I.k I.i hIso0).mpr (htorsos0 ⟨t, ht0_cap, ht0_act⟩ ht0_deg)
          exact (hP_old_iso_iff I.k I.i hIsoC).mp (hth_eq.symm ▸ hP0)
        -- Tank headroom & word bounds for `refineOneP`
        have htank_rem : 150 * (dV + (szV - dV)) + 250 * I.k * dV ≤ I.tankRem - (hPtrC - I.hPtr) := by
          have h1 := hinv.h_hPtr; have h2 := hOk.hCaps.tank; have h3 := hinv.h_hPtr_ge
          have h250_D := Nat.mul_le_mul_left (250 * I.k) hD0_le
          have h250_t := Nat.mul_le_mul_left (250 * I.k) hD_t
          have h250' : 250 * I.k * (3 * I.G.edges.card) = 750 * I.k * I.G.edges.card := by ring
          have h150s' : 150 * (3 * (max I.r I.k + 1) * I.G.edges.card) = 450 * (max I.r I.k + 1) * I.G.edges.card := by ring
          wr_omega
        have hwTankC : hPtrC + (I.tankRem - (hPtrC - I.hPtr)) + 100 < 2 ^ w := by
          have := hOk.hCaps.wTank; have := hinv.h_hPtr_ge; wr_omega
        -- Call `refineOneP`
        let refIn : TubrRefineIn :=
          ⟨I.G, I.L, SC, t, dV, szV - dV, nV, I.k, I.i, I.r, hPtrC, I.tankRem - (hPtrC - I.hPtr),
           l2a1, ei1, vm1, I.sc, I.slot⟩
        have hRefOk : refIn.Ok w P_old extraPre :=
          ⟨hOk.hk, hOk.hi1, hOk.hik, hOk.hnorm, hOk.hmult, hOk.hrk, hOk.hr3,
           hinv.hVA, hinv.hAd, hinv.hseps, ht_cap, hunv.2.1, ht_int, ht_deg,
           rfl, rfl, hd3, hsz_ge_d, hnV_le_sumI, hd_le_3m, hsz_le_3m, hVbig,
           hP_old_t, hinv.hVA.valid.hg_valid.vMark_zero, hvm_len, hcomp, hei1_nd, hei1_set,
           hl2a1_len, hei1_len, htank_rem, hwTankC, hScW, hOk.hwSz, hOk.hw28, hOk.hextra⟩
        sep_step from refIn
        dsimp only [refIn]
        wr_set hPtr1 := hPtr
        have hstL_desc : stL.descP = hPtrC := by assumption
        have hhPtr1_ge : hPtrC ≤ hPtr1 := by assumption
        have hhPtr1_le : hPtr1 ≤ hPtrC + 150 * (dV + (szV - dV)) + 250 * I.k * dV := by assumption
        have hSt1_Ad : stL.AddrsOk St' w := by assumption
        have hSt1_capVG : St'.capVG = nV := by assumption
        have hSt1_nN : St'.nodeNext ≤ 2 * dV + 1 := by assumption
        have hSt1_teN : St'.teNext ≤ 2 * dV + 1 := by assumption
        have hSt1_aN : St'.adhNext ≤ 1 + 2 * (szV - dV) + dV * I.k := by assumption
        have hSt1_vN : St'.vNext ≤ nV + 2 * (szV - dV) + 2 * (dV * I.k) := by assumption
        obtain ⟨hVA_c, hsepsSt, htorsosSt⟩ : ∃ hVA_c : St'.ValidAdh (compactHGraph (SC.torsoHGraph t) (fun av => vm1.getD av 0 - 1)),
            (∀ x y : St'.ActiveNode, St'.activeTree.Adj x y →
              2 ≤ St'.activeTree.degree x → 2 ≤ St'.activeTree.degree y →
              (hVA_c.valid.toSBD.adh x y).card < I.k ∧
                (compactHGraph (SC.torsoHGraph t) (fun av => vm1.getD av 0 - 1)).IsDoublyTriWellLinked
                  (hVA_c.valid.toSBD.edgeSide x y)) ∧
            (∀ z : St'.ActiveNode, 2 ≤ St'.activeTree.degree z → P_new I.k I.i (hVA_c.valid.toSBD.torso z)) := by assumption
        -- Call `liftVertsP(stDescP, l2aP, nV)`
        have hSt1_vNW : St'.vNext + 1 < 2 ^ w := by
          have h9 : 9 * (max I.r I.k + 1) * I.G.edges.card =
              3 * (3 * (max I.r I.k + 1) * I.G.edges.card) := by ring
          have h6 : 2 * (dV * I.k) ≤ 6 * I.k * I.G.edges.card :=
            (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right I.k hd_le_3m)).trans_eq (by ring)
          have := hOk.hCaps.capV; have := hOk.hCaps.wV; wr_omega
        have hSt1_aNW : St'.adhNext + 1 < 2 ^ w := by
          have hdk : dV * I.k ≤ 3 * (max I.r I.k + 1) * I.G.edges.card :=
            (Nat.mul_le_mul hd_le_3m (by wr_omega : I.k ≤ max I.r I.k + 1)).trans_eq (by ring)
          have h12 : 12 * (max I.r I.k + 1) * I.G.edges.card =
              4 * (3 * (max I.r I.k + 1) * I.G.edges.card) := by ring
          have := hOk.hwSz; wr_omega
        let liftIn : TubrLiftIn := ⟨stL, St', l2a1, nV⟩
        have hLift_sv : St'.StructValid := hVA_c.valid.toStructValid
        have hLift_l2a : nV ≤ l2a1.length := hcomp.len_l2a
        have hLift_l2aP : I.sc + 5 * I.slot + l2a1.length < 2 ^ w := by rw [hl2a1_len]; wr_omega
        sep_step from liftIn
        dsimp only [liftIn]
        -- Call `swapGMarkP(stDescP, sc)`
        have hstD_w : stL.descP + 23 < 2 ^ w := hSt1_Ad.descP
        have hgm_SC : I.sc + SC.hg.capV < 2 ^ w := by rw [hinv.hCapsEq.2.2.2.2.1]; have := hOk.hcapV_sl; wr_omega
        sep_apply (congrArg (fun c => Assn.list I.sc (List.replicate c 0)) hinv.hCapsEq.2.2.2.2.1.symm)
        sep_step from (stL, St', l2a1, nV, SC.hg.capV)
        -- Open `nodeMapP` and `qBufP` blocks for `replaceNodeP`
        refine se_open_block_at 1 rfl fun nm0 hnm0 => ?_
        dsimp only [List.set]
        refine se_open_block_at 2 rfl fun qb0 hqb0 => ?_
        dsimp only [List.set]
        wr_set StL := liftedSBDStateSafe St' l2a1 nV SC.hg.capV
        wr_set stL' : SBDLayout := { stL with gMarkP := I.sc }
        have hH_lt_vN : ∀ av ∈ (SC.torsoHGraph t).verts, av < SC.vNext := fun av hav => by
          obtain ⟨e, he, hve⟩ := HGraph.mem_verts.mp hav
          rw [SC.torsoHGraph_inc_of_mem he] at hve
          obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
          exact (hinv.hVA.valid.arena_verts_lt _ (hinv.hVA.valid.arena_edge_of_half ⟨t, ht_cap, hunv.2.1⟩ ht_deg h hh).1 av hve).1
        have hH_lt : ∀ av ∈ (SC.torsoHGraph t).verts, av < SC.hg.capV := fun av hav =>
          lt_of_lt_of_le (hH_lt_vN av hav) hinv.hVA.valid.vNext_le
        obtain ⟨hVAl, hl_props⟩ := liftedSBDStateSafe_validAdh hnV1 hcomp hVA_c hSt1_capVG hH_lt
        have hvGlob_lt : ∀ j < StL.vNext, StL.vGlob.getD j 0 < SC.vNext :=
          liftedSBDStateSafe_vGlob_lt hnV1 hcomp hH_lt_vN hVA_c.valid.vNext_le
        have hStL_Ad : stL'.AddrsOk StL w := hSt1_Ad.swap_gMark_safe hgm_SC
        have hStL_nN : StL.nodeNext = St'.nodeNext := rfl
        have hStL_teN : StL.teNext = St'.teNext := rfl
        have hStL_vN_le : StL.vNext ≤ 3 * szV + 2 * I.k * dV := by
          change St'.vNext ≤ 3 * szV + 2 * I.k * dV
          have : 2 * (dV * I.k) = 2 * I.k * dV := by ring
          wr_omega
        have hnI_le2 : countIntNodes StL StL.nodeNext ≤ 2 * dV + 1 :=
          (countIntNodes_le _ _).trans (hStL_nN ▸ hSt1_nN)
        have hnI_le : countIntNodes StL StL.nodeNext ≤ 3 * dV := by wr_omega
        have hnE_le : countIntEdges StL StL.teNext ≤ 3 * dV :=
          (countIntEdges_le _ _).trans (by rw [hStL_teN]; wr_omega)
        have hnL_le : countLeaves StL StL.nodeNext ≤ 3 * dV :=
          (countLeaves_le _ _).trans (by rw [hStL_nN]; wr_omega)
        have hsA_le : sumIntEdgeAdh StL StL.teNext ≤ 3 * I.k * dV :=
          sweep_sumIntEdgeAdh_le hVAl (by rw [hStL_teN]; wr_omega) fun u v hadj hu hv => by
            rw [((hl_props hVAl).2.1 u v hadj).2.1]; exact (hsepsSt u v hadj hu hv).1
        have hsDst_le : sumLeafDstInc StL StL.nodeNext ≤ szV :=
          (sumLeafDstInc_le_sum_inc hinv.hVA.valid ht_cap hunv.2.1 ht_deg hVAl).trans (by wr_omega)
        let repIn : ReplaceNodeIn := ⟨I.L, stL', I.G, SC, StL, t, nm0, qb0⟩
        have hRep_VA : repIn.S.ValidAdh repIn.G := hinv.hVA
        have hRep_Ad : repIn.L.AddrsOk repIn.S w := hinv.hAd
        obtain ⟨hRep_nmL0, hRep_qbL0, hRep_vCap, hRep_nCap, hRep_teCap, hRep_aCap,
          hRep_eCap, hRep_iCap, hRep_numW, hRep_totW, hRep_degW,
          hRep_2teW, hRep_sAW, hRep_sDW⟩ :=
          sweep_rep_bounds hOk hinv hD0_le hS0_le hD_t hS_t hd_le_3m hsz4_w
            (hStL_nN ▸ hSt1_nN) (hStL_teN ▸ hSt1_teN) hStL_vN_le
            hnI_le2 hnI_le hnE_le hnL_le hsA_le hsDst_le
        have hRep_nmL : StL.nodeNext ≤ nm0.length := by rw [hnm0]; exact hRep_nmL0
        have hRep_qbL : countIntNodes StL StL.nodeNext ≤ qb0.length := by rw [hqb0]; exact hRep_qbL0
        have hnmP' : I.sc + 7 * I.slot + nm0.length < 2 ^ w := by rw [hnm0]; wr_omega
        have hqbP' : I.sc + 8 * I.slot + qb0.length < 2 ^ w := by rw [hqb0]; wr_omega
        have hRep_totW' : SC.hg.totalInc + 2 * sumIntEdgeAdh StL StL.teNext + sumLeafDstInc StL StL.nodeNext < 2 ^ w := by wr_omega
        have hRep_2teS : 2 * (SC.teNext + countIntEdges StL StL.teNext) < 2 ^ w := by
          have := hinv.hCapsEq.2.1; have := hOk.hCaps.wTE; wr_omega
        have ht_ex : ∃ (ht_cap : t < SC.capN) (ht_act : SC.nActive.getD t 0 = 1),
            2 ≤ SC.activeTree.degree ⟨t, ht_cap, ht_act⟩ := ⟨ht_cap, hunv.2.1, ht_deg⟩
        sep_step from repIn
        dsimp only [repIn]
        wr_set nm1 := nodeMap'; wr_set qb1 := qBuf'
        have hnm1_len : nm1.length = I.slot := (by assumption : nm1.length = nm0.length).trans hnm0
        have hqb1_len : qb1.length = I.slot := (by assumption : qb1.length = qb0.length).trans hqb0
        have hR : IsReplacedState SC StL S' t nm1 := by assumption
        have hVA' : S'.ValidAdh I.G := by assumption
        have hS'_eN : S'.hg.edgeNext = SC.hg.edgeNext + 2 * countIntEdges StL StL.teNext + countLeaves StL StL.nodeNext := by assumption
        have hS'_iN : S'.hg.incNext = SC.hg.incNext + 2 * sumIntEdgeAdh StL StL.teNext + sumLeafDstInc StL StL.nodeNext := by assumption
        have hS'_num : S'.hg.numEdges = SC.hg.numEdges + 2 * countIntEdges StL StL.teNext := by assumption
        have hS'_tot : S'.hg.totalInc ≤ SC.hg.totalInc + 2 * sumIntEdgeAdh StL StL.teNext + sumLeafDstInc StL StL.nodeNext := by assumption
        have hS'_vDeg : ∀ lv < SC.hg.capV, S'.hg.vDeg.getD lv 0 ≤ SC.hg.vDeg.getD lv 0 + 2 * countIntEdges StL StL.teNext + countLeaves StL StL.nodeNext := by assumption
        have hAd' : I.L.AddrsOk S' w := by assumption
        -- Extract `gMarkBuf` back and discard the rest of `StL` into `Assn.gc`
        sep_apply (sbdAssn_extract_gMark stL' StL)
        have hgm_eq : StL.gMark = List.replicate I.S0.hg.capV 0 := by
          dsimp only [StL, liftedSBDStateSafe, liftedSBDState]; rw [hinv.hCapsEq.2.2.2.2.1]
        sep_apply (congrArg (Assn.list I.sc) hgm_eq)
        -- Bound `replaceNodeWork SC StL`
        have hStL_adh_le : hVAl.valid.toSBD.adhSize ≤ max I.r I.k := by
          have h_tor_rk := (torso_rank_le_max hinv.hVA hOk.hrk
            (fun x y hxy hx hy => (hinv.hseps x y hxy hx hy).1) ht_deg).1
          have h_hg_rk : (SC.torsoHGraph t).rank ≤ max I.r I.k := by
            rw [(SBDState.torsoHGraph_iso_toSBD_torso hinv.hVA ht_deg).rank_eq] at h_tor_rk; exact h_tor_rk
          have h_int : ∀ x y : StL.ActiveNode, StL.activeTree.Adj x y →
              2 ≤ StL.activeTree.degree x → 2 ≤ StL.activeTree.degree y → (hVAl.valid.toSBD.adh x y).card < I.k :=
            fun u v hadj hu hv => by rw [((hl_props hVAl).2.1 u v hadj).2.1]; exact (hsepsSt u v hadj hu hv).1
          exact (adhSize_le_of_internal_lt hVAl.valid.toSBD h_hg_rk h_int).trans
            (max_le (by wr_omega) (le_refl _))
        have hRepW_le : replaceNodeWork SC StL ≤
            50 * (nV + 2 * (szV - dV) + 2 * (dV * I.k)) + 600 * (2 * dV + 1) * max I.r I.k + 500 * szV + 4200 * dV + 3000 := by
          have h1 := tubrReplaceNode_cost_bound hinv.hVA ht_cap hunv.2.1 ht_deg hVAl hStL_adh_le
            (by rw [hd_card]; exact hSt1_nN) (by rw [hd_card]; exact hSt1_teN) hSt1_vN
          have hsz_tor : (SC.torsoHGraph t).size = szV := by unfold HGraph.size; rw [hd_card]; wr_omega
          rw [hd_card, hsz_tor] at h1; exact h1
        have hInv' := sweep_step_refine (fun φ h => (hP_old_iso_iff I.k I.i φ).mp h) (fun φ h => hP_new_iso I.k I.i φ h) hOk hinv hidx_lt rfl ht_deg hcomp hnV1
          hVA_c hSt1_capVG hsepsSt htorsosSt hSt1_nN hSt1_teN hStL_vN_le hd3
          hR hVA' hAd' hS'_eN hS'_iN hS'_num hS'_tot hS'_vDeg hhPtr1_ge
          (by change hPtr1 ≤ hPtrC + 150 * szV + 250 * I.k * dV; wr_omega)
        have hstep_cost := hStepCost hOk.hk hOk.hi1 hOk.hik hd3 hnV_le_sumI (by wr_omega)
          hSt1_vN hSt1_aN hRepW_le
        have hmul_sz : unitCost I.i I.k I.r * tubrSweepRemSize I.S0 qBfs idx n =
            unitCost I.i I.k I.r * tubrSweepRemSize I.S0 qBfs (idx + 1) n + unitCost I.i I.k I.r * szV := by
          rw [hS_step_sz, Nat.mul_add]
        have htank_eq : I.tankRem - (hPtrC - I.hPtr) - (hPtr1 - hPtrC) = I.tankRem - (hPtr1 - I.hPtr) := by
          have := hinv.h_hPtr_ge; wr_omega
        sep_apply (Assn.list_le_block hl2a1_len)
        sep_apply (Assn.list_le_block hnm1_len)
        sep_apply (Assn.list_le_block hqb1_len)
        sep_apply (congrArg (Assn.tank hPtr1) htank_eq)
        clear hR hVA' hAd' hS'_eN hS'_iN hS'_num hS'_tot hS'_vDeg hVAl hl_props hvGlob_lt
          hStL_Ad hVA_c hsepsSt htorsosSt hP_old_t hcomp hRefOk hSt1_Ad hgm_eq hStL_adh_le
          hRep_VA hRep_Ad hRep_nmL0 hRep_qbL0 hRep_vCap hRep_nCap hRep_teCap hRep_aCap
          hRep_eCap hRep_iCap hRep_numW hRep_totW hRep_degW hRep_2teW hRep_sAW hRep_sDW
          hRep_nmL hRep_qbL hnmP' hqbP' ht_ex hH_lt_vN hH_lt
          hnI_le2 hnI_le hnE_le hnL_le hsA_le hsDst_le hStL_nN hStL_teN hStL_vN_le
        sep_step -- idx := idx + 1
        dsimp only [scanIn, refIn, liftIn, repIn]
        rw [hscan_he_len, hscan_remInc]
        wr_omega
      · -- Sub-branch 1b: `nV ≤ 6 * chipH k` — reset `vMark` and skip!
        have hnV_le_6 : nV ≤ 6 * chipH I.k := by wr_omega
        have hrst_vm0 : SC.hg.vMark = List.replicate SC.hg.capV 0 := hinv.hVA.valid.hg_valid.vMark_zero
        have hrst_l2aP : I.sc + 5 * I.slot + l2a1.length < 2 ^ w := by rw [hl2a1_len]; wr_omega
        have hrst_nVW : nV + 1 < 2 ^ w := by wr_omega
        sep_step from (I.G, I.L, SC, t, nV, l2a1, vm1)
        have hInv' := sweep_step_skip (fun H hH => hP_small I.k I.i H hH) hinv hidx_lt
          (Or.inr (by rw [hcomp.card_verts]; exact hnV_le_6))
        have hmul_sz : unitCost I.i I.k I.r * tubrSweepRemSize I.S0 qBfs idx n =
            unitCost I.i I.k I.r * tubrSweepRemSize I.S0 qBfs (idx + 1) n + unitCost I.i I.k I.r * szV := by
          rw [hS_step_sz, Nat.mul_add]
        have h500 : 500 * szV ≤ unitCost I.i I.k I.r * szV := Nat.mul_le_mul_right szV (hUnit_ge I.i I.k I.r)
        have hsz1 : 1 ≤ szV := by
          have h1 := ht_deg; have h2 := hinv.hVA.valid.nDeg_eq_degree ⟨t, ht_cap, hunv.2.1⟩
          dsimp only at h2; wr_omega
        have hnV_sz : nV ≤ szV := by wr_omega
        sep_apply (Assn.list_le_block hl2a1_len)
        sep_apply (Assn.list_le_block hei1_len)
        sep_step -- idx := idx + 1
        dsimp only [scanIn]
        rw [hscan_he_len, hscan_remInc]
        wr_omega
    · -- Branch 2: `isL ≠ 0` (leaf node) — skip!
      have ht_leaf : SC.nIsLeaf.getD t 0 ≠ 0 := hcond_1
      have hS_le : tubrSweepRemSize I.S0 qBfs (idx + 1) n ≤ tubrSweepRemSize I.S0 qBfs idx n := by wr_omega
      have hmul_le : unitCost I.i I.k I.r * tubrSweepRemSize I.S0 qBfs (idx + 1) n ≤
          unitCost I.i I.k I.r * tubrSweepRemSize I.S0 qBfs idx n := Nat.mul_le_mul_left _ hS_le
      have hInv' := sweep_step_skip (fun H hH => hP_small I.k I.i H hH) hinv hidx_lt (Or.inl ht_leaf)
      sep_step -- idx := idx + 1
  · -- Post-loop: `idx = n`, return `hPtrC`!
    have hidx_eq : idx = n := by have := hinv.hidx; wr_omega
    subst hidx_eq
    obtain ⟨hPost, hPool⟩ := sweep_exit hOk hinv
    have hAd' := hinv.hAd
    sep_apply (tubr_list_block_merge hqBfs_len hOk.hcapN_sl)
    sep_apply hScrSplit.symm
    sep_run
  · -- Initial loop credit
    have hmul0 : unitCost I.i I.k I.r * tubrSweepRemSize I.S0 qBfs 0 n ≤
        unitCost I.i I.k I.r * (3 * (max I.r I.k + 1) * I.G.edges.card) :=
      Nat.mul_le_mul_left _ hS0_le
    wr_omega

end MinorDecomp

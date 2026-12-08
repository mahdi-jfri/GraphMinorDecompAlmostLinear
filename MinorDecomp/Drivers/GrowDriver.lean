module

public import MinorDecomp.Drivers.GrowCallValid
public import MinorDecomp.Drivers.GrowOutputLoop
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Verified recursive Grow procedure (Lemma 5.2)

We verify the linked recursive procedure `grow` (`GrowProcedure.lean`) by strong induction
on the logarithmic potential rank `growCreditRank (u * (3 * R + b))` via `meets_of_below`.
Every recursive call consumes at most `growSpaceCoeff * (u + J.m) * (rank + 1)` heap words,
runs in at most `growTimeCoeff * (u + J.m) * (rank + 1)` steps, and appends a valid
`GrowSubtree` of saved nodes to the shared output list.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram
open scoped BigOperators

/-! ## Shared state assertion for recursive Grow -/

/-- Pure bounds maintained on the shared Grow heap `[basePtr, endPtr)` and saved-node prefix. -/
def growStateInv (basePtr endPtr : ℕ) (xs : List GrowSavedNode) (h avail : ℕ) : Prop :=
  basePtr ≤ h ∧
  h + avail ≤ endPtr ∧
  (growSavedCounts xs).nodes + (growSavedCounts xs).bags + (growSavedCounts xs).drawings ≤
    h - basePtr ∧
  ∀ x ∈ xs, x.address + 5 + (encList x.bag).length ≤ h ∧
    x.drawingAddress + (splitDrawingWords x.drawing).length ≤ h

/-- Memory owned by the shared Grow state and free heap tail. -/
def growStateAssn (statePtr basePtr endPtr : ℕ) (xs : List GrowSavedNode) (h avail : ℕ) : Assn :=
  ⌜growStateInv basePtr endPtr xs h avail⌝ *
  (statePtr ↦ h) *
  growOutputCounters statePtr (growSavedLast (statePtr + 5) xs) (growSavedCounts xs) *
  growSavedPrefix (statePtr + 5) xs *
  (growSavedLast (statePtr + 5) xs ↦ 0) *
  Assn.free h avail

/-- Input tuple of one recursive `grow` call. -/
structure GrowRecInput where
  graph : Graph
  labels : List ℕ
  b : ℕ
  u : ℕ
  parent : ℕ
  prefixNodes : List GrowSavedNode
  heapStart : ℕ
  avail : ℕ

/-- Heap words budgeted for one recursive `grow` call. -/
def growRecSpaceNeed (R splitSpaceCoeff : ℕ) (J : Graph) (b u : ℕ) : ℕ :=
  growSpaceCoeff R splitSpaceCoeff * (u + J.m) * (growCreditRank (u * (3 * R + b)) + 1)

/-- Time credits budgeted for one recursive `grow` call. -/
def growRecTimeNeed (R splitTimeCoeff : ℕ) (J : Graph) (b u : ℕ) : ℕ :=
  growTimeCoeff R splitTimeCoeff * (u + J.m) * (growCreditRank (u * (3 * R + b)) + 1)

/-- Full recursive specification for the `grow` entry of `growProcedureModules`. -/
def growRecSpec (w : ℕ) (H G : Graph) (R β L : List ℕ → ℕ)
    (splitSpaceCoeff splitTimeCoeff aPtr cfgPtr statePtr basePtr endPtr : ℕ) :
    Spec GrowRecInput where
  pre := fun x args => ⨆ (j : ℕ) (context : ℕ),
    let r := R H.encode
    let spaceNeed := growRecSpaceNeed r splitSpaceCoeff x.graph x.b x.u
    let timeNeed := growRecTimeNeed r splitTimeCoeff x.graph x.b x.u
    let len := 2 + (x.graph.m + x.graph.m)
    let d := j + len
    let xp := d + (x.b + x.u)
    let zp := xp + x.b
    ⌜args = [j, len, d, xp, x.b, zp, x.u, context, zp + (x.b + x.u)] ∧
      GrowCallValid H G r x.graph x.labels x.b x.u ∧
      j + growChildInputWords x.b x.u x.graph.m < 2 ^ w ∧
      context + 2 < 2 ^ w ∧ x.parent < 2 ^ w ∧
      spaceNeed ≤ x.avail⌝ *
    Assn.list aPtr H.encode *
    Assn.list cfgPtr [aPtr, H.encode.length, r] *
    Assn.list context [cfgPtr, statePtr, x.parent] *
    preparedGrowChildMemory x.graph x.labels j x.b x.u *
    growStateAssn statePtr basePtr endPtr x.prefixNodes x.heapStart x.avail *
    $ (timeNeed : ℤ)
  post := fun x args ret => ⨆ (j : ℕ) (context : ℕ) (sub : List GrowSavedNode)
      (hEnd : ℕ) (availEnd : ℕ) (Dead : Assn),
    let r := R H.encode
    let spaceNeed := growRecSpaceNeed r splitSpaceCoeff x.graph x.b x.u
    let len := 2 + (x.graph.m + x.graph.m)
    let d := j + len
    let xp := d + (x.b + x.u)
    let zp := xp + x.b
    ⌜args = [j, len, d, xp, x.b, zp, x.u, context, zp + (x.b + x.u)] ∧ ret = context ∧
      x.heapStart ≤ hEnd ∧ x.avail - spaceNeed ≤ availEnd ∧
      GrowSubtree H G r (β H.encode) (L H.encode) x.prefixNodes.length x.parent
        (growCallU x.labels x.b) (growCallX x.labels x.b) sub ∧
      Dead.NoDebt ∧
      Dead * growSavedBlocks sub ≤ Assn.block x.heapStart (hEnd - x.heapStart)⌝ *
    Assn.list aPtr H.encode *
    Assn.list cfgPtr [aPtr, H.encode.length, r] *
    Assn.list context [cfgPtr, statePtr, x.parent] *
    preparedGrowChildMemory x.graph x.labels j x.b x.u *
    growStateAssn statePtr basePtr endPtr (x.prefixNodes ++ sub) hEnd availEnd *
    growDead Dead

/-! ## Helper lemmas -/

private theorem concatChildren_update_self (subs : ℕ → List GrowSavedNode)
    (c : ℕ) (sub : List GrowSavedNode) :
    concatChildren (fun i => if i = c then sub else subs i) (c + 1) =
      concatChildren subs c ++ sub := by
  rw [concatChildren_succ]
  simp only [↓reduceIte]
  congr 1
  unfold concatChildren
  refine congrArg List.flatten (List.map_congr_left fun i hi => ?_)
  have hlt : i < c := List.mem_range.mp hi
  simp [Nat.ne_of_lt hlt]

private theorem childOffset_update_lt (subs : ℕ → List GrowSavedNode)
    (c : ℕ) (sub : List GrowSavedNode) {i : ℕ} (hi : i ≤ c) :
    childOffset (fun k => if k = c then sub else subs k) i = childOffset subs i := by
  unfold childOffset
  refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
  have hlt : k < i := List.mem_range.mp hk
  simp [Nat.ne_of_lt (lt_of_lt_of_le hlt hi)]

private theorem sum_range_succ_le_total (f : ℕ → ℕ) {count c : ℕ} (hc : c < count) :
    ((List.range c).map f).sum + f c ≤ ((List.range count).map f).sum := by
  have h1 : ((List.range (c + 1)).map f).sum = ((List.range c).map f).sum + f c := by
    rw [List.range_succ, List.map_append, List.sum_append]; simp
  rw [← h1]
  have hsplit : List.range count = List.range (c + 1) ++ (List.range count).drop (c + 1) := by
    have htake : (List.range count).take (c + 1) = List.range (c + 1) := by
      rw [List.take_range, Nat.min_eq_left hc]
    rw [← htake, List.take_append_drop]
  conv_rhs => rw [hsplit, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

private theorem list_three_eq (a x y z : ℕ) :
    Assn.list a [x, y, z] = (a ↦ x) * (a + 1 ↦ y) * (a + 2 ↦ z) := by
  simp [Assn.list_cons, mul_assoc]

private theorem noDebt_adj (o e n : ℕ) (adj : ℕ → List ℕ) : (Assn.adj o e n adj).NoDebt := by
  unfold Assn.adj
  exact (Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)

private theorem growBucketArrays_noDebt (h : ℕ) (J : Graph) (count : ℕ)
    (L : List ℕ) (N : ℕ → List ℕ) :
    (growBucketArrays h J count L N).NoDebt := by
  unfold growBucketArrays
  refine ((noDebt_adj _ _ _ _).mul (noDebt_adj _ _ _ _)).mul (noDebt_adj _ _ _ _)

private theorem growStateInv_snoc {basePtr endPtr h avail out len n hNext availNext : ℕ}
    {xs : List GrowSavedNode} {y : GrowSavedNode}
    (hinv : growStateInv basePtr endPtr xs h avail)
    (hy_addr : y.address = out)
    (hy_draw : y.drawingAddress = out + 5 + 1 + n)
    (hy_bag : (encList y.bag).length ≤ 1 + n)
    (hy_words : (splitDrawingWords y.drawing).length ≤ len)
    (hout_ge : h ≤ out)
    (hnext_ge : out + 5 + (1 + n) + len ≤ hNext)
    (hfit : hNext + availNext ≤ endPtr) :
    growStateInv basePtr endPtr (xs ++ [y]) hNext availNext := by
  obtain ⟨hbh, _, hcnt, hrec⟩ := hinv
  refine ⟨by wr_omega, hfit, ?_, ?_⟩
  · rw [growSavedCounts_snoc]
    dsimp only
    wr_omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨h1, h2⟩ := hrec x hx
      exact ⟨by wr_omega, by wr_omega⟩
    · have rfl_x : x = y := by simpa using hx
      subst rfl_x
      rw [hy_addr, hy_draw]
      exact ⟨by wr_omega, by wr_omega⟩

/-- Cursor assertion threaded across siblings during a Grow child scan. -/
def growScanCursor (H G : Graph) (R β L : List ℕ → ℕ)
    (splitSpaceCoeff aPtr cfgPtr statePtr basePtr endPtr : ℕ)
    (parentIdx cFrame hBase reserve : ℕ)
    (prefixBase : List GrowSavedNode)
    (childGraph : ℕ → Graph) (childLabels : ℕ → List ℕ) (childB childU : ℕ → ℕ)
    (c _inputPtr ctx : ℕ) : Assn :=
  let childSpace := fun i =>
    growRecSpaceNeed (R H.encode) splitSpaceCoeff (childGraph i) (childB i) (childU i)
  ⨆ (subs : ℕ → List GrowSavedNode) (hCur : ℕ) (availCur : ℕ) (Dead : Assn),
    ⌜ctx = cFrame ∧ hBase ≤ hCur ∧
      reserve - ((List.range c).map childSpace).sum ≤ availCur ∧
      (∀ i < c, GrowSubtree H G (R H.encode) (β H.encode) (L H.encode)
        (prefixBase.length + childOffset subs i) parentIdx
        (growCallU (childLabels i) (childB i)) (growCallX (childLabels i) (childB i)) (subs i)) ∧
      Dead.NoDebt ∧
      Dead * growSavedBlocks (concatChildren subs c) ≤ Assn.block hBase (hCur - hBase)⌝ *
    Assn.list aPtr H.encode *
    Assn.list cfgPtr [aPtr, H.encode.length, R H.encode] *
    Assn.list cFrame [cfgPtr, statePtr, parentIdx] *
    growStateAssn statePtr basePtr endPtr (prefixBase ++ concatChildren subs c) hCur availCur *
    growDead Dead

/-- Initial cursor assertion at child index `0`. -/
theorem growScanCursor_zero {H G : Graph} {R β L : List ℕ → ℕ}
    {splitSpaceCoeff aPtr cfgPtr statePtr basePtr endPtr : ℕ}
    {parentIdx cFrame hBase reserve inputPtr : ℕ}
    {prefixBase : List GrowSavedNode}
    {childGraph : ℕ → Graph} {childLabels : ℕ → List ℕ} {childB childU : ℕ → ℕ} :
    Assn.list aPtr H.encode *
    Assn.list cfgPtr [aPtr, H.encode.length, R H.encode] *
    Assn.list cFrame [cfgPtr, statePtr, parentIdx] *
    growStateAssn statePtr basePtr endPtr prefixBase hBase reserve ≤
    growScanCursor H G R β L splitSpaceCoeff aPtr cfgPtr statePtr basePtr endPtr
      parentIdx cFrame hBase reserve prefixBase childGraph childLabels childB childU
      0 inputPtr cFrame := by
  unfold growScanCursor
  dsimp only
  refine le_iSup_of_le (fun _ => []) (le_iSup_of_le hBase (le_iSup_of_le reserve (le_iSup_of_le 1 ?_)))
  conv_rhs => rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc]
  refine Assn.le_pure_mul
    ⟨rfl, le_rfl, by simp, fun i hi => (Nat.not_lt_zero i hi).elim,
      Assn.noDebt_one, by simp [concatChildren, growSavedBlocks]⟩ ?_
  have hcc : prefixBase ++ concatChildren (fun _ => []) 0 = prefixBase := by
    simp [concatChildren]
  rw [hcc]
  change _ ≤ _ * (_ * (_ * (_ * 1)))
  exact le_of_eq (by simp only [mul_one]; ac_rfl)

/-- Bridge from the recursive hypothesis `hRec` (or `grow_meets` itself) to the
`preparedGrowChildCallSpec` required by `growProcedure_scan_meets` and `growTraversalModule_meets`. -/
theorem growScanChild_meets {w : ℕ} {p : Program} {f : ℕ} {body : Stmt}
    {H G : Graph} {R β L : List ℕ → ℕ}
    {splitSpaceCoeff splitTimeCoeff aPtr cfgPtr statePtr basePtr endPtr : ℕ}
    {count parentIdx cFrame hBase reserve : ℕ}
    {prefixBase : List GrowSavedNode}
    {childGraph : ℕ → Graph} {childLabels : ℕ → List ℕ} {childB childU : ℕ → ℕ}
    {N : ℕ}
    (hf : p.procs[f]? = some body)
    (hRec : Meets w p f
      ((growRecSpec w H G R β L splitSpaceCoeff splitTimeCoeff aPtr cfgPtr statePtr basePtr endPtr).below
        (fun x _ => growCreditRank (x.u * (3 * R H.encode + x.b))) N))
    (hcFrame_fit : cFrame + 2 < 2 ^ w)
    (hpar_fit : parentIdx < 2 ^ w)
    (hchild_valid : ∀ c < count,
      GrowCallValid H G (R H.encode) (childGraph c) (childLabels c) (childB c) (childU c) ∧
      growCreditRank (childU c * (3 * R H.encode + childB c)) < N)
    (hspace_sum : ((List.range count).map fun c =>
      growRecSpaceNeed (R H.encode) splitSpaceCoeff (childGraph c) (childB c) (childU c)).sum ≤ reserve) :
    let ready : ℕ → GrowChildInput → Prop := fun c ch =>
      c < count ∧ ch = (childGraph c, childLabels c, childB c, childU c)
    let cursor := growScanCursor H G R β L splitSpaceCoeff aPtr cfgPtr statePtr basePtr endPtr
      parentIdx cFrame hBase reserve prefixBase childGraph childLabels childB childU
    let costFn : GrowChildInput → ℕ := fun ch =>
      growRecTimeNeed (R H.encode) splitTimeCoeff ch.1 ch.2.2.1 ch.2.2.2
    ∀ c, Meets w p f
      ((preparedGrowChildCallSpec w (growVisitReady ready cursor c)
        (fun _ h _ ret => cursor (c + 1) h ret)).withCost fun ch _ => costFn ch) := by
  intro ready cursor costFn c
  let childSpace := fun i =>
    growRecSpaceNeed (R H.encode) splitSpaceCoeff (childGraph i) (childB i) (childU i)
  refine ⟨body, hf, fun ⟨Jc, labc, bc, uc⟩ args => ?_⟩
  unfold Spec.withCost preparedGrowChildCallSpec growVisitReady
  dsimp only [cursor]
  unfold growScanCursor
  dsimp only
  refine Tri.mono_pre (Tri.exists_pre fun h_buf => Tri.exists_pre fun ctx =>
    Tri.exists_pre fun subs => Tri.exists_pre fun hCur => Tri.exists_pre fun availCur =>
    Tri.exists_pre fun DeadCur => ?_)
    (fun ρ => by simp only [Assn.iSup_mul, Assn.mul_iSup]; exact le_rfl)
  let P1 : Prop := args = preparedGrowChildArgs Jc h_buf bc uc ctx ∧
    Jc.n = bc + uc ∧ 2 < 2 ^ w ∧ h_buf + growChildInputWords bc uc Jc.m < 2 ^ w
  let P2 : Prop := ready c (Jc, labc, bc, uc)
  let P3 : Prop := ctx = cFrame ∧ hBase ≤ hCur ∧
    reserve - ((List.range c).map childSpace).sum ≤ availCur ∧
    (∀ i < c, GrowSubtree H G (R H.encode) (β H.encode) (L H.encode)
      (prefixBase.length + childOffset subs i) parentIdx
      (growCallU (childLabels i) (childB i)) (growCallX (childLabels i) (childB i)) (subs i)) ∧
    DeadCur.NoDebt ∧
    DeadCur * growSavedBlocks (concatChildren subs c) ≤ Assn.block hBase (hCur - hBase)
  let heapPre (ρ : Regs) : Assn :=
    ⌜ρ = argRegs args⌝ *
    (Assn.list aPtr H.encode * Assn.list cfgPtr [aPtr, H.encode.length, R H.encode] *
      Assn.list cFrame [cfgPtr, statePtr, parentIdx] *
      preparedGrowChildMemory Jc labc h_buf bc uc *
      growStateAssn statePtr basePtr endPtr (prefixBase ++ concatChildren subs c) hCur availCur *
      $ (costFn (Jc, labc, bc, uc) : ℤ)) * growDead DeadCur
  refine Tri.mono_pre (P := fun ρ => ⌜P1 ∧ P2 ∧ P3⌝ * heapPre ρ)
    (Tri.pure_pre fun hAll => ?_)
    (fun ρ => by
      have hp : (⌜P1 ∧ P2 ∧ P3⌝ : Assn) = ⌜P1⌝ * (⌜P2⌝ * ⌜P3⌝) := by
        rw [Assn.pure_and P1 (P2 ∧ P3), Assn.pure_and P2 P3]
      rw [hp]
      dsimp only [P1, P2, P3, heapPre]
      exact le_of_eq (by ac_rfl))
  obtain ⟨⟨hargs, _, _, hbufFit⟩, ⟨hc_lt, hch_eq⟩,
    ⟨hctx_eq, hhCur_ge, havailCur_ge, hsubs_prev, hDeadCur_nd, hDeadCur_le⟩⟩ := hAll
  obtain ⟨rfl, rfl, rfl, rfl⟩ :
      Jc = childGraph c ∧ labc = childLabels c ∧ bc = childB c ∧ uc = childU c := by
    simpa [Prod.mk.injEq] using hch_eq
  subst ctx
  let xc : GrowRecInput :=
    ⟨childGraph c, childLabels c, childB c, childU c, parentIdx,
      prefixBase ++ concatChildren subs c, hCur, availCur⟩
  have hxc_space : childSpace c ≤ availCur := by
    have htot := sum_range_succ_le_total childSpace hc_lt
    change ((List.range count).map childSpace).sum ≤ reserve at hspace_sum
    wr_omega
  have htri := (hRec.tri hf xc args).frame (growDead DeadCur)
  refine Tri.mono_post (Tri.mono_pre htri ?_) ?_
  · intro ρ
    unfold Spec.below growRecSpec
    dsimp only [xc, heapPre]
    refine Assn.mul_le_mul_of_le ?_ le_rfl
    refine Assn.mul_le_mul_of_le le_rfl ?_
    refine Assn.le_pure_mul (hchild_valid c hc_lt).2 ?_
    refine le_iSup_of_le h_buf (le_iSup_of_le cFrame ?_)
    conv_rhs => rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    refine Assn.le_pure_mul
      ⟨hargs, (hchild_valid c hc_lt).1, hbufFit, hcFrame_fit, hpar_fit, hxc_space⟩ ?_
    exact le_of_eq (by dsimp only [costFn]; ac_rfl)
  · intro ret ρ
    unfold Spec.below growRecSpec
    dsimp only [xc]
    simp only [Assn.iSup_mul]
    refine iSup_le fun j' => iSup_le fun ctx' => iSup_le fun sub_c =>
      iSup_le fun hNext => iSup_le fun availNext => iSup_le fun DeadChild => ?_
    conv_lhs => rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs', hret', hhNext_ge, havailNext_ge, hsub_tree,
        hDeadChild_nd, hDeadChild_le⟩ => ?_
    have hj'_eq : j' = h_buf := by
      have hEq := hargs'.symm.trans hargs
      exact congrArg (fun l => l.getD 0 0) hEq
    have hctx'_eq : ctx' = cFrame := by
      have hEq := hargs'.symm.trans hargs
      exact congrArg (fun l => l.getD 7 0) hEq
    rw [hctx'_eq] at hret'
    rw [hj'_eq, hctx'_eq]
    let subs' : ℕ → List GrowSavedNode := fun i => if i = c then sub_c else subs i
    have hcc_eq : prefixBase ++ concatChildren subs' (c + 1) =
        prefixBase ++ concatChildren subs c ++ sub_c := by
      rw [concatChildren_update_self, List.append_assoc]
    have hlen_prefix : (prefixBase ++ concatChildren subs c).length =
        prefixBase.length + childOffset subs c := by
      simp [concatChildren_length]
    have havail_next' : reserve - ((List.range (c + 1)).map childSpace).sum ≤ availNext := by
      change availCur - childSpace c ≤ availNext at havailNext_ge
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      wr_omega
    have hsubs_next : ∀ i < c + 1, GrowSubtree H G (R H.encode) (β H.encode) (L H.encode)
        (prefixBase.length + childOffset subs' i) parentIdx
        (growCallU (childLabels i) (childB i)) (growCallX (childLabels i) (childB i)) (subs' i) := by
      intro i hi
      by_cases hic : i = c
      · subst hic
        simp only [subs', ↓reduceIte]
        rw [childOffset_update_lt subs i sub_c le_rfl, ← hlen_prefix]
        exact hsub_tree
      · have hilt : i < c := by wr_omega
        simp only [subs', hic, ↓reduceIte]
        rw [childOffset_update_lt subs c sub_c (Nat.le_of_lt hilt)]
        exact hsubs_prev i hilt
    have hDeadNext_nd : (DeadCur * DeadChild).NoDebt := hDeadCur_nd.mul hDeadChild_nd
    have hDeadNext_le : (DeadCur * DeadChild) * growSavedBlocks (concatChildren subs' (c + 1)) ≤
        Assn.block hBase (hNext - hBase) := by
      rw [concatChildren_update_self, growSavedBlocks_append]
      calc (DeadCur * DeadChild) * (growSavedBlocks (concatChildren subs c) * growSavedBlocks sub_c)
          = (DeadCur * growSavedBlocks (concatChildren subs c)) *
            (DeadChild * growSavedBlocks sub_c) := by ac_rfl
        _ ≤ Assn.block hBase (hCur - hBase) * Assn.block hCur (hNext - hCur) := by gcongr
        _ = Assn.block hBase (hNext - hBase) := by
            rw [block_merge_eq (by wr_omega)]
            exact congrArg (Assn.block hBase) (by wr_omega)
    refine le_iSup_of_le h_buf (le_iSup_of_le cFrame ?_)
    rw [mul_assoc]
    refine Assn.le_pure_mul ⟨hargs, by rw [hret']; wr_omega⟩ ?_
    refine le_trans (le_of_eq (by
      show Assn.list aPtr H.encode * (Assn.list cfgPtr [aPtr, H.encode.length, R H.encode] *
        (Assn.list cFrame [cfgPtr, statePtr, parentIdx] *
          (preparedGrowChildMemory (childGraph c) (childLabels c) h_buf (childB c) (childU c) *
            (growStateAssn statePtr basePtr endPtr (prefixBase ++ concatChildren subs c ++ sub_c) hNext availNext *
              (growDead DeadChild * growDead DeadCur))))) =
        preparedGrowChildMemory (childGraph c) (childLabels c) h_buf (childB c) (childU c) *
          (Assn.list aPtr H.encode * (Assn.list cfgPtr [aPtr, H.encode.length, R H.encode] *
            (Assn.list cFrame [cfgPtr, statePtr, parentIdx] *
              (growStateAssn statePtr basePtr endPtr (prefixBase ++ concatChildren subs c ++ sub_c) hNext availNext *
                growDead (DeadCur * DeadChild)))))
      unfold growDead; ac_rfl)) ?_
    refine Assn.mul_le_mul_of_le le_rfl (le_iSup_of_le subs' (le_iSup_of_le hNext
      (le_iSup_of_le availNext (le_iSup_of_le (DeadCur * DeadChild) ?_))))
    rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    refine Assn.le_pure_mul
      ⟨hret', hhCur_ge.trans hhNext_ge, havail_next', hsubs_next, hDeadNext_nd, hDeadNext_le⟩ ?_
    rw [hcc_eq]

/-! ## Main recursive verification of `grow` -/

private theorem merge_four_blocks {h0 out next hAfter hCur len : ℕ}
    (h1 : h0 ≤ out) (h2 : out + len = next) (h3 : next ≤ hAfter) (h4 : hAfter ≤ hCur) :
    Assn.block h0 (out - h0) * Assn.block out len *
      Assn.block next (hAfter - next) * Assn.block hAfter (hCur - hAfter) =
    Assn.block h0 (hCur - h0) := by
  rw [block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
  exact congrArg (Assn.block h0) (by wr_omega)

set_option maxHeartbeats 1200000 in
/-- The linked recursive procedure `grow` satisfies `growRecSpec` with logarithmic depth
factor from Lemma 5.2. -/
theorem grow_meets {w : ℕ} {p : Program} {idx : String → ℕ} {splitEntry : String}
    {H G : Graph} {R β L : List ℕ → ℕ} {T : List ℕ → ℕ → ℕ}
    {splitSpaceCoeff splitTimeCoeff aPtr cfgPtr statePtr basePtr endPtr : ℕ}
    (hH : H.IsSimple) (hnonplan : ¬ H.EmbedsIn 2 True) (hG : G.IsSimple)
    (hRpos : 0 < R H.encode)
    (hw : 5 < 2 ^ w)
    (haFit : aPtr + H.encode.length < 2 ^ w)
    (hstateFit : statePtr + 5 < 2 ^ w)
    (hendFit : endPtr < 2 ^ w)
    (hGnFit : G.n + 1 < 2 ^ w)
    (hRFit : 4 * R H.encode < 2 ^ w)
    (hWFit : G.n * (10 * R H.encode) < 2 ^ w)
    (hsplitSpace : ∀ n ≤ G.size, ∀ u m, 0 < u → n ≤ (6 * R H.encode + 1) * (u + m) →
      T H.encode n ≤ splitSpaceCoeff * (u + m))
    (hsplitTime : ∀ n ≤ G.size, ∀ u m, 0 < u → n ≤ (6 * R H.encode + 1) * (u + m) →
      T H.encode n ≤ splitTimeCoeff * (u + m))
    (hmods : ∀ m ∈ growProcedureModules splitEntry, m.Placed p idx)
    (hsplitSpec : Meets w p (idx splitEntry) (splitSpec w R β L T)) :
    Meets w p (idx "grow")
      (growRecSpec w H G R β L splitSpaceCoeff splitTimeCoeff aPtr cfgPtr statePtr basePtr endPtr) := by
  have hgrow : p.procs[idx "grow"]? =
      some (grow (idx "grow.splitSetup") (idx "grow.emit") (idx "grow.scan")) :=
    hmods (growProcedureModule splitEntry) (by first | mem_step | simp [growProcedureModules])
      "grow" (fun i => grow (i "grow.splitSetup") (i "grow.emit") (i "grow.scan"))
      (by first | mem_step | simp [growProcedureModule])
  have hsplitSetup := growProcedure_splitSetup_meets (w := w) (by wr_omega) hmods hsplitSpec
  have hemit := growProcedure_emit_meets (w := w) hmods
  let μ : GrowRecInput → List ℕ → ℕ := fun x _ => growCreditRank (x.u * (3 * R H.encode + x.b))
  refine meets_of_below μ hgrow fun N hRec => ?_
  sep_enter ⟨J, labels, b, u, parent, xs0, h0, avail0⟩ with hbelow hval hjFit hctxFit hparFit hspaceNeed
  have hJenc : J.encode.length = 2 + (J.m + J.m) := by rw [graph_encode_length]; wr_omega
  have hT_space : T H.encode J.size ≤ splitSpaceCoeff * (u + J.m) :=
    hsplitSpace J.size hval.size_le u J.m hval.u_pos hval.size_le_mul_um
  have hT_time : T H.encode J.size ≤ splitTimeCoeff * (u + J.m) :=
    hsplitTime J.size hval.size_le u J.m hval.u_pos hval.size_le_mul_um
  -- Unpack state, context, config, and prepared child memory.
  sep_apply (show growStateAssn statePtr basePtr endPtr xs0 h0 avail0 =
      ⌜growStateInv basePtr endPtr xs0 h0 avail0⌝ *
      (statePtr ↦ h0) *
      growOutputCounters statePtr (growSavedLast (statePtr + 5) xs0) (growSavedCounts xs0) *
      growSavedPrefix (statePtr + 5) xs0 *
      (growSavedLast (statePtr + 5) xs0 ↦ 0) *
      Assn.free h0 avail0 from rfl)
  sep_apply (list_three_eq context cfgPtr statePtr parent)
  sep_apply (list_three_eq cfgPtr aPtr H.encode.length (R H.encode))
  sep_apply (show preparedGrowChildMemory J labels j b u =
      Assn.list j J.encode * Assn.list (j + (2 + (J.m + J.m))) labels *
      Assn.list (j + (2 + (J.m + J.m)) + (b + u)) (List.range b) *
      Assn.list (j + (2 + (J.m + J.m)) + (b + u) + b) (growChildBits b u) from rfl)
  -- Step through the 7 loads at the start of `grow`.
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  -- Step 1: Call `grow.splitSetup`.
  have hstateInv : growStateInv basePtr endPtr xs0 h0 avail0 := by assumption
  have hlocal_space_pre : 2 + J.n + T H.encode J.size + growNodeSetupSpace J ≤ avail0 := by
    have h1 := grow_local_space_le hval hT_space (Nat.zero_le (T H.encode J.size))
    have h2 : growSpaceCoeff (R H.encode) splitSpaceCoeff * (u + J.m) ≤
        growRecSpaceNeed (R H.encode) splitSpaceCoeff J b u :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    wr_omega
  let r1 := avail0 - (2 + J.n + T H.encode J.size + growNodeSetupSpace J)
  have havail0_eq : avail0 = 2 + (J.n + (T H.encode J.size + (growNodeSetupSpace J + r1))) := by
    wr_omega
  sep_apply (congrArg (Assn.free h0) havail0_eq)
  sep_apply Assn.free_add' h0 2 (J.n + (T H.encode J.size + (growNodeSetupSpace J + r1)))
  sep_apply (show Assn.free h0 2 = (h0 ↦ 0) * (h0 + 1 ↦ 0) by simp [Assn.free_succ])
  have hX_nd : (List.range b).Nodup := List.nodup_range
  have hX_sub : (List.range b).toFinset ⊆ Finset.range J.n := by
    intro v hv
    rw [List.toFinset_range, Finset.mem_range] at hv
    exact Finset.mem_range.mpr (by rw [hval.n_eq]; wr_omega)
  have hX_len : (List.range b).length ≤ 6 * R H.encode := by rw [List.length_range]; exact hval.b_le
  have hmarks_len : (growChildBits b u).length = J.n := by
    simp only [growChildBits, List.length_append, List.length_replicate]
    exact hval.n_eq.symm
  have hweights_sum : (growWeightWords (growChildBits b u) (R H.encode) u).sum < 2 ^ w := by
    rw [growWeightWords_growChildBits_sum]
    have hu_le : u ≤ G.n := by have := hval.n_le; rw [hval.n_eq] at this; wr_omega
    have hb_le : b ≤ 6 * R H.encode := hval.b_le
    have h1 : b * u + u * (4 * R H.encode) ≤ G.n * (10 * R H.encode) := by wr_nlinarith
    wr_omega
  have hu_lt_w : u < 2 ^ w := by have := hval.n_le; rw [hval.n_eq] at this; wr_omega
  have hjFit' : j + (2 + (J.m + J.m) + (b + u) + b + (b + u)) < 2 ^ w := hjFit
  have hj_enc_fit : j + J.encode.length < 2 ^ w := by rw [hJenc]; wr_omega
  have hx_fit : j + (2 + (J.m + J.m)) + (b + u) + (List.range b).length < 2 ^ w := by
    rw [List.length_range]; wr_omega
  have hz_fit : j + (2 + (J.m + J.m)) + (b + u) + b + J.n < 2 ^ w := by
    rw [hval.n_eq]; wr_omega
  have hss_fit : h0 + 2 + J.n + T H.encode J.size + growNodeSetupSpace J + r1 < 2 ^ w := by
    have := hstateInv.2.1; wr_omega
  have hJsimple := hval.isSimple
  have hJnoMinor := hval.noMinor
  have harg_len : 2 + (J.m + J.m) = J.encode.length := hJenc.symm
  have harg_b : b = (List.range b).length := (List.length_range).symm
  sep_step from (H, J, List.range b, growChildBits b u, u, r1) with
    _ _ _ _ hlo_s hhi_s hwork_le hsplitRes hdrawLen hcomp hDeadSS_nd hDeadSS_le
  -- Step 2: Call `grow.emit`.
  let lenSplit := (splitWords K edges E).length
  have hlenSplit_le : lenSplit ≤ T H.encode J.size := by wr_omega
  have hlocal_space : 2 + J.n + T H.encode J.size + growNodeSetupSpace J +
      growEmitSpace J lenSplit ≤ avail0 := by
    have h1 := grow_local_space_le hval hT_space hlenSplit_le
    have h2 : growSpaceCoeff (R H.encode) splitSpaceCoeff * (u + J.m) ≤
        growRecSpaceNeed (R H.encode) splitSpaceCoeff J b u :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    wr_omega
  let reserve := r1 - growEmitSpace J lenSplit
  have hr1_eq : r1 = growEmitSpace J lenSplit + reserve := by wr_omega
  let out := work + growNodeSetupSpace J
  let next := out + growRecordSpace J.n lenSplit
  let cap := growChildBufferCapacity J.n J.m
  let cFrame := next + J.n + cap
  let hAfterEmit := cFrame + 3
  have hAfterEmit_eq : hAfterEmit = out + growEmitSpace J lenSplit := by
    dsimp only [hAfterEmit, cFrame, next, growEmitSpace]; wr_omega
  have hAfterEmit_fit : hAfterEmit + reserve ≤ endPtr := by
    have := hstateInv.2.1; wr_omega
  let labFn : ℕ → ℕ := fun v => labels.getD v 0
  let mask := growCentreMask J.n K (List.range b)
  let rootBag := (growCentreVertices mask).map labFn
  let rootDraw := E.map fun A => A.relabel labFn
  let rootNode : GrowSavedNode := ⟨out, parent, out + 5 + 1 + J.n, rootBag, rootDraw⟩
  have hmask_len : mask.length = J.n := growCentreMask_length ..
  have hbag_len : (encList rootBag).length ≤ 1 + J.n := by
    simp only [encList, List.length_cons, rootBag, List.length_map]
    have hsub := subOrigV_length_le mask.length (markPred mask)
    rw [hmask_len] at hsub
    change (subOrigV mask.length (markPred mask)).length + 1 ≤ 1 + J.n
    rw [hmask_len]
    wr_omega
  have hwords_len : (splitDrawingWords E).length ≤ lenSplit := by
    cases E <;> simp [lenSplit, splitDrawingWords, splitWords] <;> wr_omega
  have hwords_rel : (splitDrawingWords rootDraw).length = (splitDrawingWords E).length := by
    cases E <;> simp [rootDraw, splitDrawingWords, AlmostEmbedding.relabel_encode_length]
  have hstateInv1 : growStateInv basePtr endPtr (xs0 ++ [rootNode]) hAfterEmit reserve := by
    refine growStateInv_snoc hstateInv (out := out) (len := lenSplit) (n := J.n)
      rfl rfl hbag_len (hwords_rel ▸ hwords_len)
      (by wr_omega) (by dsimp only [hAfterEmit, cFrame, next, growRecordSpace, growChildBufferCapacity]; wr_omega)
      hAfterEmit_fit
  have hcnt_nodes : (growSavedCounts xs0).nodes + 1 < 2 ^ w := by
    have h1 := hstateInv1.2.2.1
    rw [growSavedCounts_snoc] at h1
    change ((growSavedCounts xs0).nodes + 1) + _ + _ ≤ hAfterEmit - basePtr at h1
    wr_omega
  have hcnt_bags : (growSavedCounts xs0).bags + (encList rootBag).length < 2 ^ w := by
    have h1 := hstateInv1.2.2.1
    rw [growSavedCounts_snoc] at h1
    change _ + ((growSavedCounts xs0).bags + (encList rootBag).length) + _ ≤ hAfterEmit - basePtr at h1
    wr_omega
  have hcnt_draw : (growSavedCounts xs0).drawings + (splitDrawingWords E).length < 2 ^ w := by
    have h1 := hstateInv1.2.2.1
    rw [growSavedCounts_snoc, hwords_rel] at h1
    change _ + _ + ((growSavedCounts xs0).drawings + (splitDrawingWords E).length) ≤ hAfterEmit - basePtr at h1
    wr_omega
  have hd_fit : j + (2 + (J.m + J.m)) + labels.length < 2 ^ w := by
    rw [hval.labels_len, hval.n_eq]; wr_omega
  have hvals_fit : ∀ v ∈ labels, v + 1 < 2 ^ w := fun v hv => by
    have := hval.labels_lt v hv; wr_omega
  have hdraw_fit := hsplitRes.drawingLabelsFit hX_sub hval.labels_len.ge
  have hlabels_ge : J.n ≤ labels.length := hval.labels_len.ge
  have hout_emit_fit : work + growNodeSetupSpace J + growEmitSpace J (splitWords K edges E).length < 2 ^ w := by
    have := hstateInv1.2.1
    change hAfterEmit + reserve ≤ endPtr at this
    dsimp only [out, lenSplit] at hAfterEmit_eq
    wr_omega
  sep_apply (congrArg (Assn.free out) hr1_eq)
  sep_step from (GrowEmitInput.mk J labels mask K edges E parent (growSavedCounts xs0) reserve
    s work (growSavedLast (statePtr + 5) xs0)) with hDeadEmit_nd hDeadEmit_le
  rw [hchildFrame]
  -- Step 3: Build the child-traversal cursor and call `grow.scan`.
  let childGraph (c : ℕ) : Graph := bucketPieceGraph J L_comp N_1 count c
  let childB (c : ℕ) : ℕ := (N_1 c).length
  let childU (c : ℕ) : ℕ := (pieceVerts L_comp J.n count c).length
  let childLabels (c : ℕ) : List ℕ := (N_1 c ++ pieceVerts L_comp J.n count c).map labFn
  let childSpace (c : ℕ) : ℕ :=
    growRecSpaceNeed (R H.encode) splitSpaceCoeff (childGraph c) (childB c) (childU c)
  let childTime (c : ℕ) : ℕ :=
    growRecTimeNeed (R H.encode) splitTimeCoeff (childGraph c) (childB c) (childU c)
  have hU_local_card : (Finset.Ico b J.n).card = u := by rw [Nat.card_Ico, hval.n_eq]; wr_omega
  have hU_sdiff : Finset.range J.n \ (K.toFinset ∪ (List.range b).toFinset) ⊆ Finset.Ico b J.n := by
    intro v hv
    obtain ⟨hvR, hvNot⟩ := Finset.mem_sdiff.mp hv
    rw [Finset.mem_range] at hvR; rw [Finset.mem_Ico]
    refine ⟨?_, hvR⟩
    by_contra hlt
    exact hvNot (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_range.mpr (by wr_omega))))
  have hchild_valid : ∀ c < count,
      GrowCallValid H G (R H.encode) (childGraph c) (childLabels c) (childB c) (childU c) ∧
      growCreditRank (childU c * (3 * R H.encode + childB c)) < growCreditRank (u * (3 * R H.encode + b)) :=
    fun c hc => growCallValid_child hH.1 hRpos hval hsplitRes hcomp hc
  have hcred_space :
      2 + J.n + T H.encode J.size + growNodeSetupSpace J + growEmitSpace J lenSplit +
        ((List.range count).map childSpace).sum ≤
        growRecSpaceNeed (R H.encode) splitSpaceCoeff J b u := by
    have hlocal_sp := grow_local_space_le hval hT_space hlenSplit_le
    have hcred := grow_bucket_credits_le (J := J) (P := K.toFinset ∪ (List.range b).toFinset)
      (U := Finset.Ico b J.n) (L := L_comp) (N := N_1) (count := count)
      (coefficient := growSpaceCoeff (R H.encode) splitSpaceCoeff)
      (parentRank := growCreditRank (u * (3 * R H.encode + b)))
      (localCost := 2 + J.n + T H.encode J.size + growNodeSetupSpace J + growEmitSpace J lenSplit)
      (fun c => growCreditRank (childU c * (3 * R H.encode + childB c)))
      hval.isSimple.1 hcomp hU_sdiff
      (by rwa [hU_local_card]) (fun c hc => (hchild_valid c hc).2)
    rw [hU_local_card] at hcred
    exact hcred
  have hspace_sum : ((List.range count).map childSpace).sum ≤ reserve := by wr_omega
  have hScanChild := growScanChild_meets (w := w) (p := p) (f := idx "grow")
    (prefixBase := xs0 ++ [rootNode]) (parentIdx := xs0.length)
    (cFrame := cFrame) (hBase := hAfterEmit) (reserve := reserve)
    (childGraph := childGraph) (childLabels := childLabels) (childB := childB) (childU := childU)
    hgrow hRec (by wr_omega) (by dsimp only [growSavedCounts] at hcnt_nodes; wr_omega)
    (fun c hc => ⟨(hchild_valid c hc).1, by
      have h1 := (hchild_valid c hc).2
      dsimp only [μ] at hbelow; wr_omega⟩)
    hspace_sum
  have hscan := growProcedure_scan_meets (w := w) (capacity := cap) (mask := work) hmods hScanChild
  -- Repack state after emit into initial `cursor 0`.
  have hstate1_pack :
      (statePtr ↦ (cFrame + 3)) *
      growOutputCounters statePtr (out + 4)
        ⟨(growSavedCounts xs0).nodes + 1,
          (growSavedCounts xs0).bags + (encList rootBag).length,
          (growSavedCounts xs0).drawings + (splitDrawingWords rootDraw).length⟩ *
      growSavedPrefix (statePtr + 5) xs0 *
      (growSavedLast (statePtr + 5) xs0 ↦ out) *
      growRecordMemory out parent (out + 5 + 1 + J.n) 0 (encList rootBag)
        (splitDrawingWords rootDraw) *
      Assn.free (cFrame + 3) reserve ≤
      growStateAssn statePtr basePtr endPtr (xs0 ++ [rootNode]) hAfterEmit reserve := by
    unfold growStateAssn
    rw [growSavedCounts_snoc xs0 rootNode, growSavedLast_snoc (statePtr + 5) xs0 rootNode]
    simp only [mul_assoc]
    refine Assn.le_pure_mul hstateInv1 ?_
    have hsnoc' : growSavedPrefix (statePtr + 5) xs0 *
        (growSavedLast (statePtr + 5) xs0 ↦ out) *
        growRecordMemory out parent (out + 5 + 1 + J.n) 0 (encList rootBag)
          (splitDrawingWords rootDraw) =
        growSavedPrefix (statePtr + 5) (xs0 ++ [rootNode]) * (out + 4 ↦ 0) := by
      simpa only [growSavedLast_snoc (statePtr + 5) xs0 rootNode]
        using growSavedPrefix_snoc (statePtr + 5) xs0 rootNode
    exact le_of_eq (calc _ = (statePtr ↦ hAfterEmit) *
          (growOutputCounters statePtr (out + 4)
            ⟨(growSavedCounts xs0).nodes + 1,
              (growSavedCounts xs0).bags + (encList rootBag).length,
              (growSavedCounts xs0).drawings + (splitDrawingWords rootDraw).length⟩ *
          ((growSavedPrefix (statePtr + 5) xs0 *
            (growSavedLast (statePtr + 5) xs0 ↦ out) *
            growRecordMemory out parent (out + 5 + 1 + J.n) 0 (encList rootBag)
              (splitDrawingWords rootDraw)) *
          Assn.free hAfterEmit reserve)) := by ac_rfl
      _ = _ := by rw [hsnoc']; dsimp only [rootNode]; ac_rfl)
  sep_apply hstate1_pack
  sep_apply (list_three_eq cfgPtr aPtr H.encode.length (R H.encode)).symm
  sep_apply (growScanCursor_zero (H := H) (G := G) (R := R) (β := β) (L := L)
    (splitSpaceCoeff := splitSpaceCoeff) (aPtr := aPtr) (cfgPtr := cfgPtr)
    (statePtr := statePtr) (basePtr := basePtr) (endPtr := endPtr)
    (parentIdx := xs0.length) (cFrame := cFrame) (hBase := hAfterEmit)
    (reserve := reserve) (inputPtr := cFrame - cap)
    (prefixBase := xs0 ++ [rootNode])
    (childGraph := childGraph) (childLabels := childLabels) (childB := childB) (childU := childU))
  have hcFrame_sub_cap : cFrame - cap = next + J.n := by dsimp only [cFrame]; wr_omega
  have hcFrame_sub_ids : cFrame - cap - J.n = next := by dsimp only [cFrame]; wr_omega
  have hcomp_space_fit :
      work + J.n + growNodeIncSpace J + growCompSpace J.n J.m + bucketSpace J.n J.m J.n < 2 ^ w := by
    have hsetup_eq : growNodeSetupSpace J =
        J.n + growNodeIncSpace J + growCompSpace J.n J.m + bucketSpace J.n J.m J.n := by
      unfold growNodeSetupSpace growNodeSetupTank; wr_omega
    wr_omega
  have hready_all : ∀ c < count, c < count ∧
      (bucketPieceGraph J L_comp N_1 count c,
        (N_1 c ++ pieceVerts L_comp J.n count c).map (fun v => labels.getD v 0),
        (N_1 c).length, (pieceVerts L_comp J.n count c).length) =
        (childGraph c, childLabels c, childB c, childU c) :=
    fun c hc => ⟨hc, rfl⟩
  sep_apply (show Assn.list next (List.replicate J.n 0) =
      Assn.list (cFrame - cap - J.n) (List.replicate J.n 0) by rw [hcFrame_sub_ids])
  sep_apply (show Assn.free (next + J.n) cap = Assn.free (cFrame - cap) cap by rw [hcFrame_sub_cap])
  sep_step from (J, K.toFinset ∪ (List.range b).toFinset, L_comp, N_1, count,
      List.replicate J.n 0, labels) with hretScan hlidScan
  -- Unpack `growScanCursor` after `grow.scan`.
  sep_apply (show growScanCursor H G R β L splitSpaceCoeff aPtr cfgPtr statePtr basePtr endPtr
        xs0.length cFrame hAfterEmit reserve (xs0 ++ [rootNode])
        childGraph childLabels childB childU count (cFrame - cap) tmp =
      ⨆ (subs : ℕ → List GrowSavedNode) (hCur : ℕ) (availCur : ℕ) (DeadScan : Assn),
        ⌜tmp = cFrame ∧ hAfterEmit ≤ hCur ∧
          reserve - ((List.range count).map childSpace).sum ≤ availCur ∧
          (∀ i < count, GrowSubtree H G (R H.encode) (β H.encode) (L H.encode)
            ((xs0 ++ [rootNode]).length + childOffset subs i) xs0.length
            (growCallU (childLabels i) (childB i)) (growCallX (childLabels i) (childB i)) (subs i)) ∧
          DeadScan.NoDebt ∧
          DeadScan * growSavedBlocks (concatChildren subs count) ≤
            Assn.block hAfterEmit (hCur - hAfterEmit)⌝ *
        Assn.list aPtr H.encode *
        Assn.list cfgPtr [aPtr, H.encode.length, R H.encode] *
        Assn.list cFrame [cfgPtr, statePtr, xs0.length] *
        growStateAssn statePtr basePtr endPtr (xs0 ++ [rootNode] ++ concatChildren subs count) hCur availCur *
        growDead DeadScan
      from rfl)
  -- Assemble the full `GrowSubtree` for `(J, labels, b, u)`.
  have hsubs_ready : ∀ c < count,
      GrowSubtree H G (R H.encode) (β H.encode) (L H.encode)
        (xs0.length + 1 + childOffset subs c) xs0.length
        (growCallU (childLabels c) (childB c)) (growCallX (childLabels c) (childB c)) (subs c) := by
    intro c hc
    have h := (by assumption : ∀ i < count, GrowSubtree H G (R H.encode) (β H.encode) (L H.encode)
      ((xs0 ++ [rootNode]).length + childOffset subs i) xs0.length
      (growCallU (childLabels i) (childB i)) (growCallX (childLabels i) (childB i)) (subs i)) c hc
    simpa [List.length_append] using h
  have htree : GrowSubtree H G (R H.encode) (β H.encode) (L H.encode) xs0.length parent
      (growCallU labels b) (growCallX labels b)
      (rootNode :: concatChildren subs count) :=
    growSubtree_of_split_children hH.1 hG.1 hRpos hval hsplitRes hdrawLen hcomp
      rfl rfl rfl hsubs_ready
  have hxs_append : xs0 ++ [rootNode] ++ concatChildren subs count =
      xs0 ++ (rootNode :: concatChildren subs count) := by
    simp [List.append_assoc]
  rw [hxs_append]
  -- Repack context and `preparedGrowChildMemory`.
  sep_apply (list_three_eq context cfgPtr statePtr parent).symm
  sep_apply (show Assn.list j J.encode * Assn.list (j + (2 + (J.m + J.m))) labels *
      Assn.list (j + (2 + (J.m + J.m)) + (b + u)) (List.range b) *
      Assn.list (j + (2 + (J.m + J.m)) + (b + u) + b) (growChildBits b u) =
      preparedGrowChildMemory J labels j b u from rfl)
  -- Pay total time cost via `grow_local_time_le` + `grow_bucket_credits_le`.
  have htime_total :
      (T H.encode J.size + 135 * J.n + 40 * (List.range b).length + incBuildCost J.n J.m +
        growBucketsCost J + growNodeSetupTank J + 600) +
      (90 * J.n + 427 * (splitDrawingWords E).length + 1050) +
      (((List.range count).map fun c =>
          growVisitCost (fun x =>
            growRecTimeNeed (R H.encode) splitTimeCoeff x.1 x.2.2.1 x.2.2.2) J L_comp N_1 count c labels).sum +
        30 * count + 260) + 250 ≤
      growRecTimeNeed (R H.encode) splitTimeCoeff J b u := by
    have hbd : ∀ v (hv : v < J.n ∧ v ∉ K.toFinset ∪ (List.range b).toFinset),
        (J.openNbr (J.compOff (K.toFinset ∪ (List.range b).toFinset) v hv)).card ≤ 6 * R H.encode := by
      intro v hv
      have hcover_loc : Finset.Ico b J.n ∪ (List.range b).toFinset = Finset.range J.n := by
        ext z; simp only [Finset.mem_union, Finset.mem_Ico, List.toFinset_range, Finset.mem_range]
        have := hval.n_eq; wr_omega
      have hdisj_loc : Disjoint (Finset.Ico b J.n) (List.range b).toFinset := by
        rw [List.toFinset_range, Finset.disjoint_left]
        intro z hz1 hz2; exact Nat.not_le_of_lt (Finset.mem_range.mp hz2) (Finset.mem_Ico.mp hz1).1
      have hpriv_bits : ∀ z < J.n, (growChildBits b u).getD z 0 ≠ 0 ↔ z ∈ Finset.Ico b J.n := by
        intro z hz; rw [growChildBits_private b u z (hval.n_eq ▸ hz), Finset.mem_Ico]
        exact ⟨fun h => ⟨h, hz⟩, And.left⟩
      have hsp' : SplitResult H J (List.range b)
          (growWeightWords (growChildBits b u) (R H.encode) (Finset.Ico b J.n).card)
          (R H.encode) (β H.encode) K edges E := by rwa [hU_local_card]
      exact (grow_child_of_split hmarks_len hpriv_bits hcover_loc hdisj_loc
        (by rw [List.toFinset_range, Finset.card_range]; exact hval.b_le) hsp' hv).1
    have hscan_ov := grow_scan_overhead_le hval.isSimple.1 hcomp hbd childTime
    have hloc_time := grow_local_time_le hval hT_time (hwords_len.trans hlenSplit_le)
    have hcred_time := grow_bucket_credits_le (J := J)
      (P := K.toFinset ∪ (List.range b).toFinset)
      (U := Finset.Ico b J.n) (L := L_comp) (N := N_1) (count := count)
      (coefficient := growTimeCoeff (R H.encode) splitTimeCoeff)
      (parentRank := growCreditRank (u * (3 * R H.encode + b)))
      (localCost :=
        (T H.encode J.size + 135 * J.n + 40 * b + incBuildCost J.n J.m +
          growBucketsCost J + growNodeSetupTank J + 600) +
        (90 * J.n + 427 * (splitDrawingWords E).length + 1050) +
        ((178 * (6 * R H.encode + 1) + 1618) * J.size + 260) + 250)
      (fun c => growCreditRank (childU c * (3 * R H.encode + childB c)))
      hval.isSimple.1 hcomp hU_sdiff
      (by rwa [hU_local_card]) (fun c hc => (hchild_valid c hc).2)
    rw [hU_local_card] at hcred_time
    have hvisit_eq : ((List.range count).map fun c =>
        growVisitCost (fun x =>
          growRecTimeNeed (R H.encode) splitTimeCoeff x.1 x.2.2.1 x.2.2.2) J L_comp N_1 count c labels) =
        ((List.range count).map fun c =>
          let uc := (pieceVerts L_comp J.n count c).length
          let bc := (N_1 c).length
          let mc := (pieceEdgeIds J L_comp count c).length
          136 * (bc + uc) + 80 * mc + 1560 + 14 * growChildInputWords bc uc mc + childTime c) := by
      refine List.map_congr_left fun c _ => rfl
    rw [hvisit_eq, List.length_range]
    change _ + ((List.range count).map childTime).sum ≤
      growRecTimeNeed (R H.encode) splitTimeCoeff J b u at hcred_time
    wr_linarith only [hscan_ov, hcred_time]
  -- Pack all local dead workspace cells into `DeadFinal`.
  have hDeadScan_nd : DeadScan.NoDebt := by assumption
  have hDeadScan_le : DeadScan * growSavedBlocks (concatChildren subs count) ≤
      Assn.block hAfterEmit (hCur - hAfterEmit) := by assumption
  have hheap_after : hAfterEmit ≤ hCur := by assumption
  have hheap_le : h0 ≤ hCur := by
    dsimp only [hAfterEmit, cFrame, next, out, growRecordSpace, growChildBufferCapacity] at hheap_after
    wr_omega
  have havail_le : avail0 - growRecSpaceNeed (R H.encode) splitSpaceCoeff J b u ≤ availCur := by
    have ha1 : reserve - ((List.range count).map childSpace).sum ≤ availCur := by assumption
    dsimp only [reserve, r1] at ha1
    wr_omega
  have hDeadEmit_blk : Dead_1 * (growSavedBody rootNode * Assn.block (rootNode.address + 4) 1) ≤
      Assn.block out (growRecordSpace J.n lenSplit) := by
    rw [show Dead_1 * (growSavedBody rootNode * Assn.block (rootNode.address + 4) 1) =
        Assn.block (rootNode.address + 4) 1 * (Dead_1 * growSavedBody rootNode) by ac_rfl]
    conv_lhs => unfold Assn.block
    rw [Assn.iSup_mul]
    refine iSup_le fun l => ?_
    rw [mul_assoc]
    refine Assn.pure_mul_le.mpr fun hl => ?_
    rcases l with _ | ⟨nxt, _ | _⟩ <;> simp at hl
    simp only [Assn.list_singleton]
    have h1 := hDeadEmit_le nxt
    rw [← growSavedBody_link rootNode nxt] at h1
    simpa only [mul_comm, mul_left_comm, mul_assoc] using h1
  have hsw_len : (splitWords K edges rootDraw).length = lenSplit := by
    cases E <;> simp [rootDraw, lenSplit, splitWords, AlmostEmbedding.relabel_encode_length]
  obtain ⟨DeadSSPart, hDeadSSPart_eq⟩ : ∃ DeadSSPart : Assn,
      DeadSSPart =
        (h0 ↦ s) * (h0 + 1 ↦ work) * (h0 + 2 + J.n + 1 ↦ lenSplit) *
        Assn.list s (splitWords K edges rootDraw) * Assn.list work mask *
        growBucketArrays (work + J.n + growNodeIncSpace J) J count L_comp N_1 *
        Dead := ⟨_, rfl⟩
  obtain ⟨DeadFrame, hDeadFrame_eq⟩ : ∃ DeadFrame : Assn,
      DeadFrame =
        Assn.list (cFrame - cap - J.n) lid * Assn.free (cFrame - cap) cap *
        Assn.list cFrame [cfgPtr, statePtr, xs0.length] := ⟨_, rfl⟩
  obtain ⟨DeadFinal, hDeadFinal_eq⟩ : ∃ DeadFinal : Assn,
      DeadFinal = DeadSSPart * Dead_1 * DeadFrame * DeadScan := ⟨_, rfl⟩
  have hDeadSSPart_nd : DeadSSPart.NoDebt := by
    rw [hDeadSSPart_eq]
    exact ((((((Assn.noDebt_pointsTo _ _).mul (Assn.noDebt_pointsTo _ _)).mul
      (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_list _ _)).mul (growBucketArrays_noDebt _ _ _ _ _)).mul hDeadSS_nd
  have hDeadFrame_nd : DeadFrame.NoDebt := by
    rw [hDeadFrame_eq]
    exact ((Assn.noDebt_list _ _).mul (Assn.noDebt_free _ _)).mul (Assn.noDebt_list _ _)
  have hDeadFinal_nd : DeadFinal.NoDebt := by
    rw [hDeadFinal_eq]
    exact ((hDeadSSPart_nd.mul hDeadEmit_nd).mul hDeadFrame_nd).mul hDeadScan_nd
  have hDeadFinal_le : DeadFinal * growSavedBlocks (rootNode :: concatChildren subs count) ≤
      Assn.block h0 (hCur - h0) := by
    have hss_blk : DeadSSPart ≤ Assn.block h0 (out - h0) := by
      rw [hDeadSSPart_eq]
      calc (h0 ↦ s) * (h0 + 1 ↦ work) * (h0 + 2 + J.n + 1 ↦ lenSplit) *
            Assn.list s (splitWords K edges rootDraw) * Assn.list work mask *
            growBucketArrays (work + J.n + growNodeIncSpace J) J count L_comp N_1 * Dead
          = Dead * (h0 ↦ s) * (h0 + 1 ↦ work) * (h0 + 2 + J.n + 1 ↦ lenSplit) *
            Assn.list s (splitWords K edges rootDraw) * Assn.list work mask *
            growBucketArrays (work + J.n + growNodeIncSpace J) J count L_comp N_1 := by ac_rfl
        _ ≤ Dead * (h0 ↦ s) * (h0 + 1 ↦ work) * (h0 + 2 + J.n + 1 ↦ lenSplit) *
              Assn.block s lenSplit * Assn.list work mask *
              growBucketArrays (work + J.n + growNodeIncSpace J) J count L_comp N_1 := by
            have hsw : Assn.list s (splitWords K edges rootDraw) ≤ Assn.block s lenSplit :=
              Assn.list_le_block hsw_len
            gcongr
        _ ≤ Assn.block h0 (out - h0) := hDeadSS_le
    have hframe_blk : DeadFrame ≤ Assn.block next (hAfterEmit - next) := by
      rw [hDeadFrame_eq]
      have h1 : Assn.list (cFrame - cap - J.n) lid ≤ Assn.block next J.n := by
        rw [hcFrame_sub_ids]; exact Assn.list_le_block hlidScan
      have h2 : Assn.free (cFrame - cap) cap ≤ Assn.block (next + J.n) cap := by
        rw [hcFrame_sub_cap]; exact free_le_block _ _
      have h3 : Assn.list cFrame [cfgPtr, statePtr, xs0.length] ≤ Assn.block cFrame 3 :=
        Assn.list_le_block rfl
      calc _ ≤ Assn.block next J.n * Assn.block (next + J.n) cap * Assn.block cFrame 3 := by gcongr
        _ = Assn.block next (hAfterEmit - next) := by
            rw [block_merge_eq rfl, block_merge_eq (by dsimp only [cFrame]; wr_omega)]
            exact congrArg (Assn.block next) (by dsimp only [hAfterEmit, cFrame]; wr_omega)
    have hrearr : DeadFinal * growSavedBlocks (rootNode :: concatChildren subs count) =
        DeadSSPart *
        (Dead_1 * (growSavedBody rootNode * Assn.block (rootNode.address + 4) 1)) *
        DeadFrame *
        (DeadScan * growSavedBlocks (concatChildren subs count)) := by
      rw [hDeadFinal_eq,
        show growSavedBlocks (rootNode :: concatChildren subs count) =
          growSavedBody rootNode * Assn.block (rootNode.address + 4) 1 *
            growSavedBlocks (concatChildren subs count) from rfl]
      ac_rfl
    rw [hrearr]
    calc _ ≤ Assn.block h0 (out - h0) * Assn.block out (growRecordSpace J.n lenSplit) *
              Assn.block next (hAfterEmit - next) * Assn.block hAfterEmit (hCur - hAfterEmit) := by
            gcongr
      _ = Assn.block h0 (hCur - h0) :=
          merge_four_blocks (by dsimp only [out]; wr_omega) rfl
            (by dsimp only [hAfterEmit, cFrame]; wr_omega) hheap_after
  sep_apply (show (h0 ↦ s) * (h0 + 1 ↦ work) * (h0 + 2 + J.n + 1 ↦ lenSplit) *
      Assn.list s (splitWords K edges rootDraw) * Assn.list work mask *
      growBucketArrays (work + J.n + growNodeIncSpace J) J count L_comp N_1 *
      growDead Dead = growDead DeadSSPart from hDeadSSPart_eq.symm)
  sep_apply (show Assn.list (cFrame - cap - J.n) lid * Assn.free (cFrame - cap) cap *
      Assn.list cFrame [cfgPtr, statePtr, xs0.length] = growDead DeadFrame from hDeadFrame_eq.symm)
  sep_apply (show growDead DeadSSPart * growRecDead Dead_1 * growDead DeadFrame *
      growDead DeadScan = growDead DeadFinal from hDeadFinal_eq.symm)
  sep_run
  have hcred_ok :
      (0 : ℤ) ≤
        (growRecTimeNeed (R H.encode) splitTimeCoeff J b u : ℤ) - 36 -
          ((T H.encode J.size + 135 * J.n + 40 * (List.range b).length + incBuildCost J.n J.m +
            growBucketsCost J + growNodeSetupTank J + 600 : ℕ) : ℤ) - 12 -
          ((90 * J.n + 427 * (splitDrawingWords E).length + 1050 : ℕ) : ℤ) - 8 -
          ((((List.range count).map fun c =>
              growVisitCost (fun x => growRecTimeNeed (R H.encode) splitTimeCoeff x.1 x.2.2.1 x.2.2.2)
                J L_comp N_1 count c labels).sum + 30 * count + 260 : ℕ) : ℤ) - 9 := by
    have ht : (((T H.encode J.size + 135 * J.n + 40 * (List.range b).length + incBuildCost J.n J.m +
            growBucketsCost J + growNodeSetupTank J + 600) +
          (90 * J.n + 427 * (splitDrawingWords E).length + 1050) +
          (((List.range count).map fun c =>
              growVisitCost (fun x => growRecTimeNeed (R H.encode) splitTimeCoeff x.1 x.2.2.1 x.2.2.2)
                J L_comp N_1 count c labels).sum + 30 * count + 260) + 250 : ℕ) : ℤ) ≤
        (growRecTimeNeed (R H.encode) splitTimeCoeff J b u : ℤ) :=
      Int.ofNat_le.mpr htime_total
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat] at ht
    wr_linarith only [ht]
  exact hcred_ok

end MinorDecomp

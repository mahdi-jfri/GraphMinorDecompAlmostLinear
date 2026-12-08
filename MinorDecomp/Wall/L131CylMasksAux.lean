module

public import MinorDecomp.Wall.L131CylMasksSpec
public import WordRAM.Sep.Exec
import MinorDecomp.Wram.FastArithHook

/-!
# Auxiliary Separation-Logic and Arithmetic Lemmas for `l131CylMasks`

Provides buffer splitting/merging lemmas, list-zeroing step lemmas, block unpacking, tank credit
conversion, and per-iteration / entry time-budget bounds used by `L131CylMasksStep` and
`L131CylMasks` to prove `l131CylMasks_meets`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Opaque wrapper used to frame unchanged assertion bundles during inner zeroing loops. -/
irreducible_def cmPack (A : Assn) : Assn := A

/-- Typeclass extracting a specific atom `A` from a list of separation-logic atoms. -/
class CmPullAtom (A : Assn) (Hs : List Assn) (Hs' : outParam (List Assn)) : Prop where
  perm : Hs.Perm (A :: Hs')

instance (A : Assn) (Hs : List Assn) : CmPullAtom A (A :: Hs) Hs where
  perm := List.Perm.refl _

instance (A x : Assn) (Hs Hs' : List Assn) [h : CmPullAtom A Hs Hs'] :
    CmPullAtom A (x :: Hs) (x :: Hs') where
  perm := (List.Perm.cons x h.perm).trans (List.Perm.swap _ _ _)

/-- Per-cycle time budget constant `550 * (F' + m + encLen + 1)` used in the loop invariant of
`l131CylMasks`. -/
def cmStepCost (x : L131CylMasksInput) : ℕ :=
  550 * ((l131PinMap x.R).F + x.S.graph.m + (encodeCycles (List.ofFn x.C)).length + 1)

/-- Pure loop invariant for the outer cycle loop `for i in 0 .. σ` of `l131CylMasks`. -/
def cmLoopInvP (x : L131CylMasksInput) (i : ℕ) (sides : List (List ℕ)) : Prop :=
  let M' := l131PinMap x.R
  let t0 := mapT0Table M'.toMap
  let t1 := mapT1Table M'.toMap
  let t2 := mapT2Table M'.toMap
  let sFlag := (x.R.cells[x.R.center]'x.hCyl.1).face
  i ≤ x.σ ∧ sides.length = i ∧
  ∀ (k : ℕ), k < i → ∃ (hkσ : k < x.σ) (Γ : List (Fin M'.F)),
    Γ.map Fin.val = l131RingTraceList x.S x.R (x.C ⟨k, hkσ⟩) ∧
    IsFaceSideArray M'.F t0 t1 t2 (cycleMarkArray M'.toMap Γ) sFlag (sides.getD k [])

/-- The `TracedMapDesc` constructed at `buf + σ` by `l131CylMasks`. -/
def cmTracedDesc (x : L131CylMasksInput) : TracedMapDesc :=
  let M' := l131PinMap x.R
  let nC := x.R.cells.length
  let isNTbl := l131IsNodeTable x.R.map x.S.graph.n
  let ecTbl := edgeToCellPrefix x.R.cells x.S.graph.m nC
  ⟨M', x.R.cells, l131PinBase x.R, isNTbl, ecTbl, x.pIsN, x.pEC, x.pPO, x.pFace, x.pBase, x.pLab⟩

end

public section

lemma cm_free_split (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

lemma cmPack_eq (A : Assn) : A = cmPack A := by
  rw [cmPack_def]

lemma cm_zero_list_step {l : List ℕ} {j : ℕ} (hj : j < l.length) :
    (List.replicate j 0 ++ l.drop j).set j 0 =
      List.replicate (j + 1) 0 ++ l.drop (j + 1) := by
  rw [List.set_append, ite_eq_right (by simp), List.length_replicate, Nat.sub_self,
    List.drop_eq_getElem_cons hj, List.set_cons_zero, List.replicate_succ',
    List.append_assoc, List.singleton_append]

theorem cm_pull_free_to_tank {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {a n : ℕ} {Hs Hs' : List Assn} [hp : CmPullAtom (Assn.free a n) Hs Hs']
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l (c - (n : ℤ)) (Assn.tank a n :: Hs') s Q) :
    SE w p names l c Hs s Q := by
  unfold SE at h ⊢
  have hprod : Hs.prod = Assn.free a n * Hs'.prod := by
    rw [hp.perm.prod_eq, List.prod_cons]
  have heq : (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) =
      (fun ρ => ⌜ρ = argRegs l⌝ * $ (c - (n : ℤ)) * (Assn.tank a n :: Hs').prod) := by
    funext ρ
    rw [hprod, List.prod_cons, Assn.tank]
    have hcr : $ c = $ (c - (n : ℤ)) * $ (n : ℤ) := by
      rw [← Assn.credits_add]; congr 1; wr_omega
    rw [hcr]; ac_rfl
  rwa [heq]

theorem cm_unpack_block {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {a n : ℕ} {Hs Hs' : List Assn} [hp : CmPullAtom (Assn.block a n) Hs Hs']
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ xs : List ℕ, xs.length = n → SE w p names l c (Assn.list a xs :: Hs') s Q) :
    SE w p names l c Hs s Q := by
  unfold SE at h ⊢
  have hprod : Hs.prod = Assn.block a n * Hs'.prod := by
    rw [hp.perm.prod_eq, List.prod_cons]
  have heq : (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) =
      (fun ρ => ⨆ xs : List ℕ, ⌜xs.length = n⌝ *
        (⌜ρ = argRegs l⌝ * $ c * (Assn.list a xs :: Hs').prod)) := by
    funext ρ
    rw [hprod, Assn.block, Assn.iSup_mul, Assn.mul_iSup]
    congr 1; funext xs
    rw [List.prod_cons]; ac_rfl
  rw [heq]
  exact Tri.exists_pre fun xs => Tri.pure_pre fun hxs => h xs hxs

lemma cm_flatten_mask_length (R : Rendition) (m : ℕ) (sides : List (List ℕ)) :
    (List.flatten (sides.map fun sd => l131MaskRow R m sd)).length = sides.length * m := by
  induction sides with
  | nil => simp
  | cons sd rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      l131MaskRow_length, ih]
    ring

lemma cm_flatten_mask_append (R : Rendition) (m : ℕ) (sides : List (List ℕ)) (sd : List ℕ) :
    List.flatten ((sides ++ [sd]).map fun s => l131MaskRow R m s) =
      List.flatten (sides.map fun s => l131MaskRow R m s) ++ l131MaskRow R m sd := by
  simp [List.map_append, List.flatten_append]

lemma cm_ofFn_getElem {σ : ℕ} (sides : List (List ℕ)) (hlen : sides.length = σ) :
    List.ofFn (fun i : Fin σ => sides[i.1]'(by wr_omega)) = sides := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2; simp

lemma cm_side_merge_block {pOnC pScan F' : ℕ} {onC side : List ℕ}
    (hpScan : pScan = pOnC + F') (honC : onC.length = F') (hside : side.length = F') :
    Assn.list pOnC onC * Assn.list pScan side * Assn.block (pScan + F') F' ≤
      Assn.block pOnC (3 * F') := by
  subst hpScan
  calc Assn.list pOnC onC * Assn.list (pOnC + F') side * Assn.block (pOnC + F' + F') F'
      ≤ Assn.block pOnC F' * Assn.block (pOnC + F') F' * Assn.block (pOnC + F' + F') F' := by
        exact mul_le_mul_left (mul_le_mul_left (Assn.list_le_block honC) _ |> fun h =>
          le_trans h (mul_le_mul_right (Assn.list_le_block hside) _)) _
    _ = Assn.block pOnC (F' + F') * Assn.block (pOnC + (F' + F')) F' := by
        rw [← Assn.block_add, Nat.add_assoc]
    _ = Assn.block pOnC (3 * F') := by
        rw [← Assn.block_add, show F' + F' + F' = 3 * F' by wr_omega]

lemma cm_buf_split (buf σ encLen F' rem : ℕ) :
    Assn.free buf (l131CylMasksSpace σ encLen F' + rem) =
      Assn.free buf σ *
      Assn.free (buf + σ) 6 *
      Assn.free (buf + σ + 6) encLen *
      Assn.free (buf + σ + 6 + encLen) encLen *
      Assn.free (buf + σ + 6 + encLen + encLen) F' *
      Assn.free (buf + σ + 6 + encLen + encLen + F') (2 * F') *
      Assn.free (buf + l131CylMasksSpace σ encLen F') rem := by
  unfold l131CylMasksSpace
  rw [cm_free_split]
  have h1 : σ + 6 + 2 * encLen + 3 * F' =
      ((((σ + 6) + encLen) + encLen) + F') + 2 * F' := by wr_omega
  rw [h1]
  simp only [cm_free_split, Nat.add_assoc]
  ac_rfl

lemma cm_hdr_merge (buf σ : ℕ) (starts td : List ℕ) (h1 : starts.length = σ) :
    Assn.list buf starts * Assn.list (buf + σ) td = Assn.list buf (starts ++ td) := by
  rw [Assn.list_append, h1]

lemma cm_trace_cost_le (len : ℕ) : traceGndFromDescCost len = 290 * len + 165 := by
  unfold traceGndFromDescCost traceGroundedCycleCost collectNodePositionsCost
    traceGroundedStepCost lookupChordCost
  wr_omega

lemma cm_iter_budget {F' m encLen len trLen : ℕ} (hlen : len ≤ encLen) (htr : trLen ≤ len) :
    traceGndFromDescCost len + markCycleFlagsCost trLen + traceSideScanCost F' + 2 * F' +
      l131MaskRowCost m + 20 * trLen + 45 * F' + 140 ≤ 550 * (F' + m + encLen + 1) := by
  rw [cm_trace_cost_le]
  unfold markCycleFlagsCost traceSideScanCost l131MaskRowCost
  wr_omega

lemma cm_entry_budget {σ F' m encLen : ℕ} (hge : 2 * σ + 1 ≤ encLen) :
    σ * (550 * (F' + m + encLen + 1)) + 25 * (σ + 6) + 20 * (encLen + 1) + 250 ≤
      1000 * (σ + 1) * (F' + m + encLen + 1) := by
  have ha : σ * (550 * (F' + m + encLen + 1)) ≤ σ * (1000 * (F' + m + encLen + 1)) :=
    Nat.mul_le_mul_left σ (by wr_omega)
  have hb : 1000 * (σ + 1) * (F' + m + encLen + 1) =
      σ * (1000 * (F' + m + encLen + 1)) + 1000 * (F' + m + encLen + 1) := by ring
  have hc : 25 * (σ + 6) + 20 * (encLen + 1) + 250 ≤ 1000 * (F' + m + encLen + 1) := by wr_omega
  have hd : σ * (550 * (F' + m + encLen + 1)) + 25 * (σ + 6) + 20 * (encLen + 1) + 250 =
      σ * (550 * (F' + m + encLen + 1)) + (25 * (σ + 6) + 20 * (encLen + 1) + 250) := by
    simp only [Nat.add_assoc]
  rw [hb, hd]
  exact Nat.add_le_add ha hc

end

end MinorDecomp.Wall

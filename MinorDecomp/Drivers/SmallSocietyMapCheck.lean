module

public import MinorDecomp.Drivers.SmallSocietyFlags
public import MinorDecomp.Drivers.SmallSocietyOrbits
public import MinorDecomp.Drivers.SmallSocietyFlagConnected
public import MinorDecomp.Drivers.SmallSocietyLabels
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Checking the map of a rendition

Check the three involutions before following their orbits. Then test
the remaining flag relations, sphere characteristic, and node labels.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Check the map and its labels, given the four arrays of the parsed map prefix. -/
wram_def checkedRenditionMap (inv pair connect euler localLabel uniqueLabel : ℕ)
    (a, b, c, d, n, cap, o, e, h) {
  first := inv(a, n)
  if first == 0 { return 0 }
  second := inv(b, n)
  if second == 0 { return 0 }
  third := inv(c, n)
  if third == 0 { return 0 }
  compatible := pair(a, c, n)
  if compatible == 0 { return 0 }
  sphere := euler(a, b, c, n)
  if sphere == 0 { return 0 }
  ranged := localLabel(b, c, d, n, cap)
  if ranged == 0 { return 0 }
  unique := uniqueLabel(b, c, d, n)
  if unique == 0 { return 0 }
  joined := connect(a, b, c, n, o, e, h)
  return joined
}

/-- The cubic orbit tests dominate the time for one map check. -/
def renditionMapCheckCost (n : ℕ) : ℕ :=
  3 * (70 * n + 30) + (85 * n + 30) +
    (3 * (((95 * n + 130) * n + 180) * n + 40) + 100) +
    (120 * n + 30) + (((95 * n + 240) * n + 130) * n + 35) + (420 * n + 240) + 500

/-- The map checker owns the three flag tables, a node label table, and BFS scratch. -/
def checkedRenditionMapSpec (w : ℕ) : Spec (NodeMap × ℕ) where
  pre := fun (M, cap) args => ⨆ (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ) (o : ℕ) (e : ℕ) (h : ℕ),
    ⌜args = [a, b, c, d, M.F, cap, o, e, h] ∧ 0 < M.F ∧
      a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧ c + M.F < 2 ^ w ∧ d + M.F < 2 ^ w ∧
      o + M.F + 1 < 2 ^ w ∧ e + 3 * M.F + 3 < 2 ^ w ∧ h + M.F + M.F < 2 ^ w⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list c (List.ofFn fun i => (M.t2 i).val) *
    Assn.list d (List.ofFn fun i => labCode (M.lab i)) *
    Assn.list o (List.replicate (M.F + 1) 0) *
    Assn.list e (List.replicate (3 * M.F) 0) *
    Assn.tank h (M.F + M.F + 0) * $ (renditionMapCheckCost M.F : ℤ)
  post := fun (M, cap) args r => ⨆ (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ) (o : ℕ) (e : ℕ) (h : ℕ),
    ⌜args = [a, b, c, d, M.F, cap, o, e, h] ∧ r ≤ 1 ∧
      (r = 1 ↔ M.IsValid ∧ M.eulerChar = 2 ∧ ∀ v, M.IsNode v → v < cap)⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list c (List.ofFn fun i => (M.t2 i).val) *
    Assn.list d (List.ofFn fun i => labCode (M.lab i)) *
    Assn.block o (M.F + 1) * Assn.block e (3 * M.F) * Assn.block h M.F * Assn.block (h + M.F) M.F

/-- Reading an involution from its flag table preserves the fixed-point test. -/
theorem flagImages_iff {n : ℕ} (f : Fin n → Fin n) :
    (∀ i < (List.ofFn fun j => (f j).val).length,
      ValidFlagImage (List.ofFn fun j => (f j).val) i) ↔
      Function.Involutive f ∧ ∀ x, f x ≠ x := by
  let xs := List.ofFn fun j => (f j).val
  have hl : xs.length = n := List.length_ofFn
  have get (x : Fin n) : xs.getD x.val 0 = (f x).val := by
    rw [List.getD_eq_getElem _ _ (by rw [hl]; exact x.isLt)]
    simp [xs]
  change (∀ i < xs.length, ValidFlagImage xs i) ↔ _
  constructor
  · intro h
    have hf (x : Fin n) := h x.val (by rw [hl]; exact x.isLt)
    refine ⟨fun x => Fin.ext ?_, fun x he => (hf x).2.1 ?_⟩
    · have he := (hf x).2.2
      rw [get x, get (f x)] at he
      exact he
    · rw [get, he]
  · rintro ⟨hinv, hfix⟩ i hi
    let x : Fin n := ⟨i, hl ▸ hi⟩
    change xs.getD x.val 0 < xs.length ∧ xs.getD x.val 0 ≠ x.val ∧
      xs.getD (xs.getD x.val 0) 0 = x.val
    rw [get x, get (f x), hl]
    exact ⟨(f x).isLt, fun he => hfix x (Fin.ext he), congrArg Fin.val (hinv x)⟩

private theorem flagPair_iff {n : ℕ} (f g : Fin n → Fin n) :
    (∀ i < (List.ofFn fun j => (f j).val).length,
      ValidFlagPair (List.ofFn fun j => (f j).val) (List.ofFn fun j => (g j).val) i) ↔
      ∀ x, f (g x) = g (f x) ∧ f x ≠ g x := by
  let xs := List.ofFn fun j => (f j).val
  let ys := List.ofFn fun j => (g j).val
  have hl : xs.length = n := List.length_ofFn
  have getX (x : Fin n) : xs.getD x.val 0 = (f x).val := by
    rw [List.getD_eq_getElem _ _ (by rw [hl]; exact x.isLt)]
    simp [xs]
  have getY (x : Fin n) : ys.getD x.val 0 = (g x).val := by
    rw [List.getD_eq_getElem _ _ (by simp [ys])]
    simp [ys]
  change (∀ i < xs.length, ValidFlagPair xs ys i) ↔ _
  constructor
  · intro h x
    have he := h x.val (by rw [hl]; exact x.isLt)
    unfold ValidFlagPair at he
    rw [getX x, getY x, getX (g x), getY (f x)] at he
    exact ⟨Fin.ext he.2, fun h => he.1 (congrArg Fin.val h)⟩
  · intro h i hi
    let x : Fin n := ⟨i, hl ▸ hi⟩
    change xs.getD x.val 0 ≠ ys.getD x.val 0 ∧
      xs.getD (ys.getD x.val 0) 0 = ys.getD (xs.getD x.val 0) 0
    rw [getX x, getY x, getX (g x), getY (f x)]
    exact ⟨fun he => (h x).2 (Fin.ext he), congrArg Fin.val (h x).1⟩

/-- A BFS tank can be reused as two ordinary scratch blocks. -/
theorem flagTank_le_blocks (h n : ℕ) :
    Assn.tank h (n + n + 0) ≤ Assn.block h n * Assn.block (h + n) n * Assn.gc := by
  simp only [Assn.tank, Assn.free, Nat.add_zero]
  rw [List.replicate_add, Assn.list_append, List.length_replicate]
  exact Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.list_le_block List.length_replicate)
      (Assn.list_le_block List.length_replicate)) (Assn.credits_le_gc (by positivity))

private theorem renditionMap_conditions (M : NodeMap) (cap : ℕ) (hn : 0 < M.F) :
    (M.IsValid ∧ M.eulerChar = 2 ∧ ∀ v, M.IsNode v → v < cap) ↔
      (Function.Involutive M.t0 ∧ ∀ x, M.t0 x ≠ x) ∧
      (Function.Involutive M.t1 ∧ ∀ x, M.t1 x ≠ x) ∧
      (Function.Involutive M.t2 ∧ ∀ x, M.t2 x ≠ x) ∧
      (∀ x, M.t0 (M.t2 x) = M.t2 (M.t0 x) ∧ M.t0 x ≠ M.t2 x) ∧
      M.eulerChar = 2 ∧ (∀ x, LocalRenditionLabel M cap x) ∧
      (∀ x y v, M.lab x = some v → M.lab y = some v → M.SameVertex x y) ∧
      (∀ x y, Relation.EqvGen M.step x y) := by
  simp only [NodeMap.IsValid, Map.IsClosed, localRenditionLabel_iff, hn, true_and,
    Function.Involutive, forall_and]
  tauto

/-- The map checker meets the validity, Euler characteristic and node range clauses
in the definition of a rendition. -/
theorem checkedRenditionMap_meets {w : ℕ} {p : Program} {f inv pair conn euler localLabel unique : ℕ}
    (hp : p.procs[f]? = some (checkedRenditionMap inv pair conn euler localLabel unique))
    (hInv : Meets w p inv (checkedFlagInvolutionSpec w))
    (hPair : Meets w p pair (checkedFlagPairSpec w))
    (hConn : Meets w p conn (checkedFlagConnectivitySpec w))
    (hEuler : Meets w p euler (checkedSphereEulerSpec w))
    (hLocal : Meets w p localLabel (checkedLocalLabelsSpec w))
    (hUnique : Meets w p unique (checkedUniqueLabelsSpec w)) :
    Meets w p f (checkedRenditionMapSpec w) := by
  sep_enter ⟨M, cap⟩ with hn ha hb hc hd ho he hh
  have hw : 1 < 2 ^ w := by wr_omega
  let as := List.ofFn fun i => (M.t0 i).val
  let bs := List.ofFn fun i => (M.t1 i).val
  let cs := List.ofFn fun i => (M.t2 i).val
  have hla : as.length = M.F := List.length_ofFn
  have hlb : bs.length = M.F := List.length_ofFn
  have hlc : cs.length = M.F := List.length_ofFn
  have hO : (offsets M.F M.flagNeighbors).length = M.F + 1 := length_offsets _ _
  have hE : (targets M.F M.flagNeighbors).length = 3 * M.F := by
    exact (length_targets _ _).trans (flagNeighbors_start_eq M.toMap le_rfl)
  simp only [renditionMapCheckCost]
  sep_step from as with _ hfirst hfirstGood
  rw [flagImages_iff] at hfirstGood
  sep_step
  swap
  sep_step
  have h0 := (hfirstGood.mp (by wr_omega)).1
  sep_step from bs with _ hsecond hsecondGood
  rw [flagImages_iff] at hsecondGood
  sep_step
  swap
  sep_step
  have h1 := (hsecondGood.mp (by wr_omega)).1
  sep_step from cs with _ hthird hthirdGood
  rw [flagImages_iff] at hthirdGood
  sep_step
  swap
  sep_step
  have h2 := (hthirdGood.mp (by wr_omega)).1
  have hrawA := (flagImages_iff (f := M.t0)).mpr (hfirstGood.mp (by wr_omega))
  have hrawC := (flagImages_iff (f := M.t2)).mpr (hthirdGood.mp (by wr_omega))
  sep_step from (as, cs) with _ hpair hpairGood
  rw [flagPair_iff] at hpairGood
  sep_step
  swap
  sep_step
  sep_step from M.toMap with heuler heulerGood
  sep_step
  swap
  sep_step
  sep_step from (M, cap) with hlocal hlocalGood
  sep_step
  swap
  sep_step
  sep_step from M with hunique huniqueGood
  sep_step
  swap
  sep_step
  sep_step from M.toMap with hjoin hjoinGood
  · sep_apply (show Assn.adj o e M.F M.flagNeighbors =
      Assn.list o (offsets M.F M.flagNeighbors) * Assn.list e (targets M.F M.flagNeighbors) from rfl)
    sep_apply Assn.list_le_block (a := o) hO
    sep_apply Assn.list_le_block (a := e) hE
    sep_run
    rw [renditionMap_conditions M cap hn, hjoinGood]
    exact ⟨fun h => ⟨hfirstGood.mp (by wr_omega), hsecondGood.mp (by wr_omega), hthirdGood.mp (by wr_omega),
      hpairGood.mp (by wr_omega), heulerGood.mp (by wr_omega), hlocalGood.mp (by wr_omega),
      huniqueGood.mp (by wr_omega), h⟩, fun h => h.2.2.2.2.2.2.2⟩
  all_goals
    sep_apply Assn.list_le_block (a := o) (List.length_replicate (a := (0 : ℕ)))
    sep_apply Assn.list_le_block (a := e) (List.length_replicate (a := (0 : ℕ)))
    sep_apply flagTank_le_blocks h M.F
    sep_run
  all_goals
    rw [renditionMap_conditions M cap hn]
    refine ⟨fun h => by wr_omega, fun h => False.elim ?_⟩
    first
      | have := hfirstGood.mpr h.1; wr_omega
      | have := hsecondGood.mpr h.2.1; wr_omega
      | have := hthirdGood.mpr h.2.2.1; wr_omega
      | have := hpairGood.mpr h.2.2.2.1; wr_omega
      | have := hlocalGood.mpr h.2.2.2.2.2.1; wr_omega
      | have := huniqueGood.mpr h.2.2.2.2.2.2.1; wr_omega

end MinorDecomp

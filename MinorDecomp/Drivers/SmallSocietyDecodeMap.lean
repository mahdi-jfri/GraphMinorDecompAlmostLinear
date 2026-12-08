module

public import MinorDecomp.Drivers.SmallSocietyMapCheck
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Decoding the flag arrays of a rendition

After the three flag tables pass their range checks, their entries
give functions on the type of flags. Every label word is the encoding
of an optional vertex number.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

private def decodeLabel : ℕ → Option ℕ
  | 0 => none
  | v + 1 => some v

private theorem decodeLabel_code (x : ℕ) : labCode (decodeLabel x) = x := by
  cases x <;> rfl

/-- Bounded flag tables and a label array determine a node map with those arrays. -/
theorem exists_nodeMap_of_tables (n : ℕ) (as bs cs ds : List ℕ)
    (ha : as.length = n) (hb : bs.length = n) (hc : cs.length = n) (hd : ds.length = n)
    (hra : ∀ i < n, as.getD i 0 < n)
    (hrb : ∀ i < n, bs.getD i 0 < n)
    (hrc : ∀ i < n, cs.getD i 0 < n) :
    ∃ M : NodeMap, M.F = n ∧
      (List.ofFn fun i => (M.t0 i).val) = as ∧
      (List.ofFn fun i => (M.t1 i).val) = bs ∧
      (List.ofFn fun i => (M.t2 i).val) = cs ∧
      (List.ofFn fun i => labCode (M.lab i)) = ds := by
  let M : NodeMap :=
    { F := n
      t0 := fun i => ⟨as.getD i 0, hra i i.isLt⟩
      t1 := fun i => ⟨bs.getD i 0, hrb i i.isLt⟩
      t2 := fun i => ⟨cs.getD i 0, hrc i i.isLt⟩
      lab := fun i => decodeLabel (ds.getD i 0) }
  refine ⟨M, rfl, ?_, ?_, ?_, ?_⟩
  all_goals
    apply List.ext_getElem
    · simpa only [List.length_ofFn, M] using (by assumption : _ = n).symm
    · intro i hi hj
      simp only [List.getElem_ofFn, M, decodeLabel_code, List.getD_eq_getElem _ _ hj]

/-- Decode and check four raw flag arrays. The candidate need not contain a map. -/
wram_def checkedRawRenditionMap (inv mapCheck : ℕ) (a, b, c, d, n, cap, o, e, h) {
  if n == 0 { return 0 }
  first := inv(a, n)
  if first == 0 { return 0 }
  second := inv(b, n)
  if second == 0 { return 0 }
  third := inv(c, n)
  if third == 0 { return 0 }
  result := mapCheck(a, b, c, d, n, cap, o, e, h)
  return result
}

/-- These four arrays represent a valid sphere node map of a rendition. -/
def rawRenditionMapValid (n cap : ℕ) (as bs cs ds : List ℕ) : Prop :=
  ∃ M : NodeMap, M.F = n ∧ (List.ofFn fun i => (M.t0 i).val) = as ∧
    (List.ofFn fun i => (M.t1 i).val) = bs ∧ (List.ofFn fun i => (M.t2 i).val) = cs ∧
    (List.ofFn fun i => labCode (M.lab i)) = ds ∧
    M.IsValid ∧ M.eulerChar = 2 ∧ ∀ v, M.IsNode v → v < cap

/-- The raw arrays are read-only, including when an entry is outside the flag range. -/
def checkedRawRenditionMapSpec (w : ℕ) :
    Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (n, cap, as, bs, cs, ds) args =>
    ⨆ (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ) (o : ℕ) (e : ℕ) (h : ℕ),
    ⌜args = [a, b, c, d, n, cap, o, e, h] ∧
      as.length = n ∧ bs.length = n ∧ cs.length = n ∧ ds.length = n ∧
      a + n < 2 ^ w ∧ b + n < 2 ^ w ∧ c + n < 2 ^ w ∧ d + n < 2 ^ w ∧
      o + n + 1 < 2 ^ w ∧ e + 3 * n + 3 < 2 ^ w ∧ h + n + n < 2 ^ w⌝ *
    Assn.list a as * Assn.list b bs * Assn.list c cs * Assn.list d ds *
    Assn.list o (List.replicate (n + 1) 0) * Assn.list e (List.replicate (3 * n) 0) *
    Assn.tank h (n + n + 0) * $ (renditionMapCheckCost n + 210 * n + 330 : ℤ)
  post := fun (n, cap, as, bs, cs, ds) args r =>
    ⨆ (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ) (o : ℕ) (e : ℕ) (h : ℕ),
    ⌜args = [a, b, c, d, n, cap, o, e, h] ∧ r ≤ 1 ∧
      (r = 1 ↔ rawRenditionMapValid n cap as bs cs ds)⌝ *
    Assn.list a as * Assn.list b bs * Assn.list c cs * Assn.list d ds *
    Assn.block o (n + 1) * Assn.block e (3 * n) * Assn.block h n * Assn.block (h + n) n

private theorem raw_map_involutions {n cap : ℕ} {as bs cs ds : List ℕ}
    (h : rawRenditionMapValid n cap as bs cs ds) :
    0 < n ∧ (∀ i < as.length, ValidFlagImage as i) ∧
      (∀ i < bs.length, ValidFlagImage bs i) ∧ (∀ i < cs.length, ValidFlagImage cs i) := by
  obtain ⟨M, hF, rfl, rfl, rfl, rfl, hM, _, _⟩ := h
  have h := hM.1
  refine ⟨hF ▸ h.1, (flagImages_iff (f := M.t0)).mpr ⟨fun x => (h.2.1 x).1, fun x => (h.2.2.1 x).1⟩,
    (flagImages_iff (f := M.t1)).mpr ⟨fun x => (h.2.1 x).2.1, fun x => (h.2.2.1 x).2.1⟩,
    (flagImages_iff (f := M.t2)).mpr ⟨fun x => (h.2.1 x).2.2, fun x => (h.2.2.1 x).2.2⟩⟩

theorem nodeMap_eq_of_tables (M N : NodeMap) (hF : M.F = N.F)
    (h0 : (List.ofFn fun i => (M.t0 i).val) = (List.ofFn fun i => (N.t0 i).val))
    (h1 : (List.ofFn fun i => (M.t1 i).val) = (List.ofFn fun i => (N.t1 i).val))
    (h2 : (List.ofFn fun i => (M.t2 i).val) = (List.ofFn fun i => (N.t2 i).val))
    (hl : (List.ofFn fun i => labCode (M.lab i)) = (List.ofFn fun i => labCode (N.lab i))) :
    M = N := by
  rcases M with ⟨⟨m, a, b, c⟩, lab⟩
  rcases N with ⟨⟨n, a', b', c'⟩, lab'⟩
  change m = n at hF
  subst n
  change List.ofFn (fun i => (a i).val) = List.ofFn (fun i => (a' i).val) at h0
  change List.ofFn (fun i => (b i).val) = List.ofFn (fun i => (b' i).val) at h1
  change List.ofFn (fun i => (c i).val) = List.ofFn (fun i => (c' i).val) at h2
  change List.ofFn (fun i => labCode (lab i)) = List.ofFn (fun i => labCode (lab' i)) at hl
  have he0 : a = a' := funext fun i => Fin.ext (congrFun (List.ofFn_inj.mp h0) i)
  have he1 : b = b' := funext fun i => Fin.ext (congrFun (List.ofFn_inj.mp h1) i)
  have he2 : c = c' := funext fun i => Fin.ext (congrFun (List.ofFn_inj.mp h2) i)
  have hel : lab = lab' := by
    funext i
    have h := congrFun (List.ofFn_inj.mp hl) i
    cases hL : lab i <;> cases hR : lab' i <;> simp_all [labCode]
  subst a' b' c' lab'
  rfl

/-- The raw map checker validates the range before constructing a map on the flag type. -/
theorem checkedRawRenditionMap_meets {w : ℕ} {p : Program} {f inv mapCheck : ℕ}
    (hp : p.procs[f]? = some (checkedRawRenditionMap inv mapCheck))
    (hInv : Meets w p inv (checkedFlagInvolutionSpec w))
    (hMap : Meets w p mapCheck (checkedRenditionMapSpec w)) :
    Meets w p f (checkedRawRenditionMapSpec w) := by
  sep_enter ⟨n, cap, as, bs, cs, ds⟩ with hla hlb hlc hld ha hb hc hd ho he hh
  sep_step
  swap
  sep_step
  have hn : 0 < n := by wr_omega
  sep_step from as with _ hfirst hfirstGood
  sep_step
  swap
  sep_step
  sep_step from bs with _ hsecond hsecondGood
  sep_step
  swap
  sep_step
  sep_step from cs with _ hthird hthirdGood
  sep_step
  swap
  sep_step
  have hra : ∀ i < n, as.getD i 0 < n := by
    intro i hi
    have good := hfirstGood.mp (by wr_omega) i (by wr_omega)
    exact hla ▸ good.1
  have hrb : ∀ i < n, bs.getD i 0 < n := by
    intro i hi
    have good := hsecondGood.mp (by wr_omega) i (by wr_omega)
    exact hlb ▸ good.1
  have hrc : ∀ i < n, cs.getD i 0 < n := by
    intro i hi
    have good := hthirdGood.mp (by wr_omega) i (by wr_omega)
    exact hlc ▸ good.1
  obtain ⟨M, hF, hA, hB, hC, hL⟩ := exists_nodeMap_of_tables n as bs cs ds hla hlb hlc hld hra hrb hrc
  subst hF
  subst as bs cs ds
  sep_step from (M, cap) with hbit hcorrect
  · sep_run
    rw [hcorrect]
    constructor
    · intro hm
      exact ⟨M, rfl, rfl, rfl, rfl, rfl, hm⟩
    · rintro ⟨M', hF, hA, hB, hC, hL, hM'⟩
      have he := nodeMap_eq_of_tables M' M hF hA hB hC hL
      exact he ▸ hM'
  all_goals
    sep_apply Assn.list_le_block (a := o) (List.length_replicate (a := (0 : ℕ)))
    sep_apply Assn.list_le_block (a := e) (List.length_replicate (a := (0 : ℕ)))
    sep_apply flagTank_le_blocks h n
    sep_run
  all_goals
    refine ⟨fun h => by wr_omega, fun h => False.elim ?_⟩
    obtain ⟨hn', ha', hb', hc'⟩ := raw_map_involutions h
    first
      | wr_omega
      | have := hfirstGood.mpr ha'; wr_omega
      | have := hsecondGood.mpr hb'; wr_omega
      | have := hthirdGood.mpr hc'; wr_omega

end MinorDecomp

module

public import MinorDecomp.Dyn.WramWitnessChildLt
public import MinorDecomp.Dyn.WramPrefixData

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Verified Local Witness Automaton Encoding Builders

Implements and verifies the four local encoding helpers used inside `witEval`:
* `witExtendCol`: computes `extendLocalCol ℓ B X π` on `B.sort (· ≤ ·)` and the `v ∈ X` indicator
  array `isX` in `O(B^2 + 1)` time;
* `witRestrictEncode`: computes `hornerEncodeLocalCol ℓ (restrictLocalCol ℓ Y colMap)` in
  `O(B^2 + 1)` time;
* `witBagCode`: computes `(codeBag (bagStateLocal ℓ B X colMap)).1` in `O(B^2 + 1)` time;
* `witFillChain`: fills `pBornVerts` (`(B \ X).sort (· ≤ ·)`) and `pCodes`
  (`(localAttachCodes ℓ numColors vcol B X J_eff colMap).map (·.2.1)`) for both leaf (`arity = 0`,
  `J_eff = graphEdgesFinset (leafBG HB X)`) and internal (`arity ≥ 1`, `J_eff = HB.edges`) nodes
  in `O(B^2 + 1)` time.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso

/-! ## Section 1: Pure `Finset` / `List` Helper Lemmas -/

section LocalMathHelpers

private lemma block_one_pts_wl (p : ℕ) : Assn.block p 1 = ⨆ v : ℕ, (p ↦ v) := by
  simp only [Assn.block]; apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 1
    · match l, hl with | [v], _ => simp; exact le_iSup (fun v' => (p ↦ v')) v
    · simp [hl, Assn.pure_false_mul]
  · rw [iSup_le_iff]; intro v
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [v])

lemma sorted_sdiff_eq_filter (B X : Finset ℕ) :
    (B \ X).sort (· ≤ ·) = (B.sort (· ≤ ·)).filter (fun v => decide (v ∉ X)) := by
  have hperm : ((B \ X).sort (· ≤ ·)).Perm ((B.sort (· ≤ ·)).filter (fun v => decide (v ∉ X))) :=
    (List.perm_ext_iff_of_nodup (Finset.sort_nodup (B \ X) (· ≤ ·))
      ((Finset.sort_nodup B (· ≤ ·)).filter _)).mpr fun v => by
      simp [Finset.mem_sort, Finset.mem_sdiff]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort (B \ X) (· ≤ ·))
    ((Finset.pairwise_sort B (· ≤ ·)).filter _)

lemma count_not_mem_take_eq_natIdxOf {B X : Finset ℕ} {i : ℕ}
    (hi : i < (B.sort (· ≤ ·)).length)
    (hnotX : (B.sort (· ≤ ·))[i]'hi ∉ X) :
    (((B.sort (· ≤ ·)).take i).filter (fun v => decide (v ∉ X))).length =
      natIdxOf ((B.sort (· ≤ ·))[i]'hi) ((B \ X).sort (· ≤ ·)) := by
  rw [sorted_sdiff_eq_filter]
  wr_set xs := B.sort (· ≤ ·)
  have hnd : xs.Nodup := Finset.sort_nodup B (· ≤ ·)
  wr_set v := xs[i]'hi
  have hsplit : xs = xs.take i ++ v :: xs.drop (i + 1) := by
    have h1 := (List.take_append_drop i xs).symm
    rw [List.drop_eq_getElem_cons hi] at h1
    exact h1
  have hv_not_take : v ∉ xs.take i := by
    intro hmem
    obtain ⟨j, hj, hvj⟩ := List.getElem_of_mem hmem
    rw [List.length_take] at hj
    have hj_lt : j < i := by wr_omega
    rw [List.getElem_take] at hvj
    have := (List.Nodup.getElem_inj_iff hnd).mp hvj
    wr_omega
  have hfilt : xs.filter (fun u => decide (u ∉ X)) =
      (xs.take i).filter (fun u => decide (u ∉ X)) ++
      v :: (xs.drop (i + 1)).filter (fun u => decide (u ∉ X)) := by
    conv_lhs => rw [hsplit]
    simp [List.filter_append, List.filter_cons, hnotX]
  rw [hfilt]
  have hidx_app : ∀ (l₁ l₂ : List ℕ), v ∉ l₁ → natIdxOf v (l₁ ++ v :: l₂) = l₁.length := by
    intro l₁ l₂ hv1
    induction l₁ with
    | nil => simp [natIdxOf]
    | cons a as ih =>
      have hne : v ≠ a := fun h => hv1 (h ▸ List.mem_cons_self)
      simp only [List.cons_append, natIdxOf, hne, ↓reduceIte, List.length_cons]
      rw [ih (fun h => hv1 (List.mem_cons_of_mem _ h))]
  rw [hidx_app]
  intro hmem; exact hv_not_take (List.mem_of_mem_filter hmem)

/-- Pure model of `witExtendCol`'s `avail` list (matching `extendLocalCol`'s `avail`). -/
def availColorsList (ℓ : ℕ) (X : Finset ℕ) (π : LocalCol ℓ) : List ℕ :=
  let used : List (Fin (ℓ + 1)) :=
    (List.finRange (ℓ + 1)).filterMap fun i => if i.1 < X.card then some (π i) else none
  ((List.finRange (ℓ + 1)).filter fun c => decide (c ∉ used)).map Fin.val

lemma availColorsList_eq_range_filter (ℓ : ℕ) (X : Finset ℕ) (π : LocalCol ℓ) :
    availColorsList ℓ X π =
      (List.range (ℓ + 1)).filter fun c =>
        decide (∀ j (hj : j < min X.card (ℓ + 1)), (π ⟨j, by wr_omega⟩).1 ≠ c) := by
  unfold availColorsList
  have hr : (List.finRange (ℓ + 1)).map Fin.val = List.range (ℓ + 1) := by
    apply List.ext_getElem (by simp); intro i _ _; simp
  rw [← hr, List.filter_map]
  dsimp only
  congr 1; congr 1
  funext c
  simp only [Function.comp_apply, decide_eq_decide, List.mem_filterMap, List.mem_finRange, true_and,
    not_exists]
  constructor
  · intro h j hj hEq
    have hlt : j < X.card := by wr_omega
    have h1 := h ⟨j, by wr_omega⟩
    simp only [hlt, ↓reduceIte, Option.some.injEq] at h1
    exact h1 (Fin.ext hEq)
  · intro h i
    by_cases hi : i.1 < X.card
    · simp only [hi, ↓reduceIte, Option.some.injEq]
      intro hEq
      exact h i.1 (by wr_omega) (congrArg Fin.val hEq)
    · simp [hi]

lemma extendLocalCol_val_eq {ℓ : ℕ} {B X : Finset ℕ} (hXB : X ⊆ B) (hB : B.card ≤ ℓ + 1)
    (π : LocalCol ℓ) {i : ℕ} (hi : i < (B.sort (· ≤ ·)).length) :
    let v := (B.sort (· ≤ ·))[i]'hi
    (extendLocalCol ℓ B X π v).1 =
      if hvX : v ∈ X then (π ⟨natIdxOf v (X.sort (· ≤ ·)), by
        have hlt := natIdxOf_lt ((Finset.mem_sort (r := (· ≤ ·))).mpr hvX)
        have hX : X.card ≤ ℓ + 1 := le_trans (Finset.card_le_card hXB) hB
        rw [Finset.length_sort] at hlt; wr_omega⟩).1
      else
        let bIdx := (((B.sort (· ≤ ·)).take i).filter (fun u => decide (u ∉ X))).length
        (availColorsList ℓ X π).getD bIdx 0 := by
  intro v
  have hvB : v ∈ B := (Finset.mem_sort _).mp (List.getElem_mem hi)
  by_cases hvX : v ∈ X
  · simp only [hvX, ↓reduceDIte]
    have hX : X.card ≤ ℓ + 1 := le_trans (Finset.card_le_card hXB) hB
    obtain ⟨hlt, heq⟩ := extendLocalCol_mem_X (B := B) (π := π) hX hvX
    rw [heq]
  · simp only [hvX, ↓reduceDIte]
    have hvsd : v ∈ B \ X := Finset.mem_sdiff.mpr ⟨hvB, hvX⟩
    rw [count_not_mem_take_eq_natIdxOf hi hvX]
    unfold extendLocalCol availColorsList
    simp only [hvX, ↓reduceDIte, hvsd]
    wr_set avail : List (Fin (ℓ + 1)) := (List.finRange (ℓ + 1)).filter fun c =>
      decide (c ∉ (List.finRange (ℓ + 1)).filterMap fun j => if j.1 < X.card then some (π j) else none)
    wr_set idx := natIdxOf v ((B \ X).sort (· ≤ ·))
    by_cases hlt : idx < avail.length
    · rw [List.getD_eq_getElem avail _ hlt, List.getD_eq_getElem (avail.map Fin.val) _ (by simpa using hlt)]
      simp
    · rw [List.getD_eq_default avail _ (by wr_omega), List.getD_eq_default (avail.map Fin.val) _ (by simp; wr_omega)]

open Classical in
/-- Sorted edge pairs of `J_eff` match the upper-triangular scan `0 ≤ i < j < lenB` of `HB`! -/
lemma sortedEdgePairs_eq_upperTri {HB : FinGraph} {X : Finset ℕ}
    (hcan : HB.IsCanonical) (hXB : X ⊆ HB.verts) (arity : ℕ) :
    let J_eff := if arity = 0 then graphEdgesFinset (leafBG HB X) else HB.edges
    let bs := HB.verts.sort (· ≤ ·)
    sortedEdgePairs J_eff =
      (List.range bs.length).flatMap fun i =>
        ((List.range bs.length).drop (i + 1)).filterMap fun j =>
          if hi : i < bs.length then
            if hj : j < bs.length then
              let u := bs[i]'hi
              let v := bs[j]'hj
              if HB.toSimpleGraph.Adj u v ∧ (arity > 0 ∨ u ∉ X ∨ v ∉ X) then some (u, v) else none
            else none
          else none := by
  intro J_eff bs
  have hbs_sorted : bs.Pairwise (· < ·) := by
    have h1 : bs.Pairwise (· ≤ ·) := Finset.pairwise_sort HB.verts (· ≤ ·)
    have h2 : bs.Nodup := Finset.sort_nodup HB.verts (· ≤ ·)
    rw [List.pairwise_iff_getElem] at h1 ⊢
    intro i j hi hj hij
    have hle := h1 i j hi hj hij
    have hne : bs[i]'hi ≠ bs[j]'hj := fun h => by
      have := (List.Nodup.getElem_inj_iff h2).mp h; wr_omega
    wr_omega
  have hbs_lt : ∀ {i j : ℕ} (hi : i < bs.length) (hj : j < bs.length), i < j → bs[i]'hi < bs[j]'hj :=
    fun hi hj hij => (List.pairwise_iff_getElem.mp hbs_sorted) _ _ hi hj hij
  wr_set rhs := (List.range bs.length).flatMap fun i =>
        ((List.range bs.length).drop (i + 1)).filterMap fun j =>
          if hi : i < bs.length then
            if hj : j < bs.length then
              let u := bs[i]'hi
              let v := bs[j]'hj
              if HB.toSimpleGraph.Adj u v ∧ (arity > 0 ∨ u ∉ X ∨ v ∉ X) then some (u, v) else none
            else none
          else none
  have hrhs_mem : ∀ p : ℕ × ℕ, p ∈ rhs ↔
      p.1 < p.2 ∧ p.1 ∈ HB.verts ∧ p.2 ∈ HB.verts ∧
      HB.toSimpleGraph.Adj p.1 p.2 ∧ (arity > 0 ∨ p.1 ∉ X ∨ p.2 ∉ X) := by
    intro ⟨u, v⟩
    simp only [rhs, List.mem_flatMap, List.mem_range, List.mem_filterMap]
    constructor
    · rintro ⟨i, hi, j, hj_drop, hopt⟩
      have hj_mem : j ∈ List.range bs.length := List.mem_of_mem_drop hj_drop
      have hj : j < bs.length := List.mem_range.mp hj_mem
      have hij : i < j := by
        obtain ⟨k, hk, hjk⟩ := List.getElem_of_mem hj_drop
        rw [List.getElem_drop, List.getElem_range] at hjk; wr_omega
      simp only [hi, hj, ↓reduceDIte] at hopt
      split_ifs at hopt with hcond
      cases hopt
      exact ⟨hbs_lt hi hj hij, (Finset.mem_sort _).mp (List.getElem_mem hi),
        (Finset.mem_sort _).mp (List.getElem_mem hj), hcond.1, hcond.2⟩
    · rintro ⟨huv, hu, hv, hadj, hok⟩
      have hu_m : u ∈ bs := (Finset.mem_sort _).mpr hu
      have hv_m : v ∈ bs := (Finset.mem_sort _).mpr hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu_m
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv_m
      have hij : i < j := by
        by_contra hge
        rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hge) with hji | rfl
        · have := hbs_lt hj hi hji; wr_omega
        · wr_omega
      refine ⟨i, hi, j, ?_, ?_⟩
      · have hlen_d : j - (i + 1) < ((List.range bs.length).drop (i + 1)).length := by simp; wr_omega
        have heq : ((List.range bs.length).drop (i + 1))[j - (i + 1)]'hlen_d = j := by
          rw [List.getElem_drop, List.getElem_range]; wr_omega
        have hmem_d := List.getElem_mem hlen_d
        rwa [heq] at hmem_d
      · simp only [hi, hj, ↓reduceDIte, hadj, hok, and_self, ↓reduceIte]
  have hlhs_mem : ∀ p : ℕ × ℕ, p ∈ sortedEdgePairs J_eff ↔
      p.1 < p.2 ∧ p.1 ∈ HB.verts ∧ p.2 ∈ HB.verts ∧
      HB.toSimpleGraph.Adj p.1 p.2 ∧ (arity > 0 ∨ p.1 ∉ X ∨ p.2 ∉ X) := by
    intro ⟨u, v⟩
    rw [mem_sortedEdgePairs_iff]
    constructor
    · rintro ⟨e, he, hcanon⟩
      have he_eq : e = s(u, v) := by rw [← sym2_canonEdgePair e, hcanon]
      subst he_eq
      by_cases ha0 : arity = 0
      · simp only [J_eff, ha0, ↓reduceIte, graphEdgesFinset, Finset.mem_filter, Finset.mem_image,
          Finset.mem_product] at he
        obtain ⟨⟨⟨a, b⟩, ⟨haV, hbV⟩, hab_s⟩, hadj_e⟩ := he
        have hadj_uv : HB.toSimpleGraph.Adj u v ∧ ¬ (u ∈ X ∧ v ∈ X) := by
          simpa [SimpleGraph.mem_edgeSet, leafBG] using hadj_e
        have hne : u ≠ v := hadj_uv.1.ne
        have hlt : u < v := by
          rw [canonEdgePair_mk] at hcanon
          have h1 := congrArg Prod.fst hcanon
          have h2 := congrArg Prod.snd hcanon
          dsimp only at h1 h2; wr_omega
        have huV : u ∈ HB.verts := by
          rcases Sym2.eq_iff.mp hab_s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hvV : v ∈ HB.verts := by
          rcases Sym2.eq_iff.mp hab_s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        refine ⟨hlt, huV, hvV, hadj_uv.1, ?_⟩
        by_cases huX : u ∈ X
        · right; right; exact fun hvX => hadj_uv.2 ⟨huX, hvX⟩
        · right; left; exact huX
      · simp only [J_eff, ha0, ↓reduceIte] at he
        have hne : u ≠ v := fun h => (hcan s(u, v) he).1 (by subst h; exact Sym2.mk_isDiag_iff.mpr rfl)
        have huV : u ∈ HB.verts := (hcan s(u, v) he).2 u (Sym2.mem_mk_left u v)
        have hvV : v ∈ HB.verts := (hcan s(u, v) he).2 v (Sym2.mem_mk_right u v)
        have hadj_uv : HB.toSimpleGraph.Adj u v := ⟨hne, huV, hvV, he⟩
        have hlt : u < v := by
          rw [canonEdgePair_mk] at hcanon
          have h1 := congrArg Prod.fst hcanon
          have h2 := congrArg Prod.snd hcanon
          dsimp only at h1 h2; wr_omega
        exact ⟨hlt, huV, hvV, hadj_uv, Or.inl (by wr_omega)⟩
    · rintro ⟨huv, huV, hvV, hadj, hok⟩
      refine ⟨s(u, v), ?_, by rw [canonEdgePair_mk, min_eq_left (le_of_lt huv), max_eq_right (le_of_lt huv)]⟩
      by_cases ha0 : arity = 0
      · simp only [J_eff, ha0, ↓reduceIte, graphEdgesFinset, Finset.mem_filter, Finset.mem_image,
          Finset.mem_product]
        refine ⟨⟨(u, v), ⟨huV, hvV⟩, rfl⟩, ?_⟩
        change HB.toSimpleGraph.Adj u v ∧ ¬ (u ∈ X ∧ v ∈ X)
        refine ⟨hadj, fun ⟨huX, hvX⟩ => ?_⟩
        rcases hok with hpos | hu' | hv'
        · wr_omega
        · exact hu' huX
        · exact hv' hvX
      · simp only [J_eff, ha0, ↓reduceIte]
        exact hadj.2.2.2
  -- Show `rhs` is strictly sorted under `pairLexLe` (hence `Nodup` and sorted)!
  have hrhs_strict : rhs.Pairwise (fun p q => p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun i hi => ?_, ?_⟩
    · have hi' : i < bs.length := List.mem_range.mp hi
      have hpw_drop : ((List.range bs.length).drop (i + 1)).Pairwise (· < ·) :=
        List.pairwise_lt_range.drop
      refine hpw_drop.filterMap _ fun j₁ j₂ hlt12 a ha b hb => ?_
      have hj1 : j₁ < bs.length := by
        by_contra hge; simp only [hi', hge, ↓reduceDIte] at ha; cases ha
      have hj2 : j₂ < bs.length := by
        by_contra hge; simp only [hi', hge, ↓reduceDIte] at hb; cases hb
      simp only [hi', hj1, ↓reduceDIte] at ha
      simp only [hi', hj2, ↓reduceDIte] at hb
      split_ifs at ha
      split_ifs at hb
      cases ha; cases hb
      exact Or.inr ⟨rfl, hbs_lt hj1 hj2 hlt12⟩
    · refine (List.pairwise_lt_range).imp_of_mem fun {i₁ i₂} hi₁ hi₂ hlt12 p hp q hq => ?_
      have hi1 : i₁ < bs.length := List.mem_range.mp hi₁
      have hi2 : i₂ < bs.length := List.mem_range.mp hi₂
      simp only [List.mem_filterMap] at hp hq
      obtain ⟨j₁, _, hopt1⟩ := hp
      obtain ⟨j₂, _, hopt2⟩ := hq
      have hj1 : j₁ < bs.length := by
        by_contra hge; simp only [hi1, hge, ↓reduceDIte] at hopt1; cases hopt1
      have hj2 : j₂ < bs.length := by
        by_contra hge; simp only [hi2, hge, ↓reduceDIte] at hopt2; cases hopt2
      simp only [hi1, hj1, ↓reduceDIte] at hopt1
      simp only [hi2, hj2, ↓reduceDIte] at hopt2
      split_ifs at hopt1
      split_ifs at hopt2
      cases hopt1; cases hopt2
      exact Or.inl (hbs_lt hi1 hi2 hlt12)
  have hrhs_sorted : rhs.Pairwise pairLexLe :=
    hrhs_strict.imp fun h => by rcases h with h1 | ⟨h1, h2⟩; exact Or.inl h1; exact Or.inr ⟨h1, le_of_lt h2⟩
  have hrhs_nodup : rhs.Nodup :=
    hrhs_strict.imp fun h heq => by subst heq; rcases h with h1 | ⟨_, h2⟩ <;> wr_omega
  have hperm : (sortedEdgePairs J_eff).Perm rhs :=
    (List.perm_ext_iff_of_nodup (sortedEdgePairs_nodup J_eff) hrhs_nodup).mpr fun p =>
      (hlhs_mem p).trans (hrhs_mem p).symm
  exact hperm.eq_of_pairwise
    (fun a b _ _ h1 h2 => by
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      unfold pairLexLe at h1 h2
      rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ <;>
        (try wr_omega); exact Prod.ext h1a (le_antisymm h1b h2b))
    (Finset.pairwise_sort _ pairLexLe) hrhs_sorted

end LocalMathHelpers

/-! ## Section 2: Verified `witExtendCol` (`O(B^2 + 1)`) -/

section WramWitExtendCol

/-- Computes `pColBag[i] = (extendLocalCol ℓ B X π bag[i]).1` and `pIsX[i] = 1` iff `bag[i] ∈ X`
for every `i < lenB`. -/
wram_def witExtendCol (idxP : ℕ)
    (pBag, lenB, pAdh, kX, pPi, B, pUsed, pAvail, pColBag, pIsX) {
  i := 0
  while i < B {
    mem[pUsed + i] := 0
    i := i + 1
  }
  j := 0
  while j < kX {
    c := mem[pPi + j]
    mem[pUsed + c] := 1
    j := j + 1
  }
  na := 0
  c := 0
  while c < B {
    u := mem[pUsed + c]
    if u == 0 {
      mem[pAvail + na] := c
      na := na + 1
    }
    c := c + 1
  }
  bornIdx := 0
  i := 0
  while i < lenB {
    v := mem[pBag + i]
    pos := idxP(pAdh, kX, v)
    if pos < kX {
      mem[pIsX + i] := 1
      u := mem[pPi + pos]
      mem[pColBag + i] := u
    } else {
      mem[pIsX + i] := 0
      if bornIdx < na {
        u := mem[pAvail + bornIdx]
        mem[pColBag + i] := u
      } else {
        mem[pColBag + i] := 0
      }
      bornIdx := bornIdx + 1
    }
    i := i + 1
  }
  return 0
}

structure WitExtendColIn where
  ℓ : ℕ
  B_bag : Finset ℕ
  X : Finset ℕ
  π : LocalCol ℓ

def witExtendColSpec (ws : ℕ) : Spec WitExtendColIn where
  pre := fun d args =>
    ⨆ (pBag : ℕ) (pAdh : ℕ) (pPi : ℕ) (pUsed : ℕ) (pAvail : ℕ) (pColBag : ℕ) (pIsX : ℕ),
      let B := d.ℓ + 1
      ⌜args = [pBag, d.B_bag.card, pAdh, d.X.card, pPi, B, pUsed, pAvail, pColBag, pIsX] ∧
        d.X ⊆ d.B_bag ∧ d.B_bag.card ≤ B ∧ B + 16 < 2 ^ ws⌝ *
      Assn.list pBag (d.B_bag.sort (· ≤ ·)) *
      Assn.list pAdh (d.X.sort (· ≤ ·)) *
      Assn.list pPi (localColDigits d.ℓ d.π) *
      Assn.block pUsed B *
      Assn.block pAvail B *
      Assn.block pColBag d.B_bag.card *
      Assn.block pIsX d.B_bag.card
  post := fun d args o =>
    ⨆ (pBag : ℕ) (pAdh : ℕ) (pPi : ℕ) (pUsed : ℕ) (pAvail : ℕ) (pColBag : ℕ) (pIsX : ℕ),
      let B := d.ℓ + 1
      ⌜args = [pBag, d.B_bag.card, pAdh, d.X.card, pPi, B, pUsed, pAvail, pColBag, pIsX] ∧
        o = 0⌝ *
      Assn.list pBag (d.B_bag.sort (· ≤ ·)) *
      Assn.list pAdh (d.X.sort (· ≤ ·)) *
      Assn.list pPi (localColDigits d.ℓ d.π) *
      Assn.block pUsed B *
      Assn.block pAvail B *
      Assn.list pColBag ((d.B_bag.sort (· ≤ ·)).map fun v => (extendLocalCol d.ℓ d.B_bag d.X d.π v).1) *
      Assn.list pIsX ((d.B_bag.sort (· ≤ ·)).map fun v => if v ∈ d.X then 1 else 0)

set_option maxHeartbeats 1200000 in
theorem witExtendCol_meets {ws : ℕ} {prog : Program} {f idxP : ℕ}
    (hp_proc : prog.procs[f]? = some (witExtendCol idxP))
    (hidx : Meets ws prog idxP ((witIdxInSortedSpec ws).withCost fun (xs, _) _ => 45 * xs.length + 25)) :
    Meets ws prog f ((witExtendColSpec ws).withCost fun d _ =>
      120 * (d.ℓ + 1) * (d.ℓ + 1) + 400 * (d.ℓ + 1) + 200) := by
  sep_enter d with hXB hBcard hB_ws
  sep_apply (show Assn.block pUsed (d.ℓ + 1) = ⨆ lU : List ℕ, ⌜lU.length = d.ℓ + 1⌝ * Assn.list pUsed lU from rfl)
  sep_apply (show Assn.block pAvail (d.ℓ + 1) = ⨆ lAv : List ℕ, ⌜lAv.length = d.ℓ + 1⌝ * Assn.list pAvail lAv from rfl)
  sep_apply (show Assn.block pColBag d.B_bag.card = ⨆ lCB : List ℕ, ⌜lCB.length = d.B_bag.card⌝ * Assn.list pColBag lCB from rfl)
  sep_apply (show Assn.block pIsX d.B_bag.card = ⨆ lIX : List ℕ, ⌜lIX.length = d.B_bag.card⌝ * Assn.list pIsX lIX from rfl)
  sep_words
  rcases d with ⟨ℓ, B_bag, X, π⟩
  dsimp only at hXB hBcard hB_ws h h_1 h_2 h_3 ⊢
  wr_set B := ℓ + 1
  wr_set bs := B_bag.sort (· ≤ ·)
  wr_set xs := X.sort (· ≤ ·)
  wr_set piL := localColDigits ℓ π
  have hXcard : X.card ≤ B := le_trans (Finset.card_le_card hXB) hBcard
  have hbs_len : bs.length = B_bag.card := Finset.length_sort _
  have hxs_len : xs.length = X.card := Finset.length_sort _
  have hpi_len : piL.length = B := localColDigits_length ℓ π
  have hpB_end : 0 < B_bag.card → pBag + B_bag.card ≤ 2 ^ ws := fun hpos => by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpA_end : 0 < X.card → pAdh + X.card ≤ 2 ^ ws := fun hpos => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpP_end : pPi + B ≤ 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpU_end : pUsed + B ≤ 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpAv_end : pAvail + B ≤ 2 ^ ws := by
    have := hwords_5 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpC_end : 0 < B_bag.card → pColBag + B_bag.card ≤ 2 ^ ws := fun hpos => by
    have := hwords_6 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpI_end : 0 < B_bag.card → pIsX + B_bag.card ≤ 2 ^ ws := fun hpos => by
    have := hwords_7 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pUsed) h)
  sep_apply (Assn.list_le_block (a := pAvail) h_1)
  sep_apply (Assn.list_le_block (a := pColBag) h_2)
  sep_apply (Assn.list_le_block (a := pIsX) h_3)
  have h1 : 1 < 2 ^ ws := by wr_omega
  -- Loop 1: zero `pUsed[0..B)`
  sep_step -- i := 0
  sep_apply (show Assn.block pUsed B = Assn.list pUsed (List.replicate 0 0) * Assn.block (pUsed + 0) (B - 0) by
    simp)
  sep_while (fun k : ℕ =>
    (⟨[pBag, B_bag.card, pAdh, X.card, pPi, B, pUsed, pAvail, pColBag, pIsX, k, 0, 0, 0, 0, 0, 0, 0],
      k ≤ B,
      45 * (B - k) + 120 * (ℓ + 1) * (ℓ + 1) + 340 * (ℓ + 1) + 160,
      [Assn.list pBag bs, Assn.list pAdh xs, Assn.list pPi piL,
       Assn.list pUsed (List.replicate k 0), Assn.block (pUsed + k) (B - k),
       Assn.block pAvail B, Assn.block pColBag B_bag.card, Assn.block pIsX B_bag.card]⟩ : SInv))
    (fun k => B - k)
    from 0 with k
  · have hk_lt : k < B := by wr_omega
    have hsplit : Assn.block (pUsed + k) (B - k) = Assn.block (pUsed + k) 1 * Assn.block (pUsed + (k + 1)) (B - (k + 1)) := by
      conv_rhs => rw [show pUsed + (k + 1) = pUsed + k + 1 by wr_omega, ← Assn.block_add]
      congr 1; wr_omega
    sep_apply hsplit
    sep_apply (block_one_pts_wl (pUsed + k))
    sep_step -- mem[pUsed + i] := 0
    sep_apply (show Assn.list pUsed (List.replicate k 0) * ((pUsed + k) ↦ 0) =
        Assn.list pUsed (List.replicate (k + 1) 0) by
      rw [List.replicate_succ', Assn.list_append, List.length_replicate, Assn.list_cons, Assn.list_nil, mul_one])
    sep_step -- i := i + 1
  · have hkB : k = B := by wr_omega
    subst hkB
    sep_apply (show Assn.block (pUsed + B) (B - B) = 1 by rw [Nat.sub_self]; exact Assn.block_zero _)
    -- Loop 2: mark used colors `pUsed[pi[j]] := 1` for `j < X.card`
    let usedAt : ℕ → List ℕ := fun m =>
      (List.range B).map fun c => if ∃ j, j < m ∧ ∃ (hj : j < B), (π ⟨j, hj⟩).1 = c then 1 else 0
    have hused0 : List.replicate B 0 = usedAt 0 := by
      apply List.ext_getElem (by simp [usedAt])
      intro i hi1 hi2; simp [usedAt]
    sep_apply (show Assn.list pUsed (List.replicate B 0) = Assn.list pUsed (usedAt 0) by rw [hused0])
    sep_step -- j := 0
    sep_while (fun st : ℕ × ℕ =>
      let m := st.1
      (⟨[pBag, B_bag.card, pAdh, X.card, pPi, B, pUsed, pAvail, pColBag, pIsX, B, m, st.2, 0, 0, 0, 0, 0],
        m ≤ X.card,
        55 * (X.card - m) + 120 * (ℓ + 1) * (ℓ + 1) + 270 * (ℓ + 1) + 140,
        [Assn.list pBag bs, Assn.list pAdh xs, Assn.list pPi piL,
         Assn.list pUsed (usedAt m),
         Assn.block pAvail B, Assn.block pColBag B_bag.card, Assn.block pIsX B_bag.card]⟩ : SInv))
      (fun st => X.card - st.1)
      from (0, 0) with st
    · rcases st with ⟨m, _⟩
      dsimp only at hinv_1 hcond_1 ⊢
      have hm_lt : m < X.card := by wr_omega
      have hm_B : m < B := by wr_omega
      have hget_pi : piL[m]'(by rw [hpi_len]; exact hm_B) = (π ⟨m, hm_B⟩).1 := by
        simp [piL, localColDigits]
      have hc_lt : piL[m]'(by rw [hpi_len]; exact hm_B) < B := by
        rw [hget_pi]; exact (π ⟨m, hm_B⟩).2
      have hulen : (usedAt m).length = B := by simp [usedAt]
      sep_step -- c := mem[pPi + j]
      sep_step -- mem[pUsed + c] := 1
      have hset_used : (usedAt m).set (piL[m]'(by rw [hpi_len]; exact hm_B)) 1 = usedAt (m + 1) := by
        apply List.ext_getElem (by simp [usedAt])
        intro i hi1 hi2
        rw [List.getElem_set]
        simp only [usedAt, List.getElem_map, List.getElem_range]
        by_cases heq : piL[m]'(by rw [hpi_len]; exact hm_B) = i
        · have hex : ∃ j, j < m + 1 ∧ ∃ (hj : j < B), (π ⟨j, hj⟩).1 = i :=
            ⟨m, by wr_omega, hm_B, by rw [← hget_pi, heq]⟩
          simp only [heq, hex, ↓reduceIte]
        · simp only [heq, ↓reduceIte]
          have hiff : (∃ j, j < m ∧ ∃ (hj : j < B), (π ⟨j, hj⟩).1 = i) ↔
              (∃ j, j < m + 1 ∧ ∃ (hj : j < B), (π ⟨j, hj⟩).1 = i) := by
            constructor
            · rintro ⟨j, hj, hjB, hjeq⟩; exact ⟨j, by wr_omega, hjB, hjeq⟩
            · rintro ⟨j, hj, hjB, hjeq⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | rfl
              · exact ⟨j, hjm, hjB, hjeq⟩
              · exact absurd (hget_pi.trans hjeq) heq
          simp only [hiff]
      sep_apply (show Assn.list pUsed ((usedAt m).set (piL[m]'(by rw [hpi_len]; exact hm_B)) 1) =
          Assn.list pUsed (usedAt (m + 1)) by rw [hset_used])
      sep_step -- j := j + 1
    · rcases st with ⟨m, _⟩
      dsimp only at hinv_1 hcond_1 ⊢
      have hm_eq : m = X.card := by wr_omega
      subst hm_eq
      -- Loop 3: collect available colors `availAt c = (List.range c).filter (unused)`
      let availAt : ℕ → List ℕ := fun t =>
        (List.range t).filter fun c => decide (∀ j (hj : j < X.card), (π ⟨j, by wr_omega⟩).1 ≠ c)
      have hav_len_le : ∀ t ≤ B, (availAt t).length ≤ t := fun t _ =>
        le_trans (List.length_filter_le _ _) (by simp)
      have hav_B : availAt B = availColorsList ℓ X π := by
        rw [availColorsList_eq_range_filter]
        simp only [availAt, B, Nat.min_eq_left hXcard]
      sep_step -- na := 0
      sep_step -- c := 0
      sep_apply (show Assn.block pAvail B =
          Assn.list pAvail (availAt 0) * Assn.block (pAvail + (availAt 0).length) (B - (availAt 0).length) by
        simp [availAt])
      sep_while (fun st3 : ℕ × ℕ =>
        let t := st3.1
        let av := availAt t
        (⟨[pBag, B_bag.card, pAdh, X.card, pPi, B, pUsed, pAvail, pColBag, pIsX,
            B, X.card, t, av.length, st3.2, 0, 0, 0],
          t ≤ B,
          65 * (B - t) + 120 * (ℓ + 1) * (ℓ + 1) + 180 * (ℓ + 1) + 100,
          [Assn.list pBag bs, Assn.list pAdh xs, Assn.list pPi piL,
           Assn.list pUsed (usedAt X.card),
           Assn.list pAvail av, Assn.block (pAvail + av.length) (B - av.length),
           Assn.block pColBag B_bag.card, Assn.block pIsX B_bag.card]⟩ : SInv))
        (fun st3 => B - st3.1)
        from (0, 0) with st3
      · rcases st3 with ⟨t, _⟩
        dsimp only at hinv_2 hcond_2 ⊢
        have ht_lt : t < B := by wr_omega
        have hav_le : (availAt t).length ≤ t := hav_len_le t hinv_2
        have hulen : (usedAt X.card).length = B := by simp [usedAt]
        have hu_get : (usedAt X.card)[t]'(by rw [hulen]; exact ht_lt) =
            if ∃ j, j < X.card ∧ ∃ (hj : j < B), (π ⟨j, hj⟩).1 = t then 1 else 0 := by
          simp [usedAt]
        sep_step -- u := mem[pUsed + c]
        sep_step -- if u == 0
        · have hall : ∀ j (hj : j < X.card), (π ⟨j, by wr_omega⟩).1 ≠ t := by
            intro j hj hEq
            have h1 : (usedAt X.card)[t]'(by rw [hulen]; exact ht_lt) = 1 := by
              rw [hu_get]; exact ite_eq_left_iff.mpr (fun h => absurd ⟨j, hj, by wr_omega, hEq⟩ h)
            wr_omega
          have hd : decide (∀ j (hj : j < X.card), (π ⟨j, by wr_omega⟩).1 ≠ t) = true := decide_eq_true hall
          have hav_succ : availAt (t + 1) = availAt t ++ [t] := by
            simp only [availAt, List.range_succ, List.filter_append, List.filter_cons,
              List.filter_nil, hd, ↓reduceIte]
          have hsplit : Assn.block (pAvail + (availAt t).length) (B - (availAt t).length) =
              Assn.block (pAvail + (availAt t).length) 1 *
              Assn.block (pAvail + (availAt t).length + 1) (B - ((availAt t).length + 1)) := by
            conv_rhs => rw [← Assn.block_add]
            congr 1; wr_omega
          sep_apply hsplit
          sep_apply (block_one_pts_wl (pAvail + (availAt t).length))
          sep_step; sep_step; sep_step -- seq_assoc, mem[pAvail + na] := c, na := na + 1
          have hna_eq : na = (availAt (t + 1)).length := by
            rw [hna, hav_succ]; simp
          subst hna_eq
          sep_apply (show Assn.list pAvail (availAt t) * ((pAvail + (availAt t).length) ↦ t) =
              Assn.list pAvail (availAt (t + 1)) by
            rw [hav_succ, Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one])
          sep_apply (show Assn.block (pAvail + (availAt t).length + 1) (B - ((availAt t).length + 1)) =
              Assn.block (pAvail + (availAt (t + 1)).length) (B - (availAt (t + 1)).length) by
            rw [hav_succ]; simp [Nat.add_assoc])
          sep_step -- c := c + 1
        · have hnotall : ¬ ∀ j (hj : j < X.card), (π ⟨j, by wr_omega⟩).1 ≠ t := by
            intro hall
            have h0 : (usedAt X.card)[t]'(by rw [hulen]; exact ht_lt) = 0 := by
              rw [hu_get, ite_eq_right_iff.mpr (by rintro ⟨j, hj, _, hEq⟩; exact absurd hEq (hall j hj))]
            wr_omega
          have hd : decide (∀ j (hj : j < X.card), (π ⟨j, by wr_omega⟩).1 ≠ t) = false := decide_eq_false hnotall
          have hav_succ : availAt (t + 1) = availAt t := by
            simp [availAt, List.range_succ, hd]
          sep_step -- skip
          sep_apply (show Assn.list pAvail (availAt t) = Assn.list pAvail (availAt (t + 1)) by rw [hav_succ])
          sep_apply (show Assn.block (pAvail + (availAt t).length) (B - (availAt t).length) =
              Assn.block (pAvail + (availAt (t + 1)).length) (B - (availAt (t + 1)).length) by rw [hav_succ])
          sep_step -- c := c + 1
      · rcases st3 with ⟨t, uVal⟩
        dsimp only at hinv_2 hcond_2 ⊢
        have ht_eq : t = B := by wr_omega
        subst ht_eq
        -- Loop 4: fill `pColBag[0..lenB)` and `pIsX[0..lenB)`
        let colPre : ℕ → List ℕ := fun k => (bs.take k).map fun v => (extendLocalCol ℓ B_bag X π v).1
        let isXPre : ℕ → List ℕ := fun k => (bs.take k).map fun v => if v ∈ X then 1 else 0
        let bornCnt : ℕ → ℕ := fun k => ((bs.take k).filter (fun v => decide (v ∉ X))).length
        sep_step -- bornIdx := 0
        sep_step -- i := 0
        sep_apply (show Assn.block pColBag B_bag.card =
            Assn.list pColBag (colPre 0) * Assn.block (pColBag + 0) (B_bag.card - 0) by simp [colPre])
        sep_apply (show Assn.block pIsX B_bag.card =
            Assn.list pIsX (isXPre 0) * Assn.block (pIsX + 0) (B_bag.card - 0) by simp [isXPre])
        have hcost4 : ((45 * (X.card : ℤ) + 120) * ((B_bag.card : ℤ) - (0 : ℕ)) + 40) ≤
            120 * ((ℓ : ℤ) + 1) * ((ℓ : ℤ) + 1) + 180 * ((ℓ : ℤ) + 1) + 80 := by
          have h1' : (X.card : ℤ) ≤ (ℓ : ℤ) + 1 := by exact_mod_cast hXcard
          have h2' : (B_bag.card : ℤ) ≤ (ℓ : ℤ) + 1 := by exact_mod_cast hBcard
          wr_nlinarith
        sep_while (fun st4 : ℕ × ℕ × ℕ × ℕ =>
          let k := st4.1
          (⟨[pBag, B_bag.card, pAdh, X.card, pPi, B, pUsed, pAvail, pColBag, pIsX,
              k, X.card, B, (availAt B).length, st4.2.1, bornCnt k, st4.2.2.1, st4.2.2.2],
            k ≤ B_bag.card,
            (45 * X.card + 120) * (B_bag.card - k) + 40,
            [Assn.list pBag bs, Assn.list pAdh xs, Assn.list pPi piL,
             Assn.list pUsed (usedAt X.card),
             Assn.list pAvail (availAt B), Assn.block (pAvail + (availAt B).length) (B - (availAt B).length),
             Assn.list pColBag (colPre k), Assn.block (pColBag + k) (B_bag.card - k),
             Assn.list pIsX (isXPre k), Assn.block (pIsX + k) (B_bag.card - k)]⟩ : SInv))
          (fun st4 => B_bag.card - st4.1)
          from (0, uVal, 0, 0) with st4
        · rcases st4 with ⟨k, _, _, _⟩
          dsimp only at hinv_3 hcond_3 ⊢
          have hk_lt : k < B_bag.card := by wr_omega
          have hk_bs : k < bs.length := by rw [hbs_len]; exact hk_lt
          have hstep_z : ((45 * (X.card : ℤ) + 120) * ((B_bag.card : ℤ) - (k : ℤ))) -
              ((45 * (X.card : ℤ) + 120) * ((B_bag.card : ℤ) - ((k + 1 : ℕ) : ℤ))) =
              45 * (X.card : ℤ) + 120 := by push_cast; ring
          wr_set v := bs[k]'hk_bs
          have hbc_le : bornCnt k ≤ k := le_trans (List.length_filter_le _ _) (by simp)
          have htake_succ : bs.take (k + 1) = bs.take k ++ [v] := List.take_succ_eq_append_getElem hk_bs
          have hcol_len : (colPre k).length = k := by simp [colPre, hbs_len]; wr_omega
          have hisX_len : (isXPre k).length = k := by simp [isXPre, hbs_len]; wr_omega
          have hsplitC : Assn.block (pColBag + k) (B_bag.card - k) =
              Assn.block (pColBag + k) 1 * Assn.block (pColBag + (k + 1)) (B_bag.card - (k + 1)) := by
            conv_rhs => rw [show pColBag + (k + 1) = pColBag + k + 1 by wr_omega, ← Assn.block_add]
            congr 1; wr_omega
          have hsplitI : Assn.block (pIsX + k) (B_bag.card - k) =
              Assn.block (pIsX + k) 1 * Assn.block (pIsX + (k + 1)) (B_bag.card - (k + 1)) := by
            conv_rhs => rw [show pIsX + (k + 1) = pIsX + k + 1 by wr_omega, ← Assn.block_add]
            congr 1; wr_omega
          sep_apply hsplitC; sep_apply (block_one_pts_wl (pColBag + k))
          sep_apply hsplitI; sep_apply (block_one_pts_wl (pIsX + k))
          sep_step -- v := mem[pBag + i]
          sep_step from (xs, v)
          have hmem_iff : v ∈ xs ↔ v ∈ X := Finset.mem_sort _
          sep_step -- if pos < kX
          · have hvX : v ∈ X := by
              by_contra hnot
              have hnot' : v ∉ xs := fun h => hnot (hmem_iff.mp h)
              rw [hpos] at hcond_4
              simp only [hnot', ↓reduceIte] at hcond_4
              wr_omega
            have hvxs : v ∈ xs := hmem_iff.mpr hvX
            have hpos_eq : pos = natIdxOf v xs := by rw [hpos]; simp [hvxs]
            have hidx_lt : natIdxOf v xs < X.card := by
              rw [← hxs_len]; exact natIdxOf_lt hvxs
            have hval_eq : piL[pos]'(by rw [hpi_len]; wr_omega) =
                (extendLocalCol ℓ B_bag X π v).1 := by
              have hex := extendLocalCol_val_eq hXB hBcard π hk_bs
              have hvX' : (B_bag.sort (· ≤ ·))[k]'hk_bs ∈ X := hvX
              simp only [hvX', ↓reduceDIte] at hex
              change (extendLocalCol ℓ B_bag X π v).1 = _ at hex
              rw [hex]
              simp only [hpos_eq, piL, localColDigits, List.getElem_map, List.getElem_finRange]
              rfl
            have hbc_next : bornCnt (k + 1) = bornCnt k := by
              simp [bornCnt, htake_succ, List.filter_append, hvX]
            sep_step; sep_step; sep_step; sep_step; sep_step -- seq_assoc, mem[pIsX + i] := 1, seq_assoc, u := mem[pPi + pos], mem[pColBag + i] := u
            sep_apply (show Assn.list pColBag (colPre k) * ((pColBag + k) ↦ piL[pos]'(by rw [hpi_len]; wr_omega)) =
                Assn.list pColBag (colPre (k + 1)) by
              rw [hval_eq]; simp only [colPre, htake_succ, List.map_append, List.map_singleton]
              rw [Assn.list_append, hcol_len, Assn.list_cons, Assn.list_nil, mul_one])
            sep_apply (show Assn.list pIsX (isXPre k) * ((pIsX + k) ↦ 1) =
                Assn.list pIsX (isXPre (k + 1)) by
              simp only [isXPre, htake_succ, List.map_append, List.map_singleton, hvX, ↓reduceIte]
              rw [Assn.list_append, hisX_len, Assn.list_cons, Assn.list_nil, mul_one])
            sep_step -- i := i + 1
          · have hvX : v ∉ X := by
              intro hmem
              have hvxs : v ∈ xs := hmem_iff.mpr hmem
              have hlt := natIdxOf_lt hvxs
              rw [hpos] at hcond_4
              simp only [hvxs, ↓reduceIte] at hcond_4
              wr_omega
            have hbc_next : bornCnt (k + 1) = bornCnt k + 1 := by
              simp [bornCnt, htake_succ, List.filter_append, hvX]
            sep_step; sep_step; sep_step; sep_step -- seq_assoc, mem[pIsX + i] := 0, seq_assoc, if bornIdx < na
            · have hval_eq : (availAt B)[bornCnt k]'hcond_5 = (extendLocalCol ℓ B_bag X π v).1 := by
                have hex := extendLocalCol_val_eq hXB hBcard π hk_bs
                have hvX' : (B_bag.sort (· ≤ ·))[k]'hk_bs ∉ X := hvX
                simp only [hvX', ↓reduceDIte] at hex
                change (extendLocalCol ℓ B_bag X π v).1 = _ at hex
                rw [hex, ← hav_B]
                exact (List.getD_eq_getElem (availAt B) 0 hcond_5).symm
              sep_step; sep_step; sep_step; sep_step -- seq_assoc, u := mem[pAvail + bornIdx], mem[pColBag + i] := u, bornIdx := bornIdx + 1
              sep_apply (show Assn.list pColBag (colPre k) * ((pColBag + k) ↦ (availAt B)[bornCnt k]'hcond_5) =
                  Assn.list pColBag (colPre (k + 1)) by
                rw [hval_eq]; simp only [colPre, htake_succ, List.map_append, List.map_singleton]
                rw [Assn.list_append, hcol_len, Assn.list_cons, Assn.list_nil, mul_one])
              sep_apply (show Assn.list pIsX (isXPre k) * ((pIsX + k) ↦ 0) =
                  Assn.list pIsX (isXPre (k + 1)) by
                simp only [isXPre, htake_succ, List.map_append, List.map_singleton, hvX, ↓reduceIte]
                rw [Assn.list_append, hisX_len, Assn.list_cons, Assn.list_nil, mul_one])
              sep_step -- i := i + 1
            · have hval_eq : 0 = (extendLocalCol ℓ B_bag X π v).1 := by
                have hex := extendLocalCol_val_eq hXB hBcard π hk_bs
                have hvX' : (B_bag.sort (· ≤ ·))[k]'hk_bs ∉ X := hvX
                simp only [hvX', ↓reduceDIte] at hex
                change (extendLocalCol ℓ B_bag X π v).1 = _ at hex
                rw [hex, ← hav_B]
                exact (List.getD_eq_default (availAt B) 0 (by wr_omega)).symm
              sep_step -- mem[pColBag + i] := 0
              sep_step -- bornIdx := bornIdx + 1
              sep_apply (show Assn.list pColBag (colPre k) * ((pColBag + k) ↦ 0) =
                  Assn.list pColBag (colPre (k + 1)) by
                rw [hval_eq]; simp only [colPre, htake_succ, List.map_append, List.map_singleton]
                rw [Assn.list_append, hcol_len, Assn.list_cons, Assn.list_nil, mul_one])
              sep_apply (show Assn.list pIsX (isXPre k) * ((pIsX + k) ↦ 0) =
                  Assn.list pIsX (isXPre (k + 1)) by
                simp only [isXPre, htake_succ, List.map_append, List.map_singleton, hvX, ↓reduceIte]
                rw [Assn.list_append, hisX_len, Assn.list_cons, Assn.list_nil, mul_one])
              sep_step -- i := i + 1
        · rcases st4 with ⟨k, _, _, _⟩
          dsimp only at hinv_3 hcond_3 ⊢
          have hk_eq : k = B_bag.card := by wr_omega
          subst hk_eq
          sep_apply (show Assn.block (pColBag + B_bag.card) (B_bag.card - B_bag.card) = 1 by
            rw [Nat.sub_self]; exact Assn.block_zero _)
          sep_apply (show Assn.block (pIsX + B_bag.card) (B_bag.card - B_bag.card) = 1 by
            rw [Nat.sub_self]; exact Assn.block_zero _)
          sep_apply (show Assn.list pUsed (usedAt X.card) ≤ Assn.block pUsed B by
            exact Assn.list_le_block (a := pUsed) (l := usedAt X.card) (by simp [usedAt]))
          sep_apply (Assn.list_le_block (a := pAvail) (l := availAt B) rfl)
          sep_apply (show Assn.block pAvail (availAt B).length *
              Assn.block (pAvail + (availAt B).length) (B - (availAt B).length) = Assn.block pAvail B by
            rw [← Assn.block_add]; congr 1; have := hav_len_le B le_rfl; wr_omega)
          sep_apply (show Assn.list pColBag (colPre B_bag.card) =
              Assn.list pColBag (bs.map fun v => (extendLocalCol ℓ B_bag X π v).1) by
            simp only [colPre, ← hbs_len, List.take_length])
          sep_apply (show Assn.list pIsX (isXPre B_bag.card) =
              Assn.list pIsX (bs.map fun v => if v ∈ X then 1 else 0) by
            simp only [isXPre, ← hbs_len, List.take_length])
          sep_step -- return 0

end WramWitExtendCol

end MinorDecomp.Dyn

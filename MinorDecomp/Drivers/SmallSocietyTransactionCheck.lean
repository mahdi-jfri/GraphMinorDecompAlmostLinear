module

public import MinorDecomp.Drivers.SmallSocietyCrooked
public import MinorDecomp.Drivers.SmallSocietyTransactionSegments
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Checking a decoded crooked transaction

The path list reader has already checked the layout. Check the paths,
disjointness, the existence of the two segments, and crookedness.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- The four component checks read the candidate and share the endpoint arrays. -/
wram_def checkedDecodedCrooked (proper collect vertices segments positions crooked : ℕ)
    (ea, m, cap, sites, ns, a, n, k, v, e, d, ctx, tmp, need) {
  pathsOK := proper(ea, m, sites, ns, cap, a, n, k)
  used := collect(a, n, k, v, e)
  distinct := vertices(v, used, cap)
  mem[ctx] := sites
  mem[ctx + 1] := ns
  mem[ctx + 2] := e
  mem[ctx + 3] := k
  covered := segments(ctx, tmp)
  endsLen := k + k
  written := positions(sites, ns, e, endsLen, d)
  bent := crooked(d, endsLen, k)
  if need == 0 { bent := 1 }
  return pathsOK * distinct * covered * bent
}

/-- Sum of the component budgets in terms of the array lengths. -/
def decodedCrookedBudget (n nv k ns en : ℕ) : ℕ :=
  (pathListRoundCost n ns + 15) * k + 40 +
    ((17 * n + 550) * k + 50) +
    ((20 * nv + 100) * nv + 20) +
    ((segmentPairCost ns k + 250 + 70 * 4 + 160) * (ns + 1) ^ 4 + 150) +
    ((20 * ns + 120) * en + 40) +
    ((220 * en + 200) * k + 40) + 500

/-- The budget of checking one decoded crooked transaction. -/
def decodedCrookedCost (S : Society) (T : Transaction) : ℕ :=
  decodedCrookedBudget (T.paths.flatMap Path.encode).length (T.paths.flatMap Path.verts).length
    T.paths.length S.sites.length T.ends.length

/-- Enlarging the scratch and candidate lengths only increases this credit bound. -/
theorem decodedCrookedBudget_le {n nv k ns en b : ℕ}
    (hn : n ≤ b) (hv : nv ≤ b) (he : en ≤ b) :
    decodedCrookedBudget n nv k ns en ≤ decodedCrookedBudget b b k ns b := by
  have hPath : pathListRoundCost n ns ≤ pathListRoundCost b ns := by
    have hm := Nat.mul_le_mul (show 20 * n + 100 ≤ 20 * b + 100 by wr_omega) hn
    have hq := Nat.mul_le_mul_left (20 * ns + 100) hn
    unfold pathListRoundCost
    wr_omega
  have h1 := Nat.mul_le_mul_right k (show pathListRoundCost n ns + 15 ≤ pathListRoundCost b ns + 15 by wr_omega)
  have h2 := Nat.mul_le_mul_right k (show 17 * n + 550 ≤ 17 * b + 550 by wr_omega)
  have h3 := Nat.mul_le_mul (show 20 * nv + 100 ≤ 20 * b + 100 by wr_omega) hv
  have h4 := Nat.mul_le_mul_left (20 * ns + 120) he
  have h5 := Nat.mul_le_mul_right k (show 220 * en + 200 ≤ 220 * b + 200 by wr_omega)
  unfold decodedCrookedBudget
  wr_omega

/-- The checker's inputs are the graph array, the society vertex list and the decoded
candidate payload. The five scratch regions are reused after return. -/
def checkedDecodedCrookedSpec (w : ℕ) : Spec (Society × Transaction × ℕ) where
  pre := fun (S, T, need) args =>
    ⨆ (ea : ℕ) (sites : ℕ) (a : ℕ) (v : ℕ) (e : ℕ) (d : ℕ) (ctx : ℕ) (tmp : ℕ),
    let words := T.paths.flatMap Path.encode
    let verts := T.paths.flatMap Path.verts
    ⌜args = [ea, S.graph.m, S.graph.n, sites, S.sites.length, a, words.length,
        T.paths.length, v, e, d, ctx, tmp, need] ∧
      ea + S.graph.m + S.graph.m < 2 ^ w ∧ sites + S.sites.length < 2 ^ w ∧
      a + words.length < 2 ^ w ∧ v + verts.length < 2 ^ w ∧
      e + T.ends.length < 2 ^ w ∧ d + T.ends.length < 2 ^ w ∧
      ctx + 4 < 2 ^ w ∧ tmp + 4 < 2 ^ w ∧ S.sites.length + S.sites.length + 1 < 2 ^ w ∧
      S.sites.Nodup ∧ (∀ P ∈ T.paths, P.edges.length + 1 = P.verts.length)⌝ *
    Assn.list ea (edgeCells S.graph.edges) * Assn.list sites S.sites * Assn.list a words *
    Assn.block v verts.length * Assn.block e T.ends.length *
    Assn.list d (List.replicate T.ends.length 0) * Assn.list ctx [0, 0, 0, 0] *
    Assn.list tmp (List.replicate 4 0) * $ (decodedCrookedCost S T : ℤ)
  post := fun (S, T, need) args r =>
    ⨆ (ea : ℕ) (sites : ℕ) (a : ℕ) (v : ℕ) (e : ℕ) (d : ℕ) (ctx : ℕ) (tmp : ℕ),
    let words := T.paths.flatMap Path.encode
    let verts := T.paths.flatMap Path.verts
    ⌜args = [ea, S.graph.m, S.graph.n, sites, S.sites.length, a, words.length,
        T.paths.length, v, e, d, ctx, tmp, need] ∧ r ≤ 1 ∧
      (r = 1 ↔ T.IsTransaction S ∧ (need ≠ 0 → T.IsCrooked S.sites))⌝ *
    Assn.list ea (edgeCells S.graph.edges) * Assn.list sites S.sites * Assn.list a words *
    Assn.block v verts.length * Assn.block e T.ends.length * Assn.block d T.ends.length *
    Assn.block ctx 4 * Assn.block tmp 4

private theorem two_bits_product {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    x * y ≤ 1 ∧ (x * y = 1 ↔ x = 1 ∧ y = 1) := by
  have hx' : x = 0 ∨ x = 1 := by wr_omega
  have hy' : y = 0 ∨ y = 1 := by wr_omega
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> decide

private theorem four_bits_product {a b c d : ℕ} (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) (hd : d ≤ 1) :
    a * b * c * d ≤ 1 ∧ (a * b * c * d = 1 ↔ a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1) := by
  obtain ⟨hp, hP⟩ := two_bits_product ha hb
  obtain ⟨hq, hQ⟩ := two_bits_product hp hc
  obtain ⟨hr, hR⟩ := two_bits_product hq hd
  exact ⟨hr, by rw [hR, hQ, hP]; tauto⟩

private theorem decodedTransaction_iff {S : Society} {T : Transaction} {need : ℕ} :
    (∀ P ∈ T.paths, ProperGraphPath S P) ∧
      ((T.paths.flatMap Path.verts).Nodup ∧ ∀ x ∈ T.paths.flatMap Path.verts, x < S.graph.n) ∧
      (∃ A B, IsSegment S.sites A ∧ IsSegment S.sites B ∧ Disjoint A B ∧
        ∀ P ∈ T.paths, OppositePathEnds A B P) ∧ (need ≠ 0 → T.IsCrooked S.sites) ↔
    T.IsTransaction S ∧ (need ≠ 0 → T.IsCrooked S.sites) := by
  constructor
  · rintro ⟨hP, ⟨hnd, _⟩, hseg, hC⟩
    exact ⟨⟨hP, (T.nodup_flatMap_verts_iff fun P h => ((hP P h).1).2.1).mp hnd, hseg⟩, hC⟩
  · rintro ⟨ht, hcrooked⟩
    have hP : ∀ P ∈ T.paths, ProperGraphPath S P := ht.1
    refine ⟨hP, ⟨(T.nodup_flatMap_verts_iff fun P h => ((hP P h).1).2.1).mpr ht.2.1, ?_⟩,
      ht.2.2, hcrooked⟩
    intro x hx
    obtain ⟨P, hm, hv⟩ := List.mem_flatMap.mp hx
    exact ((hP P hm).1).2.2.2.1 x hv

private theorem segment_context_cells (ctx s ns e k : ℕ) :
    Assn.list ctx [s, ns, e, k] =
      (ctx ↦ s) * ((ctx + 1) ↦ ns) * ((ctx + 2) ↦ e) * ((ctx + 3) ↦ k) := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one]
  rw [show ctx + 1 + 1 = ctx + 2 by wr_omega, show ctx + 2 + 1 = ctx + 3 by wr_omega]
  ac_rfl

/-- The decoded checker accepts exactly proper crooked transactions. -/
theorem checkedDecodedCrooked_meets {w : ℕ} {p : Program} {f proper collect vertices segments positions crooked : ℕ}
    (hp : p.procs[f]? = some (checkedDecodedCrooked proper collect vertices segments positions crooked))
    (hProper : Meets w p proper (checkedProperPathListSpec w))
    (hCollect : Meets w p collect (collectPathArraysSpec w))
    (hVerts : Meets w p vertices (checkedVerticesSpec w))
    (hSeg : Meets w p segments (checkedHasSegmentsSpec w))
    (hPos : Meets w p positions (writeEndPositionsSpec w))
    (hCrooked : Meets w p crooked (checkedCrookedEndsSpec w)) :
    Meets w p f (checkedDecodedCrookedSpec w) := by
  sep_enter ⟨S, T, need⟩ with hea hs ha hv he hd hc ht hsum hnd hshape
  have hw : 2 < 2 ^ w := by wr_omega
  have heLen : T.ends.length = 2 * T.paths.length := pathEnds_length T.paths
  simp only [decodedCrookedCost, decodedCrookedBudget]
  sep_step from (S, T.paths) with hpaths hPaths
  sep_step from T.paths with hused
  sep_step from (T.paths.flatMap Path.verts, S.graph.n) with _ hdist hDistinct
  sep_apply segment_context_cells ctx 0 0 0 0
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply (segment_context_cells ctx sites S.sites.length e T.paths.length).symm
  have hMem : Assn.list ctx [sites, S.sites.length, e, T.paths.length] *
      Assn.list sites S.sites * Assn.list e T.ends ≤ segmentWitnessFrame w (S.sites, T, sites, e) ctx := by
    unfold segmentWitnessFrame
    simp only [mul_assoc]
    exact Assn.le_pure_mul ⟨hc, hs, he, hsum⟩ le_rfl
  sep_apply hMem
  sep_step from (S.sites, T, sites, e) with hcov hCovered
  sep_apply (show segmentWitnessFrame w (S.sites, T, sites, e) ctx =
    ⌜ctx + 4 < 2 ^ w ∧ sites + S.sites.length < 2 ^ w ∧
      e + T.ends.length < 2 ^ w ∧ S.sites.length + S.sites.length + 1 < 2 ^ w⌝ *
      Assn.list ctx [sites, S.sites.length, e, T.paths.length] *
      Assn.list sites S.sites * Assn.list e T.ends from rfl)
  sep_step
  sep_step from (S.sites, T.ends, List.replicate T.ends.length 0)
  sep_step from (S.sites, T) with _ hbent hBent
  have hprod := (two_bits_product hpaths hdist).1
  have hprod3 := (two_bits_product hprod hcov).1
  sep_apply Assn.list_le_block (a := v) rfl
  sep_apply Assn.list_le_block (a := e) rfl
  sep_apply Assn.list_le_block (a := d) (List.length_map _)
  sep_apply Assn.list_le_block (a := ctx) (show [sites, S.sites.length, e, T.paths.length].length = 4 from rfl)
  sep_step
  · sep_step
    have hresult := four_bits_product hpaths hdist hcov (show (1 : ℕ) ≤ 1 by decide)
    sep_run
    · simp only [segmentWitnessCost, Nat.cast_add]
      wr_omega
    rw [hresult.2, hPaths, hDistinct, hCovered, ← decodedTransaction_iff]
    simp [hcond]
  · have hresult := four_bits_product hpaths hdist hcov hbent
    sep_run
    · simp only [segmentWitnessCost, Nat.cast_add]
      wr_omega
    rw [hresult.2, hPaths, hDistinct, hCovered, hBent, ← decodedTransaction_iff]
    simp [hcond]

end MinorDecomp

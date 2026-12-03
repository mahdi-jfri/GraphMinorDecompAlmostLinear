module

public import MinorDecomp.Drivers.SmallSocietyCheckResources
import MinorDecomp.Drivers.SmallSocietyDepthTest
import WordRAM.Sep.Tactic

/-!
# The word checker for small society answers

Both tagged alternatives in Theorem 2.2 are checked with read-only
inputs and a reusable scratch block of fixed polynomial size.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Check the two tagged alternatives. Their accepting cases are disjoint. -/
wram_def smallSocietyCheck (rendition transaction fill : ℕ) (q, a, n, b, outLen, h) {
  cap := mem[a]
  m := mem[a + 1]
  ea := a + 2
  siteHeader := ea + (m + m)
  ns := mem[siteHeader]
  sites := siteHeader + 1
  goodR := rendition(ea, m, cap, sites, ns, b, outLen, 36 * q - 32, h)
  dim := 3 * outLen + 8
  cleared := fill(h, dim, 0)
  goodT := transaction(ea, m, cap, sites, ns, b, outLen, q, h, 1)
  return goodR + goodT
}

private theorem society_input_layout (a : ℕ) (S : Society) :
    Assn.list a S.encode =
      (a ↦ S.graph.n) * ((a + 1) ↦ S.graph.m) *
      Assn.list (a + 2) (edgeCells S.graph.edges) *
      ((a + 2 + (S.graph.m + S.graph.m)) ↦ S.sites.length) *
      Assn.list (a + 2 + (S.graph.m + S.graph.m) + 1) S.sites := by
  have hl : (edgeCells S.graph.edges).length = S.graph.m + S.graph.m := length_edgeCells _
  change Assn.list a (S.graph.n :: S.graph.m :: (edgeCells S.graph.edges ++
    S.sites.length :: S.sites)) = _
  simp only [Assn.list_cons, Assn.list_append, hl]
  rw [show a + 1 + 1 = a + 2 by wr_omega]
  ac_rfl

private theorem society_input_length (S : Society) :
    S.encode.length = S.graph.m + S.graph.m + S.sites.length + 3 := by
  change (S.graph.n :: S.graph.m :: (edgeCells S.graph.edges ++ S.sites.length :: S.sites)).length = _
  have he : (edgeCells S.graph.edges).length = S.graph.m + S.graph.m := length_edgeCells _
  simp only [List.length_cons, List.length_append, he]
  wr_omega

private theorem checker_block_split (h n k : ℕ) (hk : k ≤ n) :
    Assn.block h n = Assn.block h k * Assn.block (h + k) (n - k) := by
  conv_lhs => rw [← Nat.add_sub_of_le hk]
  exact Assn.block_add _ _ _

private theorem checker_result {S : Society} {q : ℕ} {out : List ℕ} {r t : ℕ}
    (hr : r ≤ 1) (ht : t ≤ 1)
    (hR : r = 1 ↔ taggedRenditionOK S out (36 * q - 32))
    (hT : t = 1 ↔ ∃ T : Transaction, T.IsTransaction S ∧ ((1 : ℕ) ≠ 0 → T.IsCrooked S.sites) ∧
      T.paths.length = q ∧ out = 0 :: T.encode) :
    r + t ≤ 1 ∧ (r + t = 1 ↔ IsSocietyAnswer q S out) := by
  have hex : ¬ (r = 1 ∧ t = 1) := by
    rintro ⟨h, h'⟩
    obtain ⟨R, _, _, _, hu⟩ := hR.mp h
    obtain ⟨T, _, _, _, hv⟩ := hT.mp h'
    exact Nat.zero_ne_one (List.cons.inj (hv.symm.trans hu)).1
  have htag : r + t = 1 ↔ t = 1 ∨ r = 1 := by wr_omega
  refine ⟨by wr_omega, htag.trans ?_⟩
  rw [hR, hT]
  simp [IsSocietyAnswer, taggedRenditionOK]

set_option maxHeartbeats 350000 in
/-- The checker returns one exactly for an answer to Theorem 2.2. -/
theorem smallSocietyCheck_meets {w : ℕ} {p : Program} {f rendition transaction fill : ℕ}
    (hp : p.procs[f]? = some (smallSocietyCheck rendition transaction fill))
    (hRendition : Meets w p rendition (checkedTaggedRenditionSpec w))
    (hTransaction : Meets w p transaction (checkedTaggedCrookedSpec w))
    (hFill : p.procs[fill]? = some WordRAM.Std.fill) :
    Meets w p f (smallSocietyCheckSpec w smallSocietyCheckDegree smallSocietyCheckTime) := by
  have hClear := fill_meets (w := w) hFill
  sep_enter ⟨q, S, out⟩ with hq hS ha hb hh
  let l := out.length
  let N := S.size
  let space := smallSocietySpace smallSocietyCheckDegree q (N + l)
  let width := q + (N + l) + 2
  have hspace : 100 * width ≤ space := checkerSpace_scaled hq
  have hwork : h + space < 2 ^ w := hh
  have hN : N = S.graph.n + S.graph.m := rfl
  have hsites := Society.sites_length_le_vertices hS
  have hcap : S.graph.n < 2 ^ w := by dsimp only [width] at hspace; wr_omega
  have hd : 36 * q - 32 + 1 < 2 ^ w := by dsimp only [width] at hspace; wr_omega
  have hprodFit : 36 * q < 2 ^ w := by dsimp only [width] at hspace; wr_omega
  have hSitesFit : S.sites.length + S.sites.length + 1 < 2 ^ w := by
    dsimp only [width] at hspace
    wr_omega
  have hRSpace : taggedRenditionSpace S l ≤ space := by
    unfold taggedRenditionSpace mapCheckSpace cellDepthSpace cellDepthLimit
    dsimp only [width] at hspace
    wr_omega
  have hFitR : h + taggedRenditionSpace S out.length < 2 ^ w :=
    lt_of_le_of_lt (Nat.add_le_add_left hRSpace h) hwork
  have htSpace : 3 * l + 8 ≤ space := by dsimp only [width] at hspace; wr_omega
  have hWord : 32 < 2 ^ w := by dsimp only [width] at hspace; wr_omega
  have hnd := hS.2.1
  have hinLen := society_input_length S
  have hrSplit := checker_block_split h space (taggedRenditionSpace S l) hRSpace
  have htSplit := checker_block_split h space (3 * l + 8) htSpace
  have hCost : (societyAnswerCheckCost q S l : ℤ) ≤ smallSocietyCheckTime q S.size out.length := by
    exact_mod_cast societyAnswerCheckCost_le q S l hS
  simp only [societyAnswerCheckCost, Nat.cast_add] at hCost
  sep_apply society_input_layout a S
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply hrSplit
  sep_step from (S, out, 36 * q - 32)
  sep_apply hrSplit.symm
  sep_step
  sep_apply htSplit
  sep_apply (show Assn.block h (3 * l + 8) = ⨆ ys : List ℕ,
    ⌜ys.length = 3 * l + 8⌝ * Assn.list h ys from rfl)
  have hy : ys.length = 3 * l + 8 := by assumption
  sep_step from (ys, 0)
  sep_apply congrArg (fun len => Assn.list h (List.replicate len 0)) hy
  sep_apply taggedScratch_of_zeros h l
  sep_step from (q, S, out, (1 : ℕ))
  have hCorrect := checker_result (q := q) (S := S) (out := out)
    (r := goodR) (t := goodT) (by assumption) (by assumption) (by assumption) (by assumption)
  sep_apply htSplit.symm
  sep_apply (society_input_layout a S).symm
  simp only [Nat.cast_add, hy]
  sep_run
  dsimp only [l] at hCost ⊢
  norm_num only [Nat.cast_ofNat] at hCost ⊢
  wr_linarith only [hCost]

end MinorDecomp

module

public import MinorDecomp.Folio.Contract
public import MinorDecomp.Folio.RowsOrCliqueDefs
public import MinorDecomp.Lean.Contract
import MinorDecomp.Folio.CodeEvalEntries
import MinorDecomp.Folio.RootedMinorRecValAlgo
import MinorDecomp.Folio.RootedMinorRecFullAlgo
import MinorDecomp.Folio.RootedMinorQueryAlgo
import MinorDecomp.Society.LinkedBagAlgo
import WordRAM.Std.Adjacency
import WordRAM.Std.Array

/-!
# Full Assembly of Lemma 14.1 (`RootedMinorContract`)

Links all internal Lemma 14.1 / Lemma 14.2 / table-operation modules with the external contracts
`RowsOrCliqueContract` (the rows-or-clique step of Lemma 14.1), `LeanContract` (via
`lemma_8_2_a_algo`), and `KPSLemma613Statement` (`[KPS, Lemma 6.13]`), together with compiled
runtime evaluators (`codeEval_boundEntry`, `codeEval_fitsEntry2`), into ONE deterministic
`Module String` satisfying all five obligations of `RootedMinorContract`:

1. `folioEntry` (`"rm_recFull"`) — request (i): full model-mode folio table (`rootedFolioSpec`),
2. `queryEntry` (`"rm_queryMain"`) — request (ii): strictly linear-time allowed-row query
   (`rootedQuerySpec`),
3. `graphEntry` (`"rm_recVal"`) — request (iii): value-mode bounded-order replacement
   (`rootedGraphSpec`),
4. `boundEntry` (`"ext_bm_..."`) — runtime evaluator for the computable replacement bound `m`
   (`rootedBoundSpec`),
5. `fitsEntry` (`"ext_ft_..."`) — two-parameter small-input threshold tester
   (`thresholdFitsSpec2`).

## Main result
* `rootedMinorContract_of_contracts : RowsOrCliqueContract → LeanContract → KPSLemma613Statement → RootedMinorContract`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Spec relaxation, monotonicity, and polynomial threshold helpers -/

private lemma free_split_rm (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma meets_withCost_mono {w : ℕ} {p : Program} {f : ℕ} {α : Type} {S : Spec α}
    {c₁ c₂ : α → List ℕ → ℕ}
    (hle : ∀ x args, c₁ x args ≤ c₂ x args)
    (hm : Meets w p f (S.withCost c₁)) :
    Meets w p f (S.withCost c₂) := by
  obtain ⟨body, hbody, htri⟩ := hm
  refine ⟨body, hbody, fun x args => ?_⟩
  refine WordRAM.Tri.post_gc
    ((((htri x args).frame (R := $ ((c₂ x args : ℤ) - (c₁ x args : ℤ)))).mono_pre fun ρ => ?_).mono_post
      (Q' := fun o _ => (S.withCost c₂).post x args o.value * Assn.gc) fun o _ => ?_)
  · dsimp only [Spec.withCost]
    have hcr : $ ((c₂ x args : ℕ) : ℤ) =
        $ ((c₁ x args : ℕ) : ℤ) * $ ((c₂ x args : ℤ) - (c₁ x args : ℤ)) := by
      rw [← Assn.credits_add]; congr 1; ring
    rw [hcr]; exact le_of_eq (by ac_rfl)
  · exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by
      have := hle x args; wr_omega))

private lemma rootedFolioSpec_mono_budget {w : ℕ} {p : Program} {f : ℕ}
    {T₁ T₂ : ℕ × ℕ → ℕ → ℕ}
    (hle : ∀ a d N, T₁ (a, d) N ≤ T₂ (a, d) N)
    (hm : Meets w p f (rootedFolioSpec w T₁)) :
    Meets w p f (rootedFolioSpec w T₂) := by
  obtain ⟨body, hbody, htri⟩ := hm
  refine ⟨body, hbody, fun ⟨d, G, X, r⟩ args => ?_⟩
  wr_set δ := T₂ (X.length, d) G.size - T₁ (X.length, d) G.size
  have hT := hle X.length d G.size
  refine WordRAM.Tri.mono_pre
    (P := fun ρ => ⨆ g, ⨆ xPtr, ⨆ hp,
      ⌜ρ = argRegs args⌝ *
      ((⌜args = [d, g, xPtr, X.length, hp] ∧ G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
          g + G.encode.length < 2 ^ w ∧ xPtr + X.length < 2 ^ w ∧
          hp + T₁ (X.length, d) G.size + (δ + r) < 2 ^ w⌝ *
        Assn.list g G.encode * Assn.list xPtr X *
        Assn.free hp (T₁ (X.length, d) G.size + (δ + r)) * $ (T₁ (X.length, d) G.size : ℤ)) *
       $ (δ : ℤ))) ?_ ?_
  · refine WordRAM.Tri.exists_pre fun g => WordRAM.Tri.exists_pre fun xPtr =>
      WordRAM.Tri.exists_pre fun hp => ?_
    have htri' := (htri (d, G, X, δ + r) args).frame (R := $ (δ : ℤ))
    refine WordRAM.Tri.post_gc ((htri'.mono_pre fun ρ => ?_).mono_post
      (Q' := fun o _ => (rootedFolioSpec w T₂).post (d, G, X, r) args o.value * Assn.gc) fun o _ => ?_)
    · dsimp only [rootedFolioSpec]
      have hsub :
          ⌜ρ = argRegs args⌝ *
            ((⌜args = [d, g, xPtr, X.length, hp] ∧ G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
                g + G.encode.length < 2 ^ w ∧ xPtr + X.length < 2 ^ w ∧
                hp + T₁ (X.length, d) G.size + (δ + r) < 2 ^ w⌝ *
              Assn.list g G.encode * Assn.list xPtr X *
              Assn.free hp (T₁ (X.length, d) G.size + (δ + r)) * $ (T₁ (X.length, d) G.size : ℤ)) *
             $ (δ : ℤ)) =
          (⌜ρ = argRegs args⌝ *
            (⌜args = [d, g, xPtr, X.length, hp] ∧ G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
                g + G.encode.length < 2 ^ w ∧ xPtr + X.length < 2 ^ w ∧
                hp + T₁ (X.length, d) G.size + (δ + r) < 2 ^ w⌝ *
              Assn.list g G.encode * Assn.list xPtr X *
              Assn.free hp (T₁ (X.length, d) G.size + (δ + r)) * $ (T₁ (X.length, d) G.size : ℤ))) *
            $ (δ : ℤ) := by ac_rfl
      rw [hsub]
      refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl ?_) le_rfl
      refine le_trans ?_ (le_iSup _ g)
      refine le_trans ?_ (le_iSup _ xPtr)
      refine le_trans ?_ (le_iSup _ hp); exact le_rfl
    · dsimp only [rootedFolioSpec]
      conv_lhs => simp only [Assn.iSup_mul]
      refine iSup_le fun g' => iSup_le fun xPtr' => iSup_le fun hp' =>
        iSup_le fun tblPtr => iSup_le fun entries => ?_
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ g') le_rfl)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ xPtr') le_rfl)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ hp') le_rfl)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ tblPtr) le_rfl)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ entries) le_rfl)
      intro h c hmem
      obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hL, hR⟩ := hmem
      obtain ⟨hL1, hL2, cL1, cL2, hdL, rfl, rfl, hA, hFree⟩ := hL
      rw [Nat.add_comm δ r, free_split_rm] at hFree
      obtain ⟨hF1, hF2, cF1, cF2, hdF, rfl, rfl, hFr, hFd⟩ := hFree
      obtain ⟨hP1, hP2, cP1, cP2, hdP, rfl, rfl, hPure, hBody⟩ :=
        (by
          have hassoc :
              (⌜args = [d, g', xPtr', X.length, hp'] ∧ hp' + 2 ≤ tblPtr ∧
                  tblPtr + (encodeFolioTable entries).length ≤ o.value ∧
                  o.value ≤ hp' + T₁ (X.length, d) G.size ∧
                  ∃ hnd : X.Nodup, IsFolioTable G X hnd d entries⌝ *
                Assn.list g' G.encode * Assn.list xPtr' X * (hp' ↦ tblPtr) *
                (hp' + 1 ↦ (encodeFolioTable entries).length) *
                Assn.block (hp' + 2) (tblPtr - (hp' + 2)) *
                Assn.list tblPtr (encodeFolioTable entries) *
                Assn.block (tblPtr + (encodeFolioTable entries).length)
                  (o.value - (tblPtr + (encodeFolioTable entries).length))) =
              ⌜args = [d, g', xPtr', X.length, hp'] ∧ hp' + 2 ≤ tblPtr ∧
                  tblPtr + (encodeFolioTable entries).length ≤ o.value ∧
                  o.value ≤ hp' + T₁ (X.length, d) G.size ∧
                  ∃ hnd : X.Nodup, IsFolioTable G X hnd d entries⌝ *
                (Assn.list g' G.encode * Assn.list xPtr' X * (hp' ↦ tblPtr) *
                (hp' + 1 ↦ (encodeFolioTable entries).length) *
                Assn.block (hp' + 2) (tblPtr - (hp' + 2)) *
                Assn.list tblPtr (encodeFolioTable entries) *
                Assn.block (tblPtr + (encodeFolioTable entries).length)
                  (o.value - (tblPtr + (encodeFolioTable entries).length))) := by ac_rfl
          rw [hassoc] at hA; exact hA)
      rcases hPure with ⟨⟨harg, hlo, hhi, hvle, hft⟩, rfl, rfl⟩
      have hvle2 : o.value ≤ hp' + T₂ (X.length, d) G.size := le_trans hvle (Nat.add_le_add_left hT _)
      have hPure2 : ⌜args = [d, g', xPtr', X.length, hp'] ∧ hp' + 2 ≤ tblPtr ∧
          tblPtr + (encodeFolioTable entries).length ≤ o.value ∧
          o.value ≤ hp' + T₂ (X.length, d) G.size ∧
          ∃ hnd : X.Nodup, IsFolioTable G X hnd d entries⌝ Heap.empty 0 :=
        ⟨⟨harg, hlo, hhi, hvle2, hft⟩, rfl, rfl⟩
      have hd_fr : (Heap.empty.union hP2).Disjoint hF1 := (Heap.disjoint_union_right.mp hdL).1
      have hd_fd : (Heap.empty.union hP2).Disjoint hF2 := (Heap.disjoint_union_right.mp hdL).2
      have hd_1 : (Heap.empty.union hP2).union hF1 |>.Disjoint (hF2.union h2) := by
        rw [Heap.disjoint_union_left, Heap.disjoint_union_right, Heap.disjoint_union_right]
        refine ⟨⟨hd_fd, (Heap.disjoint_union_left.mp hd12).1⟩,
          ⟨hdF, (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd12).2).1⟩⟩
      have hu : ((Heap.empty.union hP2).union (hF1.union hF2)).union h2 =
          ((Heap.empty.union hP2).union hF1).union (hF2.union h2) := by
        simp only [Heap.union_assoc]
      have hgc : Assn.gc (hF2.union h2) (cF2 + c2) := by
        have h1 : 0 ≤ cF2 := (Assn.noDebt_list _ _) hF2 cF2 hFd
        have h2 : 0 ≤ c2 := by rcases hR with ⟨_, rfl⟩; exact Nat.cast_nonneg _
        change 0 ≤ cF2 + c2; wr_omega
      have hmain : (⌜args = [d, g', xPtr', X.length, hp'] ∧ hp' + 2 ≤ tblPtr ∧
          tblPtr + (encodeFolioTable entries).length ≤ o.value ∧
          o.value ≤ hp' + T₂ (X.length, d) G.size ∧
          ∃ hnd : X.Nodup, IsFolioTable G X hnd d entries⌝ *
        Assn.list g' G.encode * Assn.list xPtr' X * (hp' ↦ tblPtr) *
        (hp' + 1 ↦ (encodeFolioTable entries).length) *
        Assn.block (hp' + 2) (tblPtr - (hp' + 2)) *
        Assn.list tblPtr (encodeFolioTable entries) *
        Assn.block (tblPtr + (encodeFolioTable entries).length)
          (o.value - (tblPtr + (encodeFolioTable entries).length)) *
        Assn.free o.value r) ((Heap.empty.union hP2).union hF1) ((0 + cP2) + cF1) := by
        refine ⟨Heap.empty.union hP2, hF1, 0 + cP2, cF1, hd_fr, rfl, rfl, ?_, hFr⟩
        have hassoc2 :
            (⌜args = [d, g', xPtr', X.length, hp'] ∧ hp' + 2 ≤ tblPtr ∧
                tblPtr + (encodeFolioTable entries).length ≤ o.value ∧
                o.value ≤ hp' + T₂ (X.length, d) G.size ∧
                ∃ hnd : X.Nodup, IsFolioTable G X hnd d entries⌝ *
              Assn.list g' G.encode * Assn.list xPtr' X * (hp' ↦ tblPtr) *
              (hp' + 1 ↦ (encodeFolioTable entries).length) *
              Assn.block (hp' + 2) (tblPtr - (hp' + 2)) *
              Assn.list tblPtr (encodeFolioTable entries) *
              Assn.block (tblPtr + (encodeFolioTable entries).length)
                (o.value - (tblPtr + (encodeFolioTable entries).length))) =
            ⌜args = [d, g', xPtr', X.length, hp'] ∧ hp' + 2 ≤ tblPtr ∧
                tblPtr + (encodeFolioTable entries).length ≤ o.value ∧
                o.value ≤ hp' + T₂ (X.length, d) G.size ∧
                ∃ hnd : X.Nodup, IsFolioTable G X hnd d entries⌝ *
              (Assn.list g' G.encode * Assn.list xPtr' X * (hp' ↦ tblPtr) *
              (hp' + 1 ↦ (encodeFolioTable entries).length) *
              Assn.block (hp' + 2) (tblPtr - (hp' + 2)) *
              Assn.list tblPtr (encodeFolioTable entries) *
              Assn.block (tblPtr + (encodeFolioTable entries).length)
                (o.value - (tblPtr + (encodeFolioTable entries).length))) := by ac_rfl
        rw [hassoc2]
        exact ⟨Heap.empty, hP2, 0, cP2, hdP, rfl, rfl, hPure2, hBody⟩
      exact ⟨(Heap.empty.union hP2).union hF1, hF2.union h2, (0 + cP2) + cF1, cF2 + c2,
        hd_1, hu, by ring, hmain, hgc⟩
  · intro ρ
    dsimp only [rootedFolioSpec]
    simp only [Assn.mul_iSup]
    refine iSup_le fun g => iSup_le fun xPtr => iSup_le fun hp => ?_
    refine le_trans ?_ (le_iSup _ g)
    refine le_trans ?_ (le_iSup _ xPtr)
    refine le_trans ?_ (le_iSup _ hp)
    have hsp : T₂ (X.length, d) G.size + r = T₁ (X.length, d) G.size + (δ + r) := by
      dsimp only [δ]; wr_omega
    have hhp_eq : hp + T₂ (X.length, d) G.size + r = hp + T₁ (X.length, d) G.size + (δ + r) := by
      dsimp only [δ]; wr_omega
    have hcr : $ (T₂ (X.length, d) G.size : ℤ) = $ (T₁ (X.length, d) G.size : ℤ) * $ (δ : ℤ) := by
      rw [← Assn.credits_add]; congr 1; dsimp only [δ]; wr_omega
    rw [hsp, hhp_eq, hcr]
    exact le_of_eq (by ac_rfl)

private lemma rootedQuerySpec_mono_budget {w : ℕ} {p : Program} {f : ℕ}
    {T₁ T₂ : ℕ × ℕ → ℕ → ℕ}
    (hle : ∀ a d N, T₁ (a, d) N ≤ T₂ (a, d) N)
    (hm : Meets w p f (rootedQuerySpec w T₁)) :
    Meets w p f (rootedQuerySpec w T₂) := by
  obtain ⟨body, hbody, htri⟩ := hm
  refine ⟨body, hbody, fun ⟨d, G, X, allowed, r⟩ args => ?_⟩
  wr_set Ntot := G.size + (encodeConcreteRows allowed).length
  wr_set δ := T₂ (X.length, d) Ntot - T₁ (X.length, d) Ntot
  have hT := hle X.length d Ntot
  refine WordRAM.Tri.mono_pre
    (P := fun ρ => ⨆ g, ⨆ xPtr, ⨆ alPtr, ⨆ hp,
      ⌜ρ = argRegs args⌝ *
      ((⌜args = [d, g, xPtr, X.length, alPtr, hp] ∧ G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
          (∀ R ∈ allowed, R.IsValid X.length ∧ R.detail ≤ d) ∧
          g + G.encode.length < 2 ^ w ∧ xPtr + X.length < 2 ^ w ∧
          alPtr + (encodeConcreteRows allowed).length < 2 ^ w ∧
          hp + T₁ (X.length, d) Ntot + (δ + r) < 2 ^ w⌝ *
        Assn.list g G.encode * Assn.list xPtr X * Assn.list alPtr (encodeConcreteRows allowed) *
        Assn.free hp (T₁ (X.length, d) Ntot + (δ + r)) * $ (T₁ (X.length, d) Ntot : ℤ)) *
       $ (δ : ℤ))) ?_ ?_
  · refine WordRAM.Tri.exists_pre fun g => WordRAM.Tri.exists_pre fun xPtr =>
      WordRAM.Tri.exists_pre fun alPtr => WordRAM.Tri.exists_pre fun hp => ?_
    have htri' := (htri (d, G, X, allowed, δ + r) args).frame (R := $ (δ : ℤ))
    refine WordRAM.Tri.post_gc ((htri'.mono_pre fun ρ => ?_).mono_post
      (Q' := fun o _ => (rootedQuerySpec w T₂).post (d, G, X, allowed, r) args o.value * Assn.gc) fun o _ => ?_)
    · dsimp only [rootedQuerySpec]
      have hsub :
          ⌜ρ = argRegs args⌝ *
            ((⌜args = [d, g, xPtr, X.length, alPtr, hp] ∧ G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
                (∀ R ∈ allowed, R.IsValid X.length ∧ R.detail ≤ d) ∧
                g + G.encode.length < 2 ^ w ∧ xPtr + X.length < 2 ^ w ∧
                alPtr + (encodeConcreteRows allowed).length < 2 ^ w ∧
                hp + T₁ (X.length, d) Ntot + (δ + r) < 2 ^ w⌝ *
              Assn.list g G.encode * Assn.list xPtr X * Assn.list alPtr (encodeConcreteRows allowed) *
              Assn.free hp (T₁ (X.length, d) Ntot + (δ + r)) * $ (T₁ (X.length, d) Ntot : ℤ)) *
             $ (δ : ℤ)) =
          (⌜ρ = argRegs args⌝ *
            (⌜args = [d, g, xPtr, X.length, alPtr, hp] ∧ G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
                (∀ R ∈ allowed, R.IsValid X.length ∧ R.detail ≤ d) ∧
                g + G.encode.length < 2 ^ w ∧ xPtr + X.length < 2 ^ w ∧
                alPtr + (encodeConcreteRows allowed).length < 2 ^ w ∧
                hp + T₁ (X.length, d) Ntot + (δ + r) < 2 ^ w⌝ *
              Assn.list g G.encode * Assn.list xPtr X * Assn.list alPtr (encodeConcreteRows allowed) *
              Assn.free hp (T₁ (X.length, d) Ntot + (δ + r)) * $ (T₁ (X.length, d) Ntot : ℤ))) *
            $ (δ : ℤ) := by ac_rfl
      rw [hsub]
      refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl ?_) le_rfl
      refine le_trans ?_ (le_iSup _ g)
      refine le_trans ?_ (le_iSup _ xPtr)
      refine le_trans ?_ (le_iSup _ alPtr)
      refine le_trans ?_ (le_iSup _ hp); exact le_rfl
    · dsimp only [rootedQuerySpec]
      conv_lhs => simp only [Assn.iSup_mul]
      refine iSup_le fun g' => iSup_le fun xPtr' => iSup_le fun alPtr' => iSup_le fun hp' =>
        iSup_le fun outPtr => iSup_le fun res => ?_
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ g') le_rfl)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ xPtr') le_rfl)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ alPtr') le_rfl)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ hp') le_rfl)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ outPtr) le_rfl)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ res) le_rfl)
      intro h c hmem
      obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hL, hR⟩ := hmem
      obtain ⟨hL1, hL2, cL1, cL2, hdL, rfl, rfl, hA, hFree⟩ := hL
      rw [Nat.add_comm δ r, free_split_rm] at hFree
      obtain ⟨hF1, hF2, cF1, cF2, hdF, rfl, rfl, hFr, hFd⟩ := hFree
      obtain ⟨hP1, hP2, cP1, cP2, hdP, rfl, rfl, hPure, hBody⟩ :=
        (by
          have hassoc :
              (⌜args = [d, g', xPtr', X.length, alPtr', hp'] ∧ hp' + 2 ≤ outPtr ∧
                  outPtr + (rootedQueryWords res).length ≤ o.value ∧
                  o.value ≤ hp' + T₁ (X.length, d) Ntot ∧
                  ∃ hnd : X.Nodup, RootedQueryResult G X hnd allowed res⌝ *
                Assn.list g' G.encode * Assn.list xPtr' X * Assn.list alPtr' (encodeConcreteRows allowed) *
                (hp' ↦ outPtr) * (hp' + 1 ↦ (rootedQueryWords res).length) *
                Assn.block (hp' + 2) (outPtr - (hp' + 2)) *
                Assn.list outPtr (rootedQueryWords res) *
                Assn.block (outPtr + (rootedQueryWords res).length)
                  (o.value - (outPtr + (rootedQueryWords res).length))) =
              ⌜args = [d, g', xPtr', X.length, alPtr', hp'] ∧ hp' + 2 ≤ outPtr ∧
                  outPtr + (rootedQueryWords res).length ≤ o.value ∧
                  o.value ≤ hp' + T₁ (X.length, d) Ntot ∧
                  ∃ hnd : X.Nodup, RootedQueryResult G X hnd allowed res⌝ *
                (Assn.list g' G.encode * Assn.list xPtr' X * Assn.list alPtr' (encodeConcreteRows allowed) *
                (hp' ↦ outPtr) * (hp' + 1 ↦ (rootedQueryWords res).length) *
                Assn.block (hp' + 2) (outPtr - (hp' + 2)) *
                Assn.list outPtr (rootedQueryWords res) *
                Assn.block (outPtr + (rootedQueryWords res).length)
                  (o.value - (outPtr + (rootedQueryWords res).length))) := by ac_rfl
          rw [hassoc] at hA; exact hA)
      rcases hPure with ⟨⟨harg, hlo, hhi, hvle, hqr⟩, rfl, rfl⟩
      have hvle2 : o.value ≤ hp' + T₂ (X.length, d) Ntot := le_trans hvle (Nat.add_le_add_left hT _)
      have hPure2 : ⌜args = [d, g', xPtr', X.length, alPtr', hp'] ∧ hp' + 2 ≤ outPtr ∧
          outPtr + (rootedQueryWords res).length ≤ o.value ∧
          o.value ≤ hp' + T₂ (X.length, d) Ntot ∧
          ∃ hnd : X.Nodup, RootedQueryResult G X hnd allowed res⌝ Heap.empty 0 :=
        ⟨⟨harg, hlo, hhi, hvle2, hqr⟩, rfl, rfl⟩
      have hd_fr : (Heap.empty.union hP2).Disjoint hF1 := (Heap.disjoint_union_right.mp hdL).1
      have hd_fd : (Heap.empty.union hP2).Disjoint hF2 := (Heap.disjoint_union_right.mp hdL).2
      have hd_1 : (Heap.empty.union hP2).union hF1 |>.Disjoint (hF2.union h2) := by
        rw [Heap.disjoint_union_left, Heap.disjoint_union_right, Heap.disjoint_union_right]
        refine ⟨⟨hd_fd, (Heap.disjoint_union_left.mp hd12).1⟩,
          ⟨hdF, (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd12).2).1⟩⟩
      have hu : ((Heap.empty.union hP2).union (hF1.union hF2)).union h2 =
          ((Heap.empty.union hP2).union hF1).union (hF2.union h2) := by
        simp only [Heap.union_assoc]
      have hgc : Assn.gc (hF2.union h2) (cF2 + c2) := by
        have h1 : 0 ≤ cF2 := (Assn.noDebt_list _ _) hF2 cF2 hFd
        have h2 : 0 ≤ c2 := by rcases hR with ⟨_, rfl⟩; exact Nat.cast_nonneg _
        change 0 ≤ cF2 + c2; wr_omega
      have hmain : (⌜args = [d, g', xPtr', X.length, alPtr', hp'] ∧ hp' + 2 ≤ outPtr ∧
          outPtr + (rootedQueryWords res).length ≤ o.value ∧
          o.value ≤ hp' + T₂ (X.length, d) Ntot ∧
          ∃ hnd : X.Nodup, RootedQueryResult G X hnd allowed res⌝ *
        Assn.list g' G.encode * Assn.list xPtr' X * Assn.list alPtr' (encodeConcreteRows allowed) *
        (hp' ↦ outPtr) * (hp' + 1 ↦ (rootedQueryWords res).length) *
        Assn.block (hp' + 2) (outPtr - (hp' + 2)) *
        Assn.list outPtr (rootedQueryWords res) *
        Assn.block (outPtr + (rootedQueryWords res).length)
          (o.value - (outPtr + (rootedQueryWords res).length)) *
        Assn.free o.value r) ((Heap.empty.union hP2).union hF1) ((0 + cP2) + cF1) := by
        refine ⟨Heap.empty.union hP2, hF1, 0 + cP2, cF1, hd_fr, rfl, rfl, ?_, hFr⟩
        have hassoc2 :
            (⌜args = [d, g', xPtr', X.length, alPtr', hp'] ∧ hp' + 2 ≤ outPtr ∧
                outPtr + (rootedQueryWords res).length ≤ o.value ∧
                o.value ≤ hp' + T₂ (X.length, d) Ntot ∧
                ∃ hnd : X.Nodup, RootedQueryResult G X hnd allowed res⌝ *
              Assn.list g' G.encode * Assn.list xPtr' X * Assn.list alPtr' (encodeConcreteRows allowed) *
              (hp' ↦ outPtr) * (hp' + 1 ↦ (rootedQueryWords res).length) *
              Assn.block (hp' + 2) (outPtr - (hp' + 2)) *
              Assn.list outPtr (rootedQueryWords res) *
              Assn.block (outPtr + (rootedQueryWords res).length)
                (o.value - (outPtr + (rootedQueryWords res).length))) =
            ⌜args = [d, g', xPtr', X.length, alPtr', hp'] ∧ hp' + 2 ≤ outPtr ∧
                outPtr + (rootedQueryWords res).length ≤ o.value ∧
                o.value ≤ hp' + T₂ (X.length, d) Ntot ∧
                ∃ hnd : X.Nodup, RootedQueryResult G X hnd allowed res⌝ *
              (Assn.list g' G.encode * Assn.list xPtr' X * Assn.list alPtr' (encodeConcreteRows allowed) *
              (hp' ↦ outPtr) * (hp' + 1 ↦ (rootedQueryWords res).length) *
              Assn.block (hp' + 2) (outPtr - (hp' + 2)) *
              Assn.list outPtr (rootedQueryWords res) *
              Assn.block (outPtr + (rootedQueryWords res).length)
                (o.value - (outPtr + (rootedQueryWords res).length))) := by ac_rfl
        rw [hassoc2]
        exact ⟨Heap.empty, hP2, 0, cP2, hdP, rfl, rfl, hPure2, hBody⟩
      exact ⟨(Heap.empty.union hP2).union hF1, hF2.union h2, (0 + cP2) + cF1, cF2 + c2,
        hd_1, hu, by ring, hmain, hgc⟩
  · intro ρ
    dsimp only [rootedQuerySpec]
    simp only [Assn.mul_iSup]
    refine iSup_le fun g => iSup_le fun xPtr => iSup_le fun alPtr => iSup_le fun hp => ?_
    refine le_trans ?_ (le_iSup _ g)
    refine le_trans ?_ (le_iSup _ xPtr)
    refine le_trans ?_ (le_iSup _ alPtr)
    refine le_trans ?_ (le_iSup _ hp)
    have hsp : T₂ (X.length, d) Ntot + r = T₁ (X.length, d) Ntot + (δ + r) := by
      dsimp only [δ]; wr_omega
    have hhp_eq : hp + T₂ (X.length, d) Ntot + r = hp + T₁ (X.length, d) Ntot + (δ + r) := by
      dsimp only [δ]; wr_omega
    have hcr : $ (T₂ (X.length, d) Ntot : ℤ) = $ (T₁ (X.length, d) Ntot : ℤ) * $ (δ : ℤ) := by
      rw [← Assn.credits_add]; congr 1; dsimp only [δ]; wr_omega
    rw [hsp, hhp_eq, hcr]
    exact le_of_eq (by ac_rfl)

private lemma rootedGraphSpec_mono_budget {w : ℕ} {p : Program} {f : ℕ} {m : ℕ → ℕ}
    {T₁ T₂ : ℕ × ℕ → ℕ → ℕ}
    (hle : ∀ a N, T₁ (a, 0) N ≤ T₂ (a, 0) N)
    (hm : Meets w p f (rootedGraphSpec w m T₁)) :
    Meets w p f (rootedGraphSpec w m T₂) := by
  obtain ⟨body, hbody, htri⟩ := hm
  refine ⟨body, hbody, fun ⟨G, X, r⟩ args => ?_⟩
  wr_set δ := T₂ (X.length, 0) G.size - T₁ (X.length, 0) G.size
  have hT := hle X.length G.size
  refine WordRAM.Tri.mono_pre
    (P := fun ρ => ⨆ g, ⨆ xPtr, ⨆ hp,
      ⌜ρ = argRegs args⌝ *
      ((⌜args = [g, xPtr, X.length, hp] ∧ G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
          g + G.encode.length < 2 ^ w ∧ xPtr + X.length < 2 ^ w ∧
          hp + T₁ (X.length, 0) G.size + (δ + r) < 2 ^ w⌝ *
        Assn.list g G.encode * Assn.list xPtr X *
        Assn.free hp (T₁ (X.length, 0) G.size + (δ + r)) * $ (T₁ (X.length, 0) G.size : ℤ)) *
       $ (δ : ℤ))) ?_ ?_
  · refine WordRAM.Tri.exists_pre fun g => WordRAM.Tri.exists_pre fun xPtr =>
      WordRAM.Tri.exists_pre fun hp => ?_
    have htri' := (htri (G, X, δ + r) args).frame (R := $ (δ : ℤ))
    refine WordRAM.Tri.post_gc ((htri'.mono_pre fun ρ => ?_).mono_post
      (Q' := fun o _ => (rootedGraphSpec w m T₂).post (G, X, r) args o.value * Assn.gc) fun o _ => ?_)
    · dsimp only [rootedGraphSpec]
      have hsub :
          ⌜ρ = argRegs args⌝ *
            ((⌜args = [g, xPtr, X.length, hp] ∧ G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
                g + G.encode.length < 2 ^ w ∧ xPtr + X.length < 2 ^ w ∧
                hp + T₁ (X.length, 0) G.size + (δ + r) < 2 ^ w⌝ *
              Assn.list g G.encode * Assn.list xPtr X *
              Assn.free hp (T₁ (X.length, 0) G.size + (δ + r)) * $ (T₁ (X.length, 0) G.size : ℤ)) *
             $ (δ : ℤ)) =
          (⌜ρ = argRegs args⌝ *
            (⌜args = [g, xPtr, X.length, hp] ∧ G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
                g + G.encode.length < 2 ^ w ∧ xPtr + X.length < 2 ^ w ∧
                hp + T₁ (X.length, 0) G.size + (δ + r) < 2 ^ w⌝ *
              Assn.list g G.encode * Assn.list xPtr X *
              Assn.free hp (T₁ (X.length, 0) G.size + (δ + r)) * $ (T₁ (X.length, 0) G.size : ℤ))) *
            $ (δ : ℤ) := by ac_rfl
      rw [hsub]
      refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl ?_) le_rfl
      refine le_trans ?_ (le_iSup _ g)
      refine le_trans ?_ (le_iSup _ xPtr)
      refine le_trans ?_ (le_iSup _ hp); exact le_rfl
    · dsimp only [rootedGraphSpec]
      conv_lhs => simp only [Assn.iSup_mul]
      refine iSup_le fun g' => iSup_le fun xPtr' => iSup_le fun hp' =>
        iSup_le fun outPtr => iSup_le fun H => ?_
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ g') le_rfl)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ xPtr') le_rfl)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ hp') le_rfl)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ outPtr) le_rfl)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ H) le_rfl)
      intro h c hmem
      obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hL, hR⟩ := hmem
      obtain ⟨hL1, hL2, cL1, cL2, hdL, rfl, rfl, hA, hFree⟩ := hL
      rw [Nat.add_comm δ r, free_split_rm] at hFree
      obtain ⟨hF1, hF2, cF1, cF2, hdF, rfl, rfl, hFr, hFd⟩ := hFree
      obtain ⟨hP1, hP2, cP1, cP2, hdP, rfl, rfl, hPure, hBody⟩ :=
        (by
          have hassoc :
              (⌜args = [g', xPtr', X.length, hp'] ∧ hp' + 2 ≤ outPtr ∧
                  outPtr + H.encode.length ≤ o.value ∧
                  o.value ≤ hp' + T₁ (X.length, 0) G.size ∧
                  ∃ hnd : X.Nodup, IsBoundedReplacement m G X hnd H⌝ *
                Assn.list g' G.encode * Assn.list xPtr' X * (hp' ↦ outPtr) *
                (hp' + 1 ↦ H.encode.length) *
                Assn.block (hp' + 2) (outPtr - (hp' + 2)) *
                Assn.list outPtr H.encode *
                Assn.block (outPtr + H.encode.length) (o.value - (outPtr + H.encode.length))) =
              ⌜args = [g', xPtr', X.length, hp'] ∧ hp' + 2 ≤ outPtr ∧
                  outPtr + H.encode.length ≤ o.value ∧
                  o.value ≤ hp' + T₁ (X.length, 0) G.size ∧
                  ∃ hnd : X.Nodup, IsBoundedReplacement m G X hnd H⌝ *
                (Assn.list g' G.encode * Assn.list xPtr' X * (hp' ↦ outPtr) *
                (hp' + 1 ↦ H.encode.length) *
                Assn.block (hp' + 2) (outPtr - (hp' + 2)) *
                Assn.list outPtr H.encode *
                Assn.block (outPtr + H.encode.length) (o.value - (outPtr + H.encode.length))) := by ac_rfl
          rw [hassoc] at hA; exact hA)
      rcases hPure with ⟨⟨harg, hlo, hhi, hvle, hrep⟩, rfl, rfl⟩
      have hvle2 : o.value ≤ hp' + T₂ (X.length, 0) G.size := le_trans hvle (Nat.add_le_add_left hT _)
      have hPure2 : ⌜args = [g', xPtr', X.length, hp'] ∧ hp' + 2 ≤ outPtr ∧
          outPtr + H.encode.length ≤ o.value ∧
          o.value ≤ hp' + T₂ (X.length, 0) G.size ∧
          ∃ hnd : X.Nodup, IsBoundedReplacement m G X hnd H⌝ Heap.empty 0 :=
        ⟨⟨harg, hlo, hhi, hvle2, hrep⟩, rfl, rfl⟩
      have hd_fr : (Heap.empty.union hP2).Disjoint hF1 := (Heap.disjoint_union_right.mp hdL).1
      have hd_fd : (Heap.empty.union hP2).Disjoint hF2 := (Heap.disjoint_union_right.mp hdL).2
      have hd_1 : (Heap.empty.union hP2).union hF1 |>.Disjoint (hF2.union h2) := by
        rw [Heap.disjoint_union_left, Heap.disjoint_union_right, Heap.disjoint_union_right]
        refine ⟨⟨hd_fd, (Heap.disjoint_union_left.mp hd12).1⟩,
          ⟨hdF, (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd12).2).1⟩⟩
      have hu : ((Heap.empty.union hP2).union (hF1.union hF2)).union h2 =
          ((Heap.empty.union hP2).union hF1).union (hF2.union h2) := by
        simp only [Heap.union_assoc]
      have hgc : Assn.gc (hF2.union h2) (cF2 + c2) := by
        have h1 : 0 ≤ cF2 := (Assn.noDebt_list _ _) hF2 cF2 hFd
        have h2 : 0 ≤ c2 := by rcases hR with ⟨_, rfl⟩; exact Nat.cast_nonneg _
        change 0 ≤ cF2 + c2; wr_omega
      have hmain : (⌜args = [g', xPtr', X.length, hp'] ∧ hp' + 2 ≤ outPtr ∧
          outPtr + H.encode.length ≤ o.value ∧
          o.value ≤ hp' + T₂ (X.length, 0) G.size ∧
          ∃ hnd : X.Nodup, IsBoundedReplacement m G X hnd H⌝ *
        Assn.list g' G.encode * Assn.list xPtr' X * (hp' ↦ outPtr) *
        (hp' + 1 ↦ H.encode.length) *
        Assn.block (hp' + 2) (outPtr - (hp' + 2)) *
        Assn.list outPtr H.encode *
        Assn.block (outPtr + H.encode.length) (o.value - (outPtr + H.encode.length)) *
        Assn.free o.value r) ((Heap.empty.union hP2).union hF1) ((0 + cP2) + cF1) := by
        refine ⟨Heap.empty.union hP2, hF1, 0 + cP2, cF1, hd_fr, rfl, rfl, ?_, hFr⟩
        have hassoc2 :
            (⌜args = [g', xPtr', X.length, hp'] ∧ hp' + 2 ≤ outPtr ∧
                outPtr + H.encode.length ≤ o.value ∧
                o.value ≤ hp' + T₂ (X.length, 0) G.size ∧
                ∃ hnd : X.Nodup, IsBoundedReplacement m G X hnd H⌝ *
              Assn.list g' G.encode * Assn.list xPtr' X * (hp' ↦ outPtr) *
              (hp' + 1 ↦ H.encode.length) *
              Assn.block (hp' + 2) (outPtr - (hp' + 2)) *
              Assn.list outPtr H.encode *
              Assn.block (outPtr + H.encode.length) (o.value - (outPtr + H.encode.length))) =
            ⌜args = [g', xPtr', X.length, hp'] ∧ hp' + 2 ≤ outPtr ∧
                outPtr + H.encode.length ≤ o.value ∧
                o.value ≤ hp' + T₂ (X.length, 0) G.size ∧
                ∃ hnd : X.Nodup, IsBoundedReplacement m G X hnd H⌝ *
              (Assn.list g' G.encode * Assn.list xPtr' X * (hp' ↦ outPtr) *
              (hp' + 1 ↦ H.encode.length) *
              Assn.block (hp' + 2) (outPtr - (hp' + 2)) *
              Assn.list outPtr H.encode *
              Assn.block (outPtr + H.encode.length) (o.value - (outPtr + H.encode.length))) := by ac_rfl
        rw [hassoc2]
        exact ⟨Heap.empty, hP2, 0, cP2, hdP, rfl, rfl, hPure2, hBody⟩
      exact ⟨(Heap.empty.union hP2).union hF1, hF2.union h2, (0 + cP2) + cF1, cF2 + c2,
        hd_1, hu, by ring, hmain, hgc⟩
  · intro ρ
    dsimp only [rootedGraphSpec]
    simp only [Assn.mul_iSup]
    refine iSup_le fun g => iSup_le fun xPtr => iSup_le fun hp => ?_
    refine le_trans ?_ (le_iSup _ g)
    refine le_trans ?_ (le_iSup _ xPtr)
    refine le_trans ?_ (le_iSup _ hp)
    have hsp : T₂ (X.length, 0) G.size + r = T₁ (X.length, 0) G.size + (δ + r) := by
      dsimp only [δ]; wr_omega
    have hhp_eq : hp + T₂ (X.length, 0) G.size + r = hp + T₁ (X.length, 0) G.size + (δ + r) := by
      dsimp only [δ]; wr_omega
    have hcr : $ (T₂ (X.length, 0) G.size : ℤ) = $ (T₁ (X.length, 0) G.size : ℤ) * $ (δ : ℤ) := by
      rw [← Assn.credits_add]; congr 1; dsimp only [δ]; wr_omega
    rw [hsp, hhp_eq, hcr]
    exact le_of_eq (by ac_rfl)

private lemma rmFullRecBudget_mono_N (f C_gf : ℕ × ℕ → ℕ) (T_eb T_tc tLb : ℕ → ℕ)
    (C_roc : ℕ × ℕ × ℕ → ℕ → ℕ) (p : ℕ × ℕ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    rmFullRecBudget f C_gf T_eb T_tc tLb C_roc p N₁ ≤
      rmFullRecBudget f C_gf T_eb T_tc tLb C_roc p N₂ := by
  unfold rmFullRecBudget rmRecBudget
  have h1 := alEnvNat_mono (maxWitnessBelow (rmFullBaseWitness f C_gf T_eb T_tc tLb C_roc)) p
    (Nat.mul_le_mul_left (rmScale p.1) (Nat.add_le_add_right hN 1))
  have h2 := Nat.mul_le_mul_left (4 * (p.1 + 1)) h1
  have h3 := Nat.mul_le_mul_left (8 * rmScale p.1) (Nat.add_le_add_right hN 1)
  wr_omega

private lemma almostLinear_le_cube {T : ℕ × ℕ → ℕ → ℕ} (hT : AlmostLinear T) :
    ∃ C : ℕ × ℕ → ℕ, Computable C ∧ ∀ p N, C p ≤ N → ∀ n ≤ N, T p n ≤ (N + 2) ^ 3 := by
  obtain ⟨C2, hC2, hbd⟩ := hT
  refine ⟨fun p => C2 p 1, hC2.comp Computable.id (Computable.const 1), fun p N hCN n hn => ?_⟩
  have h1 := hbd p n 1
  simp only [Nat.cast_one] at h1
  have hn_le_N : ((n : ℝ) + 2) ≤ (N : ℝ) + 2 := by
    have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn
    wr_linarith
  have hbase_n : (0 : ℝ) ≤ (n : ℝ) + 2 := by wr_linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbase : (1 : ℝ) ≤ (N : ℝ) + 2 := by wr_linarith [Nat.cast_nonneg (α := ℝ) N]
  have hexp : (1 : ℝ) + 1 / ((1 : ℝ) + 1) ≤ 2 := by norm_num
  have hrpow1 : ((n : ℝ) + 2) ^ (1 + 1 / ((1 : ℝ) + 1)) ≤ ((N : ℝ) + 2) ^ (1 + 1 / ((1 : ℝ) + 1)) :=
    Real.rpow_le_rpow hbase_n hn_le_N (by norm_num)
  have hrpow2 : ((N : ℝ) + 2) ^ (1 + 1 / ((1 : ℝ) + 1)) ≤ ((N : ℝ) + 2) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hbase hexp
  have hrpow := le_trans hrpow1 hrpow2
  have hCNr : (C2 p 1 : ℝ) ≤ (N : ℝ) + 2 := by
    have : (C2 p 1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hCN
    wr_linarith
  have hreal : (T p n : ℝ) ≤ ((N : ℝ) + 2) ^ (3 : ℕ) := by
    have hsq : ((N : ℝ) + 2) ^ (2 : ℝ) = ((N : ℝ) + 2) * ((N : ℝ) + 2) := by
      rw [Real.rpow_two, sq]
    have hcube : ((N : ℝ) + 2) ^ (3 : ℕ) = ((N : ℝ) + 2) * (((N : ℝ) + 2) * ((N : ℝ) + 2)) := by
      ring
    rw [hcube]
    have hstep := le_trans h1 (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg _))
    rw [hsq] at hstep
    exact le_trans hstep (mul_le_mul_of_nonneg_right hCNr (by positivity))
  exact_mod_cast hreal

private lemma meets_rootedFolio_of_w0 {w : ℕ} {p : Program} {f : ℕ} {body : Stmt}
    {T : ℕ × ℕ → ℕ → ℕ} (hw : ¬ 1 < 2 ^ w) (hbody : p.procs[f]? = some body) :
    Meets w p f (rootedFolioSpec w T) := by
  refine ⟨body, hbody, fun ⟨d, G, X, r⟩ args st ω h hf c hP => ?_⟩
  exfalso
  obtain ⟨_, _, _, _, _, _, _, _, hS⟩ := hP
  obtain ⟨g, hS⟩ := (Assn.iSup_apply _ _ _).mp hS
  obtain ⟨xPtr, hS⟩ := (Assn.iSup_apply _ _ _).mp hS
  obtain ⟨hp, hS⟩ := (Assn.iSup_apply _ _ _).mp hS
  obtain ⟨_, _, _, _, _, _, _, hS, _⟩ := hS
  obtain ⟨_, _, _, _, _, _, _, hS, _⟩ := hS
  obtain ⟨_, _, _, _, _, _, _, hS, _⟩ := hS
  obtain ⟨_, _, _, _, _, _, _, hPure, _⟩ := hS
  have hgW : g + G.encode.length < 2 ^ w := hPure.1.2.2.2.2.1
  have hlen : G.encode.length = 2 + 2 * G.m := graph_encode_length G
  wr_omega

private lemma meets_rootedQuery_of_w0 {w : ℕ} {p : Program} {f : ℕ} {body : Stmt}
    {T : ℕ × ℕ → ℕ → ℕ} (hw : ¬ 1 < 2 ^ w) (hbody : p.procs[f]? = some body) :
    Meets w p f (rootedQuerySpec w T) := by
  refine ⟨body, hbody, fun ⟨d, G, X, allowed, r⟩ args st ω h hf c hP => ?_⟩
  exfalso
  obtain ⟨_, _, _, _, _, _, _, _, hS⟩ := hP
  obtain ⟨g, hS⟩ := (Assn.iSup_apply _ _ _).mp hS
  obtain ⟨xPtr, hS⟩ := (Assn.iSup_apply _ _ _).mp hS
  obtain ⟨alPtr, hS⟩ := (Assn.iSup_apply _ _ _).mp hS
  obtain ⟨hp, hS⟩ := (Assn.iSup_apply _ _ _).mp hS
  obtain ⟨_, _, _, _, _, _, _, hS, _⟩ := hS
  obtain ⟨_, _, _, _, _, _, _, hS, _⟩ := hS
  obtain ⟨_, _, _, _, _, _, _, hS, _⟩ := hS
  obtain ⟨_, _, _, _, _, _, _, hS, _⟩ := hS
  obtain ⟨_, _, _, _, _, _, _, hPure, _⟩ := hS
  have hgW : g + G.encode.length < 2 ^ w := hPure.1.2.2.2.2.2.1
  have hlen : G.encode.length = 2 + 2 * G.m := graph_encode_length G
  wr_omega

private lemma meets_rootedGraph_of_w0 {w : ℕ} {p : Program} {f : ℕ} {body : Stmt}
    {m : ℕ → ℕ} {T : ℕ × ℕ → ℕ → ℕ} (hw : ¬ 1 < 2 ^ w) (hbody : p.procs[f]? = some body) :
    Meets w p f (rootedGraphSpec w m T) := by
  refine ⟨body, hbody, fun ⟨G, X, r⟩ args st ω h hf c hP => ?_⟩
  exfalso
  obtain ⟨_, _, _, _, _, _, _, _, hS⟩ := hP
  obtain ⟨g, hS⟩ := (Assn.iSup_apply _ _ _).mp hS
  obtain ⟨xPtr, hS⟩ := (Assn.iSup_apply _ _ _).mp hS
  obtain ⟨hp, hS⟩ := (Assn.iSup_apply _ _ _).mp hS
  obtain ⟨_, _, _, _, _, _, _, hS, _⟩ := hS
  obtain ⟨_, _, _, _, _, _, _, hS, _⟩ := hS
  obtain ⟨_, _, _, _, _, _, _, hS, _⟩ := hS
  obtain ⟨_, _, _, _, _, _, _, hPure, _⟩ := hS
  have hgW : g + G.encode.length < 2 ^ w := hPure.1.2.2.2.2.1
  have hlen : G.encode.length = 2 + 2 * G.m := graph_encode_length G
  wr_omega

/-! ## Section 2: Unified internal module `rmInternalMod` -/

/-- Compact-helper base module expected by `rmCompValMod`, `rmCompModelMod`, `rmRecValMod`, and
`rmRecFullMod`. -/
private def rmCompactBaseMod : Module String := ⟨[
  ("buildEmbR", fun _ => buildEmbR),
  ("emitVertPairs", fun _ => emitVertPairs),
  ("emitEdgePairs", fun _ => emitEdgePairs),
  ("writeLocalIds", fun _ => writeLocalIds),
  ("emitPieceGraph", fun _ => emitPieceGraph),
  ("emitReplacement", fun _ => emitReplacement),
  ("compactPhase1", fun idx => compactPhase1
    (idx "incBuild") (idx "inducedSubgraph") (idx "buildEmbR") (idx "compOff")),
  ("compactBucket", fun idx => compactBucket
    (idx "emitVertPairs") (idx "emitEdgePairs") (idx "adjBuild"))
]⟩

private lemma rmCompactBaseMod_noRand : rmCompactBaseMod.NoRand := by
  unfold rmCompactBaseMod; wram_no_rand

/-- Ordered list of all 23 internal modules forming `RootedMinor` (independent of parameters). -/
private def rmInternalMods (rocModelName rocValName lbName bmName ebName tcName : String) :
    List (Module String) := [
  genericFolioMod,
  Wram.compOffMod,
  Wram.inducedMod,
  adjMod,
  rmCompactBaseMod,
  fewerNamesBaseMod,
  rowIsoMod,
  rowModelMod,
  realizeMod,
  tableQueryMod,
  genericToTableMod,
  cliqueGroupMod,
  rmCliqueMod rocModelName "genericFolio",
  rmRealizeMod,
  glueAlgoMod,
  trimTreeMod,
  liftLocalDecompMod,
  liftMod,
  rmCompValMod "rm_recVal",
  rmCompModelMod "rm_recFull",
  rmRecValMod bmName lbName rocValName,
  rmRecFullMod ebName tcName lbName,
  rmQueryMod "rm_recFull"
]

/-- Single deterministic internal `Module String` bundling all Lemma 14.1, Lemma 14.2, and table
operation procedures (referencing the six external entries by name). -/
private def rmInternalMod (rocModelName rocValName lbName bmName ebName tcName : String) :
    Module String :=
  ⟨linkProcs (rmInternalMods rocModelName rocValName lbName bmName ebName tcName)⟩

private lemma rmInternalMod_noRand (rocModelName rocValName lbName bmName ebName tcName : String) :
    (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).NoRand := by
  intro q hq idx
  simp only [rmInternalMod, rmInternalMods, linkProcs, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hq
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq |
    hq | hq | hq | hq | hq | hq | hq | hq
  · exact genericFolioMod_noRand q hq idx
  · exact Wram.compOffMod_noRand q hq idx
  · exact Wram.inducedMod_noRand q hq idx
  · exact adjMod_noRand q hq idx
  · exact rmCompactBaseMod_noRand q hq idx
  · exact fewerNamesBaseMod_noRand q hq idx
  · exact rowIsoMod_noRand q hq idx
  · exact rowModelMod_noRand q hq idx
  · exact realizeMod_noRand q hq idx
  · exact tableQueryMod_noRand q hq idx
  · exact genericToTableMod_noRand q hq idx
  · exact cliqueGroupMod_noRand q hq idx
  · exact rmCliqueMod_noRand _ _ q hq idx
  · exact rmRealizeMod_noRand q hq idx
  · exact glueAlgoMod_noRand q hq idx
  · exact trimTreeMod_noRand q hq idx
  · exact liftLocalDecompMod_noRand q hq idx
  · exact liftMod_noRand q hq idx
  · exact rmCompValMod_noRand _ q hq idx
  · exact rmCompModelMod_noRand _ q hq idx
  · exact rmRecValMod_noRand _ _ _ q hq idx
  · exact rmRecFullMod_noRand _ _ _ q hq idx
  · exact rmQueryMod_noRand _ q hq idx

private lemma not_mem_of_elem_false {a : String} {t : List String} (h : t.elem a = false) : a ∉ t := by
  simpa only [List.elem_eq_mem, decide_eq_false_iff_not] using h

private def noDupStrB : List String → Bool
  | [] => true
  | a :: t => !t.elem a && noDupStrB t

private lemma nodup_of_noDupStrB : ∀ l : List String, noDupStrB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    simp only [noDupStrB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨not_mem_of_elem_false h.1, nodup_of_noDupStrB t h.2⟩

private def disjStrB (l₁ l₂ : List String) : Bool :=
  l₁.all fun s => !l₂.elem s

private lemma disj_of_disjStrB {l₁ l₂ : List String} (h : disjStrB l₁ l₂ = true) :
    ∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b := by
  intro a ha b hb hab
  subst hab
  have h1 := List.all_eq_true.mp h a ha
  simp only [Bool.not_eq_true'] at h1
  exact not_mem_of_elem_false h1 hb

private def gfNameList : List String :=
  ["genericFolio",
   "gfEmitRowVerts", "gfEmitRowTrees", "gfEmitRowJEdges",
   "gfEmitOneRow", "gfEmitAllRows", "gfRunFind", "gfPrepPhase2", "gfRunBuild", "gfRunEmit", "gfRunBuildEmit",
   "gfNextComb", "gfGenSubTable", "gfOdomNext", "gfFillPairs",
   "gfBuildConstBuf", "gfEmitEdgeSubsets", "gfGenRowTableStep", "gfGenRowTableRN", "gfGenRowTable",
   "gfBranchBfsOne", "gfBuildBrId", "gfBranchForest", "gfFillJoinMat",
   "gfCopyTwo", "gfAssembleMatchedHdr", "gfAssembleMatchedCopy", "gfAssembleMatchedStep", "gfAssembleMatched", "gfAssembleUnmatched", "gfAssembleClique",
   "gfMarkX", "gfCollectAvail", "gfBuildContracted", "gfTryExit", "gfFindWitness",
   "flowBfsScanOut", "flowBfsRound", "flowAugRemove", "flowAugAdd",
   "flowWriteOnePath", "flowWritePaths", "flowWriteSep", "disjointPaths",
   "incCount", "incFill", "incBuild",
   "copy", "copyDown", "fill", "equal", "reverse", "sum", "argmax", "prefixSums", "copySlice",
   "stackNew", "stackPush", "stackPop", "stackSize",
   "queueNew", "enqueue", "dequeue", "queueSize"]

private lemma gf_names_eq : genericFolioMod.names = gfNameList := rfl

private def rmTailMods (rocModelName rocValName lbName bmName ebName tcName : String) :
    List (Module String) := [
  Wram.compOffMod,
  Wram.inducedMod,
  adjMod,
  rmCompactBaseMod,
  fewerNamesBaseMod,
  rowIsoMod,
  rowModelMod,
  realizeMod,
  tableQueryMod,
  genericToTableMod,
  cliqueGroupMod,
  rmCliqueMod rocModelName "genericFolio",
  rmRealizeMod,
  glueAlgoMod,
  trimTreeMod,
  liftLocalDecompMod,
  liftMod,
  rmCompValMod "rm_recVal",
  rmCompModelMod "rm_recFull",
  rmRecValMod bmName lbName rocValName,
  rmRecFullMod ebName tcName lbName,
  rmQueryMod "rm_recFull"
]

private def rmTailNameList : List String :=
  (rmTailMods "" "" "" "" "" "").flatMap Module.names

private lemma rmTailMods_names_eq (rocModelName rocValName lbName bmName ebName tcName : String) :
    ((linkProcs (rmTailMods rocModelName rocValName lbName bmName ebName tcName)).map Prod.fst) =
    rmTailNameList := by
  simp only [rmTailNameList, rmTailMods, linkProcs, Module.names,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append]
  simp only [rmCliqueMod, rmRecValMod, rmRecFullMod, List.map_cons, List.map_nil]

private lemma rmInternalMod_names_eq (rocModelName rocValName lbName bmName ebName tcName : String) :
    (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).names =
    gfNameList ++ rmTailNameList := by
  have h1 : (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).names =
      genericFolioMod.names ++
        ((linkProcs (rmTailMods rocModelName rocValName lbName bmName ebName tcName)).map Prod.fst) := by
    simp only [rmInternalMod, rmInternalMods, rmTailMods, linkProcs, Module.names,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append]
  rw [h1, gf_names_eq, rmTailMods_names_eq]

private lemma rmInternalMod_names_nodup (rocModelName rocValName lbName bmName ebName tcName : String) :
    (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).names.Nodup := by
  rw [rmInternalMod_names_eq, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [← gf_names_eq]; exact genericFolioMod_names_nodup
  · exact nodup_of_noDupStrB rmTailNameList (by decide)
  · exact disj_of_disjStrB (by decide)

private lemma rmInternalMod_not_ext (rocModelName rocValName lbName bmName ebName tcName : String) :
    ∀ s ∈ (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).names,
      s.toList.take 4 ≠ ['e', 'x', 't', '_'] := by
  rw [rmInternalMod_names_eq]
  have h1 : (gfNameList.all fun s => decide (s.toList.take 4 ≠ ['e', 'x', 't', '_'])) = true := by decide
  have h2a : ((rmTailNameList.take 50).all fun s => decide (s.toList.take 4 ≠ ['e', 'x', 't', '_'])) = true := by decide
  have h2b : ((rmTailNameList.drop 50).all fun s => decide (s.toList.take 4 ≠ ['e', 'x', 't', '_'])) = true := by decide
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · exact of_decide_eq_true (List.all_eq_true.mp h1 s hs)
  · rw [← List.take_append_drop 50 rmTailNameList, List.mem_append] at hs
    rcases hs with hs | hs
    · exact of_decide_eq_true (List.all_eq_true.mp h2a s hs)
    · exact of_decide_eq_true (List.all_eq_true.mp h2b s hs)

private lemma placed_of_mem_rmInternalMods {rocModelName rocValName lbName bmName ebName tcName : String}
    {m : Module String} {prog : Program} {idx : String → ℕ}
    (hP : (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).Placed prog idx)
    (hm : m ∈ rmInternalMods rocModelName rocValName lbName bmName ebName tcName) :
    m.Placed prog idx :=
  fun n b hq => hP n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)

private lemma placed_of_mem_genericFolio {m : Module String} {prog : Program} {idx : String → ℕ}
    (hP : genericFolioMod.Placed prog idx) (hm : m ∈ genericFolioMods) :
    m.Placed prog idx :=
  fun n b hq => hP n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)

/-! ## Section 3: Modular placement proofs for the internal subsystems -/

private structure RmBasePlaced (w : ℕ) (prog : Program) (idx : String → ℕ) : Prop where
  hfill : Meets w prog (idx "fill") ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)
  hfill17 : Meets w prog (idx "fill") ((fillSpec w).withCost fun x _ => 17 * x.1.length + 10)
  hcopy : Meets w prog (idx "copy") ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)
  hcopy18 : Meets w prog (idx "copy") ((copySpec w).withCost fun x _ => 18 * x.1.length + 12)
  hcopySlice : Meets w prog (idx "copySlice") ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)
  hpre : Meets w prog (idx "prefixSums") ((prefixSumsSpec w).withCost fun x _ => 22 * x.length + 15)
  hadj : Meets w prog (idx "adjBuild") ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length)
  hcompPh1 : Meets w prog (idx "compactPhase1") (compactPhase1Spec w)
  hcompPh1F : Meets w prog (idx "compactPhase1") (compactPhase1FullSpec w)
  hcompBuck : Meets w prog (idx "compactBucket") (compactBucketSpec w)
  hwriteLid : Meets w prog (idx "writeLocalIds") ((writeLocalIdsSpec w).withCost fun x _ =>
    45 * ((x.2.1 x.2.2.2.1).length + (x.2.2.1 x.2.2.2.1).length) + 45)
  hemitPc : Meets w prog (idx "emitPieceGraph") ((emitPieceGraphSpec w).withCost fun x _ =>
    80 * (pieceEdgeIds x.1 x.2.1 x.2.2.2.1 x.2.2.2.2.1).length + 40)
  hemitRep : Meets w prog (idx "emitReplacement") ((emitReplacementSpec w).withCost fun x _ =>
    110 * x.1.m + 30)
  hgenRowTbl : Meets w prog (idx "gfGenRowTable") ((gfGenRowTableSpec w).withCost fun x _ =>
    gfGenRowTableCost x.1 x.2)
  hodom : Meets w prog (idx "gfOdomNext") ((gfOdomNextSpec w).withCost fun x _ => gfOdomNextCost x.1)
  hfillPairs : Meets w prog (idx "gfFillPairs") ((gfFillPairsSpec w).withCost fun x _ => gfFillPairsCost x.1)
  hgenFolio : Meets w prog (idx "genericFolio")
    (genericFolioSpec w fun x => genericFolioBudConst x.1 x.2)

private lemma placed_base {w : ℕ} {prog : Program} {idx : String → ℕ}
    {rocModelName rocValName lbName bmName ebName tcName : String}
    (hw1 : 1 < 2 ^ w)
    (hP : (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).Placed prog idx) :
    RmBasePlaced w prog idx := by
  have hP_gf : genericFolioMod.Placed prog idx :=
    placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hP_arr : arrayMod.Placed prog idx :=
    placed_of_mem_genericFolio hP_gf (by simp [genericFolioMods])
  have hP_inc : Wram.incMod.Placed prog idx :=
    placed_of_mem_genericFolio hP_gf (by simp [genericFolioMods])
  have hP_tbl : gfTablesMod.Placed prog idx :=
    placed_of_mem_genericFolio hP_gf (by simp [genericFolioMods])
  have hP_off : Wram.compOffMod.Placed prog idx :=
    placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hP_ind : Wram.inducedMod.Placed prog idx :=
    placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hP_adj : adjMod.Placed prog idx :=
    placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hP_cb : rmCompactBaseMod.Placed prog idx :=
    placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hfill := fill_meets (w := w) (arrayMod_get hP_arr (n := "fill") (by simp [arrayMod]))
  have hfill17 : Meets w prog (idx "fill") ((fillSpec w).withCost fun x _ => 17 * x.1.length + 10) :=
    meets_withCost_mono (fun x _ => by wr_omega) hfill
  have hcopy := copy_meets (w := w) (arrayMod_get hP_arr (n := "copy") (by simp [arrayMod]))
  have hcopy18 : Meets w prog (idx "copy") ((copySpec w).withCost fun x _ => 18 * x.1.length + 12) :=
    meets_withCost_mono (fun x _ => by wr_omega) hcopy
  have hcopySlice := copySlice_meets (w := w) (arrayMod_get hP_arr (n := "copySlice") (by simp [arrayMod]))
  have hpre := prefixSums_meets (w := w) (arrayMod_get hP_arr (n := "prefixSums") (by simp [arrayMod]))
  have hadj := adjBuild_meets
    (hP_adj.get (n := "adjBuild") (b := fun idx => adjBuild (idx "adjCount") (idx "prefixSums") (idx "adjFill")) (by simp [adjMod]))
    (adjCount_meets hw1 (hP_adj.get (n := "adjCount") (b := fun _ => adjCount) (by simp [adjMod])))
    hpre
    (adjFill_meets hw1 (hP_adj.get (n := "adjFill") (b := fun _ => adjFill) (by simp [adjMod])))
  have hinc := Wram.incBuild_meets hw1
    (hP_inc.get (n := "incBuild") (b := fun idx => Wram.incBuild (idx "incCount") (idx "prefixSums") (idx "incFill")) (by simp [Wram.incMod]))
    (Wram.incCount_meets hw1 (hP_inc.get (n := "incCount") (b := fun _ => Wram.incCount) (by simp [Wram.incMod])))
    hpre
    (Wram.incFill_meets hw1 (hP_inc.get (n := "incFill") (b := fun _ => Wram.incFill) (by simp [Wram.incMod])))
  have hind := Wram.inducedSubgraph_meets hw1
    (hP_ind.get (n := "inducedSubgraph") (b := fun _ => Wram.inducedSubgraph) (by simp [Wram.inducedMod]))
  have hoff := Wram.compOff_meets hw1
    (hP_off.get (n := "compOff") (b := fun idx => Wram.compOff (idx "compOffLoop")) (by simp [Wram.compOffMod]))
    (Wram.compOffLoop_meets hw1
      (hP_off.get (n := "compOffLoop") (b := fun idx => Wram.compOffLoop (idx "compOffBfs")) (by simp [Wram.compOffMod]))
      (Wram.compOffBfs_meets hw1
        (hP_off.get (n := "compOffBfs") (b := fun idx => Wram.compOffBfs (idx "compOffScan")) (by simp [Wram.compOffMod]))
        (Wram.compOffScan_meets hw1 (hP_off.get (n := "compOffScan") (b := fun _ => Wram.compOffScan) (by simp [Wram.compOffMod])))))
  have hemb := buildEmbR_meets (w := w) (hP_cb.get (n := "buildEmbR") (b := fun _ => buildEmbR) (by simp [rmCompactBaseMod]))
  have hph1_proc := hP_cb.get (n := "compactPhase1")
    (b := fun idx => compactPhase1 (idx "incBuild") (idx "inducedSubgraph") (idx "buildEmbR") (idx "compOff"))
    (by simp [rmCompactBaseMod])
  have hcompPh1 := compactPhase1_meets hph1_proc hinc hind hemb hoff
  have hcompPh1F := compactPhase1Full_meets hph1_proc hinc hind hemb hoff
  have hcompBuck := compactBucket_meets
    (hP_cb.get (n := "compactBucket")
      (b := fun idx => compactBucket (idx "emitVertPairs") (idx "emitEdgePairs") (idx "adjBuild"))
      (by simp [rmCompactBaseMod]))
    (emitVertPairs_meets (hP_cb.get (n := "emitVertPairs") (b := fun _ => emitVertPairs) (by simp [rmCompactBaseMod])))
    (emitEdgePairs_meets (hP_cb.get (n := "emitEdgePairs") (b := fun _ => emitEdgePairs) (by simp [rmCompactBaseMod])))
    hadj
  have hwriteLid := writeLocalIds_meets (w := w)
    (hP_cb.get (n := "writeLocalIds") (b := fun _ => writeLocalIds) (by simp [rmCompactBaseMod]))
  have hemitPc := emitPieceGraph_meets (w := w)
    (hP_cb.get (n := "emitPieceGraph") (b := fun _ => emitPieceGraph) (by simp [rmCompactBaseMod]))
  have hemitRep := emitReplacement_meets (w := w)
    (hP_cb.get (n := "emitReplacement") (b := fun _ => emitReplacement) (by simp [rmCompactBaseMod]))
  have hodom := gfOdomNext_meets (w := w) (hP_tbl.get (n := "gfOdomNext") (b := fun _ => gfOdomNext) (by simp [gfTablesMod]))
  have hfillPairs := gfFillPairs_meets (w := w) (hP_tbl.get (n := "gfFillPairs") (b := fun _ => gfFillPairs) (by simp [gfTablesMod]))
  have hcopySlice25 : Meets w prog (idx "copySlice") ((copySliceSpec w).withCost fun x _ => 25 * x.2.2.2.2 + 20) :=
    meets_withCost_mono (fun x _ => by wr_omega) hcopySlice
  have hbuildC := gfBuildConstBuf_meets (w := w)
    (hP_tbl.get (n := "gfBuildConstBuf") (b := fun _ => gfBuildConstBuf) (by simp [gfTablesMod]))
  have hemitE := gfEmitEdgeSubsets_meets (w := w)
    (hP_tbl.get (n := "gfEmitEdgeSubsets")
      (b := fun idx => gfEmitEdgeSubsets (idx "copySlice") (idx "fill") (idx "gfOdomNext")) (by simp [gfTablesMod]))
    hcopySlice25 hfill hodom
  have hgenRowStep := gfGenRowTableStep_meets (w := w)
    (hP_tbl.get (n := "gfGenRowTableStep")
      (b := fun idx => gfGenRowTableStep (idx "gfOdomNext") (idx "gfBuildConstBuf") (idx "gfEmitEdgeSubsets"))
      (by simp [gfTablesMod]))
    hodom hbuildC hemitE
  have hgenRowRN := gfGenRowTableRN_meets (w := w)
    (hP_tbl.get (n := "gfGenRowTableRN")
      (b := fun idx => gfGenRowTableRN (idx "fill") (idx "gfFillPairs") (idx "gfGenRowTableStep"))
      (by simp [gfTablesMod]))
    hfill hfillPairs hgenRowStep
  have hgenRowTbl := gfGenRowTable_meets (w := w)
    (hP_tbl.get (n := "gfGenRowTable") (b := fun idx => gfGenRowTable (idx "gfGenRowTableRN")) (by simp [gfTablesMod]))
    hgenRowRN
  exact ⟨hfill, hfill17, hcopy, hcopy18, hcopySlice, hpre, hadj, hcompPh1, hcompPh1F, hcompBuck,
    hwriteLid, hemitPc, hemitRep, hgenRowTbl, hodom, hfillPairs, genericFolioMod_meets hP_gf⟩

private structure RmTablePlaced (w : ℕ) (prog : Program) (idx : String → ℕ)
    (T_roc : ℕ × ℕ × ℕ → ℕ → ℕ) : Prop where
  hskipEnc : Meets w prog (idx "rm_skipEncLists") ((rmSkipEncListsSpec w).withCost fun x _ => rmSkipEncListsCost x.length)
  hrowIso : Meets w prog (idx "rm_rowIsoCheck") ((rowIsoCheckSpec w).withCost fun x _ => rowIsoCheckCost x.1 x.2.1 x.2.2)
  hskipSrc : Meets w prog (idx "rm_skipSrcEntry") ((skipSrcEntrySpec w).withCost fun ent _ => skipSrcEntryCost ent)
  htblHit : Meets w prog (idx "rm_tableLookupHit") ((tableLookupHitSpec w).withCost fun x _ =>
    tableLookupHitCost x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1)
  htblLu : Meets w prog (idx "rm_tableLookup") ((tableLookupSpec w).withCost fun x _ =>
    tableLookupCost x.1 x.2.1 x.2.2.1)
  hsolveRoc : Meets w prog (idx "rm_solveRowsOrClique")
    ((rmSolveRowsOrCliqueSpec w T_roc fun x => genericFolioBudConst x.1 x.2).withCost fun x _ =>
      rmSolveRowsOrCliqueCost T_roc (fun x => genericFolioBudConst x.1 x.2)
        x.2.1.length x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.1 x.1.n x.1.size)
  hrealize : Meets w prog (idx "rm_realizeFromSrc") ((realizeFromSrcSpec w).withCost fun x _ =>
    realizeFromSrcCost x.2.1.length x.2.2.1 x.2.2.2.1 x.1.n x.1.m x.2.2.2.2.2.1)
  hfillEdgeMeta : Meets w prog (idx "rm_fillPieceEdgeMeta") ((fillPieceEdgeMetaSpec w).withCost fun x _ =>
    fillPieceEdgeMetaCost x.2.1.m)
  hcopyPorts : Meets w prog (idx "rm_copyMappedPorts") ((copyMappedPortsSpec w).withCost fun x _ =>
    copyMappedPortsCost (x.2.1 x.2.2.1).length)
  hcopyOrigV : Meets w prog (idx "rm_copyOrigVerts") ((copyOrigVertsSpec w).withCost fun x _ =>
    copyOrigVertsCost (x.2.1 x.2.2.2).length (x.2.2.1 x.2.2.2).length)
  hbuildX : Meets w prog (idx "rm_buildNamedX") ((buildNamedXSpec w).withCost fun x _ =>
    buildNamedXCost x.1.length)
  htrim : Meets w prog (idx "rm_trimBranchTree") ((trimBranchTreeSpec w).withCost fun x _ =>
    trimBranchTreeCost x.2.1.length x.2.2.length)

private lemma placed_table_and_realize {w : ℕ} {prog : Program} {idx : String → ℕ}
    {rocModelName rocValName lbName bmName ebName tcName : String}
    {T_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hP : (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).Placed prog idx)
    (hB : RmBasePlaced w prog idx)
    (hRocModel : Meets w prog (idx rocModelName) (rowsOrCliqueSpec w T_roc)) :
    RmTablePlaced w prog idx T_roc := by
  have hP_fn : fewerNamesBaseMod.Placed prog idx := placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hP_iso : rowIsoMod.Placed prog idx := placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hP_rm : rowModelMod.Placed prog idx := placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hP_rl : realizeMod.Placed prog idx := placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hP_tq : tableQueryMod.Placed prog idx := placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hP_gt : genericToTableMod.Placed prog idx := placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hP_cg : cliqueGroupMod.Placed prog idx := placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hP_clq : (rmCliqueMod rocModelName "genericFolio").Placed prog idx :=
    placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hP_rmrl : rmRealizeMod.Placed prog idx := placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hP_glue : glueAlgoMod.Placed prog idx := placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hP_trim : trimTreeMod.Placed prog idx := placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  -- fewerNamesBaseMod
  have hskipEnc := rmSkipEncLists_meets (w := w)
    (hP_fn.get (n := "rm_skipEncLists") (b := fun _ => skipEncListsProg) (by simp [fewerNamesBaseMod]))
  have hidxEnc := indexEncLists_meets (w := w)
    (hP_fn.get (n := "rm_indexEncLists") (b := fun _ => indexEncListsProg) (by simp [fewerNamesBaseMod]))
  have hemitPerm := emitPermEncLists_meets
    (hP_fn.get (n := "rm_emitPermEncLists") (b := fun idx => emitPermEncListsProg (idx "copy")) (by simp [fewerNamesBaseMod]))
    hB.hcopy18
  have hfindEdge := findMatchingEdge_meets (w := w)
    (hP_fn.get (n := "rm_findMatchingEdge") (b := fun _ => findMatchingEdgeProg) (by simp [fewerNamesBaseMod]))
  have hpull := pullbackWitness_meets
    (hP_fn.get (n := "rm_pullbackWitness")
      (b := fun idx => pullbackWitnessProg (idx "rm_indexEncLists") (idx "rm_emitPermEncLists") (idx "rm_findMatchingEdge"))
      (by simp [fewerNamesBaseMod]))
    hidxEnc hemitPerm hfindEdge
  -- rowIsoMod
  have hfillAdj := fillAdjMat_meets
    (hP_iso.get (n := "rm_fillAdjMat") (b := fun idx => fillAdjMatProg (idx "fill")) (by simp [rowIsoMod]))
    hB.hfill
  have hfillLbl := fillLabelOfName_meets
    (hP_iso.get (n := "rm_fillLabelOfName") (b := fun idx => fillLabelOfNameProg (idx "fill")) (by simp [rowIsoMod]))
    hB.hfill
  have hisoPerm := isRowIsoPerm_meets (w := w)
    (hP_iso.get (n := "rm_isRowIsoPerm") (b := fun _ => isRowIsoPermProg) (by simp [rowIsoMod]))
  have hrowIso := rowIsoCheck_meets
    (hP_iso.get (n := "rm_rowIsoCheck")
      (b := fun idx => rowIsoCheckProg (idx "fill") (idx "rm_fillAdjMat") (idx "rm_fillLabelOfName")
        (idx "rm_isRowIsoPerm") (idx "gfOdomNext")) (by simp [rowIsoMod]))
    hB.hfill hfillAdj hfillLbl hisoPerm hB.hodom
  -- rowModelMod
  have hbrConn := branchConn_meets
    (hP_rm.get (n := "rm_branchConn")
      (b := fun idx => branchConnProg (idx "fill") (idx "copy") (idx "rm_reachStep")) (by simp [rowModelMod]))
    hB.hfill hB.hcopy18
    (reachStep_meets (w := w) (hP_rm.get (n := "rm_reachStep") (b := fun _ => reachStepProg) (by simp [rowModelMod])))
  have hassM := assignIsModel_meets
    (hP_rm.get (n := "rm_assignIsModel")
      (b := fun idx => assignIsModelProg (idx "rm_branchConn") (idx "rm_hasEdgeBetween")) (by simp [rowModelMod]))
    hbrConn
    (hasEdgeBetween_meets (w := w) (hP_rm.get (n := "rm_hasEdgeBetween") (b := fun _ => hasEdgeBetweenProg) (by simp [rowModelMod])))
  have hrowHas := rowHasModel_meets
    (hP_rm.get (n := "rm_rowHasModel")
      (b := fun idx => rowHasModelProg (idx "fill") (idx "rm_fillLabelOfName") (idx "rm_assignIsModel") (idx "gfOdomNext"))
      (by simp [rowModelMod]))
    hB.hfill hfillLbl hassM hB.hodom
  -- realizeMod
  have hspecToRow := specToRow_meets
    (hP_rl.get (n := "rm_specToRow") (b := fun idx => specToConcreteRowProg (idx "copy")) (by simp [realizeMod]))
    hB.hcopy18
  have hfillBits := fillGraphFromBits_meets
    (hP_rl.get (n := "rm_fillGraphFromBits") (b := fun idx => fillGraphFromBitsProg (idx "fill")) (by simp [realizeMod]))
    hB.hfill
  have hemitBits := emitGraphFromBits_meets (w := w)
    (hP_rl.get (n := "rm_emitGraphFromBits") (b := fun _ => emitGraphFromBitsProg) (by simp [realizeMod]))
  have hscanTbl := scanRowTable_meets
    (hP_rl.get (n := "rm_scanRowTable")
      (b := fun idx => scanRowTableProg (idx "rm_specToRow") (idx "rm_rowHasModel")) (by simp [realizeMod]))
    hspecToRow hrowHas
  have hchkMat := checkGraphMatches_meets
    (hP_rl.get (n := "rm_checkGraphMatches")
      (b := fun idx => checkGraphMatchesProg (idx "rm_scanRowTable")) (by simp [realizeMod]))
    hscanTbl
  have htryOrd := tryOrderN_meets
    (hP_rl.get (n := "rm_tryOrderN")
      (b := fun idx => tryOrderNProg (idx "fill") (idx "gfFillPairs") (idx "gfOdomNext")
        (idx "rm_fillGraphFromBits") (idx "rm_checkGraphMatches") (idx "rm_emitGraphFromBits")) (by simp [realizeMod]))
    hB.hfill hB.hfillPairs hB.hodom hfillBits hchkMat hemitBits
  -- tableQueryMod
  have hskipSrc := skipSrcEntry_meets
    (hP_tq.get (n := "rm_skipSrcEntry") (b := fun idx => skipSrcEntryProg (idx "rm_skipEncLists")) (by simp [tableQueryMod]))
    hskipEnc
  have hscanSrc := scanRowInSrc_meets
    (hP_tq.get (n := "rm_scanRowInSrc")
      (b := fun idx => scanRowInSrcProg (idx "rm_rowIsoCheck") (idx "rm_skipSrcEntry")) (by simp [tableQueryMod]))
    hrowIso hskipSrc
  have htblHit := tableLookupHit_meets
    (hP_tq.get (n := "rm_tableLookupHit")
      (b := fun idx => tableLookupHitProg (idx "rm_skipEncLists") (idx "rm_pullbackWitness")) (by simp [tableQueryMod]))
    hskipEnc hpull
  have htblLu := tableLookup_meets
    (hP_tq.get (n := "rm_tableLookup")
      (b := fun idx => tableLookupProg (idx "rm_rowIsoCheck") (idx "rm_tableLookupHit") (idx "rm_skipSrcEntry"))
      (by simp [tableQueryMod]))
    hrowIso htblHit hskipSrc
  have hextVec := extractFolioVec_meets
    (hP_tq.get (n := "rm_extractFolioVec")
      (b := fun idx => extractFolioVecProg (idx "rm_specToRow") (idx "rm_scanRowInSrc")) (by simp [tableQueryMod]))
    hspecToRow hscanSrc
  -- genericToTableMod
  have hinitX := initXIdx_meets (w := w)
    (hP_gt.get (n := "rm_initXIdx") (b := fun _ => initXIdxProg) (by simp [genericToTableMod]))
  have hscanBr := scanChunkBranches_meets
    (hP_gt.get (n := "rm_scanChunkBranches")
      (b := fun idx => scanChunkBranchesProg (idx "rm_scanOneChunkBranch")) (by simp [genericToTableMod]))
    (scanOneChunkBranch_meets (w := w) (hP_gt.get (n := "rm_scanOneChunkBranch") (b := fun _ => scanOneChunkBranchProg) (by simp [genericToTableMod])))
  have hrecon := reconstructOneChunk_meets
    (hP_gt.get (n := "rm_reconstructOneChunk")
      (b := fun idx => reconstructOneChunkProg (idx "rm_scanChunkBranches") (idx "rm_skipEncLists")
        (idx "rm_emitChunkEdges") (idx "copy")) (by simp [genericToTableMod]))
    hscanBr hskipEnc
    (emitChunkEdges_meets (w := w) (hP_gt.get (n := "rm_emitChunkEdges") (b := fun _ => emitChunkEdgesProg) (by simp [genericToTableMod])))
    hB.hcopy18
  have hgtInit := genericToTableInit_meets
    (hP_gt.get (n := "rm_genericToTableInit")
      (b := fun idx => genericToTableInitProg (idx "fill") (idx "rm_initXIdx")) (by simp [genericToTableMod]))
    hB.hfill hinitX
  have hgtDedup := genericToTableDedupAppend_meets
    (hP_gt.get (n := "rm_genericToTableDedupAppend")
      (b := fun idx => genericToTableDedupAppendProg (idx "rm_scanRowInSrc") (idx "rm_genericToTableAppend"))
      (by simp [genericToTableMod]))
    hscanSrc
    (genericToTableAppend_meets
      (hP_gt.get (n := "rm_genericToTableAppend") (b := fun idx => genericToTableAppendProg (idx "copy")) (by simp [genericToTableMod]))
      hB.hcopy18)
  have hgtLoop := genericToTableLoop_meets
    (hP_gt.get (n := "rm_genericToTableLoop")
      (b := fun idx => genericToTableLoopProg (idx "rm_reconstructOneChunk") (idx "rm_genericToTableDedupAppend"))
      (by simp [genericToTableMod]))
    hrecon hgtDedup
  have hgt := genericToTable_meets
    (hP_gt.get (n := "rm_genericToTable")
      (b := fun idx => genericToTableProg (idx "rm_genericToTableInit") (idx "rm_genericToTableLoop"))
      (by simp [genericToTableMod]))
    hgtInit hgtLoop
  -- cliqueGroupMod + rmCliqueMod
  have hgrpClq := groupClique_meets
    (hP_cg.get (n := "rm_groupClique")
      (b := fun idx => groupCliqueProg (idx "rm_groupCliqueBranches") (idx "rm_groupCliqueEdges")) (by simp [cliqueGroupMod]))
    (groupCliqueBranches_meets
      (hP_cg.get (n := "rm_groupCliqueBranches")
        (b := fun idx => groupCliqueBranchesProg (idx "fill") (idx "rm_groupCliqueOneGroup")) (by simp [cliqueGroupMod]))
      hB.hfill17
      (groupCliqueOneGroup_meets
        (hP_cg.get (n := "rm_groupCliqueOneGroup")
          (b := fun idx => groupCliqueOneGroupProg (idx "rm_dedupOneList")) (by simp [cliqueGroupMod]))
        (dedupOneList_meets (w := w) (hP_cg.get (n := "rm_dedupOneList") (b := fun _ => dedupOneListProg) (by simp [cliqueGroupMod])))))
    (groupCliqueEdges_meets (w := w) (hP_cg.get (n := "rm_groupCliqueEdges") (b := fun _ => groupCliqueEdgesProg) (by simp [cliqueGroupMod])))
  have hclqRunGf := cliqueRunGf_meets
    (hP_clq.get (n := "rm_cliqueRunGf")
      (b := fun idx => cliqueRunGfProg (idx "rm_groupClique") (idx "genericFolio")) (by simp [rmCliqueMod]))
    hgrpClq hB.hgenFolio
  have hclqPack := cliquePackTbl_meets
    (hP_clq.get (n := "rm_cliquePackTbl")
      (b := fun idx => cliquePackTblProg (idx "rm_cliqueGenTbl") (idx "rm_packToTblScrSz")
        (idx "rm_packOutCap") (idx "rm_genericToTable")) (by simp [rmCliqueMod]))
    (cliqueGenTbl_meets
      (hP_clq.get (n := "rm_cliqueGenTbl") (b := fun idx => cliqueGenTblProg (idx "gfGenRowTable")) (by simp [rmCliqueMod]))
      hB.hgenRowTbl)
    (packToTblScrSz_meets (w := w) (hP_clq.get (n := "rm_packToTblScrSz") (b := fun _ => packToTblScrSzProg) (by simp [rmCliqueMod])))
    (packOutCap_meets (w := w) (hP_clq.get (n := "rm_packOutCap") (b := fun _ => packOutCapProg) (by simp [rmCliqueMod])))
    hgt
  have hrunGenClq := runGenericCliqueToTable_meets
    (hP_clq.get (n := "rm_runGenericCliqueToTable")
      (b := fun idx => runGenericCliqueToTableProg (idx "rm_cliqueRunGf") (idx "rm_cliquePackTbl")) (by simp [rmCliqueMod]))
    hclqRunGf hclqPack
  have hsolveRoc := rmSolveRowsOrClique_meets
    (hP_clq.get (n := "rm_solveRowsOrClique")
      (b := fun idx => rmSolveRowsOrCliqueProg (idx rocModelName) (idx "rm_runGenericCliqueToTable")) (by simp [rmCliqueMod]))
    hRocModel hrunGenClq
  -- rmRealizeMod
  have hrealize := realizeFromSrc_meets
    (hP_rmrl.get (n := "rm_realizeFromSrc")
      (b := fun idx => realizeFromSrcProg (idx "rm_realizeSetup") (idx "rm_findRealizingGraphBump")) (by simp [rmRealizeMod]))
    (realizeSetup_meets
      (hP_rmrl.get (n := "rm_realizeSetup")
        (b := fun idx => realizeSetupProg (idx "rm_realizeGenAndAdj") (idx "rm_realizeFillVec")) (by simp [rmRealizeMod]))
      (realizeGenAndAdj_meets
        (hP_rmrl.get (n := "rm_realizeGenAndAdj")
          (b := fun idx => realizeGenAndAdjProg (idx "gfGenRowTable") (idx "rm_buildNamedAdjMat")) (by simp [rmRealizeMod]))
        hB.hgenRowTbl
        (buildNamedAdjMat_meets
          (hP_rmrl.get (n := "rm_buildNamedAdjMat")
            (b := fun idx => buildNamedAdjMatProg (idx "fill") (idx "rm_initXIdx") (idx "rm_buildNamedAdjEdges")) (by simp [rmRealizeMod]))
          hB.hfill17 hinitX
          (buildNamedAdjEdges_meets (w := w) (hP_rmrl.get (n := "rm_buildNamedAdjEdges") (b := fun _ => buildNamedAdjEdgesProg) (by simp [rmRealizeMod])))))
      (realizeFillVec_meets
        (hP_rmrl.get (n := "rm_realizeFillVec")
          (b := fun idx => realizeFillVecProg (idx "fill") (idx "rm_extractFolioVec")) (by simp [rmRealizeMod]))
        hB.hfill17 hextVec))
    (findRealizingGraphBump_meets
      (hP_rmrl.get (n := "rm_findRealizingGraphBump")
        (b := fun idx => findRealizingGraphBumpProg (idx "rm_tryOrderN")) (by simp [rmRealizeMod]))
      htryOrd)
  -- glueAlgoMod + trimTreeMod
  have hfillEdgeMeta := fillPieceEdgeMeta_meets (w := w)
    (hP_glue.get (n := "rm_fillPieceEdgeMeta") (b := fun _ => fillPieceEdgeMetaProg) (by simp [glueAlgoMod]))
  have hcopyPorts := copyMappedPorts_meets (w := w)
    (hP_glue.get (n := "rm_copyMappedPorts") (b := fun _ => copyMappedPortsProg) (by simp [glueAlgoMod]))
  have hcopyOrigV := copyOrigVerts_meets
    (hP_glue.get (n := "rm_copyOrigVerts") (b := fun idx => copyOrigVertsProg (idx "copy")) (by simp [glueAlgoMod]))
    hB.hcopy
  have hbuildX := buildNamedX_meets (w := w)
    (hP_glue.get (n := "rm_buildNamedX") (b := fun _ => buildNamedXProg) (by simp [glueAlgoMod]))
  have htrim := trimBranchTree_meets
    (hP_trim.get (n := "rm_trimBranchTree")
      (b := fun idx => trimBranchTreeProg (idx "rm_markVIdx") (idx "rm_clearVIdx") (idx "rm_countLocalDeg")
        (idx "rm_prefixSumLocalOff") (idx "rm_scatterLocalCSR") (idx "rm_bfsSpanningTree")) (by simp [trimTreeMod]))
    (markVIdx_meets (w := w) (hP_trim.get (n := "rm_markVIdx") (b := fun _ => markVIdxProg) (by simp [trimTreeMod])))
    (clearVIdx_meets (w := w) (hP_trim.get (n := "rm_clearVIdx") (b := fun _ => clearVIdxProg) (by simp [trimTreeMod])))
    (countLocalDeg_meets
      (hP_trim.get (n := "rm_countLocalDeg") (b := fun idx => countLocalDegProg (idx "fill")) (by simp [trimTreeMod]))
      hB.hfill)
    (prefixSumLocalOff_meets (w := w) (hP_trim.get (n := "rm_prefixSumLocalOff") (b := fun _ => prefixSumLocalOffProg) (by simp [trimTreeMod])))
    (scatterLocalCSR_meets (w := w) (hP_trim.get (n := "rm_scatterLocalCSR") (b := fun _ => scatterLocalCSRProg) (by simp [trimTreeMod])))
    (bfsSpanningTree_meets
      (hP_trim.get (n := "rm_bfsSpanningTree")
        (b := fun idx => bfsSpanningTreeProg (idx "fill") (idx "rm_bfsSpanScan")) (by simp [trimTreeMod]))
      hB.hfill
      (bfsSpanScan_meets (w := w) (hP_trim.get (n := "rm_bfsSpanScan") (b := fun _ => bfsSpanScanProg) (by simp [trimTreeMod]))))
  exact ⟨hskipEnc, hrowIso, hskipSrc, htblHit, htblLu, hsolveRoc, hrealize,
    hfillEdgeMeta, hcopyPorts, hcopyOrigV, hbuildX, htrim⟩

private lemma placed_lift_local {w : ℕ} {prog : Program} {idx : String → ℕ}
    {rocModelName rocValName lbName bmName ebName tcName : String}
    (hP : (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).Placed prog idx)
    (hB : RmBasePlaced w prog idx) :
    Meets w prog (idx "rm_extractLocalRow") ((extractLocalRowSpec w).withCost fun x _ =>
      extractLocalRowDecompCost x.1 x.2.1 x.2.2.2.2.1.length x.2.2.2.2.2.length) := by
  have hP_ld : liftLocalDecompMod.Placed prog idx := placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  exact extractLocalRowDecomp_meets
    (hP_ld.get (n := "rm_extractLocalRow")
      (b := fun idx => extractLocalRowDecompProg (idx "rm_extractLocalRowP1") (idx "rm_extractLocalRowP2"))
      (by simp [liftLocalDecompMod]))
    (extractLocalRowPhase1_meets
      (hP_ld.get (n := "rm_extractLocalRowP1")
        (b := fun idx => extractLocalRowPhase1Prog (idx "rm_buildTrMat") (idx "rm_findLocalParts") (idx "rm_collectPadPorts"))
        (by simp [liftLocalDecompMod]))
      (buildTrMat_meets
        (hP_ld.get (n := "rm_buildTrMat") (b := fun idx => buildTrMatProg (idx "fill")) (by simp [liftLocalDecompMod]))
        hB.hfill)
      (findLocalParts_meets
        (hP_ld.get (n := "rm_findLocalParts")
          (b := fun idx => findLocalPartsProg (idx "fill") (idx "rm_bfsMarkPart")) (by simp [liftLocalDecompMod]))
        hB.hfill
        (bfsMarkPart_meets
          (hP_ld.get (n := "rm_bfsMarkPart") (b := fun idx => bfsMarkPartProg (idx "rm_bfsScanRow")) (by simp [liftLocalDecompMod]))
          (bfsScanRow_meets (w := w) (hP_ld.get (n := "rm_bfsScanRow") (b := fun _ => bfsScanRowProg) (by simp [liftLocalDecompMod])))))
      (collectPadPorts_meets (w := w) (hP_ld.get (n := "rm_collectPadPorts") (b := fun _ => collectPadPortsProg) (by simp [liftLocalDecompMod]))))
    (extractLocalRowPhase2_meets
      (hP_ld.get (n := "rm_extractLocalRowP2")
        (b := fun idx => extractLocalRowPhase2Prog (idx "rm_emitLocalEdges") (idx "rm_emitLocalLabels"))
        (by simp [liftLocalDecompMod]))
      (emitLocalEdges_meets
        (hP_ld.get (n := "rm_emitLocalEdges") (b := fun idx => emitLocalEdgesProg (idx "fill")) (by simp [liftLocalDecompMod]))
        hB.hfill)
      (emitLocalLabels_meets
        (hP_ld.get (n := "rm_emitLocalLabels") (b := fun idx => emitLocalLabelsProg (idx "rm_emitOnePartLabel")) (by simp [liftLocalDecompMod]))
        (emitOnePartLabel_meets (w := w) (hP_ld.get (n := "rm_emitOnePartLabel") (b := fun _ => emitOnePartLabelProg) (by simp [liftLocalDecompMod])))))

private structure RmLiftPartsPlaced (w : ℕ) (prog : Program) (idx : String → ℕ) : Prop where
  hcsr : Meets w prog (idx "rm_buildCSRFromBlock") ((buildCSRFromBlockSpec w).withCost fun x _ =>
    buildCSRFromBlockCost x.1 x.2.1.length)
  hp1 : Meets w prog (idx "rm_liftWitnessPhase1") ((liftWitnessPhase1Spec w).withCost fun x _ =>
    liftWitnessPhase1Cost x.1 x.2.2.1 x.2.2.2.1)
  honePiece : Meets w prog (idx "rm_liftOnePiece") ((liftOnePieceSpec w).withCost fun x _ =>
    let gl := x.1; let trFn := x.2.2.2.2.2.1; let jnFn := x.2.2.2.2.2.2.1
    let i := x.2.2.2.2.2.2.2.2.2.2.1
    liftOnePieceCostBound gl (trFn i).length (jnFn i).length i)

private lemma placed_lift_parts {w : ℕ} {prog : Program} {idx : String → ℕ}
    {rocModelName rocValName lbName bmName ebName tcName : String}
    {T_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hP : (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).Placed prog idx)
    (hB : RmBasePlaced w prog idx)
    (hT : RmTablePlaced w prog idx T_roc) :
    RmLiftPartsPlaced w prog idx := by
  have hextRow := placed_lift_local hP hB
  have hP_lm : liftMod.Placed prog idx := placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hmark := markUsed_meets (w := w) (hP_lm.get (n := "rm_markUsed") (b := fun _ => markUsedProg) (by simp [liftMod]))
  have hpush := pushPair_meets (w := w) (hP_lm.get (n := "rm_pushPair") (b := fun _ => pushPairProg) (by simp [liftMod]))
  have hpushV := pushVertPair_meets
    (hP_lm.get (n := "rm_pushVertPair") (b := fun idx => pushVertPairProg (idx "rm_pushPair")) (by simp [liftMod])) hpush
  have hscanV := scanAllBranchVerts_meets
    (hP_lm.get (n := "rm_scanAllBranchVerts") (b := fun idx => scanAllBranchVertsProg (idx "rm_scanOneBranchVerts")) (by simp [liftMod]))
    (scanOneBranchVerts_meets
      (hP_lm.get (n := "rm_scanOneBranchVerts") (b := fun idx => scanOneBranchVertsProg (idx "rm_pushVertPair") (idx "rm_markUsed")) (by simp [liftMod]))
      hpushV hmark)
  have hscanT := scanAllBranchTrees_meets
    (hP_lm.get (n := "rm_scanAllBranchTrees") (b := fun idx => scanAllBranchTreesProg (idx "rm_scanOneBranchTrees")) (by simp [liftMod]))
    (scanOneBranchTrees_meets
      (hP_lm.get (n := "rm_scanOneBranchTrees") (b := fun idx => scanOneBranchTreesProg (idx "rm_markUsed") (idx "rm_pushPair")) (by simp [liftMod]))
      hmark hpush)
  have hscanJ := scanJoinEdges_meets
    (hP_lm.get (n := "rm_scanJoinEdges") (b := fun idx => scanJoinEdgesProg (idx "rm_markUsed") (idx "rm_pushPair")) (by simp [liftMod]))
    hmark hpush
  have hcsr := buildCSRFromBlock_meets
    (hP_lm.get (n := "rm_buildCSRFromBlock") (b := fun idx => buildCSRFromBlockProg (idx "fill") (idx "adjBuild")) (by simp [liftMod]))
    hB.hfill hB.hadj
  have hp1 := liftWitnessPhase1_meets
    (hP_lm.get (n := "rm_liftWitnessPhase1") (b := fun idx => liftWitnessPhase1Prog (idx "rm_liftPhase1Scan") (idx "rm_buildCSRFromBlock")) (by simp [liftMod]))
    (liftPhase1Scan_meets
      (hP_lm.get (n := "rm_liftPhase1Scan")
        (b := fun idx => liftPhase1ScanProg (idx "rm_liftPhase1Init") (idx "rm_scanAllBranchVerts")
          (idx "rm_scanAllBranchTrees") (idx "rm_scanJoinEdges")) (by simp [liftMod]))
      (liftPhase1Init_meets
        (hP_lm.get (n := "rm_liftPhase1Init") (b := fun idx => liftPhase1InitProg (idx "fill")) (by simp [liftMod]))
        hB.hfill)
      hscanV hscanT hscanJ)
    hcsr
  have honeP1 := liftOnePieceP1_meets
    (hP_lm.get (n := "rm_liftOnePieceP1") (b := fun idx => liftOnePieceP1Prog (idx "rm_liftOnePieceP1Prep") (idx "rm_liftOnePieceP1RunExt")) (by simp [liftMod]))
    (liftOnePieceP1Prep_meets
      (hP_lm.get (n := "rm_liftOnePieceP1Prep") (b := fun idx => liftOnePieceP1PrepProg (idx "rm_liftOnePieceP1FillBr") (idx "rm_liftOnePieceP1ExtPairs")) (by simp [liftMod]))
      (liftOnePieceP1FillBr_meets
        (hP_lm.get (n := "rm_liftOnePieceP1FillBr") (b := fun idx => liftOnePieceP1FillBrProg (idx "rm_fillBrOfLoc")) (by simp [liftMod]))
        (fillBrOfLoc_meets (w := w) (hP_lm.get (n := "rm_fillBrOfLoc") (b := fun _ => fillBrOfLocProg) (by simp [liftMod]))))
      (liftOnePieceP1ExtPairs_meets
        (hP_lm.get (n := "rm_liftOnePieceP1ExtPairs") (b := fun idx => liftOnePieceP1ExtPairsProg (idx "rm_extractLocalEdgePairs") (idx "rm_extractLocalJoinPairs")) (by simp [liftMod]))
        (extractLocalEdgePairs_meets (w := w) (hP_lm.get (n := "rm_extractLocalEdgePairs") (b := fun _ => extractLocalEdgePairsProg) (by simp [liftMod])))
        (extractLocalJoinPairs_meets (w := w) (hP_lm.get (n := "rm_extractLocalJoinPairs") (b := fun _ => extractLocalJoinPairsProg) (by simp [liftMod])))))
    (liftOnePieceP1RunExt_meets
      (hP_lm.get (n := "rm_liftOnePieceP1RunExt") (b := fun idx => liftOnePieceP1RunExtProg (idx "rm_extractLocalRow")) (by simp [liftMod]))
      hextRow)
  have honeP2 := liftOnePieceP2_meets
    (hP_lm.get (n := "rm_liftOnePieceP2")
      (b := fun idx => liftOnePieceP2Prog (idx "rm_liftOnePieceP2Lookup") (idx "rm_liftOnePieceP2BrTr") (idx "rm_liftOnePieceP2Joins")) (by simp [liftMod]))
    (liftOnePieceP2Lookup_meets
      (hP_lm.get (n := "rm_liftOnePieceP2Lookup") (b := fun idx => liftOnePieceP2LookupProg (idx "rm_tableLookup")) (by simp [liftMod]))
      hT.htblLu)
    (liftOnePieceP2BrTr_meets
      (hP_lm.get (n := "rm_liftOnePieceP2BrTr")
        (b := fun idx => liftOnePieceP2BrTrProg (idx "rm_skipEncLists") (idx "rm_applyLocalBranches") (idx "rm_applyLocalTrees")) (by simp [liftMod]))
      hT.hskipEnc
      (applyLocalBranches_meets
        (hP_lm.get (n := "rm_applyLocalBranches") (b := fun idx => applyLocalBranchesProg (idx "rm_applyOneLocalBranch")) (by simp [liftMod]))
        (applyOneLocalBranch_meets
          (hP_lm.get (n := "rm_applyOneLocalBranch") (b := fun idx => applyOneLocalBranchProg (idx "rm_pushVertPair")) (by simp [liftMod])) hpushV))
      (applyLocalTrees_meets
        (hP_lm.get (n := "rm_applyLocalTrees") (b := fun idx => applyLocalTreesProg (idx "rm_applyOneLocalTree")) (by simp [liftMod]))
        (applyOneLocalTree_meets
          (hP_lm.get (n := "rm_applyOneLocalTree") (b := fun idx => applyOneLocalTreeProg (idx "rm_pushPair")) (by simp [liftMod])) hpush)))
    (liftOnePieceP2Joins_meets
      (hP_lm.get (n := "rm_liftOnePieceP2Joins") (b := fun idx => liftOnePieceP2JoinsProg (idx "rm_applyLocalJoins")) (by simp [liftMod]))
      (applyLocalJoins_meets
        (hP_lm.get (n := "rm_applyLocalJoins") (b := fun idx => applyLocalJoinsProg (idx "rm_findEdgeIdx")) (by simp [liftMod]))
        (findEdgeIdx_meets (w := w) (hP_lm.get (n := "rm_findEdgeIdx") (b := fun _ => findEdgeIdxProg) (by simp [liftMod])))))
  have honePiece := liftOnePiece_meets
    (hP_lm.get (n := "rm_liftOnePiece") (b := fun idx => liftOnePieceProg (idx "rm_liftOnePieceP1") (idx "rm_liftOnePieceP2")) (by simp [liftMod]))
    honeP1 honeP2
  exact ⟨hcsr, hp1, honePiece⟩

private lemma placed_lift {w : ℕ} {prog : Program} {idx : String → ℕ}
    {rocModelName rocValName lbName bmName ebName tcName : String}
    {T_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hP : (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).Placed prog idx)
    (hB : RmBasePlaced w prog idx)
    (hT : RmTablePlaced w prog idx T_roc) :
    Meets w prog (idx "rm_liftFolioTable") ((liftFolioTableSpec w).withCost fun x _ =>
      liftFolioTableCost x.1 x.2.2.1 x.2.2.2.2.2.2.2.1) := by
  have hLP := placed_lift_parts hP hB hT
  have hP_lm : liftMod.Placed prog idx := placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hp2 := liftWitnessPhase2_meets
    (hP_lm.get (n := "rm_liftWitnessPhase2") (b := fun idx => liftWitnessPhase2Prog (idx "rm_liftUsedPiecesLoop") (idx "rm_liftWitnessPhase2Emit")) (by simp [liftMod]))
    (liftUsedPiecesLoop_meets
      (hP_lm.get (n := "rm_liftUsedPiecesLoop") (b := fun idx => liftUsedPiecesLoopProg (idx "rm_liftOnePiece")) (by simp [liftMod]))
      hLP.honePiece)
    (liftWitnessPhase2Emit_meets
      (hP_lm.get (n := "rm_liftWitnessPhase2Emit")
        (b := fun idx => liftWitnessPhase2EmitProg (idx "fill") (idx "rm_buildCSRFromBlock") (idx "rm_emitTrimmedWitness")) (by simp [liftMod]))
      hB.hfill hLP.hcsr
      (emitTrimmedWitness_meets
        (hP_lm.get (n := "rm_emitTrimmedWitness")
          (b := fun idx => emitTrimmedWitnessProg (idx "rm_emitEncListsFromCSR") (idx "rm_emitTrimmedTrees") (idx "copy")) (by simp [liftMod]))
        (emitEncListsFromCSR_meets
          (hP_lm.get (n := "rm_emitEncListsFromCSR") (b := fun idx => emitEncListsFromCSRProg (idx "copy")) (by simp [liftMod])) hB.hcopy)
        (emitTrimmedTrees_meets
          (hP_lm.get (n := "rm_emitTrimmedTrees") (b := fun idx => emitTrimmedTreesProg (idx "rm_trimBranchTree")) (by simp [liftMod])) hT.htrim)
        hB.hcopy))
  have honeWit := liftOneWitness_meets
    (hP_lm.get (n := "rm_liftOneWitness") (b := fun idx => liftOneWitnessProg (idx "rm_liftOneWitnessP1Wrap") (idx "rm_liftOneWitnessP2Wrap")) (by simp [liftMod]))
    (liftOneWitnessP1Wrap_meets (hP_lm.get (n := "rm_liftOneWitnessP1Wrap") (b := fun idx => liftOneWitnessP1WrapProg (idx "rm_liftWitnessPhase1")) (by simp [liftMod])) hLP.hp1)
    (liftOneWitnessP2Wrap_meets (hP_lm.get (n := "rm_liftOneWitnessP2Wrap") (b := fun idx => liftOneWitnessP2WrapProg (idx "rm_liftWitnessPhase2")) (by simp [liftMod])) hp2)
  exact liftFolioTable_meets
    (hP_lm.get (n := "rm_liftFolioTable") (b := fun idx => liftFolioTableProg (idx "rm_liftOneTableEntry")) (by simp [liftMod]))
    (liftOneTableEntry_meets
      (hP_lm.get (n := "rm_liftOneTableEntry")
        (b := fun idx => liftOneTableEntryProg (idx "rm_skipEncLists") (idx "copy") (idx "rm_liftOneWitness") (idx "rm_skipWitness")) (by simp [liftMod]))
      hT.hskipEnc hB.hcopy honeWit
      (skipWitness_meets (hP_lm.get (n := "rm_skipWitness") (b := fun idx => skipWitnessProg (idx "rm_skipEncLists")) (by simp [liftMod])) hT.hskipEnc))

private lemma placed_val {w : ℕ} {prog : Program} {idx : String → ℕ}
    {rocModelName rocValName lbName bmName ebName tcName : String}
    {f : ℕ × ℕ → ℕ} {T_m tLb : ℕ → ℕ} {T_roc C_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hf : ∀ (G : Graph) (X : List ℕ) (hnd : X.Nodup) (d : ℕ),
      G.IsValid → (∀ v ∈ X, v < G.n) →
      ∃ H : Graph, H.IsValid ∧ X.length ≤ H.n ∧ H.n ≤ f (X.length, d) ∧
        folioVia H X.toFinset (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd) d = folio G X.toFinset d)
    (hroc_al : ∀ p N k, (T_roc p N : ℝ) ≤ (C_roc p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)))
    (hP : (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).Placed prog idx)
    (hB : RmBasePlaced w prog idx)
    (hT : RmTablePlaced w prog idx T_roc)
    (hbm : Meets w prog (idx bmName) (rootedBoundSpec w (rmValOrderBound f) T_m))
    (hlb : Meets w prog (idx lbName) (linkedBagSpec w tLb))
    (hRocVal : Meets w prog (idx rocValName) (rowsOrCliqueValSpec w T_roc)) :
    Meets w prog (idx "rm_recVal")
      (rootedGraphSpec w (rmValOrderBound f) (rmValRecBudget (rmValOrderBound f) T_m tLb C_roc)) := by
  have hP_cv : (rmCompValMod "rm_recVal").Placed prog idx := placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hP_rv : (rmRecValMod bmName lbName rocValName).Placed prog idx := placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hbuildPc := rmValBuildPiece_meets
    (hP_cv.get (n := "rm_valBuildPiece")
      (b := fun idx => rmValBuildPieceProg (idx "writeLocalIds") (idx "emitPieceGraph") (idx "rm_fillRange")) (by simp [rmCompValMod]))
    hB.hwriteLid hB.hemitPc
    (fillRange_meets (w := w) (hP_cv.get (n := "rm_fillRange") (b := fun _ => fillRangeProg) (by simp [rmCompValMod])))
  have hupdMax := updateMax_meets (w := w)
    (hP_cv.get (n := "rm_updateMax") (b := fun _ => updateMaxProg) (by simp [rmCompValMod]))
  have hmax2 := rmMax2_meets (w := w)
    (hP_rv.get (n := "rm_max2") (b := fun _ => rmMax2Prog) (by simp [rmRecValMod]))
  have hprep1 := rmValPrep1_meets
    (hP_rv.get (n := "rm_valPrep1") (b := fun idx => rmValPrep1Prog (idx "compactPhase1") (idx "compactBucket")) (by simp [rmRecValMod]))
    hB.hcompPh1 hB.hcompBuck
  have hwhdr := rmValWriteHdr_meets (w := w)
    (hP_rv.get (n := "rm_valWriteHdr") (b := fun _ => rmValWriteHdrProg) (by simp [rmRecValMod]))
  have hprep : ∀ M, Meets w prog (idx "rm_valPrep") (rmValPrepSpec w M) := fun M =>
    rmValPrep_meets
      (hP_rv.get (n := "rm_valPrep")
        (b := fun idx => rmValPrepProg (idx "rm_valPrep1") (idx "rm_buildNamedX") (idx "rm_valPrep2")) (by simp [rmRecValMod]))
      hprep1 hT.hbuildX
      (rmValPrep2_meets
        (hP_rv.get (n := "rm_valPrep2") (b := fun idx => rmValPrep2Prog (idx "copy") (idx "rm_valWriteHdr")) (by simp [rmRecValMod]))
        hB.hcopy hwhdr)
  have hrunLoop : ∀ a,
      Meets w prog (idx "rm_recVal")
        ((rootedGraphSpec w (rmValOrderBound f) (rmValRecBudget (rmValOrderBound f) T_m tLb C_roc)).below
          (fun x _ => x.2.1.length) a) →
      Meets w prog (idx "rm_valRunLoop")
        (rmValRunLoopSpec w a (rmValOrderBound f) (rmValRecBudget (rmValOrderBound f) T_m tLb C_roc)) :=
    fun a ih =>
      rmValRunLoop_meets
        (hP_rv.get (n := "rm_valRunLoop") (b := fun idx => rmValRunLoopProg (idx "rm_valLoop")) (by simp [rmRecValMod]))
        (rmValLoop_meets
          (hP_cv.get (n := "rm_valLoop") (b := fun idx => rmValLoopProg (idx "rm_valOne")) (by simp [rmCompValMod]))
          (rmValOne_meets
            (hP_cv.get (n := "rm_valOne")
              (b := fun idx => rmValOneProg (idx "rm_valBuildPiece") (idx "rm_recVal") (idx "emitReplacement") (idx "rm_updateMax"))
              (by simp [rmCompValMod]))
            hbuildPc ih hB.hemitRep hupdMax))
  exact rmRecVal_meets hroc_al
    (hP_rv.get (n := "rm_recVal") (b := fun idx => rmRecValProg (idx "rm_valStep")) (by simp [rmRecValMod]))
    (hP_rv.get (n := "rm_valStep")
      (b := fun idx => rmValStepProg (idx "rm_valMaxBoundSq") (idx lbName) (idx "rm_valPrep") (idx "rm_valStepTail")) (by simp [rmRecValMod]))
    (hP_rv.get (n := "rm_valStepTail")
      (b := fun idx => rmValStepTailProg (idx "rm_valRunLoop") (idx "rm_valSolve")) (by simp [rmRecValMod]))
    (rmValMaxBoundSq_meets
      (hP_rv.get (n := "rm_valMaxBoundSq") (b := fun idx => rmValMaxBoundSqProg (idx bmName)) (by simp [rmRecValMod]))
      hbm)
    hlb hprep hrunLoop
    (rmValSolve_meets hf
      (hP_rv.get (n := "rm_valSolve")
        (b := fun idx => rmValSolveProg (idx "rm_max2") (idx rocValName) (idx "rm_realizeFromSrc")) (by simp [rmRecValMod]))
      hmax2 hRocVal hT.hrealize)

private lemma placed_full_and_query {w : ℕ} {prog : Program} {idx : String → ℕ}
    {rocModelName rocValName lbName bmName ebName tcName : String}
    {f : ℕ × ℕ → ℕ} {T_eb T_tc tLb : ℕ → ℕ} {T_roc C_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hf : ∀ (G : Graph) (X : List ℕ) (hnd : X.Nodup) (d : ℕ),
      G.IsValid → (∀ v ∈ X, v < G.n) →
      ∃ H : Graph, H.IsValid ∧ X.length ≤ H.n ∧ H.n ≤ f (X.length, d) ∧
        folioVia H X.toFinset (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd) d = folio G X.toFinset d)
    (hroc_al : ∀ p N k, (T_roc p N : ℝ) ≤ (C_roc p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)))
    (hP : (rmInternalMod rocModelName rocValName lbName bmName ebName tcName).Placed prog idx)
    (hB : RmBasePlaced w prog idx)
    (hT : RmTablePlaced w prog idx T_roc)
    (hlift : Meets w prog (idx "rm_liftFolioTable") ((liftFolioTableSpec w).withCost fun x _ =>
      liftFolioTableCost x.1 x.2.2.1 x.2.2.2.2.2.2.2.1))
    (heb : Meets w prog (idx ebName) (rootedBoundSpec w (fun p => rmModMaxBound f p.unpair.1 p.unpair.2) T_eb))
    (htc : Meets w prog (idx tcName) (rootedBoundSpec w (fun p => rmModTblCapConst p.unpair.1 p.unpair.2) T_tc))
    (hlb : Meets w prog (idx lbName) (linkedBagSpec w tLb)) :
    let T_full := rmFullRecBudget f (fun x => genericFolioBudConst x.1 x.2) T_eb T_tc tLb C_roc
    Meets w prog (idx "rm_recFull") (rootedFolioSpec w T_full) ∧
    Meets w prog (idx "rm_queryMain") (rootedQuerySpec w (rmQueryBudget T_full)) := by
  intro T_full
  have hP_cv : (rmCompValMod "rm_recVal").Placed prog idx := placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hP_cm : (rmCompModelMod "rm_recFull").Placed prog idx := placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hP_rv : (rmRecValMod bmName lbName rocValName).Placed prog idx := placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hP_rf : (rmRecFullMod ebName tcName lbName).Placed prog idx := placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hP_q : (rmQueryMod "rm_recFull").Placed prog idx := placed_of_mem_rmInternalMods hP (by simp [rmInternalMods])
  have hmax20 := rmMax2_meets (w := w)
    (hP_rv.get (n := "rm_max2") (b := fun _ => rmMax2Prog) (by simp [rmRecValMod]))
  have hmax25 := meets_withCost_mono (fun _ _ => by wr_omega : ∀ _ _, 20 ≤ 25) hmax20
  have hmax30 := meets_withCost_mono (fun _ _ => by wr_omega : ∀ _ _, 20 ≤ 30) hmax20
  have hbuildPc := rmValBuildPiece_meets
    (hP_cv.get (n := "rm_valBuildPiece")
      (b := fun idx => rmValBuildPieceProg (idx "writeLocalIds") (idx "emitPieceGraph") (idx "rm_fillRange")) (by simp [rmCompValMod]))
    hB.hwriteLid hB.hemitPc
    (fillRange_meets (w := w) (hP_cv.get (n := "rm_fillRange") (b := fun _ => fillRangeProg) (by simp [rmCompValMod])))
  have hupdMax := updateMax_meets (w := w)
    (hP_cv.get (n := "rm_updateMax") (b := fun _ => updateMaxProg) (by simp [rmCompValMod]))
  have hbase := rmFullBase_meets (f := f) (C_gf := fun x => genericFolioBudConst x.1 x.2)
    (T_eb := T_eb) (T_tc := T_tc) (tLb := tLb) hroc_al
    (hP_rf.get (n := "rm_fullBase") (b := fun idx => rmFullBaseProg (idx "rm_max2") (idx "rm_solveRowsOrClique")) (by simp [rmRecFullMod]))
    hmax30 hT.hsolveRoc
  have hevalBds := rmFullEvalBounds_meets
    (hP_rf.get (n := "rm_fullEvalBounds")
      (b := fun idx => rmFullEvalBoundsProg (idx "rm_fullPairNum") (idx ebName) (idx tcName)) (by simp [rmRecFullMod]))
    (cePairNum_meets (w := w) (hP_rf.get (n := "rm_fullPairNum") (b := fun _ => cePairNumProg) (by simp [rmRecFullMod])))
    heb htc
  have hprep := rmFullPrep_meets
    (hP_rf.get (n := "rm_fullPrep")
      (b := fun idx => rmFullPrepProg (idx "rm_fullPrep1") (idx "rm_buildNamedX") (idx "rm_fullPrep2")) (by simp [rmRecFullMod]))
    (rmFullPrep1_meets
      (hP_rf.get (n := "rm_fullPrep1") (b := fun idx => rmFullPrep1Prog (idx "compactPhase1") (idx "compactBucket")) (by simp [rmRecFullMod]))
      hB.hcompPh1F hB.hcompBuck)
    hT.hbuildX
    (rmFullPrep2_meets
      (hP_rf.get (n := "rm_fullPrep2") (b := fun idx => rmFullPrep2Prog (idx "rm_fullPrep2A") (idx "rm_fullPrep2DoCopies")) (by simp [rmRecFullMod]))
      (rmFullPrep2A_meets
        (hP_rf.get (n := "rm_fullPrep2A") (b := fun idx => rmFullPrep2AProg (idx "rm_fullWriteArrs1") (idx "rm_fullWriteArrs2")) (by simp [rmRecFullMod]))
        (rmFullWriteArrs1_meets (w := w) (hP_rf.get (n := "rm_fullWriteArrs1") (b := fun _ => rmFullWriteArrs1Prog) (by simp [rmRecFullMod])))
        (rmFullWriteArrs2_meets (w := w) (hP_rf.get (n := "rm_fullWriteArrs2") (b := fun _ => rmFullWriteArrs2Prog) (by simp [rmRecFullMod]))))
      (rmFullPrep2DoCopies_meets
        (hP_rf.get (n := "rm_fullPrep2DoCopies") (b := fun idx => rmFullPrep2DoCopiesProg (idx "copy")) (by simp [rmRecFullMod]))
        hB.hcopy))
  have hloop : ∀ a,
      Meets w prog (idx "rm_recFull") ((rootedFolioSpec w T_full).below (fun x _ => x.2.2.1.length) a) →
      Meets w prog (idx "rm_modLoop") (rmModLoopSpec w a f T_full) := fun a ih =>
    rmModLoop_meets
      (hP_cm.get (n := "rm_modLoop") (b := fun idx => rmModLoopProg (idx "rm_modOne") (idx "rm_modLoopFinish")) (by simp [rmCompModelMod]))
      (rmModOne_meets hf
        (hP_cm.get (n := "rm_modOne")
          (b := fun idx => rmModOneProg (idx "rm_modOneRec") (idx "rm_modOneReal") (idx "rm_modOneGlueA") (idx "rm_modOneGlueB"))
          (by simp [rmCompModelMod]))
        (rmModOneRec_meets
          (hP_cm.get (n := "rm_modOneRec") (b := fun idx => rmModOneRecProg (idx "rm_valBuildPiece") (idx "rm_recFull") (idx "copy")) (by simp [rmCompModelMod]))
          hbuildPc ih hB.hcopy)
        (rmModOneReal_meets
          (hP_cm.get (n := "rm_modOneReal") (b := fun idx => rmModOneRealProg (idx "rm_realizeFromSrc")) (by simp [rmCompModelMod]))
          hT.hrealize)
        (fun M => rmModOneGlueA_meets
          (hP_cm.get (n := "rm_modOneGlueA") (b := fun idx => rmModOneGlueAProg (idx "emitReplacement") (idx "fill") (idx "rm_fillPieceEdgeMeta")) (by simp [rmCompModelMod]))
          hB.hemitRep hB.hfill hT.hfillEdgeMeta)
        (fun M => rmModOneGlueB_meets
          (hP_cm.get (n := "rm_modOneGlueB") (b := fun idx => rmModOneGlueBProg (idx "rm_copyMappedPorts") (idx "rm_copyOrigVerts") (idx "rm_updateMax")) (by simp [rmCompModelMod]))
          hT.hcopyPorts hT.hcopyOrigV hupdMax))
      (rmModLoopFinish_meets (w := w) (hP_cm.get (n := "rm_modLoopFinish") (b := fun _ => rmModLoopFinishProg) (by simp [rmCompModelMod])))
  have hsolveJ := rmFullSolveJ_meets
    (hP_rf.get (n := "rm_fullSolveJ") (b := fun idx => rmFullSolveJProg (idx "rm_max2") (idx "rm_solveRowsOrClique")) (by simp [rmRecFullMod]))
    hmax25 hT.hsolveRoc
  have hliftWrap := rmFullLiftWrap_meets
    (hP_rf.get (n := "rm_fullLiftWrap") (b := fun idx => rmFullLiftWrapProg (idx "rm_fullLiftSizes") (idx "rm_fullLiftRun")) (by simp [rmRecFullMod]))
    (rmFullLiftSizes_meets
      (hP_rf.get (n := "rm_fullLiftSizes") (b := fun idx => rmFullLiftSizesProg (idx "rm_fullLiftSizes1")) (by simp [rmRecFullMod]))
      (rmFullLiftSizes1_meets
        (hP_rf.get (n := "rm_fullLiftSizes1") (b := fun idx => rmFullLiftSizes1Prog (idx "rm_max2")) (by simp [rmRecFullMod]))
        hmax25))
    (rmFullLiftRun_meets
      (hP_rf.get (n := "rm_fullLiftRun") (b := fun idx => rmFullLiftRunProg (idx "rm_liftFolioTable")) (by simp [rmRecFullMod]))
      hlift)
  have hrecFull : Meets w prog (idx "rm_recFull") (rootedFolioSpec w T_full) :=
    rmRecFull_meets hroc_al
      (hP_rf.get (n := "rm_recFull") (b := fun idx => rmRecFullProg (idx "rm_fullBase") (idx "rm_fullStep")) (by simp [rmRecFullMod]))
      (hP_rf.get (n := "rm_fullStep")
        (b := fun idx => rmFullStepProg (idx "rm_fullEvalBounds") (idx lbName) (idx "rm_fullPrep") (idx "rm_fullStepTail")) (by simp [rmRecFullMod]))
      (hP_rf.get (n := "rm_fullStepTail1") (b := fun idx => rmFullStepTail1Prog (idx "rm_modLoop") (idx "rm_fullSolveJ")) (by simp [rmRecFullMod]))
      (hP_rf.get (n := "rm_fullStepTail") (b := fun idx => rmFullStepTailProg (idx "rm_fullStepTail1") (idx "rm_fullLiftWrap")) (by simp [rmRecFullMod]))
      hbase hevalBds hlb hprep hloop hsolveJ hliftWrap
  have hquery : Meets w prog (idx "rm_queryMain") (rootedQuerySpec w (rmQueryBudget T_full)) :=
    rmQuery_meets (rmFullRecBudget_mono_N f (fun x => genericFolioBudConst x.1 x.2) T_eb T_tc tLb C_roc)
      (hP_q.get (n := "rm_queryMain") (b := fun idx => rmQueryProg (idx "rm_recFull") (idx "rm_queryRunScan")) (by simp [rmQueryMod]))
      hrecFull
      (rmQueryRunScan_meets
        (hP_q.get (n := "rm_queryRunScan") (b := fun idx => rmQueryRunScanProg (idx "rm_queryScan")) (by simp [rmQueryMod]))
        (rmQueryScan_meets
          (hP_q.get (n := "rm_queryScan") (b := fun idx => rmQueryScanProg (idx "rm_queryCheckOneRow") (idx "rm_skipSrcEntry")) (by simp [rmQueryMod]))
          (rmQueryCheckOneRow_meets
            (hP_q.get (n := "rm_queryCheckOneRow") (b := fun idx => rmQueryCheckOneRowProg (idx "rm_queryCheckOneRowLoop")) (by simp [rmQueryMod]))
            (rmQueryCheckOneRowLoop_meets
              (hP_q.get (n := "rm_queryCheckOneRowLoop")
                (b := fun idx => rmQueryCheckOneRowLoopProg (idx "rm_rowIsoCheck") (idx "rm_skipSrcEntry") (idx "rm_queryEmitHit"))
                (by simp [rmQueryMod]))
              hT.hrowIso hT.hskipSrc
              (rmQueryEmitHit_meets
                (hP_q.get (n := "rm_queryEmitHit")
                  (b := fun idx => rmQueryEmitHitProg (idx "rm_skipSrcEntry") (idx "copy") (idx "rm_tableLookupHit"))
                  (by simp [rmQueryMod]))
                hT.hskipSrc hB.hcopy18 hT.htblHit)))
          hT.hskipSrc))
  exact ⟨hrecFull, hquery⟩

/-! ## Section 4: Main theorem (`rootedMinorContract_of_contracts`) -/

private lemma prefix_inj (pfx : String) : Function.Injective (fun s : String => pfx ++ s) := by
  intro a b h
  have := congrArg String.toList h
  simp only [String.toList_append] at this
  exact String.ext (List.append_cancel_left this)

private lemma take4_ext (tag : String) (s : String) (h : tag.toList.take 4 = ['e', 'x', 't', '_']) :
    (tag ++ s).toList.take 4 = ['e', 'x', 't', '_'] := by
  have hlen : 4 ≤ tag.toList.length := by
    by_contra hlt
    have := congrArg List.length h
    simp [List.length_take] at this
    wr_omega
  rw [String.toList_append, List.take_append_of_le_length hlen, h]

private lemma take8_pfx (tag : String) (s : String) (hlen : tag.toList.length = 8) :
    (tag ++ s).toList.take 8 = tag.toList := by
  rw [String.toList_append, List.take_append_of_le_length (by wr_omega), List.take_of_length_le (by wr_omega)]

/-- **Lemma 14.1 (`RootedMinor`), full Word-RAM module contract:**
assuming `RowsOrCliqueContract` (the rows-or-clique step of Lemma 14.1), `LeanContract` (`[Lean]`),
and `KPSLemma613Statement` (`[KPS, Lemma 6.13]`), there is ONE deterministic `Module String`
satisfying all five obligations of `RootedMinorContract` (requests (i), (ii), (iii), runtime bound
evaluator for `m`, and two-parameter small-input threshold tester) in deterministic `AlmostLinear`
time. -/
theorem rootedMinorContract_of_contracts
    (hRoc : RowsOrCliqueContract) (hLean : LeanContract) (hKPS : KPSLemma613Statement) :
    RootedMinorContract := by
  -- 1. Unpack external contracts
  obtain ⟨T_roc, _, _, _, _, hT_roc_al, _, _, _,
    modRoc, rocModelEntry, rocValEntry, _, hRocNoRand, hRocNodup, _, _, _, hRocMeets⟩ := hRoc
  obtain ⟨C_roc, hC_roc_comp, hroc_al⟩ := hT_roc_al
  obtain ⟨tLb, htLb_comp, modLb, lbEntry, hLbNoRand, hLbNodup, _, hLbMeets⟩ := lemma_8_2_a_algo hLean
  obtain ⟨f, hf_comp, hf⟩ := hKPS
  -- 2. Compile runtime evaluators for `m`, `rmModMaxBound f`, and `rmModTblCapConst`
  let m : ℕ → ℕ := rmValOrderBound f
  have hm_comp : Computable m := computable_rmValOrderBound hf_comp
  obtain ⟨T_m, hTm_comp, modBm, bmEntry, hBmNoRand, hBmNodup, hBmMem, hBmMeets⟩ :=
    codeEval_boundEntry hm_comp
  have heb_comp : Computable (fun p : ℕ => rmModMaxBound f p.unpair.1 p.unpair.2) :=
    (computable_rmModMaxBound hf_comp).comp Computable.unpair
  obtain ⟨T_eb, hTeb_comp, modEb, ebEntry, hEbNoRand, hEbNodup, _, hEbMeets⟩ :=
    codeEval_boundEntry heb_comp
  have htc_comp : Computable (fun p : ℕ => rmModTblCapConst p.unpair.1 p.unpair.2) :=
    computable_rmModTblCapConst.comp Computable.unpair
  obtain ⟨T_tc, hTtc_comp, modTc, tcEntry, hTcNoRand, hTcNodup, _, hTcMeets⟩ :=
    codeEval_boundEntry htc_comp
  -- 3. Unified `AlmostLinear` budget `T` covering requests (i), (ii), and (iii)
  let T_val : ℕ × ℕ → ℕ → ℕ := rmValRecBudget m T_m tLb C_roc
  let T_full : ℕ × ℕ → ℕ → ℕ := rmFullRecBudget f (fun x => genericFolioBudConst x.1 x.2) T_eb T_tc tLb C_roc
  let T_query : ℕ × ℕ → ℕ → ℕ := rmQueryBudget T_full
  let T : ℕ × ℕ → ℕ → ℕ := fun p N => T_query p N + T_val (p.1, 0) N
  have hT_val_al : AlmostLinear T_val :=
    almostLinear_rmValRecBudget hm_comp hTm_comp htLb_comp hC_roc_comp
  have hT_full_al : AlmostLinear T_full :=
    almostLinear_rmFullRecBudget hf_comp computable_genericFolioBudConst hTeb_comp hTtc_comp htLb_comp hC_roc_comp
  have hT_query_al : AlmostLinear T_query := almostLinear_rmQueryBudget hT_full_al
  have hT_al : AlmostLinear T :=
    AlmostLinear.add hT_query_al
      (AlmostLinear.comp_param (Computable.pair Computable.fst (Computable.const 0)) hT_val_al)
  have hT_full_le : ∀ a d N, T_full (a, d) N ≤ T (a, d) N := fun a d N => by
    dsimp only [T, T_query, rmQueryBudget]; wr_omega
  have hT_query_le : ∀ a d N, T_query (a, d) N ≤ T (a, d) N := fun a d N => Nat.le_add_right _ _
  have hT_val_le : ∀ a N, T_val (a, 0) N ≤ T (a, 0) N := fun a N => Nat.le_add_left _ _
  -- 4. Compile small-input threshold tester `fitsEntry` with `dSpace = 3`, `dFits = 5`
  obtain ⟨C_T, hCT_comp, hCT_cube⟩ := almostLinear_le_cube hT_al
  let θ_raw : ℕ × ℕ → ℕ := fun p => max (C_T p) (max (m p.1) (T_m p.1))
  have hθ_raw_comp : Computable θ_raw := by
    have hmax : ∀ {g₁ g₂ : ℕ × ℕ → ℕ}, Computable g₁ → Computable g₂ →
        Computable (fun x => max (g₁ x) (g₂ x)) := by
      intro g₁ g₂ hg₁ hg₂
      have : (fun x => max (g₁ x) (g₂ x)) = fun x => g₁ x + (g₂ x - g₁ x) := by funext x; wr_omega
      rw [this]; exact Primrec.nat_add.to_comp.comp hg₁ (Primrec.nat_sub.to_comp.comp hg₂ hg₁)
    exact hmax hCT_comp (hmax (hm_comp.comp Computable.fst) (hTm_comp.comp Computable.fst))
  obtain ⟨θ, dT, T_f, hθ_comp, hTf_al, hTf_poly, hθ_ge, modFt, fitsEntry, hFtNoRand, hFtNodup, hFtMem, hFtMeets⟩ :=
    codeEval_fitsEntry2 hθ_raw_comp
  have hθ_poly : ∀ a d N, θ (a, d) ≤ N →
      (∀ n ≤ N, T (a, d) n ≤ (N + 2) ^ 3) ∧ m a ≤ (N + 2) ^ 3 ∧ T_m a ≤ (N + 2) ^ 3 := by
    intro a d N hle
    have hraw : θ_raw (a, d) ≤ N := le_trans (hθ_ge (a, d)) hle
    have h1 : C_T (a, d) ≤ N := le_trans (le_max_left _ _) hraw
    have h2 : m a ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hraw)
    have h3 : T_m a ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hraw)
    have hN3 : N ≤ (N + 2) ^ 3 := by
      have : N + 2 ≤ (N + 2) ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) (N + 2)
      wr_omega
    exact ⟨hCT_cube (a, d) N h1, le_trans h2 hN3, le_trans h3 hN3⟩
  -- 5. Link `rmInternalMod` + 6 collision-free prefixed external modules
  let mInt := rmInternalMod
    ("ext_roc_" ++ rocModelEntry) ("ext_roc_" ++ rocValEntry)
    ("ext_lb__" ++ lbEntry) ("ext_bm__" ++ bmEntry)
    ("ext_eb__" ++ ebEntry) ("ext_tc__" ++ tcEntry)
  let mRoc := renameModule (fun s => "ext_roc_" ++ s) modRoc
  let mLb := renameModule (fun s => "ext_lb__" ++ s) modLb
  let mBm := renameModule (fun s => "ext_bm__" ++ s) modBm
  let mEb := renameModule (fun s => "ext_eb__" ++ s) modEb
  let mTc := renameModule (fun s => "ext_tc__" ++ s) modTc
  let mFt := renameModule (fun s => "ext_ft__" ++ s) modFt
  let modAll : Module String := ⟨linkProcs [mInt, mRoc, mLb, mBm, mEb, mTc, mFt]⟩
  have hAllNoRand : modAll.NoRand := by
    intro q hq idx
    simp only [modAll, linkProcs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hq
    rcases hq with hq | hq | hq | hq | hq | hq | hq
    · exact rmInternalMod_noRand _ _ _ _ _ _ q hq idx
    · exact renameModule_noRand _ hRocNoRand q hq idx
    · exact renameModule_noRand _ hLbNoRand q hq idx
    · exact renameModule_noRand _ hBmNoRand q hq idx
    · exact renameModule_noRand _ hEbNoRand q hq idx
    · exact renameModule_noRand _ hTcNoRand q hq idx
    · exact renameModule_noRand _ hFtNoRand q hq idx
  have hAllNodup : modAll.names.Nodup := by
    have hnames : modAll.names =
        mInt.names ++ (mRoc.names ++ (mLb.names ++ (mBm.names ++ (mEb.names ++ (mTc.names ++ mFt.names))))) := by
      simp [modAll, Module.names, linkProcs, List.map_append]
    rw [hnames]
    have hdisj : ∀ {pfx₁ pfx₂ : String} {m₁ m₂ : Module String},
        pfx₁.toList.length = 8 → pfx₂.toList.length = 8 → pfx₁ ≠ pfx₂ →
        ∀ a ∈ (renameModule (fun s => pfx₁ ++ s) m₁).names,
        ∀ b ∈ (renameModule (fun s => pfx₂ ++ s) m₂).names, a ≠ b := by
      intro pfx₁ pfx₂ m₁ m₂ hl1 hl2 hne a ha b hb hab
      subst hab
      rw [renameModule_names, List.mem_map] at ha hb
      obtain ⟨s₁, _, rfl⟩ := ha
      obtain ⟨s₂, _, heq⟩ := hb
      have ht := congrArg (fun x : String => x.toList.take 8) heq
      rw [take8_pfx pfx₁ s₁ hl1, take8_pfx pfx₂ s₂ hl2] at ht
      exact hne (String.ext ht.symm)
    have hndInt : mInt.names.Nodup := rmInternalMod_names_nodup _ _ _ _ _ _
    have hndRoc : mRoc.names.Nodup := renameModule_names_nodup (prefix_inj _) hRocNodup
    have hndLb : mLb.names.Nodup := renameModule_names_nodup (prefix_inj _) hLbNodup
    have hndBm : mBm.names.Nodup := renameModule_names_nodup (prefix_inj _) hBmNodup
    have hndEb : mEb.names.Nodup := renameModule_names_nodup (prefix_inj _) hEbNodup
    have hndTc : mTc.names.Nodup := renameModule_names_nodup (prefix_inj _) hTcNodup
    have hndFt : mFt.names.Nodup := renameModule_names_nodup (prefix_inj _) hFtNodup
    have hTcFt : (mTc.names ++ mFt.names).Nodup :=
      List.nodup_append.mpr ⟨hndTc, hndFt, hdisj rfl rfl (by decide)⟩
    have hEbRest : (mEb.names ++ (mTc.names ++ mFt.names)).Nodup :=
      List.nodup_append.mpr ⟨hndEb, hTcFt, fun a ha b hb => by
        simp only [List.mem_append] at hb
        rcases hb with hb | hb
        · exact hdisj rfl rfl (by decide) a ha b hb
        · exact hdisj rfl rfl (by decide) a ha b hb⟩
    have hBmRest : (mBm.names ++ (mEb.names ++ (mTc.names ++ mFt.names))).Nodup :=
      List.nodup_append.mpr ⟨hndBm, hEbRest, fun a ha b hb => by
        simp only [List.mem_append] at hb
        rcases hb with hb | hb | hb
        · exact hdisj rfl rfl (by decide) a ha b hb
        · exact hdisj rfl rfl (by decide) a ha b hb
        · exact hdisj rfl rfl (by decide) a ha b hb⟩
    have hLbRest : (mLb.names ++ (mBm.names ++ (mEb.names ++ (mTc.names ++ mFt.names)))).Nodup :=
      List.nodup_append.mpr ⟨hndLb, hBmRest, fun a ha b hb => by
        simp only [List.mem_append] at hb
        rcases hb with hb | hb | hb | hb
        · exact hdisj rfl rfl (by decide) a ha b hb
        · exact hdisj rfl rfl (by decide) a ha b hb
        · exact hdisj rfl rfl (by decide) a ha b hb
        · exact hdisj rfl rfl (by decide) a ha b hb⟩
    have hRocRest : (mRoc.names ++ (mLb.names ++ (mBm.names ++ (mEb.names ++ (mTc.names ++ mFt.names))))).Nodup :=
      List.nodup_append.mpr ⟨hndRoc, hLbRest, fun a ha b hb => by
        simp only [List.mem_append] at hb
        rcases hb with hb | hb | hb | hb | hb
        · exact hdisj rfl rfl (by decide) a ha b hb
        · exact hdisj rfl rfl (by decide) a ha b hb
        · exact hdisj rfl rfl (by decide) a ha b hb
        · exact hdisj rfl rfl (by decide) a ha b hb
        · exact hdisj rfl rfl (by decide) a ha b hb⟩
    refine List.nodup_append.mpr ⟨hndInt, hRocRest, fun a ha b hb hab => ?_⟩
    subst hab
    have hnot := rmInternalMod_not_ext _ _ _ _ _ _ a ha
    simp only [List.mem_append] at hb
    rcases hb with hb | hb | hb | hb | hb | hb
    · rw [renameModule_names, List.mem_map] at hb; obtain ⟨s, _, rfl⟩ := hb; exact hnot (take4_ext _ s rfl)
    · rw [renameModule_names, List.mem_map] at hb; obtain ⟨s, _, rfl⟩ := hb; exact hnot (take4_ext _ s rfl)
    · rw [renameModule_names, List.mem_map] at hb; obtain ⟨s, _, rfl⟩ := hb; exact hnot (take4_ext _ s rfl)
    · rw [renameModule_names, List.mem_map] at hb; obtain ⟨s, _, rfl⟩ := hb; exact hnot (take4_ext _ s rfl)
    · rw [renameModule_names, List.mem_map] at hb; obtain ⟨s, _, rfl⟩ := hb; exact hnot (take4_ext _ s rfl)
    · rw [renameModule_names, List.mem_map] at hb; obtain ⟨s, _, rfl⟩ := hb; exact hnot (take4_ext _ s rfl)
  -- 6. Assemble the contract witness
  refine ⟨T, m, T_m, θ, 3, 5, dT, T_f, hT_al, hm_comp, hTm_comp, hθ_comp, hTf_al, hTf_poly, hθ_poly,
    modAll, "rm_recFull", "rm_queryMain", "rm_recVal", "ext_bm__" ++ bmEntry, "ext_ft__" ++ fitsEntry,
    hAllNoRand, hAllNodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hmem : "rm_recFull" ∈ mInt.names := by
      rw [rmInternalMod_names_eq, List.mem_append]; right; decide
    simp only [modAll, Module.names, linkProcs, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.mem_append]
    exact Or.inl hmem
  · have hmem : "rm_queryMain" ∈ mInt.names := by
      rw [rmInternalMod_names_eq, List.mem_append]; right; decide
    simp only [modAll, Module.names, linkProcs, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.mem_append]
    exact Or.inl hmem
  · have hmem : "rm_recVal" ∈ mInt.names := by
      rw [rmInternalMod_names_eq, List.mem_append]; right; decide
    simp only [modAll, Module.names, linkProcs, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.mem_append]
    exact Or.inl hmem
  · have hmem : "ext_bm__" ++ bmEntry ∈ mBm.names := by
      rw [renameModule_names]; exact List.mem_map.mpr ⟨bmEntry, hBmMem, rfl⟩
    simp only [modAll, Module.names, linkProcs, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.mem_append]
    exact Or.inr (Or.inr (Or.inr (Or.inl hmem)))
  · have hmem : "ext_ft__" ++ fitsEntry ∈ mFt.names := by
      rw [renameModule_names]; exact List.mem_map.mpr ⟨fitsEntry, hFtMem, rfl⟩
    simp only [modAll, Module.names, linkProcs, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.mem_append]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hmem)))))
  · intro w prog idx hP
    have hP_sub : ∀ mod' ∈ [mInt, mRoc, mLb, mBm, mEb, mTc, mFt], mod'.Placed prog idx :=
      fun mod' hm n b hq => hP n b (List.mem_flatMap.mpr ⟨mod', hm, hq⟩)
    have hP_int : mInt.Placed prog idx := hP_sub mInt (by simp)
    have hP_roc : modRoc.Placed prog (idx ∘ fun s => "ext_roc_" ++ s) :=
      placed_of_renameModule (hP_sub mRoc (by simp))
    have hP_lb : modLb.Placed prog (idx ∘ fun s => "ext_lb__" ++ s) :=
      placed_of_renameModule (hP_sub mLb (by simp))
    have hP_bm : modBm.Placed prog (idx ∘ fun s => "ext_bm__" ++ s) :=
      placed_of_renameModule (hP_sub mBm (by simp))
    have hP_eb : modEb.Placed prog (idx ∘ fun s => "ext_eb__" ++ s) :=
      placed_of_renameModule (hP_sub mEb (by simp))
    have hP_tc : modTc.Placed prog (idx ∘ fun s => "ext_tc__" ++ s) :=
      placed_of_renameModule (hP_sub mTc (by simp))
    have hP_ft : modFt.Placed prog (idx ∘ fun s => "ext_ft__" ++ s) :=
      placed_of_renameModule (hP_sub mFt (by simp))
    have hbm_m : Meets w prog (idx ("ext_bm__" ++ bmEntry)) (rootedBoundSpec w m T_m) :=
      hBmMeets w prog _ hP_bm
    have hft_m : Meets w prog (idx ("ext_ft__" ++ fitsEntry)) (thresholdFitsSpec2 w θ 5 T_f) :=
      hFtMeets w prog _ hP_ft
    by_cases hw1 : 1 < 2 ^ w
    · obtain ⟨hRocM, hRocV, _⟩ := hRocMeets w prog _ hP_roc
      have hlb_m := hLbMeets w prog _ hP_lb
      have heb_m := hEbMeets w prog _ hP_eb
      have htc_m := hTcMeets w prog _ hP_tc
      have hB := placed_base hw1 hP_int
      have hTab := placed_table_and_realize hP_int hB hRocM
      have hlift := placed_lift hP_int hB hTab
      have hval := placed_val hf hroc_al hP_int hB hTab hbm_m hlb_m hRocV
      obtain ⟨hfull, hqry⟩ := placed_full_and_query hf hroc_al hP_int hB hTab hlift heb_m htc_m hlb_m
      exact ⟨rootedFolioSpec_mono_budget hT_full_le hfull,
        rootedQuerySpec_mono_budget hT_query_le hqry,
        rootedGraphSpec_mono_budget hT_val_le hval,
        hbm_m, hft_m⟩
    · have hP_rf : (rmRecFullMod ("ext_eb__" ++ ebEntry) ("ext_tc__" ++ tcEntry) ("ext_lb__" ++ lbEntry)).Placed prog idx :=
        placed_of_mem_rmInternalMods hP_int (by simp [rmInternalMods])
      have hP_q : (rmQueryMod "rm_recFull").Placed prog idx :=
        placed_of_mem_rmInternalMods hP_int (by simp [rmInternalMods])
      have hP_rv : (rmRecValMod ("ext_bm__" ++ bmEntry) ("ext_lb__" ++ lbEntry) ("ext_roc_" ++ rocValEntry)).Placed prog idx :=
        placed_of_mem_rmInternalMods hP_int (by simp [rmInternalMods])
      exact ⟨
        meets_rootedFolio_of_w0 hw1
          (hP_rf.get (n := "rm_recFull") (b := fun idx => rmRecFullProg (idx "rm_fullBase") (idx "rm_fullStep")) (by simp [rmRecFullMod])),
        meets_rootedQuery_of_w0 hw1
          (hP_q.get (n := "rm_queryMain") (b := fun idx => rmQueryProg (idx "rm_recFull") (idx "rm_queryRunScan")) (by simp [rmQueryMod])),
        meets_rootedGraph_of_w0 hw1
          (hP_rv.get (n := "rm_recVal") (b := fun idx => rmRecValProg (idx "rm_valStep")) (by simp [rmRecValMod])),
        hbm_m, hft_m⟩

end MinorDecomp

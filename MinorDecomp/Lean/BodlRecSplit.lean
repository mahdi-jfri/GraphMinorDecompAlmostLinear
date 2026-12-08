module

public import MinorDecomp.Lean.BodlRecSpec
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.1, Case 2: the choice of `I'`

`brI` splits the set `I` of Lemma 5.8 into the vertices of degree `< k` and the others
(`ipSplit`), and runs `brJ` on the larger part (proof of `the:highlevel:bodl`,
Case 2: "the majority of the vertices in `I`").
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

set_option maxHeartbeats 8000000 in
theorem brI_meets {w : ℕ} {RT : ℕ → ℕ} {N : ℕ} {p : Program} {f ips bj : ℕ}
    (hp : p.procs[f]? = some (brI ips bj))
    (hips : Meets w p ips ((ipSplitSpec w).withCost fun x _ => 70 * x.2.2.length + 20))
    (hbj : Meets w p bj ((bjSpec w RT N).withCost fun x _ => bjCost (RT x.k) x.k x.G x.I)) :
    Meets w p f ((biSpec w RT N).withCost fun x _ => biCost (RT x.k) x.k x.G x.I) := by
  sep_enter x with hG hk hm hL hnd hind hsimp hK1 hN hgew hkw hWw hobw
  have hIn := lt_of_indep hind
  have hKn : x.I.length ≤ x.G.n := length_le_of_nodup hnd hIn
  have hSB := ipS_add_ipB x.G x.k x.I
  have hmemS : ∀ v ∈ ipS x.G x.k x.I, v ∈ x.I := fun v hv => (List.mem_filter.mp hv).1
  have hmemB : ∀ v ∈ ipB x.G x.k x.I, v ∈ x.I := fun v hv => (List.mem_filter.mp hv).1
  have hsmS : ∀ v ∈ ipS x.G x.k x.I, (x.G.nbrFinset v).card < x.k := fun v hv => by
    obtain ⟨hvI, hvk⟩ := List.mem_filter.mp hv
    rw [card_nbrFinset_eq hG (hIn v hvI)]
    simpa using hvk
  have hbgB : ∀ v ∈ ipB x.G x.k x.I, x.k ≤ (x.G.nbrFinset v).card := fun v hv => by
    obtain ⟨hvI, hvk⟩ := List.mem_filter.mp hv
    rw [card_nbrFinset_eq hG (hIn v hvI)]
    simpa using hvk
  unfold biZ at hWw ⊢
  sep_apply (show Assn.list W (List.replicate (x.I.length + x.I.length +
        bjZ (RT x.k) x.k x.G (ipPick x.G x.k x.I)) 0) =
      Assn.list W (List.replicate x.I.length 0) *
      Assn.list (W + x.I.length) (List.replicate x.I.length 0) *
      Assn.list (W + x.I.length + x.I.length)
        (List.replicate (bjZ (RT x.k) x.k x.G (ipPick x.G x.k x.I)) 0) by
    rw [rb_split, rb_split]; simp only [Nat.add_assoc])
  sep_apply (show Assn.adj o nb x.G.n (incNbrList x.G) =
    Assn.list o (offsets x.G.n (incNbrList x.G)) * Assn.list nb (targets x.G.n (incNbrList x.G))
    from rfl)
  sep_step
  rb_side wr_omega
  try subst B
  sep_step
  rb_side wr_omega
  try subst V
  sep_step from ((x.G, x.k, x.I) : Graph × ℕ × List ℕ)
  rb_side wr_omega
  rb_side (exact hIn)
  clear hips
  have ha : a = (ipS x.G x.k x.I).length := by with_reducible assumption
  subst ha
  have hbj1 : 1 ≤ bjZ (RT x.k) x.k x.G (ipPick x.G x.k x.I) := by unfold bjZ bjA; wr_omega
  have h2a : (ipS x.G x.k x.I).length + (ipS x.G x.k x.I).length + 1 < 2 ^ w := by wr_omega
  sep_step
  sep_step
  · -- the vertices of degree `< k`
    have hP : ipPick x.G x.k x.I = ipS x.G x.k x.I := by
      unfold ipPick; rw [ite_eq_left hcond]
    rw [hP] at hWw
    sep_apply rb_rep (W + x.I.length + x.I.length)
      (show bjZ (RT x.k) x.k x.G (ipPick x.G x.k x.I) = bjZ (RT x.k) x.k x.G (ipS x.G x.k x.I)
        by rw [hP])
    sep_apply Assn.list_append W (ipS x.G x.k x.I)
      (List.replicate (x.I.length - (ipS x.G x.k x.I).length) 0)
    sep_apply (show Assn.list o (offsets x.G.n (incNbrList x.G)) *
        Assn.list nb (targets x.G.n (incNbrList x.G)) = Assn.adj o nb x.G.n (incNbrList x.G)
      from rfl)
    sep_step from (⟨x.G, x.k, ipS x.G x.k x.I, 1, x.L⟩ : BjArg)
    rb_side wr_omega
    rb_side (exact hG)
    rb_side (exact hnd.filter _)
    rb_side (exact isIndepSet_sub hind hmemS)
    rb_side (exact fun v hv => hsimp v (hmemS v hv))
    rb_side (exact fun _ => hsmS)
    rb_side (exact fun h => absurd rfl h)
    clear hbj
    have hc : 70 * x.I.length + 20 + bjCost (RT x.k) x.k x.G (ipS x.G x.k x.I) + 100 ≤
        biCost (RT x.k) x.k x.G x.I := by
      unfold biCost; rw [hP]; wr_omega
    sep_run
    all_goals try sep_entail
    all_goals try (refine ms_le_gc ?_)
    all_goals wr_omega
  · -- the vertices of degree `≥ k`
    have hP : ipPick x.G x.k x.I = ipB x.G x.k x.I := by
      unfold ipPick
      rw [ite_eq_right (show ¬ (x.I.length < (ipS x.G x.k x.I).length +
        (ipS x.G x.k x.I).length + 1) by wr_omega)]
    rw [hP] at hWw
    sep_apply rb_rep (W + x.I.length + x.I.length)
      (show bjZ (RT x.k) x.k x.G (ipPick x.G x.k x.I) = bjZ (RT x.k) x.k x.G (ipB x.G x.k x.I)
        by rw [hP])
    sep_apply Assn.list_append (W + x.I.length) (ipB x.G x.k x.I)
      (List.replicate (x.I.length - (ipB x.G x.k x.I).length) 0)
    sep_apply (show Assn.list o (offsets x.G.n (incNbrList x.G)) *
        Assn.list nb (targets x.G.n (incNbrList x.G)) = Assn.adj o nb x.G.n (incNbrList x.G)
      from rfl)
    sep_step from (⟨x.G, x.k, ipB x.G x.k x.I, 0, x.L⟩ : BjArg)
    rb_side wr_omega
    rb_side (exact hG)
    rb_side (exact hnd.filter _)
    rb_side (exact isIndepSet_sub hind hmemB)
    rb_side (exact fun v hv => hsimp v (hmemB v hv))
    rb_side (exact fun h => absurd h (by decide))
    rb_side (exact fun _ => hbgB)
    clear hbj
    have hc : 70 * x.I.length + 20 + bjCost (RT x.k) x.k x.G (ipB x.G x.k x.I) + 100 ≤
        biCost (RT x.k) x.k x.G x.I := by
      unfold biCost; rw [hP]; wr_omega
    sep_run
    all_goals try sep_entail
    all_goals try (refine ms_le_gc ?_)
    all_goals wr_omega

end MinorDecomp

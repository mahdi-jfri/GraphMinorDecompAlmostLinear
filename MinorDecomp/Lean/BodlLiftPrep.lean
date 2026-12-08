module

public import MinorDecomp.Lean.BodlLiftQuery
import MinorDecomp.Wram.FastArithHook

/-!
# The first part of the programs of Lemmas 5.4 and 5.5

Both programs start in the same way. `lfPrep` builds the incidence lists of `G`
(`Wram.incBuild`), renames all neighbours by the map `ψ` from `V(G) \ I` to `V(G * I)`
(`lfMapNb`), loads the decomposition `D` of `G * I` into the structure of Lemma 3.16 (`tdLoad`),
and for each `w ∈ I` asks for a node of `D` whose bag holds the renamed `N(w)` (`lfQueries`). It
takes `O(‖G‖ + |D.encode| + |V(G * I)|)` time. The incidence lists of `G` stay for the second
part, and the answers are written as a list `T`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The neighbours of `u` in `G`, renamed by `ψ = psl[·]`. -/
def lfNb (G : Graph) (psl : List ℕ) (u : ℕ) : List ℕ := (incNbrList G u).map fun v => psl.getD v 0

lemma lf_start_lfNb (G : Graph) (psl : List ℕ) (u : ℕ) :
    start (lfNb G psl) u = start (incNbrList G) u := by
  simp [start, lfNb]

lemma lf_offsets_lfNb (n : ℕ) (G : Graph) (psl : List ℕ) :
    offsets n (lfNb G psl) = offsets n (incNbrList G) := by
  have h : start (lfNb G psl) = start (incNbrList G) := funext (lf_start_lfNb G psl)
  rw [offsets, offsets, h]

lemma lf_targets_lfNb (n : ℕ) (G : Graph) (psl : List ℕ) :
    (targets n (incNbrList G)).map (fun v => psl.getD v 0) = targets n (lfNb G psl) := by
  unfold targets
  rw [List.map_flatMap]
  rfl

/-- The place of the answers `T`, after the incidence lists, the renamed neighbours and the work
area of `tdLoad`. -/
def lfPrepB (G : Graph) (D : TreeDecomp) (n' : ℕ) : ℕ :=
  G.n + 1 + (G.m + G.m) + (G.m + G.m) + ((G.m + G.m) + tdLoadZ D n')

/-- The size of the work area of `lfPrep`. -/
def lfPrepZ (G : Graph) (D : TreeDecomp) (n' KI : ℕ) : ℕ := lfPrepB G D n' + KI

/-- The cost of `lfPrep`. -/
def lfPrepCost (G : Graph) (D : TreeDecomp) (n' KI : ℕ) : ℕ :=
  incBuildCost G.n G.m + G.n + 150 * G.m + tdLoadCost D n' + 110 * KI + 250

private lemma lp_split4 (W a b c d : ℕ) :
    Assn.list W (List.replicate (a + (b + c) + d) 0) =
      Assn.list W (List.replicate a 0) * Assn.list (W + a) (List.replicate b 0) *
        Assn.list (W + a + b) (List.replicate c 0) *
        Assn.list (W + a + b + c) (List.replicate d 0) := by
  rw [list_replicate_split W (a + (b + c)) d, list_replicate_split W a (b + c),
    list_replicate_split (W + a) b c, show W + (a + (b + c)) = W + a + b + c by wr_omega]
  simp only [mul_assoc]

private lemma lp_join (X a t K n' : ℕ) (L ord par top : List ℕ) (hL : L.length = a)
    (ho : ord.length = K) (hpa : par.length = K) (ht : top.length = n') :
    Assn.list X L * Assn.block (X + a) t * Assn.list (X + a + t) ord *
        Assn.list (X + a + t + K) par * Assn.list (X + a + t + K + K) top ≤
      Assn.block X (a + (t + (K + K + n'))) := by
  rw [Assn.block_add X a, Assn.block_add (X + a) t, Assn.block_add (X + a + t) (K + K),
    Assn.block_add (X + a + t) K K, show X + a + t + (K + K) = X + a + t + K + K by wr_omega]
  simp only [← mul_assoc]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.list_le_block hL) le_rfl) (Assn.list_le_block ho))
    (Assn.list_le_block hpa)) (Assn.list_le_block ht)

/-- The first part of Lemmas 5.4 and 5.5: the graph `G` at `ge`, the map `ψ` at `ps`, the
decomposition `D` of `G * I` (with `n2` vertices) at `dd`, and the `KI` vertices of `I` at `pI`.
The result is the address of the answers. -/
wram_def lfPrep (ibd mnb tdl qry : ℕ) (ge, ps, dd, n2, pI, KI, W) {
  n := mem[ge]
  m := mem[ge + 1]
  z := ibd(ge, W)
  A := W + n + 1 + (m + m) + (m + m)
  z := mnb(W + n + 1, ps, A, m + m)
  o := tdl(dd, n2, A + (m + m))
  K := mem[dd]
  tw := o + K + K + n2
  z := qry(W, A, o + K + K, o, pI, KI, tw)
  return tw
}

/-- The argument of `lfPrep`: the graph `G`, the graph `G'` (it is `G * I`), the decomposition `D`
of `G'`, the map `ψ = psl[·]`, and the list `Il` of the vertices of `I`. -/
structure LfPrepArg where
  G : Graph
  G' : Graph
  D : TreeDecomp
  psl : List ℕ
  Il : List ℕ

/-- The spec of `lfPrep`. Post: the incidence lists of `G` at `W`, and at the result the answers
`T`: for each `i`, a node `T[i]` of `D` whose bag holds the renamed neighbours of `Il[i]` if some
bag does. -/
def lfPrepSpec (w : ℕ) : Spec LfPrepArg where
  pre := fun x args => ⨆ (ge : ℕ) (ps : ℕ) (dd : ℕ) (pI : ℕ) (W : ℕ),
    ⌜args = [ge, ps, dd, x.G'.n, pI, x.Il.length, W] ∧ x.G.IsValid ∧ x.psl.length = x.G.n ∧
      x.D.IsTreeDecomposition x.G' ∧ x.Il.Nodup ∧ (∀ u ∈ x.Il, u < x.G.n) ∧
      (∀ u ∈ x.Il, ∀ v ∈ incNbrList x.G u, x.psl.getD v 0 < x.G'.n) ∧ ge + 1 + 1 < 2 ^ w ∧
      dd + x.D.encode.length < 2 ^ w ∧ W + lfPrepZ x.G x.D x.G'.n x.Il.length < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list ge x.G.encode * Assn.list ps x.psl * Assn.list dd x.D.encode * Assn.list pI x.Il *
      Assn.list W (List.replicate (lfPrepZ x.G x.D x.G'.n x.Il.length) 0)
  post := fun x args r => ⨆ (ge : ℕ) (ps : ℕ) (dd : ℕ) (pI : ℕ) (W : ℕ) (T : List ℕ),
    ⌜args = [ge, ps, dd, x.G'.n, pI, x.Il.length, W] ∧ r = W + lfPrepB x.G x.D x.G'.n ∧
      T.length = x.Il.length ∧
      ∀ i < x.Il.length, QueryOk x.D (lfNb x.G x.psl (x.Il.getD i 0)) (T.getD i 0)⌝ *
    Assn.list ge x.G.encode * Assn.list ps x.psl * Assn.list dd x.D.encode * Assn.list pI x.Il *
      incAssn W (W + x.G.n + 1) (W + x.G.n + 1 + (x.G.m + x.G.m)) x.G *
      Assn.block (W + (x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m)))
        ((x.G.m + x.G.m) + tdLoadZ x.D x.G'.n) *
      Assn.list (W + lfPrepB x.G x.D x.G'.n) T

set_option maxHeartbeats 4000000 in
theorem lfPrep_meets {w : ℕ} {p : Program} {f ibd mnb tdl qry : ℕ}
    (hp : p.procs[f]? = some (lfPrep ibd mnb tdl qry))
    (hibd : Meets w p ibd ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hmnb : Meets w p mnb ((lfMapNbSpec w).withCost fun x _ => 30 * x.1.length + 20))
    (htdl : Meets w p tdl ((tdLoadSpec w).withCost fun x _ => tdLoadCost x.2 x.1.n))
    (hqry : Meets w p qry ((lfQueriesSpec w).withCost fun x _ =>
      40 * lfDegSum x.F x.Il x.Il.length + 110 * x.Il.length + 30)) :
    Meets w p f ((lfPrepSpec w).withCost fun x _ => lfPrepCost x.G x.D x.G'.n x.Il.length) := by
  sep_enter x with hG hps hD hnd hIl hIn hge hdd hW hw1
  have hZ : tdLoadZ x.D x.G'.n = tdLoadA x.D + (x.D.k + x.D.k + x.G'.n) := rfl
  have hnb := length_targets_incNbrList hG
  have hsn := start_incNbrList_eq hG
  have hLv : ∀ v ∈ targets x.G.n (incNbrList x.G), v < x.psl.length := by
    intro v hv
    obtain ⟨u, _, hvu⟩ := List.mem_flatMap.mp hv
    rw [hps]; exact incNbrList_lt hG hvu
  have hdeg := lfDegSum_le_start (lfNb x.G x.psl) hnd hIl
  rw [lf_start_lfNb, hsn] at hdeg
  unfold lfPrepZ lfPrepB at hW ⊢
  sep_apply lp_split4 W (x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m)) (x.G.m + x.G.m)
    (tdLoadZ x.D x.G'.n) x.Il.length
  rw [encode_eq_cons]
  sep_step
  sep_step
  rw [← encode_eq_cons]
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hn hm
  subst hn hm
  refine SE.tl_tank_at 4 W (x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m) + 0) rfl ?_
  simp only [List.set_cons_succ, List.set_cons_zero]
  sep_step from ((x.G, 0) : Graph × ℕ)
  sep_apply tl_tank_zero (W + (x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m)))
  sep_step
  subst hA
  sep_apply incAssn_eq_lists W (W + x.G.n + 1) (W + x.G.n + 1 + (x.G.m + x.G.m)) x.G
  sep_apply (show Assn.list (W + (x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m)))
      (List.replicate (x.G.m + x.G.m) 0) =
    Assn.list (W + x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m))
      (List.replicate (targets x.G.n (incNbrList x.G)).length 0) by
    rw [hnb, show W + (x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m)) =
      W + x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m) by wr_omega])
  sep_step from ((targets x.G.n (incNbrList x.G), x.psl) : List ℕ × List ℕ)
  rw [show W + (x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m)) + (x.G.m + x.G.m) =
    W + x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m) + (x.G.m + x.G.m) by wr_omega]
  sep_step from ((x.G', x.D) : Graph × TreeDecomp)
  have hK0 : ∀ h, x.D.encode[0]'h = x.D.k := fun h => by
    simp [TreeDecomp.encode, encLists]; rfl
  have hEpos : 0 < x.D.encode.length := by simp [TreeDecomp.encode, encLists]
  sep_step
  rw [hK0] at hK
  subst hK
  sep_step
  subst htw ho
  rw [lf_targets_lfNb, ← lf_offsets_lfNb x.G.n x.G x.psl]
  sep_apply adj_eq W (W + x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m)) x.G.n (lfNb x.G x.psl)
  rw [hZ]
  rw [show W + x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m) + (x.G.m + x.G.m) +
      (tdLoadA x.D + (x.D.k + x.D.k + x.G'.n)) =
    W + x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m) + (x.G.m + x.G.m) + tdLoadA x.D + x.D.k +
      x.D.k + x.G'.n by wr_omega]
  have hF : ∀ u ∈ x.Il, ∀ v ∈ lfNb x.G x.psl u, v < x.G'.n := by
    intro u hu v hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
    exact hIn u hu y hy
  have hst : start (lfNb x.G x.psl) x.G.n = x.G.m + x.G.m := by rw [lf_start_lfNb, hsn]
  sep_step from (⟨x.G', x.D, ord, top, x.G.n, lfNb x.G x.psl, x.Il⟩ : LfQueriesArg)
  sep_apply (adj_eq W (W + x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m)) x.G.n
    (lfNb x.G x.psl)).symm
  rw [lf_offsets_lfNb]
  sep_apply (incAssn_eq_lists W (W + x.G.n + 1) (W + x.G.n + 1 + (x.G.m + x.G.m)) x.G).symm
  have hLn : (targets x.G.n (lfNb x.G x.psl)).length = x.G.m + x.G.m := by
    rw [length_targets, hst]
  sep_apply lp_join (W + x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m)) (x.G.m + x.G.m)
    (tdLoadA x.D) x.D.k x.G'.n (targets x.G.n (lfNb x.G x.psl)) ord par top hLn h_1.ord_len
    h_1.par_len h_2.len_top
  rw [show W + x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m) =
    W + (x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m)) by wr_omega]
  rw [show W + (x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m)) + (x.G.m + x.G.m) + tdLoadA x.D +
      x.D.k + x.D.k + x.G'.n = W + lfPrepB x.G x.D x.G'.n by unfold lfPrepB; wr_omega]
  sep_step
  simp only [lfPrepCost, incBuildCost]
  rw [hnb]
  push_cast
  wr_omega

end MinorDecomp

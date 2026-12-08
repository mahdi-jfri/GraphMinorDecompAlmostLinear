module

public import MinorDecomp.Lean.BodlRecCost
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.1: the spec of the driver, and the choice between Lemmas 5.4 and 5.5

* `brSpec` is the spec of `bodlRec`, the recursive program of Main Lemma 4.1 (`the:highlevel:bodl`):
  given a simple graph `G` with at most `k n` edges, it writes a `k`-lean tree decomposition `D` of
  `G` with `‖D‖ ≤ (k + 4)(n + 1)`. The two cases of one round (`brM`, `brJ`) call `bodlRec` through
  this spec on a graph with fewer vertices.
* `lfAny` runs Lemma 5.4 (`smLift`) when its flag is `1` and Lemma 5.5 (`bgLift`) otherwise. In
  Case 2 of Main Lemma 4.1 the flag says whether `I'` is the set of vertices of degree `< k`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The argument of the driver of Main Lemma 4.1: the graph, `k`, and the size of the output
area. -/
structure BrArg where
  G : Graph
  k : ℕ
  L : ℕ

/-- **The spec of `bodlRec`** (Main Lemma 4.1). Pre: `G` is simple with at most `k n` edges,
`k ≥ 1`, the work area at `W` has `brZ R k n` words for `R = RT(k)`, and the output area at `ob`
has `L ≥ (k + 4)(n + 1)` words. Post: a `k`-lean tree decomposition `D` of `G` with
`‖D‖ ≤ (k + 4)(n + 1)` is written at `ob`; the result is `‖D‖`. -/
def brSpec (w : ℕ) (RT : ℕ → ℕ) : Spec BrArg where
  pre := fun x args => ⨆ (ge : ℕ) (W : ℕ) (ob : ℕ),
    ⌜args = [ge, x.k, RT x.k, W, ob] ∧ x.G.IsSimple ∧ 1 ≤ x.k ∧ x.G.m ≤ x.k * x.G.n ∧
      (x.k + 4) * (x.G.n + 1) ≤ x.L ∧ ge + 2 < 2 ^ w ∧ W + brZ (RT x.k) x.k x.G.n < 2 ^ w ∧
      ob + x.L < 2 ^ w⌝ *
    Assn.list ge x.G.encode * Assn.list W (List.replicate (brZ (RT x.k) x.k x.G.n) 0) *
      Assn.list ob (List.replicate x.L 0)
  post := fun x args r => ⨆ (ge : ℕ) (W : ℕ) (ob : ℕ) (D : TreeDecomp),
    ⌜args = [ge, x.k, RT x.k, W, ob] ∧ r = D.encode.length ∧ D.IsLean x.G x.k ∧
      D.encode.length ≤ (x.k + 4) * (x.G.n + 1)⌝ *
    Assn.list ge x.G.encode *
      Assn.list ob (D.encode ++ List.replicate (x.L - D.encode.length) 0) * Assn.gc

/-- The spec of `bodlRec` with its cost `brCost`. -/
def brSpecC (w : ℕ) (RT : ℕ → ℕ) : Spec BrArg :=
  (brSpec w RT).withCost fun x _ => brCost (RT x.k) x.k x.G.n

/-- The measure of the recursion: the number of vertices. -/
def brMeasure (x : BrArg) (_ : List ℕ) : ℕ := x.G.n

/-- The facts that `lfAny` needs: those of Lemmas 5.4 and 5.5 besides the degrees, and the
bound on the degrees that the flag `fl` names. -/
structure LfAnyOk (x : SmLiftArg) (fl : ℕ) : Prop where
  simple : x.G.IsSimple
  nodup : x.Il.Nodup
  indep : x.G.IsIndepSet x.Il.toFinset
  simp : ∀ w ∈ x.Il, x.G.IsIkSimplicial x.k w
  small : fl = 1 → ∀ w ∈ x.Il, (x.G.nbrFinset w).card < x.k
  big : fl ≠ 1 → ∀ w ∈ x.Il, x.k ≤ (x.G.nbrFinset w).card
  elim : x.G.IsElimIndep x.Il.toFinset x.G' (fun y => x.phl.getD y 0)
  lean : x.D.IsLean x.G' x.k
  len_phl : x.phl.length = x.G'.n
  len_psl : x.psl.length = x.G.n
  psi : ∀ v < x.G.n, v ∉ x.Il → x.psl.getD v 0 < x.G'.n ∧ x.phl.getD (x.psl.getD v 0) 0 = v

/-- Lemma 5.4 when `fl = 1`, and Lemma 5.5 otherwise. -/
wram_def lfAny (sm bg : ℕ) (fl, ge, ps, ph, dd, n2, pI, KI, W, ob) {
  r := 0
  if fl == 1 {
    r := sm(ge, ps, ph, dd, n2, pI, KI, W, ob)
  } else {
    r := bg(ge, ps, ph, dd, n2, pI, KI, W, ob)
  }
  return r
}

/-- The spec of `lfAny`. Post: a `(k, k)`-unbreakable tree decomposition `D'` of `G` with
adhesion size `< k` and `‖D'‖ ≤ ‖D‖ + 2|E(G)| + 4|I|`, written at `ob`. -/
def lfAnySpec (w : ℕ) : Spec (SmLiftArg × ℕ) where
  pre := fun (x, fl) args => ⨆ (ge : ℕ) (ps : ℕ) (ph : ℕ) (dd : ℕ) (pI : ℕ) (W : ℕ) (ob : ℕ),
    ⌜args = [fl, ge, ps, ph, dd, x.G'.n, pI, x.Il.length, W, ob] ∧ LfAnyOk x fl ∧
      x.D.encode.length + 2 * x.G.m + 4 * x.Il.length ≤ x.L ∧ ge + 1 + 1 < 2 ^ w ∧
      dd + x.D.encode.length < 2 ^ w ∧ W + bgLiftZ x.G x.D x.G'.n x.Il.length < 2 ^ w ∧
      ob + x.L < 2 ^ w ∧ x.D.k + x.Il.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list ge x.G.encode * Assn.list ps x.psl * Assn.list ph x.phl * Assn.list dd x.D.encode *
      Assn.list pI x.Il * Assn.list W (List.replicate (bgLiftZ x.G x.D x.G'.n x.Il.length) 0) *
      Assn.list ob (List.replicate x.L 0)
  post := fun (x, fl) args r => ⨆ (ge : ℕ) (ps : ℕ) (ph : ℕ) (dd : ℕ) (pI : ℕ) (W : ℕ)
      (ob : ℕ) (D' : TreeDecomp),
    ⌜args = [fl, ge, ps, ph, dd, x.G'.n, pI, x.Il.length, W, ob] ∧ r = D'.encode.length ∧
      D'.IsTreeDecomposition x.G ∧ D'.IsUnbreakable x.G x.k x.k ∧
      (∀ s t : Fin D'.k, D'.tree.Adj s t → (D'.bag s ∩ D'.bag t).card < x.k) ∧
      D'.encode.length ≤ x.D.encode.length + 2 * x.G.m + 4 * x.Il.length⌝ *
    Assn.list ge x.G.encode * Assn.list ps x.psl * Assn.list ph x.phl * Assn.list dd x.D.encode *
      Assn.list pI x.Il * Assn.list ob (D'.encode ++ List.replicate (x.L - D'.encode.length) 0) *
      Assn.gc

/-- The cost of `lfAny`. -/
def lfAnyCost (x : SmLiftArg) : ℕ :=
  smLiftCost x.G x.D x.G'.n x.Il.length + bgLiftCost x.G x.D x.G'.n x.Il.length + 20

set_option maxHeartbeats 4000000 in
theorem lfAny_meets {w : ℕ} {p : Program} {f sm bg : ℕ} (hp : p.procs[f]? = some (lfAny sm bg))
    (hsm : Meets w p sm ((smLiftSpec w).withCost fun x _ =>
      smLiftCost x.G x.D x.G'.n x.Il.length))
    (hbg : Meets w p bg ((bgLiftSpec w).withCost fun x _ =>
      bgLiftCost x.G x.D x.G'.n x.Il.length)) :
    Meets w p f ((lfAnySpec w).withCost fun x _ => lfAnyCost x.1) := by
  sep_enter ⟨x, fl⟩ with hok hL hge hdd hW hob hDk hw1
  sep_step
  sep_step
  · have hle := smLiftZ_le x.G x.D x.G'.n x.Il.length
    sep_apply (show Assn.list W (List.replicate (bgLiftZ x.G x.D x.G'.n x.Il.length) 0) =
        Assn.list W (List.replicate (smLiftZ x.G x.D x.G'.n x.Il.length) 0) *
        Assn.list (W + smLiftZ x.G x.D x.G'.n x.Il.length)
          (List.replicate (bgLiftZ x.G x.D x.G'.n x.Il.length -
            smLiftZ x.G x.D x.G'.n x.Il.length) 0) by
      rw [← rb_split, Nat.add_sub_cancel' hle])
    sep_step from x
    all_goals try wr_omega
    all_goals try exact ⟨hok.simple, hok.nodup, hok.indep,
      fun w hw => ⟨hok.simp w hw, hok.small hcond w hw⟩, hok.elim, hok.lean, hok.len_phl,
      hok.len_psl, hok.psi⟩
    sep_run
    all_goals try sep_entail
    all_goals try (refine ms_le_gc ?_)
    all_goals try (simp only [lfAnyCost]; push_cast; wr_omega)
    done
  · sep_step from (⟨x.G, x.G', x.phl, x.psl, x.Il, x.k, x.D, x.L⟩ : BgLiftArg)
    all_goals try wr_omega
    all_goals try exact ⟨hok.simple, hok.nodup, hok.indep,
      fun w hw => ⟨hok.simp w hw, hok.big hcond w hw⟩, hok.elim, hok.lean, hok.len_phl,
      hok.len_psl, hok.psi⟩
    sep_run
    all_goals try sep_entail
    all_goals try (refine ms_le_gc ?_)
    all_goals try (simp only [lfAnyCost]; push_cast; wr_omega)
    done

end MinorDecomp

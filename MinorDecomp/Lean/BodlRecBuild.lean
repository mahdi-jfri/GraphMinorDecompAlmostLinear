module

public import MinorDecomp.Lean.BodlRecLoops
public import MinorDecomp.Lean.BodlMatchTop
public import MinorDecomp.Lean.BodlShrinkMod
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.1: building the smaller graphs, and the last steps

* `cmBuild` writes the numbers of `G / M` and the graph `cmGraph G vl` (`cmPiP`, `cmEdges`).
* `elBuild` marks `I'` (`elMark`), writes the two maps of `G * I'` (`elPhiP`), and builds
  `G * I' = gsGraph G (elPhi n I') k` with `gsBuild` of Lemma 5.8.
* `impSpec` is the improvement step that Main Lemma 4.1 assumes: from a `(2k, k)`-unbreakable
  tree decomposition `T` of `G` with adhesion size at most `2k`, a `k`-lean tree decomposition in
  time `RT(k) (‖G‖ + ‖T‖)`.
* `bodlTail` runs the improvement step, then Lemma 5.11 (`shrink`), and copies the result to the
  output area.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

lemma rb_split2 (a r : ℕ) :
    Assn.list a (List.replicate (2 + r) 0) =
      (a ↦ 0) * (a + 1 ↦ 0) * Assn.list (a + 2) (List.replicate r 0) := by
  rw [show 2 + r = 1 + (1 + r) by wr_omega, List.replicate_add, Assn.list_append,
    List.replicate_add, Assn.list_append]
  simp [mul_assoc, Nat.add_assoc]

lemma rb_split (a x y : ℕ) :
    Assn.list a (List.replicate (x + y) 0) =
      Assn.list a (List.replicate x 0) * Assn.list (a + x) (List.replicate y 0) := by
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

/-! ## `G / M` -/

/-- Build `G / M`: the numbers `cmPiL n vl` at `pl` and the graph `cmGraph G vl` at `out`. -/
wram_def cmBuild (cpi ced : ℕ) (ge, mt, c, pl, out) {
  n := mem[ge]
  m := mem[ge + 1]
  z := cpi(mt, pl, n, c / 2)
  mem[out] := n - c / 2
  mem[out + 1] := m
  z := ced(ge + 2, pl, m, out + 2)
  return 0
}

lemma cmGraph_edges_eq {G : Graph} (hG : G.IsValid) (vl : List ℕ) :
    edMap (cmPiL G.n vl) G.edges = (cmGraph G vl).edges := by
  unfold edMap cmGraph
  refine List.map_congr_left fun e he => ?_
  rw [cmPiL_getD (hG e he).1, cmPiL_getD (hG e he).2]

/-- The spec of `cmBuild`. -/
def cmBuildSpec (w : ℕ) : Spec (Graph × List ℕ) where
  pre := fun (G, vl) args => ⨆ (ge : ℕ) (mt : ℕ) (pl : ℕ) (out : ℕ),
    ⌜args = [ge, mt, vl.length, pl, out] ∧ G.IsValid ∧ vl.length / 2 + G.n < 2 ^ w ∧
      G.m + G.m < 2 ^ w ∧ ge + 2 < 2 ^ w ∧ out + 2 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list ge G.encode * Assn.list mt (mmIdx G.n vl) * Assn.list pl (List.replicate G.n 0) *
      Assn.list out (List.replicate (2 + (G.m + G.m)) 0)
  post := fun (G, vl) args r => ⨆ (ge : ℕ) (mt : ℕ) (pl : ℕ) (out : ℕ),
    ⌜args = [ge, mt, vl.length, pl, out] ∧ r = 0⌝ *
    Assn.list ge G.encode * Assn.list mt (mmIdx G.n vl) * Assn.list pl (cmPiL G.n vl) *
      Assn.list out (cmGraph G vl).encode

set_option maxHeartbeats 2000000 in
theorem cmBuild_meets {w : ℕ} {p : Program} {f cpi ced : ℕ}
    (hp : p.procs[f]? = some (cmBuild cpi ced))
    (hcpi : Meets w p cpi ((cmPiSpec w).withCost fun x _ => 50 * x.1 + 20))
    (hced : Meets w p ced ((cmEdgesSpec w).withCost fun x _ => 80 * x.1.m + 20)) :
    Meets w p f ((cmBuildSpec w).withCost fun x _ => 50 * x.1.n + 80 * x.1.m + 100) := by
  sep_enter ⟨G, vl⟩ with hG hvw hmw hgew houtw hw2
  sep_apply list_encode_two ge G
  sep_apply rb_split2 out (G.m + G.m)
  sep_step
  sep_step
  sep_step from ((G.n, vl) : ℕ × List ℕ)
  all_goals try wr_omega
  sep_step
  sep_step
  sep_step from ((G, cmPiL G.n vl) : Graph × List ℕ)
  all_goals try wr_omega
  all_goals try exact hG
  all_goals try exact length_cmPiL G.n vl
  rw [cmGraph_edges_eq hG vl]
  sep_apply (list_encode_two ge G).symm
  sep_apply (show (out ↦ G.n - vl.length / 2) * (out + 1 ↦ G.m) *
      Assn.list (out + 2) (edgeCells (cmGraph G vl).edges) = Assn.list out (cmGraph G vl).encode by
    rw [list_encode_two out (cmGraph G vl), cmGraph_m]; rfl)
  sep_run
  all_goals first | wr_omega | skip

/-! ## `G * I'` -/

/-- Every edge has an end outside the independent set `l`. -/
lemma el_hcov {G : Graph} (hG : G.IsSimple) {l : List ℕ} (hind : G.IsIndepSet l.toFinset) :
    ∀ e ∈ G.edges, e.1 ∈ elPhi G.n l ∨ e.2 ∈ elPhi G.n l := by
  intro e he
  have hv := hG.1 e he
  by_contra h
  push_neg at h
  have h1 : e.1 ∈ l := by
    by_contra h'; exact h.1 (mem_elPhi.mpr ⟨hv.1, h'⟩)
  have h2 : e.2 ∈ l := by
    by_contra h'; exact h.2 (mem_elPhi.mpr ⟨hv.2, h'⟩)
  exact hind.2 _ (List.mem_toFinset.mpr h1) _ (List.mem_toFinset.mpr h2)
    ⟨hG.2.1 e he, e, he, Or.inl ⟨rfl, rfl⟩⟩

/-- The work area of `elBuild`: the marks, the three maps, `G * I'`, and the free vertices of the
triples. -/
def elZ (n m k : ℕ) : ℕ := n + n + n + n + (8 * k * m + 8 * k * m + (m + m) + 2) + 8 * k * m

/-- Build `G * I'` for the `KI` vertices at `pI`: the numbers `elPsiL n I'` at `Z + 2n`, the list
`elPhi n I'` at `Z + 3n`, and the graph at `Z + 4n`. The result is `|V(G * I')|`. -/
wram_def elBuild (mark phi gsb : ℕ) (ge, o, nb, pI, KI, k, Z) {
  n := mem[ge]
  m := mem[ge + 1]
  z := mark(pI, KI, Z)
  c := phi(Z, Z + n, Z + n + n, Z + n + n + n, n)
  z := gsb(ge, o, nb, Z + n, c, k, Z + n + n + n + n,
    Z + n + n + n + n + 2 + (8 * k * m + 8 * k * m + (m + m)))
  return c
}

/-- The spec of `elBuild`. -/
def elBuildSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (G, l, k) args => ⨆ (ge : ℕ) (o : ℕ) (nb : ℕ) (pI : ℕ) (Z : ℕ),
    ⌜args = [ge, o, nb, pI, l.length, k, Z] ∧ G.IsSimple ∧ (∀ v ∈ l, v < G.n) ∧
      G.IsIndepSet l.toFinset ∧ (∀ v ∈ l, (incNbrList G v).length ≤ 4 * k) ∧
      Z + elZ G.n G.m k < 2 ^ w ∧ G.n + 1 < 2 ^ w ∧ 8 * k * G.m + G.m < 2 ^ w ∧
      8 * k + 8 < 2 ^ w ∧ ge + 2 < 2 ^ w⌝ *
    Assn.list ge G.encode * Assn.adj o nb G.n (incNbrList G) * Assn.list pI l *
      Assn.list Z (List.replicate (elZ G.n G.m k) 0)
  post := fun (G, l, k) args r => ⨆ (ge : ℕ) (o : ℕ) (nb : ℕ) (pI : ℕ) (Z : ℕ),
    ⌜args = [ge, o, nb, pI, l.length, k, Z] ∧ r = elCnt l G.n⌝ *
    Assn.list ge G.encode * Assn.adj o nb G.n (incNbrList G) * Assn.list pI l *
      Assn.list (Z + G.n + G.n) (elPsiL G.n l) *
      Assn.list (Z + G.n + G.n + G.n) (elPhi G.n l ++ List.replicate (G.n - elCnt l G.n) 0) *
      Assn.list (Z + G.n + G.n + G.n + G.n) (gsGraph G (elPhi G.n l) k).encode * Assn.gc

/-- The cost of `elBuild`. -/
def elBuildCost (G : Graph) (l : List ℕ) (k : ℕ) : ℕ :=
  30 * l.length + 60 * G.n + gsBuildCost G (elPhi G.n l) k + 150

set_option maxHeartbeats 4000000 in
theorem elBuild_meets {w : ℕ} {p : Program} {f mark phi gsb : ℕ}
    (hp : p.procs[f]? = some (elBuild mark phi gsb))
    (hmark : Meets w p mark ((elMarkSpec w).withCost fun x _ => 30 * x.2.length + 20))
    (hphi : Meets w p phi ((elPhiSpec w).withCost fun x _ => 60 * x.1 + 20))
    (hgsb : Meets w p gsb ((gsBuildSpec w).withCost fun x _ => gsBuildCost x.G x.vl x.k)) :
    Meets w p f ((elBuildSpec w).withCost fun x _ => elBuildCost x.1 x.2.1 x.2.2) := by
  sep_enter ⟨G, l, k⟩ with hG hl hind hdeg hZw hnw hmw hkw hgew
  have hk4 : 4 * k + 4 < 2 ^ w := by wr_omega
  have hlen := length_elPhi (n := G.n) (l := l)
  have hcnt : elCnt l G.n = (elPhi G.n l).length := rfl
  have hcov := el_hcov hG hind
  have htri := length_gsTri_le hG.1 (elPhi G.n l) k
  have hcl : elCnt l G.n ≤ G.n := elCnt_le l G.n
  unfold elZ at hZw ⊢
  sep_apply rb_split Z (G.n + G.n + G.n + G.n + (8 * k * G.m + 8 * k * G.m + (G.m + G.m) + 2))
    (8 * k * G.m)
  sep_apply rb_split Z (G.n + G.n + G.n + G.n) (8 * k * G.m + 8 * k * G.m + (G.m + G.m) + 2)
  sep_apply rb_split Z (G.n + G.n + G.n) G.n
  sep_apply rb_split Z (G.n + G.n) G.n
  sep_apply rb_split Z G.n G.n
  sep_apply list_encode_two ge G
  sep_step
  sep_step
  sep_apply (list_encode_two ge G).symm
  sep_step from ((G.n, l) : ℕ × List ℕ)
  all_goals try wr_omega
  all_goals try exact hl
  sep_step from ((G.n, l) : ℕ × List ℕ)
  all_goals try wr_omega
  sep_apply (show Assn.list (Z + (G.n + G.n + G.n + G.n)) (List.replicate
      (8 * k * G.m + 8 * k * G.m + (G.m + G.m) + 2) 0) =
    Assn.list (Z + G.n + G.n + G.n + G.n) (List.replicate
      (8 * k * G.m + 8 * k * G.m + (G.m + G.m) + 2) 0) by
    rw [show Z + (G.n + G.n + G.n + G.n) = Z + G.n + G.n + G.n + G.n by wr_omega])
  sep_apply (show Assn.list (Z + (G.n + G.n + G.n + G.n + (8 * k * G.m + 8 * k * G.m +
      (G.m + G.m) + 2))) (List.replicate (8 * k * G.m) 0) =
    Assn.list (Z + G.n + G.n + G.n + G.n + 2 + (8 * k * G.m + 8 * k * G.m + (G.m + G.m)))
      (List.replicate (8 * k * G.m) 0) by
    rw [show Z + (G.n + G.n + G.n + G.n + (8 * k * G.m + 8 * k * G.m + (G.m + G.m) + 2)) =
      Z + G.n + G.n + G.n + G.n + 2 + (8 * k * G.m + 8 * k * G.m + (G.m + G.m)) by wr_omega])
  sep_step from (⟨G, elPhi G.n l, k, 8 * k * G.m, 8 * k * G.m + 8 * k * G.m + (G.m + G.m)⟩ :
    GsBuildArg)
  all_goals try wr_omega
  all_goals try exact hG.1
  all_goals try exact hcov
  sep_apply Assn.list_append (Z + G.n + G.n + G.n + G.n) (gsGraph G (elPhi G.n l) k).encode
  sep_run
  simp only [elBuildCost]; push_cast; wr_omega

end MinorDecomp

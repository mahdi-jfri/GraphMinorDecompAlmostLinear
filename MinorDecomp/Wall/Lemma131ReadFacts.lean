module

public import MinorDecomp.Wall.Lemma131ReadProcs
import MinorDecomp.Wram.FastArithHook

/-!
# Reading the wall words of Lemma 13.1: the facts of the reader

The reader (`Lemma131Read.lean`) runs the two passes and four gathers of
`Lemma131ReadProcs.lean` on the words of a wall (`IsWallWords`). This file proves the facts that
their preconditions ask, from the facts of `IsWallWords`:

* `c1r_enc_facts`: the height, the number of branch vertices and the branch vertices are at the
  front of the words, and there are fewer paths than words;
* `c1r_first_lt`: the image of every grid vertex that is not a corner is a vertex of `G`;
* `c1r_second_paths`: each path has a vertex, its ends are vertices of `G` with table words at most
  `Q (2Q)`, and its slot is a slot of the grid;
* `c1rBt_eq_wallBranchTable`: the branch table of the first pass is `wallBranchTable W`;
* `c1r_columns`: the four columns of the table of the second pass give the four kinds of paths
  (`wallHorizVerts`, `wallHorizEdges`, `wallVertVerts`, `wallVertEdges`).
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- Each path has at least two words, so there are at most as many paths as words. -/
theorem c1r_eps_length_le (eps : List Path) : eps.length ≤ (eps.flatMap Path.encode).length := by
  induction eps with
  | nil => simp
  | cons P eps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Path.encode, encList]
    wr_omega

/-- The words at the front of the words of a wall, and the number of paths. -/
theorem c1r_enc_facts {Q : ℕ} {vm : List ℕ} {eps : List Path} {enc : List ℕ}
    (henc : enc = Q :: encList vm ++ eps.length :: eps.flatMap Path.encode) :
    enc.length = 3 + vm.length + (eps.flatMap Path.encode).length ∧
      enc.getD 0 0 = Q ∧ enc.getD 1 0 = vm.length ∧
      (∀ u < vm.length, enc.getD (2 + u) 0 = vm.getD u 0) ∧ eps.length < enc.length := by
  have hlen : enc.length = 3 + vm.length + (eps.flatMap Path.encode).length := by
    rw [henc]; simp [encList]; wr_omega
  refine ⟨hlen, by rw [henc]; rfl, by rw [henc]; rfl, fun u hu => ?_, ?_⟩
  · rw [henc, show 2 + u = u + 1 + 1 by wr_omega]
    simp only [encList, List.cons_append, List.getD_cons_succ]
    rw [List.getD_append _ _ _ _ hu]
  · have := c1r_eps_length_le eps
    wr_omega

/-- The image of every grid vertex that is not a corner is a vertex of `G`. -/
theorem c1r_first_lt {G : Graph} {Q : ℕ} (W : Wall G Q Q) {vm : List ℕ}
    (hvm : ∀ u ∈ elemWallVerts Q Q, vm.getD u 0 = W.subdiv.vertMap u) :
    ∀ u < Q * (2 * Q), isElemWallCorner Q Q (u / (2 * Q)) (u % (2 * Q)) = false →
      vm.getD u 0 < G.n := by
  intro u hu hc
  have hmem := c1r_mem_elemWallVerts hu hc
  rw [hvm u hmem]
  exact W.subdiv.vertMap_lt u hmem

/-- **The paths of the second pass.** Each path of the words has a vertex; its ends are
vertices of `G`, whose words in the table of the first pass are at most `Q (2Q)`; and its slot
is a slot of the grid. -/
theorem c1r_second_paths {G : Graph} {Q : ℕ} (W : Wall G Q Q) {vm : List ℕ} {eps : List Path}
    (hvm : ∀ u ∈ elemWallVerts Q Q, vm.getD u 0 = W.subdiv.vertMap u)
    (hall : ∀ P ∈ eps, ∃ u ∈ elemWallVerts Q Q, ∃ v ∈ elemWallVerts Q Q,
      (elemWallAdj Q Q).Adj u v ∧ P = W.subdiv.edgePath s(u, v)) :
    ∀ P ∈ eps, P.verts ≠ [] ∧ P.first < (c1rInv Q vm G.n (Q * (2 * Q))).length ∧
      P.last < (c1rInv Q vm G.n (Q * (2 * Q))).length ∧
      (c1rInv Q vm G.n (Q * (2 * Q))).getD P.first 0 ≤ Q * (2 * Q) ∧
      (c1rInv Q vm G.n (Q * (2 * Q))).getD P.last 0 ≤ Q * (2 * Q) ∧
      c1rSlotOf Q (c1rInv Q vm G.n (Q * (2 * Q))) P <
        Q * (2 * Q - 1) + (Q - 1) * (2 * Q) := by
  intro P hP
  obtain ⟨u, hu, v, hv, hadj, rfl⟩ := hall P hP
  have hinv : ∀ x ∈ elemWallVerts Q Q,
      (c1rInv Q vm G.n (Q * (2 * Q))).getD (W.subdiv.vertMap x) 0 = x + 1 :=
    fun x hx => c1rInv_spec W hvm (le_refl _) x hx (c1r_not_corner_of_mem hx).1
  have hL := c1rInv_length Q vm G.n (Q * (2 * Q))
  obtain ⟨hpath, hends⟩ := W.subdiv.edgePath_valid u hu v hv hadj
  have hu' := (c1r_not_corner_of_mem hu).1
  have hv' := (c1r_not_corner_of_mem hv).1
  have hiu := hinv u hu
  have hiv := hinv v hv
  have hmu := W.subdiv.vertMap_lt u hu
  have hmv := W.subdiv.vertMap_lt v hv
  obtain ⟨i₁, j₁, i₂, j₂, rfl, rfl, hE⟩ := hadj
  have hslot := c1rSlotOf_eq W hinv hE
  refine ⟨hpath.1, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hends with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1, hL] <;> assumption
  · rcases hends with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2, hL] <;> assumption
  · rcases hends with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1, hiu]; wr_omega
    · rw [h1, hiv]; wr_omega
  · rcases hends with ⟨-, h2⟩ | ⟨-, h2⟩
    · rw [h2, hiv]; wr_omega
    · rw [h2, hiu]; wr_omega
  · rw [hslot]
    exact (c1rSlotOfPair_spec W hE).1

/-- The branch table of the first pass is `wallBranchTable W`. -/
theorem c1rBt_eq_wallBranchTable {G : Graph} {Q : ℕ} (W : Wall G Q Q) {vm : List ℕ}
    (hvm : ∀ u ∈ elemWallVerts Q Q, vm.getD u 0 = W.subdiv.vertMap u) :
    c1rBt Q vm (Q * (2 * Q)) = wallBranchTable W := by
  apply List.ext_getElem (by rw [c1rBt_length, wallBranchTable_length])
  intro u h1 h2
  rw [c1rBt_length] at h1
  rw [← List.getD_eq_getElem _ 0 h2, c1r_wallBranchTable_getD W hvm h1]
  simp [c1rBt]

/-- **The four columns of the table of the second pass.** At `c + 4e` and `c + 4e + 1` the
table holds the place and the length of the vertices of the horizontal path `e` (`c = 0`), of
its edges (`c = 2`), of the vertices of the vertical path `e` (`c = 4 Q (2Q - 1)`), and of its
edges (`c = 4 Q (2Q - 1) + 2`). -/
theorem c1r_columns {G : Graph} {Q : ℕ} (W : Wall G Q Q) (hQ : 2 ≤ Q) {enc vm : List ℕ}
    {eps : List Path}
    (henc : enc = Q :: encList vm ++ eps.length :: eps.flatMap Path.encode)
    (hin : ∀ u ∈ elemWallVerts Q Q, ∀ v ∈ elemWallVerts Q Q, (elemWallAdj Q Q).Adj u v →
      W.subdiv.edgePath s(u, v) ∈ eps)
    (hall : ∀ P ∈ eps, ∃ u ∈ elemWallVerts Q Q, ∃ v ∈ elemWallVerts Q Q,
      (elemWallAdj Q Q).Adj u v ∧ P = W.subdiv.edgePath s(u, v))
    {inv : List ℕ} (hinv : ∀ u ∈ elemWallVerts Q Q, inv.getD (W.subdiv.vertMap u) 0 = u + 1) :
    let T := c1rTab Q vm.length inv eps (Q * (2 * Q - 1) + (Q - 1) * (2 * Q)) eps.length
    (∀ e < Q * (2 * Q - 1), T.getD (0 + 4 * e) 0 + T.getD (0 + 4 * e + 1) 0 ≤ enc.length ∧
      (enc.drop (T.getD (0 + 4 * e) 0)).take (T.getD (0 + 4 * e + 1) 0) = wallHorizVerts W e) ∧
    (∀ e < Q * (2 * Q - 1), T.getD (2 + 4 * e) 0 + T.getD (2 + 4 * e + 1) 0 ≤ enc.length ∧
      (enc.drop (T.getD (2 + 4 * e) 0)).take (T.getD (2 + 4 * e + 1) 0) = wallHorizEdges W e) ∧
    (∀ e < (Q - 1) * (2 * Q),
      T.getD (4 * (Q * (2 * Q - 1)) + 4 * e) 0 + T.getD (4 * (Q * (2 * Q - 1)) + 4 * e + 1) 0 ≤
        enc.length ∧
      (enc.drop (T.getD (4 * (Q * (2 * Q - 1)) + 4 * e) 0)).take
        (T.getD (4 * (Q * (2 * Q - 1)) + 4 * e + 1) 0) = wallVertVerts W e) ∧
    (∀ e < (Q - 1) * (2 * Q),
      T.getD (4 * (Q * (2 * Q - 1)) + 2 + 4 * e) 0 +
        T.getD (4 * (Q * (2 * Q - 1)) + 2 + 4 * e + 1) 0 ≤ enc.length ∧
      (enc.drop (T.getD (4 * (Q * (2 * Q - 1)) + 2 + 4 * e) 0)).take
        (T.getD (4 * (Q * (2 * Q - 1)) + 2 + 4 * e + 1) 0) = wallVertEdges W e) := by
  intro T
  have hs := c1rTab_spec W hQ henc hin hall hinv
  simp only [c1rNH, c1rNV] at hs
  refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨h1, h2, -, -⟩ := hs e (by wr_omega)
    have hv : c1rSlotVerts W e = wallHorizVerts W e := by
      simp [c1rSlotVerts, c1rNH, he]
    rw [Nat.zero_add]
    exact ⟨h1, h2.trans hv⟩
  · obtain ⟨-, -, h3, h4⟩ := hs e (by wr_omega)
    have hv : c1rSlotEdges W e = wallHorizEdges W e := by
      simp [c1rSlotEdges, c1rNH, he]
    rw [show 2 + 4 * e = 4 * e + 2 by wr_omega, show 4 * e + 2 + 1 = 4 * e + 3 by wr_omega]
    exact ⟨h3, h4.trans hv⟩
  · obtain ⟨h1, h2, -, -⟩ := hs (Q * (2 * Q - 1) + e) (by wr_omega)
    have hv : c1rSlotVerts W (Q * (2 * Q - 1) + e) = wallVertVerts W e := by
      simp [c1rSlotVerts, c1rNH]
    rw [show 4 * (Q * (2 * Q - 1)) + 4 * e = 4 * (Q * (2 * Q - 1) + e) by ring]
    exact ⟨h1, h2.trans hv⟩
  · obtain ⟨-, -, h3, h4⟩ := hs (Q * (2 * Q - 1) + e) (by wr_omega)
    have hv : c1rSlotEdges W (Q * (2 * Q - 1) + e) = wallVertEdges W e := by
      simp [c1rSlotEdges, c1rNH]
    rw [show 4 * (Q * (2 * Q - 1)) + 2 + 4 * e = 4 * (Q * (2 * Q - 1) + e) + 2 by ring,
      show 4 * (Q * (2 * Q - 1) + e) + 2 + 1 = 4 * (Q * (2 * Q - 1) + e) + 3 by ring]
    exact ⟨h3, h4.trans hv⟩

end

end MinorDecomp.Wall

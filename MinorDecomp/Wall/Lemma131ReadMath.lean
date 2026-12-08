module

public import MinorDecomp.Surface.Lemma101Contracts
public import MinorDecomp.Wall.Claim13ALayout
public import MinorDecomp.Grid.WallFlat
import MinorDecomp.Wram.FastArithHook

/-!
# Reading the wall words of Lemma 13.1: the facts

`Lemma131Contract` gives the wall `W` of height `Q` as words (`IsWallWords W enc`): `Q`, a list
`vm` of the images of the grid vertices, and the paths of the wall edges, in any order. The
program of Lemma 13.1 (`l131TopSpec`) reads the wall from arrays instead: for each horizontal and
each vertical edge slot of the grid, the vertices and the edges of its path
(`wallHorizVerts`, …), and the images of the grid vertices (`wallBranchTable`). The reader of
`Lemma131Read.lean` builds these arrays. This file has the facts it needs.

The reader makes two passes. The first pass writes, for each grid vertex `u` of the wall, the
number `u + 1` at the image of `u` (`c1rInv`). The images are distinct, so no write undoes an
earlier one (`c1rInv_spec`). The second pass reads the paths one by one. It finds the grid
vertices of the two ends of a path with this table, and from them the slot of the path
(`c1rSlotOfPair`). It writes the place and the length of the vertices and of the edges of the
path in a table with four words per slot (`c1rTab`). The slot of a path determines the path
(`c1rSlotOfPair_spec`), so a path that comes twice writes the same four words twice. Every
slot of a wall edge gets its path, since every wall edge has its path in the words
(`c1rTab_spec`).

The main result is `c1rTab_spec`.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- The number of horizontal edge slots of the grid of a wall of height `Q`. -/
def c1rNH (Q : ℕ) : ℕ := Q * (2 * Q - 1)

/-- The number of vertical edge slots of the grid of a wall of height `Q`. -/
def c1rNV (Q : ℕ) : ℕ := (Q - 1) * (2 * Q)

/-- The slot of the edge between the grid vertices `u₁` and `u₂`: the horizontal slot
`i (2Q - 1) + j` of the edge from `(i, j)` to `(i, j + 1)`, or the vertical slot
`c1rNH Q + i (2Q) + j` of the edge from `(i, j)` to `(i + 1, j)`. -/
def c1rSlotOfPair (Q u₁ u₂ : ℕ) : ℕ :=
  if u₁ / (2 * Q) = u₂ / (2 * Q) then
    u₁ / (2 * Q) * (2 * Q - 1) +
      (if u₁ % (2 * Q) < u₂ % (2 * Q) then u₁ % (2 * Q) else u₂ % (2 * Q))
  else
    c1rNH Q + (if u₁ / (2 * Q) < u₂ / (2 * Q) then u₁ / (2 * Q) * (2 * Q)
      else u₂ / (2 * Q) * (2 * Q)) + u₁ % (2 * Q)

/-- The vertices of the path of slot `s`. -/
def c1rSlotVerts {G : Graph} {Q : ℕ} (W : Wall G Q Q) (s : ℕ) : List ℕ :=
  if s < c1rNH Q then wallHorizVerts W s else wallVertVerts W (s - c1rNH Q)

/-- The edges of the path of slot `s`. -/
def c1rSlotEdges {G : Graph} {Q : ℕ} (W : Wall G Q Q) (s : ℕ) : List ℕ :=
  if s < c1rNH Q then wallHorizEdges W s else wallVertEdges W (s - c1rNH Q)

/-- One step of the first pass: the grid vertex `u`, if it is not a corner, writes `u + 1` at
its image `vm.getD u 0`. -/
def c1rInvStep (Q : ℕ) (vm : List ℕ) (inv : List ℕ) (u : ℕ) : List ℕ :=
  if isElemWallCorner Q Q (u / (2 * Q)) (u % (2 * Q)) then inv else inv.set (vm.getD u 0) (u + 1)

/-- The table of the first pass after the grid vertices below `k`, for `n` vertices. -/
def c1rInv (Q : ℕ) (vm : List ℕ) (n k : ℕ) : List ℕ :=
  (List.range k).foldl (c1rInvStep Q vm) (List.replicate n 0)

/-- The place in the words of the wall where the path `t` starts, when `vm` has `L` words. -/
def c1rPos (L : ℕ) (eps : List Path) (t : ℕ) : ℕ :=
  3 + L + ((eps.take t).map fun P => P.encode.length).sum

/-- The slot of the path `P`, from the table `inv` of the first pass: the slot of the grid
vertices `inv[P.first] - 1` and `inv[P.last] - 1`. -/
def c1rSlotOf (Q : ℕ) (inv : List ℕ) (P : Path) : ℕ :=
  c1rSlotOfPair Q (inv.getD P.first 0 - 1) (inv.getD P.last 0 - 1)

/-- One step of the second pass: the path `P`, written at `a`, writes the place `a + 1` and the
length of its vertices, and the place `a + 2 + |P.verts|` and the length of its edges, at the
four words of its slot. -/
def c1rTabStep (Q : ℕ) (inv : List ℕ) (tab : List ℕ) (a : ℕ) (P : Path) : List ℕ :=
  (((tab.set (4 * c1rSlotOf Q inv P) (a + 1)).set (4 * c1rSlotOf Q inv P + 1)
    P.verts.length).set (4 * c1rSlotOf Q inv P + 2) (a + 2 + P.verts.length)).set
      (4 * c1rSlotOf Q inv P + 3) P.edges.length

/-- The table of the second pass after the paths below `t`, for `N` slots. -/
def c1rTab (Q L : ℕ) (inv : List ℕ) (eps : List Path) (N t : ℕ) : List ℕ :=
  (List.range t).foldl (fun tab t' => c1rTabStep Q inv tab (c1rPos L eps t') (eps.getD t' ⟨[], []⟩))
    (List.replicate (4 * N) 0)

/-! ## Small facts -/

theorem c1r_getD_set_eq {l : List ℕ} {i d v : ℕ} (hi : i < l.length) :
    (l.set i v).getD i d = v := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_set_self]

theorem c1r_getD_set_ne {l : List ℕ} {i j d v : ℕ} (hne : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getD_eq_getElem _ _ hj,
      List.getElem_set_ne hne]
  · rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]

theorem c1r_gv_div {c i j : ℕ} (hj : j < c) : gridVertex c i j / c = i := by
  unfold gridVertex
  rw [show i * c + j = j + c * i by ring, Nat.add_mul_div_left _ _ (by wr_omega),
    Nat.div_eq_of_lt hj, Nat.zero_add]

theorem c1r_gv_mod {c i j : ℕ} (hj : j < c) : gridVertex c i j % c = j := by
  unfold gridVertex
  rw [show i * c + j = j + c * i by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

theorem c1r_gv_self (c u : ℕ) : gridVertex c (u / c) (u % c) = u := by
  unfold gridVertex
  rw [Nat.mul_comm]
  exact Nat.div_add_mod u c

theorem c1rInv_succ (Q : ℕ) (vm : List ℕ) (n k : ℕ) :
    c1rInv Q vm n (k + 1) = c1rInvStep Q vm (c1rInv Q vm n k) k := by
  simp [c1rInv, List.range_succ, List.foldl_append]

theorem c1rInv_length (Q : ℕ) (vm : List ℕ) (n k : ℕ) : (c1rInv Q vm n k).length = n := by
  induction k with
  | zero => simp [c1rInv]
  | succ k ih =>
    rw [c1rInv_succ]
    unfold c1rInvStep
    split_ifs <;> simp [ih]

theorem c1rTab_succ (Q L : ℕ) (inv : List ℕ) (eps : List Path) (N t : ℕ) :
    c1rTab Q L inv eps N (t + 1) =
      c1rTabStep Q inv (c1rTab Q L inv eps N t) (c1rPos L eps t) (eps.getD t ⟨[], []⟩) := by
  simp [c1rTab, List.range_succ, List.foldl_append]

theorem c1rTab_length (Q L : ℕ) (inv : List ℕ) (eps : List Path) (N t : ℕ) :
    (c1rTab Q L inv eps N t).length = 4 * N := by
  induction t with
  | zero => simp [c1rTab]
  | succ t ih => rw [c1rTab_succ]; simp [c1rTabStep, ih]

/-- A grid index below `Q (2Q)` that is not a corner is a vertex of the elementary wall. -/
theorem c1r_mem_elemWallVerts {Q u : ℕ} (hu : u < Q * (2 * Q))
    (hc : isElemWallCorner Q Q (u / (2 * Q)) (u % (2 * Q)) = false) :
    u ∈ elemWallVerts Q Q := by
  have hpos : 0 < 2 * Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · subst h; simp at hu
    · wr_omega
  have hi : u / (2 * Q) < Q := (Nat.div_lt_iff_lt_mul hpos).mpr hu
  have := gridVertex_mem_elemWallVerts hi (Nat.mod_lt u hpos) hc
  rwa [c1r_gv_self] at this

/-- A vertex of the elementary wall is not a corner, at its own row and column. -/
theorem c1r_not_corner_of_mem {Q u : ℕ} (hu : u ∈ elemWallVerts Q Q) :
    u < Q * (2 * Q) ∧ isElemWallCorner Q Q (u / (2 * Q)) (u % (2 * Q)) = false := by
  obtain ⟨i, j, rfl, hi, hj, hc⟩ := mem_elemWallVerts_iff.mp hu
  rw [c1r_gv_div hj, c1r_gv_mod hj]
  exact ⟨gridVertex_lt hi hj, hc⟩

/-! ## The first pass -/

/-- **The first pass.** After the grid vertices below `k`, the table holds `u + 1` at the image
of every vertex `u < k` of the elementary wall. The images are distinct
(`Subdivision.vertMap_inj`), so a later write never lands on the image of an earlier vertex. -/
theorem c1rInv_spec {G : Graph} {Q : ℕ} (W : Wall G Q Q) {vm : List ℕ}
    (hvm : ∀ u ∈ elemWallVerts Q Q, vm.getD u 0 = W.subdiv.vertMap u) {k : ℕ}
    (hk : k ≤ Q * (2 * Q)) :
    ∀ u ∈ elemWallVerts Q Q, u < k → (c1rInv Q vm G.n k).getD (W.subdiv.vertMap u) 0 = u + 1 := by
  induction k with
  | zero => intro u _ hu; wr_omega
  | succ k ih =>
    intro u hu huk
    rw [c1rInv_succ]
    unfold c1rInvStep
    split_ifs with hc
    · -- `k` is a corner, so `u ≠ k`
      have hne : u ≠ k := by
        rintro rfl
        have := (c1r_not_corner_of_mem hu).2
        rw [hc] at this
        exact Bool.noConfusion this
      exact ih (by wr_omega) u hu (by wr_omega)
    · have hkmem : k ∈ elemWallVerts Q Q :=
        c1r_mem_elemWallVerts (by wr_omega) (by simpa using hc)
      rw [hvm k hkmem]
      by_cases hku : u = k
      · subst hku
        exact c1r_getD_set_eq (by rw [c1rInv_length]; exact W.subdiv.vertMap_lt u hu)
      · rw [c1r_getD_set_ne fun h => hku (W.subdiv.vertMap_inj u hu k hkmem h.symm)]
        exact ih (by wr_omega) u hu (by wr_omega)

/-- The branch table at a grid index: `0` at a corner, else the image of the index. -/
theorem c1r_wallBranchTable_getD {G : Graph} {Q : ℕ} (W : Wall G Q Q) {vm : List ℕ}
    (hvm : ∀ u ∈ elemWallVerts Q Q, vm.getD u 0 = W.subdiv.vertMap u) {u : ℕ}
    (hu : u < Q * (2 * Q)) :
    (wallBranchTable W).getD u 0 =
      if isElemWallCorner Q Q (u / (2 * Q)) (u % (2 * Q)) then 0 else vm.getD u 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [wallBranchTable_length]; exact hu)]
  simp only [wallBranchTable, List.getElem_map, List.getElem_range]
  split_ifs with hc
  · rfl
  · rw [c1r_gv_self, hvm u (c1r_mem_elemWallVerts hu (by simpa using hc))]

/-! ## The slot of a wall edge -/

/-- **The slot of a wall edge.** For an edge of the elementary wall from `(i₁, j₁)` to
`(i₂, j₂)`, its slot is below `c1rNH Q + c1rNV Q`, and the slot's vertices and edges are those
of the path of the edge. -/
theorem c1rSlotOfPair_spec {G : Graph} {Q : ℕ} (W : Wall G Q Q) {i₁ j₁ i₂ j₂ : ℕ}
    (h : isElemWallEdge Q Q i₁ j₁ i₂ j₂) :
    let s := c1rSlotOfPair Q (gridVertex (2 * Q) i₁ j₁) (gridVertex (2 * Q) i₂ j₂)
    s < c1rNH Q + c1rNV Q ∧
      c1rSlotVerts W s =
        (W.subdiv.edgePath s(gridVertex (2 * Q) i₁ j₁, gridVertex (2 * Q) i₂ j₂)).verts ∧
      c1rSlotEdges W s =
        (W.subdiv.edgePath s(gridVertex (2 * Q) i₁ j₁, gridVertex (2 * Q) i₂ j₂)).edges := by
  obtain ⟨hi₁, hj₁, hi₂, hj₂, hc₁, hc₂, hdir⟩ := h
  intro s
  have hd₁ := c1r_gv_div (i := i₁) hj₁
  have hm₁ := c1r_gv_mod (i := i₁) hj₁
  have hd₂ := c1r_gv_div (i := i₂) hj₂
  have hm₂ := c1r_gv_mod (i := i₂) hj₂
  have hw0 : 2 * Q - 1 ≠ 0 := by wr_omega
  have hw0' : 2 * Q ≠ 0 := by wr_omega
  rcases hdir with ⟨rfl, hj | hj⟩ | ⟨rfl, ⟨hi, hpar⟩ | ⟨hi, hpar⟩⟩
  · -- horizontal, `j₂ = j₁ + 1`
    subst hj
    have hs : s = i₁ * (2 * Q - 1) + j₁ := by
      simp only [s, c1rSlotOfPair, hd₁, hm₁, hd₂, hm₂, ite_true]
      rw [ite_eq_left (by wr_omega)]
    have hlt : s < c1rNH Q := by
      rw [hs, c1rNH]
      have : (i₁ + 1) * (2 * Q - 1) ≤ Q * (2 * Q - 1) := Nat.mul_le_mul_right _ hi₁
      rw [Nat.add_mul, Nat.one_mul] at this
      wr_omega
    have hdiv : s / (2 * Q - 1) = i₁ := by
      rw [hs, show i₁ * (2 * Q - 1) + j₁ = j₁ + (2 * Q - 1) * i₁ by ring,
        Nat.add_mul_div_left _ _ (by wr_omega), Nat.div_eq_of_lt (by wr_omega), Nat.zero_add]
    have hmod : s % (2 * Q - 1) = j₁ := by
      rw [hs, show i₁ * (2 * Q - 1) + j₁ = j₁ + (2 * Q - 1) * i₁ by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by wr_omega)]
    refine ⟨by wr_omega, ?_, ?_⟩
    · simp only [c1rSlotVerts, ite_eq_left hlt, wallHorizVerts, hw0, ite_false, hdiv, hmod]
      rw [ite_eq_left ⟨hi₁, hj₂, hc₁, hc₂⟩]
    · simp only [c1rSlotEdges, ite_eq_left hlt, wallHorizEdges, hw0, ite_false, hdiv, hmod]
      rw [ite_eq_left ⟨hi₁, hj₂, hc₁, hc₂⟩]
  · -- horizontal, `j₁ = j₂ + 1`
    subst hj
    have hs : s = i₁ * (2 * Q - 1) + j₂ := by
      simp only [s, c1rSlotOfPair, hd₁, hm₁, hd₂, hm₂, ite_true]
      rw [ite_eq_right (by wr_omega)]
    have hlt : s < c1rNH Q := by
      rw [hs, c1rNH]
      have : (i₁ + 1) * (2 * Q - 1) ≤ Q * (2 * Q - 1) := Nat.mul_le_mul_right _ hi₁
      rw [Nat.add_mul, Nat.one_mul] at this
      wr_omega
    have hdiv : s / (2 * Q - 1) = i₁ := by
      rw [hs, show i₁ * (2 * Q - 1) + j₂ = j₂ + (2 * Q - 1) * i₁ by ring,
        Nat.add_mul_div_left _ _ (by wr_omega), Nat.div_eq_of_lt (by wr_omega), Nat.zero_add]
    have hmod : s % (2 * Q - 1) = j₂ := by
      rw [hs, show i₁ * (2 * Q - 1) + j₂ = j₂ + (2 * Q - 1) * i₁ by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by wr_omega)]
    have hsw : s(gridVertex (2 * Q) i₁ (j₂ + 1), gridVertex (2 * Q) i₁ j₂) =
        s(gridVertex (2 * Q) i₁ j₂, gridVertex (2 * Q) i₁ (j₂ + 1)) := Sym2.eq_swap
    refine ⟨by wr_omega, ?_, ?_⟩
    · simp only [c1rSlotVerts, ite_eq_left hlt, wallHorizVerts, hw0, ite_false, hdiv, hmod, hsw]
      rw [ite_eq_left ⟨hi₁, hj₁, hc₂, hc₁⟩]
    · simp only [c1rSlotEdges, ite_eq_left hlt, wallHorizEdges, hw0, ite_false, hdiv, hmod, hsw]
      rw [ite_eq_left ⟨hi₁, hj₁, hc₂, hc₁⟩]
  · -- vertical, `i₂ = i₁ + 1`
    subst hi
    have hs : s = c1rNH Q + i₁ * (2 * Q) + j₁ := by
      simp only [s, c1rSlotOfPair, hd₁, hm₁, hd₂]
      rw [ite_eq_right (by wr_omega), ite_eq_left (by wr_omega)]
    have hge : c1rNH Q ≤ s := by wr_omega
    have hlt' : s - c1rNH Q < c1rNV Q := by
      rw [hs, c1rNV]
      have : (i₁ + 1) * (2 * Q) ≤ (Q - 1) * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      wr_omega
    have hdiv : (s - c1rNH Q) / (2 * Q) = i₁ := by
      rw [show s - c1rNH Q = j₁ + 2 * Q * i₁ by rw [hs]; ring_nf; wr_omega,
        Nat.add_mul_div_left _ _ (by wr_omega), Nat.div_eq_of_lt hj₁, Nat.zero_add]
    have hmod : (s - c1rNH Q) % (2 * Q) = j₁ := by
      rw [show s - c1rNH Q = j₁ + 2 * Q * i₁ by rw [hs]; ring_nf; wr_omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj₁]
    have hnlt : ¬ s < c1rNH Q := by wr_omega
    refine ⟨by wr_omega, ?_, ?_⟩
    · simp only [c1rSlotVerts, ite_eq_right hnlt, wallVertVerts, hw0', ite_false, hdiv, hmod]
      rw [ite_eq_left ⟨by wr_omega, hj₁, hpar, hc₁, hc₂⟩]
    · simp only [c1rSlotEdges, ite_eq_right hnlt, wallVertEdges, hw0', ite_false, hdiv, hmod]
      rw [ite_eq_left ⟨by wr_omega, hj₁, hpar, hc₁, hc₂⟩]
  · -- vertical, `i₁ = i₂ + 1`
    subst hi
    have hs : s = c1rNH Q + i₂ * (2 * Q) + j₁ := by
      simp only [s, c1rSlotOfPair, hd₁, hm₁, hd₂]
      rw [ite_eq_right (by wr_omega), ite_eq_right (by wr_omega)]
    have hge : c1rNH Q ≤ s := by wr_omega
    have hlt' : s - c1rNH Q < c1rNV Q := by
      rw [hs, c1rNV]
      have : (i₂ + 1) * (2 * Q) ≤ (Q - 1) * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      wr_omega
    have hdiv : (s - c1rNH Q) / (2 * Q) = i₂ := by
      rw [show s - c1rNH Q = j₁ + 2 * Q * i₂ by rw [hs]; ring_nf; wr_omega,
        Nat.add_mul_div_left _ _ (by wr_omega), Nat.div_eq_of_lt hj₁, Nat.zero_add]
    have hmod : (s - c1rNH Q) % (2 * Q) = j₁ := by
      rw [show s - c1rNH Q = j₁ + 2 * Q * i₂ by rw [hs]; ring_nf; wr_omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj₁]
    have hnlt : ¬ s < c1rNH Q := by wr_omega
    have hsw : s(gridVertex (2 * Q) (i₂ + 1) j₁, gridVertex (2 * Q) i₂ j₁) =
        s(gridVertex (2 * Q) i₂ j₁, gridVertex (2 * Q) (i₂ + 1) j₁) := Sym2.eq_swap
    refine ⟨by wr_omega, ?_, ?_⟩
    · simp only [c1rSlotVerts, ite_eq_right hnlt, wallVertVerts, hw0', ite_false, hdiv, hmod, hsw]
      rw [ite_eq_left ⟨by wr_omega, hj₁, hpar, hc₂, hc₁⟩]
    · simp only [c1rSlotEdges, ite_eq_right hnlt, wallVertEdges, hw0', ite_false, hdiv, hmod, hsw]
      rw [ite_eq_left ⟨by wr_omega, hj₁, hpar, hc₂, hc₁⟩]

/-- **Every slot of a wall edge is the slot of its edge.** A slot is the slot of an edge of the
elementary wall, or its vertices and edges are empty. -/
theorem c1r_slot_cases {G : Graph} {Q : ℕ} (W : Wall G Q Q) (hQ : 2 ≤ Q) (s : ℕ) :
    (∃ i₁ j₁ i₂ j₂, isElemWallEdge Q Q i₁ j₁ i₂ j₂ ∧
      c1rSlotOfPair Q (gridVertex (2 * Q) i₁ j₁) (gridVertex (2 * Q) i₂ j₂) = s) ∨
    (c1rSlotVerts W s = [] ∧ c1rSlotEdges W s = []) := by
  have hw0 : 2 * Q - 1 ≠ 0 := by wr_omega
  have hw0' : 2 * Q ≠ 0 := by wr_omega
  by_cases hH : s < c1rNH Q
  · wr_set i := s / (2 * Q - 1)
    wr_set j := s % (2 * Q - 1)
    have hjw : j < 2 * Q - 1 := Nat.mod_lt _ (by wr_omega)
    by_cases hcond : i < Q ∧ j + 1 < 2 * Q ∧ isElemWallCorner Q Q i j = false ∧
        isElemWallCorner Q Q i (j + 1) = false
    · obtain ⟨hi, hj, hc₁, hc₂⟩ := hcond
      refine Or.inl ⟨i, j, i, j + 1, ⟨hi, by wr_omega, hi, hj, hc₁, hc₂, Or.inl ⟨rfl, Or.inl rfl⟩⟩,
        ?_⟩
      simp only [c1rSlotOfPair, c1r_gv_div (show j < 2 * Q by wr_omega),
        c1r_gv_mod (show j < 2 * Q by wr_omega), c1r_gv_div hj, c1r_gv_mod hj, ite_true]
      rw [ite_eq_left (by wr_omega)]
      have := Nat.div_add_mod s (2 * Q - 1)
      rw [Nat.mul_comm] at this
      exact this
    · refine Or.inr ⟨?_, ?_⟩
      · simp only [c1rSlotVerts, ite_eq_left hH, wallHorizVerts, hw0, ite_false]
        rw [ite_eq_right hcond]
      · simp only [c1rSlotEdges, ite_eq_left hH, wallHorizEdges, hw0, ite_false]
        rw [ite_eq_right hcond]
  · have hdm := Nat.div_add_mod' (s - c1rNH Q) (2 * Q)
    wr_set s' := s - c1rNH Q with hs'
    wr_set i := s' / (2 * Q)
    wr_set j := s' % (2 * Q)
    have hjw : j < 2 * Q := Nat.mod_lt _ (by wr_omega)
    by_cases hcond : i + 1 < Q ∧ j < 2 * Q ∧ i % 2 = j % 2 ∧
        isElemWallCorner Q Q i j = false ∧ isElemWallCorner Q Q (i + 1) j = false
    · obtain ⟨hi, hj, hpar, hc₁, hc₂⟩ := hcond
      refine Or.inl ⟨i, j, i + 1, j, ⟨by wr_omega, hj, hi, hj, hc₁, hc₂,
        Or.inr ⟨rfl, Or.inl ⟨rfl, hpar⟩⟩⟩, ?_⟩
      simp only [c1rSlotOfPair, c1r_gv_div hj, c1r_gv_mod hj]
      rw [ite_eq_right (by wr_omega), ite_eq_left (by wr_omega)]
      wr_omega
    · refine Or.inr ⟨?_, ?_⟩
      · simp only [c1rSlotVerts, ite_eq_right hH, wallVertVerts, hw0', ite_false]
        rw [ite_eq_right hcond]
      · simp only [c1rSlotEdges, ite_eq_right hH, wallVertEdges, hw0', ite_false]
        rw [ite_eq_right hcond]

/-! ## The slot of a path of the words -/

/-- The slot of an edge of the elementary wall does not depend on the order of its two ends. -/
theorem c1rSlotOfPair_comm {Q i₁ j₁ i₂ j₂ : ℕ} (h : isElemWallEdge Q Q i₁ j₁ i₂ j₂) :
    c1rSlotOfPair Q (gridVertex (2 * Q) i₁ j₁) (gridVertex (2 * Q) i₂ j₂) =
      c1rSlotOfPair Q (gridVertex (2 * Q) i₂ j₂) (gridVertex (2 * Q) i₁ j₁) := by
  obtain ⟨-, hj₁, -, hj₂, -, -, hdir⟩ := h
  simp only [c1rSlotOfPair, c1r_gv_div hj₁, c1r_gv_mod hj₁, c1r_gv_div hj₂, c1r_gv_mod hj₂]
  rcases hdir with ⟨rfl, hj⟩ | ⟨rfl, ⟨hi, -⟩ | ⟨hi, -⟩⟩
  · split_ifs <;> wr_omega
  · split_ifs <;> wr_omega
  · split_ifs <;> wr_omega

/-- **The slot of a path of the wall.** For the path of an edge `u v` of the elementary wall,
the table of the first pass gives back `u` and `v` from the two ends of the path, so the slot of
the path is the slot of the edge, in either order of the ends (`c1rSlotOfPair_comm`). -/
theorem c1rSlotOf_eq {G : Graph} {Q : ℕ} (W : Wall G Q Q) {inv : List ℕ}
    (hinv : ∀ u ∈ elemWallVerts Q Q, inv.getD (W.subdiv.vertMap u) 0 = u + 1)
    {i₁ j₁ i₂ j₂ : ℕ} (hE : isElemWallEdge Q Q i₁ j₁ i₂ j₂) :
    c1rSlotOf Q inv (W.subdiv.edgePath s(gridVertex (2 * Q) i₁ j₁, gridVertex (2 * Q) i₂ j₂)) =
      c1rSlotOfPair Q (gridVertex (2 * Q) i₁ j₁) (gridVertex (2 * Q) i₂ j₂) := by
  have hu := gridVertex_mem_elemWallVerts hE.1 hE.2.1 hE.2.2.2.2.1
  have hv := gridVertex_mem_elemWallVerts hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2.2.1
  have hadj : (elemWallAdj Q Q).Adj (gridVertex (2 * Q) i₁ j₁) (gridVertex (2 * Q) i₂ j₂) :=
    ⟨i₁, j₁, i₂, j₂, rfl, rfl, hE⟩
  obtain ⟨-, hends⟩ := W.subdiv.edgePath_valid _ hu _ hv hadj
  have hfu := hinv _ hu
  have hfv := hinv _ hv
  rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [c1rSlotOf, h1, h2, hfu, hfv, Nat.add_sub_cancel]
  · simp only [c1rSlotOf, h1, h2, hfu, hfv, Nat.add_sub_cancel]
    exact (c1rSlotOfPair_comm hE).symm

/-! ## The places of the paths in the words -/

theorem c1r_flatMap_drop (eps : List Path) (t : ℕ) :
    (eps.flatMap Path.encode).drop ((eps.take t).map fun P => P.encode.length).sum =
      (eps.drop t).flatMap Path.encode := by
  induction eps generalizing t with
  | nil => simp
  | cons P eps ih =>
    cases t with
    | zero => simp
    | succ t =>
      simp only [List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons,
        List.drop_succ_cons]
      rw [List.drop_append, List.drop_eq_nil_of_le (by wr_omega), List.nil_append,
        Nat.add_sub_cancel_left, ih]

/-- The words of the wall from the place of the path `t` on are the paths from `t` on. -/
theorem c1r_enc_drop {Q : ℕ} {vm : List ℕ} {eps : List Path} {enc : List ℕ}
    (henc : enc = Q :: encList vm ++ eps.length :: eps.flatMap Path.encode) (t : ℕ) :
    enc.drop (c1rPos vm.length eps t) = (eps.drop t).flatMap Path.encode := by
  have hpre : enc = (Q :: vm.length :: vm ++ [eps.length]) ++ eps.flatMap Path.encode := by
    rw [henc]; simp [encList]
  have hlen : (Q :: vm.length :: vm ++ [eps.length]).length = 3 + vm.length := by
    simp; wr_omega
  rw [hpre, c1rPos, ← hlen, List.drop_append, List.drop_eq_nil_of_le (by wr_omega), List.nil_append,
    Nat.add_sub_cancel_left, c1r_flatMap_drop]

/-- A list whose suffix from `a` starts with `X`: the words of `X` at `a`. -/
theorem c1r_getD_of_drop {enc X rest : List ℕ} {a : ℕ} (h : enc.drop a = X ++ rest) {i : ℕ}
    (hi : i < X.length) : enc.getD (a + i) 0 = X.getD i 0 := by
  have h1 : (enc.drop a).getD i 0 = X.getD i 0 := by
    rw [h, List.getD_append _ _ _ _ hi]
  rw [← h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem c1r_len_of_drop {enc X rest : List ℕ} {a : ℕ} (h : enc.drop a = X ++ rest)
    (hX : 0 < X.length) : a + X.length ≤ enc.length := by
  have := congrArg List.length h
  simp only [List.length_drop, List.length_append] at this
  wr_omega

/-- **The words of the path `t`** at its place `a`: the number of vertices, the vertices, the
number of edges and the edges; and the place of the next path. -/
theorem c1r_path_words {Q : ℕ} {vm : List ℕ} {eps : List Path} {enc : List ℕ}
    (henc : enc = Q :: encList vm ++ eps.length :: eps.flatMap Path.encode) {t : ℕ}
    (ht : t < eps.length) :
    let a := c1rPos vm.length eps t
    let P := eps[t]
    enc.getD a 0 = P.verts.length ∧
      (∀ i < P.verts.length, enc.getD (a + 1 + i) 0 = P.verts.getD i 0) ∧
      enc.getD (a + 1 + P.verts.length) 0 = P.edges.length ∧
      a + 2 + P.verts.length + P.edges.length ≤ enc.length ∧
      (enc.drop (a + 1)).take P.verts.length = P.verts ∧
      (enc.drop (a + 2 + P.verts.length)).take P.edges.length = P.edges ∧
      c1rPos vm.length eps (t + 1) = a + 2 + P.verts.length + P.edges.length := by
  intro a P
  have hd : enc.drop a = P.encode ++ (eps.drop (t + 1)).flatMap Path.encode := by
    rw [c1r_enc_drop henc, List.drop_eq_getElem_cons ht, List.flatMap_cons]
  have hd' : enc.drop a = [P.verts.length] ++ (P.verts ++ (P.edges.length :: P.edges ++
      (eps.drop (t + 1)).flatMap Path.encode)) := by
    rw [hd]; simp [Path.encode, encList]
  have hlenE := c1r_len_of_drop hd (by simp [Path.encode, encList])
  have hPe : P.encode.length = P.verts.length + P.edges.length + 2 := by
    simp [Path.encode, encList]; wr_omega
  refine ⟨?_, ?_, ?_, by wr_omega, ?_, ?_, ?_⟩
  · have := c1r_getD_of_drop hd' (i := 0) (by simp)
    simpa using this
  · intro i hi
    have hd1 : enc.drop (a + 1) = P.verts ++ (P.edges.length :: P.edges ++
        (eps.drop (t + 1)).flatMap Path.encode) := by
      rw [← List.drop_drop, hd']; simp
    exact c1r_getD_of_drop hd1 hi
  · have hd2 : enc.drop (a + 1 + P.verts.length) = [P.edges.length] ++ (P.edges ++
        (eps.drop (t + 1)).flatMap Path.encode) := by
      rw [← List.drop_drop, ← List.drop_drop, hd']; simp
    have := c1r_getD_of_drop hd2 (i := 0) (by simp)
    simpa using this
  · rw [← List.drop_drop, hd']; simp
  · rw [show a + 2 + P.verts.length = a + (1 + P.verts.length + 1) by wr_omega, ← List.drop_drop,
      hd']
    simp only [List.singleton_append, List.drop_succ_cons]
    rw [List.drop_append, List.drop_eq_nil_of_le (by wr_omega), List.nil_append,
      show 1 + P.verts.length - P.verts.length = 1 by wr_omega]
    simp
  · simp only [c1rPos, a] at *
    rw [List.take_add_one, List.getElem?_eq_getElem ht]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil]
    have : (eps[t]).encode.length = P.verts.length + P.edges.length + 2 := hPe
    wr_omega

/-! ## The second pass -/

/-- The four words of slot `s` in the table `T`. -/
def c1rEntry (T : List ℕ) (s : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (T.getD (4 * s) 0, T.getD (4 * s + 1) 0, T.getD (4 * s + 2) 0, T.getD (4 * s + 3) 0)

theorem c1r_getD_set (l : List ℕ) (j v i : ℕ) :
    (l.set j v).getD i 0 = if i = j ∧ j < l.length then v else l.getD i 0 := by
  split_ifs with h
  · obtain ⟨rfl, hj⟩ := h
    exact c1r_getD_set_eq hj
  · by_cases hij : i = j
    · subst hij
      have hj : ¬ i < l.length := fun hj => h ⟨rfl, hj⟩
      rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]
    · exact c1r_getD_set_ne (Ne.symm hij)

/-- The words of the table after one step of the second pass. -/
theorem c1rTabStep_getD {Q N : ℕ} {inv tab : List ℕ} {a : ℕ} {P : Path}
    (hlen : tab.length = 4 * N) (hs : c1rSlotOf Q inv P < N) (i : ℕ) :
    (c1rTabStep Q inv tab a P).getD i 0 =
      if i = 4 * c1rSlotOf Q inv P then a + 1
      else if i = 4 * c1rSlotOf Q inv P + 1 then P.verts.length
      else if i = 4 * c1rSlotOf Q inv P + 2 then a + 2 + P.verts.length
      else if i = 4 * c1rSlotOf Q inv P + 3 then P.edges.length
      else tab.getD i 0 := by
  unfold c1rTabStep
  generalize c1rSlotOf Q inv P = s₀ at hs ⊢
  simp only [c1r_getD_set, List.length_set]
  split_ifs <;> wr_omega

/-- One step of the second pass writes the four words of the slot of its path. -/
theorem c1rTabStep_entry_self {Q N : ℕ} {inv tab : List ℕ} {a : ℕ} {P : Path}
    (hlen : tab.length = 4 * N) (hs : c1rSlotOf Q inv P < N) :
    c1rEntry (c1rTabStep Q inv tab a P) (c1rSlotOf Q inv P) =
      (a + 1, P.verts.length, a + 2 + P.verts.length, P.edges.length) := by
  simp only [c1rEntry, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [c1rTabStep_getD hlen hs] <;> split_ifs <;>
    first | rfl | (exfalso; wr_omega)

/-- One step of the second pass keeps the four words of the other slots. -/
theorem c1rTabStep_entry_ne {Q N : ℕ} {inv tab : List ℕ} {a : ℕ} {P : Path}
    (hlen : tab.length = 4 * N) (hs : c1rSlotOf Q inv P < N) {s : ℕ}
    (hne : s ≠ c1rSlotOf Q inv P) :
    c1rEntry (c1rTabStep Q inv tab a P) s = c1rEntry tab s := by
  simp only [c1rEntry, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [c1rTabStep_getD hlen hs] <;> split_ifs <;>
    first | rfl | (exfalso; wr_omega)

/-- **The invariant of the second pass.** After the paths below `t`, the four words of a slot are
`0` and no path below `t` has this slot, or they are the words of a path below `t` with this
slot. -/
theorem c1rTab_inv {Q L N : ℕ} {inv : List ℕ} {eps : List Path}
    (hslot : ∀ t < eps.length, c1rSlotOf Q inv (eps.getD t ⟨[], []⟩) < N) :
    ∀ t ≤ eps.length, ∀ s < N,
      (c1rEntry (c1rTab Q L inv eps N t) s = (0, 0, 0, 0) ∧
        ∀ t' < t, c1rSlotOf Q inv (eps.getD t' ⟨[], []⟩) ≠ s) ∨
      ∃ t' < t, c1rSlotOf Q inv (eps.getD t' ⟨[], []⟩) = s ∧
        c1rEntry (c1rTab Q L inv eps N t) s =
          (c1rPos L eps t' + 1, (eps.getD t' ⟨[], []⟩).verts.length,
            c1rPos L eps t' + 2 + (eps.getD t' ⟨[], []⟩).verts.length,
            (eps.getD t' ⟨[], []⟩).edges.length) := by
  intro t
  induction t with
  | zero =>
    intro _ s _
    left
    refine ⟨?_, fun t' ht' => absurd ht' (by wr_omega)⟩
    simp [c1rEntry, c1rTab]
  | succ t ih =>
    intro ht s hs
    rw [c1rTab_succ]
    by_cases h : s = c1rSlotOf Q inv (eps.getD t ⟨[], []⟩)
    · right
      refine ⟨t, by wr_omega, h.symm, ?_⟩
      rw [h, c1rTabStep_entry_self (c1rTab_length Q L inv eps N t) (hslot t (by wr_omega))]
    · rw [c1rTabStep_entry_ne (c1rTab_length Q L inv eps N t) (hslot t (by wr_omega)) h]
      rcases ih (by wr_omega) s hs with ⟨h0, hno⟩ | ⟨t', ht', hsl, he⟩
      · left
        refine ⟨h0, fun t' ht' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with ht' | rfl
        · exact hno t' ht'
        · exact fun h' => h h'.symm
      · right
        exact ⟨t', by wr_omega, hsl, he⟩

/-- **The table of the second pass.** After all the paths, the four words of every slot give the
place and the length of the vertices and of the edges of the path of the slot, in the words of
the wall. A slot that no path has is the slot of no wall edge (`c1r_slot_cases`), since every
wall edge has its path in the words. -/
theorem c1rTab_spec {G : Graph} {Q : ℕ} (W : Wall G Q Q) (hQ : 2 ≤ Q) {enc vm : List ℕ}
    {eps : List Path}
    (henc : enc = Q :: encList vm ++ eps.length :: eps.flatMap Path.encode)
    (hin : ∀ u ∈ elemWallVerts Q Q, ∀ v ∈ elemWallVerts Q Q, (elemWallAdj Q Q).Adj u v →
      W.subdiv.edgePath s(u, v) ∈ eps)
    (hall : ∀ P ∈ eps, ∃ u ∈ elemWallVerts Q Q, ∃ v ∈ elemWallVerts Q Q,
      (elemWallAdj Q Q).Adj u v ∧ P = W.subdiv.edgePath s(u, v))
    {inv : List ℕ} (hinv : ∀ u ∈ elemWallVerts Q Q, inv.getD (W.subdiv.vertMap u) 0 = u + 1) :
    ∀ s < c1rNH Q + c1rNV Q,
      let T := c1rTab Q vm.length inv eps (c1rNH Q + c1rNV Q) eps.length
      T.getD (4 * s) 0 + T.getD (4 * s + 1) 0 ≤ enc.length ∧
      (enc.drop (T.getD (4 * s) 0)).take (T.getD (4 * s + 1) 0) = c1rSlotVerts W s ∧
      T.getD (4 * s + 2) 0 + T.getD (4 * s + 3) 0 ≤ enc.length ∧
      (enc.drop (T.getD (4 * s + 2) 0)).take (T.getD (4 * s + 3) 0) = c1rSlotEdges W s := by
  intro s hs T
  -- the slot of each path of the words, and its vertices and edges
  have hpath : ∀ t < eps.length, c1rSlotOf Q inv (eps.getD t ⟨[], []⟩) < c1rNH Q + c1rNV Q ∧
      c1rSlotVerts W (c1rSlotOf Q inv (eps.getD t ⟨[], []⟩)) = (eps.getD t ⟨[], []⟩).verts ∧
      c1rSlotEdges W (c1rSlotOf Q inv (eps.getD t ⟨[], []⟩)) = (eps.getD t ⟨[], []⟩).edges := by
    intro t ht
    rw [List.getD_eq_getElem _ _ ht]
    obtain ⟨u, -, v, -, hadj, hP⟩ := hall _ (List.getElem_mem ht)
    obtain ⟨i₁, j₁, i₂, j₂, rfl, rfl, hE⟩ := hadj
    rw [hP, c1rSlotOf_eq W hinv hE]
    exact c1rSlotOfPair_spec W hE
  rcases c1rTab_inv (L := vm.length) (fun t ht => (hpath t ht).1) eps.length le_rfl s hs with
    ⟨h0, hno⟩ | ⟨t', ht', hsl, he⟩
  · -- no path has the slot `s`: it is the slot of no wall edge
    simp only [c1rEntry, Prod.mk.injEq] at h0
    obtain ⟨e0, e1, e2, e3⟩ := h0
    have hempty : c1rSlotVerts W s = [] ∧ c1rSlotEdges W s = [] := by
      rcases c1r_slot_cases W hQ s with ⟨i₁, j₁, i₂, j₂, hE, hsl⟩ | h
      · exfalso
        have hu := gridVertex_mem_elemWallVerts hE.1 hE.2.1 hE.2.2.2.2.1
        have hv := gridVertex_mem_elemWallVerts hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2.2.1
        have hmem := hin _ hu _ hv ⟨i₁, j₁, i₂, j₂, rfl, rfl, hE⟩
        obtain ⟨t', ht', hP⟩ := List.mem_iff_getElem.mp hmem
        refine hno t' ht' ?_
        rw [List.getD_eq_getElem _ _ ht', hP, c1rSlotOf_eq W hinv hE, hsl]
      · exact h
    simp only [T, e0, e1, e2, e3, List.take_zero, hempty, Nat.zero_add, Nat.zero_le, and_self]
  · simp only [c1rEntry, Prod.mk.injEq] at he
    obtain ⟨e0, e1, e2, e3⟩ := he
    obtain ⟨-, hV, hE'⟩ := hpath t' ht'
    rw [hsl] at hV hE'
    obtain ⟨-, -, -, hlen, hv, hed, -⟩ := c1r_path_words henc ht'
    rw [List.getD_eq_getElem _ _ ht'] at e1 e2 e3 hV hE'
    simp only [T, e0, e1, e2, e3, hV, hE']
    refine ⟨by wr_omega, hv, by wr_omega, hed⟩

end

end MinorDecomp.Wall

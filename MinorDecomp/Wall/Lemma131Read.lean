module

public import MinorDecomp.Wall.Lemma131ReadFacts
public import MinorDecomp.Wall.Lemma131RingsAlgo
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Reading the wall words of Lemma 13.1

The program of Lemma 13.1 gets the wall as words (`IsWallWords`): the height `Q`, the branch vertex
of each grid vertex, and the path of each edge of the elementary wall, in any order. The top of
the program (`l131TopSpec`) wants the wall as nine arrays (`wallReadAssn`): the vertices and the
edges of the horizontal and of the vertical paths as adjacency arrays, and the branch table.

The reader `c1rRead` builds them in two passes and four gathers (`Lemma131ReadProcs.lean`):

1. the first pass writes the table `inv` of the grid vertex of each branch vertex, and the branch
   table;
2. the second pass finds the slot of each path from the grid vertices of its ends, and writes the
   place and the length of its vertices and of its edges at the four words of the slot;
3. each gather reads one column of this table and copies the paths into adjacency arrays.

It writes the nine pointers at `hp` (in the order of the arguments of `l131TopSpec`) and the arrays
after its scratch tables. Its time and memory are linear in the size of `G` and of the words.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- **The reader of the wall words.** The arguments are the pointer `wP` of the words, the
number `n` of vertices of `G`, the height `Q`, the number `L` of branch vertices in the words,
and the start `hp` of the free memory. It writes the nine pointers at `hp`, the branch table at
`hp + 9`, the scratch tables `inv` and `tab`, then the four pairs of adjacency arrays. -/
wram_def c1rRead (firstP secondP gatherP : ℕ) (wP, n, Q, L, hp) {
  tq := 2 * Q
  nb := Q * tq
  w1 := tq - 1
  nh := Q * w1
  q1 := Q - 1
  nv := q1 * tq
  ns := nh + nv
  bt := hp + 9
  inv := bt + nb
  tab := inv + n
  z := firstP(wP, Q, L, inv, bt)
  z := secondP(wP, Q, L, inv, tab)
  o1 := 4 * ns
  o1 := tab + o1
  c0 := 0
  r1 := gatherP(wP, tab, c0, nh, o1)
  c2 := 2
  r2 := gatherP(wP, tab, c2, nh, r1)
  c3 := 4 * nh
  r3 := gatherP(wP, tab, c3, nv, r2)
  c4 := c3 + 2
  r4 := gatherP(wP, tab, c4, nv, r3)
  mem[hp] := o1
  mem[hp + 1] := o1 + nh + 1
  mem[hp + 2] := r2
  mem[hp + 3] := r2 + nv + 1
  mem[hp + 4] := r1
  mem[hp + 5] := r1 + nh + 1
  mem[hp + 6] := r3
  mem[hp + 7] := r3 + nv + 1
  mem[hp + 8] := bt
  return r4
}

/-- Logical index of `c1rReadSpec`: the graph `G`, the height `Q`, the wall `W`, its words `enc`,
and the free memory `rem` left to the caller. -/
structure C1rReadIn where
  /-- The graph. -/
  G : Graph
  /-- The height of the wall. -/
  Q : ℕ
  /-- The wall. -/
  W : Wall G Q Q
  /-- The words of the wall. -/
  enc : List ℕ
  /-- The free memory left to the caller. -/
  rem : ℕ

/-- The memory of the reader. -/
def c1rReadSpace (G : Graph) : ℕ := 20 * (G.n + G.m) + 60

/-- The time of the reader, for words of length `L`. -/
def c1rReadCost (G : Graph) (L : ℕ) : ℕ := 600 * (G.n + G.m + L) + 2000

/-- Word-RAM specification of `c1rRead`.

* **Arguments:** `[wP, G.n, Q, enc[1], hp]`.
* **Precondition:** `G` is valid, `Q ≥ 2`, and `enc` writes the wall `W` (`IsWallWords`).
* **Postcondition:** the nine pointers at `hp`, in the order `oh, vh, ov, vv, ohe, hE, ove, vE,
  bt`, and the nine arrays of `W` (`wallReadAssn`), laid out one after the other as the facts
  say, below the returned end `v`. -/
def c1rReadSpec (w : ℕ) : Spec C1rReadIn where
  pre := fun x args => ⨆ (wP : ℕ) (hp : ℕ),
    ⌜args = [wP, x.G.n, x.Q, x.enc.getD 1 0, hp] ∧ x.G.IsValid ∧ 2 ≤ x.Q ∧
      IsWallWords x.W x.enc ∧ wP + x.enc.length < 2 ^ w ∧
      hp + c1rReadSpace x.G + x.rem < 2 ^ w⌝ *
    Assn.list wP x.enc * Assn.free hp (c1rReadSpace x.G + x.rem)
  post := fun x args v => ⨆ (wP : ℕ) (hp : ℕ) (oh : ℕ) (vh : ℕ) (ov : ℕ) (vv : ℕ) (ohe : ℕ)
      (hE : ℕ) (ove : ℕ) (vE : ℕ) (bt : ℕ),
    ⌜args = [wP, x.G.n, x.Q, x.enc.getD 1 0, hp] ∧ bt = hp + 9 ∧
      oh = hp + 9 + x.Q * (2 * x.Q) + x.G.n +
        4 * (x.Q * (2 * x.Q - 1) + (x.Q - 1) * (2 * x.Q)) ∧
      vh = oh + x.Q * (2 * x.Q - 1) + 1 ∧
      ohe = vh + start (wallHorizVerts x.W) (x.Q * (2 * x.Q - 1)) ∧
      hE = ohe + x.Q * (2 * x.Q - 1) + 1 ∧
      ov = hE + start (wallHorizEdges x.W) (x.Q * (2 * x.Q - 1)) ∧
      vv = ov + (x.Q - 1) * (2 * x.Q) + 1 ∧
      ove = vv + start (wallVertVerts x.W) ((x.Q - 1) * (2 * x.Q)) ∧
      vE = ove + (x.Q - 1) * (2 * x.Q) + 1 ∧
      v = vE + start (wallVertEdges x.W) ((x.Q - 1) * (2 * x.Q)) ∧
      v ≤ hp + c1rReadSpace x.G⌝ *
    Assn.list wP x.enc * Assn.list hp [oh, vh, ov, vv, ohe, hE, ove, vE, bt] *
    wallReadAssn oh vh ohe hE ov vv ove vE bt x.Q (wallHorizVerts x.W) (wallHorizEdges x.W)
      (wallVertVerts x.W) (wallVertEdges x.W) (wallBranchTable x.W) *
    Assn.free v x.rem

end

/-- Cut a free block into five blocks, one after the other. -/
theorem c1r_free_split5 (a x₁ x₂ x₃ x₄ y t : ℕ) (h : t = x₁ + x₂ + x₃ + x₄ + y) :
    Assn.free a t = Assn.free a x₁ * Assn.free (a + x₁) x₂ * Assn.free (a + x₁ + x₂) x₃ *
      Assn.free (a + x₁ + x₂ + x₃) x₄ * Assn.free (a + x₁ + x₂ + x₃ + x₄) y := by
  subst h
  rw [c1r_free_add a (x₁ + x₂ + x₃ + x₄) y, c1r_free_add a (x₁ + x₂ + x₃) x₄,
    c1r_free_add a (x₁ + x₂) x₃, c1r_free_add a x₁ x₂]
  simp only [Nat.add_assoc]

set_option maxHeartbeats 1600000 in
/-- `c1rRead` meets `c1rReadSpec`, given the specs of the passes and of the gather. -/
public theorem c1rRead_meets {w : ℕ} {p : Program} {f firstP secondP gatherP : ℕ}
    (hproc : p.procs[f]? = some (c1rRead firstP secondP gatherP))
    (hfirst : Meets w p firstP ((c1rFirstSpec w).withCost fun x _ => c1rFirstCost x.Q))
    (hsecond : Meets w p secondP
      ((c1rSecondSpec w).withCost fun x _ => c1rSecondCost x.eps.length))
    (hgather : Meets w p gatherP
      ((c1rGatherSpec w).withCost fun x _ => c1rGatherCost x.n (start x.G x.n))) :
    Meets w p f ((c1rReadSpec w).withCost fun x _ => c1rReadCost x.G x.enc.length) := by
  sep_enter ⟨G, Q, W, enc, rem⟩ with hG hQ hW hwE hwH
  obtain ⟨vm, eps, henc, hvm, hin, hall⟩ := hW
  obtain ⟨hlen, h0, h1, hvmE, hepsL⟩ := c1r_enc_facts henc
  dsimp only [c1rReadCost]
  have hgrid := wall_grid_size_le hQ W
  have hS1 := start_wallHorizVerts_le hG hQ W
  have hS2 := start_wallHorizEdges_le hG hQ W
  have hS3 := start_wallVertVerts_le hG hQ W
  have hS4 := start_wallVertEdges_le hG hQ W
  have hB : Q * (2 * Q - 1) ≤ Q * (2 * Q) := Nat.mul_le_mul_left _ (by wr_omega)
  have hC : (Q - 1) * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
  have hBpos : Q ≤ Q * (2 * Q - 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hCpos : 2 * Q ≤ (Q - 1) * (2 * Q) := Nat.le_mul_of_pos_left _ (by wr_omega)
  have hB' : Q * (2 * Q - 1) = Q * (2 * Q) - Q := by rw [Nat.mul_sub_one]
  have hC' : (Q - 1) * (2 * Q) = Q * (2 * Q) - 2 * Q := by rw [Nat.sub_one_mul]
  have hA4 : 4 * Q ≤ Q * (2 * Q) := by wr_nlinarith
  have hsp : 9 + Q * (2 * Q) + G.n + 4 * (Q * (2 * Q - 1) + (Q - 1) * (2 * Q)) +
      (Q * (2 * Q - 1) + 1 + start (wallHorizVerts W) (Q * (2 * Q - 1))) +
      (Q * (2 * Q - 1) + 1 + start (wallHorizEdges W) (Q * (2 * Q - 1))) +
      ((Q - 1) * (2 * Q) + 1 + start (wallVertVerts W) ((Q - 1) * (2 * Q))) +
      ((Q - 1) * (2 * Q) + 1 + start (wallVertEdges W) ((Q - 1) * (2 * Q))) ≤
        c1rReadSpace G := by
    unfold c1rReadSpace; wr_omega
  rw [c1r_free_split5 hp 9 (Q * (2 * Q)) G.n (4 * (Q * (2 * Q - 1) + (Q - 1) * (2 * Q)))
    (Q * (2 * Q - 1) + 1 + start (wallHorizVerts W) (Q * (2 * Q - 1)) +
      (Q * (2 * Q - 1) + 1 + start (wallHorizEdges W) (Q * (2 * Q - 1)) +
      ((Q - 1) * (2 * Q) + 1 + start (wallVertVerts W) ((Q - 1) * (2 * Q)) +
      ((Q - 1) * (2 * Q) + 1 + start (wallVertEdges W) ((Q - 1) * (2 * Q)) +
      (rem + (c1rReadSpace G - (9 + Q * (2 * Q) + G.n +
        4 * (Q * (2 * Q - 1) + (Q - 1) * (2 * Q)) +
        (Q * (2 * Q - 1) + 1 + start (wallHorizVerts W) (Q * (2 * Q - 1))) +
        (Q * (2 * Q - 1) + 1 + start (wallHorizEdges W) (Q * (2 * Q - 1))) +
        ((Q - 1) * (2 * Q) + 1 + start (wallVertVerts W) ((Q - 1) * (2 * Q))) +
        ((Q - 1) * (2 * Q) + 1 + start (wallVertEdges W) ((Q - 1) * (2 * Q)))))))))) _
    (by wr_omega)]
  rw [c1r_free_eq hp 9, c1r_free_eq (hp + 9), c1r_free_eq (hp + 9 + Q * (2 * Q)),
    c1r_free_eq (hp + 9 + Q * (2 * Q) + G.n)]
  wr_set R4 := rem + (c1rReadSpace G - (9 + Q * (2 * Q) + G.n +
        4 * (Q * (2 * Q - 1) + (Q - 1) * (2 * Q)) +
        (Q * (2 * Q - 1) + 1 + start (wallHorizVerts W) (Q * (2 * Q - 1))) +
        (Q * (2 * Q - 1) + 1 + start (wallHorizEdges W) (Q * (2 * Q - 1))) +
        ((Q - 1) * (2 * Q) + 1 + start (wallVertVerts W) ((Q - 1) * (2 * Q))) +
        ((Q - 1) * (2 * Q) + 1 + start (wallVertEdges W) ((Q - 1) * (2 * Q))))) with hR4
  have hfl := c1r_first_lt W hvm
  have hP := c1r_second_paths W hvm hall
  have hinvS : ∀ u ∈ elemWallVerts Q Q,
      (c1rInv Q vm G.n (Q * (2 * Q))).getD (W.subdiv.vertMap u) 0 = u + 1 :=
    fun u hu => c1rInv_spec W hvm (le_refl _) u hu (c1r_not_corner_of_mem hu).1
  obtain ⟨hc1, hc2, hc3, hc4⟩ := c1r_columns W hQ henc hin hall hinvS
  have hTL := c1rTab_length Q vm.length (c1rInv Q vm G.n (Q * (2 * Q))) eps
    (Q * (2 * Q - 1) + (Q - 1) * (2 * Q)) eps.length
  have hinvL := c1rInv_length Q vm G.n (Q * (2 * Q))
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  subst hw1 hnb hnv hns hinv htab
  sep_step from (⟨enc, vm, Q, G.n⟩ : C1rFirstIn)
  sep_step from (⟨enc, vm, eps, c1rInv Q vm G.n (Q * (2 * Q)), Q,
    Q * (2 * Q - 1) + (Q - 1) * (2 * Q)⟩ : C1rSecondIn)
  sep_step; sep_step; sep_step
  sep_step from (⟨enc, c1rTab Q vm.length (c1rInv Q vm G.n (Q * (2 * Q))) eps
    (Q * (2 * Q - 1) + (Q - 1) * (2 * Q)) eps.length, 0, Q * (2 * Q - 1), wallHorizVerts W,
    Q * (2 * Q - 1) + 1 + start (wallHorizEdges W) (Q * (2 * Q - 1)) +
      ((Q - 1) * (2 * Q) + 1 + start (wallVertVerts W) ((Q - 1) * (2 * Q)) +
      ((Q - 1) * (2 * Q) + 1 + start (wallVertEdges W) ((Q - 1) * (2 * Q)) + R4))⟩ : C1rGatherIn)
  sep_step
  sep_step from (⟨enc, c1rTab Q vm.length (c1rInv Q vm G.n (Q * (2 * Q))) eps
    (Q * (2 * Q - 1) + (Q - 1) * (2 * Q)) eps.length, 2, Q * (2 * Q - 1), wallHorizEdges W,
    (Q - 1) * (2 * Q) + 1 + start (wallVertVerts W) ((Q - 1) * (2 * Q)) +
      ((Q - 1) * (2 * Q) + 1 + start (wallVertEdges W) ((Q - 1) * (2 * Q)) + R4)⟩ : C1rGatherIn)
  sep_step
  sep_step from (⟨enc, c1rTab Q vm.length (c1rInv Q vm G.n (Q * (2 * Q))) eps
    (Q * (2 * Q - 1) + (Q - 1) * (2 * Q)) eps.length, 4 * (Q * (2 * Q - 1)), (Q - 1) * (2 * Q),
    wallVertVerts W,
    (Q - 1) * (2 * Q) + 1 + start (wallVertEdges W) ((Q - 1) * (2 * Q)) + R4⟩ : C1rGatherIn)
  sep_step
  sep_step from (⟨enc, c1rTab Q vm.length (c1rInv Q vm G.n (Q * (2 * Q))) eps
    (Q * (2 * Q - 1) + (Q - 1) * (2 * Q)) eps.length, 4 * (Q * (2 * Q - 1)) + 2,
    (Q - 1) * (2 * Q), wallVertEdges W, R4⟩ : C1rGatherIn)
  rw [c1rBt_eq_wallBranchTable W hvm]
  sep_run
  rw [hR4, c1r_free_add _ rem]
  simp only [wallReadAssn]
  sep_entail
  have hcost : c1rFirstCost Q + c1rSecondCost eps.length +
      c1rGatherCost (Q * (2 * Q - 1)) (start (wallHorizVerts W) (Q * (2 * Q - 1))) +
      c1rGatherCost (Q * (2 * Q - 1)) (start (wallHorizEdges W) (Q * (2 * Q - 1))) +
      c1rGatherCost ((Q - 1) * (2 * Q)) (start (wallVertVerts W) ((Q - 1) * (2 * Q))) +
      c1rGatherCost ((Q - 1) * (2 * Q)) (start (wallVertEdges W) ((Q - 1) * (2 * Q))) + 188 ≤
        600 * (G.n + G.m + enc.length) + 2000 := by
    unfold c1rFirstCost c1rSecondCost c1rGatherCost
    wr_omega
  wr_omega

end MinorDecomp.Wall

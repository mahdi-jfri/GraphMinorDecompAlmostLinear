module

public import MinorDecomp.Surface.MeshOrderModule
public import MinorDecomp.Surface.SizesAlgo
public import MinorDecomp.Surface.Lemma101Contracts
public import MinorDecomp.Surface.Lemma101
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# The bounds `σ` and `Q` of Lemma 10.1 on the machine

Step 1 of the program of Lemma 10.1 (`lem:r5g-local`) computes the numbers of the
proof from `H`: `p = |V(H)|`, the mesh order `M` of Lemma 10.9, the constant `D` of Lemma 10.7, the
sizes `s_h, …, s_0`, the bound `σ = s_0 + M + h (D + 3) + 10` and the wall height
`Q = max (Q_C1(p, σ), 3σ + 5)`.

* `meshOrderAt`: the program `meshOrder` of `M` (`Surface/MeshOrderModule.lean`) in the memory
  convention of the other entries: it writes `M` at the start of a free block and returns the end
  of the block it used (`meshOrderAtSpec`).
* `surfBounds`: reads `p` from `H.encode`, calls the entry of `D` (`bandConstSpec`, from
  `Lemma107Contract`), `meshOrderAt`, the entry of `σ` (`surfSigmaSpec`, `Surface/SizesAlgo.lean`)
  and the entry of the height of Lemma 13.1 (`wallHeightSpec`, from `Lemma131Contract`), and writes
  `σ` and `Q` (`surfBoundsSpec`, `surfBounds_meets`). The spec has the form of the bound
  evaluator of the contract of Lemma 10.1 in the module table.
* The program reads `p` as `max (|V(H)|) 5` (`boundP`), so that it runs for every simple `H`. For
  a nonplanar simple `H`, `|V(H)| ≥ 5`, and the numbers are those of Lemma 10.1
  (`boundSigma_eq`, `boundHeight_eq`).
* Its time and memory `boundsCost` depend only on `H`: they are the costs of the four entries at
  `H`, plus a constant.
* `surfBoundsMod`: the module of the two procedures, and `surfBoundsMod_meets`.
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-! ## The costs of the program of `M` as functions of `|V(H)|`, `|E(H)|` and `M` -/

/-- `wordTestCost` with `H` given by its numbers of vertices and edges. -/
def wordTestCostOf (n m lim M : ℕ) : ℕ :=
  25 * lim + embedTestCost n m (2 * lim) + 60 * meshCap lim M + (80 * M + 130) * lim +
    (∑ g ∈ Finset.range (2 * lim + 1), hasMinorSearchTime (n + m) (meshSizeOf g M)) + 400

/-- `meshRoundCost` with `H` given by its numbers of vertices and edges. -/
def meshRoundCostOf (n m M : ℕ) : ℕ :=
  (scanDepthRoundCost (wordTestCostOf n m (n.choose 2) M) (n.choose 2) 2 + 15) *
    (n.choose 2 + 1) + 100

/-- `meshOrderCost` with `H` given by its numbers of vertices and edges and its mesh order. -/
def meshOrderCostOf (n m Mb : ℕ) : ℕ :=
  smallPlanarTestTime (n + m) + (∑ M ∈ Finset.Ico 4 (Mb + 1), meshRoundCostOf n m M) + 300

/-- `meshOrderSpace` with `H` given by its numbers of vertices and edges and its mesh order. -/
def meshOrderSpaceOf (n m Mb : ℕ) : ℕ :=
  smallPlanarTestSpace (n + m) + 6 + n.choose 2 + embedSpace n m (2 * n.choose 2) +
    (meshCap (n.choose 2) Mb + hasMinorSearchSpace (n + m) (meshCap (n.choose 2) Mb))

theorem meshOrderCost_eq (H : Graph) :
    meshOrderCost H = meshOrderCostOf H.n H.m (surfaceMeshBound H.encode) := rfl

theorem meshOrderSpace_eq (H : Graph) :
    meshOrderSpace H = meshOrderSpaceOf H.n H.m (surfaceMeshBound H.encode) := rfl

/-- The mesh order of a simple graph is at least `4`. -/
theorem four_le_surfaceMeshBound {H : Graph} (hS : H.IsSimple) :
    4 ≤ surfaceMeshBound H.encode := by
  by_cases hpl : H.EmbedsIn 2 True
  · rw [surfaceMeshBound_of_planar hS hpl]
  · exact (surfaceMeshBound_isLeast hS hpl).1.1

/-! ## The mesh order in the memory convention of the entries -/

/-- Call `meshOrder` on the block after `hp`, write `M` at `hp`, and return the end of the used
block, `hp + meshOrderSpace H + 2`. -/
wram_def meshOrderAt (order : ℕ) (hPtr, hp) {
  hp1 := hp + 1
  M := order(hPtr, hp1)
  n := mem[hPtr]
  m := mem[hPtr + 1]
  L := n * (n - 1) / 2
  cap := 2 + 2 * (8 * L * M * M + 2 * L * M)
  s1 := 59 + 4 * (n + m) + 6 + L
  s2 := 10 * (4 * (n + m + 2 * L + 1)) + n + m + 10
  s3 := cap + (2 * (n + m) + 4 * cap + 7)
  mem[hp] := M
  return hp1 + s1 + s2 + s3 + 1
}

/-- `meshOrderAt` writes the mesh order `surfaceMeshBound H.encode` of the simple graph `H` at `hp`
(Lemma 10.9), in time `meshOrderCost H + 200` and memory `meshOrderSpace H + 2`.

* **Arguments:** `[hPtr, hp]`, with `H.encode` at `hPtr` and a free block at `hp`.
* **Postcondition:** `M` at `hp`, and the free block after the returned value `v`. -/
def meshOrderAtSpec (w : ℕ) : Spec (Graph × ℕ) where
  pre := fun (H, rem) args => ⨆ (hPtr : ℕ) (hp : ℕ),
    ⌜args = [hPtr, hp] ∧ H.IsSimple ∧ 22 < 2 ^ w ∧ hPtr + H.encode.length < 2 ^ w ∧
      hp + (meshOrderSpace H + 2) + rem < 2 ^ w⌝ *
    Assn.list hPtr H.encode * Assn.free hp (meshOrderSpace H + 2 + rem) *
    $ ((meshOrderCost H : ℤ) + 200)
  post := fun (H, rem) args v => ⨆ (hPtr : ℕ) (hp : ℕ),
    ⌜args = [hPtr, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + (meshOrderSpace H + 2)⌝ *
    Assn.list hPtr H.encode * (hp ↦ surfaceMeshBound H.encode) *
    Assn.block (hp + 1) (v - (hp + 1)) * Assn.free v rem

theorem meshOrderAt_meets {w : ℕ} {p : Program} {f order : ℕ}
    (hproc : p.procs[f]? = some (meshOrderAt order))
    (hOrder : Meets w p order (meshOrderSpec w)) :
    Meets w p f (meshOrderAtSpec w) := by
  sep_enter ⟨H, rem⟩ with hS hw hh hmem
  have hfree : Assn.free hp (meshOrderSpace H + 2 + rem) = (hp ↦ 0) *
      (Assn.free (hp + 1) (meshOrderSpace H) * (Assn.free (hp + 1 + meshOrderSpace H) 1 *
        Assn.free (hp + 1 + meshOrderSpace H + 1) rem)) := by
    rw [show meshOrderSpace H + 2 + rem = (meshOrderSpace H + (1 + rem)) + 1 by wr_omega,
      Assn.free_succ, Assn.free_add', Assn.free_add']
  sep_apply hfree
  sep_apply (Assn.free_le_block (hp + 1) (meshOrderSpace H))
  sep_apply (Assn.free_le_block (hp + 1 + meshOrderSpace H) 1)
  have hMb4 := four_le_surfaceMeshBound hS
  sep_step
  sep_step from H with hMv
  subst hMv
  have hlen2 : 2 ≤ H.encode.length := by rw [graph_encode_length]; wr_omega
  have hH0 : H.encode[0]'(by wr_omega) = H.n := rfl
  have hH1 : H.encode[1]'(by wr_omega) = H.m := rfl
  have hnn : H.n * (H.n - 1) = 2 * H.n.choose 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self H.n).two_dvd]
  have hcap : meshCap (H.n.choose 2) (surfaceMeshBound H.encode) =
      2 + 2 * (8 * H.n.choose 2 * surfaceMeshBound H.encode * surfaceMeshBound H.encode +
        2 * H.n.choose 2 * surfaceMeshBound H.encode) := rfl
  have hsp : meshOrderSpace H = 59 + 4 * (H.n + H.m) + 6 + H.n.choose 2 +
      (10 * (4 * (H.n + H.m + 2 * H.n.choose 2 + 1)) + H.n + H.m + 10) +
      (meshCap (H.n.choose 2) (surfaceMeshBound H.encode) +
        (2 * (H.n + H.m) + 4 * meshCap (H.n.choose 2) (surfaceMeshBound H.encode) + 7)) := by
    unfold meshOrderSpace smallPlanarTestSpace hasMinorSearchSpace embedSpace Graph.size; wr_omega
  have hm1 : 8 * H.n.choose 2 ≤ 8 * H.n.choose 2 * surfaceMeshBound H.encode :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  have hm2 : 8 * H.n.choose 2 * surfaceMeshBound H.encode ≤
      8 * H.n.choose 2 * surfaceMeshBound H.encode * surfaceMeshBound H.encode :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  have hm3 : 2 * H.n.choose 2 ≤ 2 * H.n.choose 2 * surfaceMeshBound H.encode :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  sep_step
  have hn' := hn.trans hH0
  subst hn'
  sep_step
  have hm' := hm.trans hH1
  subst hm'
  sep_step
  have hL' : L = H.n.choose 2 := hL.trans (Nat.choose_two_right _).symm
  subst hL'
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  have hv : hp + 1 + s1 + s2 + s3 + 1 = hp + (meshOrderSpace H + 2) := by wr_omega
  sep_apply (show Assn.block (hp + 1) (meshOrderSpace H) *
      Assn.block (hp + 1 + meshOrderSpace H) 1 =
      Assn.block (hp + 1) (hp + 1 + s1 + s2 + s3 + 1 - (hp + 1)) by
    rw [← Assn.block_add]; congr 1; wr_omega)
  sep_apply (show Assn.free (hp + 1 + meshOrderSpace H + 1) rem =
      Assn.free (hp + 1 + s1 + s2 + s3 + 1) rem by congr 1; wr_omega)
  sep_step

/-! ## The bounds -/

/-- Four cells, each followed by a block, form one block. -/
theorem cells_le_block (a b c d v x y z u : ℕ) (hab : a + 1 ≤ b) (hbc : b + 1 ≤ c)
    (hcd : c + 1 ≤ d) (hdv : d + 1 ≤ v) :
    (a ↦ x) * Assn.block (a + 1) (b - (a + 1)) * (b ↦ y) * Assn.block (b + 1) (c - (b + 1)) *
      (c ↦ z) * Assn.block (c + 1) (d - (c + 1)) * (d ↦ u) * Assn.block (d + 1) (v - (d + 1)) ≤
      Assn.block a (v - a) := by
  have hpt : ∀ (a x v : ℕ), a + 1 ≤ v →
      (a ↦ x) * Assn.block (a + 1) (v - (a + 1)) ≤ Assn.block a (v - a) := by
    intro a x v hav
    have h := (show (a ↦ x) * Assn.block (a + 1) (v - (a + 1)) ≤
        Assn.block a (v - (a + 1) + 1) by
      rw [Assn.block_succ]; exact Assn.le_iSup_of x le_rfl)
    rwa [show v - (a + 1) + 1 = v - a by wr_omega] at h
  have hjoin : ∀ (a b v : ℕ), a ≤ b → b ≤ v →
      Assn.block a (b - a) * Assn.block b (v - b) = Assn.block a (v - a) := by
    intro a b v hab hbv
    have h := (Assn.block_add a (b - a) (v - b)).symm
    rwa [show a + (b - a) = b by wr_omega, show b - a + (v - b) = v - a by wr_omega] at h
  calc _ = ((a ↦ x) * Assn.block (a + 1) (b - (a + 1))) *
        ((b ↦ y) * Assn.block (b + 1) (c - (b + 1))) *
        ((c ↦ z) * Assn.block (c + 1) (d - (c + 1))) *
        ((d ↦ u) * Assn.block (d + 1) (v - (d + 1))) := by simp only [mul_assoc]
    _ ≤ Assn.block a (b - a) * Assn.block b (c - b) * Assn.block c (d - c) *
        Assn.block d (v - d) := by
      gcongr
      · exact hpt a x b hab
      · exact hpt b y c hbc
      · exact hpt c z d hcd
      · exact hpt d u v hdv
    _ = Assn.block a (v - a) := by
      rw [hjoin a b c (by wr_omega) (by wr_omega), hjoin a c d (by wr_omega) (by wr_omega),
        hjoin a d v (by wr_omega) (by wr_omega)]

/-- The order `p` used by the sizes: `|V(H)|`, raised to `5`. -/
def boundP (code : List ℕ) : ℕ :=
  max (code.headD 0) 5

/-- The bound `σ` of Lemma 10.1 as the program computes it, with `p = boundP code`. -/
def boundSigma (m : ℕ → ℕ → ℕ) (D : ℕ → ℕ) (code : List ℕ) : ℕ :=
  surfaceSigma m (boundP code) (surfaceD D (boundP code)) (surfaceMeshBound code)

/-- The wall height `Q` of Lemma 10.1 as the program computes it, with `p = boundP code`. -/
def boundHeight (m : ℕ → ℕ → ℕ) (D : ℕ → ℕ) (code : List ℕ) : ℕ :=
  surfaceHeight wallStateHeight (boundP code) (boundSigma m D code)

/-- The time and memory of `surfBounds`: the costs of the entries of `D`, `M`, `σ` and the height
of Lemma 13.1 at `H`, plus a constant. It depends only on the words `code` of `H`. -/
def boundsCost (m : ℕ → ℕ → ℕ) (T_m : ℕ × ℕ → ℕ) (D T_D : ℕ → ℕ) (T_Q : ℕ × ℕ → ℕ)
    (code : List ℕ) : ℕ :=
  2 * T_D (boundP code) +
    2 * (meshOrderCostOf (code.headD 0) (code.getD 1 0) (surfaceMeshBound code) + 201 +
      meshOrderSpaceOf (code.headD 0) (code.getD 1 0) (surfaceMeshBound code)) +
    surfSigmaTime m T_m (boundP code) (surfaceD D (boundP code)) (surfaceMeshBound code) +
    surfSigmaSpace m T_m (boundP code) (surfaceD D (boundP code)) (surfaceMeshBound code) +
    2 * T_Q (boundP code, boundSigma m D code) + 300

/-- Word-RAM specification of the bounds of Lemma 10.1: for a simple graph `H`, write `σ H.encode`
at `h` and `Q H.encode` at `h + 1`, in time and memory `T H.encode N`. -/
def surfBoundsSpec (w : ℕ) (σ Q : List ℕ → ℕ) (T : List ℕ → ℕ → ℕ) :
    Spec (Graph × ℕ × ℕ) where
  pre := fun (H, N, r) args => ⨆ (a : ℕ) (h : ℕ),
    ⌜args = [a, H.encode.length, N, h] ∧ H.IsSimple ∧ a + H.encode.length < 2 ^ w ∧
      σ H.encode < 2 ^ w ∧ Q H.encode < 2 ^ w ∧ h + T H.encode N + r < 2 ^ w⌝ *
    Assn.list a H.encode * Assn.free h (T H.encode N + r) * $ (T H.encode N : ℤ)
  post := fun (H, N, r) args v => ⨆ (a : ℕ) (h : ℕ),
    ⌜args = [a, H.encode.length, N, h] ∧ h + 2 ≤ v ∧ v ≤ h + T H.encode N⌝ *
    Assn.list a H.encode * (h ↦ σ H.encode) * (h + 1 ↦ Q H.encode) *
    Assn.block (h + 2) (v - (h + 2)) * Assn.free v r

/-- Step 1 of the program of Lemma 10.1: from `p`, compute `D`, `M`, `σ` and
`Q = max (Q_C1(p, σ), 3σ + 5)`. Here `x + (y - x)` is `max x y`. -/
wram_def surfBounds (dP meshP sigmaP heightP : ℕ) (a, len, N, h) {
  p0 := mem[a]
  p := p0 + (5 - p0)
  h2 := h + 2
  v1 := dP(p, h2)
  d0 := mem[h2]
  d := d0 + (1 - d0)
  v2 := meshP(a, v1)
  M := mem[v1]
  v3 := sigmaP(p, d, M, v2)
  s := mem[v2]
  v4 := heightP(p, s, v3)
  qc := mem[v3]
  q0 := 3 * s + 5
  q := q0 + (qc - q0)
  mem[h] := s
  mem[h + 1] := q
  return v4
}

/-- `surfBounds` meets `surfBoundsSpec` with `σ = boundSigma m D`, `Q = boundHeight m D` and the
cost `boundsCost`, when its four callees meet their specs. -/
theorem surfBounds_meets {w : ℕ} {prog : Program} {f dP meshP sigmaP heightP : ℕ}
    {m : ℕ → ℕ → ℕ} {T_m : ℕ × ℕ → ℕ} {D T_D : ℕ → ℕ} {T_Q : ℕ × ℕ → ℕ}
    (hproc : prog.procs[f]? = some (surfBounds dP meshP sigmaP heightP))
    (hD : Meets w prog dP (bandConstSpec w D T_D))
    (hMesh : Meets w prog meshP (meshOrderAtSpec w))
    (hSig : Meets w prog sigmaP (surfSigmaSpec w m T_m))
    (hQ : Meets w prog heightP (wallHeightSpec w T_Q)) :
    Meets w prog f (surfBoundsSpec w (boundSigma m D) (boundHeight m D)
      (fun code _ => boundsCost m T_m D T_D T_Q code)) := by
  sep_enter ⟨H, N, r⟩ with hS ha hsig hQh hmem
  have hlen2 : 2 ≤ H.encode.length := by rw [graph_encode_length]; wr_omega
  have hH0 : H.encode[0]'(by wr_omega) = H.n := rfl
  have hP : boundP H.encode = H.n + (5 - H.n) := by
    show max H.n 5 = _; wr_omega
  have hcost : boundsCost m T_m D T_D T_Q H.encode = 2 * T_D (boundP H.encode) +
      2 * (meshOrderCost H + 201 + meshOrderSpace H) +
      surfSigmaTime m T_m (boundP H.encode) (surfaceD D (boundP H.encode))
        (surfaceMeshBound H.encode) +
      surfSigmaSpace m T_m (boundP H.encode) (surfaceD D (boundP H.encode))
        (surfaceMeshBound H.encode) +
      2 * T_Q (boundP H.encode, boundSigma m D H.encode) + 300 := rfl
  have hsigdef : boundSigma m D H.encode = surfaceSigma m (boundP H.encode)
      (surfaceD D (boundP H.encode)) (surfaceMeshBound H.encode) := rfl
  have hQdef : boundHeight m D H.encode =
      max (wallStateHeight (boundP H.encode) (boundSigma m D H.encode))
        (3 * boundSigma m D H.encode + 5) := rfl
  have hdd : surfaceD D (boundP H.encode) = D (boundP H.encode) + (1 - D (boundP H.encode)) := by
    show max _ 1 = _; wr_omega
  have hP5 : 5 ≤ boundP H.encode := by rw [hP]; wr_omega
  have hC10 : 10 ≤ (boundP H.encode).choose 2 := Nat.choose_le_choose 2 hP5
  have hσ10 := ten_le_surfaceSigma m (boundP H.encode) (surfaceD D (boundP H.encode))
    (surfaceMeshBound H.encode)
  have hσD := le_surfaceSigma_apices m (boundP H.encode) (surfaceD D (boundP H.encode))
    (surfaceMeshBound H.encode)
  have hDle : surfaceD D (boundP H.encode) ≤
      (boundP H.encode).choose 2 * surfaceD D (boundP H.encode) :=
    Nat.le_mul_of_pos_left _ (by wr_omega)
  have hQ1 := le_surfaceHeight wallStateHeight (boundP H.encode) (boundSigma m D H.encode)
  have hQ2 := le_surfaceHeight_wall wallStateHeight (boundP H.encode) (boundSigma m D H.encode)
  have hQeq : boundHeight m D H.encode =
      surfaceHeight wallStateHeight (boundP H.encode) (boundSigma m D H.encode) := rfl
  have hfree : Assn.free h (boundsCost m T_m D T_D T_Q H.encode + r) = (h ↦ 0) * ((h + 1 ↦ 0) *
      Assn.free (h + 2) (T_D (boundP H.encode) +
        (boundsCost m T_m D T_D T_Q H.encode + r - 2 - T_D (boundP H.encode)))) := by
    conv_lhs => rw [show boundsCost m T_m D T_D T_Q H.encode + r = (T_D (boundP H.encode) +
        (boundsCost m T_m D T_D T_Q H.encode + r - 2 - T_D (boundP H.encode))) + 1 + 1 by wr_omega]
    rw [Assn.free_succ, Assn.free_succ]
  sep_apply hfree
  sep_step
  have hp0' := hp0.trans hH0
  subst hp0'
  sep_step
  obtain rfl : p = boundP H.encode := hp.trans hP.symm
  sep_step
  rw [hsigdef] at hsig hcost hQ1 hQ2 hQeq
  rw [hQeq] at hQh
  have hDw : D (boundP H.encode) < 2 ^ w := by wr_omega
  sep_step from (boundP H.encode,
    boundsCost m T_m D T_D T_Q H.encode + r - 2 - T_D (boundP H.encode)) with hv1a hv1b
  sep_step
  subst hd0
  sep_step
  obtain rfl : d = surfaceD D (boundP H.encode) := hd.trans hdd.symm
  -- the mesh order
  have hrem1 : boundsCost m T_m D T_D T_Q H.encode + r - 2 - T_D (boundP H.encode) =
      meshOrderSpace H + 2 + (boundsCost m T_m D T_D T_Q H.encode + r - 2 -
        T_D (boundP H.encode) - (meshOrderSpace H + 2)) := by wr_omega
  sep_apply (show Assn.free v1 (boundsCost m T_m D T_D T_Q H.encode + r - 2 - T_D (boundP H.encode))
      = Assn.free v1 (meshOrderSpace H + 2 + (boundsCost m T_m D T_D T_Q H.encode + r - 2 -
        T_D (boundP H.encode) - (meshOrderSpace H + 2))) by rw [← hrem1])
  have hw22 : 22 < 2 ^ w := by wr_omega
  sep_step from (H, boundsCost m T_m D T_D T_Q H.encode + r - 2 -
        T_D (boundP H.encode) - (meshOrderSpace H + 2)) with hv2a hv2b
  sep_step
  subst hM
  -- the bound σ
  have hrem2 : boundsCost m T_m D T_D T_Q H.encode + r - 2 - T_D (boundP H.encode) -
      (meshOrderSpace H + 2) = surfSigmaSpace m T_m (boundP H.encode)
        (surfaceD D (boundP H.encode)) (surfaceMeshBound H.encode) +
      (boundsCost m T_m D T_D T_Q H.encode + r - 2 - T_D (boundP H.encode) -
        (meshOrderSpace H + 2) - surfSigmaSpace m T_m (boundP H.encode)
          (surfaceD D (boundP H.encode)) (surfaceMeshBound H.encode)) := by wr_omega
  rw [hrem2]
  sep_step from (boundP H.encode, surfaceD D (boundP H.encode), surfaceMeshBound H.encode,
    boundsCost m T_m D T_D T_Q H.encode + r - 2 - T_D (boundP H.encode) -
        (meshOrderSpace H + 2) - surfSigmaSpace m T_m (boundP H.encode)
          (surfaceD D (boundP H.encode)) (surfaceMeshBound H.encode)) with hv3a hv3b
  sep_step
  subst hs
  -- the height Q
  have hrem3 : boundsCost m T_m D T_D T_Q H.encode + r - 2 - T_D (boundP H.encode) -
        (meshOrderSpace H + 2) - surfSigmaSpace m T_m (boundP H.encode)
          (surfaceD D (boundP H.encode)) (surfaceMeshBound H.encode) =
      T_Q (boundP H.encode, surfaceSigma m (boundP H.encode) (surfaceD D (boundP H.encode))
        (surfaceMeshBound H.encode)) + (r + (boundsCost m T_m D T_D T_Q H.encode - 2 -
          T_D (boundP H.encode) - (meshOrderSpace H + 2) - surfSigmaSpace m T_m (boundP H.encode)
          (surfaceD D (boundP H.encode)) (surfaceMeshBound H.encode) - T_Q (boundP H.encode,
            surfaceSigma m (boundP H.encode) (surfaceD D (boundP H.encode))
              (surfaceMeshBound H.encode)))) := by wr_omega
  rw [hrem3]
  sep_step from (boundP H.encode, surfaceSigma m (boundP H.encode)
    (surfaceD D (boundP H.encode)) (surfaceMeshBound H.encode),
    r + (boundsCost m T_m D T_D T_Q H.encode - 2 -
          T_D (boundP H.encode) - (meshOrderSpace H + 2) - surfSigmaSpace m T_m (boundP H.encode)
          (surfaceD D (boundP H.encode)) (surfaceMeshBound H.encode) - T_Q (boundP H.encode,
            surfaceSigma m (boundP H.encode) (surfaceD D (boundP H.encode))
              (surfaceMeshBound H.encode)))) with hv4a hv4b
  sep_step
  subst hqc
  sep_step
  sep_step
  obtain rfl : q = boundHeight m D H.encode := by
    rw [hq, hq0, hQeq]; show _ = max _ _; wr_omega
  sep_step
  sep_step
  sep_apply (cells_le_block (h + 2) v1 v2 v3 v4 (D (boundP H.encode)) (surfaceMeshBound H.encode)
    (surfaceSigma m (boundP H.encode) (surfaceD D (boundP H.encode)) (surfaceMeshBound H.encode))
    (wallStateHeight (boundP H.encode)
      (surfaceSigma m (boundP H.encode) (surfaceD D (boundP H.encode)) (surfaceMeshBound H.encode)))
    hv1a (by wr_omega) (by wr_omega) (by wr_omega))
  rw [Assn.free_add']
  sep_step

/-- For `|V(H)| ≥ 5`, the program computes the `σ` of Lemma 10.1 (`lemma101Sigma`). -/
theorem boundSigma_eq {m : ℕ → ℕ → ℕ} {D : ℕ → ℕ} {code : List ℕ} (h : 5 ≤ code.headD 0) :
    boundSigma m D code = lemma101Sigma m D code := by
  unfold boundSigma lemma101Sigma boundP
  rw [max_eq_left h]

/-- For `|V(H)| ≥ 5`, the program computes the `Q` of Lemma 10.1 (`lemma101Height`). -/
theorem boundHeight_eq {m : ℕ → ℕ → ℕ} {D : ℕ → ℕ} {code : List ℕ} (h : 5 ≤ code.headD 0) :
    boundHeight m D code = lemma101Height m D code := by
  unfold boundHeight lemma101Height
  rw [boundSigma_eq h, boundP, max_eq_left h]

/-! ## The module -/

/-- The module of the bounds. It calls the entry `"mo:order"` of `meshOrderMod`, the entry
`"surf.sigma"` of `surfSizesMod`, and the entries of `D` and of the height of Lemma 13.1 under the
names `dName` and `hName`. -/
def surfBoundsMod (dName hName : String) : Module String :=
  ⟨[("sb:meshAt", fun i => meshOrderAt (i "mo:order")),
    ("sb:bounds", fun i => surfBounds (i dName) (i "sb:meshAt") (i "surf.sigma") (i hName))]⟩

theorem surfBoundsMod_noRand (dName hName : String) : (surfBoundsMod dName hName).NoRand := by
  unfold surfBoundsMod; wram_no_rand

/-- **The bounds of Lemma 10.1 on the machine.** In a program that places the module of the bounds,
the module of the sizes and the six modules of the mesh order, where `mName`, `dName` and `hName`
meet the specs of the entries of `m` (Lemma 10.8), `D` (Lemma 10.7) and the height of Lemma 13.1,
the entry `"sb:bounds"` writes `σ` and `Q` in time and memory `boundsCost`. -/
theorem surfBoundsMod_meets {w : ℕ} {P : Program} {idx : String → ℕ}
    {dName hName mName : String} {m : ℕ → ℕ → ℕ} {T_m : ℕ × ℕ → ℕ} {D T_D : ℕ → ℕ}
    {T_Q : ℕ × ℕ → ℕ}
    (hm_ge : ∀ p B, 5 ≤ p → 2 ≤ B → max 128 (max p (2 * ((2 * B - 1) ^ 2 + B))) ≤ m p B)
    (hpl : (surfBoundsMod dName hName).Placed P idx)
    (hsz : (surfSizesMod mName).Placed P idx)
    (hmo : ∀ M ∈ meshOrderMods, M.Placed P idx)
    (hm : Meets w P (idx mName) (mEntrySpec w m T_m))
    (hD : Meets w P (idx dName) (bandConstSpec w D T_D))
    (hQ : Meets w P (idx hName) (wallHeightSpec w T_Q)) :
    Meets w P (idx "sb:bounds") (surfBoundsSpec w (boundSigma m D) (boundHeight m D)
      (fun code _ => boundsCost m T_m D T_D T_Q code)) := by
  have hOrder := meshOrderMod_meets (w := w) (hmo _ (by first | mem_step | simp [meshOrderMods]))
    (hmo _ (by first | mem_step | simp [meshOrderMods])) (hmo _ (by first | mem_step | simp [meshOrderMods]))
    (hmo _ (by first | mem_step | simp [meshOrderMods])) (hmo _ (by first | mem_step | simp [meshOrderMods]))
    (hmo _ (by first | mem_step | simp [meshOrderMods]))
  have hAt := meshOrderAt_meets (hpl.get (n := "sb:meshAt")
    (b := fun i => meshOrderAt (i "mo:order")) (by first | mem_step | simp [surfBoundsMod])) hOrder
  have hSig := (surfSizesMod_meets hm_ge hsz hm).2.2
  exact surfBounds_meets (hpl.get (n := "sb:bounds")
    (b := fun i => surfBounds (i dName) (i "sb:meshAt") (i "surf.sigma") (i hName))
    (by first | mem_step | simp [surfBoundsMod])) hD hAt hSig hQ

end MinorDecomp

module

public import MinorDecomp.Surface.StageFill
public import MinorDecomp.Surface.LetterAlgo
public import MinorDecomp.Surface.SizesAlgo
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The stages of Lemma 10.1 as programs

The program of Lemma 10.1 (`lem:r5g-local`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), runs the stages of its pseudocode one after another. A stage with `k ≥ 1` steps left computes
the size `n` of the next stage, `r = D n`, `B = B_p(r)`, `t = m(p, B)^{3B-2}` and the restriction
cycle `c = 2t + 8r + 8`. It tests the handle and then the crosscap at cycle `c`. At a hit it runs
Lemma 10.7 and the next stage, and when both letters miss it fills the current disk with Lemma 10.2.
The proof follows the stages of `Surface/Lemma101.lean`. A stage with no step left cannot occur,
since `H` would then embed in the surface (`Stage.not_embeds`).

* `stage_vals`: the values of a stage fit in the stage.
* `stageBud`: the time and memory of a stage, by recursion on the steps left.
* `surfGo`: a hit followed by the next stage (`goSpec`).
* `surfCross`: the test of the crosscap, then a hit or the fill (`crossSpec`).
* `surfTry`: the test of the handle, then a hit or `surfCross` (`trySpec`).
* `surfStage`: a stage (`surfStageSpec`).
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-- An empty answer of the test of a letter is a miss. -/
theorem IsLetterAnswer.miss {idx : LetterIdx} {out : List ℕ} (h : IsLetterAnswer idx out)
    (h0 : out.length = 0) (h2 : 2 ≤ idx.c) (hc : idx.c < idx.s) :
    ¬ ∃ L, IsRayLinkage idx.S idx.P idx.pairs L
      (idx.T.ringOuter idx.hR idx.arcChoice idx.hN ⟨idx.c - 2, by wr_omega⟩) := by
  obtain ⟨_, _, ⟨-, hno⟩ | ⟨L, rfl, -⟩⟩ := h
  · exact hno
  · simp [Transaction.encode] at h0

/-- A nonempty answer of the test of a letter is a linkage that agrees with the radial paths outside
cycle `c`. -/
theorem IsLetterAnswer.hit {idx : LetterIdx} {out : List ℕ} (h : IsLetterAnswer idx out)
    (h0 : ¬ out.length = 0) (hc : idx.c < idx.s) :
    ∃ L, out = (Transaction.mk L).encode ∧ IsRayLinkage idx.S idx.P idx.pairs L
      (idx.T.ringOuter idx.hR idx.arcChoice idx.hN ⟨idx.c, hc⟩) := by
  obtain ⟨_, _, ⟨rfl, -⟩ | hL⟩ := h
  · exact absurd rfl h0
  · exact hL

/-! ## The values of a stage -/

/-- The size `n = s_{j+1}` of the next stage, for a stage with `k + 1` steps left. -/
def stN (m : ℕ → ℕ → ℕ) (D : ℕ → ℕ) (p M k : ℕ) : ℕ :=
  surfaceSizeFrom m p (surfaceD D p) M k

/-- The width `r = D n` of the letters. -/
def stR (m : ℕ → ℕ → ℕ) (D : ℕ → ℕ) (p M k : ℕ) : ℕ :=
  surfaceD D p * stN m D p M k

/-- The budget `B = B_p(r)` of Lemma 10.5. -/
def stB (m : ℕ → ℕ → ℕ) (D : ℕ → ℕ) (p M k : ℕ) : ℕ :=
  crossingBudget p (stR m D p M k)

/-- The order `t = m(p, B)^{3B-2}` of the fill. -/
def stT (m : ℕ → ℕ → ℕ) (D : ℕ → ℕ) (p M k : ℕ) : ℕ :=
  (m p (stB m D p M k)) ^ (3 * stB m D p M k - 2)

/-- The restriction cycle `c = 2t + 8r + 8` (Lemma 10.1). -/
def stC (m : ℕ → ℕ → ℕ) (D : ℕ → ℕ) (p M k : ℕ) : ℕ :=
  2 * stT m D p M k + 8 * stR m D p M k + 8

/-- The values of a stage with `k + 1` steps left and size `s` fit in the stage (Lemma 10.1). -/
theorem stage_vals {m : ℕ → ℕ → ℕ} {D : ℕ → ℕ}
    (hm_ge : ∀ p B, 5 ≤ p → 2 ≤ B → max 128 (max p (2 * ((2 * B - 1) ^ 2 + B))) ≤ m p B)
    {p M k s : ℕ} (hp : 5 ≤ p) (hs : s = surfaceSizeFrom m p (surfaceD D p) M (k + 1)) :
    max M 10 ≤ stN m D p M k ∧ 4 ≤ stR m D p M k ∧ 2 ≤ stB m D p M k ∧
      8 * stR m D p M k ≤ stB m D p M k ∧ 3 * stB m D p M k ≤ stT m D p M k ∧
      128 ≤ m p (stB m D p M k) ∧ m p (stB m D p M k) ≤ stT m D p M k ∧
      2 * stT m D p M k + 4 * p ^ 2 + 1 < s ∧ 2 * stT m D p M k + stN m D p M k ≤ s ∧
      stC m D p M k + stR m D p M k + 2 ≤ s := by
  have hD1 : 1 ≤ surfaceD D p := le_max_right _ _
  obtain ⟨n, hn⟩ : ∃ n, stN m D p M k = n := ⟨_, rfl⟩
  have hnE : surfaceSizeFrom m p (surfaceD D p) M k = n := hn
  have hrE : stR m D p M k = surfaceD D p * n := by rw [← hn]; rfl
  have hBE : stB m D p M k = crossingBudget p (surfaceD D p * n) := by rw [← hrE]; rfl
  have hTE : stT m D p M k = (m p (crossingBudget p (surfaceD D p * n))) ^
      (3 * crossingBudget p (surfaceD D p * n) - 2) := by rw [stT, hBE]
  have hCE : stC m D p M k = 2 * stT m D p M k + 8 * stR m D p M k + 8 := rfl
  have hn10 := max_le_surfaceSizeFrom m p (surfaceD D p) M k
  rw [hnE] at hn10
  have hsE : s = surfaceStep m p (surfaceD D p) n := by rw [hs, surfaceSizeFrom_succ, hnE]
  obtain ⟨hB2, h3B, hT2, hmpow⟩ := surfStep_bounds hm_ge (D := surfaceD D p) (n := n) hp
  have hcrop := surfaceCrop_add_le m p (surfaceD D p) n
  have hfill := fill_add_le_surfaceStep m p (surfaceD D p) n
  have hrings := fill_add_rings_lt_surfaceStep m p (surfaceD D p) n
  have h8B := eight_mul_le_crossingBudget p (surfaceD D p * n)
  have hm := le_trans (le_max_left _ _) (hm_ge p _ hp hB2)
  have hfo : fillOrderBound m p (crossingBudget p (surfaceD D p * n)) =
      2 * (m p (crossingBudget p (surfaceD D p * n))) ^
        (3 * crossingBudget p (surfaceD D p * n) - 2) := rfl
  unfold surfaceCrop at hcrop
  rw [hfo] at hcrop hfill hrings
  rw [← hsE] at hcrop hfill hrings hT2
  have hr4 : 4 ≤ surfaceD D p * n :=
    le_trans (by wr_omega) (Nat.le_mul_of_pos_left n (by wr_omega))
  rw [hCE, hTE, hrE, hBE, hn]
  wr_omega

/-- The number of rows that the letter `ℓ` of width `r` writes for `cropTest`. -/
def rowsLen (ℓ : SurfaceLetter) (r : ℕ) : ℕ :=
  (encodeConcreteRows ([surfaceWordPairs [ℓ] r].map (matchingConcreteRow (4 * r)))).length

/-- A bound on the budget of `cropTest` for both letters of width `r`, at sizes up to `2N`. -/
noncomputable def cropEnv (T_RM : ℕ × ℕ → ℕ → ℕ) (r N : ℕ) : ℕ :=
  (Finset.range (2 * N + 1)).sup fun sz =>
    cropTestBudget T_RM (4 * r) 1 (rowsLen .handle r) sz +
      cropTestBudget T_RM (4 * r) 1 (rowsLen .crosscap r) sz

/-- A bound on the time and memory of the test of a letter of width `r` on a stage whose words
have length at most `N`. -/
noncomputable def letB (T_RM : ℕ × ℕ → ℕ → ℕ) (r N : ℕ) : ℕ :=
  120 * N + 300 * r + 500 + cropEnv T_RM r N

/-! ## The letter test on a stage -/

namespace Stage

variable {G : Graph} {σ : ℕ} {WD : WorkDisk σ} {t0 : Fin σ} {M : ℕ}
  {keep : List (List ℕ × List ℕ × List ℕ)} {j s a : ℕ}

/-- The input of the test of the letter `ℓ` of width `r` at cycle `c` of the current disk. -/
noncomputable def letIdx (St : Stage G WD t0 M keep j s a) (c : ℕ) (ℓ : SurfaceLetter)
    (r rem : ℕ) : LetterIdx :=
  ⟨St.S, St.Rc, St.T, St.hRc, St.arcChoice, s, St.C, St.hN, s, St.P, c, ℓ, r, rem⟩

/-- The input of the test of a letter at a cycle `c` with `2 ≤ c < s` and width `r` with
`4r ≤ s` meets the hypotheses of the test. -/
theorem letIdx_pre (St : Stage G WD t0 M keep j s a) {c r : ℕ} (ℓ : SurfaceLetter) (rem : ℕ)
    (h2 : 2 ≤ c) (hc : c < s) (hr : 4 * r ≤ s) : LetterPre (St.letIdx c ℓ r rem) :=
  ⟨St.hS, St.hCyl, h2, hc, hr, St.hs, St.hP⟩

/-- The edges of the first `k` radial paths are at most the words of the cylinder. -/
theorem letterRayEdges_length_le (St : Stage G WD t0 M keep j s a) {k : ℕ} (hk : k ≤ s) :
    (letterRayEdges St.P k).length ≤ St.cylWords.length := by
  have h := encodeCylinder_rayEdges St.T St.hRc St.arcChoice St.hN St.P hk
  have h1 := congrArg List.length h
  simp only [List.length_take, List.length_drop] at h1
  show _ ≤ (encodeCylinder St.T St.hRc St.arcChoice St.hN St.P).length
  wr_omega

/-- The time and memory of the test of a letter is at most `letB`. -/
theorem letIdx_cost_le (St : Stage G WD t0 M keep j s a) {c r : ℕ} (ℓ : SurfaceLetter)
    (rem : ℕ) {T_RM : ℕ × ℕ → ℕ → ℕ} {N : ℕ} (hr : 4 * r ≤ s)
    (hN : St.cylWords.length + St.emb.vList.length + St.emb.eList.length ≤ N) :
    (St.letIdx c ℓ r rem).cost T_RM ≤ letB T_RM r N := by
  have hvl := SocietyEmbed.vList_length St.emb
  have hel := SocietyEmbed.eList_length St.emb
  have hray := St.letterRayEdges_length_le (k := 4 * r) hr
  have hX : (letterX St.P (4 * r)).length = 4 * r := by
    simp only [letterX, List.length_take, List.length_ofFn]; wr_omega
  have henc : (St.letIdx c ℓ r rem).enc = St.cylWords := rfl
  have hcrop : (St.letIdx c ℓ r rem).cropBudget T_RM ≤ cropEnv T_RM r N := by
    unfold LetterIdx.cropBudget cropEnv
    have hsz : St.S.graph.size + (letterRayEdges St.P (4 * r)).length < 2 * N + 1 := by
      unfold Graph.size; wr_omega
    refine le_trans ?_ (Finset.le_sup (f := fun sz =>
      cropTestBudget T_RM (4 * r) 1 (rowsLen .handle r) sz +
        cropTestBudget T_RM (4 * r) 1 (rowsLen .crosscap r) sz) (Finset.mem_range.mpr hsz))
    show cropTestBudget T_RM (letterX St.P (4 * r)).length [surfaceWordPairs [ℓ] r].length
      (encodeConcreteRows ([surfaceWordPairs [ℓ] r].map
        (matchingConcreteRow (letterX St.P (4 * r)).length))).length
      (St.S.graph.size + (letterRayEdges St.P (4 * r)).length) ≤ _
    rw [hX]
    cases ℓ
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left _ _
  unfold LetterIdx.cost letB
  rw [henc]
  show 90 * St.cylWords.length + 30 * St.S.graph.n + 300 * r + 500 + _ ≤ _
  wr_omega

end Stage

/-! ## The functions and the budget of a stage -/

/-- The functions that the program of Lemma 10.1 uses: `m` of Lemma 10.8 with the time `T_m` of its
program, the constant `D` of Lemma 10.7 with the cost `c107` of its program, the time `T_RM` of the
rooted minor test, the time `FB` of Lemma 10.2, and the constant `cPaste` of the paste. -/
structure SurfFns where
  m : ℕ → ℕ → ℕ
  D : ℕ → ℕ
  T_m : ℕ × ℕ → ℕ
  T_RM : ℕ × ℕ → ℕ → ℕ
  FB : ℕ × ℕ → ℕ → ℕ
  c107 : ℕ × ℕ → ℕ
  cPaste : ℕ

/-- The time and memory of the values of a stage with `k + 1` steps left: the size `n` of the next
stage, `B`, `m(p, B)` and `t = m(p, B)^{3B-2}`. -/
def stageFix (F : SurfFns) (p M k : ℕ) : ℕ :=
  surfSizeTime F.m F.T_m p (surfaceD F.D p) M k + surfSizeSpace F.m F.T_m p (surfaceD F.D p) M k +
    30 * surfExp p (surfaceD F.D p) (stN F.m F.D p M k) + 2 * F.T_m (p, stB F.m F.D p M k) +
    30 * (3 * stB F.m F.D p M k - 2) + 400

/-- The bound on the words and the linkage at a hit of a stage with `k + 1` steps left whose words
have length at most `N`. -/
noncomputable def stHitN (F : SurfFns) (p M k N : ℕ) : ℕ :=
  N + letB F.T_RM (stR F.m F.D p M k) N

/-- The bound on the words of the next stage after a hit. -/
noncomputable def stNextN (F : SurfFns) (p M k N : ℕ) : ℕ :=
  hitBud F.c107 F.cPaste p (stN F.m F.D p M k) (stHitN F p M k N)

/-- The time and memory of a stage with `k` steps left whose words have length at most `N`. -/
noncomputable def stageBud (F : SurfFns) (p M : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 20
  | k + 1, N => stageFix F p M k + 2 * letB F.T_RM (stR F.m F.D p M k) N +
      fillBud (monoSize2 F.FB (p, stB F.m F.D p M k) N) F.cPaste N +
      hitBud F.c107 F.cPaste p (stN F.m F.D p M k) (stHitN F p M k N) +
      stageBud F p M k (stNextN F p M k N) + 500

/-- The time and memory of a hit followed by the stage with `k` steps left, when the words and
the linkage have length at most `Nh`. -/
noncomputable def goBud (F : SurfFns) (p M k Nh : ℕ) : ℕ :=
  hitBud F.c107 F.cPaste p (stN F.m F.D p M k) Nh +
    stageBud F p M k (hitBud F.c107 F.cPaste p (stN F.m F.D p M k) Nh) + 200

/-- The time and memory of the test of the crosscap of a stage with `k + 1` steps left whose words
have length at most `N`, followed by the fill or by a hit and the next stage. -/
noncomputable def crossBud (F : SurfFns) (p M k N : ℕ) : ℕ :=
  letB F.T_RM (stR F.m F.D p M k) N +
    fillBud (monoSize2 F.FB (p, stB F.m F.D p M k) N) F.cPaste N +
    goBud F p M k (stHitN F p M k N) + 100

/-- The time and memory of the test of the handle of a stage with `k + 1` steps left whose words
have length at most `N`, followed by a hit or by the test of the crosscap. -/
noncomputable def tryBud (F : SurfFns) (p M k N : ℕ) : ℕ :=
  letB F.T_RM (stR F.m F.D p M k) N + crossBud F p M k N + 100

/-- A stage with `k + 1` steps left computes its values and then tests the letters. -/
theorem stageBud_succ (F : SurfFns) (p M k N : ℕ) :
    stageBud F p M (k + 1) N = stageFix F p M k + tryBud F p M k N + 100 := by
  simp only [stageBud, tryBud, crossBud, goBud, stNextN]
  wr_omega

/-! ## The specs of a stage and of a hit followed by the next stage -/

/-- Logical index of `surfStageSpec`: a stage `St` with `k` steps left, its deletions `Al`, the
graph `H`, a bound `N` on the length of the words of the stage, and the free memory `rem`. -/
structure StageIdx where
  G : Graph
  σ : ℕ
  WD : WorkDisk σ
  t0 : Fin σ
  M : ℕ
  keep : List (List ℕ × List ℕ × List ℕ)
  j : ℕ
  s : ℕ
  a : ℕ
  St : Stage G WD t0 M keep j s a
  Al : List ℕ
  H : Graph
  k : ℕ
  N : ℕ
  rem : ℕ

/-- The hypotheses of a stage with `k` steps left. -/
def StageHyps (F : SurfFns) {G : Graph} {σ : ℕ} (WD : WorkDisk σ) (t0 : Fin σ) (M : ℕ)
    (j s : ℕ) (H : Graph) (k : ℕ) : Prop :=
  H.IsSimple ∧ ¬ H.EmbedsIn 2 True ∧ ¬ H.HasMinor G ∧
    (∀ K : Graph, K.HasMinor WD.S.graph → K.HasMinor G) ∧
    M = surfaceMeshBound H.encode ∧ t0.1 + M < σ ∧
    surfaceSigma F.m H.n (surfaceD F.D H.n) M ≤ σ ∧ j + k = H.n.choose 2 ∧
    s = surfaceSizeFrom F.m H.n (surfaceD F.D H.n) M k

/-- Spec of a stage with `k` steps left (Lemma 10.1). -/
noncomputable def surfStageSpec (w : ℕ) (F : SurfFns) : Spec StageIdx where
  pre := fun x args => ⨆ (aP : ℕ) (rP : ℕ) (vP : ℕ) (eP : ℕ) (cyP : ℕ) (hp : ℕ),
    ⌜args = [x.k, x.H.n, surfaceD F.D x.H.n, x.M, aP, x.Al.length, rP, x.St.R.words.length,
        x.St.i₀.1, vP, x.St.emb.vList.length, eP, x.St.emb.eList.length, cyP,
        x.St.cylWords.length, hp] ∧
      x.St.IsListed ∧ x.Al.Nodup ∧ x.Al.toFinset = x.St.A ∧
      StageHyps F x.WD x.t0 x.M x.j x.s (G := x.G) x.H x.k ∧
      (stageWords x.Al x.St.R.words x.St.emb.vList x.St.emb.eList x.St.cylWords).length ≤ x.N ∧
      x.s < 2 ^ w ∧ aP + x.Al.length < 2 ^ w ∧ rP + x.St.R.words.length < 2 ^ w ∧
      vP + x.St.emb.vList.length < 2 ^ w ∧ eP + x.St.emb.eList.length < 2 ^ w ∧
      cyP + x.St.cylWords.length < 2 ^ w ∧
      hp + stageBud F x.H.n x.M x.k x.N + x.rem < 2 ^ w⌝ *
    Assn.list aP x.Al * Assn.list rP x.St.R.words * Assn.list vP x.St.emb.vList *
    Assn.list eP x.St.emb.eList * Assn.list cyP x.St.cylWords *
    Assn.free hp (stageBud F x.H.n x.M x.k x.N + x.rem) *
    $ (stageBud F x.H.n x.M x.k x.N : ℤ)
  post := fun x args v => ⨆ (aP : ℕ) (rP : ℕ) (vP : ℕ) (eP : ℕ) (cyP : ℕ) (hp : ℕ)
      (y : ℕ) (Al' : List ℕ) (R : SurfaceRendition),
    ⌜args = [x.k, x.H.n, surfaceD F.D x.H.n, x.M, aP, x.Al.length, rP, x.St.R.words.length,
        x.St.i₀.1, vP, x.St.emb.vList.length, eP, x.St.emb.eList.length, cyP,
        x.St.cylWords.length, hp] ∧
      Al'.Nodup ∧ SurfaceOutWith x.G x.H x.σ (x.a + x.k * surfaceD F.D x.H.n +
        surfaceSizeFrom F.m x.H.n (surfaceD F.D x.H.n) x.M (x.H.n.choose 2)) x.keep
        Al'.toFinset R ∧
      hp + 2 ≤ y ∧ y + (surfaceOutWords Al' R).length ≤ v ∧
      v ≤ hp + stageBud F x.H.n x.M x.k x.N⌝ *
    Assn.list aP x.Al * Assn.list rP x.St.R.words * Assn.list vP x.St.emb.vList *
    Assn.list eP x.St.emb.eList * Assn.list cyP x.St.cylWords *
    (hp ↦ y) * (hp + 1 ↦ (surfaceOutWords Al' R).length) *
    Assn.list y (surfaceOutWords Al' R) * Assn.free v x.rem

/-- Logical index of `goSpec`: a stage `St` at a hit, with the gap radial paths from `T₀`, the
restriction cycle `c`, the letter `ℓ` and its linkage `L`, the graph `H`, the number `k` of steps
left after the hit, a bound `N` on the length of the words of the stage and of the linkage, and the
free memory `rem`. -/
structure GoIdx where
  G : Graph
  σ : ℕ
  WD : WorkDisk σ
  t0 : Fin σ
  M : ℕ
  keep : List (List ℕ × List ℕ × List ℕ)
  j : ℕ
  s : ℕ
  a : ℕ
  St : Stage G WD t0 M keep j s a
  Al : List ℕ
  H : Graph
  k : ℕ
  T₀ : ℕ
  c : ℕ
  ℓ : SurfaceLetter
  L : List Path
  N : ℕ
  rem : ℕ

/-- Spec of a hit followed by the next stage (Lemma 10.1, step 4). -/
noncomputable def goSpec (w : ℕ) (F : SurfFns) : Spec GoIdx where
  pre := fun x args => ⨆ (aP : ℕ) (rP : ℕ) (vP : ℕ) (eP : ℕ) (cyP : ℕ) (lk : ℕ) (hp : ℕ),
    ⌜args = [x.k, x.H.n, surfaceD F.D x.H.n, x.M, stN F.m F.D x.H.n x.M x.k, x.c, x.ℓ.code,
        stR F.m F.D x.H.n x.M x.k, x.T₀, aP, x.Al.length, rP, x.St.R.words.length,
        x.St.i₀.1, vP, x.St.emb.vList.length, eP, x.St.emb.eList.length, cyP,
        x.St.cylWords.length, lk, (Transaction.mk x.L).encode.length, hp] ∧
      x.St.IsListed ∧ x.Al.Nodup ∧ x.Al.toFinset = x.St.A ∧
      StageHyps F x.WD x.t0 x.M (x.j + 1) (stN F.m F.D x.H.n x.M x.k) (G := x.G) x.H x.k ∧
      4 * stR F.m F.D x.H.n x.M x.k ≤ x.T₀ ∧ x.T₀ + stN F.m F.D x.H.n x.M x.k ≤ x.s ∧
      x.c + stR F.m F.D x.H.n x.M x.k + 2 ≤ x.s ∧
      (∃ hc : x.c < x.s, IsRayLinkage x.St.S x.St.P
        (surfaceWordPairs [x.ℓ] (stR F.m F.D x.H.n x.M x.k)) x.L
        (x.St.T.ringOuter x.St.hRc x.St.arcChoice x.St.hN ⟨x.c, hc⟩)) ∧
      (stageWords x.Al x.St.R.words x.St.emb.vList x.St.emb.eList x.St.cylWords).length ≤ x.N ∧
      (Transaction.mk x.L).encode.length ≤ x.N ∧
      x.s < 2 ^ w ∧ aP + x.Al.length < 2 ^ w ∧ rP + x.St.R.words.length < 2 ^ w ∧
      vP + x.St.emb.vList.length < 2 ^ w ∧ eP + x.St.emb.eList.length < 2 ^ w ∧
      cyP + x.St.cylWords.length < 2 ^ w ∧ lk + (Transaction.mk x.L).encode.length < 2 ^ w ∧
      hp + goBud F x.H.n x.M x.k x.N + x.rem < 2 ^ w⌝ *
    Assn.list aP x.Al * Assn.list rP x.St.R.words * Assn.list vP x.St.emb.vList *
    Assn.list eP x.St.emb.eList * Assn.list cyP x.St.cylWords *
    Assn.list lk (Transaction.mk x.L).encode *
    Assn.free hp (goBud F x.H.n x.M x.k x.N + x.rem) * $ (goBud F x.H.n x.M x.k x.N : ℤ)
  post := fun x args v => ⨆ (aP : ℕ) (rP : ℕ) (vP : ℕ) (eP : ℕ) (cyP : ℕ) (lk : ℕ) (hp : ℕ)
      (y : ℕ) (Al' : List ℕ) (R : SurfaceRendition),
    ⌜args = [x.k, x.H.n, surfaceD F.D x.H.n, x.M, stN F.m F.D x.H.n x.M x.k, x.c, x.ℓ.code,
        stR F.m F.D x.H.n x.M x.k, x.T₀, aP, x.Al.length, rP, x.St.R.words.length,
        x.St.i₀.1, vP, x.St.emb.vList.length, eP, x.St.emb.eList.length, cyP,
        x.St.cylWords.length, lk, (Transaction.mk x.L).encode.length, hp] ∧
      Al'.Nodup ∧ SurfaceOutWith x.G x.H x.σ (x.a + (x.k + 1) * surfaceD F.D x.H.n +
        surfaceSizeFrom F.m x.H.n (surfaceD F.D x.H.n) x.M (x.H.n.choose 2)) x.keep
        Al'.toFinset R ∧
      hp + 2 ≤ y ∧ y + (surfaceOutWords Al' R).length ≤ v ∧
      v ≤ hp + goBud F x.H.n x.M x.k x.N⌝ *
    Assn.list aP x.Al * Assn.list rP x.St.R.words * Assn.list vP x.St.emb.vList *
    Assn.list eP x.St.emb.eList * Assn.list cyP x.St.cylWords *
    Assn.list lk (Transaction.mk x.L).encode *
    (hp ↦ y) * (hp + 1 ↦ (surfaceOutWords Al' R).length) *
    Assn.list y (surfaceOutWords Al' R) * Assn.free v x.rem

/-- Spec of the test of the handle of a stage with `k + 1` steps left, followed by a hit and the
next stage, or by the test of the crosscap (Lemma 10.1, steps 2–4). The values
`n, r, B, t, c` of the stage are given. The header of the answer goes to `hd, hd + 1`, and the free
memory starts at `hq`. -/
noncomputable def trySpec (w : ℕ) (F : SurfFns) : Spec StageIdx where
  pre := fun x args => ⨆ (aP : ℕ) (rP : ℕ) (vP : ℕ) (eP : ℕ) (cyP : ℕ) (hd : ℕ) (hq : ℕ),
    ⌜args = [x.k, x.H.n, surfaceD F.D x.H.n, x.M, stN F.m F.D x.H.n x.M x.k,
        stR F.m F.D x.H.n x.M x.k, stB F.m F.D x.H.n x.M x.k, stT F.m F.D x.H.n x.M x.k,
        stC F.m F.D x.H.n x.M x.k, aP, x.Al.length, rP, x.St.R.words.length, x.St.i₀.1, vP,
        x.St.emb.vList.length, eP, x.St.emb.eList.length, cyP, x.St.cylWords.length, hd, hq] ∧
      x.St.IsListed ∧ x.Al.Nodup ∧ x.Al.toFinset = x.St.A ∧
      StageHyps F x.WD x.t0 x.M x.j x.s (G := x.G) x.H (x.k + 1) ∧
      (stageWords x.Al x.St.R.words x.St.emb.vList x.St.emb.eList x.St.cylWords).length ≤ x.N ∧
      x.s < 2 ^ w ∧ aP + x.Al.length < 2 ^ w ∧ rP + x.St.R.words.length < 2 ^ w ∧
      vP + x.St.emb.vList.length < 2 ^ w ∧ eP + x.St.emb.eList.length < 2 ^ w ∧
      cyP + x.St.cylWords.length < 2 ^ w ∧ hd + 2 ≤ hq ∧
      hq + tryBud F x.H.n x.M x.k x.N + x.rem < 2 ^ w⌝ *
    Assn.list aP x.Al * Assn.list rP x.St.R.words * Assn.list vP x.St.emb.vList *
    Assn.list eP x.St.emb.eList * Assn.list cyP x.St.cylWords * (hd ↦ 0) * (hd + 1 ↦ 0) *
    Assn.free hq (tryBud F x.H.n x.M x.k x.N + x.rem) * $ (tryBud F x.H.n x.M x.k x.N : ℤ)
  post := fun x args v => ⨆ (aP : ℕ) (rP : ℕ) (vP : ℕ) (eP : ℕ) (cyP : ℕ) (hd : ℕ) (hq : ℕ)
      (y : ℕ) (Al' : List ℕ) (R : SurfaceRendition),
    ⌜args = [x.k, x.H.n, surfaceD F.D x.H.n, x.M, stN F.m F.D x.H.n x.M x.k,
        stR F.m F.D x.H.n x.M x.k, stB F.m F.D x.H.n x.M x.k, stT F.m F.D x.H.n x.M x.k,
        stC F.m F.D x.H.n x.M x.k, aP, x.Al.length, rP, x.St.R.words.length, x.St.i₀.1, vP,
        x.St.emb.vList.length, eP, x.St.emb.eList.length, cyP, x.St.cylWords.length, hd, hq] ∧
      Al'.Nodup ∧ SurfaceOutWith x.G x.H x.σ (x.a + (x.k + 1) * surfaceD F.D x.H.n +
        surfaceSizeFrom F.m x.H.n (surfaceD F.D x.H.n) x.M (x.H.n.choose 2)) x.keep
        Al'.toFinset R ∧
      hq ≤ y ∧ y + (surfaceOutWords Al' R).length ≤ v ∧
      v ≤ hq + tryBud F x.H.n x.M x.k x.N⌝ *
    Assn.list aP x.Al * Assn.list rP x.St.R.words * Assn.list vP x.St.emb.vList *
    Assn.list eP x.St.emb.eList * Assn.list cyP x.St.cylWords *
    (hd ↦ y) * (hd + 1 ↦ (surfaceOutWords Al' R).length) *
    Assn.list y (surfaceOutWords Al' R) * Assn.free v x.rem

/-- Spec of the test of the crosscap of a stage with `k + 1` steps left after the handle missed,
followed by a hit and the next stage, or by the fill (Lemma 10.1, steps 2–4). The
arguments are those of `trySpec`. -/
noncomputable def crossSpec (w : ℕ) (F : SurfFns) : Spec StageIdx where
  pre := fun x args => ⨆ (aP : ℕ) (rP : ℕ) (vP : ℕ) (eP : ℕ) (cyP : ℕ) (hd : ℕ) (hq : ℕ),
    ⌜args = [x.k, x.H.n, surfaceD F.D x.H.n, x.M, stN F.m F.D x.H.n x.M x.k,
        stR F.m F.D x.H.n x.M x.k, stB F.m F.D x.H.n x.M x.k, stT F.m F.D x.H.n x.M x.k,
        stC F.m F.D x.H.n x.M x.k, aP, x.Al.length, rP, x.St.R.words.length, x.St.i₀.1, vP,
        x.St.emb.vList.length, eP, x.St.emb.eList.length, cyP, x.St.cylWords.length, hd, hq] ∧
      x.St.IsListed ∧ x.Al.Nodup ∧ x.Al.toFinset = x.St.A ∧
      StageHyps F x.WD x.t0 x.M x.j x.s (G := x.G) x.H (x.k + 1) ∧
      (∀ hc : stC F.m F.D x.H.n x.M x.k - 2 < x.s, ¬ ∃ L, IsRayLinkage x.St.S x.St.P
        (surfaceWordPairs [SurfaceLetter.handle] (stR F.m F.D x.H.n x.M x.k)) L
        (x.St.T.ringOuter x.St.hRc x.St.arcChoice x.St.hN
          ⟨stC F.m F.D x.H.n x.M x.k - 2, hc⟩)) ∧
      (stageWords x.Al x.St.R.words x.St.emb.vList x.St.emb.eList x.St.cylWords).length ≤ x.N ∧
      x.s < 2 ^ w ∧ aP + x.Al.length < 2 ^ w ∧ rP + x.St.R.words.length < 2 ^ w ∧
      vP + x.St.emb.vList.length < 2 ^ w ∧ eP + x.St.emb.eList.length < 2 ^ w ∧
      cyP + x.St.cylWords.length < 2 ^ w ∧ hd + 2 ≤ hq ∧
      hq + crossBud F x.H.n x.M x.k x.N + x.rem < 2 ^ w⌝ *
    Assn.list aP x.Al * Assn.list rP x.St.R.words * Assn.list vP x.St.emb.vList *
    Assn.list eP x.St.emb.eList * Assn.list cyP x.St.cylWords * (hd ↦ 0) * (hd + 1 ↦ 0) *
    Assn.free hq (crossBud F x.H.n x.M x.k x.N + x.rem) * $ (crossBud F x.H.n x.M x.k x.N : ℤ)
  post := fun x args v => ⨆ (aP : ℕ) (rP : ℕ) (vP : ℕ) (eP : ℕ) (cyP : ℕ) (hd : ℕ) (hq : ℕ)
      (y : ℕ) (Al' : List ℕ) (R : SurfaceRendition),
    ⌜args = [x.k, x.H.n, surfaceD F.D x.H.n, x.M, stN F.m F.D x.H.n x.M x.k,
        stR F.m F.D x.H.n x.M x.k, stB F.m F.D x.H.n x.M x.k, stT F.m F.D x.H.n x.M x.k,
        stC F.m F.D x.H.n x.M x.k, aP, x.Al.length, rP, x.St.R.words.length, x.St.i₀.1, vP,
        x.St.emb.vList.length, eP, x.St.emb.eList.length, cyP, x.St.cylWords.length, hd, hq] ∧
      Al'.Nodup ∧ SurfaceOutWith x.G x.H x.σ (x.a + (x.k + 1) * surfaceD F.D x.H.n +
        surfaceSizeFrom F.m x.H.n (surfaceD F.D x.H.n) x.M (x.H.n.choose 2)) x.keep
        Al'.toFinset R ∧
      hq ≤ y ∧ y + (surfaceOutWords Al' R).length ≤ v ∧
      v ≤ hq + crossBud F x.H.n x.M x.k x.N⌝ *
    Assn.list aP x.Al * Assn.list rP x.St.R.words * Assn.list vP x.St.emb.vList *
    Assn.list eP x.St.emb.eList * Assn.list cyP x.St.cylWords *
    (hd ↦ y) * (hd + 1 ↦ (surfaceOutWords Al' R).length) *
    Assn.list y (surfaceOutWords Al' R) * Assn.free v x.rem

/-! ## A hit followed by the next stage -/

/-- A hit (`surfHit`) followed by the next stage (`stageP`), whose answer is copied to `hp`. -/
wram_def surfGo (hitP stageP : ℕ)
    (k, p, dv, M, n, c, code, r, T0, aP, aL, rP, rL, i0, vP, vL, eP, eL, cyP, cL, lk, lkL, hp) {
  vh := hitP(p, n, c, code, r, T0, aP, aL, rP, rL, i0, vP, vL, eP, eL, cyP, cL, lk, lkL, hp + 2)
  yq := mem[hp + 2]
  a1 := mem[hp + 3]
  r1 := mem[hp + 4]
  i1 := mem[hp + 5]
  v1 := mem[hp + 6]
  e1 := mem[hp + 7]
  c1 := mem[hp + 8]
  vs := stageP(k, p, dv, M, yq, a1, yq + a1, r1, i1, yq + a1 + r1, v1, yq + a1 + r1 + v1, e1,
    yq + a1 + r1 + v1 + e1, c1, vh)
  o := mem[vh]
  ol := mem[vh + 1]
  mem[hp] := o
  mem[hp + 1] := ol
  return vs
}

private theorem free_cut (h n r h' : ℕ) (e : h + n = h') :
    Assn.free h (n + r) = Assn.free h n * Assn.free h' r := by
  subst e; exact Assn.free_add' h n r

private theorem free_one (a : ℕ) : Assn.free a 1 = (a ↦ 0) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]

private theorem free_rem (a R r : ℕ) (h : r ≤ R) :
    Assn.free a R = Assn.free a r * Assn.free (a + r) (R - r) := by
  rw [← Assn.free_add']; congr 1; wr_omega

local instance {a n : ℕ} : Affine (Assn.block a n) := ⟨Assn.noDebt_block a n⟩

set_option maxHeartbeats 2000000 in
/-- `surfGo` meets `goSpec`. -/
theorem surfGo_meets {w : ℕ} {prog : Program} {f hitP stageP : ℕ} {F : SurfFns} {Nm : ℕ}
    (hproc : prog.procs[f]? = some (surfGo hitP stageP))
    (hhit : Meets w prog hitP (hitSpec w F.D F.c107 F.cPaste))
    (hstage : Meets w prog stageP ((surfStageSpec w F).below (fun x _ => x.k) Nm)) :
    Meets w prog f ((goSpec w F).below (fun x _ => x.k) Nm) := by
  sep_enter ⟨G, σ, WD, t0, M, keep, j, s, a, St, Al, H, k, T₀, c, ℓ, L, Nh, rem⟩ with
    hlt hLst hAnd hAeq hhyp hT₀ hT₀n hcs hLex hsz hlk hsw haP hrP hvP heP hcyP hlkw hhp
  obtain ⟨hHs, hnp, hHG, hWG, hM, ht0, hσ, hjk, hsn⟩ := hhyp
  have hp5 := five_le_n_of_not_planar hHs hnp
  have hKp := not_completeGraph_hasMinor hHs hHG
  have hn10 := max_le_surfaceSizeFrom F.m H.n (surfaceD F.D H.n) M k
  obtain ⟨n, hn⟩ : ∃ n, stN F.m F.D H.n M k = n := ⟨_, rfl⟩
  have hnk : surfaceSizeFrom F.m H.n (surfaceD F.D H.n) M k = n := hn
  have hrn : stR F.m F.D H.n M k = surfaceD F.D H.n * n := by rw [← hn]; rfl
  rw [hnk] at hn10
  rw [hrn] at hT₀ hcs hLex
  rw [hn] at hT₀n
  simp only [hrn, hn]
  obtain ⟨HB, hHB⟩ : ∃ b, hitBud F.c107 F.cPaste H.n n Nh = b := ⟨_, rfl⟩
  obtain ⟨SB, hSB⟩ : ∃ b, stageBud F H.n M k HB = b := ⟨_, rfl⟩
  have hgo : goBud F H.n M k Nh = HB + SB + 200 := by
    rw [goBud, hn, hHB, hSB]
  rw [hgo] at hhp ⊢
  have hfree : Assn.free hp (HB + SB + 200 + rem) = (hp ↦ 0) * ((hp + 1 ↦ 0) *
      Assn.free (hp + 2) (hitBud F.c107 F.cPaste H.n n Nh + (SB + rem + 198))) := by
    rw [hHB, show HB + SB + 200 + rem = 1 + (1 + (HB + (SB + rem + 198))) by wr_omega,
      free_cut hp 1 _ (hp + 1) rfl, free_cut (hp + 1) 1 _ (hp + 2) (by wr_omega), free_one, free_one]
  sep_apply hfree
  have hfit : hp + 2 + hitBud F.c107 F.cPaste H.n n Nh + (SB + rem + 198) < 2 ^ w := by
    rw [hHB]; wr_omega
  have hn10' : 10 ≤ n := by wr_omega
  have hMn : M ≤ n := by wr_omega
  sep_step from (⟨G, σ, WD, t0, M, keep, j, s, a, St, Al, H.n, n, T₀, c, ℓ, L, Nh,
    SB + rem + 198⟩ : HitIdx)
  -- the header of the next stage
  sep_step
  sep_step
  sep_step
  try subst hr1
  sep_step
  try subst hi1
  sep_step
  try subst hv1
  sep_step
  try subst he1
  sep_step
  try subst hc1
  subst hvh
  sep_apply (show Assn.list y (stageWords Al' St'.R.words St'.emb.vList St'.emb.eList
      St'.cylWords) = Assn.list y Al' * (Assn.list (y + Al'.length) St'.R.words *
      (Assn.list (y + Al'.length + St'.R.words.length) St'.emb.vList *
      (Assn.list (y + Al'.length + St'.R.words.length + St'.emb.vList.length) St'.emb.eList *
      Assn.list (y + Al'.length + St'.R.words.length + St'.emb.vList.length +
        St'.emb.eList.length) St'.cylWords))) by
    simp only [stageWords, Assn.list_append, Nat.add_assoc])
  -- the next stage
  have hswl : (stageWords Al' St'.R.words St'.emb.vList St'.emb.eList St'.cylWords).length =
      Al'.length + St'.R.words.length + St'.emb.vList.length + St'.emb.eList.length +
        St'.cylWords.length := by simp [stageWords]; wr_omega
  sep_apply (show Assn.free (y + (stageWords Al' St'.R.words St'.emb.vList St'.emb.eList
      St'.cylWords).length) (SB + rem + 198) = Assn.free (y + (stageWords Al' St'.R.words
      St'.emb.vList St'.emb.eList St'.cylWords).length) (stageBud F H.n M k HB + (rem + 198)) by
    rw [hSB, Nat.add_assoc])
  have hhyp' : StageHyps F WD t0 M (j + 1) n (G := G) H k :=
    ⟨hHs, hnp, hHG, hWG, hM, ht0, hσ, hjk, hnk.symm⟩
  have hNs : (stageWords Al' St'.R.words St'.emb.vList St'.emb.eList St'.cylWords).length ≤
      HB := by wr_omega
  have hnw : n < 2 ^ w := by wr_omega
  have hfitS : y + (stageWords Al' St'.R.words St'.emb.vList St'.emb.eList
      St'.cylWords).length + stageBud F H.n M k HB + (rem + 198) < 2 ^ w := by rw [hSB]; wr_omega
  sep_step from (⟨G, σ, WD, t0, M, keep, j + 1, n, a + surfaceD F.D H.n, St', Al', H, k, HB,
    rem + 198⟩ : StageIdx)
  have hout : SurfaceOutWith G H σ (a + (k + 1) * surfaceD F.D H.n +
      surfaceSizeFrom F.m H.n (surfaceD F.D H.n) M (H.n.choose 2)) keep Al'_1.toFinset R := by
    rw [show a + (k + 1) * surfaceD F.D H.n +
        surfaceSizeFrom F.m H.n (surfaceD F.D H.n) M (H.n.choose 2) =
        a + surfaceD F.D H.n + k * surfaceD F.D H.n +
        surfaceSizeFrom F.m H.n (surfaceD F.D H.n) M (H.n.choose 2) by ring]
    exact h_6
  have hy2 : hp + 2 ≤ y_1 := by wr_omega
  have hvb : vs ≤ hp + goBud F H.n M k Nh := by rw [hgo]; wr_omega
  clear * - h_4 hout hy2 h_8 hvb hHB hSB hgo hn hrn
  sep_apply (free_rem vs (rem + 198) rem (by wr_omega))
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step



/-! ## The test of the crosscap -/

/-- The test of the crosscap after the handle missed (Lemma 10.1, steps 2–4): at a hit, `surfGo`,
and at a miss, the fill. The header of the answer is copied to `hd`. -/
wram_def surfCross (letP goP fillP : ℕ)
    (k, p, dv, M, n, r, B, t, c, aP, aL, rP, rL, i0, vP, vL, eP, eL, cyP, cL, hd, hq) {
  v4 := letP(cyP, c, 1, r, hq)
  l1 := mem[hq + 1]
  if l1 == 0 {
    v := fillP(p, B, t, aP, aL, rP, rL, i0, vP, vL, eP, eL, cyP, cL, v4)
    yo := mem[v4]
    yl := mem[v4 + 1]
    mem[hd] := yo
    mem[hd + 1] := yl
    return v
  } else {
    o1 := mem[hq]
    v := goP(k, p, dv, M, n, c, 1, r, 2 * t, aP, aL, rP, rL, i0, vP, vL, eP, eL, cyP, cL, o1, l1,
      v4)
    yo := mem[v4]
    yl := mem[v4 + 1]
    mem[hd] := yo
    mem[hd + 1] := yl
    return v
  }
}

set_option maxHeartbeats 2000000 in
/-- `surfCross` meets `crossSpec`. -/
theorem surfCross_meets {w : ℕ} {prog : Program} {f letP goP fillP : ℕ} {F : SurfFns} {Nm : ℕ}
    (hm_ge : ∀ p B, 5 ≤ p → 2 ≤ B → max 128 (max p (2 * ((2 * B - 1) ^ 2 + B))) ≤ F.m p B)
    (hm_div : ∀ p B, 5 ≤ p → 2 ≤ B → 32 ∣ F.m p B)
    (hproc : prog.procs[f]? = some (surfCross letP goP fillP))
    (hlet : Meets w prog letP (letterTestSpec w F.T_RM))
    (hgo : Meets w prog goP ((goSpec w F).below (fun x _ => x.k) Nm))
    (hfill : Meets w prog fillP (fillSpec w F.m F.FB F.cPaste)) :
    Meets w prog f ((crossSpec w F).below (fun x _ => x.k) Nm) := by
  sep_enter ⟨G, σ, WD, t0, M, keep, j, s, a, St, Al, H, k, N, rem⟩ with
    hlt hLst hAnd hAeq hhyp hmissH hsz hsw haP hrP hvP heP hcyP hdq hhp
  obtain ⟨hHs, hnp, hHG, hWG, hM, ht0, hσ, hjk, hsk⟩ := hhyp
  have hp5 := five_le_n_of_not_planar hHs hnp
  obtain ⟨hn10, hr4, hB2, h8B, h3B, hm128, hmt, hrings, hTn, hcr⟩ :=
    stage_vals (D := F.D) hm_ge hp5 hsk
  have hcE : stC F.m F.D H.n M k = 2 * stT F.m F.D H.n M k + 8 * stR F.m F.D H.n M k + 8 := rfl
  have hcs : stC F.m F.D H.n M k < s := by wr_omega
  have h2c : 2 ≤ stC F.m F.D H.n M k := by wr_omega
  have h4r : 4 * stR F.m F.D H.n M k ≤ s := by wr_omega
  have hvl := SocietyEmbed.vList_length St.emb
  have hel := SocietyEmbed.eList_length St.emb
  have hswl : (stageWords Al St.R.words St.emb.vList St.emb.eList St.cylWords).length =
      Al.length + St.R.words.length + St.emb.vList.length + St.emb.eList.length +
        St.cylWords.length := by simp [stageWords]; wr_omega
  obtain ⟨LB, hLB⟩ : ∃ x, letB F.T_RM (stR F.m F.D H.n M k) N = x := ⟨_, rfl⟩
  have hLB120 : 120 * N + 500 ≤ LB := by rw [← hLB, letB]; wr_omega
  obtain ⟨FL, hFL⟩ : ∃ x, fillBud (monoSize2 F.FB (H.n, stB F.m F.D H.n M k) N) F.cPaste N = x :=
    ⟨_, rfl⟩
  obtain ⟨GB, hGB⟩ : ∃ x, goBud F H.n M k (N + LB) = x := ⟨_, rfl⟩
  have hcrossE : crossBud F H.n M k N = LB + FL + GB + 100 := by
    rw [crossBud, stHitN, hLB, hFL, hGB]
  rw [hcrossE] at hhp ⊢
  have h6nm : 6 * (St.S.graph.n + St.S.graph.m) + 3 < 2 ^ w := by wr_omega
  -- the test of the crosscap
  obtain ⟨K1, hK1⟩ : ∃ K, (St.letIdx (stC F.m F.D H.n M k) .crosscap
      (stR F.m F.D H.n M k) 0).cost F.T_RM = K := ⟨_, rfl⟩
  have hK1eq : ∀ x, (St.letIdx (stC F.m F.D H.n M k) .crosscap
      (stR F.m F.D H.n M k) x).cost F.T_RM = K1 := fun x => hK1
  have hK1le : K1 ≤ LB := by
    rw [← hK1, ← hLB]
    exact St.letIdx_cost_le .crosscap 0 h4r (by wr_omega)
  obtain ⟨R2, hR2⟩ : ∃ R2, R2 = LB + FL + GB + 100 + rem - K1 := ⟨_, rfl⟩
  sep_apply (show Assn.free hq (LB + FL + GB + 100 + rem) = Assn.free hq
      ((St.letIdx (stC F.m F.D H.n M k) .crosscap (stR F.m F.D H.n M k) R2).cost F.T_RM +
        (St.letIdx (stC F.m F.D H.n M k) .crosscap (stR F.m F.D H.n M k) R2).rem) by
    rw [hK1eq]; show _ = Assn.free hq (K1 + R2)
    rw [show LB + FL + GB + 100 + rem = K1 + R2 by wr_omega])
  have hpre1 := St.letIdx_pre .crosscap R2 h2c hcs h4r
  have hlw1 : hq + (St.letIdx (stC F.m F.D H.n M k) .crosscap
      (stR F.m F.D H.n M k) R2).cost F.T_RM +
      (St.letIdx (stC F.m F.D H.n M k) .crosscap (stR F.m F.D H.n M k) R2).rem < 2 ^ w := by
    rw [hK1eq]; show hq + K1 + R2 < 2 ^ w; wr_omega
  have hcyw : cyP + (St.letIdx (stC F.m F.D H.n M k) .crosscap
      (stR F.m F.D H.n M k) R2).enc.length < 2 ^ w := hcyP
  have hcode1 : (1 : ℕ) = SurfaceLetter.crosscap.code := rfl
  have hK1i : (((St.letIdx (stC F.m F.D H.n M k) .crosscap
      (stR F.m F.D H.n M k) R2).cost F.T_RM : ℕ) : ℤ) = K1 := by rw [hK1eq]
  have hK1' := hK1eq R2
  have h6nm1 : 6 * ((St.letIdx (stC F.m F.D H.n M k) .crosscap
      (stR F.m F.D H.n M k) R2).S.graph.n +
      (St.letIdx (stC F.m F.D H.n M k) .crosscap
      (stR F.m F.D H.n M k) R2).S.graph.m) + 3 < 2 ^ w := h6nm
  sep_step from (St.letIdx (stC F.m F.D H.n M k) .crosscap (stR F.m F.D H.n M k) R2)
  clear hpre1 hlw1 hcyw hK1i hK1eq hK1
  have hans1 := ‹IsLetterAnswer (St.letIdx (stC F.m F.D H.n M k) .crosscap
    (stR F.m F.D H.n M k) R2) _›
  sep_step
  sep_step
  · -- both letters miss: the fill
    have hmiss1 := IsLetterAnswer.miss hans1 (by assumption) h2c hcs
    obtain ⟨tt, htt⟩ : ∃ t, F.m H.n (stB F.m F.D H.n M k) ^ (3 * stB F.m F.D H.n M k - 2) = t :=
      ⟨_, rfl⟩
    have htE : stT F.m F.D H.n M k = tt := htt
    have ht0' : 0 < F.m H.n (stB F.m F.D H.n M k) ^ (3 * stB F.m F.D H.n M k - 2) := by
      rw [htt]; wr_omega
    have heven' : 2 ∣ F.m H.n (stB F.m F.D H.n M k) ^ (3 * stB F.m F.D H.n M k - 2) :=
      dvd_pow (dvd_trans (by norm_num) (hm_div _ _ hp5 hB2)) (by wr_omega)
    have hts' : F.m H.n (stB F.m F.D H.n M k) ^ (3 * stB F.m F.D H.n M k - 2) ≤ s := by
      rw [htt]; wr_omega
    have hnoF : ∃ (ht0 : 0 < F.m H.n (stB F.m F.D H.n M k) ^ (3 * stB F.m F.D H.n M k - 2))
        (heven : 2 ∣ F.m H.n (stB F.m F.D H.n M k) ^ (3 * stB F.m F.D H.n M k - 2))
        (hts : F.m H.n (stB F.m F.D H.n M k) ^ (3 * stB F.m F.D H.n M k - 2) ≤ s),
        ¬ HasDisjointCrossingPairs St.S (St.fillCyl ht0 heven hts).allRadials
          ((St.fillCyl ht0 heven hts).outerAt
            ⟨F.m H.n (stB F.m F.D H.n M k) ^ (3 * stB F.m F.D H.n M k - 2) - 1, by wr_omega⟩)
          (stB F.m F.D H.n M k) := by
      refine ⟨ht0', heven', hts', ?_⟩
      refine St.fillCyl_no_cross_of_miss ht0' heven' hts' hp5 hr4 le_rfl
        (St.kpFree (not_completeGraph_hasMinor hHs hHG)) (by rw [htt]; wr_omega)
        (by rw [htt]; wr_omega) hcs (by rw [htt]; wr_omega) ?_
      intro ℓ
      cases ℓ
      · exact hmissH _
      · exact hmiss1
    obtain ⟨R3, hR3⟩ : ∃ R3, R3 = R2 - FL - rem := ⟨_, rfl⟩
    sep_apply (show Assn.free v4 (St.letIdx (stC F.m F.D H.n M k) .crosscap
        (stR F.m F.D H.n M k) R2).rem = Assn.free v4
        (fillBud (monoSize2 F.FB (H.n, stB F.m F.D H.n M k) N) F.cPaste N + rem) *
        Assn.free (v4 + (fillBud (monoSize2 F.FB (H.n, stB F.m F.D H.n M k) N) F.cPaste N + rem))
          R3 by
      rw [← Assn.free_add', hFL]; show Assn.free v4 R2 = _
      rw [show FL + rem + R3 = R2 by wr_omega])
    have hTt : fillOrderBound F.m H.n (stB F.m F.D H.n M k) = 2 * tt := by
      rw [fillOrderBound, htt]
    have hfob : fillOrderBound F.m H.n (stB F.m F.D H.n M k) < 2 ^ w := by rw [hTt]; wr_omega
    have hfw : v4 + fillBud (monoSize2 F.FB (H.n, stB F.m F.D H.n M k) N) F.cPaste N + rem <
        2 ^ w := by rw [hFL]; wr_omega
    have hKp := not_completeGraph_hasMinor hHs hHG
    clear hmissH hmiss1 hans1
    sep_step from (⟨G, σ, WD, t0, M, keep, j, s, a, St, Al, H.n, stB F.m F.D H.n M k, N, rem⟩ :
      FillIdx)
    have hsσ0 := le_surfaceSigma_fill F.m H.n (surfaceD F.D H.n) M j
    unfold surfaceSize at hsσ0
    rw [show H.n.choose 2 - j = k + 1 by wr_omega, ← hsk] at hsσ0
    have h2h := le_surfaceSigma_genus F.m H.n (surfaceD F.D H.n) M
    have hs0 : s ≤ surfaceSizeFrom F.m H.n (surfaceD F.D H.n) M (H.n.choose 2) := by
      rw [hsk]; exact surfaceSizeFrom_mono _ _ _ _ (by wr_omega)
    have hout := St.outWith_of_fill (T := fillOrderBound F.m H.n (stB F.m F.D H.n M k))
      (bound := a + (k + 1) * surfaceD F.D H.n +
        surfaceSizeFrom F.m H.n (surfaceD F.D H.n) M (H.n.choose 2))
      (A := Al'.toFinset) (R := R) hHs hnp hHG hWG hM ht0 (by wr_omega) (by wr_omega)
      (by rw [hTt]; wr_omega) (by rw [hTt]; wr_omega)
      ⟨by assumption, by assumption, by assumption, by assumption, by assumption,
        by assumption, by assumption, by assumption, by assumption⟩
    have hnd := ‹Al'.Nodup›
    have hyv : y + (surfaceOutWords Al' R).length ≤ v := by wr_omega
    have hvy : hq ≤ y := by wr_omega
    have hvb : v ≤ hq + (LB + FL + GB + 100) := by wr_omega
    have hvE : v = y + (surfaceOutWords Al' R).length := by assumption
    subst hvE
    clear * - hout hnd hyv hvy hvb hR2 hR3 hK1le hK1' hFL hLB hGB hcrossE
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
  · -- the crosscap hits: Lemma 10.7 and the next stage
    obtain ⟨L, hLo, hL⟩ := IsLetterAnswer.hit hans1 (by assumption) hcs
    subst hLo
    sep_step
    obtain ⟨R3, hR3⟩ : ∃ R3, R3 = R2 - GB := ⟨_, rfl⟩
    sep_apply (show Assn.free v4 (St.letIdx (stC F.m F.D H.n M k) .crosscap
        (stR F.m F.D H.n M k) R2).rem = Assn.free v4 (goBud F H.n M k (N + LB) + R3) by
      rw [hGB]; show Assn.free v4 R2 = _; rw [show R2 = GB + R3 by wr_omega])
    have hLx : ∃ hc : stC F.m F.D H.n M k < s, IsRayLinkage St.S St.P
        (surfaceWordPairs [SurfaceLetter.crosscap] (stR F.m F.D H.n M k)) L
        (St.T.ringOuter St.hRc St.arcChoice St.hN ⟨stC F.m F.D H.n M k, hc⟩) := ⟨hcs, hL⟩
    have hhypG : StageHyps F WD t0 M (j + 1) (stN F.m F.D H.n M k) (G := G) H k :=
      ⟨hHs, hnp, hHG, hWG, hM, ht0, hσ, by wr_omega, rfl⟩
    have h4T : 4 * stR F.m F.D H.n M k ≤ 2 * stT F.m F.D H.n M k := by wr_omega
    have hNg : (stageWords Al St.R.words St.emb.vList St.emb.eList St.cylWords).length ≤
        N + LB := by wr_omega
    have hLg : (Transaction.mk L).encode.length ≤ N + LB := by wr_omega
    have hgw : v4 + goBud F H.n M k (N + LB) + R3 < 2 ^ w := by rw [hGB]; wr_omega
    clear hmissH hans1 hL
    sep_step from (⟨G, σ, WD, t0, M, keep, j, s, a, St, Al, H, k, 2 * stT F.m F.D H.n M k,
      stC F.m F.D H.n M k, .crosscap, L, N + LB, R3⟩ : GoIdx)
    have hout := ‹SurfaceOutWith _ _ _ _ _ _ _›
    have hnd := ‹Al'.Nodup›
    have hyv := ‹y + (surfaceOutWords Al' R).length ≤ v›
    have hvy : hq ≤ y := by wr_omega
    have hvb : v ≤ hq + (LB + FL + GB + 100) := by wr_omega
    clear * - hout hnd hyv hvy hvb hR2 hR3 hK1le hK1' hGB hFL hLB hcrossE
    sep_apply (free_rem v R3 rem (by wr_omega))
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step

/-! ## The test of the handle -/

/-- The test of the handle (Lemma 10.1, step 2): at a hit, `surfGo`, and at a miss, `surfCross`.
The header of the answer is copied to `hd`. -/
wram_def surfTry (letP goP crossP : ℕ)
    (k, p, dv, M, n, r, B, t, c, aP, aL, rP, rL, i0, vP, vL, eP, eL, cyP, cL, hd, hq) {
  v3 := letP(cyP, c, 0, r, hq)
  l0 := mem[hq + 1]
  if l0 == 0 {
    v := crossP(k, p, dv, M, n, r, B, t, c, aP, aL, rP, rL, i0, vP, vL, eP, eL, cyP, cL, hd, v3)
    return v
  } else {
    o0 := mem[hq]
    v := goP(k, p, dv, M, n, c, 0, r, 2 * t, aP, aL, rP, rL, i0, vP, vL, eP, eL, cyP, cL, o0, l0,
      v3)
    yo := mem[v3]
    yl := mem[v3 + 1]
    mem[hd] := yo
    mem[hd + 1] := yl
    return v
  }
}

set_option maxHeartbeats 2000000 in
/-- `surfTry` meets `trySpec`. -/
theorem surfTry_meets {w : ℕ} {prog : Program} {f letP goP crossP : ℕ} {F : SurfFns} {Nm : ℕ}
    (hm_ge : ∀ p B, 5 ≤ p → 2 ≤ B → max 128 (max p (2 * ((2 * B - 1) ^ 2 + B))) ≤ F.m p B)
    (hproc : prog.procs[f]? = some (surfTry letP goP crossP))
    (hlet : Meets w prog letP (letterTestSpec w F.T_RM))
    (hgo : Meets w prog goP ((goSpec w F).below (fun x _ => x.k) Nm))
    (hcross : Meets w prog crossP ((crossSpec w F).below (fun x _ => x.k) Nm)) :
    Meets w prog f ((trySpec w F).below (fun x _ => x.k) Nm) := by
  sep_enter ⟨G, σ, WD, t0, M, keep, j, s, a, St, Al, H, k, N, rem⟩ with
    hlt hLst hAnd hAeq hhyp hsz hsw haP hrP hvP heP hcyP hdq hhp
  have hhyp0 := hhyp
  obtain ⟨hHs, hnp, hHG, hWG, hM, ht0, hσ, hjk, hsk⟩ := hhyp
  have hp5 := five_le_n_of_not_planar hHs hnp
  obtain ⟨hn10, hr4, hB2, h8B, h3B, hm128, hmt, hrings, hTn, hcr⟩ :=
    stage_vals (D := F.D) hm_ge hp5 hsk
  have hcE : stC F.m F.D H.n M k = 2 * stT F.m F.D H.n M k + 8 * stR F.m F.D H.n M k + 8 := rfl
  have hcs : stC F.m F.D H.n M k < s := by wr_omega
  have h2c : 2 ≤ stC F.m F.D H.n M k := by wr_omega
  have h4r : 4 * stR F.m F.D H.n M k ≤ s := by wr_omega
  have hvl := SocietyEmbed.vList_length St.emb
  have hel := SocietyEmbed.eList_length St.emb
  have hswl : (stageWords Al St.R.words St.emb.vList St.emb.eList St.cylWords).length =
      Al.length + St.R.words.length + St.emb.vList.length + St.emb.eList.length +
        St.cylWords.length := by simp [stageWords]; wr_omega
  obtain ⟨LB, hLB⟩ : ∃ x, letB F.T_RM (stR F.m F.D H.n M k) N = x := ⟨_, rfl⟩
  have hLB120 : 120 * N + 500 ≤ LB := by rw [← hLB, letB]; wr_omega
  obtain ⟨CB, hCB⟩ : ∃ x, crossBud F H.n M k N = x := ⟨_, rfl⟩
  obtain ⟨GB, hGB⟩ : ∃ x, goBud F H.n M k (N + LB) = x := ⟨_, rfl⟩
  have hGC : GB + 100 ≤ CB := by rw [← hGB, ← hCB, crossBud, stHitN, hLB]; wr_omega
  have htry : tryBud F H.n M k N = LB + CB + 100 := by rw [tryBud, hLB, hCB]
  rw [htry] at hhp ⊢
  have h6nm : 6 * (St.S.graph.n + St.S.graph.m) + 3 < 2 ^ w := by wr_omega
  -- the test of the handle
  obtain ⟨K0, hK0⟩ : ∃ K, (St.letIdx (stC F.m F.D H.n M k) .handle
      (stR F.m F.D H.n M k) 0).cost F.T_RM = K := ⟨_, rfl⟩
  have hK0eq : ∀ x, (St.letIdx (stC F.m F.D H.n M k) .handle
      (stR F.m F.D H.n M k) x).cost F.T_RM = K0 := fun x => hK0
  have hK0le : K0 ≤ LB := by
    rw [← hK0, ← hLB]
    exact St.letIdx_cost_le .handle 0 h4r (by wr_omega)
  obtain ⟨R2, hR2⟩ : ∃ R2, R2 = LB + CB + 100 + rem - K0 := ⟨_, rfl⟩
  sep_apply (show Assn.free hq (LB + CB + 100 + rem) = Assn.free hq
      ((St.letIdx (stC F.m F.D H.n M k) .handle (stR F.m F.D H.n M k) R2).cost F.T_RM +
        (St.letIdx (stC F.m F.D H.n M k) .handle (stR F.m F.D H.n M k) R2).rem) by
    rw [hK0eq]; show _ = Assn.free hq (K0 + R2)
    rw [show LB + CB + 100 + rem = K0 + R2 by wr_omega])
  have hpre0 := St.letIdx_pre .handle R2 h2c hcs h4r
  have hlw0 : hq + (St.letIdx (stC F.m F.D H.n M k) .handle
      (stR F.m F.D H.n M k) R2).cost F.T_RM +
      (St.letIdx (stC F.m F.D H.n M k) .handle (stR F.m F.D H.n M k) R2).rem < 2 ^ w := by
    rw [hK0eq]; show hq + K0 + R2 < 2 ^ w; wr_omega
  have hcyw : cyP + (St.letIdx (stC F.m F.D H.n M k) .handle
      (stR F.m F.D H.n M k) R2).enc.length < 2 ^ w := hcyP
  have hcode0 : (0 : ℕ) = SurfaceLetter.handle.code := rfl
  have hK0i : (((St.letIdx (stC F.m F.D H.n M k) .handle
      (stR F.m F.D H.n M k) R2).cost F.T_RM : ℕ) : ℤ) = K0 := by rw [hK0eq]
  have hK0' := hK0eq R2
  have h6nm0 : 6 * ((St.letIdx (stC F.m F.D H.n M k) .handle
      (stR F.m F.D H.n M k) R2).S.graph.n +
      (St.letIdx (stC F.m F.D H.n M k) .handle
      (stR F.m F.D H.n M k) R2).S.graph.m) + 3 < 2 ^ w := h6nm
  sep_step from (St.letIdx (stC F.m F.D H.n M k) .handle (stR F.m F.D H.n M k) R2)
  clear hpre0 hlw0 hcyw hK0i hK0eq hK0
  have hans0 := ‹IsLetterAnswer (St.letIdx (stC F.m F.D H.n M k) .handle
    (stR F.m F.D H.n M k) R2) _›
  sep_step
  sep_step
  · -- the handle misses: the test of the crosscap
    have hmiss0 := IsLetterAnswer.miss hans0 (by assumption) h2c hcs
    have hmissH : ∀ hc : stC F.m F.D H.n M k - 2 < s, ¬ ∃ L, IsRayLinkage St.S St.P
        (surfaceWordPairs [SurfaceLetter.handle] (stR F.m F.D H.n M k)) L
        (St.T.ringOuter St.hRc St.arcChoice St.hN ⟨stC F.m F.D H.n M k - 2, hc⟩) :=
      fun _ => hmiss0
    obtain ⟨R3, hR3⟩ : ∃ R3, R3 = R2 - CB := ⟨_, rfl⟩
    sep_apply (show Assn.free v3 (St.letIdx (stC F.m F.D H.n M k) .handle
        (stR F.m F.D H.n M k) R2).rem = Assn.free v3 (crossBud F H.n M k N + R3) by
      rw [hCB]; show Assn.free v3 R2 = _; rw [show R2 = CB + R3 by wr_omega])
    have hcw : v3 + crossBud F H.n M k N + R3 < 2 ^ w := by rw [hCB]; wr_omega
    have hdv : hd + 2 ≤ v3 := by wr_omega
    clear hmiss0 hans0
    sep_step from (⟨G, σ, WD, t0, M, keep, j, s, a, St, Al, H, k, N, R3⟩ : StageIdx)
    have hout := ‹SurfaceOutWith _ _ _ _ _ _ _›
    have hnd := ‹Al'.Nodup›
    have hyv := ‹y + (surfaceOutWords Al' R).length ≤ v›
    have hvy : hq ≤ y := by wr_omega
    have hvb : v ≤ hq + (LB + CB + 100) := by wr_omega
    clear * - hout hnd hyv hvy hvb hR2 hR3 hK0le hK0' hCB htry
    sep_apply (free_rem v R3 rem (by wr_omega))
    sep_step
  · -- the handle hits: Lemma 10.7 and the next stage
    obtain ⟨L, hLo, hL⟩ := IsLetterAnswer.hit hans0 (by assumption) hcs
    subst hLo
    sep_step
    obtain ⟨R3, hR3⟩ : ∃ R3, R3 = R2 - GB := ⟨_, rfl⟩
    sep_apply (show Assn.free v3 (St.letIdx (stC F.m F.D H.n M k) .handle
        (stR F.m F.D H.n M k) R2).rem = Assn.free v3 (goBud F H.n M k (N + LB) + R3) by
      rw [hGB]; show Assn.free v3 R2 = _; rw [show R2 = GB + R3 by wr_omega])
    have hLx : ∃ hc : stC F.m F.D H.n M k < s, IsRayLinkage St.S St.P
        (surfaceWordPairs [SurfaceLetter.handle] (stR F.m F.D H.n M k)) L
        (St.T.ringOuter St.hRc St.arcChoice St.hN ⟨stC F.m F.D H.n M k, hc⟩) := ⟨hcs, hL⟩
    have hhypG : StageHyps F WD t0 M (j + 1) (stN F.m F.D H.n M k) (G := G) H k :=
      ⟨hHs, hnp, hHG, hWG, hM, ht0, hσ, by wr_omega, rfl⟩
    have h4T : 4 * stR F.m F.D H.n M k ≤ 2 * stT F.m F.D H.n M k := by wr_omega
    have hNg : (stageWords Al St.R.words St.emb.vList St.emb.eList St.cylWords).length ≤
        N + LB := by wr_omega
    have hLg : (Transaction.mk L).encode.length ≤ N + LB := by wr_omega
    have hgw : v3 + goBud F H.n M k (N + LB) + R3 < 2 ^ w := by rw [hGB]; wr_omega
    clear hans0 hL hhyp0
    sep_step from (⟨G, σ, WD, t0, M, keep, j, s, a, St, Al, H, k, 2 * stT F.m F.D H.n M k,
      stC F.m F.D H.n M k, .handle, L, N + LB, R3⟩ : GoIdx)
    have hout := ‹SurfaceOutWith _ _ _ _ _ _ _›
    have hnd := ‹Al'.Nodup›
    have hyv := ‹y + (surfaceOutWords Al' R).length ≤ v›
    have hvy : hq ≤ y := by wr_omega
    have hvb : v ≤ hq + (LB + CB + 100) := by wr_omega
    clear * - hout hnd hyv hvy hvb hR2 hR3 hK0le hK0' hGB hGC htry
    sep_apply (free_rem v R3 rem (by wr_omega))
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step

/-! ## A stage -/

/-- A stage with `k` steps left (Lemma 10.1, steps 1–4): for `k ≥ 1`, the size
`n` of the next stage, `r = D n`, `B = B_p(r)`, `t = m(p, B)^{3B-2}` and the restriction cycle
`c = 2t + 8r + 8`, and then the test of the letters (`surfTry`). -/
wram_def surfStage (sizeP powP mP tryP : ℕ)
    (k, p, dv, M, aP, aL, rP, rL, i0, vP, vL, eP, eL, cyP, cL, hp) {
  if k == 0 {
    return hp
  } else {
    k1 := k - 1
    v1 := sizeP(p, dv, M, k1, hp + 2)
    n := mem[hp + 2]
    r := dv * n
    a4 := 4 * r
    pp := 2 * (p * p)
    e := 36 * (a4 + (pp - a4))
    B := powP(37, e)
    v2 := mP(p, B, v1)
    mv := mem[v1]
    t := powP(mv, 3 * B - 2)
    c := 2 * t + 8 * r + 8
    v := tryP(k1, p, dv, M, n, r, B, t, c, aP, aL, rP, rL, i0, vP, vL, eP, eL, cyP, cL, hp, v2)
    return v
  }
}

set_option maxHeartbeats 2000000 in
/-- `surfStage` meets `surfStageSpec`. -/
theorem surfStage_meets {w : ℕ} {prog : Program}
    {f sizeP powP mP tryP letP goP crossP fillP hitP : ℕ} {F : SurfFns}
    (hm_ge : ∀ p B, 5 ≤ p → 2 ≤ B → max 128 (max p (2 * ((2 * B - 1) ^ 2 + B))) ≤ F.m p B)
    (hm_div : ∀ p B, 5 ≤ p → 2 ≤ B → 32 ∣ F.m p B)
    (hproc : prog.procs[f]? = some (surfStage sizeP powP mP tryP))
    (htryproc : prog.procs[tryP]? = some (surfTry letP goP crossP))
    (hcrossproc : prog.procs[crossP]? = some (surfCross letP goP fillP))
    (hgoproc : prog.procs[goP]? = some (surfGo hitP f))
    (hsize : Meets w prog sizeP (surfSizeSpec w F.m F.T_m))
    (hpow : Meets w prog powP (surfPowSpec w))
    (hmm : Meets w prog mP (mEntrySpec w F.m F.T_m))
    (hlet : Meets w prog letP (letterTestSpec w F.T_RM))
    (hhit : Meets w prog hitP (hitSpec w F.D F.c107 F.cPaste))
    (hfill : Meets w prog fillP (fillSpec w F.m F.FB F.cPaste)) :
    Meets w prog f (surfStageSpec w F) := by
  refine meets_of_below (fun x _ => x.k) hproc fun Nm ih => ?_
  have hgo := surfGo_meets hgoproc hhit ih
  have hcross := surfCross_meets hm_ge hm_div hcrossproc hlet hgo hfill
  have htry := surfTry_meets hm_ge htryproc hlet hgo hcross
  clear hgo hcross ih
  sep_enter ⟨G, σ, WD, t0, M, keep, j, s, a, St, Al, H, k, N, rem⟩ with
    hlt hLst hAnd hAeq hhyp hsz hsw haP hrP hvP heP hcyP hhp
  have hhyp0 := hhyp
  obtain ⟨hHs, hnp, hHG, hWG, hM, ht0, hσ, hjk, hsk⟩ := hhyp
  have hp5 := five_le_n_of_not_planar hHs hnp
  sep_step
  · exfalso
    obtain ⟨hlen, -, -⟩ := lemma_10_9.2 H hHs hnp
    exact St.not_embeds hHs hnp hHG hWG hM (by wr_omega) ht0 (hlen St.w (by rw [St.hw]; wr_omega))
  obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 1 := ⟨k - 1, by wr_omega⟩
  obtain ⟨hn10, hr4, hB2, h8B, h3B, hm128, hmt, hrings, hTn, hcr⟩ :=
    stage_vals (D := F.D) hm_ge hp5 hsk
  clear hHs hnp hHG hWG hM ht0 hσ hjk
  -- the memory
  obtain ⟨bud, hbud⟩ : ∃ b, stageBud F H.n M (k1 + 1) N = b := ⟨_, rfl⟩
  obtain ⟨SZ, hSZ⟩ : ∃ x, surfSizeSpace F.m F.T_m H.n (surfaceD F.D H.n) M k1 = x := ⟨_, rfl⟩
  obtain ⟨ST, hST⟩ : ∃ x, surfSizeTime F.m F.T_m H.n (surfaceD F.D H.n) M k1 = x := ⟨_, rfl⟩
  obtain ⟨TM, hTM⟩ : ∃ x, F.T_m (H.n, stB F.m F.D H.n M k1) = x := ⟨_, rfl⟩
  obtain ⟨TB, hTB⟩ : ∃ x, tryBud F H.n M k1 N = x := ⟨_, rfl⟩
  obtain ⟨EX, hEX⟩ : ∃ x, surfExp H.n (surfaceD F.D H.n) (stN F.m F.D H.n M k1) = x := ⟨_, rfl⟩
  have hbudX : bud = ST + SZ + 30 * EX + 2 * TM + 30 * (3 * stB F.m F.D H.n M k1 - 2) + 400 +
      TB + 100 := by
    rw [← hbud, stageBud_succ, stageFix, hST, hSZ, hTM, hTB, hEX]
  rw [hbud] at hhp ⊢
  obtain ⟨R0, hR0⟩ : ∃ R0, R0 = bud + rem - (2 + SZ) := ⟨_, rfl⟩
  have hfree : Assn.free hp (bud + rem) = (hp ↦ 0) * ((hp + 1 ↦ 0) *
      Assn.free (hp + 2) (surfSizeSpace F.m F.T_m H.n (surfaceD F.D H.n) M k1 + R0)) := by
    rw [hSZ, show bud + rem = 1 + (1 + (SZ + R0)) by wr_omega,
      free_cut hp 1 _ (hp + 1) rfl, free_cut (hp + 1) 1 _ (hp + 2) (by wr_omega), free_one, free_one]
  sep_apply hfree
  sep_step
  have hk1 : k1 + 1 - 1 = k1 := by wr_omega
  have hnE : surfaceSizeFrom F.m H.n (surfaceD F.D H.n) M k1 = stN F.m F.D H.n M k1 := rfl
  have hsize_fit : surfaceSizeFrom F.m H.n (surfaceD F.D H.n) M k1 < 2 ^ w := by
    rw [hnE]; wr_omega
  have hsize_hp : hp + 2 + surfSizeSpace F.m F.T_m H.n (surfaceD F.D H.n) M k1 + R0 < 2 ^ w := by
    rw [hSZ]; wr_omega
  sep_step from (H.n, surfaceD F.D H.n, M, k1, R0)
  clear hsize_fit hsize_hp hfree
  -- `n`, `r` and `B`
  sep_step
  rw [hnE] at hn
  subst hn
  have hrE : surfaceD F.D H.n * stN F.m F.D H.n M k1 = stR F.m F.D H.n M k1 := rfl
  have hsq : H.n ^ 2 = H.n * H.n := sq H.n
  have he : 36 * (4 * (surfaceD F.D H.n * stN F.m F.D H.n M k1) +
      (2 * (H.n * H.n) - 4 * (surfaceD F.D H.n * stN F.m F.D H.n M k1))) = EX := by
    rw [← hEX]
    unfold surfExp
    rw [hsq]
    wr_omega
  have hBe : 37 ^ EX = stB F.m F.D H.n M k1 := by
    rw [← hEX]; exact (crossingBudget_eq_surfExp _ _ _).symm
  have hBw : 37 ^ EX < 2 ^ w := by rw [hBe]; wr_omega
  have h37e : EX < 37 ^ EX := Nat.lt_pow_self (by norm_num)
  sep_step
  sep_step
  sep_step
  sep_step
  have h37 : 1 ≤ 37 := by norm_num
  sep_step from (37, EX)
  try rw [hBe]
  -- `m(p, B)` and `t = m(p, B)^{3B-2}`
  obtain ⟨R1, hR1⟩ : ∃ R1, R1 = R0 - TM := ⟨_, rfl⟩
  sep_apply (show Assn.free v1 R0 = Assn.free v1 (F.T_m (H.n, stB F.m F.D H.n M k1) + R1) by
    rw [hTM, show R0 = TM + R1 by wr_omega])
  have hmw : v1 + F.T_m (H.n, stB F.m F.D H.n M k1) + R1 < 2 ^ w := by rw [hTM]; wr_omega
  sep_step from (H.n, stB F.m F.D H.n M k1, R1)
  clear hmw hBw hBe he
  sep_step
  have htE : F.m H.n (stB F.m F.D H.n M k1) ^ (3 * stB F.m F.D H.n M k1 - 2) =
      stT F.m F.D H.n M k1 := rfl
  have hmm1 : 1 ≤ F.m H.n (stB F.m F.D H.n M k1) := by wr_omega
  have htw : F.m H.n (stB F.m F.D H.n M k1) ^ (3 * stB F.m F.D H.n M k1 - 2) < 2 ^ w := by
    rw [htE]; wr_omega
  have h3Bw : 3 * stB F.m F.D H.n M k1 < 2 ^ w := by wr_omega
  sep_step from (F.m H.n (stB F.m F.D H.n M k1), 3 * stB F.m F.D H.n M k1 - 2)
  try subst ht
  try rw [htE]
  have hcE : 2 * stT F.m F.D H.n M k1 + 8 * (surfaceD F.D H.n * stN F.m F.D H.n M k1) + 8 =
      stC F.m F.D H.n M k1 := rfl
  have hcw : stC F.m F.D H.n M k1 < 2 ^ w := by wr_omega
  sep_step
  try subst hc
  -- the test of the letters
  obtain ⟨R2, hR2⟩ : ∃ R2, R2 = R1 - TB := ⟨_, rfl⟩
  sep_apply (show Assn.free v2 R1 = Assn.free v2 (tryBud F H.n M k1 N + R2) by
    rw [hTB, show R1 = TB + R2 by wr_omega])
  have htw' : v2 + tryBud F H.n M k1 N + R2 < 2 ^ w := by rw [hTB]; wr_omega
  have hdq : hp + 2 ≤ v2 := by wr_omega
  have hlt' : k1 < Nm := by wr_omega
  clear htw h3Bw hmm1 htE
  sep_step from (⟨G, σ, WD, t0, M, keep, j, s, a, St, Al, H, k1, N, R2⟩ : StageIdx)
  have hout := ‹SurfaceOutWith _ _ _ _ _ _ _›
  have hnd := ‹Al'.Nodup›
  have hyv := ‹y + (surfaceOutWords Al' R).length ≤ v›
  have hvy : hp + 2 ≤ y := by wr_omega
  have hvb : v ≤ hp + bud := by wr_omega
  clear * - hout hnd hyv hvy hvb hR0 hR1 hR2 hbudX hST hSZ hTM hTB hEX hbud
  sep_apply (free_rem v R2 rem (by wr_omega))
  sep_step

end MinorDecomp

module

public import MinorDecomp.Lean.Thm12Main
public import MinorDecomp.Lean.Thm12Bound
public import MinorDecomp.Lean.Reclaim
public import MinorDecomp.Lean.Contract
import MinorDecomp.Wram.FastArithHook

/-!
# The entry of `LeanContract`

`LeanContract` asks for one procedure that, given `h` and a graph `G`, returns an `h`-lean tree
decomposition of `G` inside a budget `C(h) (|V(G)| + 1) + C' (|E(G)| + 1)` of cells and steps,
taken from a free area at the heap pointer `hp` (`leanSpec`). Theorem 1.2 gives `ml41`, which
needs the rate `RT(h)` as a number, a work area of zeros and an output area of zeros. The entry
`leanEntry` does four things:

1. it computes the closed form rate `leanRT c h = 2^{c (h + 1)³}` (with `thPow`), which is at
   least `thRT` when `c = thBc · thBE` (`thRT_le_closed`);
2. it puts the output area of `ml41` right after the header and the work area after it;
3. it calls `ml41`;
4. it writes the header `(outPtr, ‖D‖)` and returns the end of the work area.

`ml41` throws its work area away (`Assn.gc`), but `leanSpec` asks for the used cells back as a
block. `ml41_reclaim` takes them back (`meets_reclaim`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## `ml41` gives its work area back -/

/-- The post of `ml41Spec` without its garbage. -/
def ml41PostQ (RT : ℕ → ℕ) (x : BrArg) (args : List ℕ) (r : ℕ) : Assn :=
  ⨆ (ge : ℕ) (W : ℕ) (ob : ℕ) (D : TreeDecomp),
    ⌜args = [ge, x.k, RT x.k, W, ob] ∧ r = D.encode.length ∧ D.IsLean x.G x.k ∧
      D.encode.length ≤ (x.k + 4) * (x.G.n + 1)⌝ *
    Assn.list ge x.G.encode *
    Assn.list ob (D.encode ++ List.replicate (x.L - D.encode.length) 0)

/-- The cells of the work area of `ml41`. -/
def ml41Area (RT : ℕ → ℕ) (x : BrArg) (args : List ℕ) : Set ℕ :=
  Set.Ico (args.getD 3 0) (args.getD 3 0 + ml41Z (RT x.k) x.k x.G)

/-- `ml41Spec` with the work area given back as cells. -/
def ml41SpecR (w : ℕ) (RT : ℕ → ℕ) : Spec BrArg where
  pre := (ml41Spec w RT).pre
  post := fun x args r => ml41PostQ RT x args r * ⨆ m, Assn.cells (ml41Area RT x args) m

private lemma union_ne_none_left {h₁ h₂ : Heap} {a : ℕ} (h : h₁ a ≠ none) :
    (h₁.union h₂) a ≠ none := by
  rw [Heap.union_apply]
  cases h₁a : h₁ a with
  | none => exact absurd h₁a h
  | some v => simp

private lemma union_ne_none_right {h₁ h₂ : Heap} {a : ℕ} (h : h₂ a ≠ none) :
    (h₁.union h₂) a ≠ none := by
  rw [Heap.union_apply]
  cases h₁a : h₁ a with
  | none => simpa using h
  | some v => simp

/-- **`ml41` gives its work area back**: it meets `ml41SpecR`, whose post owns the cells of the
work area again. -/
theorem ml41_reclaim {w : ℕ} {RT : ℕ → ℕ} {p : Program} {f : ℕ} {T : BrArg → List ℕ → ℕ}
    (hml : Meets w p f ((ml41Spec w RT).withCost T)) :
    Meets w p f ((ml41SpecR w RT).withCost T) := by
  have key : Meets w p f ⟨((ml41Spec w RT).withCost T).pre,
      fun x args v => ml41PostQ RT x args v * ⨆ m, Assn.cells (ml41Area RT x args) m⟩ :=
    meets_reclaim hml (fun x args v => ?_) (fun x args h c hpre => ?_)
  · exact key
  · simp only [Spec.withCost, ml41Spec, ml41PostQ]
    refine iSup_le fun ge => iSup_le fun W => iSup_le fun ob => iSup_le fun D => ?_
    refine Assn.mul_le_mul_of_le ?_ le_rfl
    exact le_iSup_of_le ge (le_iSup_of_le W (le_iSup_of_le ob (le_iSup_of_le D le_rfl)))
  · simp only [Spec.withCost, ml41Spec, Assn.iSup_mul, Assn.iSup_apply] at hpre
    obtain ⟨ge, W, ob, hX⟩ := hpre
    obtain ⟨h1, hT, c1, cT, -, rfl, -, hX1, -⟩ := hX
    obtain ⟨h2, hob, c2, cob, hd2, rfl, -, hX2, hobL⟩ := hX1
    obtain ⟨h3, hW, c3, cW, hd3, rfl, -, hX3, hWL⟩ := hX2
    obtain ⟨h4, hge, c4, cge, -, rfl, -, ⟨hφ, -, -⟩, hgeL⟩ := hX3
    obtain ⟨rfl, -, -, hL, -, -, -⟩ := hφ
    have hD : Set.Ico (([ge, x.k, RT x.k, W, ob] : List ℕ).getD 3 0)
        (([ge, x.k, RT x.k, W, ob] : List ℕ).getD 3 0 + ml41Z (RT x.k) x.k x.G) =
        Set.Ico W (W + ml41Z (RT x.k) x.k x.G) := rfl
    have oge := owns_list ge x.G.encode hge cge hgeL
    have oW := owns_list W _ hW cW hWL
    have oob := owns_list ob _ hob cob hobL
    simp only [List.length_replicate] at oW oob
    -- the cells of the work area are owned, and lie apart from the input and the output
    have hWge : Disjoint (Set.Ico W (W + ml41Z (RT x.k) x.k x.G))
        (Set.Ico ge (ge + x.G.encode.length)) := by
      refine Set.disjoint_left.mpr fun a haW hage => ?_
      rcases hd3 a with h | h
      · exact union_ne_none_right (oge a hage) h
      · exact oW a haW h
    have hWob : Disjoint (Set.Ico W (W + ml41Z (RT x.k) x.k x.G)) (Set.Ico ob (ob + x.L)) := by
      refine Set.disjoint_left.mpr fun a haW haob => ?_
      rcases hd2 a with h | h
      · exact union_ne_none_right (oW a haW) h
      · exact oob a haob h
    simp only [ml41Area]
    rw [hD]
    refine ⟨fun a ha => union_ne_none_left (union_ne_none_left
      (union_ne_none_right (oW a ha))), fun v h' c' hq a ha => ?_⟩
    simp only [ml41PostQ, Assn.iSup_apply] at hq
    obtain ⟨ge', W', ob', D', hq⟩ := hq
    obtain ⟨h5, hob', c5, cob', -, rfl, -, hq1, hobL'⟩ := hq
    obtain ⟨h6, hge', c6, cge', -, rfl, -, ⟨hψ, rfl, -⟩, hgeL'⟩ := hq1
    obtain ⟨hargs, -, -, hDL⟩ := hψ
    simp only [List.cons.injEq] at hargs
    obtain ⟨rfl, -, -, rfl, rfl, -⟩ := hargs
    have hlen : (D'.encode ++ List.replicate (x.L - D'.encode.length) 0).length = x.L := by
      simp only [List.length_append, List.length_replicate]; wr_omega
    have a1 : hge' a = none := avoids_list ge x.G.encode hWge hge' cge' hgeL' a ha
    have a2 : hob' a = none := avoids_list ob _ (by rw [hlen]; exact hWob) hob' cob' hobL' a ha
    rw [Heap.union_apply, Heap.union_apply, a1, a2]
    rfl

/-- **`ml41` gives its work area back**, with one `⨆` in the post: the input, the output, and
the cells of the work area `[W, W + ml41Z)` with the values `m` they hold at the end. -/
def ml41SpecW (w : ℕ) (RT : ℕ → ℕ) : Spec BrArg where
  pre := (ml41Spec w RT).pre
  post := fun x args r => ⨆ (ge : ℕ) (W : ℕ) (ob : ℕ) (D : TreeDecomp) (m : ℕ → ℕ),
    ⌜args = [ge, x.k, RT x.k, W, ob] ∧ r = D.encode.length ∧ D.IsLean x.G x.k ∧
      D.encode.length ≤ (x.k + 4) * (x.G.n + 1)⌝ *
    Assn.list ge x.G.encode *
    Assn.list ob (D.encode ++ List.replicate (x.L - D.encode.length) 0) *
    Assn.cells (Set.Ico W (W + ml41Z (RT x.k) x.k x.G)) m

theorem ml41_reclaimW {w : ℕ} {RT : ℕ → ℕ} {p : Program} {f : ℕ} {T : BrArg → List ℕ → ℕ}
    (hml : Meets w p f ((ml41Spec w RT).withCost T)) :
    Meets w p f ((ml41SpecW w RT).withCost T) := by
  refine (ml41_reclaim hml).conseq (fun x args => Assn.le_mul_gc _) (fun x args v => ?_)
  refine le_trans ?_ (Assn.le_mul_gc _)
  simp only [Spec.withCost, ml41SpecR, ml41SpecW, ml41PostQ, ml41Area, Assn.iSup_mul,
    Assn.mul_iSup]
  refine iSup_le fun m => iSup_le fun ge => iSup_le fun W => iSup_le fun ob => iSup_le fun D => ?_
  refine le_iSup_of_le ge (le_iSup_of_le W (le_iSup_of_le ob (le_iSup_of_le D
    (le_iSup_of_le m ?_))))
  simp only [mul_assoc]
  rw [Assn.pure_mul_le]
  intro hφ
  refine Assn.le_pure_mul hφ ?_
  obtain ⟨rfl, -⟩ := hφ
  exact le_rfl

/-! ## The entry -/

/-- The closed form rate `2^{c (k + 1)³}`. -/
def leanRT (cR k : ℕ) : ℕ := 2 ^ (cR * ((k + 1) * (k + 1) * (k + 1)))

/-- The coefficient `C(h)` of `|V(G)| + 1` in the budget of the entry. -/
def leanC (cR h : ℕ) : ℕ :=
  128 * (h * h * h) * (100000 * h * (h + leanRT cR h)) +
    20 * (cR * ((h + 1) * (h + 1) * (h + 1))) + h + 3000

/-- The coefficient `C'` of `|E(G)| + 1` in the budget of the entry. -/
def leanCE : ℕ := 1400

/-- **The entry of `LeanContract`.** It computes `R = leanRT cR h`, puts the output area of
`ml41` after the header at `hp` and the work area after the output area, calls `ml41`, writes
the header `(outPtr, ‖D‖)` and returns the end of the work area. -/
wram_def leanEntry (powP ml41P : ℕ) (cR : ℕ) (h, a, len, hp) {
  n := mem[a]
  m := mem[a + 1]
  h1 := h + 1
  e := h1 * h1
  e := e * h1
  e := cR * e
  R := powP(1, 2, e)
  L := h + 4
  t := n + 1
  L := L * t
  ob := hp + 2
  W := ob + L
  t := 13 * m
  u := 8 * n
  t := t + u
  t := t + 8
  z := h * h
  z := z * h
  z := 128 * z
  y := h + R
  y := h * y
  y := 1000 * y
  z := z * y
  z := z * n
  Z := t + z
  r := ml41P(a, h, R, W, ob)
  mem[hp] := ob
  mem[hp + 1] := r
  return W + Z
}

/-- The free area at `hp`: the header, the output area, the work area, the `r` cells that the
caller keeps, and the rest. -/
private lemma lean_free_split (hp L Z bud r : ℕ) (hfit : 2 + L + Z ≤ bud) :
    Assn.free hp (bud + r) =
      (hp ↦ 0) * (hp + 1 ↦ 0) * Assn.list (hp + 2) (List.replicate L 0) *
      Assn.list (hp + 2 + L) (List.replicate Z 0) * Assn.free (hp + 2 + L + Z) r *
      Assn.free (hp + 2 + L + Z + r) (bud - (2 + L + Z)) := by
  have hsum : bud + r = 1 + (1 + (L + (Z + (r + (bud - (2 + L + Z)))))) := by wr_omega
  have h1 : ∀ a, Assn.list a (List.replicate 1 0) = (a ↦ 0) := fun a => by simp [Assn.list]
  rw [hsum, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add, h1, h1]
  simp only [Assn.free]
  rw [show hp + 1 + 1 = hp + 2 by wr_omega, show hp + 2 + L + Z = hp + 2 + L + Z by rfl]
  ac_rfl

/-- The output and the work area after `ml41`: an empty block, the decomposition, then a
block. -/
private lemma lean_out_atoms (ob L Z : ℕ) (D : List ℕ) (m : ℕ → ℕ) (hD : D.length ≤ L) :
    Assn.list ob (D ++ List.replicate (L - D.length) 0) *
      Assn.cells (Set.Ico (ob + L) (ob + L + Z)) m ≤
    Assn.block ob 0 * Assn.list ob D * Assn.block (ob + D.length) (L - D.length + Z) := by
  have h0 : (1 : Assn) ≤ Assn.block ob 0 :=
    le_trans (le_of_eq (by simp [Assn.list])) (Assn.list_le_block (a := ob) (l := []) rfl)
  rw [Assn.list_append, mul_assoc, mul_assoc]
  refine le_trans (le_of_eq (one_mul _).symm) (Assn.mul_le_mul_of_le h0 ?_)
  refine Assn.mul_le_mul_of_le le_rfl ?_
  rw [Assn.block_add]
  refine Assn.mul_le_mul_of_le (Assn.list_le_block (by simp)) ?_
  have := Assn.cells_Ico_le_block (ob + L) Z m
  rwa [show ob + D.length + (L - D.length) = ob + L by wr_omega]

set_option maxHeartbeats 2000000 in
/-- **The entry meets `leanSpec`** with `C = leanC cR` and `C' = leanCE`, when `ml41` meets
its spec with the rate `leanRT cR`. -/
theorem leanEntry_meets {w : ℕ} {p : Program} {f powP ml41P cR : ℕ}
    (hprog : p.procs[f]? = some (leanEntry powP ml41P cR)) (hc : 1 ≤ cR)
    (hpow : Meets w p powP ((thPowSpec w).withCost fun x _ => 20 * x.2.2 + 20))
    (hml : 1 < 2 ^ w → Meets w p ml41P ((ml41Spec w (leanRT cR)).withCost fun x _ =>
      ml41Cost (leanRT cR x.k) x.k x.G)) :
    Meets w p f (leanSpec w (leanC cR) leanCE) := by
  sep_enter ⟨h, G, r⟩ with hh hG haw hbud
  have hmlW := ml41_reclaimW (hml (by have := graph_encode_length G; wr_omega))
  clear hml
  -- the sizes
  obtain ⟨E, hE⟩ : ∃ E, E = cR * ((h + 1) * (h + 1) * (h + 1)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = leanRT cR h := ⟨_, rfl⟩
  have hRE : R = 2 ^ E := by rw [hR, hE]; rfl
  obtain ⟨A, hA⟩ : ∃ A, A = 128 * (h * h * h) * (100000 * h * (h + R)) := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A', A' = 128 * (h * h * h) * (1000 * (h * (h + R))) := ⟨_, rfl⟩
  have hC : leanC cR h = A + 20 * E + h + 3000 := by rw [hA, hE, hR]; rfl
  have hBdef : leanBudget (leanC cR h) leanCE G =
      A * G.n + A + 20 * (E * G.n) + 20 * E + h * G.n + h + 3000 * G.n + 3000 +
        1400 * G.m + 1400 := by
    unfold leanBudget leanCE; rw [hC]; ring
  obtain ⟨B, hB⟩ : ∃ B, B = leanBudget (leanC cR h) leanCE G := ⟨_, rfl⟩
  rw [← hB] at hbud hBdef ⊢
  -- the facts on the sizes
  have hh3 : 1 ≤ h * h * h := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hH1 : h + 1 ≤ (h + 1) * (h + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hH2 : (h + 1) * (h + 1) ≤ (h + 1) * (h + 1) * (h + 1) :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  have hH3 : (h + 1) * (h + 1) * (h + 1) ≤ E := by rw [hE]; exact Nat.le_mul_of_pos_left _ hc
  have hER : E < R := by rw [hRE]; exact Nat.lt_two_pow_self
  have hA'A : A' ≤ A := by
    rw [hA, hA']
    refine Nat.mul_le_mul_left _ ?_
    calc 1000 * (h * (h + R)) ≤ 100000 * (h * (h + R)) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 100000 * h * (h + R) := by ring
  have hhR : h + R ≤ h * (h + R) := Nat.le_mul_of_pos_left _ hh
  have hRA' : 1000 * (h * (h + R)) ≤ A' := by
    rw [hA']; exact Nat.le_mul_of_pos_left _ (by wr_omega)
  have hhA' : 128 * (h * h * h) ≤ A' := by
    rw [hA']; exact Nat.le_mul_of_pos_right _ (by have := hhR; wr_omega)
  have hhh : h * h ≤ h * h * h := Nat.le_mul_of_pos_right _ hh
  have hAn : A' * G.n ≤ A * G.n := Nat.mul_le_mul_right _ hA'A
  have hEn : 0 ≤ E * G.n := Nat.zero_le _
  have hL : (h + 4) * (G.n + 1) = h * G.n + h + 4 * G.n + 4 := by ring
  have hZ : ml41Z R h G = 13 * G.m + 8 * G.n + 8 + A' * G.n := by
    unfold ml41Z niSparsifierTank brZ brP; rw [hA']; ring
  have hcost : ml41Cost R h G = 1313 * G.m + 608 * G.n + A * G.n + 1108 := by
    unfold ml41Cost niSparsifierTank niSparsifierCost brCost brS; rw [hA]; ring
  have hhn : h ≤ h * G.n + h := by wr_omega
  have hRA : R ≤ A := by
    rw [hA]
    calc R ≤ h * (h + R) := by have := hhR; wr_omega
      _ ≤ 100000 * h * (h + R) := by
          rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by norm_num)
      _ ≤ 128 * (h * h * h) * (100000 * h * (h + R)) :=
          Nat.le_mul_of_pos_left _ (by have := hh3; wr_omega)
  have hBw : B < 2 ^ w := by wr_omega
  have hEw : E < 2 ^ w := by wr_omega
  have hRw : 1 * 2 ^ (cR * ((h + 1) * (h + 1) * (h + 1))) < 2 ^ w := by
    rw [one_mul, ← hE, ← hRE]; wr_omega
  have hcRw : cR < 2 ^ w := by
    have : cR ≤ E := by rw [hE]; exact Nat.le_mul_of_pos_right _ (by positivity)
    wr_omega
  have hlen2 : 2 ≤ G.encode.length := by have := graph_encode_length G; wr_omega
  have hspace : 2 + (h + 4) * (G.n + 1) + ml41Z R h G ≤ B := by rw [hZ, hL]; wr_omega
  have hR1 : 1 * 2 ^ (cR * ((h + 1) * (h + 1) * (h + 1))) = leanRT cR h := by
    rw [one_mul]; rfl
  subst hR
  sep_apply list_encode_two a G
  sep_step
  sep_step
  sep_apply (list_encode_two a G).symm
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step from ((1, 2, cR * ((h + 1) * (h + 1) * (h + 1))) : ℕ × ℕ × ℕ) with _ hRv
  rw [hR1] at hRv
  subst hRv
  iterate 18 sep_step
  sep_apply lean_free_split hp ((h + 4) * (G.n + 1)) (ml41Z (leanRT cR h) h G) B r hspace
  have hZv : t_2 + z_2 = ml41Z (leanRT cR h) h G := by
    rw [hZ, hA', ht_2, ht_1, hu, hz_2, hz_1, hz, hy_1, hy]
  subst ht hL_1 hW
  rw [hZv]
  sep_step from (⟨G, h, (h + 4) * (G.n + 1)⟩ : BrArg) with hD hDL hr
  subst hr
  sep_apply lean_out_atoms (hp + 2) ((h + 4) * (G.n + 1)) (ml41Z (leanRT cR h) h G) D.encode m hDL
  sep_apply (congrArg (Assn.block (hp + 2)) (show 0 = hp + 2 - (hp + 2) by wr_omega))
  sep_apply (congrArg (Assn.block (hp + 2 + D.encode.length))
    (show (h + 4) * (G.n + 1) - D.encode.length + ml41Z (leanRT cR h) h G =
      hp + 2 + (h + 4) * (G.n + 1) + ml41Z (leanRT cR h) h G - (hp + 2 + D.encode.length) by
      wr_omega))
  sep_step
  sep_step
  sep_step

end MinorDecomp

module

public import MinorDecomp.Lean.Thm12RT
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 1.2: the step `𝒜` of Main Lemma 4.1

`thImp` is the algorithm `𝒜` that Main Lemma 4.1 asks for (Korhonen, proof of Theorem 1.2): from
a `(2k, k)`-unbreakable tree decomposition `T` of a simple graph `G` with adhesion size at most
`2k`, it writes a `k`-lean tree decomposition of `G` at `W`, in time `RT(k) (‖G‖ + ‖T‖)`. It reads
`n`, `m` and `K = |V(T)|`, computes the sizes of the work areas (`thPar`) into the first 13
words of `W`, reads them, clears these words, and runs `thMid`. `thImp_meets` proves that it meets
`impSpec` for every rate `RT ≥ thRT c44 c45 c47 c48`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- **The step `𝒜`.** -/
wram_def thImp (parP midP : ℕ) (ge, k, dd, W) {
  n := mem[ge]
  m := mem[ge + 1]
  K := mem[dd]
  z := parP(k, n, m, K, W)
  s45 := mem[W]
  s47 := mem[W + 1]
  M := mem[W + 2]
  room := mem[W + 4]
  C := mem[W + 5]
  Q := mem[W + 6]
  TT := mem[W + 7]
  R48 := mem[W + 8]
  Rst := mem[W + 9]
  Lout := mem[W + 10]
  nb := mem[W + 11]
  dwB := mem[W + 12]
  mem[W] := 0
  mem[W + 1] := 0
  mem[W + 2] := 0
  mem[W + 3] := 0
  mem[W + 4] := 0
  mem[W + 5] := 0
  mem[W + 6] := 0
  mem[W + 7] := 0
  mem[W + 8] := 0
  mem[W + 9] := 0
  mem[W + 10] := 0
  mem[W + 11] := 0
  mem[W + 12] := 0
  r := midP(ge, dd, W, k, nb, dwB, s45, s47, Q, C, M, Rst, TT, R48, room, Lout, n, m, K)
  return r
}

section Sizes

variable {c44 c45 c47 c48 k : ℕ} {RT : ℕ → ℕ} {G : Graph} {T : TreeDecomp}

/-- The sizes that `thImp` computes. -/
abbrev impPar (c44 c45 c47 c48 k : ℕ) (G : Graph) (T : TreeDecomp) : ThPar :=
  ⟨c44, c45, c47, c48, k, G.n, G.m, T.k⟩

/-- The rates of `impPar` are those of `thP0`, since they do not read `n`, `m` and `K`. -/
lemma impPar_rate_le (hRT : ∀ k, thRT c44 c45 c47 c48 k ≤ RT k) :
    (impPar c44 c45 c47 c48 k G T).uCost + (impPar c44 c45 c47 c48 k G T).uArea +
      (impPar c44 c45 c47 c48 k G T).uTop + (impPar c44 c45 c47 c48 k G T).uR48 + 500 ≤ RT k :=
  hRT k

lemma impPar_NK_le : (impPar c44 c45 c47 c48 k G T).NK ≤ impSize G T := by
  have := nk_le_impSize G T
  unfold ThPar.NK
  exact this

lemma impPar_T_le : T.encode.length ≤ impSize G T := by unfold impSize; wr_omega

/-- The rate times `NK` is at most `RT(k) (‖G‖ + ‖T‖)`, for a rate `u` with `u + a ≤ RT k`. -/
lemma impPar_mul_le {u a : ℕ} (h : u + a ≤ RT k) :
    u * (impPar c44 c45 c47 c48 k G T).NK + a * T.encode.length ≤ RT k * impSize G T :=
  calc u * (impPar c44 c45 c47 c48 k G T).NK + a * T.encode.length
      ≤ u * impSize G T + a * impSize G T :=
        Nat.add_le_add (Nat.mul_le_mul_left _ impPar_NK_le) (Nat.mul_le_mul_left _ impPar_T_le)
    _ = (u + a) * impSize G T := by ring
    _ ≤ RT k * impSize G T := Nat.mul_le_mul_right _ h

lemma impPar_top_le (hRT : ∀ k, thRT c44 c45 c47 c48 k ≤ RT k) :
    (impPar c44 c45 c47 c48 k G T).top ≤ RT k * impSize G T := by
  have h1 := (impPar c44 c45 c47 c48 k G T).top_le
  have h2 := impPar_rate_le (k := k) (G := G) (T := T) hRT
  have h3 := impPar_mul_le (c44 := c44) (c45 := c45) (c47 := c47) (c48 := c48) (k := k)
    (RT := RT) (G := G) (T := T)
    (u := (impPar c44 c45 c47 c48 k G T).uTop) (a := 0) (by wr_omega)
  wr_omega

lemma impPar_Lout_le (hRT : ∀ k, thRT c44 c45 c47 c48 k ≤ RT k) :
    (impPar c44 c45 c47 c48 k G T).Lout ≤ RT k * impSize G T := by
  have h1 := (impPar c44 c45 c47 c48 k G T).Lout_le
  have h2 := impPar_rate_le (k := k) (G := G) (T := T) hRT
  have h3 := impPar_mul_le (c44 := c44) (c45 := c45) (c47 := c47) (c48 := c48) (k := k)
    (RT := RT) (G := G) (T := T)
    (u := (impPar c44 c45 c47 c48 k G T).uR48 + 7) (a := 0) (by wr_omega)
  wr_omega

lemma impPar_area_le (hRT : ∀ k, thRT c44 c45 c47 c48 k ≤ RT k) (hG : G.IsValid) :
    MidIn.Z ⟨G, T, impPar c44 c45 c47 c48 k G T⟩ ≤ RT k * impSize G T := by
  have h1 := mid_area_le (T := T) (P := impPar c44 c45 c47 c48 k G T) hG rfl rfl rfl
  have h2 := impPar_rate_le (k := k) (G := G) (T := T) hRT
  have h3 := impPar_mul_le (c44 := c44) (c45 := c45) (c47 := c47) (c48 := c48) (k := k)
    (RT := RT) (G := G) (T := T)
    (u := (impPar c44 c45 c47 c48 k G T).uArea) (a := 3) (by wr_omega)
  wr_omega

lemma impPar_cost_le (hRT : ∀ k, thRT c44 c45 c47 c48 k ≤ RT k) (hG : G.IsValid) :
    thMidCost c44 c45 c47 c48 ⟨G, T, impPar c44 c45 c47 c48 k G T⟩ +
      thParCost (impPar c44 c45 c47 c48 k G T) + 300 ≤ RT k * impSize G T := by
  have h1 := mid_cost_le (c44 := c44) (c45 := c45) (c47 := c47) (c48 := c48) (G := G) (T := T)
    (P := impPar c44 c45 c47 c48 k G T) hG rfl rfl rfl rfl
    rfl rfl rfl
  have h2 := impPar_rate_le (k := k) (G := G) (T := T) hRT
  have h3 := impPar_mul_le (c44 := c44) (c45 := c45) (c47 := c47) (c48 := c48) (k := k)
    (RT := RT) (G := G) (T := T)
    (u := (impPar c44 c45 c47 c48 k G T).uCost) (a := 435) (by wr_omega)
  wr_omega

/-- The work area of `thMid` has more than the `13` words of `thPar`. -/
lemma thirteen_le_midZ : 13 ≤ MidIn.Z ⟨G, T, impPar c44 c45 c47 c48 k G T⟩ := by
  have h1 := (impPar c44 c45 c47 c48 k G T).R48_le1
  have h2 : 4 ≤ (impPar c44 c45 c47 c48 k G T).C := by unfold ThPar.C; wr_omega
  have e := MidIn.Z_eq ⟨G, T, impPar c44 c45 c47 c48 k G T⟩
  dsimp only at e
  wr_omega

end Sizes

private lemma imp_list_eq (W : ℕ) (P : ThPar) : Assn.list W P.list = Assn.list W
    [P.s45, P.s47, P.M, P.SR, P.room, P.C, P.Q, P.TT, P.R48, P.Rst, P.Lout, P.nb, P.dwB] := rfl

private lemma imp_set13 (W a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℕ) :
    Assn.list W ((((((((((((([a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12].set 0 0
      ).set 1 0).set 2 0).set 3 0).set 4 0).set 5 0).set 6 0).set 7 0).set 8 0).set 9 0
      ).set 10 0).set 11 0).set 12 0) =
      Assn.free W 13 := rfl

private lemma imp_split (W R : ℕ) (h : 13 ≤ R) :
    Assn.list W (List.replicate R 0) =
      Assn.list W (List.replicate 13 0) * Assn.free (W + 13) (R - 13) := by
  rw [show Assn.list W (List.replicate R 0) = Assn.free W (13 + (R - 13)) by
    rw [show 13 + (R - 13) = R by wr_omega]; rfl]
  exact Assn.free_add' W 13 _

private lemma imp_join (W R Z : ℕ) (h13 : 13 ≤ Z) (hZ : Z ≤ R) :
    Assn.free W 13 * Assn.free (W + 13) (R - 13) = Assn.free W Z * Assn.free (W + Z) (R - Z) := by
  rw [← Assn.free_add', ← Assn.free_add']
  congr 1
  wr_omega

-- The sizes of `ThPar` are values of registers. They are irreducible in this proof, since
-- otherwise the side conditions of the steps try to compute them (they have powers such as
-- `2 ^ (c (k + 1)²)`), which took minutes.
attribute [local irreducible] ThPar.N ThPar.M ThPar.e44 ThPar.s45 ThPar.e45 ThPar.s47 ThPar.e47
  ThPar.eS ThPar.N3 ThPar.SR ThPar.room ThPar.C ThPar.Q ThPar.tX ThPar.TT ThPar.R48 ThPar.Rst
  ThPar.Lout ThPar.nb ThPar.dwB ThPar.list ThPar.top in
/-- **The step `𝒜` meets `impSpec`** for every rate `RT ≥ thRT c44 c45 c47 c48`. -/
theorem thImp_meets {w c44 c45 c47 c48 : ℕ} {RT : ℕ → ℕ} {p : Program} {f parP midP : ℕ}
    (hp : p.procs[f]? = some (thImp parP midP))
    (hpar : Meets w p parP ((thParSpec w c44 c45 c47 c48).withCost fun x _ => thParCost x))
    (hmid : Meets w p midP ((thMidSpec w c44 c45 c47 c48).withCost fun x _ =>
      thMidCost c44 c45 c47 c48 x))
    (hRT : ∀ k, thRT c44 c45 c47 c48 k ≤ RT k) :
    Meets w p f ((impSpec w RT).withCost fun x _ => RT x.k * impSize x.G x.T) := by
  sep_enter ⟨G, T, k⟩ with hG hk hT hU hadh hge hdd hW
  have hK1 : 1 ≤ T.k := Fin.pos_iff_nonempty.mpr hT.2.2.1.1.nonempty
  have hK0 : ∀ h, T.encode[0]'h = T.k := fun h => by simp [TreeDecomp.encode, encLists]; rfl
  have hEpos : 0 < T.encode.length := by simp [TreeDecomp.encode, encLists]
  have hA := impPar_area_le (k := k) (G := G) (T := T) hRT hG.1
  have h13 := thirteen_le_midZ (c44 := c44) (c45 := c45) (c47 := c47) (c48 := c48) (k := k)
    (G := G) (T := T)
  have htopR := impPar_top_le (k := k) (G := G) (T := T) hRT
  have hLoutR := impPar_Lout_le (k := k) (G := G) (T := T) hRT
  have hcost := impPar_cost_le (k := k) (G := G) (T := T) hRT hG.1
  have htopw : (impPar c44 c45 c47 c48 k G T).top < 2 ^ w := by wr_omega
  have hW13 : W + 13 < 2 ^ w := by wr_omega
  have hWZ : W + MidIn.Z ⟨G, T, impPar c44 c45 c47 c48 k G T⟩ < 2 ^ w := by wr_omega
  sep_apply list_encode_two ge G
  sep_step
  sep_step
  sep_apply (list_encode_two ge G).symm
  sep_step
  rw [hK0] at hK
  subst hK
  sep_apply imp_split W (RT k * impSize G T) (h13.trans hA)
  sep_step from (impPar c44 c45 c47 c48 k G T)
  sep_apply imp_list_eq W (impPar c44 c45 c47 c48 k G T)
  iterate 12 sep_step
  iterate 13 sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hs45 hs47 hM hroom hC hQ
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hTT hR48 hRst hLout hnb hdwB
  subst hs45 hs47 hM hroom hC hQ hTT hR48 hRst hLout hnb hdwB
  sep_apply imp_set13 W _ _ _ _ _ _ _ _ _ _ _ _ _
  sep_apply imp_join W (RT k * impSize G T) (MidIn.Z ⟨G, T, impPar c44 c45 c47 c48 k G T⟩) h13 hA
  -- the step with the sizes known
  sep_step from (⟨G, T, impPar c44 c45 c47 c48 k G T⟩ : MidIn)
  have hDR : D.encode.length ≤ RT k * impSize G T := h_2.trans hLoutR
  sep_step

end MinorDecomp

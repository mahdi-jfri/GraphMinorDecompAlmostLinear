module

public import MinorDecomp.Wall.Lemma131PrepDriver
public import MinorDecomp.Wall.Lemma131Concrete
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Phase-1 Composed Drivers (Wall Slice and Claim 13.A) for Lemma 13.1

Composes the verified Phase-1 primitives of **Lemma 13.1** (`lem:wall-state`, Section 13) of M.
Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026):

- `claim13AFromDesc`: 1-argument descriptor wrapper unpacking the 19 arguments of `claim13AMain`.
- `l131SliceAlloc`, `l131SliceH`, `l131SliceV`, `l131SliceWallToQ`: slice the input `H × H` wall `W`
  to its top-left `Q × Q` subwall `W₀`.
- `l131FillCADescHead`, `l131FillCADescTail`, `l131Phase1RunCA`: build the 19-word Claim 13.A
  descriptor for `W₀` and invoke `claim13AFromDesc`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

private lemma free_split_p1 (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma start_congr_p1 {n : ℕ} {f g : ℕ → List ℕ} (h : ∀ i < n, f i = g i) :
    start f n = start g n := by
  unfold start; congr 1; apply List.map_congr_left
  intro i hi; rw [h i (List.mem_range.mp hi)]

/-! ## 2. Slicing `W → W₀`: `l131SliceAlloc`, `l131SliceH`, `l131SliceV`, `l131SliceWallToQ` -/

@[expose] public section

def l131SliceHSpace (Q n m : ℕ) : ℕ :=
  let nH0 := Q * (2 * Q - 1)
  (nH0 + 1) + (n + m + 2) + (nH0 + 1) + m + Q * (2 * Q)

def l131SliceVSpace (Q n m : ℕ) : ℕ :=
  let nV0 := (Q - 1) * (2 * Q)
  (nV0 + 1) + (n + m + 2) + (nV0 + 1) + m

def l131SliceSpace (Q n m : ℕ) : ℕ :=
  18 + l131SliceHSpace Q n m + l131SliceVSpace Q n m

/-- Bump-allocate the 9 `W₀` wall buffers inside `pBuf + 18 .. pBuf + sz`, writing
`[dOH, dVH, dOHE, dHE, dOV, dVV, dOVE, dVE, dBT, pNext]` to `pW0` and returning `pNext`. -/
wram_def l131SliceAlloc (n, m, Q, pBuf, pW0) {
  nH1 := Q * (Q + Q - 1) + 1; nV1 := (Q - 1) * (Q + Q) + 1
  btL := Q * (Q + Q); capV := n + m + 2
  cur := pBuf + 18
  mem[pW0 + 0] := cur; cur := cur + nH1
  mem[pW0 + 1] := cur; cur := cur + capV
  mem[pW0 + 2] := cur; cur := cur + nH1
  mem[pW0 + 3] := cur; cur := cur + m
  mem[pW0 + 8] := cur; cur := cur + btL
  mem[pW0 + 4] := cur; cur := cur + nV1
  mem[pW0 + 5] := cur; cur := cur + capV
  mem[pW0 + 6] := cur; cur := cur + nV1
  mem[pW0 + 7] := cur; cur := cur + m
  mem[pW0 + 9] := cur
  return cur
}

def l131SlicePtrs (Q n m pBuf : ℕ) : List ℕ :=
  let nH1 := Q * (2 * Q - 1) + 1
  let nV1 := (Q - 1) * (2 * Q) + 1
  let btL := Q * (2 * Q)
  let capV := n + m + 2
  let dOH := pBuf + 18
  let dVH := dOH + nH1
  let dOHE := dVH + capV
  let dHE := dOHE + nH1
  let dBT := dHE + m
  let dOV := dBT + btL
  let dVV := dOV + nV1
  let dOVE := dVV + capV
  let dVE := dOVE + nV1
  [dOH, dVH, dOHE, dHE, dOV, dVV, dOVE, dVE, dBT, dVE + m]

def l131SliceAllocSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (n, m, Q, pBuf, pW0) args =>
    ⌜args = [n, m, Q, pBuf, pW0] ∧ 2 ≤ Q ∧
      pBuf + l131SliceSpace Q n m < 2 ^ w ∧ pW0 + 10 < 2 ^ w⌝ *
    Assn.free pW0 10
  post := fun (n, m, Q, pBuf, pW0) args ret =>
    ⌜args = [n, m, Q, pBuf, pW0] ∧ ret = pBuf + l131SliceSpace Q n m⌝ *
    Assn.list pW0 (l131SlicePtrs Q n m pBuf)

/-- Fill `pBuf[0..9]` with `[oh, vh, ohe, hE, bt, dOH, dVH, dOHE, dHE, dBT]`. -/
wram_def l131FillSliceH (pIn, pBuf, pW0) {
  pD := pBuf + 5
  a := mem[pIn + 10]; mem[pBuf + 0] := a; a := mem[pIn + 11]; mem[pBuf + 1] := a
  a := mem[pIn + 14]; mem[pBuf + 2] := a; a := mem[pIn + 15]; mem[pBuf + 3] := a
  a := mem[pIn + 18]; mem[pBuf + 4] := a
  a := mem[pW0 + 0]; mem[pD + 0] := a; a := mem[pW0 + 1]; mem[pD + 1] := a
  a := mem[pW0 + 2]; mem[pD + 2] := a; a := mem[pW0 + 3]; mem[pD + 3] := a
  a := mem[pW0 + 8]; mem[pD + 4] := a
  return 0
}

/-- Fill `pBuf[0..9]` and invoke `sliceHP` for horizontal paths and branch table of `W₀`. -/
wram_def l131SliceH (fillHP sliceHP : ℕ) (pIn, pBuf, pW0) {
  H := mem[pIn + 3]; Q := mem[pIn + 4]
  tmp := fillHP(pIn, pBuf, pW0)
  pDst := pBuf + 5
  tmp := sliceHP(pBuf, pDst, H, Q)
  return 0
}

/-- Fill `pBuf[10..17]` and invoke `sliceVP` for vertical paths of `W₀`. -/
wram_def l131SliceV (sliceVP : ℕ) (pIn, pBuf, pW0) {
  H := mem[pIn + 3]; Q := mem[pIn + 4]
  pS := pBuf + 10; pD := pBuf + 14
  a := mem[pIn + 12]; mem[pS + 0] := a; a := mem[pIn + 13]; mem[pS + 1] := a
  a := mem[pIn + 16]; mem[pS + 2] := a; a := mem[pIn + 17]; mem[pS + 3] := a
  a := mem[pW0 + 4]; mem[pD + 0] := a; a := mem[pW0 + 5]; mem[pD + 1] := a
  a := mem[pW0 + 6]; mem[pD + 2] := a; a := mem[pW0 + 7]; mem[pD + 3] := a
  tmp := sliceVP(pS, pD, H, Q)
  return 0
}

/-- Slice the input `H × H` wall `W` to its top-left `Q × Q` subwall `W₀`, writing
`[dOH, dVH, dOHE, dHE, dOV, dVV, dOVE, dVE, dBT, pNext]` to `pW0` and returning `pNext`. -/
wram_def l131SliceWallToQ (allocP sliceHDrvP sliceVDrvP : ℕ) (pIn, pBuf, pW0) {
  g := mem[pIn + 0]; Q := mem[pIn + 4]
  n := mem[g + 0]; m := mem[g + 1]
  pNext := allocP(n, m, Q, pBuf, pW0)
  tmp := sliceHDrvP(pIn, pBuf, pW0)
  tmp := sliceVDrvP(pIn, pBuf, pW0)
  return pNext
}

structure L131SliceInput where
  G : Graph
  hG : G.IsValid
  (p σ H : ℕ)
  hH : wallStateHeight p σ ≤ H
  W : Wall G H H
  (g oh vh ov vv ohe hE ove vE bt pBase : ℕ)

def L131SliceInput.inWords (s : L131SliceInput) : List ℕ :=
  let h := 6 * s.σ + 21
  let Q := claim13AHeight s.p h
  [s.g, s.p, s.σ, s.H, Q, claim13AT s.p, claim13AStep s.p h, claim13AJ0 s.p h,
   GM13.theorem_9_3_boundK s.p, GM13.theorem_7_7_boundL s.p,
   s.oh, s.vh, s.ov, s.vv, s.ohe, s.hE, s.ove, s.vE, s.bt, s.pBase]

def l131FillSliceHSpec (w : ℕ) : Spec (L131SliceInput × ℕ × ℕ × ℕ) where
  pre := fun (s, pIn, pBuf, pW0) args =>
    let Q := wallStateHeight s.p s.σ
    ⌜args = [pIn, pBuf, pW0] ∧ pIn + 20 < 2 ^ w ∧ pBuf + 10 < 2 ^ w ∧ pW0 + 10 < 2 ^ w⌝ *
    Assn.list pIn s.inWords * Assn.list pW0 (l131SlicePtrs Q s.G.n s.G.m pBuf) * Assn.free pBuf 10
  post := fun (s, pIn, pBuf, pW0) args ret =>
    let Q := wallStateHeight s.p s.σ
    let nH0 := Q * (2 * Q - 1); let capV := s.G.n + s.G.m + 2
    let dOH := pBuf + 18; let dVH := dOH + (nH0 + 1); let dOHE := dVH + capV
    let dHE := dOHE + (nH0 + 1); let dBT := dHE + s.G.m
    ⌜args = [pIn, pBuf, pW0] ∧ ret = 0⌝ *
    Assn.list pIn s.inWords * Assn.list pW0 (l131SlicePtrs Q s.G.n s.G.m pBuf) *
    Assn.list pBuf [s.oh, s.vh, s.ohe, s.hE, s.bt] *
    Assn.list (pBuf + 5) [dOH, dVH, dOHE, dHE, dBT]

def l131SliceHSpec (w : ℕ) : Spec (L131SliceInput × ℕ × ℕ × ℕ) where
  pre := fun (s, pIn, pBuf, pW0) args =>
    let Q := wallStateHeight s.p s.σ
    let nH := s.H * (2 * s.H - 1)
    ⌜args = [pIn, pBuf, pW0] ∧ pIn + 20 < 2 ^ w ∧ pBuf + l131SliceSpace Q s.G.n s.G.m < 2 ^ w ∧
      pW0 + 10 < 2 ^ w ∧ s.H * (2 * s.H) + 2 * s.H < 2 ^ w ∧
      s.oh + nH + 1 < 2 ^ w ∧ s.vh + start (wallHorizVerts s.W) nH < 2 ^ w ∧
      s.ohe + nH + 1 < 2 ^ w ∧ s.hE + start (wallHorizEdges s.W) nH < 2 ^ w ∧
      s.bt + s.H * (2 * s.H) < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list pIn s.inWords * Assn.list pW0 (l131SlicePtrs Q s.G.n s.G.m pBuf) * Assn.free pBuf 10 *
    Assn.adj s.oh s.vh nH (wallHorizVerts s.W) * Assn.adj s.ohe s.hE nH (wallHorizEdges s.W) *
    Assn.list s.bt (wallBranchTable s.W) *
    Assn.free (pBuf + 18) (l131SliceHSpace Q s.G.n s.G.m)
  post := fun (s, pIn, pBuf, pW0) args ret =>
    let Q := wallStateHeight s.p s.σ
    let nH := s.H * (2 * s.H - 1); let nH0 := Q * (2 * Q - 1); let capV := s.G.n + s.G.m + 2
    let W₀ : Wall s.G Q Q := s.W.properSubwallAt (wallStateHeight_odd s.p s.σ) (wallStateHeight_ge_three s.p s.σ) s.hH
    let dOH := pBuf + 18; let dVH := dOH + (nH0 + 1); let dOHE := dVH + capV
    let dHE := dOHE + (nH0 + 1); let dBT := dHE + s.G.m
    ⌜args = [pIn, pBuf, pW0] ∧ ret = 0⌝ *
    Assn.list pIn s.inWords * Assn.list pW0 (l131SlicePtrs Q s.G.n s.G.m pBuf) *
    Assn.adj s.oh s.vh nH (wallHorizVerts s.W) * Assn.adj s.ohe s.hE nH (wallHorizEdges s.W) *
    Assn.list s.bt (wallBranchTable s.W) *
    Assn.adj dOH dVH nH0 (wallHorizVerts W₀) * Assn.adj dOHE dHE nH0 (wallHorizEdges W₀) *
    Assn.list dBT (wallBranchTable W₀)

def l131SliceVSpec (w : ℕ) : Spec (L131SliceInput × ℕ × ℕ × ℕ) where
  pre := fun (s, pIn, pBuf, pW0) args =>
    let Q := wallStateHeight s.p s.σ
    let nV := (s.H - 1) * (2 * s.H)
    ⌜args = [pIn, pBuf, pW0] ∧ pIn + 20 < 2 ^ w ∧ pBuf + l131SliceSpace Q s.G.n s.G.m < 2 ^ w ∧
      pW0 + 10 < 2 ^ w ∧ s.H * (2 * s.H) + 2 * s.H < 2 ^ w ∧
      s.ov + nV + 1 < 2 ^ w ∧ s.vv + start (wallVertVerts s.W) nV < 2 ^ w ∧
      s.ove + nV + 1 < 2 ^ w ∧ s.vE + start (wallVertEdges s.W) nV < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list pIn s.inWords * Assn.list pW0 (l131SlicePtrs Q s.G.n s.G.m pBuf) * Assn.free (pBuf + 10) 8 *
    Assn.adj s.ov s.vv nV (wallVertVerts s.W) * Assn.adj s.ove s.vE nV (wallVertEdges s.W) *
    Assn.free (pBuf + 18 + l131SliceHSpace Q s.G.n s.G.m) (l131SliceVSpace Q s.G.n s.G.m)
  post := fun (s, pIn, pBuf, pW0) args ret =>
    let Q := wallStateHeight s.p s.σ
    let nH0 := Q * (2 * Q - 1); let nV := (s.H - 1) * (2 * s.H)
    let nV0 := (Q - 1) * (2 * Q); let capV := s.G.n + s.G.m + 2
    let W₀ : Wall s.G Q Q := s.W.properSubwallAt (wallStateHeight_odd s.p s.σ) (wallStateHeight_ge_three s.p s.σ) s.hH
    let dOV := pBuf + 18 + (nH0 + 1) + capV + (nH0 + 1) + s.G.m + Q * (2 * Q)
    let dVV := dOV + (nV0 + 1); let dOVE := dVV + capV; let dVE := dOVE + (nV0 + 1)
    ⌜args = [pIn, pBuf, pW0] ∧ ret = 0⌝ *
    Assn.list pIn s.inWords * Assn.list pW0 (l131SlicePtrs Q s.G.n s.G.m pBuf) *
    Assn.adj s.ov s.vv nV (wallVertVerts s.W) * Assn.adj s.ove s.vE nV (wallVertEdges s.W) *
    Assn.adj dOV dVV nV0 (wallVertVerts W₀) * Assn.adj dOVE dVE nV0 (wallVertEdges W₀)

def l131SliceCost (Q n m : ℕ) : ℕ :=
  1800 * (Q * Q) + 1600 * n + 2000 * m + 2000

def l131SliceWallToQSpec (w : ℕ) : Spec (L131SliceInput × ℕ × ℕ × ℕ) where
  pre := fun (s, pIn, pBuf, pW0) args =>
    let Q := wallStateHeight s.p s.σ
    let sz := l131SliceSpace Q s.G.n s.G.m
    ⌜args = [pIn, pBuf, pW0] ∧
      pIn + 20 < 2 ^ w ∧ pBuf + sz < 2 ^ w ∧ pW0 + 10 < 2 ^ w ∧
      s.g + s.G.encode.length < 2 ^ w ∧ s.H * (2 * s.H) + 2 * s.H < 2 ^ w ∧
      s.oh + s.H * (2 * s.H - 1) + 1 < 2 ^ w ∧
      s.vh + start (wallHorizVerts s.W) (s.H * (2 * s.H - 1)) < 2 ^ w ∧
      s.ov + (s.H - 1) * (2 * s.H) + 1 < 2 ^ w ∧
      s.vv + start (wallVertVerts s.W) ((s.H - 1) * (2 * s.H)) < 2 ^ w ∧
      s.ohe + s.H * (2 * s.H - 1) + 1 < 2 ^ w ∧
      s.hE + start (wallHorizEdges s.W) (s.H * (2 * s.H - 1)) < 2 ^ w ∧
      s.ove + (s.H - 1) * (2 * s.H) + 1 < 2 ^ w ∧
      s.vE + start (wallVertEdges s.W) ((s.H - 1) * (2 * s.H)) < 2 ^ w ∧
      s.bt + s.H * (2 * s.H) < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list pIn s.inWords * Assn.free pBuf sz * Assn.free pW0 10 * Assn.list s.g s.G.encode *
    wallReadAssn s.oh s.vh s.ohe s.hE s.ov s.vv s.ove s.vE s.bt s.H
      (wallHorizVerts s.W) (wallHorizEdges s.W) (wallVertVerts s.W) (wallVertEdges s.W)
      (wallBranchTable s.W)
  post := fun (s, pIn, pBuf, pW0) args ret =>
    let Q := wallStateHeight s.p s.σ
    let nH0 := Q * (2 * Q - 1); let nV0 := (Q - 1) * (2 * Q); let capV := s.G.n + s.G.m + 2
    let sz := l131SliceSpace Q s.G.n s.G.m
    let W₀ : Wall s.G Q Q := s.W.properSubwallAt
      (wallStateHeight_odd s.p s.σ) (wallStateHeight_ge_three s.p s.σ) s.hH
    let dOH := pBuf + 18; let dVH := dOH + (nH0 + 1); let dOHE := dVH + capV
    let dHE := dOHE + (nH0 + 1); let dBT := dHE + s.G.m
    let dOV := dBT + Q * (2 * Q); let dVV := dOV + (nV0 + 1)
    let dOVE := dVV + capV; let dVE := dOVE + (nV0 + 1)
    ⌜args = [pIn, pBuf, pW0] ∧ ret = pBuf + sz ∧
      dOH + nH0 + 1 < 2 ^ w ∧ dVH + start (wallHorizVerts W₀) nH0 < 2 ^ w ∧
      dOHE + nH0 + 1 < 2 ^ w ∧ dHE + start (wallHorizEdges W₀) nH0 < 2 ^ w ∧
      dOV + nV0 + 1 < 2 ^ w ∧ dVV + start (wallVertVerts W₀) nV0 < 2 ^ w ∧
      dOVE + nV0 + 1 < 2 ^ w ∧ dVE + start (wallVertEdges W₀) nV0 < 2 ^ w ∧
      dBT + Q * (2 * Q) < 2 ^ w⌝ *
    Assn.list pIn s.inWords *
    Assn.list pW0 [dOH, dVH, dOHE, dHE, dOV, dVV, dOVE, dVE, dBT, pBuf + sz] *
    Assn.list s.g s.G.encode *
    wallReadAssn s.oh s.vh s.ohe s.hE s.ov s.vv s.ove s.vE s.bt s.H
      (wallHorizVerts s.W) (wallHorizEdges s.W) (wallVertVerts s.W) (wallVertEdges s.W)
      (wallBranchTable s.W) *
    wallReadAssn dOH dVH dOHE dHE dOV dVV dOVE dVE dBT Q
      (wallHorizVerts W₀) (wallHorizEdges W₀) (wallVertVerts W₀) (wallVertEdges W₀)
      (wallBranchTable W₀)

end

public theorem l131SliceAlloc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131SliceAlloc) :
    Meets w p f ((l131SliceAllocSpec w).withCost fun _ _ => 250) := by
  sep_enter ⟨n, m, Q, pBuf, pW0⟩ with hQ2 hpB hpW0
  wr_set nH1 := Q * (2 * Q - 1) + 1
  wr_set nV1 := (Q - 1) * (2 * Q) + 1
  wr_set btL := Q * (2 * Q)
  wr_set capV := n + m + 2
  have hsp_eq : l131SliceSpace Q n m = 18 + nH1 + capV + nH1 + m + btL + nV1 + capV + nV1 + m := by
    dsimp only [l131SliceSpace, l131SliceHSpace, l131SliceVSpace, nH1, nV1, btL, capV]; wr_omega
  rw [hsp_eq] at hpB
  have hnH1_eq : Q * (Q + Q - 1) + 1 = nH1 := by dsimp only [nH1]; rw [show Q + Q = 2 * Q by wr_omega]
  have hnV1_eq : (Q - 1) * (Q + Q) + 1 = nV1 := by dsimp only [nV1]; rw [show Q + Q = 2 * Q by wr_omega]
  have hbtL_eq : Q * (Q + Q) = btL := by dsimp only [btL]; rw [show Q + Q = 2 * Q by wr_omega]
  have hQ_sum : Q + Q < 2 ^ w := by
    have : Q + Q ≤ btL := by dsimp only [btL]; wr_nlinarith
    wr_omega
  have hQ_nH : Q * (Q + Q - 1) < 2 ^ w := by wr_omega
  have hQ_nV : (Q - 1) * (Q + Q) < 2 ^ w := by wr_omega
  sep_apply (show Assn.free pW0 10 =
      Assn.list pW0 (List.replicate 5 0) * Assn.list (pW0 + 5) (List.replicate 5 0) by
    have := free_split_p1 pW0 5 5; simpa [Assn.free] using this)
  sep_step; subst nH1_1; rw [hnH1_eq]
  sep_step; subst nV1_1; rw [hnV1_eq]
  sep_step; subst btL_1; rw [hbtL_eq]
  sep_step; (try subst capV_1)
  sep_step
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step
  have hjoin : Assn.list pW0
        [pBuf + 18, pBuf + 18 + nH1, pBuf + 18 + nH1 + capV, pBuf + 18 + nH1 + capV + nH1,
         pBuf + 18 + nH1 + capV + nH1 + m + btL] *
      Assn.list (pW0 + 5)
        [pBuf + 18 + nH1 + capV + nH1 + m + btL + nV1,
         pBuf + 18 + nH1 + capV + nH1 + m + btL + nV1 + capV,
         pBuf + 18 + nH1 + capV + nH1 + m + btL + nV1 + capV + nV1,
         pBuf + 18 + nH1 + capV + nH1 + m,
         pBuf + 18 + nH1 + capV + nH1 + m + btL + nV1 + capV + nV1 + m] =
      Assn.list pW0 (l131SlicePtrs Q n m pBuf) := by
    rw [show pW0 + 5 = pW0 + ([pBuf + 18, pBuf + 18 + nH1, pBuf + 18 + nH1 + capV,
        pBuf + 18 + nH1 + capV + nH1, pBuf + 18 + nH1 + capV + nH1 + m + btL] : List ℕ).length from rfl,
      ← Assn.list_append]; rfl
  sep_apply hjoin
  sep_step

public theorem l131FillSliceH_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131FillSliceH) :
    Meets w p f ((l131FillSliceHSpec w).withCost fun _ _ => 220) := by
  sep_enter ⟨s, pIn, pBuf, pW0⟩ with hpIn hpBuf hpW0
  wr_set h := 6 * s.σ + 21; wr_set Q := wallStateHeight s.p s.σ
  wr_set nH0 := Q * (2 * Q - 1); wr_set capV := s.G.n + s.G.m + 2
  wr_set dOH := pBuf + 18; wr_set dVH := dOH + (nH0 + 1); wr_set dOHE := dVH + capV
  wr_set dHE := dOHE + (nH0 + 1); wr_set dBT := dHE + s.G.m
  wr_set dOV := dBT + Q * (2 * Q); wr_set dVV := dOV + ((Q - 1) * (2 * Q) + 1)
  wr_set dOVE := dVV + capV; wr_set dVE := dOVE + ((Q - 1) * (2 * Q) + 1)
  have hW_eq : s.inWords =
      [s.g, s.p, s.σ, s.H, Q, claim13AT s.p, claim13AStep s.p h, claim13AJ0 s.p h,
       GM13.theorem_9_3_boundK s.p, GM13.theorem_7_7_boundL s.p,
       s.oh, s.vh, s.ov, s.vv, s.ohe, s.hE, s.ove, s.vE, s.bt, s.pBase] := rfl
  have hP_eq : l131SlicePtrs Q s.G.n s.G.m pBuf = [dOH, dVH, dOHE, dHE, dOV, dVV, dOVE, dVE, dBT, dVE + s.G.m] := rfl
  sep_apply (congrArg (Assn.list pIn) hW_eq)
  sep_apply (congrArg (Assn.list pW0) hP_eq)
  sep_apply (show Assn.free pBuf 10 =
      Assn.list pBuf (List.replicate 5 0) * Assn.list (pBuf + 5) (List.replicate 5 0) by
    have := free_split_p1 pBuf 5 5; simpa [Assn.free] using this)
  sep_step
  sep_step; (try subst a); sep_step; sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step; sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step; sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step; sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_apply (congrArg (Assn.list pIn) hW_eq.symm)
  sep_apply (congrArg (Assn.list pW0) hP_eq.symm)
  sep_step

public theorem l131SliceH_meets {w : ℕ} {p : Program} {f fillHP sliceHP : ℕ}
    (hp : p.procs[f]? = some (l131SliceH fillHP sliceHP))
    (hF : Meets w p fillHP ((l131FillSliceHSpec w).withCost fun _ _ => 220))
    (hSH : Meets w p sliceHP ((sliceWallHorizSpec w).withCost fun s _ => sliceWallHorizCost s)) :
    Meets w p f ((l131SliceHSpec w).withCost fun (s, _, _, _) _ =>
      1000 * (wallStateHeight s.p s.σ * wallStateHeight s.p s.σ) + 800 * s.G.n + 1000 * s.G.m + 800) := by
  sep_enter ⟨s, pIn, pBuf, pW0⟩ with hpIn hpBuf hpW0 hHfit h1 h2 h3 h4 h5 hw4
  wr_set h := 6 * s.σ + 21; wr_set Q := wallStateHeight s.p s.σ
  have hQodd := wallStateHeight_odd s.p s.σ; have hQ3 := wallStateHeight_ge_three s.p s.σ
  have hQH : Q ≤ s.H := s.hH
  let W₀ : Wall s.G Q Q := s.W.properSubwallAt hQodd hQ3 s.hH
  wr_set nH0 := Q * (2 * Q - 1); wr_set capV := s.G.n + s.G.m + 2
  wr_set dOH := pBuf + 18; wr_set dVH := dOH + (nH0 + 1); wr_set dOHE := dVH + capV
  wr_set dHE := dOHE + (nH0 + 1); wr_set dBT := dHE + s.G.m
  have hd_le : dBT + Q * (2 * Q) ≤ pBuf + l131SliceSpace Q s.G.n s.G.m := by
    dsimp only [dBT, dHE, dOHE, dVH, dOH, l131SliceSpace, l131SliceHSpace, l131SliceVSpace, nH0, capV]; wr_omega
  have hspH : Assn.free (pBuf + 18) (l131SliceHSpace Q s.G.n s.G.m) =
      Assn.free dOH (nH0 + 1) * Assn.free dVH capV * Assn.free dOHE (nH0 + 1) *
      Assn.free dHE s.G.m * Assn.free dBT (Q * (2 * Q)) := by
    have hsplit : ∀ a b c, Assn.free a (b + c) = Assn.free a b * Assn.free (a + b) c := free_split_p1
    rw [show l131SliceHSpace Q s.G.n s.G.m = (nH0 + 1) + (capV + ((nH0 + 1) + (s.G.m + Q * (2 * Q)))) by
      dsimp only [l131SliceHSpace, nH0, capV]; wr_omega]
    simp only [hsplit, mul_assoc]; rfl
  sep_apply hspH
  have hW_eq : s.inWords =
      [s.g, s.p, s.σ, s.H, Q, claim13AT s.p, claim13AStep s.p h, claim13AJ0 s.p h,
       GM13.theorem_9_3_boundK s.p, GM13.theorem_7_7_boundL s.p,
       s.oh, s.vh, s.ov, s.vv, s.ohe, s.hE, s.ove, s.vE, s.bt, s.pBase] := rfl
  sep_apply (congrArg (Assn.list pIn) hW_eq)
  sep_step; (try subst H); sep_step; (try subst Q_1)
  sep_apply (congrArg (Assn.list pIn) hW_eq.symm)
  sep_step from (s, pIn, pBuf, pW0)
  sep_step
  have hHV_eq := sliceGridFn_horizVerts hQodd hQ3 s.hH s.W
  have hHE_eq := sliceGridFn_horizEdges hQodd hQ3 s.hH s.W
  have hBT_eq := sliceBtList_eq_wallBranchTable hQodd hQ3 s.hH s.W
  have hstHV := start_congr_p1 hHV_eq
  have hstHE := start_congr_p1 hHE_eq
  have hcapHV : start (sliceGridFn (wallHorizVerts s.W) Q (2 * s.H - 1) (2 * Q - 1) 1 1) nH0 ≤ capV := by
    rw [hstHV]; exact le_trans (start_wallHorizVerts_le s.hG (by wr_omega) W₀) (by dsimp only [capV]; wr_omega)
  have hcapHE : start (sliceGridFn (wallHorizEdges s.W) Q (2 * s.H - 1) (2 * Q - 1) 1 1) nH0 ≤ s.G.m := by
    rw [hstHE]; exact start_wallHorizEdges_le s.hG (by wr_omega) W₀
  have hbtL : (wallBranchTable s.W).length = s.H * (2 * s.H) := wallBranchTable_length s.W
  have hcapHV' : start (SliceHorizInput.gHV0 ⟨wallHorizVerts s.W, wallHorizEdges s.W, wallBranchTable s.W,
      s.H, Q, capV, s.G.m, s.oh, s.vh, s.ohe, s.hE, s.bt, dOH, dVH, dOHE, dHE, dBT⟩)
      (Q * (2 * Q - 1)) ≤ capV := hcapHV
  have hcapHE' : start (SliceHorizInput.gHE0 ⟨wallHorizVerts s.W, wallHorizEdges s.W, wallBranchTable s.W,
      s.H, Q, capV, s.G.m, s.oh, s.vh, s.ohe, s.hE, s.bt, dOH, dVH, dOHE, dHE, dBT⟩)
      (Q * (2 * Q - 1)) ≤ s.G.m := hcapHE
  sep_step from (⟨wallHorizVerts s.W, wallHorizEdges s.W, wallBranchTable s.W, s.H, Q,
    capV, s.G.m, s.oh, s.vh, s.ohe, s.hE, s.bt, dOH, dVH, dOHE, dHE, dBT⟩ : SliceHorizInput)
  sep_apply (show Assn.adj dOH dVH nH0 (SliceHorizInput.gHV0 ⟨wallHorizVerts s.W, wallHorizEdges s.W,
      wallBranchTable s.W, s.H, Q, capV, s.G.m, s.oh, s.vh, s.ohe, s.hE, s.bt, dOH, dVH, dOHE, dHE, dBT⟩) =
      Assn.adj dOH dVH nH0 (wallHorizVerts W₀) from adj_congr hHV_eq)
  sep_apply (show Assn.adj dOHE dHE nH0 (SliceHorizInput.gHE0 ⟨wallHorizVerts s.W, wallHorizEdges s.W,
      wallBranchTable s.W, s.H, Q, capV, s.G.m, s.oh, s.vh, s.ohe, s.hE, s.bt, dOH, dVH, dOHE, dHE, dBT⟩) =
      Assn.adj dOHE dHE nH0 (wallHorizEdges W₀) from adj_congr hHE_eq)
  sep_apply (congrArg (Assn.list dBT) hBT_eq)
  sep_step
  · dsimp only [sliceWallHorizCost, sliceGridCsrCost, sliceWallBtCost, SliceHorizInput.gHV0, SliceHorizInput.gHE0]
    have hQ2 : Q * (2 * Q - 1) ≤ 2 * (Q * Q) := by
      calc Q * (2 * Q - 1) ≤ Q * (2 * Q) := Nat.mul_le_mul_left Q (by wr_omega)
        _ = 2 * (Q * Q) := by ring
    have hQ5 : 21 * (2 * Q) * Q = 42 * (Q * Q) := by ring
    have hQ7 : Q ≤ Q * Q := Nat.le_mul_self Q
    dsimp only [nH0, capV] at hcapHV hcapHE; wr_omega

public theorem l131SliceV_meets {w : ℕ} {p : Program} {f sliceVP : ℕ}
    (hp : p.procs[f]? = some (l131SliceV sliceVP))
    (hSV : Meets w p sliceVP ((sliceWallVertSpec w).withCost fun s _ => sliceWallVertCost s)) :
    Meets w p f ((l131SliceVSpec w).withCost fun (s, _, _, _) _ =>
      800 * (wallStateHeight s.p s.σ * wallStateHeight s.p s.σ) + 800 * s.G.n + 1000 * s.G.m + 800) := by
  sep_enter ⟨⟨G, hG, pP, σ, H, hH, W, g, oh, vh, ov, vv, ohe, hE, ove, vE, bt, pBase⟩, pIn, pBuf, pW0⟩ with
    hpIn hpBuf hpW0 hHfit h1 h2 h3 h4 hw4
  wr_set h := 6 * σ + 21; wr_set Q := wallStateHeight pP σ
  have hQodd := wallStateHeight_odd pP σ; have hQ3 := wallStateHeight_ge_three pP σ
  let W₀ : Wall G Q Q := W.properSubwallAt hQodd hQ3 hH
  wr_set nH0 := Q * (2 * Q - 1); wr_set nV0 := (Q - 1) * (2 * Q); wr_set capV := G.n + G.m + 2
  wr_set dOH := pBuf + 18; wr_set dVH := dOH + (nH0 + 1); wr_set dOHE := dVH + capV
  wr_set dHE := dOHE + (nH0 + 1); wr_set dBT := dHE + G.m
  wr_set dOV := dBT + Q * (2 * Q); wr_set dVV := dOV + (nV0 + 1)
  wr_set dOVE := dVV + capV; wr_set dVE := dOVE + (nV0 + 1)
  have hW_eq : (L131SliceInput.mk G hG pP σ H hH W g oh vh ov vv ohe hE ove vE bt pBase).inWords =
      [g, pP, σ, H, Q, claim13AT pP, claim13AStep pP h, claim13AJ0 pP h,
       GM13.theorem_9_3_boundK pP, GM13.theorem_7_7_boundL pP,
       oh, vh, ov, vv, ohe, hE, ove, vE, bt, pBase] := rfl
  have hP_eq : l131SlicePtrs Q G.n G.m pBuf = [dOH, dVH, dOHE, dHE, dOV, dVV, dOVE, dVE, dBT, dVE + G.m] := rfl
  have hd_le : dVE + G.m = pBuf + l131SliceSpace Q G.n G.m := by
    dsimp only [dVE, dOVE, dVV, dOV, dBT, dHE, dOHE, dVH, dOH, l131SliceSpace, l131SliceHSpace, l131SliceVSpace, nH0, nV0, capV]; wr_omega
  have hspV : Assn.free (pBuf + 18 + l131SliceHSpace Q G.n G.m) (l131SliceVSpace Q G.n G.m) =
      Assn.free dOV (nV0 + 1) * Assn.free dVV capV * Assn.free dOVE (nV0 + 1) * Assn.free dVE G.m := by
    have hsplit : ∀ a b c, Assn.free a (b + c) = Assn.free a b * Assn.free (a + b) c := free_split_p1
    have hdov_eq : pBuf + 18 + l131SliceHSpace Q G.n G.m = dOV := by
      dsimp only [dOV, dBT, dHE, dOHE, dVH, dOH, l131SliceHSpace, nH0, capV]; wr_omega
    rw [hdov_eq, show l131SliceVSpace Q G.n G.m = (nV0 + 1) + (capV + ((nV0 + 1) + G.m)) by
      dsimp only [l131SliceVSpace, nV0, capV]; wr_omega]
    simp only [hsplit, mul_assoc]; rfl
  sep_apply hspV
  sep_apply (congrArg (Assn.list pIn) hW_eq)
  sep_apply (congrArg (Assn.list pW0) hP_eq)
  sep_apply (show Assn.free (pBuf + 10) 8 =
      Assn.list (pBuf + 10) (List.replicate 4 0) * Assn.list (pBuf + 14) (List.replicate 4 0) by
    have := free_split_p1 (pBuf + 10) 4 4; simpa [Nat.add_assoc, Assn.free] using this)
  sep_step; (try subst H_1); sep_step; (try subst Q_1)
  sep_step; sep_step
  sep_step; (try subst a); sep_step; sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step; sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step; sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step; sep_step; (try subst a); sep_step
  have hVV_eq := sliceGridFn_vertVerts hQodd hQ3 hH W
  have hVE_eq := sliceGridFn_vertEdges hQodd hQ3 hH W
  have hstVV := start_congr_p1 hVV_eq
  have hstVE := start_congr_p1 hVE_eq
  have hcapVV : start (sliceGridFn (wallVertVerts W) (Q - 1) (2 * H) (2 * Q) 0 0) nV0 ≤ capV := by
    rw [hstVV]; exact le_trans (start_wallVertVerts_le hG (by wr_omega) W₀) (by dsimp only [capV]; wr_omega)
  have hcapVE : start (sliceGridFn (wallVertEdges W) (Q - 1) (2 * H) (2 * Q) 0 0) nV0 ≤ G.m := by
    rw [hstVE]; exact start_wallVertEdges_le hG (by wr_omega) W₀
  have hcapVV' : start (SliceVertInput.gVV0 ⟨wallVertVerts W, wallVertEdges W, H, Q, capV, G.m,
      ov, vv, ove, vE, dOV, dVV, dOVE, dVE⟩) ((Q - 1) * (2 * Q)) ≤ capV := hcapVV
  have hcapVE' : start (SliceVertInput.gVE0 ⟨wallVertVerts W, wallVertEdges W, H, Q, capV, G.m,
      ov, vv, ove, vE, dOV, dVV, dOVE, dVE⟩) ((Q - 1) * (2 * Q)) ≤ G.m := hcapVE
  sep_step from (⟨wallVertVerts W, wallVertEdges W, H, Q, capV, G.m,
    ov, vv, ove, vE, dOV, dVV, dOVE, dVE⟩ : SliceVertInput)
  sep_apply (show Assn.adj dOV dVV nV0 (SliceVertInput.gVV0 ⟨wallVertVerts W, wallVertEdges W, H, Q, capV, G.m,
      ov, vv, ove, vE, dOV, dVV, dOVE, dVE⟩) = Assn.adj dOV dVV nV0 (wallVertVerts W₀) from adj_congr hVV_eq)
  sep_apply (show Assn.adj dOVE dVE nV0 (SliceVertInput.gVE0 ⟨wallVertVerts W, wallVertEdges W, H, Q, capV, G.m,
      ov, vv, ove, vE, dOV, dVV, dOVE, dVE⟩) = Assn.adj dOVE dVE nV0 (wallVertEdges W₀) from adj_congr hVE_eq)
  sep_apply (congrArg (Assn.list pIn) hW_eq.symm)
  sep_apply (congrArg (Assn.list pW0) hP_eq.symm)
  sep_step
  · dsimp only [sliceWallVertCost, sliceGridCsrCost, SliceVertInput.gVV0, SliceVertInput.gVE0]
    have hQ3' : (Q - 1) * (2 * Q) ≤ 2 * (Q * Q) := by
      calc (Q - 1) * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
        _ = 2 * (Q * Q) := by ring
    dsimp only [nV0, capV] at hcapVV hcapVE; wr_omega

public theorem l131SliceWallToQ_meets {w : ℕ} {p : Program} {f allocP sliceHDrvP sliceVDrvP : ℕ}
    (hp : p.procs[f]? = some (l131SliceWallToQ allocP sliceHDrvP sliceVDrvP))
    (hAl : Meets w p allocP ((l131SliceAllocSpec w).withCost fun _ _ => 250))
    (hSH : Meets w p sliceHDrvP ((l131SliceHSpec w).withCost fun (s, _, _, _) _ =>
      1000 * (wallStateHeight s.p s.σ * wallStateHeight s.p s.σ) + 800 * s.G.n + 1000 * s.G.m + 800))
    (hSV : Meets w p sliceVDrvP ((l131SliceVSpec w).withCost fun (s, _, _, _) _ =>
      800 * (wallStateHeight s.p s.σ * wallStateHeight s.p s.σ) + 800 * s.G.n + 1000 * s.G.m + 800)) :
    Meets w p f ((l131SliceWallToQSpec w).withCost fun (s, _, _, _) _ =>
      l131SliceCost (wallStateHeight s.p s.σ) s.G.n s.G.m) := by
  sep_enter ⟨s, pIn, pBuf, pW0⟩ with hpIn hpBuf hpW0 hg hHfit h1 h2 h3 h4 h5 h6 h7 h8 h9 hw4
  dsimp only [l131SliceCost] at *
  wr_set Q := wallStateHeight s.p s.σ
  wr_set nH0 := Q * (2 * Q - 1); wr_set nV0 := (Q - 1) * (2 * Q); wr_set capV := s.G.n + s.G.m + 2
  wr_set sz := l131SliceSpace Q s.G.n s.G.m
  let W₀ : Wall s.G Q Q := s.W.properSubwallAt (wallStateHeight_odd s.p s.σ) (wallStateHeight_ge_three s.p s.σ) s.hH
  have hQ3 := wallStateHeight_ge_three s.p s.σ
  have hGL : 2 ≤ s.G.encode.length := by simp [Graph.encode, encPairs]
  have hG0 : s.G.encode[0]'(by wr_omega) = s.G.n := by simp [Graph.encode]
  have hG1 : s.G.encode[1]'(by wr_omega) = s.G.m := by simp [Graph.encode, encPairs, Graph.m]
  have hWords : s.inWords =
      [s.g, s.p, s.σ, s.H, Q, claim13AT s.p, claim13AStep s.p (6 * s.σ + 21), claim13AJ0 s.p (6 * s.σ + 21),
       GM13.theorem_9_3_boundK s.p, GM13.theorem_7_7_boundL s.p,
       s.oh, s.vh, s.ov, s.vv, s.ohe, s.hE, s.ove, s.vE, s.bt, s.pBase] := rfl
  sep_apply (congrArg (Assn.list pIn) hWords)
  sep_step; (try subst g); sep_step; (try subst Q_1)
  sep_step; subst n; rw [hG0]
  sep_step; subst m; rw [hG1]
  sep_apply (congrArg (Assn.list pIn) hWords.symm)
  sep_step from (s.G.n, s.G.m, Q, pBuf, pW0)
  (try subst pNext)
  have hsp : Assn.free pBuf sz =
      Assn.free pBuf 10 * Assn.free (pBuf + 10) 8 *
      Assn.free (pBuf + 18) (l131SliceHSpace Q s.G.n s.G.m) *
      Assn.free (pBuf + 18 + l131SliceHSpace Q s.G.n s.G.m) (l131SliceVSpace Q s.G.n s.G.m) := by
    have hsplit : ∀ a b c, Assn.free a (b + c) = Assn.free a b * Assn.free (a + b) c := free_split_p1
    rw [show sz = 10 + (8 + (l131SliceHSpace Q s.G.n s.G.m + l131SliceVSpace Q s.G.n s.G.m)) by
      dsimp only [sz, l131SliceSpace]; wr_omega]
    simp only [hsplit, mul_assoc]
  have hwra : wallReadAssn s.oh s.vh s.ohe s.hE s.ov s.vv s.ove s.vE s.bt s.H
      (wallHorizVerts s.W) (wallHorizEdges s.W) (wallVertVerts s.W) (wallVertEdges s.W) (wallBranchTable s.W) =
      Assn.adj s.oh s.vh (s.H * (2 * s.H - 1)) (wallHorizVerts s.W) *
      Assn.adj s.ohe s.hE (s.H * (2 * s.H - 1)) (wallHorizEdges s.W) *
      Assn.adj s.ov s.vv ((s.H - 1) * (2 * s.H)) (wallVertVerts s.W) *
      Assn.adj s.ove s.vE ((s.H - 1) * (2 * s.H)) (wallVertEdges s.W) *
      Assn.list s.bt (wallBranchTable s.W) := rfl
  sep_apply hsp; sep_apply hwra
  sep_step from (s, pIn, pBuf, pW0)
  sep_step from (s, pIn, pBuf, pW0)
  sep_apply hwra.symm
  let dOH := pBuf + 18; let dVH := dOH + (nH0 + 1); let dOHE := dVH + capV
  let dHE := dOHE + (nH0 + 1); let dBT := dHE + s.G.m
  let dOV := dBT + Q * (2 * Q); let dVV := dOV + (nV0 + 1)
  let dOVE := dVV + capV; let dVE := dOVE + (nV0 + 1)
  have hwra0 : Assn.adj dOH dVH nH0 (wallHorizVerts W₀) * Assn.adj dOHE dHE nH0 (wallHorizEdges W₀) *
      Assn.adj dOV dVV nV0 (wallVertVerts W₀) * Assn.adj dOVE dVE nV0 (wallVertEdges W₀) *
      Assn.list dBT (wallBranchTable W₀) =
      wallReadAssn dOH dVH dOHE dHE dOV dVV dOVE dVE dBT Q
        (wallHorizVerts W₀) (wallHorizEdges W₀) (wallVertVerts W₀) (wallVertEdges W₀) (wallBranchTable W₀) := rfl
  sep_apply hwra0
  have hd_end : dVE + s.G.m = pBuf + sz := by
    dsimp only [dVE, dOVE, dVV, dOV, dBT, dHE, dOHE, dVH, dOH, sz, l131SliceSpace, l131SliceHSpace, l131SliceVSpace, nH0, nV0, capV]; wr_omega
  have hP_eq : l131SlicePtrs Q s.G.n s.G.m pBuf = [dOH, dVH, dOHE, dHE, dOV, dVV, dOVE, dVE, dBT, pBuf + sz] := by
    rw [← hd_end]; rfl
  sep_apply (congrArg (Assn.list pW0) hP_eq)
  have hcapHV : start (wallHorizVerts W₀) nH0 ≤ capV :=
    le_trans (start_wallHorizVerts_le s.hG (by wr_omega) W₀) (by dsimp only [capV]; wr_omega)
  have hcapHE : start (wallHorizEdges W₀) nH0 ≤ s.G.m := start_wallHorizEdges_le s.hG (by wr_omega) W₀
  have hcapVV : start (wallVertVerts W₀) nV0 ≤ capV :=
    le_trans (start_wallVertVerts_le s.hG (by wr_omega) W₀) (by dsimp only [capV]; wr_omega)
  have hcapVE : start (wallVertEdges W₀) nV0 ≤ s.G.m := start_wallVertEdges_le s.hG (by wr_omega) W₀
  have hbound : dOH + nH0 + 1 < 2 ^ w ∧ dVH + start (wallHorizVerts W₀) nH0 < 2 ^ w ∧
      dOHE + nH0 + 1 < 2 ^ w ∧ dHE + start (wallHorizEdges W₀) nH0 < 2 ^ w ∧
      dOV + nV0 + 1 < 2 ^ w ∧ dVV + start (wallVertVerts W₀) nV0 < 2 ^ w ∧
      dOVE + nV0 + 1 < 2 ^ w ∧ dVE + start (wallVertEdges W₀) nV0 < 2 ^ w ∧
      dBT + Q * (2 * Q) < 2 ^ w := by
    dsimp only [dVE, dOVE, dVV, dOV, dBT, dHE, dOHE, dVH, dOH] at hd_end ⊢; wr_omega
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := hbound
  sep_step

  · dsimp only [Q]; wr_omega

end MinorDecomp.Wall

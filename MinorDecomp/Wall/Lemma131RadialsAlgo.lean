module

public import MinorDecomp.Wall.Lemma131RingsAlgo
public import MinorDecomp.Wall.Lemma131WallRadial
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Orthogonal Radial Extraction and Marked-Row Encoder for Lemma 13.1

This file supplies the deterministic parameter-linear Word-RAM procedures that extract and encode
the `σ` orthogonal radial paths `P_work` and the `3 * σ + 4` marked exterior wall rows `rows` for
**Lemma 13.1** (`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

- `fillIdArr`: fills `dst[0 .. n - 1]` with `0, 1, …, n - 1` (`List.range n`) in `O(n + 1)` time.
- `readRowFromDesc`: unpacks the `WallDesc` header at `wDesc` and calls `readRowLeft` for row
  `rInt + rowOff` from `jInt + jHiOff` down to `jInt + jLoOff`.
- `buildOneRadial` / `buildAllRadials`: for `k = 0 .. σ - 1`, reads row `2 * σ + 6 - k` of `B`
  between columns `2 * σ + 13` and `2`, trims to `[a .. b]` (`Ω_work` to `Ω_e`), remaps through
  `(vToWork, eToWork)`, writes `Path.encode`, and clears scratch buffers, emitting
  `Transaction.encode ⟨radials⟩` in `O(σ * (G.n + G.m) + 1)` time.
- `emitMarkedRows`: writes `encList (fun m : Fin (3 * σ + 4) => r₀ + (σ + 7) + m.1)` in `O(σ + 1)`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-! ## 1. `fillIdArr`: Write `List.range n` into a free array -/

@[expose] public section

/-- Fill `dst[0 .. n - 1]` with `0, 1, …, n - 1`. -/
wram_def fillIdArr (dst, n) {
  for i in 0 .. n {
    mem[dst + i] := i
  }
  return 0
}

def fillIdArrSpec (w : ℕ) : Spec ℕ where
  pre := fun n args =>
    ⨆ p : ℕ, ⌜args = [p, n] ∧ p + n < 2 ^ w⌝ * Assn.free p n
  post := fun n args ret =>
    ⨆ p : ℕ, ⌜args = [p, n] ∧ ret = 0⌝ * Assn.list p (List.range n)

def fillIdArrCost (n : ℕ) : ℕ := 35 * n + 25

end

private lemma list_set_pref_rad {D pref : List ℕ} {i v : ℕ}
    (hi : pref.length = i) (hlt : i < D.length) :
    (pref ++ D.drop i).set i v = (pref ++ [v]) ++ D.drop (i + 1) := by
  subst hi
  rw [List.set_append, ite_eq_right (by wr_omega), Nat.sub_self, List.append_assoc, List.singleton_append]
  congr 1; rw [← List.cons_getElem_drop_succ (h := hlt), List.set_cons_zero]

public theorem fillIdArr_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some fillIdArr) :
    Meets w p f ((fillIdArrSpec w).withCost fun n _ => fillIdArrCost n) := by
  sep_enter n with hfit
  dsimp only [fillIdArrCost]
  let D := List.replicate n 0
  have hDlen : D.length = n := List.length_replicate
  have hinit : Assn.free p_1 n = Assn.list p_1 (List.range 0 ++ D.drop 0) := by simp [Assn.free, D]
  sep_apply hinit
  sep_for (fun i =>
    ⟨[p_1, n, i], i ≤ n, 20 * (n - i) + 12,
     [Assn.list p_1 (List.range i ++ D.drop i)]⟩)
  · have hi : i < n := by wr_omega
    have hcur_l : (List.range i ++ D.drop i).length = n := by simp [hDlen]; wr_omega
    have hset : (List.range i ++ D.drop i).set i i = List.range (i + 1) ++ D.drop (i + 1) := by
      have h1 := list_set_pref_rad (D := D) (pref := List.range i) (i := i) (v := i)
        (by simp) (by rw [hDlen]; wr_omega)
      rw [h1, List.range_succ]
    sep_step
  · have hfin : List.range n ++ D.drop n = List.range n := by simp [D]
    rw [hfin]; sep_step

/-! ## 2. `readRowFromDesc`, `buildOneRadial`, and `buildAllRadials` -/

@[expose] public section

/-- Irreducible raw vertex list of leftward row subpath `rowOff` from `jHiOff` down to `jLoOff`. -/
irreducible_def radialRawVs (d : WallDesc) (rowOff jHiOff jLoOff : ℕ) : List ℕ :=
  let steps := (d.jInt + jHiOff) - (d.jInt + jLoOff)
  rowLeftSegV d.gHV d.bt d.Q (d.rInt + rowOff) (d.jInt + jHiOff) steps ++
    [d.bt.getD ((d.rInt + rowOff) * (2 * d.Q) + (d.jInt + jLoOff)) 0]

/-- Irreducible raw edge list of leftward row subpath `rowOff` from `jHiOff` down to `jLoOff`. -/
irreducible_def radialRawEs (d : WallDesc) (eMap : List ℕ) (rowOff jHiOff jLoOff : ℕ) : List ℕ :=
  let steps := (d.jInt + jHiOff) - (d.jInt + jLoOff)
  rowLeftSegE d.gHV d.gHE d.bt eMap d.Q (d.rInt + rowOff) (d.jInt + jHiOff) steps

/-- Irreducible trimmed & remapped working-cylinder radial path for row `rowOff`. -/
irreducible_def radialTrimmedPath (d : WallDesc) (idE onW onE vToWork eToWork : List ℕ)
    (rowOff sigma : ℕ) : Path :=
  let qV := radialRawVs d rowOff (2 * sigma + 13) 2
  let qE := radialRawEs d idE rowOff (2 * sigma + 13) 2
  trimmedRemappedPath qV qE onW onE vToWork eToWork qE.length

/-- Unpack `wDesc` and invoke `readRowLeft` on row `rInt + rowOff`, columns `jInt + jHiOff` down
to `jInt + jLoOff`. -/
wram_def readRowFromDesc (readRowP : ℕ) (wDesc, rowOff, jHiOff, jLoOff, pEM, pDV, pDE) {
  oh := mem[wDesc + 0]; vh := mem[wDesc + 1]
  ohe := mem[wDesc + 2]; hE := mem[wDesc + 3]
  bt := mem[wDesc + 8]; Q := mem[wDesc + 9]
  rInt := mem[wDesc + 10]; jInt := mem[wDesc + 11]
  res := readRowP(oh, vh, ohe, hE, bt, Q, rInt + rowOff, jInt + jHiOff, jInt + jLoOff, pEM, pDV, pDE)
  return res
}

structure ReadRowDescInput where
  pWD : ℕ
  d : WallDesc
  (rowOff jHiOff jLoOff : ℕ)
  eMap : List ℕ
  cap : ℕ

def ReadRowDescInput.RowValid (s : ReadRowDescInput) : Prop :=
  let row := s.d.rInt + s.rowOff
  let jHi := s.d.jInt + s.jHiOff
  let jLo := s.d.jInt + s.jLoOff
  row < s.d.Q ∧ jLo ≤ jHi ∧ jHi < 2 * s.d.Q ∧
  ∀ k < jHi - jLo,
    let eI := row * (2 * s.d.Q - 1) + (jHi - k - 1)
    (s.d.gHV eI).length = (s.d.gHE eI).length + 1 ∧
    ∀ t (ht : t < (s.d.gHE eI).length), (s.d.gHE eI)[t]'ht < s.eMap.length

def readRowFromDescSpec (w : ℕ) : Spec ReadRowDescInput where
  pre := fun s args =>
    let tot := (radialRawEs s.d s.eMap s.rowOff s.jHiOff s.jLoOff).length
    ⨆ (pEM : ℕ) (pDV : ℕ) (pDE : ℕ),
      ⌜args = [s.pWD, s.rowOff, s.jHiOff, s.jLoOff, pEM, pDV, pDE] ∧
        s.d.Fits w ∧ s.pWD + 13 < 2 ^ w ∧
        s.RowValid ∧ tot + 1 ≤ s.cap ∧
        pEM + s.eMap.length < 2 ^ w ∧ pDV + s.cap < 2 ^ w ∧ pDE + s.cap < 2 ^ w⌝ *
      s.d.assn s.pWD * Assn.list pEM s.eMap * Assn.free pDV s.cap * Assn.free pDE s.cap
  post := fun s args ret =>
    let vs := radialRawVs s.d s.rowOff s.jHiOff s.jLoOff
    let es := radialRawEs s.d s.eMap s.rowOff s.jHiOff s.jLoOff
    ⨆ (pEM : ℕ) (pDV : ℕ) (pDE : ℕ),
      ⌜args = [s.pWD, s.rowOff, s.jHiOff, s.jLoOff, pEM, pDV, pDE] ∧ ret = es.length⌝ *
      s.d.assn s.pWD * Assn.list pEM s.eMap *
      Assn.list pDV vs * Assn.free (pDV + vs.length) (s.cap - vs.length) *
      Assn.list pDE es * Assn.free (pDE + es.length) (s.cap - es.length)

def readRowFromDescCost (steps tot : ℕ) : ℕ :=
  readRowLeftCost steps tot + 100

end

public theorem readRowFromDesc_meets {w : ℕ} {p : Program} {f readRowP : ℕ} (_hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (readRowFromDesc readRowP))
    (hRR : Meets w p readRowP ((readRowLeftSpec w).withCost fun x _ =>
      readRowLeftCost (x.2.2.2.2.2.1 - x.2.2.2.2.2.2.1)
        (rowLeftSegE x.1 x.2.1 x.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.1 x.2.2.2.2.1
          x.2.2.2.2.2.1 (x.2.2.2.2.2.1 - x.2.2.2.2.2.2.1)).length)) :
    Meets w p f ((readRowFromDescSpec w).withCost fun s _ =>
      readRowFromDescCost (s.jHiOff - s.jLoOff)
        (radialRawEs s.d s.eMap s.rowOff s.jHiOff s.jLoOff).length) := by
  sep_enter s with hFits hpWD hRV hcap hpEM hpDV hpDE
  rcases s with ⟨pWD, d, rowOff, jHiOff, jLoOff, eMap, cap⟩
  rcases d with ⟨pOH, pVH, pOHE, pHE, pOV, pVV, pOVE, pVE, pBT, Q, rInt, jInt, h, gHV, gHE, gVV, gVE, bt⟩
  rcases hFits with ⟨hQ2, hbtl, hhfit, hpOH, hpVH, hpOHE, hpHE, hpOV, hpVV, hpOVE, hpVE, hpBT⟩
  rcases hRV with ⟨hrow, hjle, hjHi, hValid⟩
  dsimp only [readRowFromDescCost] at *
  let d0 : WallDesc := ⟨pOH, pVH, pOHE, pHE, pOV, pVV, pOVE, pVE, pBT, Q, rInt, jInt, h, gHV, gHE, gVV, gVE, bt⟩
  have hunp : d0.assn pWD =
      Assn.list pWD [pOH, pVH, pOHE, pHE, pOV, pVV, pOVE, pVE, pBT, Q, rInt, jInt, h] *
      Assn.adj pOH pVH (Q * (2 * Q - 1)) gHV * Assn.adj pOHE pHE (Q * (2 * Q - 1)) gHE *
      Assn.adj pOV pVV ((Q - 1) * (2 * Q)) gVV * Assn.adj pOVE pVE ((Q - 1) * (2 * Q)) gVE *
      Assn.list pBT bt := by
    simp only [d0, WallDesc.assn, WallDesc.words, wallReadAssn, mul_assoc]
  have hrawV : rowLeftSegV gHV bt Q (rInt + rowOff) (jInt + jHiOff) ((jInt + jHiOff) - (jInt + jLoOff)) ++
      [bt.getD ((rInt + rowOff) * (2 * Q) + (jInt + jLoOff)) 0] =
      radialRawVs d0 rowOff jHiOff jLoOff := by rw [radialRawVs_def]
  have hrawE : rowLeftSegE gHV gHE bt eMap Q (rInt + rowOff) (jInt + jHiOff)
      ((jInt + jHiOff) - (jInt + jLoOff)) =
      radialRawEs d0 eMap rowOff jHiOff jLoOff := by rw [radialRawEs_def]
  have hsteps_eq : (jInt + jHiOff) - (jInt + jLoOff) = jHiOff - jLoOff := by wr_omega
  have h2Q_lt : 2 * Q < 2 ^ w := by
    have : 2 * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ hQ2; wr_omega
  have hcap' : (rowLeftSegE gHV gHE bt eMap Q (rInt + rowOff) (jInt + jHiOff)
      ((jInt + jHiOff) - (jInt + jLoOff))).length + 1 ≤ cap := by rw [hrawE]; exact hcap
  sep_apply hunp
  sep_step; try subst oh; sep_step; try subst vh
  sep_step; try subst ohe; sep_step; try subst hE
  sep_step; try subst bt_1; sep_step; try subst Q_1
  sep_step; try subst rInt_1; sep_step; try subst jInt_1
  sep_step from (gHV, gHE, bt, Q, rInt + rowOff, jInt + jHiOff, jInt + jLoOff, eMap, cap)
  try subst res
  rw [hrawV, hrawE]
  sep_apply hunp.symm
  dsimp only [d0]
  sep_step
  · dsimp only [readRowLeftCost, d0]; rw [hsteps_eq]; wr_omega

/-! ## 3. `buildOneRadial` and `buildAllRadials` -/

@[expose] public section

/-- Descriptor bundle for the four read-only radial-trimming arrays `(onW, onE, vToWork, eToWork)`. -/
structure RadMaps where
  (pOnW pOnE pVTW pETW : ℕ)
  (onW onE vToWork eToWork : List ℕ)

def RadMaps.words (m : RadMaps) : List ℕ :=
  [m.pOnW, m.pOnE, m.pVTW, m.pETW]

def RadMaps.Fits (w : ℕ) (m : RadMaps) : Prop :=
  m.pOnW + m.onW.length < 2 ^ w ∧ m.pOnE + m.onE.length < 2 ^ w ∧
  m.pVTW + m.vToWork.length < 2 ^ w ∧ m.pETW + m.eToWork.length < 2 ^ w

def RadMaps.assn (m : RadMaps) (pRM : ℕ) : Assn :=
  Assn.list pRM m.words * Assn.list m.pOnW m.onW * Assn.list m.pOnE m.onE *
  Assn.list m.pVTW m.vToWork * Assn.list m.pETW m.eToWork

/-- Read row `rowOff` of `wDesc` from `2 * sigma + 13` down to `2`, trim and remap it via
`radMaps` into `pOut + pos`, clear `(pDV, pDE)`, and return the new `pos`. -/
wram_def buildOneRadial (readDescP trimP zeroP : ℕ)
    (wDesc, rowOff, sigma, pIdE, pRM, pDV, pDE, pOut, pos) {
  jHiOff := sigma + sigma + 13
  qLen := readDescP(wDesc, rowOff, jHiOff, 2, pIdE, pDV, pDE)
  pOnW := mem[pRM + 0]; pOnE := mem[pRM + 1]
  pVTW := mem[pRM + 2]; pETW := mem[pRM + 3]
  nW := trimP(pDV, pDE, qLen, pOnW, pOnE, pVTW, pETW, pOut + pos)
  tmp := zeroP(pDV, qLen + 1)
  tmp := zeroP(pDE, qLen)
  return pos + nW
}

structure BuildRadialInput where
  pWD : ℕ
  d : WallDesc
  (rowOff sigma : ℕ)
  idE : List ℕ
  pRM : ℕ
  rm : RadMaps
  capV : ℕ
  pref : List ℕ
  rem : ℕ

def BuildRadialInput.Valid (s : BuildRadialInput) : Prop :=
  let qV := radialRawVs s.d s.rowOff (2 * s.sigma + 13) 2
  let qE := radialRawEs s.d s.idE s.rowOff (2 * s.sigma + 13) 2
  let a := lastHitPrefix qV s.rm.onW (qE.length + 1)
  let b := (firstHitPrefix qV s.rm.onE (qE.length + 1)).1
  (ReadRowDescInput.mk s.pWD s.d s.rowOff (2 * s.sigma + 13) 2 s.idE s.capV).RowValid ∧
  qE.length + 1 ≤ s.capV ∧
  a ≤ b ∧ b ≤ qE.length ∧
  (∀ t < qE.length + 1, qV.getD t 0 < s.rm.onW.length ∧ qV.getD t 0 < s.rm.onE.length ∧
    qV.getD t 0 < s.rm.vToWork.length) ∧
  (∀ t < qE.length, qE.getD t 0 < s.rm.eToWork.length)

def buildOneRadialSpec (w : ℕ) : Spec BuildRadialInput where
  pre := fun s args =>
    let P := radialTrimmedPath s.d s.idE s.rm.onW s.rm.onE s.rm.vToWork s.rm.eToWork s.rowOff s.sigma
    ⨆ (pIdE : ℕ) (pDV : ℕ) (pDE : ℕ) (pOut : ℕ),
      ⌜args = [s.pWD, s.rowOff, s.sigma, pIdE, s.pRM, pDV, pDE, pOut, s.pref.length] ∧
        s.d.Fits w ∧ s.pWD + 13 < 2 ^ w ∧
        s.rm.Fits w ∧ s.pRM + 4 < 2 ^ w ∧
        2 * s.sigma + 14 < 2 ^ w ∧
        s.Valid ∧ P.encode.length ≤ s.rem ∧
        pIdE + s.idE.length < 2 ^ w ∧ pDV + s.capV < 2 ^ w ∧ pDE + s.capV < 2 ^ w ∧
        pOut + s.pref.length + s.rem < 2 ^ w⌝ *
      s.d.assn s.pWD * Assn.list pIdE s.idE * s.rm.assn s.pRM *
      Assn.free pDV s.capV * Assn.free pDE s.capV *
      Assn.list pOut s.pref * Assn.free (pOut + s.pref.length) s.rem
  post := fun s args ret =>
    let P := radialTrimmedPath s.d s.idE s.rm.onW s.rm.onE s.rm.vToWork s.rm.eToWork s.rowOff s.sigma
    ⨆ (pIdE : ℕ) (pDV : ℕ) (pDE : ℕ) (pOut : ℕ),
      ⌜args = [s.pWD, s.rowOff, s.sigma, pIdE, s.pRM, pDV, pDE, pOut, s.pref.length] ∧
        ret = s.pref.length + P.encode.length⌝ *
      s.d.assn s.pWD * Assn.list pIdE s.idE * s.rm.assn s.pRM *
      Assn.free pDV s.capV * Assn.free pDE s.capV *
      Assn.list pOut (s.pref ++ P.encode) *
      Assn.free (pOut + (s.pref.length + P.encode.length)) (s.rem - P.encode.length)

def buildOneRadialCost (sigma qLen : ℕ) : ℕ :=
  440 * sigma + 410 * qLen + 3500

end

private lemma rowLeftSegV_length_eq {gHV gHE : ℕ → List ℕ} {bt eMap : List ℕ}
    {Q row jHi m : ℕ}
    (hValid : ∀ k < m,
      let eI := row * (2 * Q - 1) + (jHi - k - 1)
      (gHV eI).length = (gHE eI).length + 1 ∧
      ∀ t (ht : t < (gHE eI).length), (gHE eI)[t]'ht < eMap.length) :
    (rowLeftSegV gHV bt Q row jHi m).length = (rowLeftSegE gHV gHE bt eMap Q row jHi m).length := by
  induction m with
  | zero => simp [rowLeftSegV, rowLeftSegE]
  | succ k ih =>
    unfold rowLeftSegV rowLeftSegE at ih ⊢
    simp only [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
    rw [ih (fun j hj => hValid j (by wr_omega)), orientSegV_length (hValid k (by wr_omega)).1,
        orientSegE_length rfl]

public theorem buildOneRadial_meets {w : ℕ} {p : Program} {f readDescP trimP zeroP : ℕ}
    (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (buildOneRadial readDescP trimP zeroP))
    (hRD : Meets w p readDescP ((readRowFromDescSpec w).withCost fun s _ =>
      readRowFromDescCost (s.jHiOff - s.jLoOff)
        (radialRawEs s.d s.eMap s.rowOff s.jHiOff s.jLoOff).length))
    (hTr : Meets w p trimP ((trimRemapRowSpec w).withCost fun x _ => trimRemapRowCost x.2.2.1))
    (hZ : Meets w p zeroP ((zeroArrSpec w).withCost fun (len, _) _ => 40 * len + 35)) :
    Meets w p f ((buildOneRadialSpec w).withCost fun s _ =>
      buildOneRadialCost s.sigma (radialRawEs s.d s.idE s.rowOff (2 * s.sigma + 13) 2).length) := by
  sep_enter s with hFits hpWD hrmFits hpRM hsigW hVal hrem hpIdE hpDV hpDE hpOut
  rcases s with ⟨pWD, d, rowOff, sigma, idE, pRM, rm, capV, pref, rem⟩
  rcases rm with ⟨pOnW, pOnE, pVTW, pETW, onW, onE, vToWork, eToWork⟩
  rcases hrmFits with ⟨hpW, hpE, hpV, hpET⟩
  rcases hVal with ⟨hRV, hcapV, hab, hb, hVlt, hElt⟩
  dsimp only [buildOneRadialCost] at *
  let rm0 : RadMaps := ⟨pOnW, pOnE, pVTW, pETW, onW, onE, vToWork, eToWork⟩
  let qV := radialRawVs d rowOff (2 * sigma + 13) 2
  let qE := radialRawEs d idE rowOff (2 * sigma + 13) 2
  let P := radialTrimmedPath d idE onW onE vToWork eToWork rowOff sigma
  have hqE_le : qE.length + 1 ≤ capV := hcapV
  have hqV_len : qV.length = qE.length + 1 := by
    simp only [qV, qE, radialRawVs_def, radialRawEs_def, List.length_append, List.length_singleton]
    rw [rowLeftSegV_length_eq hRV.2.2.2]
  have hP_def : trimmedRemappedPath qV qE onW onE vToWork eToWork qE.length = P := by
    dsimp only [P]; rw [radialTrimmedPath_def]
  have hP_len : P.encode.length = 2 * ((firstHitPrefix qV onE (qE.length + 1)).1 -
      lastHitPrefix qV onW (qE.length + 1)) + 3 := by
    rw [← hP_def]; simp [trimmedRemappedPath, path_encode_length]; wr_omega
  have hP_le : 2 * ((firstHitPrefix qV onE (qE.length + 1)).1 -
      lastHitPrefix qV onW (qE.length + 1)) + 3 ≤ rem := by rw [← hP_len]; exact hrem
  have hpDE_qE : pDE + qE.length < 2 ^ w := by wr_omega
  have hrm_unp : rm0.assn pRM =
      Assn.list pRM [pOnW, pOnE, pVTW, pETW] * Assn.list pOnW onW * Assn.list pOnE onE *
      Assn.list pVTW vToWork * Assn.list pETW eToWork := by
    simp only [rm0, RadMaps.assn, RadMaps.words, mul_assoc]
  sep_step; (try subst jHiOff)
  rw [show sigma + sigma + 13 = 2 * sigma + 13 by wr_omega]
  sep_step from (⟨pWD, d, rowOff, 2 * sigma + 13, 2, idE, capV⟩ : ReadRowDescInput)
  try subst qLen
  sep_apply hrm_unp
  sep_step; try subst pOnW_1; sep_step; try subst pOnE_1
  sep_step; try subst pVTW_1; sep_step; try subst pETW_1
  sep_step from (qV, qE, qE.length, onW, onE, vToWork, eToWork, rem)
  try subst nW
  rw [hP_def]
  sep_apply hrm_unp.symm
  have hjoinOut : Assn.list pOut pref * Assn.list (pOut + pref.length) P.encode =
      Assn.list pOut (pref ++ P.encode) := (Assn.list_append pOut pref P.encode).symm
  sep_apply hjoinOut
  sep_step from (qE.length + 1, qV)
  have hfV : Assn.list pDV (List.replicate (qE.length + 1) 0) * Assn.free (pDV + qV.length) (capV - qV.length) =
      Assn.free pDV capV := by
    change Assn.free pDV (qE.length + 1) * Assn.free (pDV + qV.length) (capV - qV.length) = _
    rw [hqV_len, ← Assn.free_add', Nat.add_sub_of_le hqE_le]
  sep_apply hfV
  sep_step from (qE.length, qE)
  have hfE : Assn.list pDE (List.replicate qE.length 0) * Assn.free (pDE + qE.length) (capV - qE.length) =
      Assn.free pDE capV := by
    change Assn.free pDE qE.length * Assn.free (pDE + qE.length) (capV - qE.length) = _
    rw [← Assn.free_add', Nat.add_sub_of_le (by wr_omega)]
  sep_apply hfE
  rw [Nat.add_assoc pOut pref.length P.encode.length]
  sep_step
  · dsimp only [readRowFromDescCost, readRowLeftCost, trimRemapRowCost, qE]; wr_omega

@[expose] public section

/-- Write `Transaction.encode ⟨radials⟩` for the `σ` orthogonal working radial paths
(`k = 0 .. σ - 1`, rows `2 * σ + 6 - k` of `wDesc`). -/
wram_def buildAllRadials (buildOneP : ℕ) (wDesc, sigma, pIdE, pRM, pDV, pDE, pOut) {
  mem[pOut + 0] := sigma
  pos := 1
  for k in 0 .. sigma {
    rowOff := sigma + sigma + 6 - k
    pos := buildOneP(wDesc, rowOff, sigma, pIdE, pRM, pDV, pDE, pOut, pos)
    rowOff := 0
  }
  return pos
}

structure BuildAllRadialsInput where
  pWD : ℕ
  d : WallDesc
  sigma : ℕ
  idE : List ℕ
  pRM : ℕ
  rm : RadMaps
  (capV rem : ℕ)

def BuildAllRadialsInput.radials (s : BuildAllRadialsInput) (k : ℕ) : List Path :=
  (List.range k).map fun j =>
    radialTrimmedPath s.d s.idE s.rm.onW s.rm.onE s.rm.vToWork s.rm.eToWork (2 * s.sigma + 6 - j) s.sigma

def buildAllRadialsSpec (w : ℕ) : Spec BuildAllRadialsInput where
  pre := fun s args =>
    let enc := Transaction.encode ⟨s.radials s.sigma⟩
    ⨆ (pIdE : ℕ) (pDV : ℕ) (pDE : ℕ) (pOut : ℕ),
      ⌜args = [s.pWD, s.sigma, pIdE, s.pRM, pDV, pDE, pOut] ∧
        s.d.Fits w ∧ s.pWD + 13 < 2 ^ w ∧
        s.rm.Fits w ∧ s.pRM + 4 < 2 ^ w ∧
        2 * s.sigma + 14 < 2 ^ w ∧
        (∀ k < s.sigma, (BuildRadialInput.mk s.pWD s.d (2 * s.sigma + 6 - k) s.sigma s.idE
          s.pRM s.rm s.capV [] 0).Valid) ∧
        enc.length ≤ s.rem ∧
        pIdE + s.idE.length < 2 ^ w ∧ pDV + s.capV < 2 ^ w ∧ pDE + s.capV < 2 ^ w ∧
        pOut + s.rem < 2 ^ w⌝ *
      s.d.assn s.pWD * Assn.list pIdE s.idE * s.rm.assn s.pRM *
      Assn.free pDV s.capV * Assn.free pDE s.capV * Assn.free pOut s.rem
  post := fun s args ret =>
    let enc := Transaction.encode ⟨s.radials s.sigma⟩
    ⨆ (pIdE : ℕ) (pDV : ℕ) (pDE : ℕ) (pOut : ℕ),
      ⌜args = [s.pWD, s.sigma, pIdE, s.pRM, pDV, pDE, pOut] ∧ ret = enc.length⌝ *
      s.d.assn s.pWD * Assn.list pIdE s.idE * s.rm.assn s.pRM *
      Assn.free pDV s.capV * Assn.free pDE s.capV *
      Assn.list pOut enc * Assn.free (pOut + enc.length) (s.rem - enc.length)

def buildAllRadialsCost (sigma capV : ℕ) : ℕ :=
  sigma * (buildOneRadialCost sigma capV + 40) + 50

end

public theorem buildAllRadials_meets {w : ℕ} {p : Program} {f buildOneP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (buildAllRadials buildOneP))
    (hOne : Meets w p buildOneP ((buildOneRadialSpec w).withCost fun s _ =>
      buildOneRadialCost s.sigma (radialRawEs s.d s.idE s.rowOff (2 * s.sigma + 13) 2).length)) :
    Meets w p f ((buildAllRadialsSpec w).withCost fun s _ => buildAllRadialsCost s.sigma s.capV) := by
  sep_enter s with hFits hpWD hrmFits hpRM hsigW hAll hrem hpIdE hpDV hpDE hpOut
  rcases s with ⟨pWD, d, sigma, idE, pRM, rm, capV, rem⟩
  dsimp only [buildAllRadialsCost] at *
  let rad (k : ℕ) : Path := radialTrimmedPath d idE rm.onW rm.onE rm.vToWork rm.eToWork (2 * sigma + 6 - k) sigma
  let rads (k : ℕ) : List Path := (List.range k).map rad
  let pref (k : ℕ) : List ℕ := sigma :: (rads k).flatMap Path.encode
  have hpref_step : ∀ k, pref (k + 1) = pref k ++ (rad k).encode := fun k => by
    simp [pref, rads, List.range_succ, List.flatMap_append]
  have hpref_fin : pref sigma = Transaction.encode ⟨rads sigma⟩ := by
    simp [pref, Transaction.encode, rads]
  have hpref_le : ∀ k ≤ sigma, (pref k).length ≤ (Transaction.encode ⟨rads sigma⟩).length := fun k hk => by
    have hsp : List.range sigma = List.range k ++ (List.range sigma).drop k := by
      have htk : (List.range sigma).take k = List.range k := by
        apply List.ext_getElem; · simp; wr_omega
        · intro _ _ _; simp
      rw [← htk, List.take_append_drop]
    have : (Transaction.encode ⟨rads sigma⟩).length = (pref k).length +
        (((List.range sigma).drop k).map rad |>.flatMap Path.encode).length := by
      rw [← hpref_fin]; simp only [pref, rads, List.length_cons]
      conv_lhs => rw [hsp]; simp only [List.map_append, List.flatMap_append, List.length_append]
      wr_omega
    wr_omega
  have hrem_tot : (Transaction.encode ⟨rads sigma⟩).length ≤ rem := hrem
  have hrem_pos : 1 ≤ rem := by
    have : 1 ≤ (Transaction.encode ⟨rads sigma⟩).length := by simp [Transaction.encode]
    wr_omega
  have hsp0 : Assn.free pOut rem = (pOut ↦ 0) * Assn.free (pOut + 1) (rem - 1) := by
    have h1 := Assn.free_add' pOut 1 (rem - 1)
    rw [show 1 + (rem - 1) = rem by wr_omega, Assn.free_succ, Assn.free_zero, mul_one] at h1
    exact h1
  sep_apply hsp0
  sep_step -- mem[pOut + 0] := sigma
  have hinit0 : (pOut ↦ sigma) * Assn.free (pOut + 1) (rem - 1) =
      Assn.list pOut (pref 0) * Assn.free (pOut + (pref 0).length) (rem - (pref 0).length) := by
    simp [pref, rads, Assn.list_cons, Assn.list_nil]
  sep_apply hinit0
  sep_step -- pos := 1
  sep_for (fun k (row_v : ℕ) =>
    ⟨[pWD, sigma, pIdE, pRM, pDV, pDE, pOut, (pref k).length, k, row_v],
     k ≤ sigma,
     (sigma - k) * (buildOneRadialCost sigma capV + 30) + 15,
     [d.assn pWD, Assn.list pIdE idE, rm.assn pRM, Assn.free pDV capV, Assn.free pDE capV,
      Assn.list pOut (pref k), Assn.free (pOut + (pref k).length) (rem - (pref k).length)]⟩) with row_v
  · have hk : k < sigma := by wr_omega
    have hVal_k : (BuildRadialInput.mk pWD d (2 * sigma + 6 - k) sigma idE pRM rm capV
        (pref k) (rem - (pref k).length)).Valid := hAll k hk
    have hlen1 := hpref_le (k + 1) (by wr_omega)
    have hstep_len : (pref (k + 1)).length = (pref k).length + (rad k).encode.length := by
      rw [hpref_step, List.length_append]
    have hrem_k : (rad k).encode.length ≤ rem - (pref k).length := by wr_omega
    have hpo_k : pOut + (pref k).length + (rem - (pref k).length) < 2 ^ w := by
      have := hpref_le k (by wr_omega); wr_omega
    sep_step; (try subst rowOff)
    rw [show sigma + sigma + 6 - k = 2 * sigma + 6 - k by wr_omega]
    sep_step from (⟨pWD, d, 2 * sigma + 6 - k, sigma, idE, pRM, rm, capV, pref k, rem - (pref k).length⟩ : BuildRadialInput)
    try subst pos
    rw [← hpref_step, ← hstep_len, Nat.sub_sub, ← hstep_len]
    sep_step -- rowOff := 0
    · have hqle : (radialRawEs d idE (2 * sigma + 6 - k) (2 * sigma + 13) 2).length ≤ capV := by
        have := hVal_k.2.1; dsimp only at this; wr_omega
      have hcost_le : buildOneRadialCost sigma (radialRawEs d idE (2 * sigma + 6 - k) (2 * sigma + 13) 2).length ≤
          buildOneRadialCost sigma capV := by dsimp only [buildOneRadialCost]; wr_omega
      have hmul : ((sigma : ℤ) - k) * ((buildOneRadialCost sigma capV : ℤ) + 30) =
          (buildOneRadialCost sigma capV : ℤ) + 30 +
          ((sigma : ℤ) - ((k + 1 : ℕ) : ℤ)) * ((buildOneRadialCost sigma capV : ℤ) + 30) := by
        push_cast; ring
      wr_omega
  · have hrads_eq : rads sigma =
        (BuildAllRadialsInput.mk pWD d sigma idE pRM rm capV rem).radials sigma := rfl
    rw [hpref_fin, hrads_eq]; sep_step

/-! ## 4. `emitMarkedRows`: Emit `encList (fun m => r₀ + (σ + 7) + m)` -/

@[expose] public section

/-- Write `3 * sigma + 4` followed by `r0 + sigma + 7 + m` for `m = 0 .. 3 * sigma + 3` into
`out`, returning `3 * sigma + 5`. -/
wram_def emitMarkedRows (r0, sigma, out) {
  cnt := sigma + sigma + sigma + 4
  base := r0 + sigma + 7
  mem[out + 0] := cnt
  for m in 0 .. cnt {
    mem[out + 1 + m] := base + m
  }
  return cnt + 1
}

def markedRowsList (r0 sigma : ℕ) : List ℕ :=
  (List.range (3 * sigma + 4)).map fun m => r0 + ((sigma + 7) + m)

def emitMarkedRowsSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (r0, sigma, cap) args =>
    ⨆ pOut : ℕ,
      ⌜args = [r0, sigma, pOut] ∧
        3 * sigma + 5 ≤ cap ∧
        r0 + 4 * sigma + 11 < 2 ^ w ∧
        pOut + cap < 2 ^ w⌝ *
      Assn.free pOut cap
  post := fun (r0, sigma, cap) args ret =>
    let enc := encList (markedRowsList r0 sigma)
    ⨆ pOut : ℕ,
      ⌜args = [r0, sigma, pOut] ∧ ret = 3 * sigma + 5⌝ *
      Assn.list pOut enc * Assn.free (pOut + (3 * sigma + 5)) (cap - (3 * sigma + 5))

def emitMarkedRowsCost (sigma : ℕ) : ℕ := 140 * sigma + 240

end

public theorem emitMarkedRows_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some emitMarkedRows) :
    Meets w p f ((emitMarkedRowsSpec w).withCost fun x _ => emitMarkedRowsCost x.2.1) := by
  sep_enter ⟨r0, sigma, cap⟩ with hcap hval hpOut
  dsimp only [emitMarkedRowsCost]
  let cnt0 := 3 * sigma + 4
  let D := List.replicate cnt0 0
  have hDlen : D.length = cnt0 := List.length_replicate
  have hsp : Assn.free pOut cap =
      (pOut ↦ 0) * Assn.list (pOut + 1) D * Assn.free (pOut + (3 * sigma + 5)) (cap - (3 * sigma + 5)) := by
    have h1 := Assn.free_add' pOut 1 (cap - 1)
    rw [show 1 + (cap - 1) = cap by wr_omega, Assn.free_succ, Assn.free_zero, mul_one] at h1
    have h2 := Assn.free_add (pOut + 1) cnt0 (cap - (3 * sigma + 5))
    rw [show cnt0 + (cap - (3 * sigma + 5)) = cap - 1 by wr_omega] at h2
    rw [h1, h2, ← mul_assoc, show pOut + 1 + cnt0 = pOut + (3 * sigma + 5) by wr_omega]
  sep_apply hsp
  sep_step; (try subst cnt); rw [show sigma + sigma + sigma + 4 = cnt0 by wr_omega]
  sep_step; (try subst base)
  sep_step -- mem[out + 0] := cnt
  let pref (k : ℕ) := (List.range k).map fun m => r0 + ((sigma + 7) + m)
  have hinit : Assn.list (pOut + 1) D = Assn.list (pOut + 1) (pref 0 ++ D.drop 0) := by simp [pref, D]
  sep_apply hinit
  sep_for (fun m =>
    ⟨[r0, sigma, pOut, cnt0, r0 + sigma + 7, m], m ≤ cnt0, 30 * (cnt0 - m) + 15,
     [(pOut ↦ cnt0), Assn.list (pOut + 1) (pref m ++ D.drop m),
      Assn.free (pOut + (3 * sigma + 5)) (cap - (3 * sigma + 5))]⟩)
  · have hm : m < cnt0 := by wr_omega
    have hcur_l : (pref m ++ D.drop m).length = cnt0 := by simp [pref, hDlen]; wr_omega
    have hset : (pref m ++ D.drop m).set m (r0 + sigma + 7 + m) = pref (m + 1) ++ D.drop (m + 1) := by
      have h1 := list_set_pref_rad (D := D) (pref := pref m) (i := m) (v := r0 + sigma + 7 + m)
        (by simp [pref]) (by rw [hDlen]; wr_omega)
      rw [h1]; congr 1
      simp only [pref, List.range_succ, List.map_append, List.map_singleton]
      congr 2; wr_omega
    sep_step
  · have hfin : pref cnt0 ++ D.drop cnt0 = markedRowsList r0 sigma := by
      simp [pref, markedRowsList, cnt0, D]
    have hjoin : (pOut ↦ cnt0) * Assn.list (pOut + 1) (markedRowsList r0 sigma) =
        Assn.list pOut (encList (markedRowsList r0 sigma)) := by
      have hl : (markedRowsList r0 sigma).length = cnt0 := by simp [markedRowsList, cnt0]
      simp [encList, hl, Assn.list_cons]
    rw [hfin]; sep_apply hjoin
    sep_step

end MinorDecomp.Wall

module

public import MinorDecomp.Wall.FlatTransAlgoPathHeader
public import MinorDecomp.Wall.FlatTransAlgoOrientEncoded
public import MinorDecomp.Wall.Claim13ASubwallAlgo
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-time Word-RAM transaction slice, marking, and survival-selection procedures

This file implements and verifies the transaction-walking primitives shared by
`findFlatTransaction` (`[GSW, Lemma 7.1]`) and `stripCuts` (Lemma 10.6):

1. `flatSkipPaths`: advances past `k` encoded paths using `flatPathHeader`.
2. `flatExtractTxSlice`: copies paths `lo .. hi - 1` of an encoded transaction into `qOut`.
3. `flatMarkPathStep`: marks vertices and edges of one encoded path into `(mV, mE)`.
4. `flatMarkPathVertsOnly` & `flatMarkAllPathsVerts`: marks all vertices of every path in a
   transaction (used to mark `guards` in Lemma 10.6).
5. `flatMarkTxSlice`: marks vertices (`mV`), edges (`mE`), boundary path vertices (`mBd`), and
   writes `[P_lo.first, P_lo.last, P_{hi-1}.first, P_{hi-1}.last]` to `endsOut` for `lo .. hi - 1`.
6. `flatCheckPathMissesMask` & `flatSelectSurvivingTx`: extracts the first `targetN` paths whose
   vertices avoid a deletion mask `mZ` in order (used in Lemma 10.6 two-family pooling).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## Pure helpers for marking lists of paths -/

/-- Mark vertices of every path in `ps` into `mV`. -/
def flatMarkPathsVerts (ps : List Path) (mV : List ℕ) : List ℕ :=
  ps.foldl (fun acc Q => markSlicePrefix Q.verts acc 0 Q.verts.length) mV

/-- Mark edges of every path in `ps` into `mE`. -/
def flatMarkPathsEdges (ps : List Path) (mE : List ℕ) : List ℕ :=
  ps.foldl (fun acc Q => markSlicePrefix Q.edges acc 0 Q.edges.length) mE

lemma flatMarkPathsVerts_length (ps : List Path) (mV : List ℕ) :
    (flatMarkPathsVerts ps mV).length = mV.length := by
  induction ps generalizing mV with
  | nil => rfl
  | cons Q qs ih =>
    simp only [flatMarkPathsVerts, List.foldl_cons]
    exact (ih _).trans (length_markSlicePrefix Q.verts mV 0 Q.verts.length)

lemma flatMarkPathsEdges_length (ps : List Path) (mE : List ℕ) :
    (flatMarkPathsEdges ps mE).length = mE.length := by
  induction ps generalizing mE with
  | nil => rfl
  | cons Q qs ih =>
    simp only [flatMarkPathsEdges, List.foldl_cons]
    exact (ih _).trans (length_markSlicePrefix Q.edges mE 0 Q.edges.length)

lemma flatMarkPathsVerts_getD_ne_zero_iff (ps : List Path) (mV : List ℕ) {v : ℕ}
    (hv : v < mV.length) :
    (flatMarkPathsVerts ps mV).getD v 0 ≠ 0 ↔
      mV.getD v 0 ≠ 0 ∨ ∃ Q ∈ ps, v ∈ Q.verts := by
  induction ps generalizing mV with
  | nil => simp [flatMarkPathsVerts]
  | cons Q qs ih =>
    simp only [flatMarkPathsVerts, List.foldl_cons]
    have hlen := length_markSlicePrefix Q.verts mV 0 Q.verts.length
    change (flatMarkPathsVerts qs _).getD v 0 ≠ 0 ↔ _
    rw [ih _ (hlen.symm ▸ hv), markSlicePrefix_getD_ne_zero_iff Q.verts mV 0 Q.verts.length v hv]
    have hmem : (∃ t < Q.verts.length, Q.verts.getD (0 + t) 0 = v) ↔ v ∈ Q.verts := by
      constructor
      · rintro ⟨t, ht, hteq⟩
        rw [Nat.zero_add, List.getD_eq_getElem _ _ ht] at hteq
        exact hteq ▸ List.getElem_mem ht
      · intro h
        rcases List.mem_iff_getElem.mp h with ⟨t, ht, rfl⟩
        exact ⟨t, ht, by rw [Nat.zero_add, List.getD_eq_getElem _ _ ht]⟩
    rw [hmem]
    constructor
    · rintro ((h | h) | ⟨P', hP', hvP⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Q, List.mem_cons_self, h⟩
      · exact Or.inr ⟨P', List.mem_cons_of_mem _ hP', hvP⟩
    · rintro (h | ⟨P', hP', hvP⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hP' with rfl | hqs
        · exact Or.inl (Or.inr hvP)
        · exact Or.inr ⟨P', hqs, hvP⟩

lemma flatMarkPathsEdges_getD_ne_zero_iff (ps : List Path) (mE : List ℕ) {e : ℕ}
    (he : e < mE.length) :
    (flatMarkPathsEdges ps mE).getD e 0 ≠ 0 ↔
      mE.getD e 0 ≠ 0 ∨ ∃ Q ∈ ps, e ∈ Q.edges := by
  induction ps generalizing mE with
  | nil => simp [flatMarkPathsEdges]
  | cons Q qs ih =>
    simp only [flatMarkPathsEdges, List.foldl_cons]
    have hlen := length_markSlicePrefix Q.edges mE 0 Q.edges.length
    change (flatMarkPathsEdges qs _).getD e 0 ≠ 0 ↔ _
    rw [ih _ (hlen.symm ▸ he), markSlicePrefix_getD_ne_zero_iff Q.edges mE 0 Q.edges.length e he]
    have hmem : (∃ t < Q.edges.length, Q.edges.getD (0 + t) 0 = e) ↔ e ∈ Q.edges := by
      constructor
      · rintro ⟨t, ht, hteq⟩
        rw [Nat.zero_add, List.getD_eq_getElem _ _ ht] at hteq
        exact hteq ▸ List.getElem_mem ht
      · intro h
        rcases List.mem_iff_getElem.mp h with ⟨t, ht, rfl⟩
        exact ⟨t, ht, by rw [Nat.zero_add, List.getD_eq_getElem _ _ ht]⟩
    rw [hmem]
    constructor
    · rintro ((h | h) | ⟨P', hP', heP⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Q, List.mem_cons_self, h⟩
      · exact Or.inr ⟨P', List.mem_cons_of_mem _ hP', heP⟩
    · rintro (h | ⟨P', hP', heP⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hP' with rfl | hqs
        · exact Or.inl (Or.inr heP)
        · exact Or.inr ⟨P', hqs, heP⟩

lemma flatMarkPathsVerts_append (ps₁ ps₂ : List Path) (mV : List ℕ) :
    flatMarkPathsVerts (ps₁ ++ ps₂) mV = flatMarkPathsVerts ps₂ (flatMarkPathsVerts ps₁ mV) := by
  simp [flatMarkPathsVerts, List.foldl_append]

lemma flatMarkPathsEdges_append (ps₁ ps₂ : List Path) (mE : List ℕ) :
    flatMarkPathsEdges (ps₁ ++ ps₂) mE = flatMarkPathsEdges ps₂ (flatMarkPathsEdges ps₁ mE) := by
  simp [flatMarkPathsEdges, List.foldl_append]

private lemma paths_length_le_flatMap_encode (ps : List Path) :
    ps.length ≤ (ps.flatMap Path.encode).length := by
  induction ps with
  | nil => simp
  | cons Q qs ih =>
    have hQ : 1 ≤ Q.encode.length := by simp [Path.encode, encList]
    simp only [List.length_cons, List.flatMap_cons, List.length_append]; wr_omega

/-! ## 1. `flatSkipPaths` -/

/-- Advance `pos` past `count` consecutive encoded paths. -/
wram_def flatSkipPaths (hdrP : ℕ) (pos, count, hdr) {
  cur := pos
  for i in 0 .. count {
    cur := hdrP(cur, hdr)
    skip
  }
  return cur
}

def flatSkipPathsSpec (w : ℕ) : Spec (List Path) where
  pre := fun ps args => ⨆ (pos : ℕ) (hdr : ℕ),
    ⌜args = [pos, ps.length, hdr] ∧
      pos + (ps.flatMap Path.encode).length < 2 ^ w ∧ hdr + 4 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pos (ps.flatMap Path.encode) * Assn.block hdr 4
  post := fun ps args ret => ⨆ (pos : ℕ) (hdr : ℕ),
    ⌜args = [pos, ps.length, hdr] ∧ ret = pos + (ps.flatMap Path.encode).length⌝ *
      Assn.list pos (ps.flatMap Path.encode) * Assn.block hdr 4

theorem flatSkipPaths_meets {w : ℕ} {p : Program} {f hdrP : ℕ}
    (hp : p.procs[f]? = some (flatSkipPaths hdrP))
    (hhdr : Meets w p hdrP ((flatPathHeaderSpec w).withCost fun _ _ => 100)) :
    Meets w p f ((flatSkipPathsSpec w).withCost fun ps _ =>
      145 * (ps.flatMap Path.encode).length + 60) := by
  sep_enter ps with hpos hhdrfit hw
  have hcnt_le := paths_length_le_flatMap_encode ps
  sep_step
  have hsplit0 : Assn.list pos (ps.flatMap Path.encode) =
      Assn.list pos ((ps.take 0).flatMap Path.encode) *
      Assn.list (pos + ((ps.take 0).flatMap Path.encode).length) ((ps.drop 0).flatMap Path.encode) := by simp
  sep_apply hsplit0
  sep_for fun i =>
    let preLen := ((ps.take i).flatMap Path.encode).length
    let sufLen := ((ps.drop i).flatMap Path.encode).length
    ⟨[pos, ps.length, hdr, pos + preLen, i], i ≤ ps.length, 130 * sufLen + 15,
      [Assn.list pos ((ps.take i).flatMap Path.encode),
       Assn.list (pos + preLen) ((ps.drop i).flatMap Path.encode),
       Assn.block hdr 4]⟩
  · let Q := ps[i]'hhi
    have hdrop : ps.drop i = Q :: ps.drop (i + 1) := List.drop_eq_getElem_cons hhi
    have htake : ps.take (i + 1) = ps.take i ++ [Q] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi]; rfl
    have hQpos : 2 ≤ Q.encode.length := by simp [Path.encode, encList]; wr_omega
    have htotal : ((ps.take i).flatMap Path.encode).length + ((ps.drop i).flatMap Path.encode).length =
        (ps.flatMap Path.encode).length := by
      rw [← List.length_append, ← List.flatMap_append, List.take_append_drop]
    have hsuf : ((ps.drop i).flatMap Path.encode).length =
        Q.encode.length + ((ps.drop (i + 1)).flatMap Path.encode).length := by
      rw [hdrop, List.flatMap_cons, List.length_append]
    have hsp : Assn.list (pos + ((ps.take i).flatMap Path.encode).length) ((ps.drop i).flatMap Path.encode) =
        Assn.list (pos + ((ps.take i).flatMap Path.encode).length) Q.encode *
        Assn.list (pos + ((ps.take i).flatMap Path.encode).length + Q.encode.length)
          ((ps.drop (i + 1)).flatMap Path.encode) := by
      rw [hdrop, List.flatMap_cons, Assn.list_append]
    sep_apply hsp
    sep_step from Q
    sep_apply (flatPathDescriptor_le_block hdr (pos + ((ps.take i).flatMap Path.encode).length) Q)
    have hjoin : Assn.list pos ((ps.take i).flatMap Path.encode) *
        Assn.list (pos + ((ps.take i).flatMap Path.encode).length) Q.encode =
        Assn.list pos ((ps.take (i + 1)).flatMap Path.encode) := by
      rw [htake, List.flatMap_append, List.flatMap_singleton, Assn.list_append]
    sep_apply hjoin
    have hpreNext : ((ps.take (i + 1)).flatMap Path.encode).length =
        ((ps.take i).flatMap Path.encode).length + Q.encode.length := by
      rw [htake, List.flatMap_append, List.flatMap_singleton, List.length_append]
    rw [hpreNext]
    sep_run
  · simp only [List.take_length, List.drop_length, List.flatMap_nil]
    sep_run
  · simp only [List.drop_zero]; wr_omega

/-! ## 2. `flatExtractTxSlice` -/

/-- Copy paths `lo .. hi - 1` of encoded transaction `tx` into `qOut` (preceded by `hi - lo`),
returning the total encoded length `1 + sliceEncLen`. -/
wram_def flatExtractTxSlice (skipP copyP : ℕ) (tx, lo, hi, qOut, hdr) {
  startPos := skipP(tx + 1, lo, hdr)
  endPos := skipP(startPos, hi - lo, hdr)
  len := endPos - startPos
  mem[qOut] := hi - lo
  unused := copyP(startPos, qOut + 1, len)
  return 1 + len
}

def flatExtractTxSliceSpec (w : ℕ) : Spec (Transaction × ℕ × ℕ × List ℕ) where
  pre := fun (P, lo, hi, oldOut) args => ⨆ (tx : ℕ) (qOut : ℕ) (hdr : ℕ),
    ⌜args = [tx, lo, hi, qOut, hdr] ∧ lo ≤ hi ∧ hi ≤ P.paths.length ∧
      P.encode.length ≤ oldOut.length ∧
      tx + P.encode.length < 2 ^ w ∧ qOut + oldOut.length < 2 ^ w ∧ hdr + 4 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list tx P.encode * Assn.list qOut oldOut * Assn.block hdr 4
  post := fun (P, lo, hi, oldOut) args ret => ⨆ (tx : ℕ) (qOut : ℕ) (hdr : ℕ),
    let Q : Transaction := ⟨(P.paths.drop lo).take (hi - lo)⟩
    ⌜args = [tx, lo, hi, qOut, hdr] ∧ ret = Q.encode.length⌝ *
      Assn.list tx P.encode *
      Assn.list qOut Q.encode * Assn.list (qOut + Q.encode.length) (oldOut.drop Q.encode.length) *
      Assn.block hdr 4

theorem flatExtractTxSlice_meets {w : ℕ} {p : Program} {f skipP copyP : ℕ}
    (hp : p.procs[f]? = some (flatExtractTxSlice skipP copyP))
    (hskip : Meets w p skipP ((flatSkipPathsSpec w).withCost fun ps _ =>
      145 * (ps.flatMap Path.encode).length + 60))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((flatExtractTxSliceSpec w).withCost fun x _ =>
      200 * x.1.encode.length + 200) := by
  sep_enter ⟨P, lo, hi, oldOut⟩ with hlohi hhi hold htx hqout hhdr hw
  let ps1 := P.paths.take lo
  let ps2 := (P.paths.drop lo).take (hi - lo)
  let ps3 := P.paths.drop hi
  have hdecomp : P.paths = ps1 ++ ps2 ++ ps3 := by
    have h1 : P.paths = P.paths.take hi ++ P.paths.drop hi := (List.take_append_drop hi P.paths).symm
    have h2 : P.paths.take hi = ps1 ++ ps2 := by
      have hsub : P.paths.take lo ++ (P.paths.drop lo).take (hi - lo) = P.paths.take (lo + (hi - lo)) := by
        rw [← List.take_append_drop lo (P.paths.take (lo + (hi - lo)))]
        congr 1
        · rw [List.take_take, Nat.min_eq_left (by wr_omega)]
        · rw [List.drop_take]; congr 1; wr_omega
      rw [show lo + (hi - lo) = hi by wr_omega] at hsub
      exact hsub.symm
    rw [h1, h2]
  have hps1_len : ps1.length = lo := by simp [ps1]; wr_omega
  have hps2_len : ps2.length = hi - lo := by simp [ps2]; wr_omega
  have hPenc : P.encode = P.paths.length :: (ps1.flatMap Path.encode ++ ps2.flatMap Path.encode ++ ps3.flatMap Path.encode) := by
    simp only [Transaction.encode]; congr 1; rw [hdecomp]; simp only [List.flatMap_append]
  have hPenc_len : P.encode.length = 1 + (ps1.flatMap Path.encode).length +
      (ps2.flatMap Path.encode).length + (ps3.flatMap Path.encode).length := by
    rw [hPenc]; simp only [List.length_cons, List.length_append]; wr_omega
  have htx_split : Assn.list tx P.encode =
      (tx ↦ P.paths.length) *
      Assn.list (tx + 1) (ps1.flatMap Path.encode) *
      Assn.list (tx + 1 + (ps1.flatMap Path.encode).length) (ps2.flatMap Path.encode) *
      Assn.list (tx + 1 + (ps1.flatMap Path.encode).length + (ps2.flatMap Path.encode).length)
        (ps3.flatMap Path.encode) := by
    rw [hPenc, Assn.list_cons, Assn.list_append, Assn.list_append, List.length_append]
    ac_rfl
  sep_apply htx_split
  sep_step from ps1 -- startPos := skipP(tx + 1, lo, hdr)
  sep_step from ps2 -- endPos := skipP(startPos, hi - lo, hdr)
  sep_step -- len := endPos - startPos
  wr_set Q : Transaction := ⟨ps2⟩
  have hQenc_len : Q.encode.length = 1 + (ps2.flatMap Path.encode).length := by
    simp [Q, Transaction.encode]; wr_omega
  have hqout_split : Assn.list qOut oldOut =
      (qOut ↦ oldOut.headD 0) *
      Assn.list (qOut + 1) ((oldOut.drop 1).take (ps2.flatMap Path.encode).length) *
      Assn.list (qOut + 1 + (ps2.flatMap Path.encode).length) (oldOut.drop Q.encode.length) := by
    cases oldOut with
    | nil => simp [Transaction.encode] at hold
    | cons a rest =>
      simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero, Assn.list_cons]
      have hrest : rest = rest.take (ps2.flatMap Path.encode).length ++ rest.drop (ps2.flatMap Path.encode).length :=
        (List.take_append_drop _ _).symm
      have htake_len : (rest.take (ps2.flatMap Path.encode).length).length = (ps2.flatMap Path.encode).length := by
        simp only [List.length_take]; simp only [List.length_cons] at hold; wr_omega
      have hdrop_eq : (a :: rest).drop Q.encode.length = rest.drop (ps2.flatMap Path.encode).length := by
        rw [hQenc_len, show 1 + (ps2.flatMap Path.encode).length = (ps2.flatMap Path.encode).length + 1 by wr_omega,
          List.drop_succ_cons]
      conv_lhs => rw [hrest]
      rw [Assn.list_append, htake_len, hdrop_eq]; ac_rfl
  sep_apply hqout_split
  sep_step -- mem[qOut] := hi - lo
  sep_step from (ps2.flatMap Path.encode, (oldOut.drop 1).take (ps2.flatMap Path.encode).length)
  have hQjoin : (qOut ↦ hi - lo) * Assn.list (qOut + 1) (ps2.flatMap Path.encode) =
      Assn.list qOut Q.encode := by
    rw [show Q.encode = (hi - lo) :: ps2.flatMap Path.encode by simp [Q, Transaction.encode, hps2_len],
      Assn.list_cons]
  sep_apply hQjoin
  sep_apply htx_split.symm
  have hqlen_eq : qOut + 1 + (ps2.flatMap Path.encode).length = qOut + Q.encode.length := by wr_omega
  have hret_eq : 1 + (endPos - startPos) = Q.encode.length := by wr_omega
  rw [hqlen_eq]
  sep_run

/-! ## 3. `flatMarkPathStep`, `flatMarkPathVertsOnly`, `flatMarkAllPathsVerts` -/

/-- Mark vertices of one encoded path into `mV` and its edges into `mE`, returning `nextPos`. -/
wram_def flatMarkPathStep (hdrP markP : ℕ) (pos, mV, mE, hdr) {
  nxt := hdrP(pos, hdr)
  vp := mem[hdr]
  vn := mem[hdr + 1]
  ep := mem[hdr + 2]
  en := mem[hdr + 3]
  unused := markP(vp, 0, vn, mV)
  unused := markP(ep, 0, en, mE)
  return nxt
}

def flatMarkPathStepSpec (w : ℕ) : Spec (Path × List ℕ × List ℕ) where
  pre := fun (Q, mV, mE) args => ⨆ (pos : ℕ) (mvp : ℕ) (mep : ℕ) (hdr : ℕ),
    ⌜args = [pos, mvp, mep, hdr] ∧
      (∀ v ∈ Q.verts, v < mV.length) ∧ (∀ e ∈ Q.edges, e < mE.length) ∧
      pos + Q.encode.length < 2 ^ w ∧ mvp + mV.length < 2 ^ w ∧ mep + mE.length < 2 ^ w ∧
      hdr + 4 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pos Q.encode * Assn.list mvp mV * Assn.list mep mE * Assn.block hdr 4
  post := fun (Q, mV, mE) args ret => ⨆ (pos : ℕ) (mvp : ℕ) (mep : ℕ) (hdr : ℕ),
    ⌜args = [pos, mvp, mep, hdr] ∧ ret = pos + Q.encode.length⌝ *
      Assn.list pos Q.encode *
      Assn.list mvp (markSlicePrefix Q.verts mV 0 Q.verts.length) *
      Assn.list mep (markSlicePrefix Q.edges mE 0 Q.edges.length) *
      Assn.block hdr 4

theorem flatMarkPathStep_meets {w : ℕ} {p : Program} {f hdrP markP : ℕ}
    (hp : p.procs[f]? = some (flatMarkPathStep hdrP markP))
    (hhdr : Meets w p hdrP ((flatPathHeaderSpec w).withCost fun _ _ => 100))
    (hmark : Meets w p markP ((markSliceSpec w).withCost fun x _ => 50 * x.2.2.2 + 30)) :
    Meets w p f ((flatMarkPathStepSpec w).withCost fun x _ => 60 * x.1.encode.length + 220) := by
  sep_enter ⟨Q, mV, mE⟩ with hvB heB hpos hmv hme hhdrfit hw
  have hQlen : Q.encode.length = Q.verts.length + Q.edges.length + 2 := by
    simp [Path.encode, encList]; wr_omega
  sep_step from Q
  sep_step; sep_step; sep_step; sep_step
  have hsplit : Assn.list pos Q.encode =
      (pos ↦ Q.verts.length) * Assn.list (pos + 1) Q.verts *
      (pos + 1 + Q.verts.length ↦ Q.edges.length) *
      Assn.list (pos + 1 + Q.verts.length + 1) Q.edges := by
    simp only [Path.encode, encList, Assn.list_append, Assn.list_cons, List.length_cons, Nat.add_assoc]; ac_rfl
  sep_apply hsplit
  have hv_gd : ∀ t < Q.verts.length, Q.verts.getD (0 + t) 0 < mV.length := fun t ht => by
    rw [Nat.zero_add, List.getD_eq_getElem _ _ ht]; exact hvB _ (List.getElem_mem ht)
  have he_gd : ∀ t < Q.edges.length, Q.edges.getD (0 + t) 0 < mE.length := fun t ht => by
    rw [Nat.zero_add, List.getD_eq_getElem _ _ ht]; exact heB _ (List.getElem_mem ht)
  sep_step from (Q.verts, mV, 0, Q.verts.length)
  sep_step from (Q.edges, mE, 0, Q.edges.length)
  sep_apply hsplit.symm
  sep_apply (flatPathDescriptor_le_block hdr pos Q)
  sep_run

/-- Mark vertices of one encoded path into `mV`, returning `nextPos`. -/
wram_def flatMarkPathVertsOnly (hdrP markP : ℕ) (pos, mV, hdr) {
  nxt := hdrP(pos, hdr)
  vp := mem[hdr]
  vn := mem[hdr + 1]
  unused := markP(vp, 0, vn, mV)
  return nxt
}

def flatMarkPathVertsOnlySpec (w : ℕ) : Spec (Path × List ℕ) where
  pre := fun (Q, mV) args => ⨆ (pos : ℕ) (mvp : ℕ) (hdr : ℕ),
    ⌜args = [pos, mvp, hdr] ∧ (∀ v ∈ Q.verts, v < mV.length) ∧
      pos + Q.encode.length < 2 ^ w ∧ mvp + mV.length < 2 ^ w ∧ hdr + 4 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pos Q.encode * Assn.list mvp mV * Assn.block hdr 4
  post := fun (Q, mV) args ret => ⨆ (pos : ℕ) (mvp : ℕ) (hdr : ℕ),
    ⌜args = [pos, mvp, hdr] ∧ ret = pos + Q.encode.length⌝ *
      Assn.list pos Q.encode *
      Assn.list mvp (markSlicePrefix Q.verts mV 0 Q.verts.length) *
      Assn.block hdr 4

theorem flatMarkPathVertsOnly_meets {w : ℕ} {p : Program} {f hdrP markP : ℕ}
    (hp : p.procs[f]? = some (flatMarkPathVertsOnly hdrP markP))
    (hhdr : Meets w p hdrP ((flatPathHeaderSpec w).withCost fun _ _ => 100))
    (hmark : Meets w p markP ((markSliceSpec w).withCost fun x _ => 50 * x.2.2.2 + 30)) :
    Meets w p f ((flatMarkPathVertsOnlySpec w).withCost fun x _ => 70 * x.1.encode.length + 220) := by
  sep_enter ⟨Q, mV⟩ with hvB hpos hmv hhdrfit hw
  have hQlen : Q.encode.length = Q.verts.length + Q.edges.length + 2 := by
    simp [Path.encode, encList]; wr_omega
  sep_step from Q
  sep_step; sep_step
  have hsplit : Assn.list pos Q.encode =
      (pos ↦ Q.verts.length) * Assn.list (pos + 1) Q.verts *
      (pos + 1 + Q.verts.length ↦ Q.edges.length) *
      Assn.list (pos + 1 + Q.verts.length + 1) Q.edges := by
    simp only [Path.encode, encList, Assn.list_append, Assn.list_cons, List.length_cons, Nat.add_assoc]; ac_rfl
  sep_apply hsplit
  have hv_gd : ∀ t < Q.verts.length, Q.verts.getD (0 + t) 0 < mV.length := fun t ht => by
    rw [Nat.zero_add, List.getD_eq_getElem _ _ ht]; exact hvB _ (List.getElem_mem ht)
  sep_step from (Q.verts, mV, 0, Q.verts.length)
  sep_apply hsplit.symm
  sep_apply (flatPathDescriptor_le_block hdr pos Q)
  sep_run

/-- Mark all vertices of every path in an encoded transaction `tx` into `mV`. -/
wram_def flatMarkAllPathsVerts (markVertsP : ℕ) (tx, mV, hdr) {
  cnt := mem[tx]
  pos := tx + 1
  for i in 0 .. cnt {
    pos := markVertsP(pos, mV, hdr)
    skip
  }
  return pos
}

def flatMarkAllPathsVertsSpec (w : ℕ) : Spec (Transaction × List ℕ) where
  pre := fun (P, mV) args => ⨆ (tx : ℕ) (mvp : ℕ) (hdr : ℕ),
    ⌜args = [tx, mvp, hdr] ∧ (∀ Q ∈ P.paths, ∀ v ∈ Q.verts, v < mV.length) ∧
      tx + P.encode.length < 2 ^ w ∧ mvp + mV.length < 2 ^ w ∧ hdr + 4 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list tx P.encode * Assn.list mvp mV * Assn.block hdr 4
  post := fun (P, mV) args ret => ⨆ (tx : ℕ) (mvp : ℕ) (hdr : ℕ),
    ⌜args = [tx, mvp, hdr] ∧ ret = tx + P.encode.length⌝ *
      Assn.list tx P.encode * Assn.list mvp (flatMarkPathsVerts P.paths mV) * Assn.block hdr 4

theorem flatMarkAllPathsVerts_meets {w : ℕ} {p : Program} {f markVertsP : ℕ}
    (hp : p.procs[f]? = some (flatMarkAllPathsVerts markVertsP))
    (hmv : Meets w p markVertsP ((flatMarkPathVertsOnlySpec w).withCost fun x _ => 70 * x.1.encode.length + 220)) :
    Meets w p f ((flatMarkAllPathsVertsSpec w).withCost fun x _ => 360 * x.1.encode.length + 80) := by
  sep_enter ⟨P, mV⟩ with hvB htx hmvfit hhdrfit hw
  let Ps := P.paths
  have henc : P.encode.length = 1 + (Ps.flatMap Path.encode).length := by
    simp [Transaction.encode, Ps]; wr_omega
  have hcnt_le := paths_length_le_flatMap_encode Ps
  have hmem : Assn.list tx P.encode = (tx ↦ Ps.length) * Assn.list (tx + 1) (Ps.flatMap Path.encode) := by
    simp [Transaction.encode, Ps, Assn.list_cons]
  sep_apply hmem
  sep_step; sep_step
  have hsplit0 : Assn.list (tx + 1) (Ps.flatMap Path.encode) =
      Assn.list (tx + 1) ((Ps.take 0).flatMap Path.encode) *
      Assn.list (tx + 1 + ((Ps.take 0).flatMap Path.encode).length) ((Ps.drop 0).flatMap Path.encode) := by simp
  sep_apply hsplit0
  sep_for fun i =>
    let preLen := ((Ps.take i).flatMap Path.encode).length
    let sufLen := ((Ps.drop i).flatMap Path.encode).length
    ⟨[tx, mvp, hdr, Ps.length, tx + 1 + preLen, i], i ≤ Ps.length, 320 * sufLen + 15,
      [tx ↦ Ps.length,
       Assn.list (tx + 1) ((Ps.take i).flatMap Path.encode),
       Assn.list (tx + 1 + preLen) ((Ps.drop i).flatMap Path.encode),
       Assn.list mvp (flatMarkPathsVerts (Ps.take i) mV),
       Assn.block hdr 4]⟩
  · let Q := Ps[i]'hhi
    have hdrop : Ps.drop i = Q :: Ps.drop (i + 1) := List.drop_eq_getElem_cons hhi
    have htake : Ps.take (i + 1) = Ps.take i ++ [Q] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi]; rfl
    have hQpos : 2 ≤ Q.encode.length := by simp [Path.encode, encList]; wr_omega
    have htotal : ((Ps.take i).flatMap Path.encode).length + ((Ps.drop i).flatMap Path.encode).length =
        (Ps.flatMap Path.encode).length := by
      rw [← List.length_append, ← List.flatMap_append, List.take_append_drop]
    have hsuf : ((Ps.drop i).flatMap Path.encode).length =
        Q.encode.length + ((Ps.drop (i + 1)).flatMap Path.encode).length := by
      rw [hdrop, List.flatMap_cons, List.length_append]
    have hsp : Assn.list (tx + 1 + ((Ps.take i).flatMap Path.encode).length) ((Ps.drop i).flatMap Path.encode) =
        Assn.list (tx + 1 + ((Ps.take i).flatMap Path.encode).length) Q.encode *
        Assn.list (tx + 1 + ((Ps.take i).flatMap Path.encode).length + Q.encode.length)
          ((Ps.drop (i + 1)).flatMap Path.encode) := by
      rw [hdrop, List.flatMap_cons, Assn.list_append]
    sep_apply hsp
    have hmlen := flatMarkPathsVerts_length (Ps.take i) mV
    have hvQ : ∀ v ∈ Q.verts, v < (flatMarkPathsVerts (Ps.take i) mV).length := fun v hv =>
      hmlen.symm ▸ hvB Q (List.getElem_mem hhi) v hv
    sep_step from (Q, flatMarkPathsVerts (Ps.take i) mV)
    have hjoin : Assn.list (tx + 1) ((Ps.take i).flatMap Path.encode) *
        Assn.list (tx + 1 + ((Ps.take i).flatMap Path.encode).length) Q.encode =
        Assn.list (tx + 1) ((Ps.take (i + 1)).flatMap Path.encode) := by
      rw [htake, List.flatMap_append, List.flatMap_singleton, Assn.list_append]
    sep_apply hjoin
    have hmnext : markSlicePrefix Q.verts (flatMarkPathsVerts (Ps.take i) mV) 0 Q.verts.length =
        flatMarkPathsVerts (Ps.take (i + 1)) mV := by
      rw [htake, flatMarkPathsVerts_append]; rfl
    have hpreNext : ((Ps.take (i + 1)).flatMap Path.encode).length =
        ((Ps.take i).flatMap Path.encode).length + Q.encode.length := by
      rw [htake, List.flatMap_append, List.flatMap_singleton, List.length_append]
    rw [hmnext, hpreNext]
    sep_run
  · simp only [List.take_length, List.drop_length, List.flatMap_nil]
    sep_apply hmem.symm
    sep_run
  · simp only [List.drop_zero]; wr_omega

/-! ## 4. `flatMarkTxSlice` -/

/-- Mark one boundary path: verts into `mV` and `mBd`, edges into `mE`, and write
`[Q.first, Q.last]` to `ends2[0..1]`, returning `nextPos`. -/
wram_def flatMarkBoundaryPath (hdrP markP : ℕ) (pos, mV, mE, mBd, ends2, hdr) {
  nxt := hdrP(pos, hdr)
  vp := mem[hdr]
  vn := mem[hdr + 1]
  ep := mem[hdr + 2]
  en := mem[hdr + 3]
  unused := markP(vp, 0, vn, mV)
  unused := markP(vp, 0, vn, mBd)
  unused := markP(ep, 0, en, mE)
  f := mem[vp]
  l := mem[vp + vn - 1]
  mem[ends2] := f
  mem[ends2 + 1] := l
  return nxt
}

def flatMarkBoundaryPathSpec (w : ℕ) : Spec (Path × List ℕ × List ℕ × List ℕ) where
  pre := fun (Q, mV, mE, mBd) args => ⨆ (pos : ℕ) (mvp : ℕ) (mep : ℕ) (mbp : ℕ) (e2 : ℕ) (hdr : ℕ),
    ⌜args = [pos, mvp, mep, mbp, e2, hdr] ∧ Q.verts ≠ [] ∧
      mBd.length = mV.length ∧
      (∀ v ∈ Q.verts, v < mV.length) ∧ (∀ e ∈ Q.edges, e < mE.length) ∧
      pos + Q.encode.length < 2 ^ w ∧ mvp + mV.length < 2 ^ w ∧ mep + mE.length < 2 ^ w ∧
      mbp + mBd.length < 2 ^ w ∧ e2 + 2 < 2 ^ w ∧ hdr + 4 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pos Q.encode * Assn.list mvp mV * Assn.list mep mE * Assn.list mbp mBd *
      Assn.block e2 2 * Assn.block hdr 4
  post := fun (Q, mV, mE, mBd) args ret => ⨆ (pos : ℕ) (mvp : ℕ) (mep : ℕ) (mbp : ℕ) (e2 : ℕ) (hdr : ℕ),
    ⌜args = [pos, mvp, mep, mbp, e2, hdr] ∧ ret = pos + Q.encode.length⌝ *
      Assn.list pos Q.encode *
      Assn.list mvp (markSlicePrefix Q.verts mV 0 Q.verts.length) *
      Assn.list mep (markSlicePrefix Q.edges mE 0 Q.edges.length) *
      Assn.list mbp (markSlicePrefix Q.verts mBd 0 Q.verts.length) *
      (e2 ↦ Q.first) * (e2 + 1 ↦ Q.last) * Assn.block hdr 4

theorem flatMarkBoundaryPath_meets {w : ℕ} {p : Program} {f hdrP markP : ℕ}
    (hp : p.procs[f]? = some (flatMarkBoundaryPath hdrP markP))
    (hhdr : Meets w p hdrP ((flatPathHeaderSpec w).withCost fun _ _ => 100))
    (hmark : Meets w p markP ((markSliceSpec w).withCost fun x _ => 50 * x.2.2.2 + 30)) :
    Meets w p f ((flatMarkBoundaryPathSpec w).withCost fun x _ => 110 * x.1.encode.length + 280) := by
  sep_enter ⟨Q, mV, mE, mBd⟩ with hQne hBdLen hvB heB hpos hmv hme hmb he2 hhdrfit hw
  have hQlen : Q.encode.length = Q.verts.length + Q.edges.length + 2 := by
    simp [Path.encode, encList]; wr_omega
  have hvpos : 0 < Q.verts.length := List.length_pos_of_ne_nil hQne
  have hfirst_eq : Q.verts[0]'hvpos = Q.first := by
    unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_some_head hQne, List.head_eq_getElem_zero]; rfl
  have hlast_eq : Q.verts[Q.verts.length - 1]'(by wr_omega) = Q.last := by
    unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hQne, List.getLast_eq_getElem]; rfl
  sep_step from Q
  sep_step; sep_step; sep_step; sep_step
  have hsplit : Assn.list pos Q.encode =
      (pos ↦ Q.verts.length) * Assn.list (pos + 1) Q.verts *
      (pos + 1 + Q.verts.length ↦ Q.edges.length) *
      Assn.list (pos + 1 + Q.verts.length + 1) Q.edges := by
    simp only [Path.encode, encList, Assn.list_append, Assn.list_cons, List.length_cons, Nat.add_assoc]; ac_rfl
  sep_apply hsplit
  have hv_gd : ∀ t < Q.verts.length, Q.verts.getD (0 + t) 0 < mV.length := fun t ht => by
    rw [Nat.zero_add, List.getD_eq_getElem _ _ ht]; exact hvB _ (List.getElem_mem ht)
  have hv_gdBd : ∀ t < Q.verts.length, Q.verts.getD (0 + t) 0 < mBd.length := fun t ht =>
    hBdLen.symm ▸ hv_gd t ht
  have he_gd : ∀ t < Q.edges.length, Q.edges.getD (0 + t) 0 < mE.length := fun t ht => by
    rw [Nat.zero_add, List.getD_eq_getElem _ _ ht]; exact heB _ (List.getElem_mem ht)
  sep_step from (Q.verts, mV, 0, Q.verts.length)
  sep_step from (Q.verts, mBd, 0, Q.verts.length)
  sep_step from (Q.edges, mE, 0, Q.edges.length)
  sep_apply (Assn.block_succ e2 1)
  sep_apply (Assn.block_succ (e2 + 1) 0)
  simp only [Assn.block_zero]
  sep_step -- f := mem[vp]
  sep_step -- l := mem[vp + vn - 1]
  subst hvn
  rw [hfirst_eq] at hf_1; rw [hlast_eq] at hl; subst hf_1 hl
  sep_step; sep_step
  sep_apply hsplit.symm
  sep_apply (flatPathDescriptor_le_block hdr pos Q)
  sep_run

/-- Mark vertices (`mV`), edges (`mE`), boundary path vertices (`mBd`), and endpoints
`[P_lo.first, P_lo.last, P_{hi-1}.first, P_{hi-1}.last]` (`endsOut[0..3]`) for the slice
`lo .. hi - 1` (`lo + 1 < hi ≤ P.paths.length`) of encoded transaction `tx`. -/
wram_def flatMarkTxSlice (skipP markBdP markStepP : ℕ)
    (tx, lo, hi, mV, mE, mBd, endsOut, hdr) {
  pos := skipP(tx + 1, lo, hdr)
  pos := markBdP(pos, mV, mE, mBd, endsOut, hdr)
  mid := hi - lo - 2
  for i in 0 .. mid {
    pos := markStepP(pos, mV, mE, hdr)
    skip
  }
  pos := markBdP(pos, mV, mE, mBd, endsOut + 2, hdr)
  return pos
}

def flatMarkTxSliceSpec (w : ℕ) : Spec (Transaction × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (P, lo, hi, mV, mE, mBd) args =>
    ⨆ (tx : ℕ) (mvp : ℕ) (mep : ℕ) (mbp : ℕ) (e4 : ℕ) (hdr : ℕ),
    ⌜args = [tx, lo, hi, mvp, mep, mbp, e4, hdr] ∧ lo + 1 < hi ∧ hi ≤ P.paths.length ∧
      mBd.length = mV.length ∧
      (∀ Q ∈ P.paths, Q.verts ≠ [] ∧ (∀ v ∈ Q.verts, v < mV.length) ∧ (∀ e ∈ Q.edges, e < mE.length)) ∧
      tx + P.encode.length < 2 ^ w ∧ mvp + mV.length < 2 ^ w ∧ mep + mE.length < 2 ^ w ∧
      mbp + mBd.length < 2 ^ w ∧ e4 + 4 < 2 ^ w ∧ hdr + 4 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list tx P.encode * Assn.list mvp mV * Assn.list mep mE * Assn.list mbp mBd *
      Assn.block e4 4 * Assn.block hdr 4
  post := fun (P, lo, hi, mV, mE, mBd) args ret =>
    ⨆ (tx : ℕ) (mvp : ℕ) (mep : ℕ) (mbp : ℕ) (e4 : ℕ) (hdr : ℕ),
    let sl := (P.paths.drop lo).take (hi - lo)
    let Plo := P.paths.getD lo ⟨[], []⟩
    let Phi := P.paths.getD (hi - 1) ⟨[], []⟩
    ⌜args = [tx, lo, hi, mvp, mep, mbp, e4, hdr] ∧
      ret = tx + 1 + ((P.paths.take hi).flatMap Path.encode).length⌝ *
      Assn.list tx P.encode *
      Assn.list mvp (flatMarkPathsVerts sl mV) *
      Assn.list mep (flatMarkPathsEdges sl mE) *
      Assn.list mbp (flatMarkPathsVerts [Plo, Phi] mBd) *
      (e4 ↦ Plo.first) * (e4 + 1 ↦ Plo.last) *
      (e4 + 2 ↦ Phi.first) * (e4 + 3 ↦ Phi.last) *
      Assn.block hdr 4

set_option maxHeartbeats 800000 in
theorem flatMarkTxSlice_meets {w : ℕ} {p : Program} {f skipP markBdP markStepP : ℕ}
    (hp : p.procs[f]? = some (flatMarkTxSlice skipP markBdP markStepP))
    (hskip : Meets w p skipP ((flatSkipPathsSpec w).withCost fun ps _ =>
      145 * (ps.flatMap Path.encode).length + 60))
    (hbd : Meets w p markBdP ((flatMarkBoundaryPathSpec w).withCost fun x _ =>
      110 * x.1.encode.length + 280))
    (hstep : Meets w p markStepP ((flatMarkPathStepSpec w).withCost fun x _ =>
      60 * x.1.encode.length + 220)) :
    Meets w p f ((flatMarkTxSliceSpec w).withCost fun x _ =>
      460 * x.1.encode.length + 1000) := by
  sep_enter ⟨P, lo, hi, mV, mE, mBd⟩ with hlohi hhi hBdLen hpaths htx hmv hme hmb he4 hhdrfit hw
  let psPre := P.paths.take lo
  let Plo := P.paths[lo]'(by wr_omega)
  let psMid := (P.paths.drop (lo + 1)).take (hi - lo - 2)
  let Phi := P.paths[hi - 1]'(by wr_omega)
  let psPost := P.paths.drop hi
  have hPlo_eq : P.paths.getD lo ⟨[], []⟩ = Plo := List.getD_eq_getElem _ _ (by wr_omega)
  have hPhi_eq : P.paths.getD (hi - 1) ⟨[], []⟩ = Phi := List.getD_eq_getElem _ _ (by wr_omega)
  have hslice_eq : (P.paths.drop lo).take (hi - lo) = [Plo] ++ psMid ++ [Phi] := by
    refine List.ext_getElem (by simp [psMid]; wr_omega) fun i hi1 hi2 => ?_
    have hi_lt : i < hi - lo := (by simpa using hi1 : i < hi - lo ∧ _).1
    rw [List.getElem_take, List.getElem_drop]
    by_cases h0 : i = 0
    · subst h0; simp [Plo]
    · by_cases hlast : i = hi - lo - 1
      · subst hlast
        have hlen1 : ([Plo] ++ psMid).length = hi - lo - 1 := by simp [psMid]; wr_omega
        rw [List.getElem_append_right (by wr_omega)]
        simp only [hlen1, Nat.sub_self, List.getElem_singleton, Phi]
        congr 1; wr_omega
      · have hlen1 : ([Plo] ++ psMid).length = hi - lo - 1 := by simp [psMid]; wr_omega
        rw [List.getElem_append_left (by wr_omega)]
        cases i with
        | zero => exact (h0 rfl).elim
        | succ k =>
          simp only [List.singleton_append, List.getElem_cons_succ, psMid, List.getElem_take, List.getElem_drop]
          congr 1; wr_omega
  have htake_hi : P.paths.take hi = psPre ++ ([Plo] ++ psMid ++ [Phi]) := by
    rw [← hslice_eq]
    have hsub : P.paths.take lo ++ (P.paths.drop lo).take (hi - lo) = P.paths.take (lo + (hi - lo)) := by
      rw [← List.take_append_drop lo (P.paths.take (lo + (hi - lo)))]
      congr 1
      · rw [List.take_take, Nat.min_eq_left (by wr_omega)]
      · rw [List.drop_take]; congr 1; wr_omega
    rw [show lo + (hi - lo) = hi by wr_omega] at hsub
    exact hsub.symm
  have hdecomp : P.paths = psPre ++ [Plo] ++ psMid ++ [Phi] ++ psPost := by
    have := (List.take_append_drop hi P.paths).symm
    rw [htake_hi] at this
    simpa only [List.append_assoc] using this
  have hPenc_split : Assn.list tx P.encode =
      (tx ↦ P.paths.length) *
      Assn.list (tx + 1) (psPre.flatMap Path.encode) *
      Assn.list (tx + 1 + (psPre.flatMap Path.encode).length) Plo.encode *
      Assn.list (tx + 1 + (psPre.flatMap Path.encode).length + Plo.encode.length) (psMid.flatMap Path.encode) *
      Assn.list (tx + 1 + (psPre.flatMap Path.encode).length + Plo.encode.length + (psMid.flatMap Path.encode).length) Phi.encode *
      Assn.list (tx + 1 + (psPre.flatMap Path.encode).length + Plo.encode.length + (psMid.flatMap Path.encode).length + Phi.encode.length)
        (psPost.flatMap Path.encode) := by
    have he : P.encode = P.paths.length :: (psPre.flatMap Path.encode ++ Plo.encode ++ psMid.flatMap Path.encode ++ Phi.encode ++ psPost.flatMap Path.encode) := by
      simp only [Transaction.encode]; congr 1; rw [hdecomp]
      simp only [List.flatMap_append, List.flatMap_singleton]
    rw [he, Assn.list_cons, Assn.list_append, Assn.list_append, Assn.list_append, Assn.list_append]
    simp only [List.length_append, Nat.add_assoc]; ac_rfl
  have hPenc_len : P.encode.length = 1 + (psPre.flatMap Path.encode).length + Plo.encode.length +
      (psMid.flatMap Path.encode).length + Phi.encode.length + (psPost.flatMap Path.encode).length := by
    have he : P.encode = P.paths.length :: (psPre.flatMap Path.encode ++ Plo.encode ++ psMid.flatMap Path.encode ++ Phi.encode ++ psPost.flatMap Path.encode) := by
      simp only [Transaction.encode]; congr 1; rw [hdecomp]
      simp only [List.flatMap_append, List.flatMap_singleton]
    rw [he]; simp only [List.length_cons, List.length_append]; wr_omega
  have hpreLen : psPre.length = lo := by simp [psPre]; wr_omega
  have hmidLen : psMid.length = hi - lo - 2 := by simp [psMid]; wr_omega
  have hmidCnt := paths_length_le_flatMap_encode psMid
  have hPlo_ok := hpaths Plo (List.getElem_mem _)
  have hPhi_ok := hpaths Phi (List.getElem_mem _)
  have hmid_ok : ∀ Q ∈ psMid, ∀ v ∈ Q.verts, v < mV.length := fun Q hQ =>
    (hpaths Q (List.mem_of_mem_drop (List.mem_of_mem_take hQ))).2.1
  have hmid_okE : ∀ Q ∈ psMid, ∀ e ∈ Q.edges, e < mE.length := fun Q hQ =>
    (hpaths Q (List.mem_of_mem_drop (List.mem_of_mem_take hQ))).2.2
  have he4_split : Assn.block e4 4 = Assn.block e4 2 * Assn.block (e4 + 2) 2 := Assn.block_add e4 2 2
  sep_apply hPenc_split
  sep_apply he4_split
  sep_step from psPre -- pos := skipP(tx + 1, lo, hdr)
  sep_step from (Plo, mV, mE, mBd) -- pos := markBdP(...)
  wr_set mV1 := markSlicePrefix Plo.verts mV 0 Plo.verts.length
  wr_set mE1 := markSlicePrefix Plo.edges mE 0 Plo.edges.length
  wr_set mBd1 := markSlicePrefix Plo.verts mBd 0 Plo.verts.length
  have hmV1_len : mV1.length = mV.length := length_markSlicePrefix ..
  have hmE1_len : mE1.length = mE.length := length_markSlicePrefix ..
  have hmBd1_len : mBd1.length = mV.length := (length_markSlicePrefix ..).trans hBdLen
  sep_step -- mid := hi - lo - 2
  wr_set pMid0 := tx + 1 + (psPre.flatMap Path.encode).length + Plo.encode.length
  have hpos1_eq : pos_1 = pMid0 := by dsimp only [pMid0]; wr_omega
  subst hpos1_eq hmid
  have hmid0 : Assn.list pMid0 (psMid.flatMap Path.encode) =
      Assn.list pMid0 ((psMid.take 0).flatMap Path.encode) *
      Assn.list (pMid0 + ((psMid.take 0).flatMap Path.encode).length) ((psMid.drop 0).flatMap Path.encode) := by simp
  sep_apply hmid0
  sep_for fun i =>
    let preL := ((psMid.take i).flatMap Path.encode).length
    let sufL := ((psMid.drop i).flatMap Path.encode).length
    ⟨[tx, lo, hi, mvp, mep, mbp, e4, hdr, pMid0 + preL, hi - lo - 2, i], i ≤ psMid.length,
      300 * sufL + 110 * Phi.encode.length + 350,
      [tx ↦ P.paths.length,
       Assn.list (tx + 1) (psPre.flatMap Path.encode),
       Assn.list (tx + 1 + (psPre.flatMap Path.encode).length) Plo.encode,
       Assn.list pMid0 ((psMid.take i).flatMap Path.encode),
       Assn.list (pMid0 + preL) ((psMid.drop i).flatMap Path.encode),
       Assn.list (pMid0 + (psMid.flatMap Path.encode).length) Phi.encode,
       Assn.list (pMid0 + (psMid.flatMap Path.encode).length + Phi.encode.length) (psPost.flatMap Path.encode),
       Assn.list mvp (flatMarkPathsVerts (psMid.take i) mV1),
       Assn.list mep (flatMarkPathsEdges (psMid.take i) mE1),
       Assn.list mbp mBd1,
       e4 ↦ Plo.first, e4 + 1 ↦ Plo.last, Assn.block (e4 + 2) 2,
       Assn.block hdr 4]⟩
  · have hi_mid : i < psMid.length := by wr_omega
    let Q := psMid[i]'hi_mid
    have hdrop : psMid.drop i = Q :: psMid.drop (i + 1) := List.drop_eq_getElem_cons hi_mid
    have htake : psMid.take (i + 1) = psMid.take i ++ [Q] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_mid]; rfl
    have hQpos : 2 ≤ Q.encode.length := by simp [Path.encode, encList]; wr_omega
    have htotal : ((psMid.take i).flatMap Path.encode).length + ((psMid.drop i).flatMap Path.encode).length =
        (psMid.flatMap Path.encode).length := by
      rw [← List.length_append, ← List.flatMap_append, List.take_append_drop]
    have hsuf : ((psMid.drop i).flatMap Path.encode).length =
        Q.encode.length + ((psMid.drop (i + 1)).flatMap Path.encode).length := by
      rw [hdrop, List.flatMap_cons, List.length_append]
    have hsp : Assn.list (pMid0 + ((psMid.take i).flatMap Path.encode).length) ((psMid.drop i).flatMap Path.encode) =
        Assn.list (pMid0 + ((psMid.take i).flatMap Path.encode).length) Q.encode *
        Assn.list (pMid0 + ((psMid.take i).flatMap Path.encode).length + Q.encode.length)
          ((psMid.drop (i + 1)).flatMap Path.encode) := by
      rw [hdrop, List.flatMap_cons, Assn.list_append]
    sep_apply hsp
    have hVlen := (flatMarkPathsVerts_length (psMid.take i) mV1).trans hmV1_len
    have hElen := (flatMarkPathsEdges_length (psMid.take i) mE1).trans hmE1_len
    have hQv : ∀ v ∈ Q.verts, v < (flatMarkPathsVerts (psMid.take i) mV1).length := fun v hv =>
      hVlen.symm ▸ hmid_ok Q (List.getElem_mem hi_mid) v hv
    have hQe : ∀ e ∈ Q.edges, e < (flatMarkPathsEdges (psMid.take i) mE1).length := fun e he =>
      hElen.symm ▸ hmid_okE Q (List.getElem_mem hi_mid) e he
    sep_step from (Q, flatMarkPathsVerts (psMid.take i) mV1, flatMarkPathsEdges (psMid.take i) mE1)
    have hjoin : Assn.list pMid0 ((psMid.take i).flatMap Path.encode) *
        Assn.list (pMid0 + ((psMid.take i).flatMap Path.encode).length) Q.encode =
        Assn.list pMid0 ((psMid.take (i + 1)).flatMap Path.encode) := by
      rw [htake, List.flatMap_append, List.flatMap_singleton, Assn.list_append]
    sep_apply hjoin
    have hVnext : markSlicePrefix Q.verts (flatMarkPathsVerts (psMid.take i) mV1) 0 Q.verts.length =
        flatMarkPathsVerts (psMid.take (i + 1)) mV1 := by
      rw [htake, flatMarkPathsVerts_append]; rfl
    have hEnext : markSlicePrefix Q.edges (flatMarkPathsEdges (psMid.take i) mE1) 0 Q.edges.length =
        flatMarkPathsEdges (psMid.take (i + 1)) mE1 := by
      rw [htake, flatMarkPathsEdges_append]; rfl
    have hpreNext : ((psMid.take (i + 1)).flatMap Path.encode).length =
        ((psMid.take i).flatMap Path.encode).length + Q.encode.length := by
      rw [htake, List.flatMap_append, List.flatMap_singleton, List.length_append]
    rw [hVnext, hEnext, hpreNext]
    sep_run
  · rw [show hi - lo - 2 = psMid.length from hmidLen.symm]
    simp only [List.take_length, List.drop_length, List.flatMap_nil]
    have hVlen := (flatMarkPathsVerts_length psMid mV1).trans hmV1_len
    have hElen := (flatMarkPathsEdges_length psMid mE1).trans hmE1_len
    sep_step from (Phi, flatMarkPathsVerts psMid mV1, flatMarkPathsEdges psMid mE1, mBd1)
    have hVfinal : markSlicePrefix Phi.verts (flatMarkPathsVerts psMid mV1) 0 Phi.verts.length =
        flatMarkPathsVerts ((P.paths.drop lo).take (hi - lo)) mV := by
      rw [hslice_eq, flatMarkPathsVerts_append, flatMarkPathsVerts_append]; rfl
    have hEfinal : markSlicePrefix Phi.edges (flatMarkPathsEdges psMid mE1) 0 Phi.edges.length =
        flatMarkPathsEdges ((P.paths.drop lo).take (hi - lo)) mE := by
      rw [hslice_eq, flatMarkPathsEdges_append, flatMarkPathsEdges_append]; rfl
    have hBdfinal : markSlicePrefix Phi.verts mBd1 0 Phi.verts.length =
        flatMarkPathsVerts [P.paths.getD lo ⟨[], []⟩, P.paths.getD (hi - 1) ⟨[], []⟩] mBd := by
      rw [hPlo_eq, hPhi_eq]; rfl
    have hret_eq : pMid0 + (psMid.flatMap Path.encode).length + Phi.encode.length =
        tx + 1 + ((P.paths.take hi).flatMap Path.encode).length := by
      rw [htake_hi]
      simp only [pMid0, List.flatMap_append, List.flatMap_singleton, List.length_append]; wr_omega
    rw [hret_eq] at hpos_1_1; subst hpos_1_1
    sep_apply hPenc_split.symm
    rw [hVfinal, hEfinal, hBdfinal, ← hPlo_eq, ← hPhi_eq]
    sep_run
  · simp only [List.drop_zero, Nat.sub_zero, ← hmidLen]
    have h1 : (P.encode.length : ℤ) =
        (1 : ℤ) + ((psPre.flatMap Path.encode).length : ℤ) + (Plo.encode.length : ℤ) +
          ((psMid.flatMap Path.encode).length : ℤ) + (Phi.encode.length : ℤ) +
          ((psPost.flatMap Path.encode).length : ℤ) := by exact_mod_cast hPenc_len
    have h2 : (psMid.length : ℤ) ≤ ((psMid.flatMap Path.encode).length : ℤ) := Int.ofNat_le.mpr hmidCnt
    wr_omega

/-! ## 5. `flatCheckPathMissesMask` and `flatSelectSurvivingTx` -/

/-- Pure check: none of the vertices of `Q` are marked in `mZ`. -/
def pathMissesMask (Q : Path) (mZ : List ℕ) : Bool :=
  Q.verts.all fun v => decide (mZ.getD v 0 = 0)

lemma pathMissesMask_eq_true_iff (Q : Path) (mZ : List ℕ) :
    pathMissesMask Q mZ = true ↔ ∀ v ∈ Q.verts, mZ.getD v 0 = 0 := by
  simp [pathMissesMask]

private def pathMissesPrefix (vs mZ : List ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => if mZ.getD (vs.getD i 0) 0 ≠ 0 then 0 else pathMissesPrefix vs mZ i

private lemma pathMissesPrefix_eq_one_iff (vs mZ : List ℕ) (k : ℕ) (hk : k ≤ vs.length) :
    pathMissesPrefix vs mZ k = 1 ↔ ∀ i < k, mZ.getD (vs.getD i 0) 0 = 0 := by
  induction k with
  | zero => simp [pathMissesPrefix]
  | succ k ih =>
    simp only [pathMissesPrefix]
    split_ifs with h
    · constructor
      · intro h0; cases h0
      · intro hall; exact (h (hall k (Nat.lt_succ_self k))).elim
    · rw [ih (by wr_omega)]
      constructor
      · intro hall i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hall i hlt
        · by_contra hnz; exact h hnz
      · intro hall i hi; exact hall i (by wr_omega)

private lemma pathMissesPrefix_le_one (vs mZ : List ℕ) (k : ℕ) :
    pathMissesPrefix vs mZ k ≤ 1 := by
  induction k with
  | zero => simp [pathMissesPrefix]
  | succ k ih => simp only [pathMissesPrefix]; split_ifs <;> wr_omega

/-- Check whether one encoded path avoids `mZ`, writing `1` (misses) or `0` (hits) to `mem[res]`
and returning `nextPos`. -/
wram_def flatCheckPathMissesMask (hdrP : ℕ) (pos, mZ, res, hdr) {
  nxt := hdrP(pos, hdr)
  vp := mem[hdr]
  vn := mem[hdr + 1]
  ok := 1
  v := 0
  for i in 0 .. vn {
    v := mem[vp + i]
    if mem[mZ + v] { ok := 0 }
  }
  mem[res] := ok
  return nxt
}

def flatCheckPathMissesMaskSpec (w : ℕ) : Spec (Path × List ℕ) where
  pre := fun (Q, mZ) args => ⨆ (pos : ℕ) (zp : ℕ) (res : ℕ) (hdr : ℕ),
    ⌜args = [pos, zp, res, hdr] ∧ (∀ v ∈ Q.verts, v < mZ.length) ∧
      pos + Q.encode.length < 2 ^ w ∧ zp + mZ.length < 2 ^ w ∧
      res + 1 < 2 ^ w ∧ hdr + 4 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pos Q.encode * Assn.list zp mZ * Assn.block res 1 * Assn.block hdr 4
  post := fun (Q, mZ) args ret => ⨆ (pos : ℕ) (zp : ℕ) (res : ℕ) (hdr : ℕ),
    ⌜args = [pos, zp, res, hdr] ∧ ret = pos + Q.encode.length⌝ *
      Assn.list pos Q.encode * Assn.list zp mZ *
      (res ↦ if pathMissesMask Q mZ then 1 else 0) * Assn.block hdr 4

theorem flatCheckPathMissesMask_meets {w : ℕ} {p : Program} {f hdrP : ℕ}
    (hp : p.procs[f]? = some (flatCheckPathMissesMask hdrP))
    (hhdr : Meets w p hdrP ((flatPathHeaderSpec w).withCost fun _ _ => 100)) :
    Meets w p f ((flatCheckPathMissesMaskSpec w).withCost fun x _ => 80 * x.1.encode.length + 220) := by
  sep_enter ⟨Q, mZ⟩ with hvB hpos hzp hres hhdrfit hw
  have hQlen : Q.encode.length = Q.verts.length + Q.edges.length + 2 := by
    simp [Path.encode, encList]; wr_omega
  sep_step from Q
  sep_step; sep_step; sep_step; sep_step
  have hsplit : Assn.list pos Q.encode =
      (pos ↦ Q.verts.length) * Assn.list (pos + 1) Q.verts *
      (pos + 1 + Q.verts.length ↦ Q.edges.length) *
      Assn.list (pos + 1 + Q.verts.length + 1) Q.edges := by
    simp only [Path.encode, encList, Assn.list_append, Assn.list_cons, List.length_cons, Nat.add_assoc]; ac_rfl
  subst hvn
  sep_apply hsplit
  sep_for (fun i v_t =>
    ⟨[pos, zp, res, hdr, pos + Q.encode.length, pos + 1, Q.verts.length,
      pathMissesPrefix Q.verts mZ i, v_t, i], i ≤ Q.verts.length, 50 * (Q.verts.length - i) + 10,
      [pos ↦ Q.verts.length, Assn.list (pos + 1) Q.verts,
       pos + 1 + Q.verts.length ↦ Q.edges.length,
       Assn.list (pos + 1 + Q.verts.length + 1) Q.edges,
       Assn.list zp mZ, Assn.block res 1,
       hdr ↦ pos + 1, hdr + 1 ↦ Q.verts.length,
       hdr + 2 ↦ pos + 1 + Q.verts.length + 1, hdr + 3 ↦ Q.edges.length]⟩) with v_t
  · have hvlt := hvB _ (List.getElem_mem hhi)
    sep_step -- v := mem[vp + i]
    subst hv
    have hvg : Q.verts[i]'hhi = Q.verts.getD i 0 := (List.getD_eq_getElem _ _ hhi).symm
    have hmz : mZ[Q.verts[i]'hhi]'hvlt = mZ.getD (Q.verts.getD i 0) 0 := by
      rw [← hvg]; exact (List.getD_eq_getElem _ _ hvlt).symm
    sep_step -- if mem[mZ + v]
    · have hnz : mZ.getD (Q.verts.getD i 0) 0 ≠ 0 := hmz ▸ hcond
      sep_step
      simp only [pathMissesPrefix]; split_ifs; rfl
    · have h0 : ¬ (mZ.getD (Q.verts.getD i 0) 0 ≠ 0) := not_not.mpr (hmz ▸ hcond)
      simp only [pathMissesPrefix, h0, ↓reduceIte]
      sep_run
  · have hres_b : Assn.block res 1 = ⨆ v, (res ↦ v) * Assn.block (res + 1) 0 := Assn.block_succ res 0
    sep_apply hres_b; simp only [Assn.block_zero]
    sep_step -- mem[res] := ok
    sep_apply hsplit.symm
    sep_apply (flatPathDescriptor_le_block hdr pos Q)
    have hbit : pathMissesPrefix Q.verts mZ Q.verts.length = if pathMissesMask Q mZ then 1 else 0 := by
      have hle := pathMissesPrefix_le_one Q.verts mZ Q.verts.length
      have hiff := pathMissesPrefix_eq_one_iff Q.verts mZ Q.verts.length le_rfl
      cases hm : pathMissesMask Q mZ
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_contra hne
        have hall := hiff.mp (by wr_omega)
        have ht : pathMissesMask Q mZ = true := (pathMissesMask_eq_true_iff Q mZ).mpr fun v hv => by
          rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩
          rw [← List.getD_eq_getElem _ 0 hi]; exact hall i hi
        rw [hm] at ht; cases ht
      · simp only [↓reduceIte]
        exact hiff.mpr fun i hi => by
          rw [List.getD_eq_getElem _ _ hi]
          exact (pathMissesMask_eq_true_iff Q mZ).mp hm _ (List.getElem_mem hi)
    rw [hbit]
    sep_run

/-- Pure first `targetN` surviving paths of `ps` avoiding `mZ`. -/
def survivingPaths (ps : List Path) (mZ : List ℕ) (targetN : ℕ) : List Path :=
  (ps.filter fun Q => pathMissesMask Q mZ).take targetN

lemma survivingPaths_append_singleton (ps : List Path) (Q : Path) (mZ : List ℕ) (targetN : ℕ) :
    survivingPaths (ps ++ [Q]) mZ targetN =
      if pathMissesMask Q mZ ∧ (survivingPaths ps mZ targetN).length < targetN then
        survivingPaths ps mZ targetN ++ [Q]
      else survivingPaths ps mZ targetN := by
  unfold survivingPaths
  rw [List.filter_append, List.filter_cons, List.filter_nil]
  cases hm : pathMissesMask Q mZ
  · simp
  · simp only [List.length_take]
    by_cases hlt : (ps.filter fun Q => pathMissesMask Q mZ).length < targetN
    · have hmin : min targetN (ps.filter fun Q => pathMissesMask Q mZ).length < targetN := by
        rw [Nat.min_eq_right (by wr_omega)]; exact hlt
      simp only [hmin, true_and, ↓reduceIte]
      rw [List.take_append, List.take_of_length_le (by wr_omega)]
      have hge : 1 ≤ targetN - (ps.filter fun Q => pathMissesMask Q mZ).length := by wr_omega
      cases h : targetN - (ps.filter fun Q => pathMissesMask Q mZ).length with
      | zero => wr_omega
      | succ k => simp
    · have hmin : ¬ (min targetN (ps.filter fun Q => pathMissesMask Q mZ).length < targetN) := by
        rw [Nat.min_eq_left (by wr_omega)]; wr_omega
      simp only [hmin, and_false, ↓reduceIte]
      rw [List.take_append_of_le_length (by wr_omega)]

/-- Extract the first `targetN` paths of `tx` avoiding `mZ` into `qOut`, writing `mem[qOut] := kept`
and returning total encoded length `1 + outLen`. -/
wram_def flatSelectSurvivingTx (checkP copyP : ℕ) (tx, mZ, targetN, qOut, res, hdr) {
  cnt := mem[tx]
  pos := tx + 1
  nxt := 0
  kept := 0
  outPos := 1
  for i in 0 .. cnt {
    nxt := checkP(pos, mZ, res, hdr)
    if mem[res] {
      if kept < targetN {
        unused := copyP(pos, qOut + outPos, nxt - pos)
        outPos := outPos + (nxt - pos)
        kept := kept + 1
        pos := nxt
      } else {
        pos := nxt
      }
    } else {
      pos := nxt
    }
  }
  mem[qOut] := kept
  return outPos
}

def flatSelectSurvivingTxSpec (w : ℕ) : Spec (Transaction × List ℕ × ℕ × List ℕ) where
  pre := fun (P, mZ, targetN, oldOut) args =>
    ⨆ (tx : ℕ) (zp : ℕ) (qOut : ℕ) (res : ℕ) (hdr : ℕ),
    ⌜args = [tx, zp, targetN, qOut, res, hdr] ∧
      (∀ Q ∈ P.paths, ∀ v ∈ Q.verts, v < mZ.length) ∧
      P.encode.length ≤ oldOut.length ∧
      tx + P.encode.length < 2 ^ w ∧ zp + mZ.length < 2 ^ w ∧
      qOut + oldOut.length < 2 ^ w ∧ res + 1 < 2 ^ w ∧ hdr + 4 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list tx P.encode * Assn.list zp mZ * Assn.list qOut oldOut *
      Assn.block res 1 * Assn.block hdr 4
  post := fun (P, mZ, targetN, oldOut) args ret =>
    ⨆ (tx : ℕ) (zp : ℕ) (qOut : ℕ) (res : ℕ) (hdr : ℕ),
    let Q : Transaction := ⟨survivingPaths P.paths mZ targetN⟩
    ⌜args = [tx, zp, targetN, qOut, res, hdr] ∧ ret = Q.encode.length⌝ *
      Assn.list tx P.encode * Assn.list zp mZ *
      Assn.list qOut Q.encode * Assn.list (qOut + Q.encode.length) (oldOut.drop Q.encode.length) *
      Assn.block res 1 * Assn.block hdr 4

private lemma flatMap_encode_length_le_of_sublist {ps₁ ps₂ : List Path} (h : ps₁.Sublist ps₂) :
    (ps₁.flatMap Path.encode).length ≤ (ps₂.flatMap Path.encode).length := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.flatMap_cons, List.length_append]; wr_omega
  | cons_cons a _ ih => simp only [List.flatMap_cons, List.length_append]; wr_omega

theorem flatSelectSurvivingTx_meets {w : ℕ} {p : Program} {f checkP copyP : ℕ}
    (hp : p.procs[f]? = some (flatSelectSurvivingTx checkP copyP))
    (hchk : Meets w p checkP ((flatCheckPathMissesMaskSpec w).withCost fun x _ => 80 * x.1.encode.length + 220))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((flatSelectSurvivingTxSpec w).withCost fun x _ => 360 * x.1.encode.length + 100) := by
  sep_enter ⟨P, mZ, targetN, oldOut⟩ with hvB hold htx hzp hqout hres hhdrfit hw
  let Ps := P.paths
  have henc : P.encode.length = 1 + (Ps.flatMap Path.encode).length := by
    simp [Transaction.encode, Ps]; wr_omega
  have hcnt_le := paths_length_le_flatMap_encode Ps
  have hmem : Assn.list tx P.encode = (tx ↦ Ps.length) * Assn.list (tx + 1) (Ps.flatMap Path.encode) := by
    simp [Transaction.encode, Ps, Assn.list_cons]
  have hq0 : Assn.list qOut oldOut =
      (qOut ↦ oldOut.headD 0) * Assn.list (qOut + 1) (oldOut.drop 1) := by
    cases oldOut with
    | nil => simp [Transaction.encode] at hold
    | cons a rest => simp [Assn.list_cons]
  sep_apply hmem
  sep_apply hq0
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hsplit0 : Assn.list (tx + 1) (Ps.flatMap Path.encode) =
      Assn.list (tx + 1) ((Ps.take 0).flatMap Path.encode) *
      Assn.list (tx + 1 + ((Ps.take 0).flatMap Path.encode).length) ((Ps.drop 0).flatMap Path.encode) := by simp
  have hout0 : Assn.list (qOut + 1) (oldOut.drop 1) =
      Assn.list (qOut + 1) ((survivingPaths (Ps.take 0) mZ targetN).flatMap Path.encode) *
      Assn.list (qOut + 1 + ((survivingPaths (Ps.take 0) mZ targetN).flatMap Path.encode).length)
        (oldOut.drop (1 + ((survivingPaths (Ps.take 0) mZ targetN).flatMap Path.encode).length)) := by
    simp [survivingPaths]
  have hsurv0_len : (survivingPaths (Ps.take 0) mZ targetN).length = 0 := by simp [survivingPaths]
  have hsurv0_enc : ((survivingPaths (Ps.take 0) mZ targetN).flatMap Path.encode).length = 0 := by
    simp [survivingPaths]
  sep_apply hsplit0
  sep_apply hout0
  sep_for (fun i (t : ℕ × ℕ) =>
    let preLen := ((Ps.take i).flatMap Path.encode).length
    let sufLen := ((Ps.drop i).flatMap Path.encode).length
    let surv := survivingPaths (Ps.take i) mZ targetN
    let outL := (surv.flatMap Path.encode).length
    ⟨[tx, zp, targetN, qOut, res, hdr, Ps.length, tx + 1 + preLen, t.1, surv.length, 1 + outL, i, t.2],
      i ≤ Ps.length, 340 * sufLen + 20,
      [tx ↦ Ps.length, Assn.list zp mZ, qOut ↦ oldOut.headD 0,
       Assn.list (tx + 1) ((Ps.take i).flatMap Path.encode),
       Assn.list (tx + 1 + preLen) ((Ps.drop i).flatMap Path.encode),
       Assn.list (qOut + 1) (surv.flatMap Path.encode),
       Assn.list (qOut + 1 + outL) (oldOut.drop (1 + outL)),
       Assn.block res 1, Assn.block hdr 4]⟩) with ⟨nxt_t, un_t⟩
  · let Q := Ps[i]'hhi
    have hdrop : Ps.drop i = Q :: Ps.drop (i + 1) := List.drop_eq_getElem_cons hhi
    have htake : Ps.take (i + 1) = Ps.take i ++ [Q] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi]; rfl
    have hQpos : 2 ≤ Q.encode.length := by simp [Path.encode, encList]; wr_omega
    have htotal : ((Ps.take i).flatMap Path.encode).length + ((Ps.drop i).flatMap Path.encode).length =
        (Ps.flatMap Path.encode).length := by
      rw [← List.length_append, ← List.flatMap_append, List.take_append_drop]
    have hsuf : ((Ps.drop i).flatMap Path.encode).length =
        Q.encode.length + ((Ps.drop (i + 1)).flatMap Path.encode).length := by
      rw [hdrop, List.flatMap_cons, List.length_append]
    have hsurv_sub : (survivingPaths (Ps.take i) mZ targetN).Sublist (Ps.take i) :=
      (List.take_sublist _ _).trans (List.filter_sublist)
    have hout_le : ((survivingPaths (Ps.take i) mZ targetN).flatMap Path.encode).length ≤
        ((Ps.take i).flatMap Path.encode).length := flatMap_encode_length_le_of_sublist hsurv_sub
    have hsurv_len_le : (survivingPaths (Ps.take i) mZ targetN).length ≤
        ((survivingPaths (Ps.take i) mZ targetN).flatMap Path.encode).length :=
      paths_length_le_flatMap_encode _
    have hsp : Assn.list (tx + 1 + ((Ps.take i).flatMap Path.encode).length) ((Ps.drop i).flatMap Path.encode) =
        Assn.list (tx + 1 + ((Ps.take i).flatMap Path.encode).length) Q.encode *
        Assn.list (tx + 1 + ((Ps.take i).flatMap Path.encode).length + Q.encode.length)
          ((Ps.drop (i + 1)).flatMap Path.encode) := by
      rw [hdrop, List.flatMap_cons, Assn.list_append]
    have hvQ : ∀ v ∈ Q.verts, v < mZ.length := hvB Q (List.getElem_mem hhi)
    sep_apply hsp
    sep_step from (Q, mZ) -- nxt := checkP(...)
    have hres_blk : (res ↦ if pathMissesMask Q mZ then 1 else 0) ≤ Assn.block res 1 := by
      simpa using (Assn.list_le_block (a := res) (l := [if pathMissesMask Q mZ then 1 else 0]) rfl)
    have hjoinTx : Assn.list (tx + 1) ((Ps.take i).flatMap Path.encode) *
        Assn.list (tx + 1 + ((Ps.take i).flatMap Path.encode).length) Q.encode =
        Assn.list (tx + 1) ((Ps.take (i + 1)).flatMap Path.encode) := by
      rw [htake, List.flatMap_append, List.flatMap_singleton, Assn.list_append]
    have hpreNext : ((Ps.take (i + 1)).flatMap Path.encode).length =
        ((Ps.take i).flatMap Path.encode).length + Q.encode.length := by
      rw [htake, List.flatMap_append, List.flatMap_singleton, List.length_append]
    sep_step -- if mem[res]
    · have hpm : pathMissesMask Q mZ = true := by
        cases hm : pathMissesMask Q mZ
        · simp [hm] at hcond
        · rfl
      sep_apply hres_blk
      sep_step -- if kept < targetN
      · wr_set outL := ((survivingPaths (Ps.take i) mZ targetN).flatMap Path.encode).length
        have hdrop_split : Assn.list (qOut + 1 + outL) (oldOut.drop (1 + outL)) =
            Assn.list (qOut + 1 + outL) ((oldOut.drop (1 + outL)).take Q.encode.length) *
            Assn.list (qOut + 1 + (outL + Q.encode.length)) (oldOut.drop (1 + (outL + Q.encode.length))) := by
          have htlen : ((oldOut.drop (1 + outL)).take Q.encode.length).length = Q.encode.length := by
            simp only [List.length_take, List.length_drop]; wr_omega
          conv_lhs => rw [← List.take_append_drop Q.encode.length (oldOut.drop (1 + outL))]
          rw [Assn.list_append, htlen, List.drop_drop]
          have h1 : qOut + 1 + outL + Q.encode.length = qOut + 1 + (outL + Q.encode.length) := by wr_omega
          have h2 : 1 + outL + Q.encode.length = 1 + (outL + Q.encode.length) := by wr_omega
          rw [h1, h2]
        sep_apply hdrop_split
        sep_step from (Q.encode, (oldOut.drop (1 + outL)).take Q.encode.length)
        sep_apply hjoinTx
        have hsurv_step : survivingPaths (Ps.take (i + 1)) mZ targetN =
            survivingPaths (Ps.take i) mZ targetN ++ [Q] := by
          rw [htake, survivingPaths_append_singleton, ite_eq_left ⟨hpm, hcond_1⟩]
        have hout_join : Assn.list (qOut + 1) ((survivingPaths (Ps.take i) mZ targetN).flatMap Path.encode) *
            Assn.list (qOut + 1 + outL) Q.encode =
            Assn.list (qOut + 1) ((survivingPaths (Ps.take (i + 1)) mZ targetN).flatMap Path.encode) := by
          rw [hsurv_step, List.flatMap_append, List.flatMap_singleton, Assn.list_append]
        sep_apply hout_join
        have hout_next : ((survivingPaths (Ps.take (i + 1)) mZ targetN).flatMap Path.encode).length =
            outL + Q.encode.length := by
          rw [hsurv_step, List.flatMap_append, List.flatMap_singleton, List.length_append]
        have hlen_next : (survivingPaths (Ps.take (i + 1)) mZ targetN).length =
            (survivingPaths (Ps.take i) mZ targetN).length + 1 := by
          rw [hsurv_step, List.length_append]; simp
        sep_step; sep_step
        rw [h_2, Nat.add_assoc, ← hout_next] at houtPos; rw [← hlen_next] at hkept; subst houtPos hkept
        rw [← hout_next, Nat.add_assoc (tx + 1), ← hpreNext]
        sep_step
      · sep_apply hjoinTx
        have hsurv_step : survivingPaths (Ps.take (i + 1)) mZ targetN =
            survivingPaths (Ps.take i) mZ targetN := by
          rw [htake, survivingPaths_append_singleton]
          simp only [hpm, show ¬ ((survivingPaths (Ps.take i) mZ targetN).length < targetN) by wr_omega,
            and_false, ↓reduceIte]
        rw [hsurv_step, hpreNext]
        sep_run
    · have hpm : pathMissesMask Q mZ = false := by
        cases hm : pathMissesMask Q mZ
        · rfl
        · simp [hm] at hcond
      sep_apply hres_blk
      sep_apply hjoinTx
      have hsurv_step : survivingPaths (Ps.take (i + 1)) mZ targetN =
          survivingPaths (Ps.take i) mZ targetN := by
        rw [htake, survivingPaths_append_singleton, hpm]
        simp
      rw [hsurv_step, hpreNext]
      sep_run
  · simp only [List.take_length, List.drop_length, List.flatMap_nil]
    sep_step -- mem[qOut] := kept
    sep_apply hmem.symm
    wr_set Q : Transaction := ⟨survivingPaths Ps mZ targetN⟩
    have hQjoin : (qOut ↦ (survivingPaths Ps mZ targetN).length) *
        Assn.list (qOut + 1) ((survivingPaths Ps mZ targetN).flatMap Path.encode) =
        Assn.list qOut Q.encode := by
      simp [Q, Transaction.encode, Assn.list_cons]
    have hQlen : Q.encode.length = 1 + ((survivingPaths Ps mZ targetN).flatMap Path.encode).length := by
      simp [Q, Transaction.encode]; wr_omega
    sep_apply hQjoin
    have ha : qOut + 1 + ((survivingPaths Ps mZ targetN).flatMap Path.encode).length = qOut + Q.encode.length := by wr_omega
    rw [ha, ← hQlen]
    sep_run
  · simp only [List.drop_zero]; wr_omega

/-! ## 6. Bundled deterministic module `flatTxSliceMod` -/

def flatTxSliceMod : Module String :=
  ⟨[("flat_ts_path_header", fun _ => flatPathHeader),
    ("flat_ts_mark_slice", fun _ => markSlice),
    ("flat_ts_copy", fun _ => copy),
    ("flat_ts_skip_paths", fun idx => flatSkipPaths (idx "flat_ts_path_header")),
    ("flat_ts_extract_slice", fun idx => flatExtractTxSlice
      (idx "flat_ts_skip_paths") (idx "flat_ts_copy")),
    ("flat_ts_mark_path_step", fun idx => flatMarkPathStep
      (idx "flat_ts_path_header") (idx "flat_ts_mark_slice")),
    ("flat_ts_mark_path_verts", fun idx => flatMarkPathVertsOnly
      (idx "flat_ts_path_header") (idx "flat_ts_mark_slice")),
    ("flat_ts_mark_all_verts", fun idx => flatMarkAllPathsVerts
      (idx "flat_ts_mark_path_verts")),
    ("flat_ts_mark_bd_path", fun idx => flatMarkBoundaryPath
      (idx "flat_ts_path_header") (idx "flat_ts_mark_slice")),
    ("flat_ts_mark_slice_tx", fun idx => flatMarkTxSlice
      (idx "flat_ts_skip_paths") (idx "flat_ts_mark_bd_path") (idx "flat_ts_mark_path_step")),
    ("flat_ts_check_path_mask", fun idx => flatCheckPathMissesMask (idx "flat_ts_path_header")),
    ("flat_ts_select_surviving", fun idx => flatSelectSurvivingTx
      (idx "flat_ts_check_path_mask") (idx "flat_ts_copy"))]⟩

theorem flatTxSliceMod_deterministic :
    flatTxSliceMod.NoRand ∧ flatTxSliceMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [flatTxSliceMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [flatPathHeader, markSlice, copy, flatSkipPaths, flatExtractTxSlice,
        flatMarkPathStep, flatMarkPathVertsOnly, flatMarkAllPathsVerts, flatMarkBoundaryPath,
        flatMarkTxSlice, flatCheckPathMissesMask, flatSelectSurvivingTx,
        forRange, forUp, Stmt.NoRand]
  · decide

end

end MinorDecomp.Wall

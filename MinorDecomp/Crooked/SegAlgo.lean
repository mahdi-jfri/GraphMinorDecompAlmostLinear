module

public import MinorDecomp.Crooked.SelectMath
public import MinorDecomp.Crooked.AugAlgo
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Segment Extraction and Final Transaction Emission (Lemma 12.1)

This file implements and verifies the linear-time Word-RAM procedures that bridge the
`pathsOnAllowedPairs` witness `Transaction.encode ⟨Ps⟩` to the flat segment/slice representation
used by the restriction loops of **Lemma 12.1** (`lem:r5s-selector`, Section 12), and
emit the final proper crooked transaction `T.encode` directly from the read-only witness buffer:

1. `buildSitePos`: builds the lookup table `sitePosTable S` mapping each `v < S.graph.n` to
   `S.sites.idxOf v` (`< |Ω|` for society vertices, `= |Ω|` for non-society vertices) in
   `O(|V(G)| + |Ω|)` time.
2. `copySliceWords`: copies a contiguous slice `(buf.drop off).take len` out of a read-only
   `Assn.list bufPtr buf` without splitting the list assertion, in `O(len)` time.
3. `findFirstOrigBuf` / `findLastOrigBuf`: find `firstOrigIdx S P` and `lastOrigIdx S P` directly
   in the read-only encoded transaction buffer in `O(|P.verts|)` time.
4. `writeOneSegRec` / `extractOnePathSegs` / `extractSegments`: trim all `u` paths of `Ps`, split
   them at every visited society vertex into 6-word records
   `(startPos, endPos, isCap, vOff, eOff, eLen)` matching `flattenChains F`, populate
   `capAt[min(startPos, endPos)]`, and initialize `slicesPtr` and `pairsPtr`, all in
   `O(|Ω| + |txWords| + u)` time.
5. `emitFinalTx`: emits `T.encode` for a chosen list of `q` unit segments directly from the
   read-only `txPtr` and `segsPtr` arrays in `O(q + |T.encode|)` time.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-! ## Section 1: Pure helpers for `Society.encode`, `sitePosTable`, and `Transaction.encode` -/

/-- Lookup table of length `S.graph.n` sending each `v < S.graph.n` to `S.sites.idxOf v`. -/
def sitePosTable (S : Society) : List ℕ :=
  List.ofFn fun v : Fin S.graph.n => S.sites.idxOf v.1

theorem sitePosTable_length (S : Society) : (sitePosTable S).length = S.graph.n := by
  simp [sitePosTable]

theorem sitePosTable_getElem {S : Society} {v : ℕ} (hv : v < S.graph.n) :
    (sitePosTable S)[v]'(by simp [sitePosTable, hv]) = S.sites.idxOf v := by
  simp [sitePosTable]

private theorem society_encode_len (S : Society) :
    S.encode.length = 3 + 2 * S.graph.m + S.sites.length := by
  rw [society_encode_split]
  simp only [List.length_append, List.length_cons, List.length_nil, flatEdgePairs_length]
  simp only [Graph.m]; wr_omega

theorem society_encode_getElem_gN (S : Society) :
    S.encode[0]'(by rw [society_encode_len]; wr_omega) = S.graph.n := by
  have h := society_encode_split S
  simp only [h, List.cons_append, List.getElem_cons_zero]

theorem society_encode_getElem_gM (S : Society) :
    S.encode[1]'(by rw [society_encode_len]; wr_omega) = S.graph.m := by
  have h := society_encode_split S
  simp only [h, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero]

theorem society_encode_getElem_sitesLen (S : Society) :
    S.encode[2 + 2 * S.graph.m]'(by rw [society_encode_len]; wr_omega) = S.sites.length := by
  have h : S.encode = ([S.graph.n, S.graph.m] ++ flatEdgePairs S.graph.edges) ++
      (S.sites.length :: S.sites) := by
    rw [society_encode_split]; simp [List.append_assoc]
  have hl : ([S.graph.n, S.graph.m] ++ flatEdgePairs S.graph.edges).length = 2 + 2 * S.graph.m := by
    simp only [List.length_append, List.length_cons, List.length_nil, flatEdgePairs_length, Graph.m]
  conv_lhs => simp only [h]
  rw [List.getElem_append_right (by wr_omega)]
  have hsub : 2 + 2 * S.graph.m - ([S.graph.n, S.graph.m] ++ flatEdgePairs S.graph.edges).length = 0 := by wr_omega
  simp only [hsub, List.getElem_cons_zero]

theorem society_encode_getElem_site {S : Society} {c : ℕ} (hc : c < S.sites.length) :
    S.encode[2 + 2 * S.graph.m + 1 + c]'(by rw [society_encode_len]; wr_omega) = S.sites[c]'hc := by
  have h : S.encode = ([S.graph.n, S.graph.m] ++ flatEdgePairs S.graph.edges ++ [S.sites.length]) ++
      S.sites := by
    rw [society_encode_split]
  have hl : ([S.graph.n, S.graph.m] ++ flatEdgePairs S.graph.edges ++ [S.sites.length]).length =
      2 + 2 * S.graph.m + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil, flatEdgePairs_length, Graph.m]
  conv_lhs => simp only [h]
  rw [List.getElem_append_right (by wr_omega)]
  have hsub : 2 + 2 * S.graph.m + 1 + c -
      ([S.graph.n, S.graph.m] ++ flatEdgePairs S.graph.edges ++ [S.sites.length]).length = c := by wr_omega
  simp only [hsub]

/-- Word offset of path `k` inside `(Transaction.mk Ps).encode`. -/
def pathWordOff (Ps : List Path) (k : ℕ) : ℕ :=
  1 + ((Ps.take k).flatMap Path.encode).length

theorem pathWordOff_zero (Ps : List Path) : pathWordOff Ps 0 = 1 := by
  simp [pathWordOff]

theorem pathWordOff_succ {Ps : List Path} {k : ℕ} (hk : k < Ps.length) :
    pathWordOff Ps (k + 1) = pathWordOff Ps k + (Path.encode (Ps[k]'hk)).length := by
  simp only [pathWordOff, List.take_succ_eq_append_getElem hk, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
  wr_omega

theorem path_encode_length (P : Path) :
    (Path.encode P).length = 2 + P.verts.length + P.edges.length := by
  simp [Path.encode, encList]; wr_omega

theorem tx_encode_split_at {Ps : List Path} {k : ℕ} (hk : k < Ps.length) :
    (Transaction.mk Ps).encode =
      (Ps.length :: (Ps.take k).flatMap Path.encode) ++
      Path.encode (Ps[k]'hk) ++
      (Ps.drop (k + 1)).flatMap Path.encode := by
  have hPs : Ps = Ps.take k ++ Ps[k]'hk :: Ps.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k Ps]
    rw [List.drop_eq_getElem_cons hk]
  conv_lhs => unfold Transaction.encode; rw [hPs]
  simp only [List.flatMap_append, List.flatMap_cons, List.cons_append, List.append_assoc]
  have hlen : (Ps.take k ++ Ps[k]'hk :: Ps.drop (k + 1)).length = Ps.length := by
    rw [← hPs]
  rw [hlen]

theorem pathWordOff_add_le_tx_length {Ps : List Path} {k : ℕ} (hk : k < Ps.length) :
    pathWordOff Ps k + (Path.encode (Ps[k]'hk)).length ≤ (Transaction.mk Ps).encode.length := by
  rw [tx_encode_split_at hk]
  simp only [List.length_append, List.length_cons, pathWordOff]
  wr_omega

theorem tx_encode_getElem_vLen {Ps : List Path} {k : ℕ} (hk : k < Ps.length) :
    (Transaction.mk Ps).encode[pathWordOff Ps k]'(by
      have := pathWordOff_add_le_tx_length hk; have := path_encode_length (Ps[k]'hk); wr_omega) =
      (Ps[k]'hk).verts.length := by
  have hsp := tx_encode_split_at hk
  have hpre : (Ps.length :: (Ps.take k).flatMap Path.encode).length = pathWordOff Ps k := by
    simp [pathWordOff]; wr_omega
  conv_lhs => simp only [hsp, List.append_assoc]
  rw [List.getElem_append_right (by wr_omega), List.getElem_append_left (by
    rw [path_encode_length]; wr_omega)]
  simp only [hpre, Nat.sub_self, Path.encode, encList, List.cons_append, List.getElem_cons_zero]

theorem tx_encode_getElem_vert {Ps : List Path} {k i : ℕ} (hk : k < Ps.length)
    (hi : i < (Ps[k]'hk).verts.length) :
    (Transaction.mk Ps).encode[pathWordOff Ps k + 1 + i]'(by
      have := pathWordOff_add_le_tx_length hk; have := path_encode_length (Ps[k]'hk); wr_omega) =
      (Ps[k]'hk).verts[i]'hi := by
  have hsp := tx_encode_split_at hk
  have hpre : (Ps.length :: (Ps.take k).flatMap Path.encode).length = pathWordOff Ps k := by
    simp [pathWordOff]; wr_omega
  conv_lhs => simp only [hsp, List.append_assoc]
  rw [List.getElem_append_right (by wr_omega), List.getElem_append_left (by
    rw [path_encode_length]; wr_omega)]
  simp only [hpre, show pathWordOff Ps k + 1 + i - pathWordOff Ps k = i + 1 by wr_omega,
    Path.encode, encList, List.cons_append, List.getElem_cons_succ]
  rw [List.getElem_append_left hi]

theorem tx_encode_getElem_eLen {Ps : List Path} {k : ℕ} (hk : k < Ps.length) :
    (Transaction.mk Ps).encode[pathWordOff Ps k + 1 + (Ps[k]'hk).verts.length]'(by
      have := pathWordOff_add_le_tx_length hk; have := path_encode_length (Ps[k]'hk); wr_omega) =
      (Ps[k]'hk).edges.length := by
  have hsp := tx_encode_split_at hk
  have hpre : (Ps.length :: (Ps.take k).flatMap Path.encode).length = pathWordOff Ps k := by
    simp [pathWordOff]; wr_omega
  conv_lhs => simp only [hsp, List.append_assoc]
  rw [List.getElem_append_right (by wr_omega), List.getElem_append_left (by
    rw [path_encode_length]; wr_omega)]
  simp only [hpre, show pathWordOff Ps k + 1 + (Ps[k]'hk).verts.length - pathWordOff Ps k =
    (Ps[k]'hk).verts.length + 1 by wr_omega, Path.encode, encList, List.cons_append, List.getElem_cons_succ]
  rw [List.getElem_append_right (le_refl _)]
  simp

theorem tx_encode_getElem_edge {Ps : List Path} {k i : ℕ} (hk : k < Ps.length)
    (hi : i < (Ps[k]'hk).edges.length) :
    (Transaction.mk Ps).encode[pathWordOff Ps k + 2 + (Ps[k]'hk).verts.length + i]'(by
      have := pathWordOff_add_le_tx_length hk; have := path_encode_length (Ps[k]'hk); wr_omega) =
      (Ps[k]'hk).edges[i]'hi := by
  have hsp := tx_encode_split_at hk
  have hpre : (Ps.length :: (Ps.take k).flatMap Path.encode).length = pathWordOff Ps k := by
    simp [pathWordOff]; wr_omega
  conv_lhs => simp only [hsp, List.append_assoc]
  rw [List.getElem_append_right (by wr_omega), List.getElem_append_left (by
    rw [path_encode_length]; wr_omega)]
  simp only [hpre, show pathWordOff Ps k + 2 + (Ps[k]'hk).verts.length + i - pathWordOff Ps k =
    (Ps[k]'hk).verts.length + 1 + i + 1 by wr_omega, Path.encode, encList, List.cons_append,
    List.getElem_cons_succ]
  rw [List.getElem_append_right (by wr_omega)]
  simp [show (Ps[k]'hk).verts.length + 1 + i - (Ps[k]'hk).verts.length = i + 1 by wr_omega]

theorem tx_encode_drop_take_verts {Ps : List Path} {k lo hi : ℕ} (hk : k < Ps.length)
    (hlo : lo ≤ hi) (hhi : hi < (Ps[k]'hk).verts.length) :
    (((Transaction.mk Ps).encode.drop (pathWordOff Ps k + 1 + lo)).take (hi - lo + 1)) =
      (slicePath (Ps[k]'hk) lo hi).verts := by
  have hbound := pathWordOff_add_le_tx_length hk
  have hplen := path_encode_length (Ps[k]'hk)
  apply List.ext_getElem
  · simp [slicePath_verts_length hlo hhi]; wr_omega
  · intro i hi1 hi2
    have hilt : i < hi - lo + 1 := by rw [slicePath_verts_length hlo hhi] at hi2; exact hi2
    rw [List.getElem_take, List.getElem_drop, slicePath_verts_getElem hlo hhi hi2]
    have hidx : pathWordOff Ps k + 1 + lo + i = pathWordOff Ps k + 1 + (lo + i) := by wr_omega
    simp only [hidx]
    exact tx_encode_getElem_vert hk (by wr_omega)

theorem tx_encode_drop_take_edges {Ps : List Path} {k lo hi : ℕ} (hk : k < Ps.length)
    (hlo : lo ≤ hi) (hhi : hi ≤ (Ps[k]'hk).edges.length) :
    (((Transaction.mk Ps).encode.drop
        (pathWordOff Ps k + 2 + (Ps[k]'hk).verts.length + lo)).take (hi - lo)) =
      (slicePath (Ps[k]'hk) lo hi).edges := by
  have hbound := pathWordOff_add_le_tx_length hk
  have hplen := path_encode_length (Ps[k]'hk)
  apply List.ext_getElem
  · simp [slicePath_edges_length hlo hhi]; wr_omega
  · intro i hi1 hi2
    have hilt : i < hi - lo := by simp [slicePath_edges_length hlo hhi] at hi2; exact hi2
    rw [List.getElem_take, List.getElem_drop, slicePath_edges_getElem hlo hhi hi2]
    have hidx : pathWordOff Ps k + 2 + (Ps[k]'hk).verts.length + lo + i =
        pathWordOff Ps k + 2 + (Ps[k]'hk).verts.length + (lo + i) := by wr_omega
    simp only [hidx]
    exact tx_encode_getElem_edge hk (by wr_omega)

/-- 6-word flat record for a `PathSeg`: `[startPos, endPos, isCap, vOff, eOff, eLen]`. -/
def segRecWords (Ps : List Path) (s : PathSeg) : List ℕ :=
  let pOff := pathWordOff Ps s.pathIdx
  let vLen := (Ps.getD s.pathIdx ⟨[], []⟩).verts.length
  [s.startPos, s.endPos, if s.isCap then 1 else 0,
   pOff + 1 + s.lo, pOff + 2 + vLen + s.lo, s.hi - s.lo]

/-- Flat `6 * segs.length`-word representation of a `List PathSeg`. -/
def flatSegRecs (Ps : List Path) (segs : List PathSeg) : List ℕ :=
  segs.flatMap (segRecWords Ps)

theorem flatSegRecs_length (Ps : List Path) (segs : List PathSeg) :
    (flatSegRecs Ps segs).length = 6 * segs.length := by
  induction segs with
  | nil => simp [flatSegRecs]
  | cons s tl ih => simp [flatSegRecs, segRecWords] at ih ⊢; wr_omega

theorem flatSegRecs_append (Ps : List Path) (s₁ s₂ : List PathSeg) :
    flatSegRecs Ps (s₁ ++ s₂) = flatSegRecs Ps s₁ ++ flatSegRecs Ps s₂ := by
  simp [flatSegRecs]

theorem flatSegRecs_getElem {Ps : List Path} {segs : List PathSeg} {g r : ℕ}
    (hg : g < segs.length) (hr : r < 6) :
    (flatSegRecs Ps segs)[6 * g + r]'(by rw [flatSegRecs_length]; wr_omega) =
      (segRecWords Ps (segs[g]'hg))[r]'(by simp [segRecWords, hr]) := by
  induction segs generalizing g with
  | nil => simp at hg
  | cons s tl ih =>
    cases g with
    | zero =>
      simp only [flatSegRecs, List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by simp [segRecWords, hr])]
    | succ g' =>
      simp only [flatSegRecs, List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp [segRecWords]; wr_omega)]
      have hidx : 6 * (g' + 1) + r - (segRecWords Ps s).length = 6 * g' + r := by
        simp [segRecWords]; wr_omega
      simp only [hidx]
      exact ih (by simpa using hg)

/-- Single-segment update to the `capAt` lookup array (`capAt[min(startPos, endPos)] := g` if cap). -/
def updateCapAt (capAt : List ℕ) (g : ℕ) (s : PathSeg) : List ℕ :=
  if s.isCap then capAt.set (min s.startPos s.endPos) g else capAt

/-- Sequential `capAt` updates over a list of segments starting at index `base`. -/
def applyCapAt (capAt : List ℕ) (base : ℕ) : List PathSeg → List ℕ
  | [] => capAt
  | s :: tl => applyCapAt (updateCapAt capAt base s) (base + 1) tl

theorem updateCapAt_length (capAt : List ℕ) (g : ℕ) (s : PathSeg) :
    (updateCapAt capAt g s).length = capAt.length := by
  unfold updateCapAt; split_ifs <;> simp

theorem applyCapAt_length (capAt : List ℕ) (base : ℕ) (segs : List PathSeg) :
    (applyCapAt capAt base segs).length = capAt.length := by
  induction segs generalizing capAt base with
  | nil => rfl
  | cons s tl ih => simp only [applyCapAt, ih, updateCapAt_length]

theorem applyCapAt_append (capAt : List ℕ) (base : ℕ) (s₁ s₂ : List PathSeg) :
    applyCapAt capAt base (s₁ ++ s₂) =
      applyCapAt (applyCapAt capAt base s₁) (base + s₁.length) s₂ := by
  induction s₁ generalizing capAt base with
  | nil => simp [applyCapAt]
  | cons s tl ih =>
    simp only [List.cons_append, applyCapAt, List.length_cons, ih, Nat.add_assoc, Nat.add_comm 1]

theorem applyCapAt_spec {capAt : List ℕ} {base : ℕ} {segs : List PathSeg}
    (hbound : ∀ s ∈ segs, s.isCap = true → min s.startPos s.endPos < capAt.length)
    (hinj : ∀ i (hi : i < segs.length) j (hj : j < segs.length), i ≠ j →
      (segs[i]'hi).isCap = true → (segs[j]'hj).isCap = true →
      min (segs[i]'hi).startPos (segs[i]'hi).endPos ≠
        min (segs[j]'hj).startPos (segs[j]'hj).endPos) :
    (∀ i (hi : i < segs.length) (hci : (segs[i]'hi).isCap = true),
      (applyCapAt capAt base segs)[min (segs[i]'hi).startPos (segs[i]'hi).endPos]'(by
        rw [applyCapAt_length]; exact hbound _ (List.getElem_mem hi) hci) = base + i) ∧
    (∀ pos (hpos : pos < capAt.length),
      (∀ s ∈ segs, s.isCap = true → min s.startPos s.endPos ≠ pos) →
      (applyCapAt capAt base segs)[pos]'(by rw [applyCapAt_length]; exact hpos) = capAt[pos]'hpos) := by
  induction segs generalizing capAt base with
  | nil =>
    refine ⟨fun _ hi => by simp at hi, fun pos hpos _ => rfl⟩
  | cons s tl ih =>
    have hbd_tl : ∀ s' ∈ tl, s'.isCap = true → min s'.startPos s'.endPos < (updateCapAt capAt base s).length := by
      intro s' hs' hc; rw [updateCapAt_length]; exact hbound s' (List.mem_cons_of_mem _ hs') hc
    have hinj_tl : ∀ i (hi : i < tl.length) j (hj : j < tl.length), i ≠ j →
        (tl[i]'hi).isCap = true → (tl[j]'hj).isCap = true →
        min (tl[i]'hi).startPos (tl[i]'hi).endPos ≠ min (tl[j]'hj).startPos (tl[j]'hj).endPos := by
      intro i hi j hj hne h1 h2
      exact hinj (i + 1) (by simpa using hi) (j + 1) (by simpa using hj) (by wr_omega) h1 h2
    obtain ⟨ih1, ih2⟩ := ih (base := base + 1) hbd_tl hinj_tl
    constructor
    · intro i hi hci
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hci ⊢
        have hnone : ∀ s' ∈ tl, s'.isCap = true →
            min s'.startPos s'.endPos ≠ min s.startPos s.endPos := by
          intro s' hs' hcs'
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs'
          exact (hinj 0 (by simp) (j + 1) (by simpa using hj) (by wr_omega) hci hcs').symm
        have h2 := ih2 (min s.startPos s.endPos) (by
          rw [updateCapAt_length]; exact hbound s List.mem_cons_self hci) hnone
        simp only [applyCapAt]
        rw [h2]
        simp only [updateCapAt, hci, ↓reduceIte, List.getElem_set_self, Nat.add_zero]
      | succ i' =>
        simp only [List.getElem_cons_succ, applyCapAt] at hci ⊢
        have h1 := ih1 i' (by simpa using hi) hci
        simpa [Nat.add_assoc, Nat.add_comm 1] using h1
    · intro pos hpos hnone
      have h2 := ih2 pos (by rw [updateCapAt_length]; exact hpos)
        (fun s' hs' hcs' => hnone s' (List.mem_cons_of_mem _ hs') hcs')
      simp only [applyCapAt]
      rw [h2]
      simp only [updateCapAt]
      split_ifs with hcs
      · have hne : min s.startPos s.endPos ≠ pos := hnone s List.mem_cons_self hcs
        rw [List.getElem_set_ne hne]
      · rfl

/-! ## Section 2: `buildSitePos` -/

/-- Build `sitePosTable S` at `posPtr[0 .. gN - 1]`, keeping `Assn.list sPtr S.encode` intact. -/
wram_def buildSitePos (sPtr, posPtr) {
  gN := mem[sPtr]
  gM := mem[sPtr + 1]
  nOff := 2 + gM + gM
  n := mem[sPtr + nOff]
  for v in 0 .. gN {
    mem[posPtr + v] := n
  }
  for c in 0 .. n {
    sv := mem[sPtr + nOff + 1 + c]
    mem[posPtr + sv] := c
  }
  return posPtr + gN
}

def buildSitePosSpec (w : ℕ) : Spec (Society × ℕ) where
  pre := fun (S, ro) args =>
    ⨆ (sPtr : ℕ) (posPtr : ℕ),
      ⌜args = [sPtr, posPtr] ∧ S.IsValid ∧
        sPtr + S.encode.length < 2 ^ w ∧
        posPtr + S.graph.n + ro < 2 ^ w⌝ *
      Assn.list sPtr S.encode * Assn.tank posPtr (S.graph.n + ro)
  post := fun (S, ro) args ret =>
    ⨆ (sPtr : ℕ) (posPtr : ℕ),
      ⌜args = [sPtr, posPtr] ∧ ret = posPtr + S.graph.n⌝ *
      Assn.list sPtr S.encode * Assn.list posPtr (sitePosTable S) *
      Assn.tank (posPtr + S.graph.n) ro

def buildSitePosCost (gN n : ℕ) : ℕ := 45 * gN + 50 * n + 80

private def fillConstPrefix (n len i : ℕ) : List ℕ :=
  List.replicate i n ++ List.replicate (len - i) 0

private theorem fillConstPrefix_length {n len i : ℕ} (hi : i ≤ len) :
    (fillConstPrefix n len i).length = len := by
  simp [fillConstPrefix]; wr_omega

private theorem fillConstPrefix_set {n len i : ℕ} (hi : i < len) :
    (fillConstPrefix n len i).set i n = fillConstPrefix n len (i + 1) := by
  apply List.ext_getElem (by simp [fillConstPrefix_length (by wr_omega : i ≤ len),
    fillConstPrefix_length (by wr_omega : i + 1 ≤ len)])
  intro j hj _
  have hjl : j < len := by simpa [fillConstPrefix_length (by wr_omega : i ≤ len)] using hj
  rw [List.getElem_set]
  by_cases hji : i = j
  · subst hji; simp only [↓reduceIte, fillConstPrefix]
    rw [List.getElem_append_left (by simp), List.getElem_replicate]
  · simp only [hji, ↓reduceIte, fillConstPrefix]
    by_cases hlt : j < i
    · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_replicate,
        List.getElem_append_left (by simp; wr_omega), List.getElem_replicate]
    · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_replicate,
        List.getElem_append_right (by simp; wr_omega), List.getElem_replicate]

private def sitePosPrefix (S : Society) (c : ℕ) : List ℕ :=
  List.ofFn fun v : Fin S.graph.n =>
    if S.sites.idxOf v.1 < c then S.sites.idxOf v.1 else S.sites.length

private theorem sitePosPrefix_zero (S : Society) :
    sitePosPrefix S 0 = List.replicate S.graph.n S.sites.length := by
  apply List.ext_getElem (by simp [sitePosPrefix])
  intro i hi _; simp [sitePosPrefix]

private theorem sitePosPrefix_full (S : Society) :
    sitePosPrefix S S.sites.length = sitePosTable S := by
  apply List.ext_getElem (by simp [sitePosPrefix, sitePosTable])
  intro i hi _
  simp only [sitePosPrefix, sitePosTable, List.getElem_ofFn]
  split_ifs with h
  · rfl
  · have := List.idxOf_le_length (a := i) (l := S.sites); wr_omega

private theorem sitePosPrefix_set {S : Society} (hS : S.IsValid) {c : ℕ} (hc : c < S.sites.length) :
    (sitePosPrefix S c).set (S.sites[c]'hc) c = sitePosPrefix S (c + 1) := by
  apply List.ext_getElem (by simp [sitePosPrefix])
  intro v hv _
  have hvn : v < S.graph.n := by simpa [sitePosPrefix] using hv
  rw [List.getElem_set]
  by_cases hveq : S.sites[c]'hc = v
  · subst hveq
    have hidx : S.sites.idxOf (S.sites[c]'hc) = c := hS.2.1.idxOf_getElem c hc
    simp [sitePosPrefix, hidx]
  · simp only [hveq, ↓reduceIte, sitePosPrefix, List.getElem_ofFn]
    have hne : S.sites.idxOf v ≠ c := by
      intro heq
      have hlt : S.sites.idxOf v < S.sites.length := by wr_omega
      have hg := List.getElem_idxOf hlt
      exact hveq (by rw [← hg]; congr 1; exact heq.symm)
    split_ifs <;> wr_omega

theorem buildSitePos_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some buildSitePos) :
    Meets w p f ((buildSitePosSpec w).withCost fun x _ => buildSitePosCost x.1.graph.n x.1.sites.length) := by
  sep_enter ⟨S, ro⟩ with hS hsfit hpfit
  have hsLen := society_encode_len S
  have hgN := society_encode_getElem_gN S
  have hgM := society_encode_getElem_gM S
  have hsn := society_encode_getElem_sitesLen S
  sep_apply Assn.tank_take posPtr S.graph.n ro
  sep_step -- gN := mem[sPtr]
  sep_step -- gM := mem[sPtr + 1]
  sep_step -- nOff := 2 + gM + gM
  sep_step -- n := mem[sPtr + nOff]
  have hgN' : gN = S.graph.n := hgN_1.trans hgN
  have hgM' : gM = S.graph.m := hgM_1.trans hgM
  have hnOff' : nOff = 2 + 2 * S.graph.m := by wr_omega
  have hn' : n = S.sites.length := by rw [hn]; simp only [hnOff']; exact hsn
  subst hgN'; subst hgM'; subst hn'
  have hinit0 : List.replicate S.graph.n 0 = fillConstPrefix S.sites.length S.graph.n 0 := by
    simp [fillConstPrefix]
  sep_apply (congrArg (Assn.list posPtr) hinit0)
  sep_for (fun v =>
    ⟨[sPtr, posPtr, S.graph.n, S.graph.m, nOff, S.sites.length, v, 0, 0],
      v ≤ S.graph.n,
      30 * (S.graph.n - v) + 45 * S.sites.length + 45,
      [Assn.list sPtr S.encode, Assn.list posPtr (fillConstPrefix S.sites.length S.graph.n v),
       Assn.tank (posPtr + S.graph.n) ro]⟩)
  · have hfl := fillConstPrefix_length (n := S.sites.length) (show v ≤ S.graph.n by wr_omega)
    sep_run
    exact fillConstPrefix_set hhi
  · have hfull : fillConstPrefix S.sites.length S.graph.n S.graph.n = sitePosPrefix S 0 := by
      rw [sitePosPrefix_zero]; simp [fillConstPrefix]
    sep_apply (congrArg (Assn.list posPtr) hfull)
    sep_for (fun c (sv_old : ℕ) =>
      ⟨[sPtr, posPtr, S.graph.n, S.graph.m, nOff, S.sites.length,
        S.graph.n, c, sv_old],
        c ≤ S.sites.length,
        35 * (S.sites.length - c) + 25,
        [Assn.list sPtr S.encode, Assn.list posPtr (sitePosPrefix S c),
         Assn.tank (posPtr + S.graph.n) ro]⟩)
      with sv_old
    · have hsite := society_encode_getElem_site hhi
      have hsv_lt : S.sites[c]'hhi < S.graph.n := hS.2.2 _ (List.getElem_mem hhi)
      have hsp_len : (sitePosPrefix S c).length = S.graph.n := by simp [sitePosPrefix]
      sep_step -- sv := mem[sPtr + nOff + 1 + c]
      have hidx : nOff + c + 1 = 2 + 2 * S.graph.m + 1 + c := by wr_omega
      have hsv' : sv = S.sites[c]'hhi := by
        simp only [hsv, hidx]; exact hsite
      subst hsv'
      sep_step -- mem[posPtr + sv] := c
      exact sitePosPrefix_set hS hhi
    · sep_apply (congrArg (Assn.list posPtr) (sitePosPrefix_full S))
      sep_run
  · unfold buildSitePosCost; simp only [Nat.sub_zero]; push_cast; wr_omega

/-! ## Section 3: `copySliceWords` -/

/-- Copy `len` words starting at `bufPtr + off` to `dst` into a tank, preserving `Assn.list bufPtr buf`. -/
wram_def copySliceWords (bufPtr, off, len, dst) {
  for i in 0 .. len {
    v := mem[bufPtr + off + i]
    mem[dst + i] := v
  }
  return dst + len
}

def copySliceWordsSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, off, len, ro) args =>
    ⨆ (bufPtr : ℕ) (dst : ℕ),
      ⌜args = [bufPtr, off, len, dst] ∧ off + len ≤ buf.length ∧
        bufPtr + buf.length < 2 ^ w ∧
        dst + len + ro < 2 ^ w⌝ *
      Assn.list bufPtr buf * Assn.tank dst (len + ro)
  post := fun (buf, off, len, ro) args ret =>
    ⨆ (bufPtr : ℕ) (dst : ℕ),
      ⌜args = [bufPtr, off, len, dst] ∧ ret = dst + len⌝ *
      Assn.list bufPtr buf * Assn.list dst ((buf.drop off).take len) *
      Assn.tank (dst + len) ro

def copySliceWordsCost (len : ℕ) : ℕ := 45 * len + 45

private def copySlicePrefix (buf : List ℕ) (off len i : ℕ) : List ℕ :=
  (buf.drop off).take i ++ List.replicate (len - i) 0

private theorem copySlicePrefix_length {buf : List ℕ} {off len i : ℕ}
    (hle : off + len ≤ buf.length) (hi : i ≤ len) :
    (copySlicePrefix buf off len i).length = len := by
  simp [copySlicePrefix]; wr_omega

private theorem copySlicePrefix_set {buf : List ℕ} {off len i : ℕ}
    (hle : off + len ≤ buf.length) (hi : i < len) :
    (copySlicePrefix buf off len i).set i (buf[off + i]'(by wr_omega)) =
      copySlicePrefix buf off len (i + 1) := by
  have hl1 := copySlicePrefix_length hle (by wr_omega : i ≤ len)
  have hl2 := copySlicePrefix_length hle (by wr_omega : i + 1 ≤ len)
  apply List.ext_getElem (by simp [hl1, hl2])
  intro j hj _
  have hjl : j < len := by simpa [hl1] using hj
  rw [List.getElem_set]
  by_cases hji : i = j
  · subst hji; simp only [↓reduceIte, copySlicePrefix]
    rw [List.getElem_append_left (by simp; wr_omega), List.getElem_take, List.getElem_drop]
  · simp only [hji, ↓reduceIte, copySlicePrefix]
    by_cases hlt : j < i
    · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_take,
        List.getElem_append_left (by simp; wr_omega), List.getElem_take]
    · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_replicate,
        List.getElem_append_right (by simp; wr_omega), List.getElem_replicate]

theorem copySliceWords_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some copySliceWords) :
    Meets w p f ((copySliceWordsSpec w).withCost fun x _ => copySliceWordsCost x.2.2.1) := by
  sep_enter ⟨buf, off, len, ro⟩ with hle hbfit hdfit
  sep_apply Assn.tank_take dst len ro
  have hinit0 : List.replicate len 0 = copySlicePrefix buf off len 0 := by
    simp [copySlicePrefix]
  sep_apply (congrArg (Assn.list dst) hinit0)
  sep_for (fun i (v_old : ℕ) =>
    ⟨[bufPtr, off, len, dst, i, v_old],
      i ≤ len,
      35 * (len - i) + 25,
      [Assn.list bufPtr buf, Assn.list dst (copySlicePrefix buf off len i),
       Assn.tank (dst + len) ro]⟩)
    with v_old
  · have hcl := copySlicePrefix_length hle (by wr_omega : i ≤ len)
    sep_run
    simp only [hv]
    exact copySlicePrefix_set hle hhi
  · have hfull : copySlicePrefix buf off len len = (buf.drop off).take len := by
      simp [copySlicePrefix]
    sep_apply (congrArg (Assn.list dst) hfull)
    sep_run
  · unfold copySliceWordsCost; simp only [Nat.sub_zero]; push_cast; wr_omega

/-! ## Section 4: `findFirstOrigBuf` and `findLastOrigBuf` -/

/-- Prefix recurrence for the first index `< vLen` whose vertex at `buf[vOff + i]` is `< gN`. -/
def firstOrigUpTo (buf : List ℕ) (vOff vLen gN : ℕ) : ℕ → ℕ
  | 0 => vLen
  | i + 1 =>
    let prev := firstOrigUpTo buf vOff vLen gN i
    if prev = vLen then
      if buf.getD (vOff + i) 0 < gN then i else vLen
    else prev

theorem firstOrigUpTo_le (buf : List ℕ) (vOff vLen gN i : ℕ) (hi : i ≤ vLen) :
    firstOrigUpTo buf vOff vLen gN i ≤ vLen := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have := ih (by wr_omega)
    simp only [firstOrigUpTo]
    split_ifs <;> wr_omega

theorem firstOrigUpTo_eq_firstOrigIdx {S : Society} {P : Path} {buf : List ℕ} {vOff : ℕ}
    (hlen : vOff + P.verts.length ≤ buf.length)
    (hverts : ∀ i (hi : i < P.verts.length), buf[vOff + i]'(by wr_omega) = P.verts[i]'hi)
    (hex : ∃ i, ∃ hi : i < P.verts.length, P.verts[i]'hi < S.graph.n) :
    firstOrigUpTo buf vOff P.verts.length S.graph.n P.verts.length = firstOrigIdx S P := by
  obtain ⟨hflt, hfv, hfmin⟩ := firstOrigIdx_spec hex
  have haux : ∀ k ≤ P.verts.length,
      firstOrigUpTo buf vOff P.verts.length S.graph.n k =
        if firstOrigIdx S P < k then firstOrigIdx S P else P.verts.length := by
    intro k hk
    induction k with
    | zero => simp [firstOrigUpTo]
    | succ k ih =>
      have hk' := ih (by wr_omega)
      simp only [firstOrigUpTo, hk']
      by_cases hlt : firstOrigIdx S P < k
      · simp only [hlt, ↓reduceIte, show firstOrigIdx S P < k + 1 by wr_omega]
        split_ifs <;> wr_omega
      · simp only [hlt, ↓reduceIte]
        have hget : buf.getD (vOff + k) 0 = P.verts[k]'(by wr_omega) := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hverts k (by wr_omega)
        rw [hget]
        by_cases heq : k = firstOrigIdx S P
        · subst heq; simp [hfv]
        · have hge := hfmin k (by wr_omega) (by wr_omega)
          have hnotlt : ¬ P.verts[k]'(by wr_omega) < S.graph.n := by wr_omega
          have hnotlt2 : ¬ firstOrigIdx S P < k + 1 := by wr_omega
          simp [hnotlt, hnotlt2]
  simpa [hflt] using haux P.verts.length le_rfl

/-- Prefix recurrence for the last index `< i` whose vertex at `buf[vOff + j]` is `< gN`. -/
def lastOrigUpTo (buf : List ℕ) (vOff gN : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if buf.getD (vOff + i) 0 < gN then i else lastOrigUpTo buf vOff gN i

theorem lastOrigUpTo_le (buf : List ℕ) (vOff gN i : ℕ) :
    lastOrigUpTo buf vOff gN i ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => simp only [lastOrigUpTo]; split_ifs <;> wr_omega

theorem lastOrigUpTo_eq_lastOrigIdx {S : Society} {P : Path} {buf : List ℕ} {vOff : ℕ}
    (hlen : vOff + P.verts.length ≤ buf.length)
    (hverts : ∀ i (hi : i < P.verts.length), buf[vOff + i]'(by wr_omega) = P.verts[i]'hi)
    (hex : ∃ i, ∃ hi : i < P.verts.length, P.verts[i]'hi < S.graph.n) :
    lastOrigUpTo buf vOff S.graph.n P.verts.length = lastOrigIdx S P := by
  obtain ⟨hllt, hlv, hlmax⟩ := lastOrigIdx_spec hex
  have haux : ∀ k, lastOrigIdx S P < k → k ≤ P.verts.length →
      lastOrigUpTo buf vOff S.graph.n k = lastOrigIdx S P := by
    intro k hgt hle
    induction k with
    | zero => wr_omega
    | succ k ih =>
      simp only [lastOrigUpTo]
      have hget : buf.getD (vOff + k) 0 = P.verts[k]'(by wr_omega) := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hverts k (by wr_omega)
      rw [hget]
      by_cases heq : k = lastOrigIdx S P
      · subst heq; simp [hlv]
      · have hge := hlmax k (by wr_omega) (by wr_omega)
        have hnotlt : ¬ P.verts[k]'(by wr_omega) < S.graph.n := by wr_omega
        simp [hnotlt, ih (by wr_omega) (by wr_omega)]
  exact haux P.verts.length hllt le_rfl

/-- Scan `bufPtr[vOff .. vOff + vLen - 1]` for the first index with value `< gN` (or `vLen`). -/
wram_def findFirstOrigBuf (bufPtr, vOff, vLen, gN) {
  ans := vLen
  for i in 0 .. vLen {
    if ans == vLen {
      v := mem[bufPtr + vOff + i]
      if v < gN {
        ans := i
      } else {
        skip
      }
    } else {
      skip
    }
  }
  return ans
}

def findFirstOrigBufSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, vOff, vLen, gN) args =>
    ⨆ bufPtr : ℕ,
      ⌜args = [bufPtr, vOff, vLen, gN] ∧ vOff + vLen ≤ buf.length ∧
        bufPtr + buf.length < 2 ^ w ∧ gN < 2 ^ w⌝ *
      Assn.list bufPtr buf
  post := fun (buf, vOff, vLen, gN) args ret =>
    ⨆ bufPtr : ℕ,
      ⌜args = [bufPtr, vOff, vLen, gN] ∧ ret = firstOrigUpTo buf vOff vLen gN vLen⌝ *
      Assn.list bufPtr buf

def findFirstOrigBufCost (vLen : ℕ) : ℕ := 50 * vLen + 45

theorem findFirstOrigBuf_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some findFirstOrigBuf) :
    Meets w p f ((findFirstOrigBufSpec w).withCost fun x _ => findFirstOrigBufCost x.2.2.1) := by
  sep_enter ⟨buf, vOff, vLen, gN⟩ with hle hbfit hgN
  sep_step -- ans := vLen
  sep_for (fun i (v_old : ℕ) =>
    ⟨[bufPtr, vOff, vLen, gN, firstOrigUpTo buf vOff vLen gN i, i, v_old],
      i ≤ vLen,
      40 * (vLen - i) + 25,
      [Assn.list bufPtr buf]⟩)
    with v_old
  · have hf_le := firstOrigUpTo_le buf vOff vLen gN i (by wr_omega)
    have hidx : bufPtr + vOff + i - bufPtr = vOff + i := by wr_omega
    have hget : buf[vOff + i]'(by wr_omega) = buf.getD (vOff + i) 0 :=
      (List.getD_eq_getElem buf 0 (by wr_omega)).symm
    sep_step -- if ans == vLen
    · sep_step -- v := mem[bufPtr + vOff + i]
      sep_step -- if v < gN
      · sep_step -- ans := i
        have hlt : buf.getD (vOff + i) 0 < gN := by simpa [hv, hidx, hget] using hcond_1
        simp only [firstOrigUpTo, hcond, ↓reduceIte, hlt]
      · sep_step -- skip
        have hge : ¬ buf.getD (vOff + i) 0 < gN := by simpa [hv, hidx, hget] using hcond_1
        simp only [firstOrigUpTo, hcond, ↓reduceIte, hge]
    · sep_step -- skip
      simp only [firstOrigUpTo, hcond, ↓reduceIte]
  · sep_run
  · unfold findFirstOrigBufCost; simp only [Nat.sub_zero]; push_cast; wr_omega

/-- Scan `bufPtr[vOff .. vOff + vLen - 1]` for the last index with value `< gN` (or `0`). -/
wram_def findLastOrigBuf (bufPtr, vOff, vLen, gN) {
  ans := 0
  for i in 0 .. vLen {
    v := mem[bufPtr + vOff + i]
    if v < gN {
      ans := i
    } else {
      skip
    }
  }
  return ans
}

def findLastOrigBufSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, vOff, vLen, gN) args =>
    ⨆ bufPtr : ℕ,
      ⌜args = [bufPtr, vOff, vLen, gN] ∧ vOff + vLen ≤ buf.length ∧
        bufPtr + buf.length < 2 ^ w ∧ gN < 2 ^ w⌝ *
      Assn.list bufPtr buf
  post := fun (buf, vOff, vLen, gN) args ret =>
    ⨆ bufPtr : ℕ,
      ⌜args = [bufPtr, vOff, vLen, gN] ∧ ret = lastOrigUpTo buf vOff gN vLen⌝ *
      Assn.list bufPtr buf

def findLastOrigBufCost (vLen : ℕ) : ℕ := 50 * vLen + 45

theorem findLastOrigBuf_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some findLastOrigBuf) :
    Meets w p f ((findLastOrigBufSpec w).withCost fun x _ => findLastOrigBufCost x.2.2.1) := by
  sep_enter ⟨buf, vOff, vLen, gN⟩ with hle hbfit hgN
  sep_step -- ans := 0
  sep_for (fun i (v_old : ℕ) =>
    ⟨[bufPtr, vOff, vLen, gN, lastOrigUpTo buf vOff gN i, i, v_old],
      i ≤ vLen,
      40 * (vLen - i) + 25,
      [Assn.list bufPtr buf]⟩)
    with v_old
  · have hl_le := lastOrigUpTo_le buf vOff gN i
    have hidx : bufPtr + vOff + i - bufPtr = vOff + i := by wr_omega
    have hget : buf[vOff + i]'(by wr_omega) = buf.getD (vOff + i) 0 :=
      (List.getD_eq_getElem buf 0 (by wr_omega)).symm
    sep_step -- v := mem[bufPtr + vOff + i]
    sep_step -- if v < gN
    · sep_step -- ans := i
      have hlt : buf.getD (vOff + i) 0 < gN := by simpa [hv, hidx, hget] using hcond
      simp only [lastOrigUpTo, hlt, ↓reduceIte]
    · sep_step -- skip
      have hge : ¬ buf.getD (vOff + i) 0 < gN := by simpa [hv, hidx, hget] using hcond
      simp only [lastOrigUpTo, hge, ↓reduceIte]
  · sep_run
  · unfold findLastOrigBufCost; simp only [Nat.sub_zero]; push_cast; wr_omega

/-! ## Section 5: `writeOneSegRec`, `extractOnePathSegs`, and `extractSegments` -/

/-- Write one 6-word segment record `[sPos, ePos, isC, vOff, eOff, eLen]` at `segsPtr + 6 * cnt`,
update `capAtPtr[min(sPos, ePos)] := cnt` when `isC = 1`, and return `cnt + 1`. -/
wram_def writeOneSegRec (segsPtr, capAtPtr, cnt, sPos, ePos, isC, vOff, eOff, eLen) {
  base := segsPtr + 6 * cnt
  mem[base] := sPos
  mem[base + 1] := ePos
  mem[base + 2] := isC
  mem[base + 3] := vOff
  mem[base + 4] := eOff
  mem[base + 5] := eLen
  if isC == 1 {
    m := sPos
    if ePos < sPos {
      m := ePos
    } else {
      skip
    }
    mem[capAtPtr + m] := cnt
  } else {
    skip
  }
  return cnt + 1
}

def writeOneSegRecSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × Bool × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (capAt, cnt, sPos, ePos, isCap, vOff, eOff, eLen, ro) args =>
    ⨆ (segsPtr : ℕ) (capAtPtr : ℕ),
      ⌜args = [segsPtr, capAtPtr, cnt, sPos, ePos, if isCap then 1 else 0, vOff, eOff, eLen] ∧
        sPos < capAt.length ∧ ePos < capAt.length ∧
        vOff < 2 ^ w ∧ eOff < 2 ^ w ∧ eLen < 2 ^ w ∧
        segsPtr + 6 * (cnt + 1) + ro < 2 ^ w ∧
        capAtPtr + capAt.length < 2 ^ w⌝ *
      Assn.tank (segsPtr + 6 * cnt) (6 + ro) * Assn.list capAtPtr capAt
  post := fun (capAt, cnt, sPos, ePos, isCap, vOff, eOff, eLen, ro) args ret =>
    ⨆ (segsPtr : ℕ) (capAtPtr : ℕ),
      ⌜args = [segsPtr, capAtPtr, cnt, sPos, ePos, if isCap then 1 else 0, vOff, eOff, eLen] ∧
        ret = cnt + 1⌝ *
      Assn.list (segsPtr + 6 * cnt) [sPos, ePos, if isCap then 1 else 0, vOff, eOff, eLen] *
      Assn.tank (segsPtr + 6 * (cnt + 1)) ro *
      Assn.list capAtPtr (if isCap then capAt.set (min sPos ePos) cnt else capAt)

def writeOneSegRecCost : ℕ := 120

theorem writeOneSegRec_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some writeOneSegRec) :
    Meets w p f ((writeOneSegRecSpec w).withCost fun _ _ => writeOneSegRecCost) := by
  sep_enter ⟨capAt, cnt, sPos, ePos, isCap, vOff, eOff, eLen, ro⟩ with
    hsLt heLt hvOff heOff heLen hsegfit hcapfit
  sep_apply Assn.tank_take (segsPtr + 6 * cnt) 6 ro
  have hptr : segsPtr + 6 * cnt + 6 = segsPtr + 6 * (cnt + 1) := by wr_omega
  sep_apply (congrArg (fun a => Assn.tank a ro) hptr)
  unfold writeOneSegRecCost
  sep_step -- base := segsPtr + 6 * cnt
  sep_step -- mem[base] := sPos
  sep_step -- mem[base + 1] := ePos
  sep_step -- mem[base + 2] := isC
  sep_step -- mem[base + 3] := vOff
  sep_step -- mem[base + 4] := eOff
  sep_step -- mem[base + 5] := eLen
  sep_step -- if isC == 1
  · have hct : isCap = true := by cases isCap <;> simp_all
    sep_run
    simp [hct, Nat.min_eq_right (le_of_lt hcond_1)]
  · have hcf : isCap = false := by cases isCap <;> simp_all
    sep_run

/-- Prefix of `siteIndicesIn S P lo hi` containing all visited-society vertex indices `< lim`. -/
def siteIdxsUpTo (S : Society) (P : Path) (lo lim : ℕ) : List ℕ :=
  (List.range lim).filter fun i => decide (lo ≤ i ∧ P.verts.getD i 0 ∈ S.sites)

/-- Segments emitted from `siteIdxsUpTo S P lo lim` for path `k`. -/
def splitPathSegsUpTo (S : Society) (k : ℕ) (P : Path) (lo lim : ℕ) : List PathSeg :=
  let idxs := siteIdxsUpTo S P lo lim
  (List.range (idxs.length - 1)).map fun j =>
    let a := idxs.getD j 0
    let b := idxs.getD (j + 1) 0
    { pathIdx := k
      lo := a
      hi := b
      startPos := S.sites.idxOf (P.verts.getD a 0)
      endPos := S.sites.idxOf (P.verts.getD b 0)
      isCap := decide (S.graph.m ≤ P.edges.getD a 0) }

theorem siteIdxsUpTo_init {S : Society} {P : Path} {lo : ℕ}
    (hmem : P.verts.getD lo 0 ∈ S.sites) :
    siteIdxsUpTo S P lo (lo + 1) = [lo] := by
  unfold siteIdxsUpTo
  rw [List.range_succ, List.filter_append]
  have h1 : (List.range lo).filter (fun i => decide (lo ≤ i ∧ P.verts.getD i 0 ∈ S.sites)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi; have := List.mem_range.mp hi; simp; wr_omega
  simp only [h1, List.nil_append, List.filter_cons, List.filter_nil, le_rfl, true_and, hmem,
    decide_true, ↓reduceIte]

theorem siteIdxsUpTo_step {S : Society} {P : Path} {lo i : ℕ} (hi : lo ≤ i) :
    siteIdxsUpTo S P lo (i + 1) =
      if P.verts.getD i 0 ∈ S.sites then siteIdxsUpTo S P lo i ++ [i]
      else siteIdxsUpTo S P lo i := by
  unfold siteIdxsUpTo
  rw [List.range_succ, List.filter_append]
  split_ifs with h
  · simp only [List.filter_cons, List.filter_nil, hi, true_and, h, decide_true, ↓reduceIte]
  · simp only [List.filter_cons, List.filter_nil, hi, true_and, h, decide_false, Bool.false_eq_true,
      ↓reduceIte, List.append_nil]

theorem siteIdxsUpTo_nonempty {S : Society} {P : Path} {lo i : ℕ}
    (hmem : P.verts.getD lo 0 ∈ S.sites) (hi : lo < i) :
    0 < (siteIdxsUpTo S P lo i).length := by
  have : lo ∈ siteIdxsUpTo S P lo i :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hi, decide_eq_true ⟨le_rfl, hmem⟩⟩
  exact List.length_pos_of_mem this

theorem splitPathSegsUpTo_init {S : Society} {k : ℕ} {P : Path} {lo : ℕ}
    (hmem : P.verts.getD lo 0 ∈ S.sites) :
    splitPathSegsUpTo S k P lo (lo + 1) = [] := by
  simp [splitPathSegsUpTo, siteIdxsUpTo_init hmem]

theorem splitPathSegsUpTo_step_mem {S : Society} {k : ℕ} {P : Path} {lo i : ℕ}
    (hmem0 : P.verts.getD lo 0 ∈ S.sites) (hi : lo < i) (hmem : P.verts.getD i 0 ∈ S.sites) :
    let idxs := siteIdxsUpTo S P lo i
    let prev := idxs.getLastD lo
    splitPathSegsUpTo S k P lo (i + 1) =
      splitPathSegsUpTo S k P lo i ++
        [{ pathIdx := k, lo := prev, hi := i,
           startPos := S.sites.idxOf (P.verts.getD prev 0),
           endPos := S.sites.idxOf (P.verts.getD i 0),
           isCap := decide (S.graph.m ≤ P.edges.getD prev 0) }] := by
  intro idxs prev
  have hne : 0 < idxs.length := siteIdxsUpTo_nonempty hmem0 hi
  have hidxs_next : siteIdxsUpTo S P lo (i + 1) = idxs ++ [i] := by
    simp only [siteIdxsUpTo_step (le_of_lt hi), hmem, ↓reduceIte, idxs]
  have hprev_eq : idxs.getD (idxs.length - 1) 0 = prev := by
    have hne' : idxs ≠ [] := List.ne_nil_of_length_pos hne
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    dsimp only [prev]
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by wr_omega)]
    rfl
  dsimp only [splitPathSegsUpTo]
  rw [hidxs_next]
  have hlen : (idxs ++ [i]).length - 1 = (idxs.length - 1) + 1 := by simp; wr_omega
  rw [hlen, List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · apply List.map_congr_left
    intro j hj
    have hjlt : j < idxs.length - 1 := List.mem_range.mp hj
    have hg1 : (idxs ++ [i]).getD j 0 = idxs.getD j 0 := by
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left (by wr_omega),
        ← List.getD_eq_getElem _ _ (by wr_omega)]
    have hg2 : (idxs ++ [i]).getD (j + 1) 0 = idxs.getD (j + 1) 0 := by
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left (by wr_omega),
        ← List.getD_eq_getElem _ _ (by wr_omega)]
    simp only [hg1, hg2]; rfl
  · congr 1
    have hg1 : (idxs ++ [i]).getD (idxs.length - 1) 0 = prev := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_left (by wr_omega),
        ← List.getD_eq_getElem _ _ (by wr_omega), hprev_eq]
    have hg2 : (idxs ++ [i]).getD ((idxs.length - 1) + 1) 0 = i := by
      rw [show (idxs.length - 1) + 1 = idxs.length by wr_omega,
        List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
      simp
    rw [hg1, hg2]

theorem splitPathSegsUpTo_step_not_mem {S : Society} {k : ℕ} {P : Path} {lo i : ℕ}
    (hi : lo < i) (hnot : P.verts.getD i 0 ∉ S.sites) :
    splitPathSegsUpTo S k P lo (i + 1) = splitPathSegsUpTo S k P lo i := by
  simp only [splitPathSegsUpTo, siteIdxsUpTo_step (le_of_lt hi), hnot, ↓reduceIte]

theorem siteIdxsUpTo_last_lt {S : Society} {P : Path} {lo i : ℕ}
    (hmem0 : P.verts.getD lo 0 ∈ S.sites) (hi : lo < i) :
    (siteIdxsUpTo S P lo i).getLastD lo < i ∧
    lo ≤ (siteIdxsUpTo S P lo i).getLastD lo ∧
    P.verts.getD ((siteIdxsUpTo S P lo i).getLastD lo) 0 ∈ S.sites := by
  have hne : siteIdxsUpTo S P lo i ≠ [] := List.ne_nil_of_length_pos (siteIdxsUpTo_nonempty hmem0 hi)
  have hgl : (siteIdxsUpTo S P lo i).getLastD lo = (siteIdxsUpTo S P lo i).getLast hne := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]; rfl
  rw [hgl]
  have hmem := List.mem_filter.mp (List.getLast_mem hne)
  have hdec := of_decide_eq_true hmem.2
  exact ⟨List.mem_range.mp hmem.1, hdec.1, hdec.2⟩

/-- Extract all segments of path `k` in `bufPtr` (`Transaction.encode ⟨Ps⟩`) starting at `pathOff`,
appending their 6-word records to `segsPtr + 6 * cnt` and updating `capAtPtr`. Returns the new
segment count `cnt'`. -/
wram_def extractOnePathSegs (firstP lastP writeP : ℕ)
    (bufPtr, pathOff, gN, gM, n, posPtr, segsPtr, capAtPtr, cnt) {
  vLen := mem[bufPtr + pathOff]
  vBase := pathOff + 1
  eBase := vBase + vLen + 1
  i1 := firstP(bufPtr, vBase, vLen, gN)
  i2 := lastP(bufPtr, vBase, vLen, gN)
  curIdx := i1
  v0 := mem[bufPtr + vBase + i1]
  curPos := mem[posPtr + v0]
  for i in (i1 + 1) .. (i2 + 1) {
    v := mem[bufPtr + vBase + i]
    p := n
    if v < gN {
      p := mem[posPtr + v]
    } else {
      skip
    }
    if p < n {
      e := mem[bufPtr + eBase + curIdx]
      isC := 0
      if e < gM {
        skip
      } else {
        isC := 1
      }
      cnt := writeP(segsPtr, capAtPtr, cnt, curPos, p, isC,
        vBase + curIdx, eBase + curIdx, i - curIdx)
      curIdx := i
      curPos := p
    } else {
      skip
    }
  }
  return cnt
}

def extractOnePathSegsSpec (w : ℕ) : Spec (Society × List Path × ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (S, Ps, k, capAt, cnt0, ro) args =>
    ⨆ (bufPtr : ℕ) (posPtr : ℕ) (segsPtr : ℕ) (capAtPtr : ℕ),
      let txWords := (Transaction.mk Ps).encode
      let P := Ps.getD k ⟨[], []⟩
      let i1 := firstOrigIdx S P
      let i2 := lastOrigIdx S P
      ⌜args = [bufPtr, pathWordOff Ps k, S.graph.n, S.graph.m, S.sites.length,
          posPtr, segsPtr, capAtPtr, cnt0] ∧
        S.IsValid ∧ k < Ps.length ∧ P.verts.length = P.edges.length + 1 ∧
        i1 < i2 ∧ i2 < P.verts.length ∧
        P.verts.getD i1 0 ∈ S.sites ∧ P.verts.getD i2 0 ∈ S.sites ∧
        capAt.length = S.sites.length ∧
        bufPtr + txWords.length < 2 ^ w ∧
        posPtr + S.graph.n < 2 ^ w ∧
        segsPtr + 6 * (cnt0 + P.verts.length) + ro < 2 ^ w ∧
        capAtPtr + S.sites.length < 2 ^ w ∧
        S.graph.n < 2 ^ w ∧ S.graph.m < 2 ^ w ∧ S.sites.length < 2 ^ w⌝ *
      Assn.list bufPtr txWords *
      Assn.list posPtr (sitePosTable S) *
      Assn.tank (segsPtr + 6 * cnt0) (6 * P.verts.length + ro) *
      Assn.list capAtPtr capAt
  post := fun (S, Ps, k, capAt, cnt0, ro) args ret =>
    ⨆ (bufPtr : ℕ) (posPtr : ℕ) (segsPtr : ℕ) (capAtPtr : ℕ),
      let txWords := (Transaction.mk Ps).encode
      let P := Ps.getD k ⟨[], []⟩
      let newSegs := splitPathSegs S k P (firstOrigIdx S P) (lastOrigIdx S P)
      ⌜args = [bufPtr, pathWordOff Ps k, S.graph.n, S.graph.m, S.sites.length,
          posPtr, segsPtr, capAtPtr, cnt0] ∧
        ret = cnt0 + newSegs.length ∧ newSegs.length ≤ P.verts.length⌝ *
      Assn.list bufPtr txWords *
      Assn.list posPtr (sitePosTable S) *
      Assn.list (segsPtr + 6 * cnt0) (flatSegRecs Ps newSegs) *
      Assn.tank (segsPtr + 6 * (cnt0 + newSegs.length)) (6 * (P.verts.length - newSegs.length) + ro) *
      Assn.list capAtPtr (applyCapAt capAt cnt0 newSegs)

def extractOnePathSegsCost (vLen : ℕ) : ℕ := 330 * vLen + 260

set_option maxHeartbeats 800000 in
theorem extractOnePathSegs_meets {w : ℕ} {p : Program} {f firstP lastP writeP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (extractOnePathSegs firstP lastP writeP))
    (hfirst : Meets w p firstP ((findFirstOrigBufSpec w).withCost fun x _ => findFirstOrigBufCost x.2.2.1))
    (hlast : Meets w p lastP ((findLastOrigBufSpec w).withCost fun x _ => findLastOrigBufCost x.2.2.1))
    (hwrite : Meets w p writeP ((writeOneSegRecSpec w).withCost fun _ _ => writeOneSegRecCost)) :
    Meets w p f ((extractOnePathSegsSpec w).withCost fun x _ =>
      extractOnePathSegsCost (x.2.1.getD x.2.2.1 ⟨[], []⟩).verts.length) := by
  sep_enter ⟨S, Ps, k, capAt, cnt0, ro⟩ with
    hS hk hPe hi12 hi2lt hm1 hm2 hcaplen hbfit hpfit hsegfit hcapfit hgNfit hgMfit hnfit
  wr_set txWords := (Transaction.mk Ps).encode
  wr_set P := Ps[k]'hk
  have hP_eq : Ps.getD k ⟨[], []⟩ = P := List.getD_eq_getElem Ps ⟨[], []⟩ hk
  simp only [hP_eq] at hPe hi12 hi2lt hm1 hm2 hsegfit ⊢
  wr_set pOff := pathWordOff Ps k
  wr_set i1 := firstOrigIdx S P
  wr_set i2 := lastOrigIdx S P
  have hbound : pOff + (Path.encode P).length ≤ txWords.length := pathWordOff_add_le_tx_length hk
  have hplen : (Path.encode P).length = 2 + P.verts.length + P.edges.length := path_encode_length P
  have hpOff_lt : pOff < txWords.length := by wr_omega
  have hvLen_get : txWords[pOff]'hpOff_lt = P.verts.length := tx_encode_getElem_vLen hk
  have hverts_get : ∀ j (hj : j < P.verts.length), txWords[pOff + 1 + j]'(by wr_omega) = P.verts[j]'hj :=
    fun j hj => tx_encode_getElem_vert hk hj
  have hex : ∃ j, ∃ hj : j < P.verts.length, P.verts[j]'hj < S.graph.n := by
    refine ⟨i1, by wr_omega, hS.2.2 _ ?_⟩
    rwa [← List.getD_eq_getElem _ 0 (by wr_omega)]
  have hf_eq := firstOrigUpTo_eq_firstOrigIdx (S := S) (P := P) (buf := txWords) (vOff := pOff + 1)
    (by wr_omega) hverts_get hex
  have hl_eq := lastOrigUpTo_eq_lastOrigIdx (S := S) (P := P) (buf := txWords) (vOff := pOff + 1)
    (by wr_omega) hverts_get hex
  have hv0_lt : P.verts[i1]'(by wr_omega) < S.graph.n := by
    apply hS.2.2; rwa [← List.getD_eq_getElem _ 0 (by wr_omega)]
  have hspt_len := sitePosTable_length S
  sep_step -- vLen := mem[bufPtr + pathOff]
  sep_step -- vBase := pathOff + 1
  sep_step -- eBase := vBase + vLen + 1
  sep_step from (txWords, pOff + 1, P.verts.length, S.graph.n)
  sep_step from (txWords, pOff + 1, P.verts.length, S.graph.n)
  sep_step -- curIdx := i1
  sep_step -- v0 := mem[bufPtr + vBase + i1]
  have hi1_eq : i1_1 = i1 := hi1_1.trans hf_eq
  have hi2_eq : i2_1 = i2 := hi2_1.trans hl_eq
  have hv0_idx : pOff + i1_1 + 1 = pOff + 1 + i1 := by wr_omega
  have hv0' : v0 = P.verts[i1]'(by wr_omega) := by
    simp only [hv0, hv0_idx]; exact hverts_get i1 (by wr_omega)
  have hv0_lt' : v0 < (sitePosTable S).length := by rw [hspt_len, hv0']; exact hv0_lt
  sep_step -- curPos := mem[posPtr + v0]
  have hinit_list : Assn.tank (segsPtr + 6 * cnt0) (6 * P.verts.length + ro) =
      Assn.list (segsPtr + 6 * cnt0) (flatSegRecs Ps []) *
      Assn.tank (segsPtr + 6 * (cnt0 + ([] : List PathSeg).length))
        (6 * (P.verts.length - ([] : List PathSeg).length) + ro) := by
    simp [flatSegRecs]
  sep_apply hinit_list
  sep_apply (show Assn.list capAtPtr capAt = Assn.list capAtPtr (applyCapAt capAt cnt0 []) by rfl)
  sep_for (fun i (st : List PathSeg × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let curSegs := st.1
    let curIdx := st.2.1
    let curPos := S.sites.idxOf (P.verts.getD curIdx 0)
    ⟨[bufPtr, pOff, S.graph.n, S.graph.m, S.sites.length, posPtr, segsPtr, capAtPtr,
      cnt0 + curSegs.length, P.verts.length, pOff + 1, pOff + 1 + P.verts.length + 1,
      i1, i2, curIdx, P.verts[i1]'(by wr_omega), curPos, i,
      st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
      i1 + 1 ≤ i ∧ i ≤ i2 + 1 ∧ curSegs.length ≤ i - i1 - 1 ∧
        curSegs = splitPathSegsUpTo S k P i1 i ∧
        curIdx = (siteIdxsUpTo S P i1 i).getLastD i1,
      200 * (i2 + 1 - i) + 35,
      [Assn.list bufPtr txWords,
       Assn.list posPtr (sitePosTable S),
       Assn.list (segsPtr + 6 * cnt0) (flatSegRecs Ps curSegs),
       Assn.tank (segsPtr + 6 * (cnt0 + curSegs.length)) (6 * (P.verts.length - curSegs.length) + ro),
       Assn.list capAtPtr (applyCapAt capAt cnt0 curSegs)]⟩)
    with ⟨curSegs, curIdx, v_old, p_old, e_old, isC_old⟩
  · wr_set curPos := S.sites.idxOf (P.verts.getD curIdx 0)
    have ⟨hlast_lt, hlast_ge, hlast_mem⟩ := siteIdxsUpTo_last_lt hm1 (by wr_omega : i1 < i)
    rw [← hinv_4] at hlast_lt hlast_ge hlast_mem
    have hcurPos_lt : curPos < S.sites.length := List.idxOf_lt_length_of_mem hlast_mem
    have hcur_le : curSegs.length < P.verts.length := by wr_omega
    have hcap_cur_len : (applyCapAt capAt cnt0 curSegs).length = S.sites.length := by
      rw [applyCapAt_length, hcaplen]
    have hv_eq : txWords[pOff + 1 + i]'(by wr_omega) = P.verts[i]'(by wr_omega) := hverts_get i (by wr_omega)
    sep_step -- v := mem[bufPtr + vBase + i]
    have hv_idx' : pOff + i + 1 = pOff + 1 + i := by wr_omega
    have hv' : v = P.verts[i]'(by wr_omega) := by simp only [hv, hv_idx']; exact hv_eq
    sep_step -- p := n
    sep_step -- if v < gN
    · -- `v < gN`
      have hvgN : P.verts[i]'(by wr_omega) < S.graph.n := by rwa [← hv']
      have hp_eq : (sitePosTable S)[P.verts[i]'(by wr_omega)]'(by rw [hspt_len]; exact hvgN) =
          S.sites.idxOf (P.verts[i]'(by wr_omega)) := sitePosTable_getElem hvgN
      sep_step -- p := mem[posPtr + v]
      have hp' : p_2 = S.sites.idxOf (P.verts[i]'(by wr_omega)) := by
        simp only [hp_2, hv']; exact hp_eq
      sep_step -- if p < n
      · -- `p < n`, so `P.verts[i] ∈ S.sites`!
        have hp_lt : S.sites.idxOf (P.verts[i]'(by wr_omega)) < S.sites.length := by rwa [← hp']
        have hv_mem : P.verts.getD i 0 ∈ S.sites := by
          rw [List.getD_eq_getElem _ 0 (by wr_omega)]
          exact List.idxOf_lt_length_iff.mp hp_lt
        have he_eq : txWords[pOff + 2 + P.verts.length + curIdx]'(by wr_omega) =
            P.edges[curIdx]'(by wr_omega) := tx_encode_getElem_edge hk (by change curIdx < P.edges.length; wr_omega)
        have hseg_next := splitPathSegsUpTo_step_mem (k := k) hm1 (by wr_omega : i1 < i) hv_mem
        wr_set newSeg : PathSeg := {
          pathIdx := k, lo := curIdx, hi := i,
          startPos := curPos,
          endPos := S.sites.idxOf (P.verts.getD i 0),
          isCap := decide (S.graph.m ≤ P.edges.getD curIdx 0) }
        have hstep_segs : curSegs ++ [newSeg] = splitPathSegsUpTo S k P i1 (i + 1) := by
          rw [hinv_3, hseg_next]; simp only [newSeg, curPos, hinv_4]
        have hstep_last : i = (siteIdxsUpTo S P i1 (i + 1)).getLastD i1 := by
          rw [siteIdxsUpTo_step (by wr_omega)]; simp only [hv_mem, ↓reduceIte]; simp
        have htank_split : 6 * (P.verts.length - curSegs.length) + ro =
            6 + (6 * (P.verts.length - (curSegs.length + 1)) + ro) := by wr_omega
        have hsr_eq : segRecWords Ps newSeg =
            [curPos, S.sites.idxOf (P.verts.getD i 0), if newSeg.isCap then 1 else 0,
             pOff + 1 + curIdx, pOff + 1 + P.verts.length + 1 + curIdx, i - curIdx] := by
          have heoff_eq : pOff + 2 + P.verts.length + curIdx = pOff + 1 + P.verts.length + 1 + curIdx := by wr_omega
          simp only [segRecWords, newSeg, hP_eq, pOff, heoff_eq]
        sep_apply (congrArg (Assn.tank (segsPtr + 6 * (cnt0 + curSegs.length))) htank_split)
        sep_step -- e := mem[bufPtr + eBase + curIdx]
        have he_idx' : pOff + P.verts.length + curIdx + 2 = pOff + 2 + P.verts.length + curIdx := by wr_omega
        have he' : e = P.edges[curIdx]'(by wr_omega) := by simp only [he, he_idx']; exact he_eq
        sep_step -- isC := 0
        sep_step -- if e < gM
        · -- `e < gM`: `isCap = false`
          have he_lt : P.edges.getD curIdx 0 < S.graph.m := by
            rw [List.getD_eq_getElem _ 0 (by wr_omega)]; rwa [← he']
          have hcapF : newSeg.isCap = false := decide_eq_false (by wr_omega)
          sep_step -- skip
          sep_step from (applyCapAt capAt cnt0 curSegs, cnt0 + curSegs.length,
            curPos, S.sites.idxOf (P.verts.getD i 0), false,
            pOff + 1 + curIdx, pOff + 1 + P.verts.length + 1 + curIdx, i - curIdx,
            6 * (P.verts.length - (curSegs.length + 1)) + ro)
          have hflat_next : Assn.list (segsPtr + 6 * cnt0) (flatSegRecs Ps curSegs) *
              Assn.list (segsPtr + 6 * (cnt0 + curSegs.length))
                [curPos, S.sites.idxOf (P.verts.getD i 0), 0,
                 pOff + 1 + curIdx, pOff + 1 + P.verts.length + 1 + curIdx, i - curIdx] =
              Assn.list (segsPtr + 6 * cnt0) (flatSegRecs Ps (curSegs ++ [newSeg])) := by
            rw [flatSegRecs_append, Assn.list_append, flatSegRecs_length]
            have hptr' : segsPtr + 6 * cnt0 + 6 * curSegs.length = segsPtr + 6 * (cnt0 + curSegs.length) := by wr_omega
            rw [hptr', show flatSegRecs Ps [newSeg] = segRecWords Ps newSeg by simp [flatSegRecs],
              hsr_eq, hcapF]; rfl
          have htank_next : Assn.tank (segsPtr + 6 * (cnt0 + curSegs.length + 1))
                (6 * (P.verts.length - (curSegs.length + 1)) + ro) =
              Assn.tank (segsPtr + 6 * (cnt0 + (curSegs ++ [newSeg]).length))
                (6 * (P.verts.length - (curSegs ++ [newSeg]).length) + ro) := by
            simp [Nat.add_assoc]
          have hcap_next : applyCapAt capAt cnt0 (curSegs ++ [newSeg]) =
              applyCapAt capAt cnt0 curSegs := by
            rw [applyCapAt_append, applyCapAt, applyCapAt, updateCapAt, hcapF]; rfl
          sep_apply hflat_next
          sep_apply htank_next
          sep_apply (congrArg (Assn.list capAtPtr) hcap_next.symm)
          sep_step -- curIdx := i
          sep_step -- curPos := p
          all_goals try (unfold writeOneSegRecCost; push_cast; wr_omega)
        · -- `gM ≤ e`: `isCap = true`
          have he_ge : S.graph.m ≤ P.edges.getD curIdx 0 := by
            rw [List.getD_eq_getElem _ 0 (by wr_omega)]; rwa [← he']
          have hcapT : newSeg.isCap = true := decide_eq_true he_ge
          sep_step -- isC := 1
          sep_step from (applyCapAt capAt cnt0 curSegs, cnt0 + curSegs.length,
            curPos, S.sites.idxOf (P.verts.getD i 0), true,
            pOff + 1 + curIdx, pOff + 1 + P.verts.length + 1 + curIdx, i - curIdx,
            6 * (P.verts.length - (curSegs.length + 1)) + ro)
          have hflat_next : Assn.list (segsPtr + 6 * cnt0) (flatSegRecs Ps curSegs) *
              Assn.list (segsPtr + 6 * (cnt0 + curSegs.length))
                [curPos, S.sites.idxOf (P.verts.getD i 0), 1,
                 pOff + 1 + curIdx, pOff + 1 + P.verts.length + 1 + curIdx, i - curIdx] =
              Assn.list (segsPtr + 6 * cnt0) (flatSegRecs Ps (curSegs ++ [newSeg])) := by
            rw [flatSegRecs_append, Assn.list_append, flatSegRecs_length]
            have hptr' : segsPtr + 6 * cnt0 + 6 * curSegs.length = segsPtr + 6 * (cnt0 + curSegs.length) := by wr_omega
            rw [hptr', show flatSegRecs Ps [newSeg] = segRecWords Ps newSeg by simp [flatSegRecs],
              hsr_eq, hcapT]; rfl
          have htank_next : Assn.tank (segsPtr + 6 * (cnt0 + curSegs.length + 1))
                (6 * (P.verts.length - (curSegs.length + 1)) + ro) =
              Assn.tank (segsPtr + 6 * (cnt0 + (curSegs ++ [newSeg]).length))
                (6 * (P.verts.length - (curSegs ++ [newSeg]).length) + ro) := by
            simp [Nat.add_assoc]
          have hcap_next : applyCapAt capAt cnt0 (curSegs ++ [newSeg]) =
              (applyCapAt capAt cnt0 curSegs).set
                (min curPos (S.sites.idxOf (P.verts.getD i 0))) (cnt0 + curSegs.length) := by
            rw [applyCapAt_append, applyCapAt, applyCapAt, updateCapAt, hcapT]; rfl
          sep_apply hflat_next
          sep_apply htank_next
          sep_apply (congrArg (Assn.list capAtPtr) hcap_next.symm)
          sep_step -- curIdx := i
          sep_step -- curPos := p
          all_goals try (unfold writeOneSegRecCost; push_cast; wr_omega)
      · -- `¬ p < n`, so `P.verts[i] ∉ S.sites`
        have hv_not : P.verts.getD i 0 ∉ S.sites := by
          rw [List.getD_eq_getElem _ 0 (by wr_omega)]
          have hge : S.sites.length ≤ S.sites.idxOf (P.verts[i]'(by wr_omega)) := by rwa [← hp']
          intro hmem
          have := List.idxOf_lt_length_of_mem hmem; wr_omega
        have hsame_s : curSegs = splitPathSegsUpTo S k P i1 (i + 1) := by
          rw [splitPathSegsUpTo_step_not_mem (by wr_omega) hv_not, hinv_3]
        have hsame_i : curIdx = (siteIdxsUpTo S P i1 (i + 1)).getLastD i1 := by
          rw [siteIdxsUpTo_step (by wr_omega)]; simp only [hv_not, ↓reduceIte, hinv_4]
        sep_step -- skip
    · -- `gN ≤ v`, so `v ∉ S.sites`
      have hv_not : P.verts.getD i 0 ∉ S.sites := by
        rw [List.getD_eq_getElem _ 0 (by wr_omega)]
        have hge : S.graph.n ≤ P.verts[i]'(by wr_omega) := by rwa [← hv']
        intro hmem; have := hS.2.2 _ hmem; wr_omega
      have hsame_s : curSegs = splitPathSegsUpTo S k P i1 (i + 1) := by
        rw [splitPathSegsUpTo_step_not_mem (by wr_omega) hv_not, hinv_3]
      have hsame_i : curIdx = (siteIdxsUpTo S P i1 (i + 1)).getLastD i1 := by
        rw [siteIdxsUpTo_step (by wr_omega)]; simp only [hv_not, ↓reduceIte, hinv_4]
      sep_step -- skip
      sep_step -- if p < n
      sep_step -- skip
  · -- Loop exit (`i = i2 + 1`)
    have hsegs_final : curSegs = splitPathSegs S k (Ps.getD k ⟨[], []⟩)
        (firstOrigIdx S (Ps.getD k ⟨[], []⟩)) (lastOrigIdx S (Ps.getD k ⟨[], []⟩)) := by
      rw [hinv_3, hi2_eq, hP_eq]; rfl
    sep_apply (congrArg (fun x => Assn.list (segsPtr + 6 * cnt0) (flatSegRecs Ps x)) hsegs_final)
    sep_apply (show Assn.tank (segsPtr + 6 * (cnt0 + curSegs.length))
          (6 * (P.verts.length - curSegs.length) + ro) =
        Assn.tank (segsPtr + 6 * (cnt0 + (splitPathSegs S k (Ps.getD k ⟨[], []⟩)
            (firstOrigIdx S (Ps.getD k ⟨[], []⟩)) (lastOrigIdx S (Ps.getD k ⟨[], []⟩))).length))
          (6 * ((Ps.getD k ⟨[], []⟩).verts.length - (splitPathSegs S k (Ps.getD k ⟨[], []⟩)
            (firstOrigIdx S (Ps.getD k ⟨[], []⟩)) (lastOrigIdx S (Ps.getD k ⟨[], []⟩))).length) + ro) by
      rw [hsegs_final, hP_eq])
    sep_apply (congrArg (fun x => Assn.list capAtPtr (applyCapAt capAt cnt0 x)) hsegs_final)
    sep_step -- return cnt
    rw [← hsegs_final, hP_eq]; wr_omega
  all_goals first
    | (rw [hi1_eq, splitPathSegsUpTo_init hm1]; (try simp); done)
    | (rw [hi1_eq, siteIdxsUpTo_init hm1]; try simp)
    | (rw [hi1_eq]; simp only [hcurPos, hv0', sitePosTable_getElem hv0_lt]; rw [List.getD_eq_getElem _ 0 (by wr_omega)])
    | (rw [hi1_eq, splitPathSegsUpTo_init hm1, mul_comm];
       refine Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc ?_);
       rw [hi2_eq]; unfold extractOnePathSegsCost findFirstOrigBufCost findLastOrigBufCost;
       push_cast; wr_omega)

/-- One path step of `extractSegments`: extracts segments for path `k`, updates `slicesPtr` and
`pairsPtr` at slot `k`, and returns the next `pathOff`. -/
wram_def extractSegStep (oneP : ℕ)
    (txPtr, k, pathOff, gN, gM, n, posPtr, segsPtr, slicesPtr, pairsPtr, capAtPtr, cnt) {
  lo := cnt
  cnt := oneP(txPtr, pathOff, gN, gM, n, posPtr, segsPtr, capAtPtr, cnt)
  mem[slicesPtr + k + k] := lo
  mem[slicesPtr + k + k + 1] := cnt
  sPos := mem[segsPtr + 6 * lo]
  ePos := mem[segsPtr + 6 * (cnt - 1) + 1]
  mem[pairsPtr + k + k] := sPos
  mem[pairsPtr + k + k + 1] := ePos
  vLen := mem[txPtr + pathOff]
  eLen := mem[txPtr + pathOff + 1 + vLen]
  return pathOff + 2 + vLen + eLen
}

/-- Extract all segments of all `u` paths in `txPtr`, populate `capAtPtr`, initialize `slicesPtr`
and `pairsPtr`, and return the total segment count `segs.length`. -/
wram_def extractSegments (stepP : ℕ)
    (txPtr, u, gN, gM, n, maxSegs, posPtr, segsPtr, slicesPtr, pairsPtr, capAtPtr) {
  for pos in 0 .. n {
    mem[capAtPtr + pos] := maxSegs
  }
  pathOff := 1
  cnt := 0
  for k in 0 .. u {
    pathOff := stepP(txPtr, k, pathOff, gN, gM, n, posPtr, segsPtr, slicesPtr, pairsPtr, capAtPtr, cnt)
    cnt := mem[slicesPtr + k + k + 1]
  }
  return cnt
}

/-- Helper: sum of vertex lengths of the first `k` paths is strictly less than `txWords.length`. -/
theorem sum_verts_le_tx_length (Ps : List Path) (k : ℕ) :
    ((Ps.take k).map fun P => P.verts.length).sum ≤ ((Ps.take k).flatMap Path.encode).length := by
  induction Ps generalizing k with
  | nil => simp
  | cons P tl ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
        List.length_append, path_encode_length]
      have := ih k'; wr_omega

/-- Prefix `k` of `flattenChains F`: the flattened segments and slices of chains `0 .. k - 1`. -/
def flattenPrefix {S : Society} {u : ℕ} {Ps : List Path}
    (F : TrimmedSegFamily S u Ps) : ℕ → List PathSeg × List (ℕ × ℕ)
  | 0 => ([], [])
  | k + 1 =>
    let prev := flattenPrefix F k
    if hk : k < u then
      let c := F.chains ⟨k, hk⟩
      (prev.1 ++ c, prev.2 ++ [(prev.1.length, prev.1.length + c.length)])
    else prev

theorem flattenPrefix_full {S : Society} {u : ℕ} {Ps : List Path}
    (F : TrimmedSegFamily S u Ps) :
    flattenPrefix F u = flattenChains F := by
  have haux : ∀ k (hk : k ≤ u),
      flattenChainsGo F k (flattenPrefix F k).1 (flattenPrefix F k).2 = flattenPrefix F u := by
    intro k hk
    have hrec : ∀ d (hd : k + d = u),
        flattenChainsGo F k (flattenPrefix F k).1 (flattenPrefix F k).2 = flattenPrefix F u := by
      intro d
      induction d generalizing k with
      | zero =>
        intro hd; subst hd
        unfold flattenChainsGo; simp
      | succ d ih =>
        intro hd
        have hku : k < u := by wr_omega
        unfold flattenChainsGo
        simp only [hku, ↓reduceDIte]
        have hstep : flattenPrefix F (k + 1) =
            ((flattenPrefix F k).1 ++ F.chains ⟨k, hku⟩,
             (flattenPrefix F k).2 ++ [((flattenPrefix F k).1.length,
               (flattenPrefix F k).1.length + (F.chains ⟨k, hku⟩).length)]) := by
          simp [flattenPrefix, hku]
        have h1 : (flattenPrefix F k).1 ++ F.chains ⟨k, hku⟩ = (flattenPrefix F (k + 1)).1 :=
          (congrArg Prod.fst hstep).symm
        have h2 : (flattenPrefix F k).2 ++ [((flattenPrefix F k).1.length,
            (flattenPrefix F k).1.length + (F.chains ⟨k, hku⟩).length)] = (flattenPrefix F (k + 1)).2 :=
          (congrArg Prod.snd hstep).symm
        rw [h1, h2]
        exact ih (k + 1) (by wr_omega) (by wr_omega)
    exact hrec (u - k) (by wr_omega)
  exact (haux 0 (Nat.zero_le _)).symm

/-- Input bundle for `extractSegments`. -/
structure ExtractSegInput where
  S : Society
  u : ℕ
  Ps : List Path
  F : TrimmedSegFamily S u Ps
  maxSegs : ℕ

def extractSegmentsSpec (w : ℕ) : Spec ExtractSegInput where
  pre := fun inp args =>
    ⨆ (txPtr : ℕ) (posPtr : ℕ) (segsPtr : ℕ) (slicesPtr : ℕ) (pairsPtr : ℕ) (capAtPtr : ℕ),
      let S := inp.S
      let u := inp.u
      let Ps := inp.Ps
      let F := inp.F
      let txWords := (Transaction.mk Ps).encode
      ⌜args = [txPtr, u, S.graph.n, S.graph.m, S.sites.length, inp.maxSegs,
          posPtr, segsPtr, slicesPtr, pairsPtr, capAtPtr] ∧
        S.IsValid ∧ Ps.length = u ∧ txWords.length ≤ inp.maxSegs ∧
        (∀ k : Fin u, F.chains k = splitPathSegs S k.1 (Ps.getD k.1 ⟨[], []⟩)
          (firstOrigIdx S (Ps.getD k.1 ⟨[], []⟩)) (lastOrigIdx S (Ps.getD k.1 ⟨[], []⟩))) ∧
        (∀ k : Fin u,
          let P := Ps.getD k.1 ⟨[], []⟩
          P.verts.length = P.edges.length + 1 ∧
          firstOrigIdx S P < lastOrigIdx S P ∧
          lastOrigIdx S P < P.verts.length ∧
          P.verts.getD (firstOrigIdx S P) 0 ∈ S.sites ∧
          P.verts.getD (lastOrigIdx S P) 0 ∈ S.sites) ∧
        txPtr + txWords.length < 2 ^ w ∧
        posPtr + S.graph.n < 2 ^ w ∧
        segsPtr + 6 * inp.maxSegs < 2 ^ w ∧
        slicesPtr + 2 * u < 2 ^ w ∧
        pairsPtr + 2 * u < 2 ^ w ∧
        capAtPtr + S.sites.length < 2 ^ w ∧
        S.graph.n < 2 ^ w ∧ S.graph.m < 2 ^ w ∧ S.sites.length < 2 ^ w ∧
        inp.maxSegs < 2 ^ w⌝ *
      Assn.list txPtr txWords *
      Assn.list posPtr (sitePosTable S) *
      Assn.tank segsPtr (6 * inp.maxSegs) *
      Assn.tank slicesPtr (2 * u) *
      Assn.tank pairsPtr (2 * u) *
      Assn.tank capAtPtr S.sites.length
  post := fun inp args ret =>
    ⨆ (txPtr : ℕ) (posPtr : ℕ) (segsPtr : ℕ) (slicesPtr : ℕ) (pairsPtr : ℕ) (capAtPtr : ℕ),
      let S := inp.S
      let u := inp.u
      let Ps := inp.Ps
      let F := inp.F
      let txWords := (Transaction.mk Ps).encode
      let segs := (flattenChains F).1
      let initSlices := (flattenChains F).2
      ⌜args = [txPtr, u, S.graph.n, S.graph.m, S.sites.length, inp.maxSegs,
          posPtr, segsPtr, slicesPtr, pairsPtr, capAtPtr] ∧
        ret = segs.length ∧ segs.length ≤ inp.maxSegs⌝ *
      Assn.list txPtr txWords *
      Assn.list posPtr (sitePosTable S) *
      Assn.list segsPtr (flatSegRecs Ps segs) *
      Assn.tank (segsPtr + 6 * segs.length) (6 * (inp.maxSegs - segs.length)) *
      Assn.list slicesPtr (pairEnds initSlices) *
      Assn.list pairsPtr (pairEnds (sliceIdxPairs segs initSlices)) *
      Assn.list capAtPtr (applyCapAt (List.replicate S.sites.length inp.maxSegs) 0 segs)

def extractSegmentsCost (n txLen u : ℕ) : ℕ :=
  45 * n + 350 * txLen + 500 * u + 160

private theorem pairEnds_append_pair (ps : List (ℕ × ℕ)) (a b : ℕ) :
    pairEnds (ps ++ [(a, b)]) = pairEnds ps ++ [a, b] := by
  simp [pairEnds]

private theorem list_set_pair_zero {l : List ℕ} {k a b m : ℕ}
    (hlen : l.length = 2 * k + 2 + m) :
    ((l.take (2 * k) ++ List.replicate (2 + m) 0).set (k + k) a).set (k + k + 1) b =
      l.take (2 * k) ++ [a, b] ++ List.replicate m 0 := by
  have ht : (l.take (2 * k)).length = 2 * k := by simp; wr_omega
  have hrep : List.replicate (2 + m) 0 = 0 :: 0 :: List.replicate m 0 := by
    rw [show 2 + m = (m + 1) + 1 by wr_omega, List.replicate_succ, List.replicate_succ]
  rw [hrep]
  have h1 : (l.take (2 * k) ++ 0 :: 0 :: List.replicate m 0).set (k + k) a =
      l.take (2 * k) ++ a :: 0 :: List.replicate m 0 := by
    rw [List.set_append]
    simp only [ht, show ¬ k + k < 2 * k by wr_omega, ↓reduceIte,
      show k + k - 2 * k = 0 by wr_omega, List.set_cons_zero]
  rw [h1, List.set_append]
  simp only [ht, show ¬ k + k + 1 < 2 * k by wr_omega, ↓reduceIte,
    show k + k + 1 - 2 * k = 1 by wr_omega, List.set_cons_succ, List.set_cons_zero,
    List.append_assoc, List.cons_append, List.nil_append]

/-- Input bundle for `extractSegStep`. -/
structure ExtractStepInput where
  S : Society
  u : ℕ
  Ps : List Path
  F : TrimmedSegFamily S u Ps
  maxSegs : ℕ
  k : ℕ

def extractSegStepSpec (w : ℕ) : Spec ExtractStepInput where
  pre := fun inp args =>
    ⨆ (txPtr : ℕ) (posPtr : ℕ) (segsPtr : ℕ) (slicesPtr : ℕ) (pairsPtr : ℕ) (capAtPtr : ℕ),
      let S := inp.S
      let u := inp.u
      let Ps := inp.Ps
      let F := inp.F
      let k := inp.k
      let txWords := (Transaction.mk Ps).encode
      let segsK := (flattenPrefix F k).1
      let slicesK := (flattenPrefix F k).2
      ⌜args = [txPtr, k, pathWordOff Ps k, S.graph.n, S.graph.m, S.sites.length,
          posPtr, segsPtr, slicesPtr, pairsPtr, capAtPtr, segsK.length] ∧
        S.IsValid ∧ Ps.length = u ∧ k < u ∧ txWords.length ≤ inp.maxSegs ∧
        segsK.length ≤ ((Ps.take k).map fun P => P.verts.length).sum ∧
        slicesK.length = k ∧
        (∀ j : Fin u, F.chains j = splitPathSegs S j.1 (Ps.getD j.1 ⟨[], []⟩)
          (firstOrigIdx S (Ps.getD j.1 ⟨[], []⟩)) (lastOrigIdx S (Ps.getD j.1 ⟨[], []⟩))) ∧
        (∀ j : Fin u,
          let P := Ps.getD j.1 ⟨[], []⟩
          P.verts.length = P.edges.length + 1 ∧
          firstOrigIdx S P < lastOrigIdx S P ∧
          lastOrigIdx S P < P.verts.length ∧
          P.verts.getD (firstOrigIdx S P) 0 ∈ S.sites ∧
          P.verts.getD (lastOrigIdx S P) 0 ∈ S.sites) ∧
        txPtr + txWords.length < 2 ^ w ∧
        posPtr + S.graph.n < 2 ^ w ∧
        segsPtr + 6 * inp.maxSegs < 2 ^ w ∧
        slicesPtr + 2 * u < 2 ^ w ∧
        pairsPtr + 2 * u < 2 ^ w ∧
        capAtPtr + S.sites.length < 2 ^ w ∧
        S.graph.n < 2 ^ w ∧ S.graph.m < 2 ^ w ∧ S.sites.length < 2 ^ w ∧
        inp.maxSegs < 2 ^ w⌝ *
      Assn.list txPtr txWords *
      Assn.list posPtr (sitePosTable S) *
      Assn.list segsPtr (flatSegRecs Ps segsK) *
      Assn.tank (segsPtr + 6 * segsK.length) (6 * (inp.maxSegs - segsK.length)) *
      Assn.list slicesPtr (pairEnds slicesK ++ List.replicate (2 * (u - k)) 0) *
      Assn.list pairsPtr (pairEnds (sliceIdxPairs segsK slicesK) ++ List.replicate (2 * (u - k)) 0) *
      Assn.list capAtPtr (applyCapAt (List.replicate S.sites.length inp.maxSegs) 0 segsK)
  post := fun inp args ret =>
    ⨆ (txPtr : ℕ) (posPtr : ℕ) (segsPtr : ℕ) (slicesPtr : ℕ) (pairsPtr : ℕ) (capAtPtr : ℕ),
      let S := inp.S
      let u := inp.u
      let Ps := inp.Ps
      let F := inp.F
      let k := inp.k
      let txWords := (Transaction.mk Ps).encode
      let segsK := (flattenPrefix F k).1
      let segs1 := (flattenPrefix F (k + 1)).1
      let slices1 := (flattenPrefix F (k + 1)).2
      ⌜args = [txPtr, k, pathWordOff Ps k, S.graph.n, S.graph.m, S.sites.length,
          posPtr, segsPtr, slicesPtr, pairsPtr, capAtPtr, segsK.length] ∧
        ret = pathWordOff Ps (k + 1) ∧
        segs1.length ≤ ((Ps.take (k + 1)).map fun P => P.verts.length).sum ∧
        slices1.length = k + 1⌝ *
      Assn.list txPtr txWords *
      Assn.list posPtr (sitePosTable S) *
      Assn.list segsPtr (flatSegRecs Ps segs1) *
      Assn.tank (segsPtr + 6 * segs1.length) (6 * (inp.maxSegs - segs1.length)) *
      Assn.list slicesPtr (pairEnds slices1 ++ List.replicate (2 * (u - (k + 1))) 0) *
      Assn.list pairsPtr (pairEnds (sliceIdxPairs segs1 slices1) ++ List.replicate (2 * (u - (k + 1))) 0) *
      Assn.list capAtPtr (applyCapAt (List.replicate S.sites.length inp.maxSegs) 0 segs1)

def extractSegStepCost (vLen : ℕ) : ℕ := extractOnePathSegsCost vLen + 160

private theorem flattenPrefix_slice_bounds {S : Society} {u : ℕ} {Ps : List Path}
    (F : TrimmedSegFamily S u Ps) (k : ℕ) (hk : k ≤ u) :
    ∀ sl ∈ (flattenPrefix F k).2, sl.1 < sl.2 ∧ sl.2 ≤ (flattenPrefix F k).1.length := by
  induction k with
  | zero => intro _ h; simp [flattenPrefix] at h
  | succ k ih =>
    intro sl hsl
    have hku : k < u := by wr_omega
    simp only [flattenPrefix, hku, ↓reduceDIte, List.mem_append, List.mem_singleton] at hsl ⊢
    rcases hsl with h1 | rfl
    · have := ih (by wr_omega) sl h1; simp; wr_omega
    · have := F.chains_nonempty ⟨k, hku⟩; simp; wr_omega

private theorem sliceIdxPairs_append_prefix {S : Society} {u : ℕ} {Ps : List Path}
    (F : TrimmedSegFamily S u Ps) {k : ℕ} (hk : k ≤ u) (extra : List PathSeg) :
    sliceIdxPairs ((flattenPrefix F k).1 ++ extra) (flattenPrefix F k).2 =
      sliceIdxPairs (flattenPrefix F k).1 (flattenPrefix F k).2 := by
  unfold sliceIdxPairs
  apply List.map_congr_left
  intro sl hsl
  have ⟨h1, h2⟩ := flattenPrefix_slice_bounds F k hk sl hsl
  have hg1 : ((flattenPrefix F k).1 ++ extra).getD sl.1 ⟨0, 0, 0, 0, 0, false⟩ =
      (flattenPrefix F k).1.getD sl.1 ⟨0, 0, 0, 0, 0, false⟩ := by
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left (by wr_omega),
      ← List.getD_eq_getElem _ _ (by wr_omega)]
  have hg2 : ((flattenPrefix F k).1 ++ extra).getD (sl.2 - 1) ⟨0, 0, 0, 0, 0, false⟩ =
      (flattenPrefix F k).1.getD (sl.2 - 1) ⟨0, 0, 0, 0, 0, false⟩ := by
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left (by wr_omega),
      ← List.getD_eq_getElem _ _ (by wr_omega)]
  rw [hg1, hg2]

private theorem pairEnds_getElem_snd {ps : List (ℕ × ℕ)} {k : ℕ} (hk : k < ps.length) :
    (pairEnds ps)[k + k + 1]'(by rw [length_pairEnds]; wr_omega) = (ps[k]'hk).2 := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p tl ih =>
    cases k with
    | zero => simp [pairEnds]
    | succ k' =>
      simp only [pairEnds, List.flatMap_cons, List.cons_append, List.nil_append,
        show k' + 1 + (k' + 1) + 1 = (k' + k' + 1) + 2 by wr_omega, List.getElem_cons_succ]
      exact ih (by simpa using hk)

set_option maxHeartbeats 400000 in
theorem extractSegStep_meets {w : ℕ} {p : Program} {f oneP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (extractSegStep oneP))
    (hone : Meets w p oneP ((extractOnePathSegsSpec w).withCost fun x _ =>
      extractOnePathSegsCost (x.2.1.getD x.2.2.1 ⟨[], []⟩).verts.length)) :
    Meets w p f ((extractSegStepSpec w).withCost fun inp _ =>
      extractSegStepCost (inp.Ps.getD inp.k ⟨[], []⟩).verts.length) := by
  sep_enter inp with
    hS hPsLen hku hmaxSegs hsegsK_le hslicesK_len hchains hpathProps
    htxfit hposfit hsegfit hslfit hprfit hcapfit hgNfit hgMfit hnfit hmaxfit
  wr_set S := inp.S; wr_set u := inp.u; wr_set Ps := inp.Ps; wr_set F := inp.F; wr_set maxSegs := inp.maxSegs
  wr_set k := inp.k; wr_set txWords := (Transaction.mk Ps).encode
  wr_set fp := flattenPrefix F k; wr_set segsK := fp.1; wr_set slicesK := fp.2
  change segsK.length ≤ ((Ps.take k).map fun P => P.verts.length).sum at hsegsK_le
  wr_set P := Ps[k]'(by wr_omega)
  have hP_eq : Ps.getD k ⟨[], []⟩ = P := List.getD_eq_getElem Ps ⟨[], []⟩ (by wr_omega)
  have hku' : k < inp.u := hku
  have hch_k := hchains ⟨k, hku'⟩
  obtain ⟨hpp1, hpp2, hpp3, hpp4, hpp5⟩ := hpathProps ⟨k, hku'⟩
  dsimp only at hpp1 hpp2 hpp3 hpp4 hpp5
  have hpp_k := hpathProps ⟨k, hku'⟩
  rw [hP_eq] at hch_k hpp_k
  wr_set newSegs := F.chains ⟨k, hku'⟩
  have hfp_next : flattenPrefix F (k + 1) =
      (segsK ++ newSegs, slicesK ++ [(segsK.length, segsK.length + newSegs.length)]) := by
    simp only [flattenPrefix, hku', ↓reduceDIte, fp, segsK, slicesK, newSegs]
  have htx_len : txWords.length = (Transaction.mk Ps).encode.length := rfl
  have hsum_step : ((Ps.take (k + 1)).map fun P => P.verts.length).sum =
      ((Ps.take k).map fun P => P.verts.length).sum + P.verts.length := by
    rw [List.take_succ_eq_append_getElem (by wr_omega : k < Ps.length), List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton]
  have hsum_le : ((Ps.take k).map fun P => P.verts.length).sum + P.verts.length ≤ txWords.length := by
    have h2 := sum_verts_le_tx_length Ps (k + 1)
    have h3 : ((Ps.take (k + 1)).flatMap Path.encode).length < txWords.length := by
      have hb := pathWordOff_add_le_tx_length (Ps := Ps) (by wr_omega : k < Ps.length)
      have hs := pathWordOff_succ (Ps := Ps) (by wr_omega : k < Ps.length)
      rw [← htx_len] at hb; unfold pathWordOff at hs hb; wr_omega
    wr_omega
  have hroom : P.verts.length ≤ maxSegs - segsK.length := by wr_omega
  have htank_split : 6 * (maxSegs - segsK.length) =
      6 * P.verts.length + 6 * (maxSegs - segsK.length - P.verts.length) := by wr_omega
  have hcap_len : (applyCapAt (List.replicate S.sites.length maxSegs) 0 segsK).length = S.sites.length := by
    rw [applyCapAt_length, List.length_replicate]
  have hbound_k : pathWordOff Ps k + (Path.encode P).length ≤ txWords.length :=
    pathWordOff_add_le_tx_length (Ps := Ps) (by wr_omega : k < Ps.length)
  have hplen_k := path_encode_length P
  have hne_k : 0 < newSegs.length := F.chains_nonempty ⟨k, hku'⟩
  have hnew_eq : splitPathSegs S k (Ps.getD k ⟨[], []⟩)
      (firstOrigIdx S (Ps.getD k ⟨[], []⟩)) (lastOrigIdx S (Ps.getD k ⟨[], []⟩)) = newSegs := by
    rw [hP_eq]; exact hch_k.symm
  have hP_vlen : (Ps.getD k ⟨[], []⟩).verts.length = P.verts.length :=
    congrArg (fun x => x.verts.length) hP_eq
  sep_step -- lo := cnt
  sep_apply (congrArg (Assn.tank (segsPtr + 6 * segsK.length)) htank_split)
  sep_step from (S, Ps, k, applyCapAt (List.replicate S.sites.length maxSegs) 0 segsK,
    segsK.length, 6 * (maxSegs - segsK.length - P.verts.length))
  have hcnt_eq : cnt = segsK.length + newSegs.length := by rwa [← hnew_eq]
  have hnew_le : newSegs.length ≤ P.verts.length := by rwa [← hnew_eq, ← hP_eq]
  subst hcnt_eq
  have hsegs_merge : Assn.list segsPtr (flatSegRecs Ps segsK) *
      Assn.list (segsPtr + 6 * segsK.length) (flatSegRecs Ps newSegs) =
      Assn.list segsPtr (flatSegRecs Ps (segsK ++ newSegs)) := by
    rw [flatSegRecs_append, Assn.list_append, flatSegRecs_length]
  have htank_merge : 6 * (P.verts.length - newSegs.length) +
      6 * (maxSegs - segsK.length - P.verts.length) =
      6 * (maxSegs - (segsK ++ newSegs).length) := by
    simp only [List.length_append]; wr_omega
  have hcap_merge : applyCapAt (applyCapAt (List.replicate S.sites.length maxSegs) 0 segsK)
      segsK.length newSegs =
      applyCapAt (List.replicate S.sites.length maxSegs) 0 (segsK ++ newSegs) := by
    rw [applyCapAt_append]; simp
  sep_apply (congrArg (fun x => Assn.list (segsPtr + 6 * segsK.length) (flatSegRecs Ps x)) hnew_eq)
  sep_apply hsegs_merge
  sep_apply (congrArg (fun x => Assn.tank (segsPtr + 6 * (segsK.length + x.length))
    (6 * (P.verts.length - x.length) + 6 * (maxSegs - segsK.length - P.verts.length))) hnew_eq)
  sep_apply (show Assn.tank (segsPtr + 6 * (segsK.length + newSegs.length))
      (6 * (P.verts.length - newSegs.length) + 6 * (maxSegs - segsK.length - P.verts.length)) =
      Assn.tank (segsPtr + 6 * (segsK ++ newSegs).length) (6 * (maxSegs - (segsK ++ newSegs).length)) by
    rw [htank_merge, List.length_append])
  sep_apply (congrArg (fun x => Assn.list capAtPtr
    (applyCapAt (applyCapAt (List.replicate S.sites.length maxSegs) 0 segsK) segsK.length x)) hnew_eq)
  sep_apply (congrArg (Assn.list capAtPtr) hcap_merge)
  have hsl_len : (pairEnds slicesK ++ List.replicate (2 * (u - k)) 0).length = 2 * u := by
    rw [List.length_append, length_pairEnds, List.length_replicate, hslicesK_len]; wr_omega
  have hpr_len : (pairEnds (sliceIdxPairs segsK slicesK) ++ List.replicate (2 * (u - k)) 0).length = 2 * u := by
    rw [List.length_append, length_pairEnds, List.length_replicate, sliceIdxPairs, List.length_map, hslicesK_len]; wr_omega
  have hflat_len : (flatSegRecs Ps (segsK ++ newSegs)).length = 6 * (segsK.length + newSegs.length) := by
    rw [flatSegRecs_length, List.length_append]
  have hsPos_val : (flatSegRecs Ps (segsK ++ newSegs))[6 * segsK.length]'(by wr_omega) =
      ((segsK ++ newSegs).getD segsK.length ⟨0, 0, 0, 0, 0, false⟩).startPos := by
    have hg := flatSegRecs_getElem (Ps := Ps) (segs := segsK ++ newSegs)
      (g := segsK.length) (r := 0) (by simp; wr_omega) (by wr_omega)
    simp only [Nat.add_zero, segRecWords, List.getElem_cons_zero] at hg
    rw [hg, List.getD_eq_getElem _ _ (by simp; wr_omega)]
  have hePos_val : (flatSegRecs Ps (segsK ++ newSegs))[6 * (segsK.length + newSegs.length - 1) + 1]'(by wr_omega) =
      ((segsK ++ newSegs).getD (segsK.length + newSegs.length - 1) ⟨0, 0, 0, 0, 0, false⟩).endPos := by
    have hg := flatSegRecs_getElem (Ps := Ps) (segs := segsK ++ newSegs)
      (g := segsK.length + newSegs.length - 1) (r := 1) (by simp; wr_omega) (by wr_omega)
    simp only [segRecWords, List.getElem_cons_succ, List.getElem_cons_zero] at hg
    rw [hg, List.getD_eq_getElem _ _ (by simp; wr_omega)]
  have hvLen_k : txWords[pathWordOff Ps k]'(by wr_omega) = P.verts.length :=
    tx_encode_getElem_vLen (Ps := Ps) (by wr_omega : k < Ps.length)
  have heLen_k : txWords[pathWordOff Ps k + 1 + P.verts.length]'(by wr_omega) = P.edges.length :=
    tx_encode_getElem_eLen (Ps := Ps) (by wr_omega : k < Ps.length)
  sep_step -- mem[slicesPtr + k + k] := lo
  sep_step -- mem[slicesPtr + k + k + 1] := cnt
  sep_step -- sPos := mem[segsPtr + 6 * lo]
  have hsPos' : sPos = ((segsK ++ newSegs).getD segsK.length ⟨0, 0, 0, 0, 0, false⟩).startPos := by
    simp only [hsPos]; exact hsPos_val
  subst hsPos'
  sep_step -- ePos := mem[segsPtr + 6 * (cnt - 1) + 1]
  have hePos' : ePos = ((segsK ++ newSegs).getD (segsK.length + newSegs.length - 1) ⟨0, 0, 0, 0, 0, false⟩).endPos := by
    simp only [hePos]; exact hePos_val
  subst hePos'
  sep_step -- mem[pairsPtr + k + k] := sPos
  sep_step -- mem[pairsPtr + k + k + 1] := ePos
  have hpOff_lt : pathWordOff inp.Ps k < (Transaction.mk Ps).encode.length := by
    change pathWordOff Ps k < txWords.length; wr_omega
  have hpOff_lt2 : pathWordOff inp.Ps k + P.verts.length + 1 < (Transaction.mk Ps).encode.length := by
    change pathWordOff Ps k + P.verts.length + 1 < txWords.length; wr_omega
  sep_step -- vLen := mem[txPtr + pathOff]
  have hvLen' : vLen = P.verts.length := by simp only [hvLen]; exact hvLen_k
  subst hvLen'
  sep_step -- eLen := mem[txPtr + pathOff + 1 + vLen]
  have heIdx : pathWordOff inp.Ps k + P.verts.length + 1 = pathWordOff Ps k + 1 + P.verts.length := by
    change pathWordOff Ps k + P.verts.length + 1 = _; wr_omega
  have heLen' : eLen = P.edges.length := by simp only [heLen, heIdx]; exact heLen_k
  subst heLen'
  have hsl_update :
      ((pairEnds slicesK ++ List.replicate (2 * (inp.u - k)) 0).set (k + k) segsK.length).set (k + k + 1)
        (segsK.length + newSegs.length) =
      pairEnds (slicesK ++ [(segsK.length, segsK.length + newSegs.length)]) ++
        List.replicate (2 * (u - (k + 1))) 0 := by
    change ((pairEnds slicesK ++ List.replicate (2 * (u - k)) 0).set (k + k) segsK.length).set (k + k + 1)
      (segsK.length + newSegs.length) = _
    have hpe_l : (pairEnds slicesK).length = 2 * k := by rw [length_pairEnds, hslicesK_len]
    have hrep : 2 * (u - k) = 2 + 2 * (u - (k + 1)) := by wr_omega
    rw [hrep, pairEnds_append_pair, List.append_assoc]
    have haux := list_set_pair_zero (l := pairEnds slicesK ++ List.replicate (2 + 2 * (u - (k + 1))) 0)
      (k := k) (a := segsK.length) (b := segsK.length + newSegs.length) (m := 2 * (u - (k + 1)))
      (by simp [hpe_l]; wr_omega)
    simpa [List.take_left' hpe_l] using haux
  have hpr_prefix_eq : sliceIdxPairs (segsK ++ newSegs) slicesK = sliceIdxPairs segsK slicesK :=
    sliceIdxPairs_append_prefix F (by wr_omega) newSegs
  have hpr_update :
      ((pairEnds (sliceIdxPairs segsK slicesK) ++ List.replicate (2 * (inp.u - k)) 0).set (k + k)
          ((segsK ++ newSegs).getD segsK.length ⟨0, 0, 0, 0, 0, false⟩).startPos).set (k + k + 1)
          ((segsK ++ newSegs).getD (segsK.length + newSegs.length - 1) ⟨0, 0, 0, 0, 0, false⟩).endPos =
      pairEnds (sliceIdxPairs (segsK ++ newSegs)
          (slicesK ++ [(segsK.length, segsK.length + newSegs.length)])) ++
        List.replicate (2 * (u - (k + 1))) 0 := by
    change ((pairEnds (sliceIdxPairs segsK slicesK) ++ List.replicate (2 * (u - k)) 0).set (k + k) _).set (k + k + 1) _ = _
    have hpe_l : (pairEnds (sliceIdxPairs segsK slicesK)).length = 2 * k := by
      rw [length_pairEnds, sliceIdxPairs, List.length_map, hslicesK_len]
    have hrep : 2 * (u - k) = 2 + 2 * (u - (k + 1)) := by wr_omega
    rw [hrep]
    have haux := list_set_pair_zero
      (l := pairEnds (sliceIdxPairs segsK slicesK) ++ List.replicate (2 + 2 * (u - (k + 1))) 0)
      (k := k)
      (a := ((segsK ++ newSegs).getD segsK.length ⟨0, 0, 0, 0, 0, false⟩).startPos)
      (b := ((segsK ++ newSegs).getD (segsK.length + newSegs.length - 1) ⟨0, 0, 0, 0, 0, false⟩).endPos)
      (m := 2 * (u - (k + 1))) (by simp [hpe_l]; wr_omega)
    rw [List.take_left' hpe_l] at haux
    have hpair_app : sliceIdxPairs (segsK ++ newSegs) (slicesK ++ [(segsK.length, segsK.length + newSegs.length)]) =
        sliceIdxPairs segsK slicesK ++
          [(((segsK ++ newSegs).getD segsK.length ⟨0, 0, 0, 0, 0, false⟩).startPos,
            ((segsK ++ newSegs).getD (segsK.length + newSegs.length - 1) ⟨0, 0, 0, 0, 0, false⟩).endPos)] := by
      rw [← hpr_prefix_eq]; simp [sliceIdxPairs]
    rw [haux, hpair_app, pairEnds_append_pair, List.append_assoc]
  have hpoff_next : pathWordOff inp.Ps k + 2 + P.verts.length + P.edges.length = pathWordOff Ps (k + 1) := by
    change pathWordOff Ps k + 2 + (Ps[k]'(by wr_omega)).verts.length + (Ps[k]'(by wr_omega)).edges.length = _
    rw [pathWordOff_succ (by wr_omega : k < Ps.length), path_encode_length]; wr_omega
  have h_sl_eq : Assn.list slicesPtr
        (((pairEnds slicesK ++ List.replicate (2 * (inp.u - k)) 0).set (k + k) segsK.length).set (k + k + 1)
          (segsK.length + newSegs.length)) =
      Assn.list slicesPtr (pairEnds (flattenPrefix F (k + 1)).2 ++ List.replicate (2 * (u - (k + 1))) 0) := by
    rw [hfp_next]; exact congrArg (Assn.list slicesPtr) hsl_update
  have h_pr_eq : Assn.list pairsPtr
        (((pairEnds (sliceIdxPairs segsK slicesK) ++ List.replicate (2 * (inp.u - k)) 0).set (k + k)
          ((segsK ++ newSegs).getD segsK.length ⟨0, 0, 0, 0, 0, false⟩).startPos).set (k + k + 1)
          ((segsK ++ newSegs).getD (segsK.length + newSegs.length - 1) ⟨0, 0, 0, 0, 0, false⟩).endPos) =
      Assn.list pairsPtr (pairEnds (sliceIdxPairs (flattenPrefix F (k + 1)).1 (flattenPrefix F (k + 1)).2) ++
        List.replicate (2 * (u - (k + 1))) 0) := by
    rw [hfp_next]; exact congrArg (Assn.list pairsPtr) hpr_update
  sep_apply h_sl_eq
  sep_apply h_pr_eq
  sep_apply (show Assn.list segsPtr (flatSegRecs Ps (segsK ++ newSegs)) =
      Assn.list segsPtr (flatSegRecs Ps (flattenPrefix F (k + 1)).1) by rw [hfp_next])
  sep_apply (show Assn.tank (segsPtr + 6 * (segsK ++ newSegs).length) (6 * (maxSegs - (segsK ++ newSegs).length)) =
      Assn.tank (segsPtr + 6 * (flattenPrefix F (k + 1)).1.length)
        (6 * (maxSegs - (flattenPrefix F (k + 1)).1.length)) by rw [hfp_next])
  sep_apply (show Assn.list capAtPtr (applyCapAt (List.replicate S.sites.length maxSegs) 0 (segsK ++ newSegs)) =
      Assn.list capAtPtr (applyCapAt (List.replicate S.sites.length maxSegs) 0 (flattenPrefix F (k + 1)).1) by
    rw [hfp_next])
  sep_step -- return pathOff + 2 + vLen + eLen
  · unfold extractSegStepCost
    change (0 : ℤ) ≤ ↑(extractOnePathSegsCost (Ps.getD k ⟨[], []⟩).verts.length + 160) - 3 -
      ↑(extractOnePathSegsCost (Ps.getD k ⟨[], []⟩).verts.length) - 91
    push_cast; wr_omega
  · change (flattenPrefix F (k + 1)).1.length ≤ ((Ps.take (k + 1)).map fun P => P.verts.length).sum
    simp only [hfp_next, List.length_append, hsum_step]; wr_omega
  · change (flattenPrefix F (k + 1)).2.length = k + 1
    simp only [hfp_next, List.length_append, List.length_singleton, hslicesK_len]

theorem extractSegments_meets {w : ℕ} {p : Program} {f stepP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (extractSegments stepP))
    (hstep : Meets w p stepP ((extractSegStepSpec w).withCost fun inp _ =>
      extractSegStepCost (inp.Ps.getD inp.k ⟨[], []⟩).verts.length)) :
    Meets w p f ((extractSegmentsSpec w).withCost fun inp _ =>
      extractSegmentsCost inp.S.sites.length (Transaction.mk inp.Ps).encode.length inp.u) := by
  sep_enter inp with
    hS hPsLen hmaxSegs hchains hpathProps htxfit hposfit hsegfit hslfit hprfit hcapfit hgNfit hgMfit hnfit hmaxfit
  wr_set S := inp.S; wr_set u := inp.u; wr_set Ps := inp.Ps; wr_set F := inp.F; wr_set maxSegs := inp.maxSegs
  wr_set txWords := (Transaction.mk Ps).encode
  sep_apply Assn.tank_take capAtPtr S.sites.length 0
  sep_apply (show Assn.tank (capAtPtr + S.sites.length) 0 = 1 by simp [Assn.tank])
  sep_apply (show Assn.list capAtPtr (List.replicate S.sites.length 0) =
      Assn.list capAtPtr (fillConstPrefix maxSegs S.sites.length 0) by simp [fillConstPrefix])
  sep_for (fun pos =>
    ⟨[txPtr, u, S.graph.n, S.graph.m, S.sites.length, maxSegs, posPtr, segsPtr, slicesPtr, pairsPtr, capAtPtr,
      pos, 0, 0, 0],
      pos ≤ S.sites.length,
      30 * (S.sites.length - pos) + 350 * txWords.length + 480 * u + 120,
      [Assn.list txPtr txWords, Assn.list posPtr (sitePosTable S),
       Assn.tank segsPtr (6 * maxSegs), Assn.tank slicesPtr (2 * u),
       Assn.tank pairsPtr (2 * u),
       Assn.list capAtPtr (fillConstPrefix maxSegs S.sites.length pos)]⟩)
  · have hfl := fillConstPrefix_length (n := maxSegs) (show pos ≤ S.sites.length by wr_omega)
    sep_run
    exact fillConstPrefix_set hhi
  · have hcap_full : fillConstPrefix maxSegs S.sites.length S.sites.length =
        List.replicate S.sites.length maxSegs := by simp [fillConstPrefix]
    sep_apply (congrArg (Assn.list capAtPtr) hcap_full)
    sep_step -- pathOff := 1
    sep_step -- cnt := 0
    sep_apply Assn.tank_take slicesPtr (2 * u) 0
    sep_apply (show Assn.tank (slicesPtr + 2 * u) 0 = 1 by simp [Assn.tank])
    sep_apply (show Assn.list slicesPtr (List.replicate (2 * u) 0) =
        Assn.list slicesPtr (pairEnds (flattenPrefix F 0).2 ++ List.replicate (2 * (u - 0)) 0) by
      simp [flattenPrefix, pairEnds])
    sep_apply Assn.tank_take pairsPtr (2 * u) 0
    sep_apply (show Assn.tank (pairsPtr + 2 * u) 0 = 1 by simp [Assn.tank])
    sep_apply (show Assn.list pairsPtr (List.replicate (2 * u) 0) =
        Assn.list pairsPtr (pairEnds (sliceIdxPairs (flattenPrefix F 0).1 (flattenPrefix F 0).2) ++
          List.replicate (2 * (u - 0)) 0) by
      simp [flattenPrefix, sliceIdxPairs, pairEnds])
    have hseg_init : Assn.tank segsPtr (6 * maxSegs) =
        Assn.list segsPtr (flatSegRecs Ps (flattenPrefix F 0).1) *
        Assn.tank (segsPtr + 6 * (flattenPrefix F 0).1.length)
          (6 * (maxSegs - (flattenPrefix F 0).1.length)) := by
      simp [flattenPrefix, flatSegRecs]
    have hcap_init : Assn.list capAtPtr (List.replicate S.sites.length maxSegs) =
        Assn.list capAtPtr (applyCapAt (List.replicate S.sites.length maxSegs) 0 (flattenPrefix F 0).1) := by
      simp [flattenPrefix, applyCapAt]
    sep_apply hseg_init
    sep_apply hcap_init
    sep_for (fun k =>
      let fp := flattenPrefix F k
      let segsK := fp.1
      let slicesK := fp.2
      let pOff := pathWordOff Ps k
      let remTx := txWords.length - pOff
      ⟨[txPtr, u, S.graph.n, S.graph.m, S.sites.length, maxSegs, posPtr, segsPtr, slicesPtr, pairsPtr, capAtPtr,
        S.sites.length, pOff, segsK.length, k],
        k ≤ u ∧ segsK.length ≤ ((Ps.take k).map fun P => P.verts.length).sum ∧
        pOff ≤ txWords.length ∧ slicesK.length = k,
        350 * remTx + 460 * (u - k) + 35,
        [Assn.list txPtr txWords,
         Assn.list posPtr (sitePosTable S),
         Assn.list segsPtr (flatSegRecs Ps segsK),
         Assn.tank (segsPtr + 6 * segsK.length) (6 * (maxSegs - segsK.length)),
         Assn.list slicesPtr (pairEnds slicesK ++ List.replicate (2 * (u - k)) 0),
         Assn.list pairsPtr (pairEnds (sliceIdxPairs segsK slicesK) ++ List.replicate (2 * (u - k)) 0),
         Assn.list capAtPtr (applyCapAt (List.replicate S.sites.length maxSegs) 0 segsK)]⟩)
    · have hku' : k < inp.u := hhi
      sep_step from (⟨S, u, Ps, F, maxSegs, k⟩ : ExtractStepInput)
      have hsl1_len : (pairEnds (flattenPrefix F (k + 1)).2 ++ List.replicate (2 * (u - (k + 1))) 0).length = 2 * u := by
        rw [List.length_append, length_pairEnds, List.length_replicate]; wr_omega
      have hfp_next : flattenPrefix F (k + 1) =
          ((flattenPrefix F k).1 ++ F.chains ⟨k, hku'⟩,
           (flattenPrefix F k).2 ++ [((flattenPrefix F k).1.length,
             (flattenPrefix F k).1.length + (F.chains ⟨k, hku'⟩).length)]) := by
        simp only [flattenPrefix, hku', ↓reduceDIte]
      have hcnt_get : (pairEnds (flattenPrefix F (k + 1)).2 ++ List.replicate (2 * (u - (k + 1))) 0)[k + k + 1]'(by wr_omega) =
          (flattenPrefix F (k + 1)).1.length := by
        rw [List.getElem_append_left (by rw [length_pairEnds]; wr_omega)]
        have hg : (pairEnds (flattenPrefix F (k + 1)).2)[k + k + 1]'(by rw [length_pairEnds]; wr_omega) =
            ((flattenPrefix F (k + 1)).2[k]'(by wr_omega)).2 :=
          pairEnds_getElem_snd (ps := (flattenPrefix F (k + 1)).2) (k := k) (by wr_omega)
        rw [hg]
        simp only [hfp_next, List.getElem_append_right (by wr_omega : (flattenPrefix F k).2.length ≤ k),
          show k - (flattenPrefix F k).2.length = 0 by wr_omega, List.getElem_cons_zero, List.length_append]
      have hpoff1_le : pathWordOff Ps (k + 1) ≤ txWords.length := by
        rw [pathWordOff_succ (by wr_omega : k < Ps.length)]
        exact pathWordOff_add_le_tx_length (by wr_omega)
      sep_step -- cnt := mem[slicesPtr + k + k + 1]
      have hsucc := pathWordOff_succ (Ps := Ps) (by wr_omega : k < Ps.length)
      have hplen := path_encode_length (Ps[k]'(by wr_omega))
      rw [List.getD_eq_getElem _ _ (by wr_omega : k < Ps.length)]
      unfold extractSegStepCost extractOnePathSegsCost
      push_cast; wr_omega
    · -- Loop exit (`k = u`)
      have hfull : flattenPrefix F u = flattenChains F := flattenPrefix_full F
      have hlen_le : (flattenChains F).1.length ≤ maxSegs := by
        rw [← hfull]
        have h1 : ((Ps.take u).map fun P => P.verts.length).sum ≤ txWords.length := by
          have hsv := sum_verts_le_tx_length Ps u
          rw [List.take_of_length_le (by wr_omega)] at hsv ⊢
          have htxl : txWords.length = 1 + (Ps.flatMap Path.encode).length := by
            simp only [txWords, Transaction.encode, List.length_cons]; wr_omega
          wr_omega
        wr_omega
      sep_apply (show Assn.list segsPtr (flatSegRecs Ps (flattenPrefix F u).1) =
          Assn.list segsPtr (flatSegRecs Ps (flattenChains F).1) by rw [hfull])
      sep_apply (show Assn.tank (segsPtr + 6 * (flattenPrefix F u).1.length)
            (6 * (maxSegs - (flattenPrefix F u).1.length)) =
          Assn.tank (segsPtr + 6 * (flattenChains F).1.length)
            (6 * (maxSegs - (flattenChains F).1.length)) by rw [hfull])
      sep_apply (show Assn.list slicesPtr (pairEnds (flattenPrefix F u).2 ++ List.replicate (2 * (u - u)) 0) =
          Assn.list slicesPtr (pairEnds (flattenChains F).2) by
        simp only [Nat.sub_self, Nat.mul_zero, List.replicate_zero, List.append_nil]; rw [hfull])
      sep_apply (show Assn.list pairsPtr
            (pairEnds (sliceIdxPairs (flattenPrefix F u).1 (flattenPrefix F u).2) ++
              List.replicate (2 * (u - u)) 0) =
          Assn.list pairsPtr (pairEnds (sliceIdxPairs (flattenChains F).1 (flattenChains F).2)) by
        simp only [Nat.sub_self, Nat.mul_zero, List.replicate_zero, List.append_nil]; rw [hfull])
      sep_apply (show Assn.list capAtPtr
            (applyCapAt (List.replicate S.sites.length maxSegs) 0 (flattenPrefix F u).1) =
          Assn.list capAtPtr
            (applyCapAt (List.replicate S.sites.length maxSegs) 0 (flattenChains F).1) by
        rw [hfull])
      sep_run
      exact congrArg (fun x => x.1.length) hfull
    · have htx_pos : 1 ≤ txWords.length := by simp [txWords, Transaction.encode]
      simp only [pathWordOff_zero]; wr_omega
  · unfold extractSegmentsCost; simp only [Nat.sub_zero]; push_cast; wr_omega

/-! ## Section 6: `emitFinalTx` -/

/-- The transaction built from a chosen list of segment indices `chosen` inside `(Ps, segs)`. -/
def chosenTx (Ps : List Path) (segs : List PathSeg) (chosen : List ℕ) : Transaction :=
  ⟨chosen.map fun g =>
    let s := segs.getD g ⟨0, 0, 0, 0, 0, false⟩
    slicePath (Ps.getD s.pathIdx ⟨[], []⟩) s.lo s.hi⟩

/-- Emit `(chosenTx Ps segs chosen).encode` at `outPtr` directly from read-only `txPtr`,
`chosenPtr`, and `segsPtr`, returning `outPtr + (chosenTx Ps segs chosen).encode.length`. -/
wram_def emitFinalTx (copyP : ℕ) (txPtr, q, chosenPtr, segsPtr, outPtr) {
  mem[outPtr] := q
  cur := outPtr + 1
  for i in 0 .. q {
    g := mem[chosenPtr + i]
    base := 6 * g
    vOff := mem[segsPtr + base + 3]
    eOff := mem[segsPtr + base + 4]
    eLen := mem[segsPtr + base + 5]
    mem[cur] := eLen + 1
    cur := cur + 1
    cur := copyP(txPtr, vOff, eLen + 1, cur)
    mem[cur] := eLen
    cur := cur + 1
    cur := copyP(txPtr, eOff, eLen, cur)
    t := 0
  }
  return cur
}

def emitFinalTxSpec (w : ℕ) : Spec (List Path × List PathSeg × List ℕ × ℕ × ℕ) where
  pre := fun (Ps, segs, chosen, outBud, ro) args =>
    ⨆ (txPtr : ℕ) (chosenPtr : ℕ) (segsPtr : ℕ) (outPtr : ℕ),
      let txWords := (Transaction.mk Ps).encode
      let T := chosenTx Ps segs chosen
      ⌜args = [txPtr, chosen.length, chosenPtr, segsPtr, outPtr] ∧
        T.encode.length ≤ outBud ∧
        (∀ g ∈ chosen, g < segs.length ∧
          let s := segs.getD g ⟨0, 0, 0, 0, 0, false⟩
          s.pathIdx < Ps.length ∧
          let P := Ps.getD s.pathIdx ⟨[], []⟩
          P.verts.length = P.edges.length + 1 ∧ s.lo < s.hi ∧ s.hi < P.verts.length) ∧
        txPtr + txWords.length < 2 ^ w ∧
        chosenPtr + chosen.length < 2 ^ w ∧
        segsPtr + 6 * segs.length < 2 ^ w ∧
        outPtr + outBud + ro < 2 ^ w⌝ *
      Assn.list txPtr txWords *
      Assn.list chosenPtr chosen *
      Assn.list segsPtr (flatSegRecs Ps segs) *
      Assn.tank outPtr (outBud + ro)
  post := fun (Ps, segs, chosen, outBud, ro) args ret =>
    ⨆ (txPtr : ℕ) (chosenPtr : ℕ) (segsPtr : ℕ) (outPtr : ℕ),
      let txWords := (Transaction.mk Ps).encode
      let T := chosenTx Ps segs chosen
      ⌜args = [txPtr, chosen.length, chosenPtr, segsPtr, outPtr] ∧
        ret = outPtr + T.encode.length⌝ *
      Assn.list txPtr txWords *
      Assn.list chosenPtr chosen *
      Assn.list segsPtr (flatSegRecs Ps segs) *
      Assn.list outPtr T.encode *
      Assn.tank (outPtr + T.encode.length) (outBud - T.encode.length + ro)

def emitFinalTxCost (q encLen : ℕ) : ℕ := 100 * encLen + 160 * q + 60

theorem emitFinalTx_meets {w : ℕ} {p : Program} {f copyP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (emitFinalTx copyP))
    (hcopy : Meets w p copyP ((copySliceWordsSpec w).withCost fun x _ => copySliceWordsCost x.2.2.1)) :
    Meets w p f ((emitFinalTxSpec w).withCost fun x _ =>
      emitFinalTxCost x.2.2.1.length (chosenTx x.1 x.2.1 x.2.2.1).encode.length) := by
  sep_enter ⟨Ps, segs, chosen, outBud, ro⟩ with hbud hvalid htxfit hchfit hsegfit houtfit
  wr_set txWords := (Transaction.mk Ps).encode
  wr_set T := chosenTx Ps segs chosen
  wr_set q := chosen.length
  have hT_len : T.encode.length = 1 + (T.paths.flatMap Path.encode).length := by
    simp [T, Transaction.encode]; wr_omega
  have hT_paths_len : T.paths.length = q := by simp [T, chosenTx, q]
  have hbud1 : outBud + ro = 1 + (outBud - 1 + ro) := by wr_omega
  sep_apply (congrArg (Assn.tank outPtr) hbud1)
  sep_apply Assn.tank_take outPtr 1 (outBud - 1 + ro)
  sep_apply (show Assn.list outPtr (List.replicate 1 0) = (outPtr ↦ 0) by simp)
  sep_step -- mem[outPtr] := q
  sep_step -- cur := outPtr + 1
  have hinit_enc : Assn.tank (outPtr + 1) (outBud - 1 + ro) =
      Assn.list (outPtr + 1) ((T.paths.take 0).flatMap Path.encode) *
      Assn.tank (outPtr + 1 + ((T.paths.take 0).flatMap Path.encode).length)
        (outBud - 1 - ((T.paths.take 0).flatMap Path.encode).length + ro) := by
    simp
  sep_apply hinit_enc
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let preEnc := (T.paths.take i).flatMap Path.encode
    let remEnc := (T.paths.drop i).flatMap Path.encode
    ⟨[txPtr, q, chosenPtr, segsPtr, outPtr, outPtr + 1 + preEnc.length,
      i, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2, 0],
      i ≤ q,
      100 * remEnc.length + 150 * (q - i) + 30,
      [Assn.list txPtr txWords,
       Assn.list chosenPtr chosen,
       Assn.list segsPtr (flatSegRecs Ps segs),
       outPtr ↦ q,
       Assn.list (outPtr + 1) preEnc,
       Assn.tank (outPtr + 1 + preEnc.length) (outBud - 1 - preEnc.length + ro)]⟩)
    with ⟨g_old, base_old, vOff_old, eOff_old, eLen_old⟩
  · wr_set preEnc := (T.paths.take i).flatMap Path.encode
    wr_set remEnc := (T.paths.drop i).flatMap Path.encode
    wr_set g := chosen[i]'hhi
    have hvg := hvalid g (List.getElem_mem hhi)
    have hg_lt : g < segs.length := hvg.1
    wr_set s := segs[g]'hg_lt
    have hs_eq : segs.getD g ⟨0, 0, 0, 0, 0, false⟩ = s := List.getD_eq_getElem _ _ hg_lt
    have hsp_lt : s.pathIdx < Ps.length := by have h := hvg.2.1; rwa [hs_eq] at h
    wr_set P := Ps[s.pathIdx]'hsp_lt
    have hP_eq : Ps.getD s.pathIdx ⟨[], []⟩ = P := List.getD_eq_getElem _ _ hsp_lt
    have hPe : P.verts.length = P.edges.length + 1 := by have h := hvg.2.2.1; rwa [hs_eq, hP_eq] at h
    have hlo_hi : s.lo < s.hi := by have h := hvg.2.2.2.1; rwa [hs_eq] at h
    have hhi_lt : s.hi < P.verts.length := by have h := hvg.2.2.2.2; rwa [hs_eq, hP_eq] at h
    wr_set Q := slicePath P s.lo s.hi
    have hQi : T.paths[i]'(by wr_omega) = Q := by
      simp only [T, chosenTx, List.getElem_map]
      change slicePath (Ps.getD (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).pathIdx ⟨[], []⟩)
        (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).lo (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).hi = Q
      rw [hs_eq, hP_eq]
    have hQ_len : (Path.encode Q).length = 2 * (s.hi - s.lo) + 3 := by
      rw [path_encode_length, slicePath_verts_length (le_of_lt hlo_hi) hhi_lt,
        slicePath_edges_length (le_of_lt hlo_hi) (by wr_omega)]; wr_omega
    have hsplit_all : (T.paths.flatMap Path.encode).length = preEnc.length + remEnc.length := by
      rw [← List.length_append, ← List.flatMap_append, List.take_append_drop]
    have hrem_step : remEnc = Path.encode Q ++ (T.paths.drop (i + 1)).flatMap Path.encode := by
      simp only [remEnc, List.drop_eq_getElem_cons (show i < T.paths.length by wr_omega),
        List.flatMap_cons, hQi]
    have hpre_step : (T.paths.take (i + 1)).flatMap Path.encode = preEnc ++ Path.encode Q := by
      rw [List.take_succ_eq_append_getElem (show i < T.paths.length by wr_omega),
        List.flatMap_append, List.flatMap_singleton, hQi]
    have hrem_len : remEnc.length = (Path.encode Q).length + ((T.paths.drop (i + 1)).flatMap Path.encode).length := by
      rw [hrem_step, List.length_append]
    have hflat_len : (flatSegRecs Ps segs).length = 6 * segs.length := flatSegRecs_length Ps segs
    have hvOff_get : (flatSegRecs Ps segs)[6 * g + 3]'(by wr_omega) = pathWordOff Ps s.pathIdx + 1 + s.lo := by
      have h := flatSegRecs_getElem (Ps := Ps) (segs := segs) (g := g) (r := 3) hg_lt (by wr_omega)
      simpa [segRecWords, s] using h
    have heOff_get : (flatSegRecs Ps segs)[6 * g + 4]'(by wr_omega) = pathWordOff Ps s.pathIdx + 2 + P.verts.length + s.lo := by
      have h := flatSegRecs_getElem (Ps := Ps) (segs := segs) (g := g) (r := 4) hg_lt (by wr_omega)
      simp only [segRecWords, List.getElem_cons_succ, List.getElem_cons_zero] at h
      change (flatSegRecs Ps segs)[6 * g + 4]'(by wr_omega) =
        pathWordOff Ps s.pathIdx + 2 + (Ps.getD s.pathIdx ⟨[], []⟩).verts.length + s.lo at h
      rwa [hP_eq] at h
    have heLen_get : (flatSegRecs Ps segs)[6 * g + 5]'(by wr_omega) = s.hi - s.lo := by
      have h := flatSegRecs_getElem (Ps := Ps) (segs := segs) (g := g) (r := 5) hg_lt (by wr_omega)
      simpa [segRecWords, s] using h
    have hbound_p : pathWordOff Ps s.pathIdx + (Path.encode P).length ≤ txWords.length :=
      pathWordOff_add_le_tx_length hsp_lt
    have hplen_p : (Path.encode P).length = 2 + P.verts.length + P.edges.length := path_encode_length P
    have hroom : (Path.encode Q).length ≤ outBud - 1 - preEnc.length := by wr_omega
    have hv_slice := tx_encode_drop_take_verts hsp_lt (le_of_lt hlo_hi) hhi_lt
    have he_slice : ((txWords.drop (pathWordOff Ps s.pathIdx + 2 + P.verts.length + s.lo)).take (s.hi - s.lo)) =
        Q.edges := tx_encode_drop_take_edges hsp_lt (le_of_lt hlo_hi) (by change s.hi ≤ P.edges.length; wr_omega)
    sep_step -- g := mem[chosenPtr + i]
    sep_step -- base := 6 * g
    sep_step -- vOff := mem[segsPtr + base + 3]
    sep_step -- eOff := mem[segsPtr + base + 4]
    sep_step -- eLen := mem[segsPtr + base + 5]
    have hvOff_eq : vOff = pathWordOff Ps s.pathIdx + 1 + s.lo := by
      simp only [hvOff, hbase]; exact hvOff_get
    have heOff_eq : eOff = pathWordOff Ps s.pathIdx + 2 + P.verts.length + s.lo := by
      simp only [heOff, hbase]; exact heOff_get
    have heLen_eq : eLen = s.hi - s.lo := by
      simp only [heLen, hbase]; exact heLen_get
    subst hvOff_eq; subst heOff_eq; subst heLen_eq
    have htank1 : outBud - 1 - preEnc.length + ro =
        1 + ((s.hi - s.lo + 1) + (1 + ((s.hi - s.lo) +
          (outBud - 1 - preEnc.length - (Path.encode Q).length + ro)))) := by wr_omega
    sep_apply (congrArg (Assn.tank (outPtr + 1 + preEnc.length)) htank1)
    sep_apply Assn.tank_take (outPtr + 1 + preEnc.length) 1 _
    sep_apply (show Assn.list (outPtr + 1 + preEnc.length) (List.replicate 1 0) =
        (outPtr + 1 + preEnc.length ↦ 0) by simp)
    sep_step -- mem[cur] := eLen + 1
    sep_step -- cur := cur + 1
    sep_step from (txWords, pathWordOff Ps s.pathIdx + 1 + s.lo, s.hi - s.lo + 1,
      1 + ((s.hi - s.lo) + (outBud - 1 - preEnc.length - (Path.encode Q).length + ro)))
    sep_apply Assn.tank_take (outPtr + 1 + preEnc.length + 1 + (s.hi - s.lo + 1)) 1 _
    sep_apply (show Assn.list (outPtr + 1 + preEnc.length + 1 + (s.hi - s.lo + 1)) (List.replicate 1 0) =
        (outPtr + 1 + preEnc.length + 1 + (s.hi - s.lo + 1) ↦ 0) by simp)
    sep_step -- mem[cur] := eLen
    sep_step -- cur := cur + 1
    sep_step from (txWords, pathWordOff Ps s.pathIdx + 2 + P.verts.length + s.lo, s.hi - s.lo,
      outBud - 1 - preEnc.length - (Path.encode Q).length + ro)
    -- Merge the written `Path.encode Q` onto `preEnc`!
    have hQ_enc : Assn.list (outPtr + 1) preEnc *
        (outPtr + 1 + preEnc.length ↦ s.hi - s.lo + 1) *
        Assn.list (outPtr + 1 + preEnc.length + 1)
          ((txWords.drop (pathWordOff Ps s.pathIdx + 1 + s.lo)).take (s.hi - s.lo + 1)) *
        (outPtr + 1 + preEnc.length + 1 + (s.hi - s.lo + 1) ↦ s.hi - s.lo) *
        Assn.list (outPtr + 1 + preEnc.length + 1 + (s.hi - s.lo + 1) + 1)
          ((txWords.drop (pathWordOff Ps s.pathIdx + 2 + P.verts.length + s.lo)).take (s.hi - s.lo)) =
        Assn.list (outPtr + 1) ((T.paths.take (i + 1)).flatMap Path.encode) := by
      have hv_slice' : ((txWords.drop (pathWordOff Ps s.pathIdx + 1 + s.lo)).take (s.hi - s.lo + 1)) = Q.verts := hv_slice
      rw [hv_slice', he_slice, hpre_step, Assn.list_append]
      have hQ_vl : Q.verts.length = s.hi - s.lo + 1 := slicePath_verts_length (le_of_lt hlo_hi) hhi_lt
      have hQ_el : Q.edges.length = s.hi - s.lo := slicePath_edges_length (le_of_lt hlo_hi) (by wr_omega)
      have hQ_words : Path.encode Q =
          (s.hi - s.lo + 1) :: Q.verts ++ (s.hi - s.lo) :: Q.edges := by
        simp only [Path.encode, encList, hQ_vl, hQ_el]
      rw [hQ_words, Assn.list_append, Assn.list_cons, Assn.list_cons,
        show ((s.hi - s.lo + 1) :: Q.verts).length = 1 + (s.hi - s.lo + 1) by simp [hQ_vl]; wr_omega]
      simp only [show outPtr + 1 + preEnc.length + (1 + (s.hi - s.lo + 1)) =
        outPtr + 1 + preEnc.length + 1 + (s.hi - s.lo + 1) by wr_omega]
      ac_rfl
    have hptr_eq : outPtr + 1 + preEnc.length + 1 + (s.hi - s.lo + 1) + 1 + (s.hi - s.lo) =
        outPtr + 1 + ((T.paths.take (i + 1)).flatMap Path.encode).length := by
      rw [hpre_step, List.length_append, hQ_len]; wr_omega
    have hrem_eq : outBud - 1 - preEnc.length - (Path.encode Q).length + ro =
        outBud - 1 - ((T.paths.take (i + 1)).flatMap Path.encode).length + ro := by
      rw [hpre_step, List.length_append]; wr_omega
    sep_apply hQ_enc
    sep_apply (show Assn.tank (outPtr + 1 + preEnc.length + 1 + (s.hi - s.lo + 1) + 1 + (s.hi - s.lo))
          (outBud - 1 - preEnc.length - (Path.encode Q).length + ro) =
        Assn.tank (outPtr + 1 + ((T.paths.take (i + 1)).flatMap Path.encode).length)
          (outBud - 1 - ((T.paths.take (i + 1)).flatMap Path.encode).length + ro) by
      rw [hptr_eq, hrem_eq])
    sep_step -- t := 0
    unfold copySliceWordsCost; push_cast; wr_omega
  · -- Loop exit (`i = q`)
    have hfull_take : T.paths.take q = T.paths := List.take_of_length_le (by wr_omega)
    have hmerge_T : (outPtr ↦ q) * Assn.list (outPtr + 1) ((T.paths.take q).flatMap Path.encode) =
        Assn.list outPtr T.encode := by
      rw [hfull_take]; simp [T, Transaction.encode, Assn.list_cons, hT_paths_len]
    have hptr_end : outPtr + 1 + ((T.paths.take q).flatMap Path.encode).length = outPtr + T.encode.length := by
      rw [hfull_take, hT_len]; wr_omega
    have hrem_end : outBud - 1 - ((T.paths.take q).flatMap Path.encode).length + ro =
        outBud - T.encode.length + ro := by
      rw [hfull_take, hT_len]; wr_omega
    sep_apply hmerge_T
    sep_apply (show Assn.tank (outPtr + 1 + ((T.paths.take q).flatMap Path.encode).length)
          (outBud - 1 - ((T.paths.take q).flatMap Path.encode).length + ro) =
        Assn.tank (outPtr + T.encode.length) (outBud - T.encode.length + ro) by
      rw [hptr_end, hrem_end])
    sep_run
  · unfold emitFinalTxCost; simp only [List.drop_zero, Nat.sub_zero, hT_len]; push_cast; wr_omega

end MinorDecomp

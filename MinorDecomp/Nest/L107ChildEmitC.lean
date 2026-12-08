module

public import MinorDecomp.Nest.L107ChildEmitB
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Child Cylinder Emitters — Part C (`L107ChildEmitC`)

Self-contained, kind-generic Word-RAM emitters used by `l107ChildCylWords`:
1. `l107EmitRaySlices`: emits `nG` mapped sub-slices of host gap radial paths into `encParts`.
2. `l107EmitFixedChunks`: emits `cnt` fixed-width chunks (child inner-graph edge masks) into
   `encParts`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

private lemma list_set_pref_at_ec {α : Type*} {A D : List α} {k : ℕ} {v : α}
    (hA : A.length = k) (hk : k < D.length) :
    (A ++ D.drop k).set k v = (A ++ [v]) ++ D.drop (k + 1) := by
  have hdrop : D.drop k = D[k]'hk :: D.drop (k + 1) := List.drop_eq_getElem_cons hk
  rw [hdrop, List.set_append, ite_eq_right (by wr_omega), hA, Nat.sub_self, List.set_cons_zero,
    List.append_assoc, List.singleton_append]

/-! ## 1. `l107EmitRaySlices` (child radial path verts & edges) -/

@[expose] public section

/-- Emit `nG` sub-slices `[join[k] .. end[k] + addOne - 1]` of `cylParts[p0 + gap[k]]` mapped
through `tblP`, appending to `outP + cur` and writing end offsets to `hdrP + k`. -/
wram_def l107EmitRaySlices (liftP : ℕ)
    (cylP, p0, gapP, joinP, endP, addOne, nG, tblP, outP, hdrP, cur0) {
  cur := cur0
  for k in 0 .. nG {
    g := mem[gapP + k]
    s := mem[cylP + 1 + p0 + g]
    lo := mem[joinP + k]
    hi := mem[endP + k]
    len := hi - lo + addOne
    tmp := liftP(cylP + s + lo, len, tblP, outP + cur)
    cur := cur + len
    mem[hdrP + k] := cur
  }
  return cur
}

def l107EmitRaySlicesCost (flatLen nG : ℕ) : ℕ := 55 * flatLen + 140 * nG + 40

structure L107EmitRaySlicesInput where
  cylPartsL : List (List ℕ)
  p0 : ℕ
  gapL : List ℕ
  joinL : List ℕ
  endL : List ℕ
  addOne : ℕ
  tbl : List ℕ
  cur0 : ℕ
  cap : ℕ

/-- Expected list of `nG` mapped radial path path-slice parts emitted by `l107EmitRaySlices`. -/
def l107RaySlicesParts (cylPartsL : List (List ℕ)) (p0 : ℕ) (gapL joinL endL : List ℕ)
    (addOne : ℕ) (tbl : List ℕ) : List (List ℕ) :=
  List.ofFn fun k : Fin gapL.length =>
    let ray := cylPartsL.getD (p0 + gapL.getD k.1 0) []
    let lo := joinL.getD k.1 0
    let len := endL.getD k.1 0 - lo + addOne
    ((ray.drop lo).take len).map fun x => tbl.getD x 0

def l107EmitRaySlicesSpec (w : ℕ) : Spec L107EmitRaySlicesInput where
  pre := fun s args =>
    let cylW := encParts s.cylPartsL
    let ps := l107RaySlicesParts s.cylPartsL s.p0 s.gapL s.joinL s.endL s.addOne s.tbl
    let nG := s.gapL.length
    ⨆ (cylP : ℕ) (gapP : ℕ) (joinP : ℕ) (endP : ℕ) (tblP : ℕ) (outP : ℕ) (hdrP : ℕ),
      ⌜args = [cylP, s.p0, gapP, joinP, endP, s.addOne, nG, tblP, outP, hdrP, s.cur0] ∧
        1 < 2 ^ w ∧ s.joinL.length = nG ∧ s.endL.length = nG ∧
        ps.flatten.length ≤ s.cap ∧
        (∀ k < nG,
          let g := s.gapL.getD k 0
          let ray := s.cylPartsL.getD (s.p0 + g) []
          let lo := s.joinL.getD k 0
          let hi := s.endL.getD k 0
          s.p0 + g < s.cylPartsL.length ∧ lo ≤ hi ∧
          lo + (hi - lo + s.addOne) ≤ ray.length ∧
          ∀ x ∈ (ray.drop lo).take (hi - lo + s.addOne), x < s.tbl.length) ∧
        cylP + cylW.length < 2 ^ w ∧ gapP + nG < 2 ^ w ∧ joinP + nG < 2 ^ w ∧
        endP + nG < 2 ^ w ∧ tblP + s.tbl.length < 2 ^ w ∧
        outP + s.cur0 + s.cap < 2 ^ w ∧ hdrP + nG < 2 ^ w⌝ *
      Assn.list cylP cylW * Assn.list gapP s.gapL * Assn.list joinP s.joinL *
      Assn.list endP s.endL * Assn.list tblP s.tbl *
      Assn.free (outP + s.cur0) s.cap * Assn.free hdrP nG
  post := fun s args ret =>
    let cylW := encParts s.cylPartsL
    let ps := l107RaySlicesParts s.cylPartsL s.p0 s.gapL s.joinL s.endL s.addOne s.tbl
    let nG := s.gapL.length
    ⨆ (cylP : ℕ) (gapP : ℕ) (joinP : ℕ) (endP : ℕ) (tblP : ℕ) (outP : ℕ) (hdrP : ℕ),
      ⌜args = [cylP, s.p0, gapP, joinP, endP, s.addOne, nG, tblP, outP, hdrP, s.cur0] ∧
        ret = s.cur0 + ps.flatten.length⌝ *
      Assn.list cylP cylW * Assn.list gapP s.gapL * Assn.list joinP s.joinL *
      Assn.list endP s.endL * Assn.list tblP s.tbl *
      Assn.list (outP + s.cur0) ps.flatten *
      Assn.free (outP + s.cur0 + ps.flatten.length) (s.cap - ps.flatten.length) *
      Assn.list hdrP (partEnds s.cur0 ps)

end

public theorem l107EmitRaySlices_meets {w : ℕ} {p : Program} {f liftP : ℕ}
    (hp : p.procs[f]? = some (l107EmitRaySlices liftP))
    (hlift : Meets w p liftP ((l107LiftCycleSpec w).withCost fun x _ => l107LiftCycleCost x.1.length)) :
    Meets w p f ((l107EmitRaySlicesSpec w).withCost fun s _ =>
      l107EmitRaySlicesCost
        (l107RaySlicesParts s.cylPartsL s.p0 s.gapL s.joinL s.endL s.addOne s.tbl).flatten.length
        s.gapL.length) := by
  sep_enter s with hw1 hjL heL hcap hdom hcylP hgapP hjoinP hendP htblP houtP hhdrP
  rcases s with ⟨cylPartsL, p0, gapL, joinL, endL, addOne, tbl, cur0, cap⟩
  dsimp only [l107EmitRaySlicesCost, l107LiftCycleCost] at *
  let cylW := encParts cylPartsL
  let nG := gapL.length
  let ps := l107RaySlicesParts cylPartsL p0 gapL joinL endL addOne tbl
  have hpsL : ps.length = nG := List.length_ofFn
  let pref := fun k => (ps.take k).flatten
  have hpref_le : ∀ k ≤ nG, (pref k).length ≤ ps.flatten.length := by
    intro k hk
    have hsp : ps = ps.take k ++ ps.drop k := (List.take_append_drop k ps).symm
    conv_rhs => rw [hsp, List.flatten_append]
    simp only [List.length_append]; dsimp only [pref]; wr_omega
  let D := List.replicate nG 0
  have hDlen : D.length = nG := List.length_replicate
  have hcap' : ps.flatten.length ≤ cap := hcap
  have hpref0 : (pref 0).length = 0 := by simp [pref]
  have hps_eq : (l107RaySlicesParts cylPartsL p0 gapL joinL endL addOne tbl).flatten.length =
      ps.flatten.length := rfl
  rw [hps_eq]
  have hinitO : Assn.free (outP + cur0) cap =
      Assn.list (outP + cur0) (pref 0) * Assn.free (outP + cur0 + (pref 0).length) (cap - (pref 0).length) := by
    have h0 : pref 0 = [] := by simp [pref]
    rw [h0, List.length_nil, Nat.add_zero, Nat.sub_zero, Assn.list_nil, one_mul]
  have hinitH : Assn.free hdrP nG = Assn.list hdrP (partEnds cur0 (ps.take 0) ++ D.drop 0) := by
    simp [Assn.free, partEnds_nil, D]
  sep_apply hinitO; sep_apply hinitH
  sep_step
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[cylP, p0, gapP, joinP, endP, addOne, nG, tblP, outP, hdrP, cur0,
      cur0 + (pref k).length, k, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
     k ≤ nG,
     55 * (ps.flatten.length - (pref k).length) + 125 * (nG - k) + 12,
     [Assn.list cylP cylW, Assn.list gapP gapL, Assn.list joinP joinL, Assn.list endP endL,
      Assn.list tblP tbl, Assn.list (outP + cur0) (pref k),
      Assn.free (outP + cur0 + (pref k).length) (cap - (pref k).length),
      Assn.list hdrP (partEnds cur0 (ps.take k) ++ D.drop k)]⟩) with st
  · have hk : k < nG := by wr_omega
    obtain ⟨hpg_lt, hlo_le, hslice_le, hslice_dom⟩ := hdom k hk
    let g0 := gapL.getD k 0
    let ray := cylPartsL.getD (p0 + g0) []
    let lo0 := joinL.getD k 0
    let hi0 := endL.getD k 0
    let len0 := hi0 - lo0 + addOne
    let slice := (ray.drop lo0).take len0
    have hslice_le' : lo0 + len0 ≤ ray.length := hslice_le
    have hpg_lt' : p0 + g0 < cylPartsL.length := hpg_lt
    have hsliceL : slice.length = len0 := by
      simp [slice, List.length_take, List.length_drop]; wr_omega
    have hg_eq : gapL[k]'hk = g0 := (List.getD_eq_getElem _ _ hk).symm
    have hlo_eq : joinL[k]'(hjL.symm ▸ hk) = lo0 := (List.getD_eq_getElem _ _ (hjL.symm ▸ hk)).symm
    have hhi_eq : endL[k]'(heL.symm ▸ hk) = hi0 := (List.getD_eq_getElem _ _ (heL.symm ▸ hk)).symm
    have hs_idx : p0 + g0 + 1 < cylW.length := by
      have := parts_length_le_encParts cylPartsL; dsimp only [cylW]; wr_omega
    have hs_val : cylW[p0 + g0 + 1]'hs_idx = partStart cylPartsL (p0 + g0) := by
      rw [← List.getD_eq_getElem cylW 0 hs_idx]
      exact encParts_getD_start cylPartsL (Nat.le_of_lt hpg_lt')
    have hpsk : ps[k]'(hpsL.symm ▸ hk) = slice.map fun x => tbl.getD x 0 := by
      simp only [ps, l107RaySlicesParts, List.getElem_ofFn]; rfl
    have htake_succ : ps.take (k + 1) = ps.take k ++ [slice.map fun x => tbl.getD x 0] := by
      rw [List.take_succ_eq_append_getElem (hpsL.symm ▸ hk), hpsk]
    have hpref_succ : pref (k + 1) = pref k ++ slice.map fun x => tbl.getD x 0 := by
      simp [pref, htake_succ, List.flatten_append]
    have hpref_add : (pref (k + 1)).length = (pref k).length + len0 := by
      rw [hpref_succ, List.length_append, List.length_map, hsliceL]
    have hpref_le1 : (pref (k + 1)).length ≤ ps.flatten.length := hpref_le (k + 1) (by wr_omega)
    have hfocus1 := assn_list_encParts_focus cylP cylPartsL hpg_lt'
    have hfocus2 := assn_list_split_sub (cylP + partStart cylPartsL (p0 + g0)) ray lo0 len0 hslice_le'
    have hfree_sp : Assn.free (outP + cur0 + (pref k).length) (cap - (pref k).length) =
        Assn.free (outP + (cur0 + (pref k).length)) len0 *
        Assn.free (outP + cur0 + (pref (k + 1)).length) (cap - (pref (k + 1)).length) := by
      have h1 : outP + cur0 + (pref k).length = outP + (cur0 + (pref k).length) := by wr_omega
      have h2 : outP + (cur0 + (pref k).length) + len0 = outP + cur0 + (pref (k + 1)).length := by wr_omega
      rw [h1, ← h2, ← l107_free_split (outP + (cur0 + (pref k).length)) len0 (cap - (pref (k + 1)).length)]
      congr 1; wr_omega
    have hhdrL : (partEnds cur0 (ps.take k) ++ D.drop k).length = nG := by
      rw [List.length_append, partEnds_length, List.length_take, hpsL, List.length_drop, hDlen]; wr_omega
    have hsetH : (partEnds cur0 (ps.take k) ++ D.drop k).set k (cur0 + (pref (k + 1)).length) =
        partEnds cur0 (ps.take (k + 1)) ++ D.drop (k + 1) := by
      rw [list_set_pref_at_ec (by rw [partEnds_length, List.length_take, hpsL]; wr_omega)
          (by rw [hDlen]; exact hk),
        htake_succ, partEnds_snoc]
      congr 2; congr 1
      have hfl : ((ps.take k).map List.length).sum = (pref k).length := by
        dsimp only [pref]; rw [List.length_flatten]
      rw [hpref_add, List.length_map, hsliceL, hfl]; wr_omega
    sep_step; rw [hg_eq]
    sep_step; (try subst s); rw [hs_val]
    sep_step; rw [hlo_eq]
    sep_step; rw [hhi_eq]
    sep_step
    sep_apply hfocus1
    sep_apply hfocus2
    sep_apply hfree_sp
    have hsrc_b : cylP + partStart cylPartsL (p0 + g0) + lo0 + slice.length < 2 ^ w := by
      have h1 := partStart_add_le cylPartsL hpg_lt'
      change partStart cylPartsL (p0 + g0) + ray.length ≤ (encParts cylPartsL).length at h1
      wr_omega
    sep_step from (slice, tbl)
    sep_apply hfocus2.symm
    sep_apply hfocus1.symm
    have hmerge : Assn.list (outP + cur0) (pref k) *
        Assn.list (outP + (cur0 + (pref k).length)) (slice.map fun x => tbl.getD x 0) =
        Assn.list (outP + cur0) (pref (k + 1)) := by
      rw [hpref_succ, Assn.list_append, show outP + cur0 + (pref k).length =
        outP + (cur0 + (pref k).length) by wr_omega]
    sep_apply hmerge
    sep_step
    sep_step
    · subst cur; (try subst len)
      rw [show cur0 + (pref k).length + (hi0 - lo0 + addOne) = cur0 + (pref (k + 1)).length by wr_omega]
      exact hsetH
  · have htake_all : ps.take nG = ps := List.take_of_length_le (le_of_eq hpsL)
    have hpref_all : pref nG = ps.flatten := by simp [pref, htake_all]
    have hD0 : D.drop nG = [] := by simp [D]
    rw [hpref_all, htake_all, hD0, List.append_nil, ← hps_eq]
    sep_step

/-! ## 2. `l107EmitFixedChunks` (inner masks) -/

@[expose] public section

/-- Emit `cnt` contiguous chunks of length `chunkLen` from `srcP` into `outP + cur`, writing end
offsets to `hdrP + i`. Returns the updated `cur`. -/
wram_def l107EmitFixedChunks (copyP : ℕ) (srcP, cnt, chunkLen, outP, hdrP, cur0) {
  cur := cur0
  for i in 0 .. cnt {
    tmp := copyP(srcP + i * chunkLen, outP + cur, chunkLen)
    cur := cur + chunkLen
    mem[hdrP + i] := cur
  }
  return cur
}

def l107EmitFixedChunksCost (cnt chunkLen : ℕ) : ℕ := 25 * (cnt * chunkLen) + 60 * cnt + 30

structure L107EmitFixedChunksInput where
  chunks : List (List ℕ)
  chunkLen : ℕ
  cur0 : ℕ
  cap : ℕ

def l107EmitFixedChunksSpec (w : ℕ) : Spec L107EmitFixedChunksInput where
  pre := fun s args =>
    let cnt := s.chunks.length
    ⨆ (srcP : ℕ) (outP : ℕ) (hdrP : ℕ),
      ⌜args = [srcP, cnt, s.chunkLen, outP, hdrP, s.cur0] ∧ 1 < 2 ^ w ∧
        (∀ c ∈ s.chunks, c.length = s.chunkLen) ∧
        cnt * s.chunkLen ≤ s.cap ∧
        srcP + cnt * s.chunkLen < 2 ^ w ∧
        outP + s.cur0 + s.cap < 2 ^ w ∧ hdrP + cnt < 2 ^ w⌝ *
      Assn.list srcP s.chunks.flatten *
      Assn.free (outP + s.cur0) s.cap * Assn.free hdrP cnt
  post := fun s args ret =>
    let cnt := s.chunks.length
    ⨆ (srcP : ℕ) (outP : ℕ) (hdrP : ℕ),
      ⌜args = [srcP, cnt, s.chunkLen, outP, hdrP, s.cur0] ∧
        ret = s.cur0 + s.chunks.flatten.length⌝ *
      Assn.list srcP s.chunks.flatten *
      Assn.list (outP + s.cur0) s.chunks.flatten *
      Assn.free (outP + s.cur0 + s.chunks.flatten.length) (s.cap - s.chunks.flatten.length) *
      Assn.list hdrP (partEnds s.cur0 s.chunks)

end

private lemma chunks_flatten_len (cs : List (List ℕ)) (L : ℕ) (h : ∀ c ∈ cs, c.length = L) :
    cs.flatten.length = cs.length * L := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      h c List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    ring

public theorem l107EmitFixedChunks_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (l107EmitFixedChunks copyP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((l107EmitFixedChunksSpec w).withCost fun s _ =>
      l107EmitFixedChunksCost s.chunks.length s.chunkLen) := by
  sep_enter s with hw1 hlen hcap hsrcP houtP hhdrP
  rcases s with ⟨chunks, chunkLen, cur0, cap⟩
  dsimp only [l107EmitFixedChunksCost] at *
  let cnt := chunks.length
  have hflatL : chunks.flatten.length = cnt * chunkLen := chunks_flatten_len chunks chunkLen hlen
  have htakeL : ∀ i ≤ cnt, (chunks.take i).flatten.length = i * chunkLen := fun i hi => by
    rw [chunks_flatten_len _ chunkLen (fun c hc => hlen c (List.mem_of_mem_take hc)),
      List.length_take, Nat.min_eq_left hi]
  let D := List.replicate cnt 0
  have hDlen : D.length = cnt := List.length_replicate
  have hinitO : Assn.free (outP + cur0) cap =
      Assn.list (outP + cur0) (chunks.take 0).flatten *
      Assn.free (outP + cur0 + 0 * chunkLen) (cap - 0 * chunkLen) := by
    rw [List.take_zero, List.flatten_nil, Assn.list_nil, one_mul, Nat.zero_mul,
      Nat.add_zero, Nat.sub_zero]
  have hinitH : Assn.free hdrP cnt = Assn.list hdrP (partEnds cur0 (chunks.take 0) ++ D.drop 0) := by
    simp [Assn.free, partEnds_nil, D]
  sep_apply hinitO; sep_apply hinitH
  sep_step
  sep_for (fun i (tmp : ℕ) =>
    ⟨[srcP, chunks.length, chunkLen, outP, hdrP, cur0, cur0 + i * chunkLen, i, tmp],
     i ≤ chunks.length,
     25 * ((chunks.length - i) * chunkLen) + 45 * (chunks.length - i) + 12,
     [Assn.list srcP chunks.flatten,
      Assn.list (outP + cur0) (chunks.take i).flatten,
      Assn.free (outP + cur0 + i * chunkLen) (cap - i * chunkLen),
      Assn.list hdrP (partEnds cur0 (chunks.take i) ++ D.drop i)]⟩) with tmp
  · have hi : i < chunks.length := by wr_omega
    have hi_le : i * chunkLen ≤ cap := (Nat.mul_le_mul_right chunkLen (Nat.le_of_lt hi)).trans hcap
    have hi1_le : i * chunkLen + chunkLen ≤ cap := by
      have := (Nat.mul_le_mul_right chunkLen (Nat.succ_le_of_lt hi)).trans hcap
      rw [Nat.succ_mul] at this; exact this
    have hsrc_i : srcP + i * chunkLen < 2 ^ w := by
      have := Nat.mul_le_mul_right chunkLen (Nat.le_of_lt hi); wr_omega
    let ci := chunks[i]'hi
    have hciL : ci.length = chunkLen := hlen ci (List.getElem_mem hi)
    have hsrc_sp : Assn.list srcP chunks.flatten =
        Assn.list srcP (chunks.take i).flatten *
        Assn.list (srcP + i * chunkLen) ci *
        Assn.list (srcP + i * chunkLen + chunkLen) (chunks.drop (i + 1)).flatten := by
      have hsp : chunks = chunks.take i ++ [ci] ++ chunks.drop (i + 1) := by
        dsimp only [ci]
        rw [← List.take_succ_eq_append_getElem hi, List.take_append_drop]
      conv_lhs => rw [hsp, List.flatten_append, List.flatten_append, List.flatten_singleton]
      rw [Assn.list_append, Assn.list_append, List.length_append, htakeL i (by wr_omega), hciL,
        ← Nat.add_assoc]
    have hfree_sp : Assn.free (outP + cur0 + i * chunkLen) (cap - i * chunkLen) =
        Assn.list (outP + (cur0 + i * chunkLen)) (List.replicate chunkLen 0) *
        Assn.free (outP + cur0 + (i + 1) * chunkLen) (cap - (i + 1) * chunkLen) := by
      have h1 : outP + cur0 + i * chunkLen = outP + (cur0 + i * chunkLen) := by wr_omega
      have h2 : outP + (cur0 + i * chunkLen) + chunkLen = outP + cur0 + (i + 1) * chunkLen := by
        rw [Nat.succ_mul]; wr_omega
      have h3 : (i + 1) * chunkLen ≤ cap :=
        (Nat.mul_le_mul_right chunkLen (Nat.succ_le_of_lt hi)).trans hcap
      change _ = Assn.free (outP + (cur0 + i * chunkLen)) chunkLen * _
      rw [h1, ← h2, ← l107_free_split (outP + (cur0 + i * chunkLen)) chunkLen (cap - (i + 1) * chunkLen)]
      congr 1; rw [Nat.succ_mul]; wr_omega
    have htake_succ : chunks.take (i + 1) = chunks.take i ++ [ci] :=
      List.take_succ_eq_append_getElem hi
    have hhdrL : (partEnds cur0 (chunks.take i) ++ D.drop i).length = cnt := by
      rw [List.length_append, partEnds_length, List.length_take, List.length_drop, hDlen]; wr_omega
    have hsetH : (partEnds cur0 (chunks.take i) ++ D.drop i).set i (cur0 + (i + 1) * chunkLen) =
        partEnds cur0 (chunks.take (i + 1)) ++ D.drop (i + 1) := by
      rw [list_set_pref_at_ec (by rw [partEnds_length, List.length_take]; wr_omega)
          (by rw [hDlen]; exact hi),
        htake_succ, partEnds_snoc]
      congr 2; congr 1
      rw [← List.length_flatten, htakeL i (by wr_omega), hciL, Nat.succ_mul]; wr_omega
    have hcost_step : (chunks.length - i) * chunkLen =
        (chunks.length - (i + 1)) * chunkLen + chunkLen := by
      have : chunks.length - i = (chunks.length - (i + 1)) + 1 := by wr_omega
      rw [this, Nat.succ_mul]
    sep_apply hsrc_sp
    sep_apply hfree_sp
    sep_step from (ci, List.replicate chunkLen 0)
    sep_apply hsrc_sp.symm
    have hmerge : Assn.list (outP + cur0) (chunks.take i).flatten *
        Assn.list (outP + (cur0 + i * chunkLen)) ci =
        Assn.list (outP + cur0) (chunks.take (i + 1)).flatten := by
      rw [htake_succ, List.flatten_append, List.flatten_singleton, Assn.list_append,
        htakeL i (by wr_omega), show outP + cur0 + i * chunkLen = outP + (cur0 + i * chunkLen) by wr_omega]
    sep_apply hmerge
    sep_step
    sep_step
    · subst cur
      rw [show cur0 + i * chunkLen + chunkLen = cur0 + (i + 1) * chunkLen by rw [Nat.succ_mul]; wr_omega]
      exact hsetH
  · have htake_all : chunks.take cnt = chunks := List.take_length
    have hD0 : D.drop cnt = [] := by simp [D]
    rw [htake_all, hD0, List.append_nil, ← hflatL]
    sep_step

end MinorDecomp

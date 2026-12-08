module

public import MinorDecomp.Surface.LetterAlgo
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Programs on the encoding of a cylinder

The program of Lemma 10.1 (`lem:r5g-local`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), keeps the cylinder of the current disk in memory as `encodeCylinder`
(`Surface/CylEncode.lean`). Three times it needs the first cycles and radial paths of a cylinder:
stage `0` uses the first `s_0` cycles and radial paths of the cylinder of Lemma 13.1, a hit
continues on the first `n` cycles of the cylinder of Lemma 10.7, and the fill of Lemma 10.2 reads
the first `T` cycles and radial paths. This file writes them.

* `cylParts_restrict`: the parts of the first `s'` cycles and `K'` radial paths of a cylinder are
  parts of the cylinder, read in the order `restrictSel`, after new counts.
* `copyParts`: from `encParts ls` in memory, write `encParts` of the parts `sel[0], sel[1], …`
  of `ls` (`selParts ls sel`).
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-! ## The parts of the first cycles and radial paths -/

/-- Reading the parts `a, …, a + n - 1` of `ls` one by one gives the slice of `ls`. -/
theorem map_range'_getD (ls : List (List ℕ)) {a n : ℕ} (h : a + n ≤ ls.length) :
    (List.range' a n).map (fun i => ls.getD i []) = (ls.drop a).take n := by
  apply List.ext_getElem (by simp; wr_omega)
  intro i h1 h2
  simp only [List.length_map, List.length_range'] at h1
  rw [List.getElem_map, List.getElem_range', List.getElem_take, List.getElem_drop,
    List.getD_eq_getElem _ _ (by wr_omega)]
  simp

private theorem seg (pre l post : List (List ℕ)) {n : ℕ} (hn : n ≤ l.length) :
    ((pre ++ l ++ post).drop pre.length).take n = l.take n := by
  rw [List.append_assoc, List.drop_left, List.take_append_of_le_length hn]

/-- The old indices of the parts of the first `s'` cycles and `K'` radial paths, after part `0`: the
parts `1` to `8`, then the vertices of the first `s'` cycles, their edges, the vertices and edges
of the first `K'` radial paths, the masks of the first `s'` cycles, and the chords of all `n` cells.
-/
def restrictSel (s K s' K' n : ℕ) : List ℕ :=
  List.range' 1 (8 + s') ++ List.range' (9 + s) s' ++ List.range' (9 + 2 * s) K' ++
    List.range' (9 + 2 * s + K) K' ++ List.range' (9 + 2 * s + 2 * K) s' ++
    List.range' (9 + 3 * s + 2 * K) n

section Restrict

variable {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
  (arcChoice : Fin R.cells.length → Bool) {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C)
  {K : ℕ} (P : Fin K → Path)

/-- The parts of the first `s'` cycles and `K'` radial paths of a cylinder are parts of the
cylinder, read in the order `restrictSel`, after the new counts. -/
theorem cylParts_restrict {s' K' : ℕ} (hs' : s' ≤ s) (hK' : K' ≤ K) :
    cylParts T hR arcChoice (hN.restrict s' hs')
        (fun k : Fin K' => P ⟨k.1, Nat.lt_of_lt_of_le k.2 hK'⟩) =
      [s', K', R.cells.length] :: (restrictSel s K s' K' R.cells.length).map
        (fun i => (cylParts T hR arcChoice hN P).getD i []) := by
  have hlen := cylParts_length T hR arcChoice hN P
  wr_set ls := cylParts T hR arcChoice hN P with hls
  unfold restrictSel
  simp only [List.map_append]
  rw [map_range'_getD ls (by wr_omega), map_range'_getD ls (by wr_omega), map_range'_getD ls (by wr_omega),
    map_range'_getD ls (by wr_omega), map_range'_getD ls (by wr_omega), map_range'_getD ls (by wr_omega)]
  wr_set H : List (List ℕ) := [S.graph.encode, S.sites, R.encode, T.map.encode,
      [T.outerFlag.1, T.centerFlag.1],
      List.ofFn (fun i => (T.shrunkFace (fun _ => false) i).1),
      List.ofFn (fun i => (T.shrunkFace (fun _ => true) i).1),
      List.ofFn (fun i => (arcChoice i).toNat)] with hH
  wr_set A := List.ofFn (fun i => (C i).verts) with hA
  wr_set B := List.ofFn (fun i => (C i).edges) with hB
  wr_set D := List.ofFn (fun k => (P k).verts) with hD
  wr_set E := List.ofFn (fun k => (P k).edges) with hE
  wr_set F := List.ofFn (fun i => T.innerMask arcChoice
      (T.fullTrace hR (hN.grounded i) (hN.avoids_center i))) with hF
  wr_set G := List.ofFn T.chordWords with hG
  have hls' : ls = [s, K, R.cells.length] :: (H ++ A ++ B ++ D ++ E ++ F ++ G) := by
    simp only [hls, cylParts, H, A, B, D, E, F, G]; rfl
  have hHl : H.length = 8 := rfl
  have hAl : A.length = s := by simp [A]
  have hBl : B.length = s := by simp [B]
  have hDl : D.length = K := by simp [D]
  have hEl : E.length = K := by simp [E]
  have hFl : F.length = s := by simp [F]
  have hGl : G.length = R.cells.length := by simp [G]
  have e1 : ls = [[s, K, R.cells.length]] ++ (H ++ A) ++ (B ++ D ++ E ++ F ++ G) := by
    rw [hls']; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have e2 : ls = ([[s, K, R.cells.length]] ++ H ++ A) ++ B ++ (D ++ E ++ F ++ G) := by
    rw [hls']; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have e3 : ls = ([[s, K, R.cells.length]] ++ H ++ A ++ B) ++ D ++ (E ++ F ++ G) := by
    rw [hls']; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have e4 : ls = ([[s, K, R.cells.length]] ++ H ++ A ++ B ++ D) ++ E ++ (F ++ G) := by
    rw [hls']; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have e5 : ls = ([[s, K, R.cells.length]] ++ H ++ A ++ B ++ D ++ E) ++ F ++ G := by
    rw [hls']; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have e6 : ls = ([[s, K, R.cells.length]] ++ H ++ A ++ B ++ D ++ E ++ F) ++ G ++ [] := by
    rw [hls']; simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
  have h1 : (ls.drop 1).take (8 + s') = H ++ A.take s' := by
    have := seg [[s, K, R.cells.length]] (H ++ A) (B ++ D ++ E ++ F ++ G)
      (n := 8 + s') (by simp only [List.length_append]; wr_omega)
    rw [← e1] at this
    rw [show (1 : ℕ) = [[s, K, R.cells.length]].length from rfl, this, List.take_append,
      List.take_of_length_le (by wr_omega), hHl, Nat.add_sub_cancel_left]
  have h2 : (ls.drop (9 + s)).take s' = B.take s' := by
    have := seg ([[s, K, R.cells.length]] ++ H ++ A) B (D ++ E ++ F ++ G) (n := s') (by wr_omega)
    rw [← e2] at this
    rw [show 9 + s = ([[s, K, R.cells.length]] ++ H ++ A).length by
      simp only [List.length_append]; simp only [List.length_singleton]; wr_omega, this]
  have h3 : (ls.drop (9 + 2 * s)).take K' = D.take K' := by
    have := seg ([[s, K, R.cells.length]] ++ H ++ A ++ B) D (E ++ F ++ G) (n := K') (by wr_omega)
    rw [← e3] at this
    rw [show 9 + 2 * s = ([[s, K, R.cells.length]] ++ H ++ A ++ B).length by
      simp only [List.length_append]; simp only [List.length_singleton]; wr_omega, this]
  have h4 : (ls.drop (9 + 2 * s + K)).take K' = E.take K' := by
    have := seg ([[s, K, R.cells.length]] ++ H ++ A ++ B ++ D) E (F ++ G) (n := K') (by wr_omega)
    rw [← e4] at this
    rw [show 9 + 2 * s + K = ([[s, K, R.cells.length]] ++ H ++ A ++ B ++ D).length by
      simp only [List.length_append]; simp only [List.length_singleton]; wr_omega, this]
  have h5 : (ls.drop (9 + 2 * s + 2 * K)).take s' = F.take s' := by
    have := seg ([[s, K, R.cells.length]] ++ H ++ A ++ B ++ D ++ E) F G (n := s') (by wr_omega)
    rw [← e5] at this
    rw [show 9 + 2 * s + 2 * K = ([[s, K, R.cells.length]] ++ H ++ A ++ B ++ D ++ E).length by
      simp only [List.length_append]; simp only [List.length_singleton]; wr_omega, this]
  have h6 : (ls.drop (9 + 3 * s + 2 * K)).take R.cells.length = G := by
    have := seg ([[s, K, R.cells.length]] ++ H ++ A ++ B ++ D ++ E ++ F) G [] (n := R.cells.length)
      (by wr_omega)
    rw [← e6] at this
    rw [show 9 + 3 * s + 2 * K = ([[s, K, R.cells.length]] ++ H ++ A ++ B ++ D ++ E ++ F).length by
      simp only [List.length_append]; simp only [List.length_singleton]; wr_omega, this,
      List.take_of_length_le (by wr_omega)]
  rw [h1, h2, h3, h4, h5, h6, hA, hB, hD, hE, hF, take_ofFn _ hs', take_ofFn _ hs',
    take_ofFn _ hK', take_ofFn _ hK', take_ofFn _ hs']
  rfl

end Restrict


/-! ## Copying parts -/

/-- Write `encParts` of the parts `sel[0], sel[1], …` of the parts written at `src`. -/
wram_def copyParts (copyP : ℕ) (src, selPtr, nsel, out) {
  mem[out] := nsel
  dat := out + nsel + 2
  dpos := 0
  for i in 0 .. nsel {
    o := mem[selPtr + i]
    st := mem[src + o + 1]
    en := mem[src + o + 2]
    mem[out + 1 + i] := nsel + 2 + dpos
    t := copyP(src, st, dat, dpos, en - st)
    dpos := dpos + (en - st)
  }
  mem[out + 1 + nsel] := nsel + 2 + dpos
  return dpos
}

/-- The parts `sel[0], sel[1], …` of `ls`. -/
def selParts (ls : List (List ℕ)) (sel : List ℕ) : List (List ℕ) :=
  sel.map fun i => ls.getD i []

/-- `copyParts` writes `encParts (selParts ls sel)` in a free block, from `encParts ls`. -/
def copyPartsSpec (w : ℕ) : Spec (List (List ℕ) × List ℕ) where
  pre := fun (ls, sel) args => ⨆ (src : ℕ) (selPtr : ℕ) (out : ℕ),
    ⌜args = [src, selPtr, sel.length, out] ∧ 1 < 2 ^ w ∧ (∀ i ∈ sel, i < ls.length) ∧
      src + (encParts ls).length < 2 ^ w ∧ selPtr + sel.length < 2 ^ w ∧
      out + (encParts (selParts ls sel)).length < 2 ^ w⌝ *
    Assn.list src (encParts ls) * Assn.list selPtr sel *
    Assn.free out (encParts (selParts ls sel)).length
  post := fun (ls, sel) args v => ⨆ (src : ℕ) (selPtr : ℕ) (out : ℕ),
    ⌜args = [src, selPtr, sel.length, out] ∧ v = (selParts ls sel).flatten.length⌝ *
    Assn.list src (encParts ls) * Assn.list selPtr sel *
    Assn.list out (encParts (selParts ls sel))

private theorem getElem_of_getD' {l : List ℕ} {i j v : ℕ} (hij : i = j) (h : l.getD j 0 = v)
    (hi : i < l.length) : l[i] = v := by
  subst hij; rw [← List.getD_eq_getElem l 0 hi]; exact h

private theorem flatten_take_succ {L : List (List ℕ)} {i : ℕ} (hi : i < L.length) :
    (L.take (i + 1)).flatten = (L.take i).flatten ++ L[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.flatten_append,
    List.flatten_singleton]

private theorem flatten_take_length_le (L : List (List ℕ)) (i : ℕ) :
    (L.take i).flatten.length ≤ L.flatten.length := by
  exact ((List.take_sublist i L).flatten).length_le

private theorem free_cut (h n r h' : ℕ) (e : h + n = h') :
    Assn.free h (n + r) = Assn.free h n * Assn.free h' r := by
  subst e; exact Assn.free_add' h n r

private theorem free_one (a : ℕ) : Assn.free a 1 = (a ↦ 0) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]

/-- `copyParts` meets `copyPartsSpec`, given the spec of `copySlice`, in time
`80 |sel| + 21 w + 50`, where `w` is the number of words of the parts it copies. -/
theorem copyParts_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hproc : p.procs[f]? = some (copyParts copyP))
    (hcopy : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((copyPartsSpec w).withCost fun x _ =>
      80 * x.2.length + 21 * (selParts x.1 x.2).flatten.length + 50) := by
  sep_enter ⟨ls, sel⟩ with hw hsel hsrc hselp hout
  wr_set L := selParts ls sel with hL
  have hLlen : L.length = sel.length := by simp [L, selParts]
  have hElen : (encParts L).length = sel.length + 2 + L.flatten.length := by
    rw [encParts_length, hLlen, List.length_flatten]
  wr_set F := L.flatten.length with hF
  wr_set PS := partStarts (sel.length + 2) L with hPS
  have hPSlen : PS.length = sel.length + 1 := by rw [hPS, partStarts_length, hLlen]
  have hfree : Assn.free out (encParts L).length = (out ↦ 0) *
      (Assn.list (out + 1) (PS.take 0 ++ (List.replicate (sel.length + 1) 0).drop 0) *
      Assn.list (out + sel.length + 2) ((L.take 0).flatten ++ List.replicate (F - 0) 0)) := by
    rw [hElen, show sel.length + 2 + F = 1 + ((sel.length + 1) + F) by wr_omega,
      free_cut out 1 _ (out + 1) rfl, free_cut (out + 1) (sel.length + 1) F (out + sel.length + 2) (by wr_omega),
      free_one]
    simp only [Assn.free, List.take_zero, List.drop_zero, List.nil_append, List.flatten_nil,
      Nat.sub_zero]
  sep_apply hfree
  sep_step
  sep_step
  subst hdat
  sep_step
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ) => ⟨[src, selPtr, sel.length, out, out + sel.length + 2,
      (L.take i).flatten.length, i, st.1, st.2.1, st.2.2.1, st.2.2.2], i ≤ sel.length,
    70 * (sel.length - i) + 21 * (F - (L.take i).flatten.length) + 20,
    [Assn.list src (encParts ls), Assn.list selPtr sel, (out ↦ sel.length),
      Assn.list (out + 1) (PS.take i ++ (List.replicate (sel.length + 1) 0).drop i),
      Assn.list (out + sel.length + 2)
        ((L.take i).flatten ++ List.replicate (F - (L.take i).flatten.length) 0)]⟩)
    with ⟨o0, st0, en0, t0⟩
  · have hi : sel[i] < ls.length := hsel _ (List.getElem_mem hhi)
    have hps : ∀ j ≤ ls.length, partStart ls j ≤ (encParts ls).length := fun j hj =>
      (partStart_length ls) ▸ partStart_mono ls hj
    have hls2 : ls.length + 2 ≤ (encParts ls).length := by rw [encParts_length]; wr_omega
    sep_step
    sep_step
    sep_step
    have e1 := hst.trans (getElem_of_getD' (show sel[i] + 1 = sel[i] + 1 from rfl)
      (encParts_getD_start ls hi.le) (by wr_omega))
    subst e1
    have e2 := hen.trans (getElem_of_getD' (show sel[i] + 2 = (sel[i] + 1) + 1 by wr_omega)
      (encParts_getD_start ls hi) (by wr_omega))
    subst e2
    have hLi : L[i]'(by wr_omega) = ls.getD sel[i] [] := by simp [L, selParts]
    have hlenp : partStart ls (sel[i] + 1) - partStart ls sel[i] = (ls.getD sel[i] []).length := by
      rw [partStart_succ ls hi]; wr_omega
    have hdp : (L.take (i + 1)).flatten.length = (L.take i).flatten.length +
        (ls.getD sel[i] []).length := by
      rw [flatten_take_succ (by wr_omega), List.length_append, hLi]
    have hdpF := flatten_take_length_le L (i + 1)
    have hpsle := hps (sel[i] + 1) hi
    have hmono := partStart_mono ls (show sel[i] ≤ sel[i] + 1 by wr_omega)
    have hPSi : PS[i]'(by wr_omega) = sel.length + 2 + (L.take i).flatten.length := by
      have h1 := partStarts_getD (sel.length + 2) L (i := i) (by rw [hLlen]; wr_omega)
      rw [← hPS, List.getD_eq_getElem _ _ (by rw [hPSlen]; wr_omega)] at h1
      rw [h1, List.length_flatten]
    sep_step
    have hH : (PS.take i ++ (List.replicate (sel.length + 1) 0).drop i).set
        i (sel.length + 2 + (L.take i).flatten.length) =
        PS.take (i + 1) ++ (List.replicate (sel.length + 1) 0).drop (i + 1) :=
      set_take_append_drop (by wr_omega) (by simp; wr_omega) hPSi
    rw [hH]
    sep_step from (encParts ls, (L.take i).flatten ++
      List.replicate (F - (L.take i).flatten.length) 0, partStart ls sel[i],
      (L.take i).flatten.length, partStart ls (sel[i] + 1) - partStart ls sel[i])
    have hD : List.take (L.take i).flatten.length
        ((L.take i).flatten ++ List.replicate (F - (L.take i).flatten.length) 0) ++
        (List.take (partStart ls (sel[i] + 1) - partStart ls sel[i])
          (List.drop (partStart ls sel[i]) (encParts ls)) ++
          List.drop ((L.take i).flatten.length + (partStart ls (sel[i] + 1) - partStart ls sel[i]))
            ((L.take i).flatten ++ List.replicate (F - (L.take i).flatten.length) 0)) =
        (L.take (i + 1)).flatten ++ List.replicate (F - (L.take (i + 1)).flatten.length) 0 := by
      have hrep : F - (L.take i).flatten.length - ((L.take i).flatten.length +
          (partStart ls (sel[i] + 1) - partStart ls sel[i]) - (L.take i).flatten.length) =
          F - (L.take (i + 1)).flatten.length := by wr_omega
      rw [List.take_left' rfl, encParts_part ls hi, List.drop_append,
        List.drop_eq_nil_of_le (by wr_omega), List.nil_append, List.drop_replicate, hrep,
        flatten_take_succ (L := L) (i := i) (by wr_omega), hLi, List.append_assoc]
    rw [hD]
    sep_step
  · have hPSn : PS[sel.length]'(by wr_omega) =
        sel.length + 2 + (L.take sel.length).flatten.length := by
      have h1 := partStarts_getD (sel.length + 2) L (i := sel.length) (by rw [hLlen])
      rw [← hPS, List.getD_eq_getElem _ _ (by rw [hPSlen]; wr_omega)] at h1
      rw [h1, List.length_flatten]
    have hLt : L.take sel.length = L := List.take_of_length_le (by wr_omega)
    have hval : sel.length + 2 + (L.take sel.length).flatten.length < 2 ^ w := by
      rw [hLt]; wr_omega
    sep_step
    have hH : (PS.take sel.length ++ (List.replicate (sel.length + 1) 0).drop sel.length).set
        sel.length (sel.length + 2 + (L.take sel.length).flatten.length) = PS := by
      rw [set_take_append_drop (by wr_omega) (by simp; wr_omega) hPSn,
        List.take_of_length_le (by wr_omega), List.drop_of_length_le (by simp), List.append_nil]
    rw [hH]
    sep_apply (show (out ↦ sel.length) * Assn.list (out + 1) PS *
        Assn.list (out + sel.length + 2)
          ((L.take sel.length).flatten ++ List.replicate (F - (L.take sel.length).flatten.length) 0)
        = Assn.list out (encParts L) by
      rw [hLt, Nat.sub_self, List.replicate_zero, List.append_nil, encParts, hLlen, ← hPS,
        Assn.list_append, Assn.list_cons, List.length_cons, hPSlen,
        show out + (sel.length + 1 + 1) = out + sel.length + 2 by wr_omega])
    sep_run
    all_goals (try rw [hLt])
    all_goals wr_omega

end MinorDecomp

module

public import MinorDecomp.Folio.TrimTreeAlgo
public import WordRAM.Std.Adjacency
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Trimmed-Witness Emission (`LiftAlgoEmit`, Lemma 14.2)

Provides the CSR-to-`encLists` and spanning-tree trimming emission procedures used by
`LiftAlgo.lean` for **Lemma 14.2** (Section 14):

1. `emitEncListsFromCSRProg`: serializes `Assn.adj offPtr dataPtr rN B` as
   `encLists ((List.range rN).map B)`.
2. `emitTrimmedTreesProg`: trims each global branch `(B u, E u)` via `trimBranchTreeProg` and
   serializes `encLists T_list`.
3. `emitTrimmedWitnessProg`: emits `W_G.encode = encLists B_list ++ encLists T_list ++ encList lJoin`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Helper lemmas for `targets` and `encLists` -/

private lemma targets_split_at (n : ℕ) (F : ℕ → List ℕ) {u : ℕ} (hu : u < n) :
    targets n F = targets u F ++ F u ++ ((List.range n).drop (u + 1)).flatMap F := by
  have hrange : List.range n = List.range u ++ u :: (List.range n).drop (u + 1) := by
    have h1 : (List.range n).take u = List.range u := by
      rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt hu)]
    have h2 : (List.range n).drop u = u :: (List.range n).drop (u + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hu]), List.getElem_range]
    rw [← h1, ← h2, List.take_append_drop]
  unfold targets
  conv_lhs => rw [hrange]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]

private lemma encLists_map_range_len (rN : ℕ) (B : ℕ → List ℕ) :
    (encLists ((List.range rN).map B)).length = 1 + rN + start B rN := by
  unfold encLists
  rw [List.length_cons]
  suffices h : ∀ n, (((List.range n).map B).flatMap encList).length = n + start B n by
    rw [h rN]; wr_omega
  intro n; induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append, List.flatMap_singleton,
      List.length_append, ih, start_succ]
    simp [encList]; wr_omega


/-! ## Section 3: Trimmed-witness emission (`emitEncListsFromCSR`, `emitTrimmedTrees`, `emitTrimmedWitness`) -/

wram_def emitEncListsFromCSRProg (copyP : ℕ) (rN, offPtr, dataPtr, outPtr) {
  mem[outPtr] := rN
  p := outPtr + 1
  u := 0
  while u < rN {
    s := mem[offPtr + u]
    e := mem[offPtr + u + 1]
    len := e - s
    mem[p] := len
    x := copyP(dataPtr + s, p + 1, len)
    p := p + 1 + len
    u := u + 1
  }
  return p
}

def emitEncListsFromCSRSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × ℕ) where
  pre := fun (rN, B, outCap) args => ⨆ (offPtr : ℕ) (dataPtr : ℕ) (outPtr : ℕ),
    ⌜args = [rN, offPtr, dataPtr, outPtr] ∧
      (encLists ((List.range rN).map B)).length ≤ outCap ∧
      offPtr + (rN + 1) < 2 ^ w ∧
      dataPtr + start B rN < 2 ^ w ∧
      outPtr + outCap < 2 ^ w ∧ rN + 2 < 2 ^ w ∧ start B rN + 2 < 2 ^ w⌝ *
    Assn.adj offPtr dataPtr rN B *
    Assn.block outPtr outCap
  post := fun (rN, B, outCap) args endP => ⨆ (offPtr : ℕ) (dataPtr : ℕ) (outPtr : ℕ),
    let ls := (List.range rN).map B
    ⌜args = [rN, offPtr, dataPtr, outPtr] ∧
      endP = outPtr + (encLists ls).length⌝ *
    Assn.adj offPtr dataPtr rN B *
    Assn.list outPtr (encLists ls) *
    Assn.block (outPtr + (encLists ls).length) (outCap - (encLists ls).length)

def emitEncListsFromCSRCost (rN tot : ℕ) : ℕ := 70 * rN + 35 * tot + 60

theorem emitEncListsFromCSR_meets {w : ℕ} {prog : Program} {f copyP : ℕ}
    (hp : prog.procs[f]? = some (emitEncListsFromCSRProg copyP))
    (hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w prog f ((emitEncListsFromCSRSpec w).withCost fun x _ =>
      emitEncListsFromCSRCost x.1 (start x.2.1 x.1)) := by
  sep_enter ⟨rN, B, outCap⟩ with hcap hoffW hdataW houtW hrNW hstW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hfull_len : (encLists ((List.range rN).map B)).length = 1 + rN + start B rN :=
    encLists_map_range_len rN B
  have hcap_pos : 1 ≤ outCap := by wr_omega
  sep_apply (show Assn.block outPtr outCap =
      Assn.block outPtr 1 * Assn.block (outPtr + 1) (outCap - 1) by
    rw [← Assn.block_add, Nat.add_sub_of_le hcap_pos])
  refine se_unpack_block
    (pre := [Assn.adj offPtr dataPtr rN B])
    (post := [Assn.block (outPtr + 1) (outCap - 1)]) fun c0 hc0 => ?_
  sep_step -- mem[outPtr] := rN
  sep_apply (show Assn.list outPtr (c0.set 0 rN) = Assn.list outPtr [rN] by
    cases c0 with | nil => simp at hc0 | cons _ t => cases t with | nil => simp | cons _ _ => simp at hc0)
  sep_step -- p := outPtr + 1
  sep_step -- u := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let u := st.1; let s_ := st.2.1; let e_ := st.2.2.1; let len_ := st.2.2.2.1; let x_ := st.2.2.2.2
      let pref := rN :: ((List.range u).map B).flatMap encList
      ⟨[rN, offPtr, dataPtr, outPtr, outPtr + pref.length, u, s_, e_, len_, x_],
       u ≤ rN,
       70 * (rN - u) + 35 * (start B rN - start B u) + 25,
       [Assn.adj offPtr dataPtr rN B,
        Assn.list outPtr pref,
        Assn.block (outPtr + pref.length) (outCap - pref.length)]⟩)
    (fun st => rN - st.1)
    from (0, 0, 0, 0, 0)
    with ⟨u, s_, e_, len_, x_⟩
  · have hu : u < rN := by wr_omega
    wr_set pref := rN :: ((List.range u).map B).flatMap encList
    have hpref_len : pref.length = 1 + u + start B u := by
      have := encLists_map_range_len u B
      simp only [encLists, List.length_cons] at this
      simp only [pref, List.length_cons]; wr_omega
    have hsu_le : start B u + (B u).length ≤ start B rN := by
      rw [← start_succ]; exact start_mono B (by wr_omega)
    have hpref_next_le : pref.length + 1 + (B u).length ≤ outCap := by wr_omega
    have hoff_u : (offsets rN B)[u]'(by rw [length_offsets]; wr_omega) = start B u := by
      rw [← List.getD_eq_getElem _ 0 (by rw [length_offsets]; wr_omega)]; exact offsets_getD B (by wr_omega)
    have hoff_u1 : (offsets rN B)[u + 1]'(by rw [length_offsets]; wr_omega) = start B u + (B u).length := by
      rw [← List.getD_eq_getElem _ 0 (by rw [length_offsets]; wr_omega), offsets_getD B (by wr_omega), start_succ]
    have hoff_len : (offsets rN B).length = rN + 1 := length_offsets rN B
    sep_apply (show Assn.adj offPtr dataPtr rN B =
        Assn.list offPtr (offsets rN B) * Assn.list dataPtr (targets rN B) from rfl)
    sep_step -- s := mem[offPtr + u]
    have hs_eq : s = start B u := by rw [‹s = _›]; exact hoff_u
    subst hs_eq
    sep_step -- e := mem[offPtr + u + 1]
    have he_eq : e = start B u + (B u).length := by rw [‹e = _›]; exact hoff_u1
    subst he_eq
    sep_step -- len := e - s
    have hlen_eq : len = (B u).length := by wr_omega
    subst hlen_eq
    have hpref_def : pref.length = (((List.range u).map B).flatMap encList).length + 1 := rfl
    sep_apply (show Assn.block (outPtr + ((((List.range u).map B).flatMap encList).length + 1))
          (outCap - ((((List.range u).map B).flatMap encList).length + 1)) =
        Assn.block (outPtr + pref.length) 1 *
        Assn.block (outPtr + pref.length + 1) (B u).length *
        Assn.block (outPtr + pref.length + 1 + (B u).length) (outCap - pref.length - 1 - (B u).length) by
      rw [← hpref_def, show outPtr + pref.length + 1 + (B u).length = outPtr + pref.length + (1 + (B u).length) by wr_omega,
        ← Assn.block_add, ← Assn.block_add]; congr 1; wr_omega)
    refine se_unpack_block
      (pre := [Assn.list offPtr (offsets rN B), Assn.list dataPtr (targets rN B), Assn.list outPtr pref])
      (post := [Assn.block (outPtr + pref.length + 1) (B u).length,
        Assn.block (outPtr + pref.length + 1 + (B u).length) (outCap - pref.length - 1 - (B u).length)])
      fun lenCell hlenCell => ?_
    sep_step -- mem[p] := len
    sep_apply (show Assn.list (outPtr + pref.length) (lenCell.set 0 (B u).length) =
        Assn.list (outPtr + pref.length) [(B u).length] by
      cases lenCell with | nil => simp at hlenCell | cons _ t => cases t with | nil => simp | cons _ _ => simp at hlenCell)
    refine se_unpack_block
      (pre := [Assn.list offPtr (offsets rN B), Assn.list dataPtr (targets rN B), Assn.list outPtr pref,
        Assn.list (outPtr + pref.length) [(B u).length]])
      (post := [Assn.block (outPtr + pref.length + 1 + (B u).length) (outCap - pref.length - 1 - (B u).length)])
      fun dst0 hdst0 => ?_
    have htar_sp := targets_split_at rN B hu
    have htar_rejoin : Assn.list dataPtr (targets u B) *
        Assn.list (dataPtr + start B u) (B u) *
        Assn.list (dataPtr + start B u + (B u).length) (((List.range rN).drop (u + 1)).flatMap B) =
        Assn.list dataPtr (targets rN B) := by
      rw [htar_sp, Assn.list_append, Assn.list_append, length_targets]
      simp only [List.length_append, length_targets, ← Nat.add_assoc]
    sep_apply htar_rejoin.symm
    sep_step from (B u, dst0) -- copyP
    sep_apply htar_rejoin
    sep_apply (show Assn.list offPtr (offsets rN B) * Assn.list dataPtr (targets rN B) =
        Assn.adj offPtr dataPtr rN B from rfl)
    sep_apply (show Assn.list outPtr pref *
        Assn.list (outPtr + pref.length) [(B u).length] *
        Assn.list (outPtr + pref.length + 1) (B u) =
        Assn.list outPtr (rN :: ((List.range (u + 1)).map B).flatMap encList) by
      have heq : rN :: ((List.range (u + 1)).map B).flatMap encList = pref ++ [(B u).length] ++ B u := by
        simp [pref, List.range_succ, List.map_append, List.flatMap_append, encList, List.append_assoc]
      rw [heq, Assn.list_append, Assn.list_append]
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc])
    have hlen_next : (((List.range (u + 1)).map B).flatMap encList).length + 1 = pref.length + 1 + (B u).length := by
      have h1 := encLists_map_range_len (u + 1) B
      simp only [encLists, List.length_cons, start_succ] at h1
      wr_omega
    sep_step -- p := p + 1 + len
    sep_step -- u := u + 1
    rw [start_succ]
    have hsu1 : start B u ≤ start B rN := by wr_omega
    have hsu2 : start B u + (B u).length ≤ start B rN := hsu_le
    have hcast1 : ((start B rN - start B u : ℕ) : ℤ) = (start B rN : ℤ) - start B u := Nat.cast_sub hsu1
    have hcast2 : ((start B rN - (start B u + (B u).length) : ℕ) : ℤ) =
        (start B rN : ℤ) - (start B u + (B u).length) := Nat.cast_sub hsu2
    wr_omega
  · have hueq : u = rN := by wr_omega
    subst u
    have henc_eq : (rN :: ((List.range rN).map B).flatMap encList) = encLists ((List.range rN).map B) := by
      simp [encLists]
    have hlen_eq : (((List.range rN).map B).flatMap encList).length + 1 = (encLists ((List.range rN).map B)).length := by
      rw [← henc_eq]; simp
    sep_apply (congrArg (Assn.list outPtr) henc_eq)
    sep_apply (show Assn.block (outPtr + ((((List.range rN).map B).flatMap encList).length + 1))
          (outCap - ((((List.range rN).map B).flatMap encList).length + 1)) =
        Assn.block (outPtr + (encLists ((List.range rN).map B)).length)
          (outCap - (encLists ((List.range rN).map B)).length) by rw [← hlen_eq])
    sep_step -- return p
  · unfold emitEncListsFromCSRCost
    simp only [start_zero, List.range_zero, List.map_nil, List.flatMap_nil, List.length_nil,
      Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_mul]; sep_entail

/-! ### `emitTrimmedTreesProg` -/

wram_def emitTrimmedTreesProg (trimP : ℕ)
    (gPtr, rN, bOffPtr, bDataPtr, eOffPtr, eDataPtr, vIdxPtr, outPtr, scratch) {
  mem[outPtr] := rN
  p := outPtr + 1
  u := 0
  while u < rN {
    bs := mem[bOffPtr + u]
    be := mem[bOffPtr + u + 1]
    bLen := be - bs
    es := mem[eOffPtr + u]
    ee := mem[eOffPtr + u + 1]
    eLen := ee - es
    tLen := trimP(gPtr, bLen, bDataPtr + bs, eLen, eDataPtr + es, vIdxPtr, p + 1, scratch)
    mem[p] := tLen
    p := p + 1 + tLen
    u := u + 1
  }
  return p
}

def emitTrimmedTreesSpec (w : ℕ) : Spec (Graph × ℕ × (ℕ → List ℕ) × (ℕ → List ℕ) × ℕ) where
  pre := fun (G, rN, B, E, outCap) args =>
    ⨆ (gPtr : ℕ) (bOffPtr : ℕ) (bDataPtr : ℕ) (eOffPtr : ℕ) (eDataPtr : ℕ)
      (vIdxPtr : ℕ) (outPtr : ℕ) (scratch : ℕ),
    ⌜args = [gPtr, rN, bOffPtr, bDataPtr, eOffPtr, eDataPtr, vIdxPtr, outPtr, scratch] ∧
      G.IsValid ∧
      (∀ u < rN, (B u).Nodup ∧ 0 < (B u).length ∧ (∀ v ∈ B u, v < G.n) ∧
        (∀ eid ∈ E u, eid < G.m) ∧
        ((branchTreeGraph G (E u)).induce ((B u).toFinset : Set ℕ)).Connected) ∧
      1 + rN + start B rN ≤ outCap ∧
      gPtr + G.encode.length < 2 ^ w ∧
      bOffPtr + (rN + 1) < 2 ^ w ∧ bDataPtr + start B rN < 2 ^ w ∧
      eOffPtr + (rN + 1) < 2 ^ w ∧ eDataPtr + start E rN < 2 ^ w ∧
      vIdxPtr + G.n < 2 ^ w ∧ outPtr + outCap < 2 ^ w ∧
      scratch + trimBranchTreeScratch (start B rN) (start E rN) < 2 ^ w ∧
      G.n + 2 < 2 ^ w ∧ G.m * 2 + 4 < 2 ^ w ∧
      rN + 2 < 2 ^ w ∧ start B rN + 2 < 2 ^ w ∧ 2 * start E rN + 4 < 2 ^ w⌝ *
    Assn.list gPtr G.encode *
    Assn.adj bOffPtr bDataPtr rN B *
    Assn.adj eOffPtr eDataPtr rN E *
    Assn.list vIdxPtr (List.replicate G.n G.n) *
    Assn.block outPtr outCap *
    Assn.block scratch (trimBranchTreeScratch (start B rN) (start E rN))
  post := fun (G, rN, B, E, outCap) args endP =>
    ⨆ (gPtr : ℕ) (bOffPtr : ℕ) (bDataPtr : ℕ) (eOffPtr : ℕ) (eDataPtr : ℕ)
      (vIdxPtr : ℕ) (outPtr : ℕ) (scratch : ℕ) (T_list : List (List ℕ)),
    ⌜args = [gPtr, rN, bOffPtr, bDataPtr, eOffPtr, eDataPtr, vIdxPtr, outPtr, scratch] ∧
      T_list.length = rN ∧
      endP = outPtr + (encLists T_list).length ∧
      (encLists T_list).length ≤ outCap ∧
      (∀ u < rN,
        let T := T_list.getD u []
        T.length = (B u).length - 1 ∧ T.Nodup ∧ (∀ eid ∈ T, eid ∈ E u) ∧
        (∀ eid ∈ T, eid < G.m ∧ (G.edges.getD eid (0, 0)).1 ∈ (B u).toFinset ∧
          (G.edges.getD eid (0, 0)).2 ∈ (B u).toFinset) ∧
        ((branchTreeGraph G T).induce ((B u).toFinset : Set ℕ)).IsTree)⌝ *
    Assn.list gPtr G.encode *
    Assn.adj bOffPtr bDataPtr rN B *
    Assn.adj eOffPtr eDataPtr rN E *
    Assn.list vIdxPtr (List.replicate G.n G.n) *
    Assn.list outPtr (encLists T_list) *
    Assn.block (outPtr + (encLists T_list).length) (outCap - (encLists T_list).length) *
    Assn.block scratch (trimBranchTreeScratch (start B rN) (start E rN))

def emitTrimmedTreesCost (rN bTot eTot : ℕ) : ℕ :=
  480 * rN + 400 * bTot + 500 * eTot + 80

theorem emitTrimmedTrees_meets {w : ℕ} {prog : Program} {f trimP : ℕ}
    (hp : prog.procs[f]? = some (emitTrimmedTreesProg trimP))
    (htrim : Meets w prog trimP ((trimBranchTreeSpec w).withCost fun x _ =>
      trimBranchTreeCost x.2.1.length x.2.2.length)) :
    Meets w prog f ((emitTrimmedTreesSpec w).withCost fun x _ =>
      emitTrimmedTreesCost x.2.1 (start x.2.2.1 x.2.1) (start x.2.2.2.1 x.2.1)) := by
  sep_enter ⟨G, rN, B, E, outCap⟩ with
    hG hBE hcap hgW hboW hbdW heoW hedW hvW houtW hscrW hnW hmW hrNW hbstW hestW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hcap_pos : 1 ≤ outCap := by wr_omega
  sep_apply (show Assn.block outPtr outCap =
      Assn.block outPtr 1 * Assn.block (outPtr + 1) (outCap - 1) by
    rw [← Assn.block_add, Nat.add_sub_of_le hcap_pos])
  refine se_unpack_block
    (pre := [Assn.list gPtr G.encode, Assn.adj bOffPtr bDataPtr rN B,
      Assn.adj eOffPtr eDataPtr rN E, Assn.list vIdxPtr (List.replicate G.n G.n)])
    (post := [Assn.block (outPtr + 1) (outCap - 1),
      Assn.block scratch (trimBranchTreeScratch (start B rN) (start E rN))]) fun c0 hc0 => ?_
  sep_step -- mem[outPtr] := rN
  sep_apply (show Assn.list outPtr (c0.set 0 rN) = Assn.list outPtr [rN] by
    cases c0 with | nil => simp at hc0 | cons _ t => cases t with | nil => simp | cons _ _ => simp at hc0)
  sep_step -- p := outPtr + 1
  sep_step -- u := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (List ℕ)) =>
      let u := st.1; let bs_ := st.2.1; let be_ := st.2.2.1; let bLen_ := st.2.2.2.1
      let es_ := st.2.2.2.2.1; let ee_ := st.2.2.2.2.2.1; let eLen_ := st.2.2.2.2.2.2.1
      let tLen_ := st.2.2.2.2.2.2.2.1; let Ts := st.2.2.2.2.2.2.2.2
      let pref := rN :: Ts.flatMap encList
      ⟨[gPtr, rN, bOffPtr, bDataPtr, eOffPtr, eDataPtr, vIdxPtr, outPtr, scratch,
        outPtr + pref.length, u, bs_, be_, bLen_, es_, ee_, eLen_, tLen_],
       u ≤ rN ∧ Ts.length = u ∧ pref.length ≤ 1 + u + start B u ∧
         (∀ k < u,
           let T := Ts.getD k []
           T.length = (B k).length - 1 ∧ T.Nodup ∧ (∀ eid ∈ T, eid ∈ E k) ∧
           (∀ eid ∈ T, eid < G.m ∧ (G.edges.getD eid (0, 0)).1 ∈ (B k).toFinset ∧
             (G.edges.getD eid (0, 0)).2 ∈ (B k).toFinset) ∧
           ((branchTreeGraph G T).induce ((B k).toFinset : Set ℕ)).IsTree),
       480 * (rN - u) + 400 * (start B rN - start B u) + 500 * (start E rN - start E u) + 25,
       [Assn.list gPtr G.encode, Assn.adj bOffPtr bDataPtr rN B,
        Assn.adj eOffPtr eDataPtr rN E, Assn.list vIdxPtr (List.replicate G.n G.n),
        Assn.list outPtr pref,
        Assn.block (outPtr + pref.length) (outCap - pref.length),
        Assn.block scratch (trimBranchTreeScratch (start B rN) (start E rN))]⟩)
    (fun st => rN - st.1)
    from (0, 0, 0, 0, 0, 0, 0, 0, [])
    with ⟨u, bs_, be_, bLen_, es_, ee_, eLen_, tLen_, Ts⟩
  · have hu : u < rN := by wr_omega
    obtain ⟨hB_nd, hB_pos, hB_lt, hE_lt, hConn⟩ := hBE u hu
    wr_set pref := rN :: Ts.flatMap encList
    have hb_le : start B u + (B u).length ≤ start B rN := by
      rw [← start_succ]; exact start_mono B (by wr_omega)
    have he_le : start E u + (E u).length ≤ start E rN := by
      rw [← start_succ]; exact start_mono E (by wr_omega)
    have hBu_le : (B u).length ≤ start B rN := by wr_omega
    have hEu_le : (E u).length ≤ start E rN := by wr_omega
    have hscr_le : trimBranchTreeScratch (B u).length (E u).length ≤
        trimBranchTreeScratch (start B rN) (start E rN) := by
      unfold trimBranchTreeScratch; wr_omega
    have hpref_def : pref.length = (Ts.flatMap encList).length + 1 := rfl
    have hpref_room : pref.length + 1 + (B u).length ≤ outCap := by wr_omega
    have hbo_len : (offsets rN B).length = rN + 1 := length_offsets rN B
    have heo_len : (offsets rN E).length = rN + 1 := length_offsets rN E
    have hbo_u : (offsets rN B)[u]'(by rw [length_offsets]; wr_omega) = start B u := by
      rw [← List.getD_eq_getElem _ 0 (by rw [length_offsets]; wr_omega)]; exact offsets_getD B (by wr_omega)
    have hbo_u1 : (offsets rN B)[u + 1]'(by rw [length_offsets]; wr_omega) = start B u + (B u).length := by
      rw [← List.getD_eq_getElem _ 0 (by rw [length_offsets]; wr_omega), offsets_getD B (by wr_omega), start_succ]
    have heo_u : (offsets rN E)[u]'(by rw [length_offsets]; wr_omega) = start E u := by
      rw [← List.getD_eq_getElem _ 0 (by rw [length_offsets]; wr_omega)]; exact offsets_getD E (by wr_omega)
    have heo_u1 : (offsets rN E)[u + 1]'(by rw [length_offsets]; wr_omega) = start E u + (E u).length := by
      rw [← List.getD_eq_getElem _ 0 (by rw [length_offsets]; wr_omega), offsets_getD E (by wr_omega), start_succ]
    sep_apply (show Assn.adj bOffPtr bDataPtr rN B =
        Assn.list bOffPtr (offsets rN B) * Assn.list bDataPtr (targets rN B) from rfl)
    sep_apply (show Assn.adj eOffPtr eDataPtr rN E =
        Assn.list eOffPtr (offsets rN E) * Assn.list eDataPtr (targets rN E) from rfl)
    sep_step -- bs
    have hbs_eq : bs = start B u := by rw [‹bs = _›]; exact hbo_u
    subst hbs_eq
    sep_step -- be
    have hbe_eq : be = start B u + (B u).length := by rw [‹be = _›]; exact hbo_u1
    subst hbe_eq
    sep_step -- bLen
    have hbLen_eq : bLen = (B u).length := by wr_omega
    subst hbLen_eq
    sep_step -- es
    have hes_eq : es = start E u := by rw [‹es = _›]; exact heo_u
    subst hes_eq
    sep_step -- ee
    have hee_eq : ee = start E u + (E u).length := by rw [‹ee = _›]; exact heo_u1
    subst hee_eq
    sep_step -- eLen
    have heLen_eq : eLen = (E u).length := by wr_omega
    subst heLen_eq
    -- Split `bData`, `eData`, `outPtr` block, and `scratch`
    have hb_rejoin : Assn.list bDataPtr (targets u B) *
        Assn.list (bDataPtr + start B u) (B u) *
        Assn.list (bDataPtr + start B u + (B u).length) (((List.range rN).drop (u + 1)).flatMap B) =
        Assn.list bDataPtr (targets rN B) := by
      rw [targets_split_at rN B hu, Assn.list_append, Assn.list_append, length_targets]
      simp only [List.length_append, length_targets, ← Nat.add_assoc]
    have he_rejoin : Assn.list eDataPtr (targets u E) *
        Assn.list (eDataPtr + start E u) (E u) *
        Assn.list (eDataPtr + start E u + (E u).length) (((List.range rN).drop (u + 1)).flatMap E) =
        Assn.list eDataPtr (targets rN E) := by
      rw [targets_split_at rN E hu, Assn.list_append, Assn.list_append, length_targets]
      simp only [List.length_append, length_targets, ← Nat.add_assoc]
    sep_apply hb_rejoin.symm
    sep_apply he_rejoin.symm
    sep_apply (show Assn.block (outPtr + ((Ts.flatMap encList).length + 1))
          (outCap - ((Ts.flatMap encList).length + 1)) =
        Assn.block (outPtr + pref.length) 1 *
        Assn.block (outPtr + pref.length + 1) (B u).length *
        Assn.block (outPtr + pref.length + 1 + (B u).length) (outCap - pref.length - 1 - (B u).length) by
      rw [← hpref_def, show outPtr + pref.length + 1 + (B u).length = outPtr + pref.length + (1 + (B u).length) by wr_omega,
        ← Assn.block_add, ← Assn.block_add]; congr 1; wr_omega)
    sep_apply (show Assn.block scratch (trimBranchTreeScratch (start B rN) (start E rN)) =
        Assn.block scratch (trimBranchTreeScratch (B u).length (E u).length) *
        Assn.block (scratch + trimBranchTreeScratch (B u).length (E u).length)
          (trimBranchTreeScratch (start B rN) (start E rN) - trimBranchTreeScratch (B u).length (E u).length) by
      rw [← Assn.block_add, Nat.add_sub_of_le hscr_le])
    sep_step from (G, B u, E u) -- trimP
    have hT_len : T.length = (B u).length - 1 := ‹T.length = (B u).length - 1›
    sep_apply (show Assn.block scratch (trimBranchTreeScratch (B u).length (E u).length) *
        Assn.block (scratch + trimBranchTreeScratch (B u).length (E u).length)
          (trimBranchTreeScratch (start B rN) (start E rN) - trimBranchTreeScratch (B u).length (E u).length) =
        Assn.block scratch (trimBranchTreeScratch (start B rN) (start E rN)) by
      rw [← Assn.block_add, Nat.add_sub_of_le hscr_le])
    sep_apply hb_rejoin
    sep_apply he_rejoin
    sep_apply (show Assn.list bOffPtr (offsets rN B) * Assn.list bDataPtr (targets rN B) =
        Assn.adj bOffPtr bDataPtr rN B from rfl)
    sep_apply (show Assn.list eOffPtr (offsets rN E) * Assn.list eDataPtr (targets rN E) =
        Assn.adj eOffPtr eDataPtr rN E from rfl)
    refine se_unpack_block
      (pre := [Assn.adj bOffPtr bDataPtr rN B, Assn.adj eOffPtr eDataPtr rN E, Assn.list outPtr pref])
      (post := [Assn.block (outPtr + pref.length + 1 + (B u).length) (outCap - pref.length - 1 - (B u).length),
        Assn.block scratch (trimBranchTreeScratch (start B rN) (start E rN)),
        Assn.list gPtr G.encode, Assn.list vIdxPtr (List.replicate G.n G.n),
        Assn.list (outPtr + ((Ts.flatMap encList).length + 1) + 1) T,
        Assn.block (outPtr + ((Ts.flatMap encList).length + 1) + 1 + T.length) ((B u).length - T.length)])
      fun tCell htCell => ?_
    sep_step -- mem[p] := tLen
    sep_apply (show Assn.list (outPtr + pref.length) (tCell.set 0 T.length) =
        Assn.list (outPtr + pref.length) [T.length] by
      cases tCell with | nil => simp at htCell | cons _ t => cases t with | nil => simp | cons _ _ => simp at htCell)
    sep_apply (show Assn.list outPtr pref *
        Assn.list (outPtr + pref.length) [T.length] *
        Assn.list (outPtr + pref.length + 1) T =
        Assn.list outPtr (rN :: (Ts ++ [T]).flatMap encList) by
      have heq : rN :: (Ts ++ [T]).flatMap encList = pref ++ [T.length] ++ T := by
        simp [pref, List.flatMap_append, encList, List.append_assoc]
      rw [heq, Assn.list_append, Assn.list_append]
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc])
    have hpref_next_len : (rN :: (Ts ++ [T]).flatMap encList).length = pref.length + 1 + T.length := by
      simp [pref, List.flatMap_append, encList]; wr_omega
    have hflat_next_len : ((Ts ++ [T]).flatMap encList).length + 1 = pref.length + 1 + T.length := hpref_next_len
    sep_apply (show Assn.block (outPtr + pref.length + 1 + T.length) ((B u).length - T.length) *
        Assn.block (outPtr + pref.length + 1 + (B u).length) (outCap - pref.length - 1 - (B u).length) =
        Assn.block (outPtr + (rN :: (Ts ++ [T]).flatMap encList).length)
          (outCap - (rN :: (Ts ++ [T]).flatMap encList).length) by
      rw [show outPtr + pref.length + 1 + (B u).length =
          (outPtr + pref.length + 1 + T.length) + ((B u).length - T.length) by wr_omega,
        ← Assn.block_add, hpref_next_len]
      congr 1 <;> wr_omega)
    sep_step -- p := p + 1 + tLen
    sep_step -- u := u + 1
    · unfold trimBranchTreeCost
      rw [start_succ B u, start_succ E u]
      have hcb1 : ((start B rN - start B u : ℕ) : ℤ) = (start B rN : ℤ) - start B u := Nat.cast_sub (by wr_omega)
      have hcb2 : ((start B rN - (start B u + (B u).length) : ℕ) : ℤ) =
          (start B rN : ℤ) - (start B u + (B u).length) := Nat.cast_sub hb_le
      have hce1 : ((start E rN - start E u : ℕ) : ℤ) = (start E rN : ℤ) - start E u := Nat.cast_sub (by wr_omega)
      have hce2 : ((start E rN - (start E u + (E u).length) : ℕ) : ℤ) =
          (start E rN : ℤ) - (start E u + (E u).length) := Nat.cast_sub he_le
      wr_omega
    · rw [hflat_next_len, start_succ]; wr_omega
    · intro k hk
      by_cases hku : k = u
      · subst k
        have hget : (Ts ++ [T]).getD u [] = T := by
          rw [List.getD_append_right _ _ _ _ (by wr_omega), hinv_1, Nat.sub_self]; rfl
        rw [hget]
        exact ⟨hT_len, ‹T.Nodup›, ‹∀ eid ∈ T, eid ∈ E u›, ‹∀ eid ∈ T, eid < G.m ∧ _›,
          ‹((branchTreeGraph G T).induce ((B u).toFinset : Set ℕ)).IsTree›⟩
      · have hget : (Ts ++ [T]).getD k [] = Ts.getD k [] :=
          List.getD_append _ _ _ _ (by wr_omega)
        rw [hget]; exact hinv_3 k (by wr_omega)
  · have hueq : u = rN := by wr_omega
    subst u
    have henc_eq : (rN :: Ts.flatMap encList) = encLists Ts := by simp [encLists, hueq]
    have hlen_eq : (Ts.flatMap encList).length + 1 = (encLists Ts).length := by rw [← henc_eq]; simp
    sep_apply (congrArg (Assn.list outPtr) henc_eq)
    sep_apply (show Assn.block (outPtr + ((Ts.flatMap encList).length + 1))
          (outCap - ((Ts.flatMap encList).length + 1)) =
        Assn.block (outPtr + (encLists Ts).length) (outCap - (encLists Ts).length) by rw [← hlen_eq])
    sep_step -- return p
  · unfold emitTrimmedTreesCost
    simp only [start_zero, List.flatMap_nil, List.length_nil, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_mul]
    sep_entail

/-! ### `emitTrimmedWitnessProg` -/

wram_def emitTrimmedWitnessProg (emitCSRP emitTreesP copyP : ℕ)
    (gPtr, rN, rM, bOffPtr, bDataPtr, eOffPtr, eDataPtr, lJoinPtr, vIdxPtr, outPtr, scratch) {
  p1 := emitCSRP(rN, bOffPtr, bDataPtr, outPtr)
  p2 := emitTreesP(gPtr, rN, bOffPtr, bDataPtr, eOffPtr, eDataPtr, vIdxPtr, p1, scratch)
  mem[p2] := rM
  x := copyP(lJoinPtr, p2 + 1, rM)
  return p2 + 1 + rM
}

def emitTrimmedWitnessSpec (w : ℕ) : Spec (Graph × ℕ × (ℕ → List ℕ) × (ℕ → List ℕ) × List ℕ × ℕ) where
  pre := fun (G, rN, B, E, lJoin, outCap) args =>
    ⨆ (gPtr : ℕ) (bOffPtr : ℕ) (bDataPtr : ℕ) (eOffPtr : ℕ) (eDataPtr : ℕ)
      (lJoinPtr : ℕ) (vIdxPtr : ℕ) (outPtr : ℕ) (scratch : ℕ),
    ⌜args = [gPtr, rN, lJoin.length, bOffPtr, bDataPtr, eOffPtr, eDataPtr, lJoinPtr, vIdxPtr, outPtr, scratch] ∧
      G.IsValid ∧
      (∀ u < rN, (B u).Nodup ∧ 0 < (B u).length ∧ (∀ v ∈ B u, v < G.n) ∧
        (∀ eid ∈ E u, eid < G.m) ∧
        ((branchTreeGraph G (E u)).induce ((B u).toFinset : Set ℕ)).Connected) ∧
      2 * (1 + rN + start B rN) + (1 + lJoin.length) ≤ outCap ∧
      gPtr + G.encode.length < 2 ^ w ∧
      bOffPtr + (rN + 1) < 2 ^ w ∧ bDataPtr + start B rN < 2 ^ w ∧
      eOffPtr + (rN + 1) < 2 ^ w ∧ eDataPtr + start E rN < 2 ^ w ∧
      lJoinPtr + lJoin.length < 2 ^ w ∧
      vIdxPtr + G.n < 2 ^ w ∧ outPtr + outCap < 2 ^ w ∧
      scratch + trimBranchTreeScratch (start B rN) (start E rN) < 2 ^ w ∧
      G.n + 2 < 2 ^ w ∧ G.m * 2 + 4 < 2 ^ w ∧
      rN + 2 < 2 ^ w ∧ lJoin.length + 2 < 2 ^ w ∧ start B rN + 2 < 2 ^ w ∧ 2 * start E rN + 4 < 2 ^ w⌝ *
    Assn.list gPtr G.encode *
    Assn.adj bOffPtr bDataPtr rN B *
    Assn.adj eOffPtr eDataPtr rN E *
    Assn.list lJoinPtr lJoin *
    Assn.list vIdxPtr (List.replicate G.n G.n) *
    Assn.block outPtr outCap *
    Assn.block scratch (trimBranchTreeScratch (start B rN) (start E rN))
  post := fun (G, rN, B, E, lJoin, outCap) args endP =>
    ⨆ (gPtr : ℕ) (bOffPtr : ℕ) (bDataPtr : ℕ) (eOffPtr : ℕ) (eDataPtr : ℕ)
      (lJoinPtr : ℕ) (vIdxPtr : ℕ) (outPtr : ℕ) (scratch : ℕ) (W : RowWitness),
    ⌜args = [gPtr, rN, lJoin.length, bOffPtr, bDataPtr, eOffPtr, eDataPtr, lJoinPtr, vIdxPtr, outPtr, scratch] ∧
      W.branches = (List.range rN).map B ∧
      W.branchTrees.length = rN ∧
      W.joinEdges = lJoin ∧
      endP = outPtr + W.encode.length ∧
      W.encode.length ≤ outCap ∧
      (∀ u < rN,
        let T := W.branchTrees.getD u []
        T.length = (B u).length - 1 ∧ T.Nodup ∧ (∀ eid ∈ T, eid ∈ E u) ∧
        (∀ eid ∈ T, eid < G.m ∧ (G.edges.getD eid (0, 0)).1 ∈ (B u).toFinset ∧
          (G.edges.getD eid (0, 0)).2 ∈ (B u).toFinset) ∧
        ((branchTreeGraph G T).induce ((B u).toFinset : Set ℕ)).IsTree)⌝ *
    Assn.list gPtr G.encode *
    Assn.adj bOffPtr bDataPtr rN B *
    Assn.adj eOffPtr eDataPtr rN E *
    Assn.list lJoinPtr lJoin *
    Assn.list vIdxPtr (List.replicate G.n G.n) *
    Assn.list outPtr W.encode *
    Assn.block (outPtr + W.encode.length) (outCap - W.encode.length) *
    Assn.block scratch (trimBranchTreeScratch (start B rN) (start E rN))

def emitTrimmedWitnessCost (rN rM bTot eTot : ℕ) : ℕ :=
  emitEncListsFromCSRCost rN bTot + emitTrimmedTreesCost rN bTot eTot + 20 * rM + 80

theorem emitTrimmedWitness_meets {w : ℕ} {prog : Program} {f emitCSRP emitTreesP copyP : ℕ}
    (hp : prog.procs[f]? = some (emitTrimmedWitnessProg emitCSRP emitTreesP copyP))
    (hcsr : Meets w prog emitCSRP ((emitEncListsFromCSRSpec w).withCost fun x _ =>
      emitEncListsFromCSRCost x.1 (start x.2.1 x.1)))
    (htrees : Meets w prog emitTreesP ((emitTrimmedTreesSpec w).withCost fun x _ =>
      emitTrimmedTreesCost x.2.1 (start x.2.2.1 x.2.1) (start x.2.2.2.1 x.2.1)))
    (hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w prog f ((emitTrimmedWitnessSpec w).withCost fun x _ =>
      emitTrimmedWitnessCost x.2.1 x.2.2.2.2.1.length (start x.2.2.1 x.2.1) (start x.2.2.2.1 x.2.1)) := by
  sep_enter ⟨G, rN, B, E, lJoin, outCap⟩ with
    hG hBE hcap hgW hboW hbdW heoW hedW hljW hvW houtW hscrW hnW hmW hrNW hrmW hbstW hestW
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set B_ls := (List.range rN).map B
  have hB_len : (encLists B_ls).length = 1 + rN + start B rN := encLists_map_range_len rN B
  have hB_le_cap : (encLists ((List.range rN).map B)).length ≤ outCap := by
    change (encLists B_ls).length ≤ outCap; wr_omega
  sep_step from (rN, B, outCap) -- emitCSRP
  have hp1_eq : p1 = outPtr + (encLists B_ls).length := ‹p1 = _›
  subst hp1_eq
  wr_set rem1 := outCap - (encLists B_ls).length
  have hrem1_ge : 1 + rN + start B rN + (1 + lJoin.length) ≤ rem1 := by wr_omega
  sep_apply (show Assn.block (outPtr + (encLists B_ls).length) rem1 =
      Assn.block (outPtr + (encLists B_ls).length) (rem1 - (1 + lJoin.length)) *
      Assn.block (outPtr + (encLists B_ls).length + (rem1 - (1 + lJoin.length))) (1 + lJoin.length) by
    rw [← Assn.block_add]; congr 1; wr_omega)
  sep_step from (G, rN, B, E, rem1 - (1 + lJoin.length)) -- emitTreesP
  have hT_le : (encLists T_list).length ≤ rem1 - (1 + lJoin.length) := ‹(encLists T_list).length ≤ _›
  wr_set p2Addr := outPtr + (encLists B_ls).length + (encLists T_list).length
  sep_apply (show Assn.block p2Addr ((rem1 - (1 + lJoin.length)) - (encLists T_list).length) *
      Assn.block (outPtr + (encLists B_ls).length + (rem1 - (1 + lJoin.length))) (1 + lJoin.length) =
      Assn.block p2Addr 1 * Assn.block (p2Addr + 1) lJoin.length *
      Assn.block (p2Addr + 1 + lJoin.length)
        (outCap - ((encLists B_ls).length + (encLists T_list).length + (1 + lJoin.length))) by
    rw [show outPtr + (encLists B_ls).length + (rem1 - (1 + lJoin.length)) =
        p2Addr + ((rem1 - (1 + lJoin.length)) - (encLists T_list).length) by wr_omega,
      show p2Addr + 1 + lJoin.length = p2Addr + (1 + lJoin.length) by wr_omega,
      ← Assn.block_add, ← Assn.block_add, ← Assn.block_add]
    congr 1; wr_omega)
  refine se_unpack_block
    (pre := [Assn.list lJoinPtr lJoin, Assn.list outPtr (encLists ((List.range rN).map B))])
    (post := [Assn.block (p2Addr + 1) lJoin.length,
      Assn.block (p2Addr + 1 + lJoin.length)
        (outCap - ((encLists B_ls).length + (encLists T_list).length + (1 + lJoin.length))),
      Assn.list gPtr G.encode, Assn.adj bOffPtr bDataPtr rN B,
      Assn.adj eOffPtr eDataPtr rN E, Assn.list vIdxPtr (List.replicate G.n G.n),
      Assn.list (outPtr + (encLists B_ls).length) (encLists T_list),
      Assn.block scratch (trimBranchTreeScratch (start B rN) (start E rN))])
    fun jHdr hjHdr => ?_
  sep_step -- mem[p2] := rM
  sep_apply (show Assn.list p2Addr (jHdr.set 0 lJoin.length) = Assn.list p2Addr [lJoin.length] by
    cases jHdr with | nil => simp at hjHdr | cons _ t => cases t with | nil => simp | cons _ _ => simp at hjHdr)
  refine se_unpack_block
    (pre := [Assn.list lJoinPtr lJoin, Assn.list outPtr (encLists ((List.range rN).map B)),
      Assn.list p2Addr [lJoin.length]])
    (post := [Assn.block (p2Addr + 1 + lJoin.length)
        (outCap - ((encLists B_ls).length + (encLists T_list).length + (1 + lJoin.length))),
      Assn.list gPtr G.encode, Assn.adj bOffPtr bDataPtr rN B,
      Assn.adj eOffPtr eDataPtr rN E, Assn.list vIdxPtr (List.replicate G.n G.n),
      Assn.list (outPtr + (encLists B_ls).length) (encLists T_list),
      Assn.block scratch (trimBranchTreeScratch (start B rN) (start E rN))])
    fun dst0 hdst0 => ?_
  sep_step from (lJoin, dst0) -- copyP
  let W : RowWitness := ⟨B_ls, T_list, lJoin⟩
  have hW_enc : W.encode = encLists B_ls ++ encLists T_list ++ ([lJoin.length] ++ lJoin) := by
    simp [W, RowWitness.encode, encList]
  have hW_len : W.encode.length = (encLists B_ls).length + (encLists T_list).length + (1 + lJoin.length) := by
    rw [hW_enc, List.length_append, List.length_append, List.length_append]; simp
  sep_apply (show Assn.list outPtr (encLists B_ls) *
      Assn.list (outPtr + (encLists B_ls).length) (encLists T_list) *
      Assn.list p2Addr [lJoin.length] *
      Assn.list (p2Addr + 1) lJoin =
      Assn.list outPtr W.encode by
    rw [hW_enc, Assn.list_append, Assn.list_append, Assn.list_append]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero, p2Addr, ← Nat.add_assoc, mul_assoc])
  sep_apply (show Assn.block (p2Addr + 1 + lJoin.length)
        (outCap - ((encLists B_ls).length + (encLists T_list).length + (1 + lJoin.length))) =
      Assn.block (outPtr + W.encode.length) (outCap - W.encode.length) by
    rw [hW_len]; congr 1; dsimp only [p2Addr]; wr_omega)
  sep_step -- return p2 + 1 + rM
  unfold emitTrimmedWitnessCost; push_cast; wr_omega

end MinorDecomp

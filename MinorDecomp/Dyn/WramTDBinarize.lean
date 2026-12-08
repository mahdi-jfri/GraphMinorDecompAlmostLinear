module

public import MinorDecomp.Dyn.WramTDDecodeTree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Flat Tree Decomposition Binarizer (`tdBinarizeMod`)

Converts a BFS-oriented tree `(pOff, pAdj, pDist)` on `K` nodes with sorted flat bags
`(pTopBL, pTopBag)` into a binary rooted tree `(pCPar, pCLeft, pCRight, pTopBL, pTopBag)` on
`mBin < 2 * K` nodes in `O(K · (B0 + 1) + start G K + 1)` time.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section WramTDBinarize

private lemma block_two_split_bin (p : ℕ) :
    Assn.block p 2 = (⨆ a : ℕ, ⨆ b : ℕ, Assn.list p [a, b]) := by
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 2
    · rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hl
      simp only [List.length_cons, List.length_nil, Assn.pure_true, one_mul]
      exact le_trans (le_iSup (fun b' => Assn.list p [a, b']) b)
        (le_iSup (fun a' => ⨆ b', Assn.list p [a', b']) a)
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro a; rw [iSup_le_iff]; intro b
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 2⌝ * Assn.list p l) [a, b])

/-- Attaches one child `v` while binarizing node `u` (with `rem ≥ 1` remaining children),
allocating a fresh helper copy of `u`'s bag at `nextId` whenever `cur` already has a left child
and `rem > 1`. Writes `(cur', nextId')` into `pRes[0..2)`. -/
wram_def tdBinAttachOne (copyP : ℕ)
    (u, v, rem, cur, pTopBL, pTopBag, pCPar, pCLeft, pCRight, mCap, B0, nextId, pRes) {
  cl := mem[pCLeft + cur]
  if cl == mCap {
    mem[pCLeft + cur] := v
    mem[pCPar + v] := cur
    mem[pRes] := cur
    mem[pRes + 1] := nextId
    return 0
  } else {
    if rem == 1 {
      mem[pCRight + cur] := v
      mem[pCPar + v] := cur
      mem[pRes] := cur
      mem[pRes + 1] := nextId
      return 0
    } else {
      z := nextId
      blU := mem[pTopBL + u]
      mem[pTopBL + z] := blU
      _r := copyP(pTopBag + u * B0, pTopBag + z * B0, B0)
      mem[pCRight + cur] := z
      mem[pCPar + z] := cur
      mem[pCLeft + z] := v
      mem[pCPar + v] := z
      mem[pRes] := z
      mem[pRes + 1] := z + 1
      return 0
    }
  }
}

structure BinAttachOneIn where
  u : ℕ
  v : ℕ
  rem : ℕ
  cur : ℕ
  mCap : ℕ
  B0 : ℕ
  st : BinTreeState

def tdBinAttachOneSpec (ws : ℕ) : Spec BinAttachOneIn where
  pre := fun d args =>
    ⨆ (pTopBL : ℕ) (pTopBag : ℕ) (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (pRes : ℕ),
      ⌜args = [d.u, d.v, d.rem, d.cur, pTopBL, pTopBag, pCPar, pCLeft, pCRight,
          d.mCap, d.B0, d.st.nextId, pRes] ∧
        d.u < d.mCap ∧ d.v < d.mCap ∧ d.cur < d.mCap ∧
        d.st.topBL.length = d.mCap ∧ d.st.topBag.length = d.mCap * d.B0 ∧
        d.st.cPar.length = d.mCap ∧ d.st.cLeft.length = d.mCap ∧ d.st.cRight.length = d.mCap ∧
        (d.st.cLeft.getD d.cur d.mCap ≠ d.mCap → d.rem ≠ 1 → d.st.nextId < d.mCap ∧ d.u ≠ d.st.nextId) ∧
        pTopBL + d.mCap < 2 ^ ws ∧ pTopBag + d.mCap * d.B0 < 2 ^ ws ∧
        pCPar + d.mCap < 2 ^ ws ∧ pCLeft + d.mCap < 2 ^ ws ∧ pCRight + d.mCap < 2 ^ ws ∧
        pRes + 2 < 2 ^ ws ∧ d.mCap * d.B0 + d.mCap + d.B0 + 32 < 2 ^ ws⌝ *
      Assn.list pTopBL d.st.topBL * Assn.list pTopBag d.st.topBag *
      Assn.list pCPar d.st.cPar * Assn.list pCLeft d.st.cLeft * Assn.list pCRight d.st.cRight *
      Assn.block pRes 2
  post := fun d args o =>
    ⨆ (pTopBL : ℕ) (pTopBag : ℕ) (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (pRes : ℕ),
      let res := binAttachOne d.u d.mCap d.B0 d.v d.rem d.cur d.st
      ⌜args = [d.u, d.v, d.rem, d.cur, pTopBL, pTopBag, pCPar, pCLeft, pCRight,
          d.mCap, d.B0, d.st.nextId, pRes] ∧ o = 0⌝ *
      Assn.list pTopBL res.2.topBL * Assn.list pTopBag res.2.topBag *
      Assn.list pCPar res.2.cPar * Assn.list pCLeft res.2.cLeft * Assn.list pCRight res.2.cRight *
      Assn.list pRes [res.1, res.2.nextId]

private lemma assn_flat_split_two_rows (p : ℕ) {m B x y : ℕ} {xs : List ℕ}
    (hlen : xs.length = m * B) (hx : x < m) (hy : y < m) (hne : x ≠ y) :
    ∃ A : Assn,
      Assn.list p xs = flatFrameAtom A * Assn.list (p + x * B) (flatRow xs B x) * Assn.list (p + y * B) (flatRow xs B y) ∧
      ∀ rowY : List ℕ, rowY.length = B →
        flatFrameAtom A * Assn.list (p + x * B) (flatRow xs B x) * Assn.list (p + y * B) rowY =
          Assn.list p (flatSetRow xs B y rowY) := by
  have hrow_len : ∀ k < m, (flatRow xs B k).length = B := fun k hk => by
    unfold flatRow; rw [List.length_take, List.length_drop, hlen]
    have : (k + 1) * B ≤ m * B := Nat.mul_le_mul_right B (by wr_omega)
    have : k * B + B = (k + 1) * B := by ring
    wr_omega
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · have hxyB : (x + 1) * B ≤ y * B := Nat.mul_le_mul_right B (by wr_omega)
    have h1 := assn_flat_split_row p hlen hy
    have hlen_pre : (xs.take (y * B)).length = y * B := by
      rw [List.length_take, hlen, Nat.min_eq_left (Nat.mul_le_mul_right B (by wr_omega))]
    have h2 := assn_flat_split_row p hlen_pre hxy
    have hminX : B ≤ y * B - x * B := by
      have : x * B + B = (x + 1) * B := by ring
      wr_omega
    have hrowX_eq : flatRow (xs.take (y * B)) B x = flatRow xs B x := by
      unfold flatRow
      rw [List.drop_take, List.take_take, Nat.min_eq_left hminX]
    rw [hrowX_eq] at h2
    refine ⟨Assn.list p ((xs.take (y * B)).take (x * B)) *
        Assn.list (p + (x + 1) * B) ((xs.take (y * B)).drop ((x + 1) * B)) *
        Assn.list (p + (y + 1) * B) (xs.drop ((y + 1) * B)), ?_, ?_⟩
    · rw [flatFrameAtom_def, h1, h2]; ac_rfl
    · intro rowY hrowY
      rw [flatFrameAtom_def, assn_flat_set_row p hlen hrowY hy, h2]; ac_rfl
  · have hyxB : (y + 1) * B ≤ x * B := Nat.mul_le_mul_right B (by wr_omega)
    have h1 := assn_flat_split_row p hlen hx
    have hlen_pre : (xs.take (x * B)).length = x * B := by
      rw [List.length_take, hlen, Nat.min_eq_left (Nat.mul_le_mul_right B (by wr_omega))]
    have h2 := assn_flat_split_row p hlen_pre hyx
    have hminY : B ≤ x * B - y * B := by
      have : y * B + B = (y + 1) * B := by ring
      wr_omega
    have hrowY_eq : flatRow (xs.take (x * B)) B y = flatRow xs B y := by
      unfold flatRow
      rw [List.drop_take, List.take_take, Nat.min_eq_left hminY]
    rw [hrowY_eq] at h2
    refine ⟨Assn.list p ((xs.take (x * B)).take (y * B)) *
        Assn.list (p + (y + 1) * B) ((xs.take (x * B)).drop ((y + 1) * B)) *
        Assn.list (p + (x + 1) * B) (xs.drop ((x + 1) * B)), ?_, ?_⟩
    · rw [flatFrameAtom_def, h1, h2]; ac_rfl
    · intro rowY hrowY
      have hset_pre : flatSetRow (xs.take (x * B)) B y rowY = (flatSetRow xs B y rowY).take (x * B) := by
        unfold flatSetRow
        have h1' : (xs.take (x * B)).take (y * B) = xs.take (y * B) := by
          rw [List.take_take, Nat.min_eq_left (Nat.mul_le_mul_right B (by wr_omega))]
        have h2' : (xs.take (y * B) ++ rowY).length = (y + 1) * B := by
          rw [List.length_append, List.length_take, hlen, hrowY,
            Nat.min_eq_left (Nat.mul_le_mul_right B (by wr_omega))]; ring
        have h3' : (xs.take (y * B) ++ rowY).take (x * B) = xs.take (y * B) ++ rowY :=
          List.take_of_length_le (by rw [h2']; exact hyxB)
        rw [h1', List.take_append, h3', h2', List.drop_take, List.take_drop,
          show (y + 1) * B + (x * B - (y + 1) * B) = x * B by wr_omega]
      have hset_drop : (flatSetRow xs B y rowY).drop (x * B) = xs.drop (x * B) := by
        unfold flatSetRow
        have h2' : (xs.take (y * B) ++ rowY).length = (y + 1) * B := by
          rw [List.length_append, List.length_take, hlen, hrowY,
            Nat.min_eq_left (Nat.mul_le_mul_right B (by wr_omega))]; ring
        rw [List.drop_append, List.drop_eq_nil_of_le (by wr_omega), List.nil_append, h2',
          List.drop_drop, show (y + 1) * B + (x * B - (y + 1) * B) = x * B by wr_omega]
      have hset_split := assn_flat_split_row p (flatSetRow_length hlen hrowY hy) hx
      have hset_rowX : flatRow (flatSetRow xs B y rowY) B x = flatRow xs B x := by
        unfold flatRow; rw [hset_drop]
      have hset_tail : (flatSetRow xs B y rowY).drop ((x + 1) * B) = xs.drop ((x + 1) * B) := by
        have : (x + 1) * B = x * B + B := by ring
        rw [this, ← List.drop_drop, hset_drop, List.drop_drop]
      rw [flatFrameAtom_def, hset_split, ← hset_pre, hset_rowX, hset_tail,
        assn_flat_set_row p hlen_pre hrowY hyx]; ac_rfl

set_option maxHeartbeats 800000 in
theorem tdBinAttachOne_meets {ws : ℕ} {prog : Program} {f copyP : ℕ} {Kcopy : ℕ}
    (hp : prog.procs[f]? = some (tdBinAttachOne copyP))
    (hcopy : Meets ws prog copyP ((copySpec ws).withCost fun (xs, _) _ => Kcopy * (xs.length + 1))) :
    Meets ws prog f ((tdBinAttachOneSpec ws).withCost fun d _ => Kcopy * (d.B0 + 1) + 120) := by
  sep_enter d with hu hv hcur hbl hbag hpL hlL hrL halloc hpBL hpBag hpP hpL_ws hpR_ws hpRes hws
  sep_apply (block_two_split_bin pRes)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hcl_get : d.st.cLeft[d.cur]'(by wr_omega) = d.st.cLeft.getD d.cur d.mCap :=
    (List.getD_eq_getElem _ d.mCap (by wr_omega)).symm
  sep_step -- cl := mem[pCLeft + cur]
  subst hcl; rw [hcl_get]
  sep_step -- if cl == mCap
  · have heq : d.st.cLeft.getD d.cur d.mCap = d.mCap := hcond
    sep_step -- mem[pCLeft + cur] := v
    sep_step -- mem[pCPar + v] := cur
    sep_step -- mem[pRes] := cur
    sep_step -- mem[pRes + 1] := nextId
    have hmod : binAttachOne d.u d.mCap d.B0 d.v d.rem d.cur d.st =
        (d.cur, { d.st with cLeft := d.st.cLeft.set d.cur d.v, cPar := d.st.cPar.set d.v d.cur }) := by
      unfold binAttachOne; rw [if_pos heq]
    rw [hmod]
    sep_step -- return 0
  · have hne : d.st.cLeft.getD d.cur d.mCap ≠ d.mCap := hcond
    sep_step -- if rem == 1
    · have hrem1 : d.rem = 1 := hcond_1
      sep_step -- mem[pCRight + cur] := v
      sep_step -- mem[pCPar + v] := cur
      sep_step -- mem[pRes] := cur
      sep_step -- mem[pRes + 1] := nextId
      have hmod : binAttachOne d.u d.mCap d.B0 d.v d.rem d.cur d.st =
          (d.cur, { d.st with cRight := d.st.cRight.set d.cur d.v, cPar := d.st.cPar.set d.v d.cur }) := by
        unfold binAttachOne; rw [if_neg hne, if_pos hrem1]
      rw [hmod]
      sep_step -- return 0
    · have hrem_ne1 : d.rem ≠ 1 := hcond_1
      obtain ⟨hz_lt, huz_ne⟩ := halloc hne hrem_ne1
      have hbl_get : d.st.topBL[d.u]'(by wr_omega) = d.st.topBL.getD d.u 0 :=
        (List.getD_eq_getElem _ 0 (by wr_omega)).symm
      have huB_ws : d.u * d.B0 < 2 ^ ws := by
        have : d.u * d.B0 ≤ d.mCap * d.B0 := Nat.mul_le_mul_right d.B0 (by wr_omega); wr_omega
      have hzB_ws : d.st.nextId * d.B0 < 2 ^ ws := by
        have : d.st.nextId * d.B0 ≤ d.mCap * d.B0 := Nat.mul_le_mul_right d.B0 (by wr_omega); wr_omega
      have hpBag_u : pTopBag + d.u * d.B0 < 2 ^ ws := by
        have : d.u * d.B0 ≤ d.mCap * d.B0 := Nat.mul_le_mul_right d.B0 (by wr_omega); wr_omega
      have hpBag_z : pTopBag + d.st.nextId * d.B0 < 2 ^ ws := by
        have : d.st.nextId * d.B0 ≤ d.mCap * d.B0 := Nat.mul_le_mul_right d.B0 (by wr_omega); wr_omega
      have hrowU_len : (flatRow d.st.topBag d.B0 d.u).length = d.B0 := by
        unfold flatRow; rw [List.length_take, List.length_drop, hbag]
        have : (d.u + 1) * d.B0 ≤ d.mCap * d.B0 := Nat.mul_le_mul_right d.B0 (by wr_omega)
        have : d.u * d.B0 + d.B0 = (d.u + 1) * d.B0 := by ring
        wr_omega
      have hrowZ_len : (flatRow d.st.topBag d.B0 d.st.nextId).length = d.B0 := by
        unfold flatRow; rw [List.length_take, List.length_drop, hbag]
        have : (d.st.nextId + 1) * d.B0 ≤ d.mCap * d.B0 := Nat.mul_le_mul_right d.B0 (by wr_omega)
        have : d.st.nextId * d.B0 + d.B0 = (d.st.nextId + 1) * d.B0 := by ring
        wr_omega
      obtain ⟨Aframe, hsplit, hjoin⟩ := assn_flat_split_two_rows pTopBag hbag hu hz_lt huz_ne
      sep_step -- z := nextId
      subst hz
      sep_step -- blU := mem[pTopBL + u]
      subst hblU; rw [hbl_get]
      sep_step -- mem[pTopBL + z] := blU
      sep_apply hsplit
      sep_step from (flatRow d.st.topBag d.B0 d.u, flatRow d.st.topBag d.B0 d.st.nextId)
      sep_apply (hjoin (flatRow d.st.topBag d.B0 d.u) hrowU_len)
      sep_step -- mem[pCRight + cur] := z
      sep_step -- mem[pCPar + z] := cur
      sep_step -- mem[pCLeft + z] := v
      sep_step -- mem[pCPar + v] := z
      sep_step -- mem[pRes] := z
      sep_step -- mem[pRes + 1] := z + 1
      have hmod : binAttachOne d.u d.mCap d.B0 d.v d.rem d.cur d.st =
          (d.st.nextId, {
            topBL := d.st.topBL.set d.st.nextId (d.st.topBL.getD d.u 0)
            topBag := flatSetRow d.st.topBag d.B0 d.st.nextId (flatRow d.st.topBag d.B0 d.u)
            cPar := (d.st.cPar.set d.st.nextId d.cur).set d.v d.st.nextId
            cLeft := d.st.cLeft.set d.st.nextId d.v
            cRight := d.st.cRight.set d.cur d.st.nextId
            nextId := d.st.nextId + 1 }) := by
        unfold binAttachOne; rw [if_neg hne, if_neg hrem_ne1]
      rw [hmod]
      sep_step -- return 0
      rw [hrowU_len]; push_cast; wr_omega

/-- Binarizes all children of node `u` in the BFS-rooted tree `(pOff, pAdj, pDist)`, returning
the updated `nextId`. -/
wram_def tdBinarizeNode (cntP attachP : ℕ)
    (u, pOff, pAdj, pDist, pTopBL, pTopBag, pCPar, pCLeft, pCRight, mCap, B0, nextId0, pRes) {
  rem := cntP(pOff, pAdj, pDist, u)
  cur := u
  nextId := nextId0
  du := mem[pDist + u]
  p := mem[pOff + u]
  pEnd := mem[pOff + u + 1]
  while p < pEnd {
    v := mem[pAdj + p]
    dv := mem[pDist + v]
    if du < dv {
      _r := attachP(u, v, rem, cur, pTopBL, pTopBag, pCPar, pCLeft, pCRight, mCap, B0, nextId, pRes)
      cur := mem[pRes]
      nextId := mem[pRes + 1]
      rem := rem - 1
    }
    p := p + 1
  }
  return nextId
}

structure BinNodeIn where
  K : ℕ
  G : ℕ → List ℕ
  dist : List ℕ
  u : ℕ
  mCap : ℕ
  B0 : ℕ
  st : BinTreeState

def tdBinarizeNodeSpec (ws : ℕ) : Spec BinNodeIn where
  pre := fun d args =>
    ⨆ (pOff : ℕ) (pAdj : ℕ) (pDist : ℕ) (pTopBL : ℕ) (pTopBag : ℕ)
      (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (pRes : ℕ),
      ⌜args = [d.u, pOff, pAdj, pDist, pTopBL, pTopBag, pCPar, pCLeft, pCRight,
          d.mCap, d.B0, d.st.nextId, pRes] ∧
        d.u < d.K ∧ d.K ≤ d.st.nextId ∧ d.st.nextId + (d.G d.u).length ≤ d.mCap ∧
        d.dist.length = d.K ∧ (∀ v ∈ d.G d.u, v < d.K) ∧
        d.st.topBL.length = d.mCap ∧ d.st.topBag.length = d.mCap * d.B0 ∧
        d.st.cPar.length = d.mCap ∧ d.st.cLeft.length = d.mCap ∧ d.st.cRight.length = d.mCap ∧
        pOff + d.K + 1 < 2 ^ ws ∧ pAdj + start d.G d.K < 2 ^ ws ∧ pDist + d.K < 2 ^ ws ∧
        pTopBL + d.mCap < 2 ^ ws ∧ pTopBag + d.mCap * d.B0 < 2 ^ ws ∧
        pCPar + d.mCap < 2 ^ ws ∧ pCLeft + d.mCap < 2 ^ ws ∧ pCRight + d.mCap < 2 ^ ws ∧
        pRes + 2 < 2 ^ ws ∧
        start d.G d.K + d.mCap * d.B0 + d.mCap + d.B0 + 64 < 2 ^ ws⌝ *
      Assn.adj pOff pAdj d.K d.G * Assn.list pDist d.dist *
      Assn.list pTopBL d.st.topBL * Assn.list pTopBag d.st.topBag *
      Assn.list pCPar d.st.cPar * Assn.list pCLeft d.st.cLeft * Assn.list pCRight d.st.cRight *
      Assn.block pRes 2
  post := fun d args nextIdOut =>
    ⨆ (pOff : ℕ) (pAdj : ℕ) (pDist : ℕ) (pTopBL : ℕ) (pTopBag : ℕ)
      (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (pRes : ℕ),
      let st' := binNodeModel d.G d.dist d.u d.mCap d.B0 d.st
      ⌜args = [d.u, pOff, pAdj, pDist, pTopBL, pTopBag, pCPar, pCLeft, pCRight,
          d.mCap, d.B0, d.st.nextId, pRes] ∧ nextIdOut = st'.nextId⌝ *
      Assn.adj pOff pAdj d.K d.G * Assn.list pDist d.dist *
      Assn.list pTopBL st'.topBL * Assn.list pTopBag st'.topBag *
      Assn.list pCPar st'.cPar * Assn.list pCLeft st'.cLeft * Assn.list pCRight st'.cRight *
      Assn.block pRes 2

private lemma list_two_to_block (p a b : ℕ) :
    Assn.list p [a, b] ≤ Assn.block p 2 := by
  rw [block_two_split_bin]
  exact le_trans (le_iSup (fun b' => Assn.list p [a, b']) b)
    (le_iSup (fun a' => ⨆ b', Assn.list p [a', b']) a)

private lemma binNodeFold_inv {K mCap B0 u : ℕ} {G : ℕ → List ℕ} {dist : List ℕ}
    {st0 : BinTreeState}
    (hu : u < K) (hK_le : K ≤ st0.nextId) (hcap : st0.nextId + (G u).length ≤ mCap)
    (hbl : st0.topBL.length = mCap) (hbag : st0.topBag.length = mCap * B0)
    (hp : st0.cPar.length = mCap) (hl : st0.cLeft.length = mCap) (hr : st0.cRight.length = mCap)
    (k : ℕ) (hk : k ≤ (G u).length) :
    let res := binNodeFold G dist u mCap B0 k (treeChildren G dist u).length u st0
    res.2.1 < mCap ∧ st0.nextId ≤ res.2.2.nextId ∧ res.2.2.nextId ≤ st0.nextId + k ∧
    res.2.2.topBL.length = mCap ∧ res.2.2.topBag.length = mCap * B0 ∧
    res.2.2.cPar.length = mCap ∧ res.2.2.cLeft.length = mCap ∧ res.2.2.cRight.length = mCap := by
  induction k with
  | zero =>
    simp only [binNodeFold]
    exact ⟨by wr_omega, le_rfl, le_rfl, hbl, hbag, hp, hl, hr⟩
  | succ k' ih =>
    obtain ⟨hcur', hlo', hhi', hbl', hbag', hp', hl', hr'⟩ := ih (by wr_omega)
    dsimp only [binNodeFold]
    wr_set prev := binNodeFold G dist u mCap B0 k' (treeChildren G dist u).length u st0
    split_ifs
    · have hz_lt : prev.2.2.nextId < mCap := by wr_omega
      have hlen := binAttachOne_lengths (u := u) (v := (G u).getD k' 0) (rem := prev.1) (cur := prev.2.1)
        hbl' hbag' hp' hl' hr' (by wr_omega) hz_lt
      dsimp only at hlen
      have hcur_lt : (binAttachOne u mCap B0 ((G u).getD k' 0) prev.1 prev.2.1 prev.2.2).1 < mCap := by
        unfold binAttachOne; split_ifs <;> wr_omega
      have hlo_next : prev.2.2.nextId ≤ (binAttachOne u mCap B0 ((G u).getD k' 0) prev.1 prev.2.1 prev.2.2).2.nextId := by
        unfold binAttachOne; split_ifs <;> dsimp only <;> wr_omega
      have hhi_next : (binAttachOne u mCap B0 ((G u).getD k' 0) prev.1 prev.2.1 prev.2.2).2.nextId ≤ prev.2.2.nextId + 1 :=
        hlen.2.2.2.2.2
      exact ⟨hcur_lt, le_trans hlo' hlo_next, le_trans hhi_next (by wr_omega),
        hlen.1, hlen.2.1, hlen.2.2.1, hlen.2.2.2.1, hlen.2.2.2.2.1⟩
    · exact ⟨hcur', hlo', le_trans hhi' (Nat.le_succ _), hbl', hbag', hp', hl', hr'⟩

private irreducible_def BinNodeInv (d : BinNodeIn) (r rem cur : ℕ) (st : BinTreeState) : Prop :=
  r ≤ (d.G d.u).length ∧
  (rem, cur, st) = binNodeFold d.G d.dist d.u d.mCap d.B0 r (treeChildren d.G d.dist d.u).length d.u d.st

set_option maxHeartbeats 1000000 in
theorem tdBinarizeNode_meets {ws : ℕ} {prog : Program} {f cntP attachP : ℕ} {Kcnt Katt : ℕ}
    (hp : prog.procs[f]? = some (tdBinarizeNode cntP attachP))
    (hcnt : Meets ws prog cntP ((tdCountChildrenSpec ws).withCost fun d _ => Kcnt * ((d.G d.u).length + 1)))
    (hatt : Meets ws prog attachP ((tdBinAttachOneSpec ws).withCost fun d _ => Katt * (d.B0 + 1))) :
    Meets ws prog f ((tdBinarizeNodeSpec ws).withCost fun d _ =>
      (Kcnt + Katt + 80) * ((d.G d.u).length * (d.B0 + 1) + 1)) := by
  sep_enter d with hu hK_le hcap hdlen hG_lt hbl hbag hpL hlL hrL hpO hpA hpD hpBL hpBag hpP hpL_ws hpR_ws hpRes hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hoff_len : (offsets d.K d.G).length = d.K + 1 := length_offsets d.K d.G
  have hstart_le : start d.G (d.u + 1) ≤ start d.G d.K := start_mono d.G (by wr_omega)
  have hstart_succ : start d.G (d.u + 1) = start d.G d.u + (d.G d.u).length := start_succ d.G d.u
  have hdu_get : d.dist[d.u]'(by wr_omega) = d.dist.getD d.u 0 :=
    (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  have hoff_u : (offsets d.K d.G)[d.u]'(by rw [length_offsets]; wr_omega) = start d.G d.u := by
    rw [← List.getD_eq_getElem _ 0 (by rw [length_offsets]; wr_omega)]; exact offsets_getD d.G (by wr_omega)
  have hoff_u1 : (offsets d.K d.G)[d.u + 1]'(by rw [length_offsets]; wr_omega) = start d.G (d.u + 1) := by
    rw [← List.getD_eq_getElem _ 0 (by rw [length_offsets]; wr_omega)]; exact offsets_getD d.G (by wr_omega)
  have hcredit_init : (Kcnt + Katt + 80) * ((d.G d.u).length * (d.B0 + 1) + 1) ≥
      Kcnt * ((d.G d.u).length + 1) + (Katt * (d.B0 + 1) + 60) * (d.G d.u).length + 50 := by
    have h1 : (d.G d.u).length * (d.B0 + 1) ≥ (d.G d.u).length := Nat.le_mul_of_pos_right _ (by wr_omega)
    wr_nlinarith
  sep_step from (⟨d.K, d.G, d.dist, d.u⟩ : CountChildrenIn)
  subst hrem
  unfold Assn.adj
  sep_step -- cur := u
  sep_step -- nextId := nextId0
  sep_step -- du := mem[pDist + u]
  subst hdu; rw [hdu_get]
  sep_step -- p := mem[pOff + u]
  subst hp_1; rw [hoff_u]
  sep_step -- pEnd := mem[pOff + u + 1]
  subst hpEnd; rw [hoff_u1]
  sep_while (fun st : ℕ × ℕ × ℕ × BinTreeState × ℕ × ℕ × ℕ =>
    (⟨[d.u, pOff, pAdj, pDist, pTopBL, pTopBag, pCPar, pCLeft, pCRight, d.mCap, d.B0,
        d.st.nextId, pRes, st.2.1, st.2.2.1, st.2.2.2.1.nextId, d.dist.getD d.u 0,
        st.1, start d.G (d.u + 1), st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      start d.G d.u ≤ st.1 ∧ BinNodeInv d (st.1 - start d.G d.u) st.2.1 st.2.2.1 st.2.2.2.1,
      (Katt * (d.B0 + 1) + 60) * (start d.G (d.u + 1) - st.1) + 15,
      [Assn.list pOff (offsets d.K d.G), Assn.list pAdj (targets d.K d.G), Assn.list pDist d.dist,
       Assn.list pTopBL st.2.2.2.1.topBL, Assn.list pTopBag st.2.2.2.1.topBag,
       Assn.list pCPar st.2.2.2.1.cPar, Assn.list pCLeft st.2.2.2.1.cLeft,
       Assn.list pCRight st.2.2.2.1.cRight, Assn.block pRes 2]⟩ : SInv))
    (fun st => start d.G (d.u + 1) - st.1)
    from (start d.G d.u, (treeChildren d.G d.dist d.u).length, d.u, d.st, 0, 0, 0)
    with ⟨pCur, rem, cur, st', v0, dv0, r0⟩
  · rw [BinNodeInv_def] at hinv_1
    rcases hinv_1 with ⟨hr_le, hfold⟩
    wr_set r := pCur - start d.G d.u
    have hpCur_eq : pCur = start d.G d.u + r := by wr_omega
    have hr_lt : r < (d.G d.u).length := by wr_omega
    have hprops := binNodeFold_inv (dist := d.dist) hu hK_le hcap hbl hbag hpL hlL hrL r hr_le
    dsimp only at hprops
    rw [← hfold] at hprops
    dsimp only at hprops
    rcases hprops with ⟨hcur_lt, hlo_next, hhi_next, hbl', hbag', hpL', hlL', hrL'⟩
    have hp_lt_tgt : pCur < (targets d.K d.G).length := by
      rw [length_targets]; wr_omega
    have hv_get : (targets d.K d.G)[pCur]'hp_lt_tgt = (d.G d.u).getD r 0 := by
      rw [← List.getD_eq_getElem _ 0 hp_lt_tgt, hpCur_eq, targets_getD hu hr_lt]
    have hv_K : (d.G d.u).getD r 0 < d.K := by
      rw [List.getD_eq_getElem _ 0 hr_lt]; exact hG_lt _ (List.getElem_mem hr_lt)
    have hdv_get : d.dist[(d.G d.u).getD r 0]'(by wr_omega) = d.dist.getD ((d.G d.u).getD r 0) 0 :=
      (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hpA_p : pAdj + pCur < 2 ^ ws := by wr_omega
    have hpD_v : pDist + (d.G d.u).getD r 0 < 2 ^ ws := by wr_omega
    have hpRes_1 : pRes + 1 < 2 ^ ws := by wr_omega
    have hnext_lt : st'.nextId < d.mCap := by wr_omega
    have hr1_eq : pCur + 1 - start d.G d.u = r + 1 := by wr_omega
    have hrem_nn : (0 : ℤ) ≤ (↑Katt * (↑d.B0 + 1) + 60) * ↑(start d.G (d.u + 1) - (pCur + 1)) := by
      positivity
    sep_step -- v := mem[pAdj + p]
    subst hv; rw [hv_get]
    sep_step -- dv := mem[pDist + v]
    subst hdv; rw [hdv_get]
    sep_step -- if du < dv
    · have hlt : d.dist.getD d.u 0 < d.dist.getD ((d.G d.u).getD r 0) 0 := hcond_1
      have hres_next : binNodeFold d.G d.dist d.u d.mCap d.B0 (r + 1) (treeChildren d.G d.dist d.u).length d.u d.st =
          let res := binAttachOne d.u d.mCap d.B0 ((d.G d.u).getD r 0) rem cur st'
          (rem - 1, res.1, res.2) := by
        dsimp only [binNodeFold]; rw [← hfold]; simp only [hlt, ↓reduceIte]
      sep_step -- seq_assoc
      sep_step from (⟨d.u, (d.G d.u).getD r 0, rem, cur, d.mCap, d.B0, st'⟩ : BinAttachOneIn)
      sep_step -- seq_assoc
      sep_step -- cur := mem[pRes]
      subst hcur_1
      sep_step -- seq_assoc
      sep_step -- nextId := mem[pRes + 1]
      subst hnextId
      sep_apply (list_two_to_block pRes
        (binAttachOne d.u d.mCap d.B0 ((d.G d.u).getD r 0) rem cur st').1
        (binAttachOne d.u d.mCap d.B0 ((d.G d.u).getD r 0) rem cur st').2.nextId)
      sep_step -- rem := rem - 1
      have hinv' : start d.G d.u ≤ pCur + 1 ∧
          BinNodeInv d (pCur + 1 - start d.G d.u) (rem - 1)
            (binAttachOne d.u d.mCap d.B0 ((d.G d.u).getD r 0) rem cur st').1
            (binAttachOne d.u d.mCap d.B0 ((d.G d.u).getD r 0) rem cur st').2 := by
        refine ⟨by wr_omega, ?_⟩
        rw [hr1_eq, BinNodeInv_def]; exact ⟨by wr_omega, hres_next.symm⟩
      sep_step -- p := p + 1
      exact hinv'.2
    · have hge : ¬ d.dist.getD d.u 0 < d.dist.getD ((d.G d.u).getD r 0) 0 := by wr_omega
      have hres_next : binNodeFold d.G d.dist d.u d.mCap d.B0 (r + 1) (treeChildren d.G d.dist d.u).length d.u d.st =
          (rem, cur, st') := by
        dsimp only [binNodeFold]; rw [← hfold]; simp only [hge, ↓reduceIte]
      sep_step -- skip
      have hinv' : start d.G d.u ≤ pCur + 1 ∧
          BinNodeInv d (pCur + 1 - start d.G d.u) rem cur st' := by
        refine ⟨by wr_omega, ?_⟩
        rw [hr1_eq, BinNodeInv_def]; exact ⟨by wr_omega, hres_next.symm⟩
      sep_step -- p := p + 1
      exact hinv'.2
  · rw [BinNodeInv_def] at hinv_1
    rcases hinv_1 with ⟨hr_le, hfold⟩
    have hpCur_end : pCur = start d.G (d.u + 1) := by wr_omega
    have hr_eq : pCur - start d.G d.u = (d.G d.u).length := by wr_omega
    rw [hr_eq] at hfold
    have hst_eq : st' = binNodeModel d.G d.dist d.u d.mCap d.B0 d.st := by
      unfold binNodeModel; rw [← hfold]
    subst hst_eq
    sep_step -- return nextId
  · have hsub0 : (start d.G (d.u + 1) : ℤ) - (start d.G d.u : ℤ) = ((d.G d.u).length : ℤ) := by
      have : start d.G (d.u + 1) = start d.G d.u + (d.G d.u).length := hstart_succ
      wr_omega
    rw [hsub0]
    have hZ : ((Kcnt : ℕ) * ((d.G d.u).length + 1) +
      ((Katt * (d.B0 + 1) + 60) * (d.G d.u).length + 15) + 33 : ℤ) ≤
      ((Kcnt + Katt + 80) * ((d.G d.u).length * (d.B0 + 1) + 1) : ℕ) := by
      have := hcredit_init; exact_mod_cast (by wr_omega : Kcnt * ((d.G d.u).length + 1) +
        ((Katt * (d.B0 + 1) + 60) * (d.G d.u).length + 15) + 33 ≤
        (Kcnt + Katt + 80) * ((d.G d.u).length * (d.B0 + 1) + 1))
    push_cast at hZ ⊢; wr_linarith
  · rw [Nat.sub_self, BinNodeInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-- Binarizes all nodes `u = 0 .. K - 1` of the BFS-rooted tree, returning total node count `mBin`. -/
wram_def tdBinarizeTree (nodeP : ℕ)
    (K, pOff, pAdj, pDist, pTopBL, pTopBag, pCPar, pCLeft, pCRight, mCap, B0, pRes) {
  nextId := K
  u := 0
  while u < K {
    nextId := nodeP(u, pOff, pAdj, pDist, pTopBL, pTopBag, pCPar, pCLeft, pCRight, mCap, B0, nextId, pRes)
    u := u + 1
  }
  return nextId
}

structure BinTreeIn where
  K : ℕ
  G : ℕ → List ℕ
  dist : List ℕ
  mCap : ℕ
  B0 : ℕ
  st0 : BinTreeState

def tdBinarizeTreeSpec (ws : ℕ) : Spec BinTreeIn where
  pre := fun d args =>
    ⨆ (pOff : ℕ) (pAdj : ℕ) (pDist : ℕ) (pTopBL : ℕ) (pTopBag : ℕ)
      (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (pRes : ℕ),
      ⌜args = [d.K, pOff, pAdj, pDist, pTopBL, pTopBag, pCPar, pCLeft, pCRight, d.mCap, d.B0, pRes] ∧
        d.st0.nextId = d.K ∧ d.K + start d.G d.K ≤ d.mCap ∧
        d.dist.length = d.K ∧ (∀ u < d.K, ∀ v ∈ d.G u, v < d.K) ∧
        d.st0.topBL.length = d.mCap ∧ d.st0.topBag.length = d.mCap * d.B0 ∧
        d.st0.cPar.length = d.mCap ∧ d.st0.cLeft.length = d.mCap ∧ d.st0.cRight.length = d.mCap ∧
        pOff + d.K + 1 < 2 ^ ws ∧ pAdj + start d.G d.K < 2 ^ ws ∧ pDist + d.K < 2 ^ ws ∧
        pTopBL + d.mCap < 2 ^ ws ∧ pTopBag + d.mCap * d.B0 < 2 ^ ws ∧
        pCPar + d.mCap < 2 ^ ws ∧ pCLeft + d.mCap < 2 ^ ws ∧ pCRight + d.mCap < 2 ^ ws ∧
        pRes + 2 < 2 ^ ws ∧
        start d.G d.K + d.mCap * d.B0 + d.mCap + d.B0 + 64 < 2 ^ ws⌝ *
      Assn.adj pOff pAdj d.K d.G * Assn.list pDist d.dist *
      Assn.list pTopBL d.st0.topBL * Assn.list pTopBag d.st0.topBag *
      Assn.list pCPar d.st0.cPar * Assn.list pCLeft d.st0.cLeft * Assn.list pCRight d.st0.cRight *
      Assn.block pRes 2
  post := fun d args mBin =>
    ⨆ (pOff : ℕ) (pAdj : ℕ) (pDist : ℕ) (pTopBL : ℕ) (pTopBag : ℕ)
      (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (pRes : ℕ),
      let st' := binTreeModel d.G d.dist d.mCap d.B0 d.st0 d.K
      ⌜args = [d.K, pOff, pAdj, pDist, pTopBL, pTopBag, pCPar, pCLeft, pCRight, d.mCap, d.B0, pRes] ∧
        mBin = st'.nextId⌝ *
      Assn.adj pOff pAdj d.K d.G * Assn.list pDist d.dist *
      Assn.list pTopBL st'.topBL * Assn.list pTopBag st'.topBag *
      Assn.list pCPar st'.cPar * Assn.list pCLeft st'.cLeft * Assn.list pCRight st'.cRight *
      Assn.block pRes 2

private lemma binTreeModel_inv {K mCap B0 : ℕ} {G : ℕ → List ℕ} {dist : List ℕ}
    {st0 : BinTreeState}
    (hnext0 : st0.nextId = K) (hcap : K + start G K ≤ mCap)
    (hbl : st0.topBL.length = mCap) (hbag : st0.topBag.length = mCap * B0)
    (hp : st0.cPar.length = mCap) (hl : st0.cLeft.length = mCap) (hr : st0.cRight.length = mCap)
    (u : ℕ) (hu : u ≤ K) :
    let st := binTreeModel G dist mCap B0 st0 u
    K ≤ st.nextId ∧ st.nextId ≤ K + start G u ∧
    st.topBL.length = mCap ∧ st.topBag.length = mCap * B0 ∧
    st.cPar.length = mCap ∧ st.cLeft.length = mCap ∧ st.cRight.length = mCap := by
  induction u with
  | zero =>
    simp only [binTreeModel, start_zero, Nat.add_zero]
    exact ⟨by wr_omega, by wr_omega, hbl, hbag, hp, hl, hr⟩
  | succ u' ih =>
    obtain ⟨hlo, hhi, hbl', hbag', hp', hl', hr'⟩ := ih (by wr_omega)
    have hsucc : start G (u' + 1) = start G u' + (G u').length := start_succ G u'
    have hle_K : start G (u' + 1) ≤ start G K := start_mono G (by wr_omega)
    have hfold := binNodeFold_inv (dist := dist) (by wr_omega : u' < K) hlo (by wr_omega) hbl' hbag' hp' hl' hr'
      (G u').length le_rfl
    dsimp only [binTreeModel, binNodeModel]
    exact ⟨by wr_omega, by wr_omega, hfold.2.2.2.1, hfold.2.2.2.2.1,
      hfold.2.2.2.2.2.1, hfold.2.2.2.2.2.2.1, hfold.2.2.2.2.2.2.2⟩

private irreducible_def BinTreeInv (d : BinTreeIn) (u : ℕ) (st : BinTreeState) : Prop :=
  u ≤ d.K ∧ st = binTreeModel d.G d.dist d.mCap d.B0 d.st0 u

set_option maxHeartbeats 900000 in
theorem tdBinarizeTree_meets {ws : ℕ} {prog : Program} {f nodeP : ℕ} {Knode : ℕ}
    (hp : prog.procs[f]? = some (tdBinarizeTree nodeP))
    (hnode : Meets ws prog nodeP ((tdBinarizeNodeSpec ws).withCost fun d _ =>
      Knode * ((d.G d.u).length * (d.B0 + 1) + 1))) :
    Meets ws prog f ((tdBinarizeTreeSpec ws).withCost fun d _ =>
      (Knode + 60) * (start d.G d.K * (d.B0 + 1) + d.K + 1)) := by
  sep_enter d with hnext0 hcap hdlen hG_lt hbl hbag hpL hlL hrL hpO hpA hpD hpBL hpBag hpP hpL_ws hpR_ws hpRes hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  sep_step -- nextId := K
  sep_step -- u := 0
  sep_while (fun st : ℕ × BinTreeState =>
    (⟨[d.K, pOff, pAdj, pDist, pTopBL, pTopBag, pCPar, pCLeft, pCRight, d.mCap, d.B0, pRes,
        st.2.nextId, st.1],
      BinTreeInv d st.1 st.2,
      (Knode + 60) * ((start d.G d.K - start d.G st.1) * (d.B0 + 1) + (d.K - st.1)) + 20,
      [Assn.adj pOff pAdj d.K d.G, Assn.list pDist d.dist,
       Assn.list pTopBL st.2.topBL, Assn.list pTopBag st.2.topBag,
       Assn.list pCPar st.2.cPar, Assn.list pCLeft st.2.cLeft, Assn.list pCRight st.2.cRight,
       Assn.block pRes 2]⟩ : SInv))
    (fun st => d.K - st.1)
    from (0, d.st0)
    with ⟨u, st'⟩
  · rw [BinTreeInv_def] at hinv
    rcases hinv with ⟨hu_le, hst_eq⟩
    have hu_lt : u < d.K := hcond
    have hprops := binTreeModel_inv (dist := d.dist) hnext0 hcap hbl hbag hpL hlL hrL u hu_le
    rw [← hst_eq] at hprops
    rcases hprops with ⟨hlo, hhi, hbl', hbag', hpL', hlL', hrL'⟩
    have hsucc : start d.G (u + 1) = start d.G u + (d.G u).length := start_succ d.G u
    have hmono1 : start d.G (u + 1) ≤ start d.G d.K := start_mono d.G (by wr_omega)
    have hmono0 : start d.G u ≤ start d.G d.K := start_mono d.G (by wr_omega)
    have hstep_st : binTreeModel d.G d.dist d.mCap d.B0 d.st0 (u + 1) =
        binNodeModel d.G d.dist u d.mCap d.B0 st' := by
      rw [hst_eq]; rfl
    have hGu_lt : ∀ v ∈ d.G u, v < d.K := hG_lt u hu_lt
    sep_step from (⟨d.K, d.G, d.dist, u, d.mCap, d.B0, st'⟩ : BinNodeIn)
    subst hnextId
    sep_step -- u := u + 1
    have hsub_sZ : (start d.G d.K : ℤ) - (start d.G u : ℤ) =
        ((d.G u).length : ℤ) + ((start d.G d.K : ℤ) - (start d.G (u + 1) : ℤ)) := by wr_omega
    have hsub_kZ : (d.K : ℤ) - (u : ℤ) = 1 + ((d.K : ℤ) - ((u + 1 : ℕ) : ℤ)) := by push_cast; wr_omega
    have hnn : (0 : ℤ) ≤ ↑(d.G u).length * (↑d.B0 + 1) := by positivity
    rw [hsub_sZ, hsub_kZ]
    push_cast; wr_linarith
  · rw [BinTreeInv_def] at hinv
    rcases hinv with ⟨hu_le, hst_eq⟩
    have hu_eq : u = d.K := by wr_omega
    subst hu_eq; subst hst_eq
    sep_step -- return nextId
  · rw [BinTreeInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-- Deterministic Word-RAM module for tree binarization (`tdBinarizeMod`). -/
def tdBinarizeMod : Module String :=
  ⟨[
    ("tdBinAttachOne", fun i => tdBinAttachOne (i "copy")),
    ("tdBinarizeNode", fun i => tdBinarizeNode (i "tdCountChildren") (i "tdBinAttachOne")),
    ("tdBinarizeTree", fun i => tdBinarizeTree (i "tdBinarizeNode"))
  ]⟩

theorem tdBinarizeMod_noRand : tdBinarizeMod.NoRand := by
  wram_no_rand

end WramTDBinarize

end MinorDecomp.Dyn

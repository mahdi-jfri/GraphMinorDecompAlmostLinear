module

public import MinorDecomp.Nest.Lemma108In107Prog
public import MinorDecomp.Nest.Lemma108SubTx
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The input of Lemma 10.7 as words (a step of `splitEntry`)

This file writes the words `Lemma107PlanarInput.enc` of the input that the split hands to
Lemma 10.7 (`SplitInput.PlanarChoice.in107_enc`): seven parts after a header of nine words. The
first part, the words of the cylinder with its radial paths read from the shift on, is written by
piece S3 before, and this program copies it. The other parts come from the words of `Q`, of the
matching `π`, of the group and of the guards.

* `l108In107Words`: the seven parts as words.
* `l108In107W`, `l108In107W_meets`: the program and its time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## The words -/

/-- The input of `l108In107W`: the paths `Ps` of `Q`, the words `πw` of the matching, the group
`sw`, the guards `gw`, the words `cyl` of the rotated cylinder, the number `t` of radial paths and
the number `x` of legs. -/
structure L108In107Idx where
  Ps : List Path
  πw : List ℕ
  sw : List ℕ
  gw : List ℕ
  cyl : List ℕ
  t : ℕ
  x : ℕ

namespace L108In107Idx

variable (J : L108In107Idx)

/-- The words of the group as a transaction. -/
abbrev txL : List ℕ := (Transaction.mk (l108Sub J.Ps J.sw)).encode

/-- The words of the guards as a transaction. -/
abbrev txG : List ℕ := (Transaction.mk (l108Sub J.Ps J.gw)).encode

/-- The radial path pairs of the guards. -/
abbrev gp : List ℕ := l108GPairW J.πw J.gw J.t (J.sw.getD 0 0)

/-- The chosen gap radial paths of gap `o`. -/
abbrev gap (o : ℕ) : List ℕ := l108GapW J.πw J.sw J.gw J.t J.x J.sw.length o

/-- The seven parts of the input of Lemma 10.7. -/
def parts : List (List ℕ) :=
  [J.cyl, J.txL, J.txG, J.gp, l108BlkW J.πw J.sw J.t J.sw.length, J.gap 0, J.gap 1]

/-- The words of the input of Lemma 10.7. -/
def words : List ℕ := encParts J.parts

/-- The free words that `l108In107W` needs for its output: the header, the parts before the gaps,
and `t` words for each gap. -/
def room : ℕ :=
  9 + (J.cyl.length + (J.txL.length + (J.txG.length + (2 * J.gw.length +
    (2 * J.sw.length + (J.t + J.t))))))

end L108In107Idx

/-- Seven parts as words: the header, then the parts. -/
theorem l108_encParts7 (a b c d e f g : List ℕ) :
    encParts [a, b, c, d, e, f, g] =
      [7, 9, 9 + a.length, 9 + a.length + b.length, 9 + a.length + b.length + c.length,
        9 + a.length + b.length + c.length + d.length,
        9 + a.length + b.length + c.length + d.length + e.length,
        9 + a.length + b.length + c.length + d.length + e.length + f.length,
        9 + a.length + b.length + c.length + d.length + e.length + f.length + g.length] ++
      (a ++ (b ++ (c ++ (d ++ (e ++ (f ++ g)))))) := by
  simp [encParts, partStarts]

/-! ## The program -/

/-- Write the input of Lemma 10.7 at `dst`: copy the cylinder words, write the group and the
guards as transactions, the radial path pairs of the guards, the block radial paths and the two
gaps, and then the header. Return the number of words. The `|Q| + 1 + t` words at `sc` are scratch.
-/
wram_def l108In107W (copyP offP subP gpairP blkP gapP : ℕ)
    (cP, cl, qP, u, pw, swP, r, gwP, nG, t, x, sc, dst) {
  mk := sc + u + 1
  h := t / 2
  s0 := mem[swP]
  p0 := dst + 9
  z := copyP(cP, p0, cl)
  p1 := p0 + cl
  z := offP(qP, u, sc)
  l1 := subP(qP, sc, swP, r, p1)
  p2 := p1 + l1
  l2 := subP(qP, sc, gwP, nG, p2)
  p3 := p2 + l2
  z := gpairP(pw, gwP, nG, t, h, s0, p3)
  n2 := nG + nG
  p4 := p3 + n2
  z := blkP(pw, swP, h, r, p4)
  p5 := p4 + r + r
  a := mem[swP + r - 1]
  lo := a - s0
  b := mem[pw + a]
  hi := h + b - s0
  sh := x + s0
  rb := h - x - sh
  bb := h - sh
  l5 := gapP(mk, t, lo, hi, rb, bb, x, p3, n2, p5)
  p6 := p5 + l5
  b := mem[pw + s0]
  lo := h + b - s0
  rb := t - sh
  bb := t - x - sh
  l6 := gapP(mk, t, lo, t, rb, bb, x, p3, n2, p6)
  p7 := p6 + l6
  mem[dst] := 7
  mem[dst + 1] := 9
  mem[dst + 2] := p1 - dst
  mem[dst + 3] := p2 - dst
  mem[dst + 4] := p3 - dst
  mem[dst + 5] := p4 - dst
  mem[dst + 6] := p5 - dst
  mem[dst + 7] := p6 - dst
  mem[dst + 8] := p7 - dst
  return p7 - dst
}

/-- `l108In107W` writes `J.words` in a free block of `J.room` words and returns its length. -/
def l108In107WSpec (w : ℕ) : Spec L108In107Idx where
  pre := fun J args => ⨆ (cP : ℕ) (qP : ℕ) (pw : ℕ) (swP : ℕ) (gwP : ℕ) (sc : ℕ) (dst : ℕ),
    ⌜args = [cP, J.cyl.length, qP, J.Ps.length, pw, swP, J.sw.length, gwP, J.gw.length, J.t, J.x,
        sc, dst] ∧ 1 < 2 ^ w ∧ 1 ≤ J.sw.length ∧ J.πw.length = J.Ps.length ∧ J.Ps.length ≤ J.t ∧
      (∀ a ∈ J.sw, a < J.Ps.length) ∧ (∀ g ∈ J.gw, g < J.Ps.length) ∧
      (∀ b ∈ J.πw, b < J.t / 2) ∧ 2 ∣ J.t ∧ 2 * J.x + J.sw.getD 0 0 ≤ J.t / 2 ∧
      2 * J.t < 2 ^ w ∧ cP + J.cyl.length < 2 ^ w ∧
      qP + (Transaction.mk J.Ps).encode.length < 2 ^ w ∧ pw + J.Ps.length < 2 ^ w ∧
      swP + J.sw.length < 2 ^ w ∧ gwP + J.gw.length < 2 ^ w ∧
      sc + (J.Ps.length + 1 + J.t) < 2 ^ w ∧ dst + J.room < 2 ^ w⌝ *
    Assn.list cP J.cyl * Assn.list qP (Transaction.mk J.Ps).encode * Assn.list pw J.πw *
    Assn.list swP J.sw * Assn.list gwP J.gw * Assn.free sc (J.Ps.length + 1 + J.t) *
    Assn.free dst J.room
  post := fun J args v =>
    ⨆ (cP : ℕ) (qP : ℕ) (pw : ℕ) (swP : ℕ) (gwP : ℕ) (sc : ℕ) (dst : ℕ),
    ⌜args = [cP, J.cyl.length, qP, J.Ps.length, pw, swP, J.sw.length, gwP, J.gw.length, J.t, J.x,
        sc, dst] ∧ v = J.words.length⌝ *
    Assn.list cP J.cyl * Assn.list qP (Transaction.mk J.Ps).encode * Assn.list pw J.πw *
    Assn.list swP J.sw * Assn.list gwP J.gw * Assn.block sc (J.Ps.length + 1 + J.t) *
    Assn.list dst J.words * Assn.free (dst + J.words.length) (J.room - J.words.length)

/-- The time of `l108In107W`. -/
def L108In107Idx.cost (J : L108In107Idx) : ℕ :=
  20 * J.cyl.length + 60 * J.Ps.length + 25 * J.txL.length + 25 * J.txG.length +
    150 * J.sw.length + 250 * J.gw.length + 100 * J.t + 120 * J.x + 1000

theorem l108GapList_length_le (t lo hi rb bb x : ℕ) (gp : List ℕ) :
    (l108GapList t lo hi rb bb x gp).length ≤ t :=
  le_trans (List.length_filter_le _ _) (by simp)

/-- The free words left by a gap of `k` words, then `n` more free words, give `n` free words
right after the gap. -/
theorem l108_free_slide (a k n : ℕ) (hk : k ≤ n) :
    Assn.free (a + k) (n - k) * Assn.free (a + n) n =
      Assn.free (a + k) n * Assn.free (a + k + n) (n - k) := by
  rw [show a + n = a + k + (n - k) by wr_omega, ← Assn.free_add', ← Assn.free_add']
  congr 1
  wr_omega

@[sep_len] theorem l108GapMk_length (t lo hi rb bb x : ℕ) (gp : List ℕ) :
    (l108GapMk t lo hi rb bb x gp).length = t := l108MarkL_length _ _

/-- Two lists, one right after the other, make a block. -/
theorem l108_two_block {a b n : ℕ} {l1 l2 : List ℕ} (hb : b = a + l1.length)
    (hn : l1.length + l2.length = n) : Assn.list a l1 * Assn.list b l2 ≤ Assn.block a n := by
  subst hb hn
  rw [← Assn.list_append]
  exact Assn.list_le_block (by simp)

/-- Two free blocks, one right after the other, make one free block. -/
theorem l108_free_join {a b n m : ℕ} (hb : b = a + n) :
    Assn.free a n * Assn.free b m = Assn.free a (n + m) := by
  subst hb
  exact (Assn.free_add' a n m).symm

/-- The header and the seven parts, each right after the one before, make the words of the
parts. -/
theorem l108_in107_join (dst a1 a2 a3 a4 a5 a6 : ℕ) (H A B C D E F G : List ℕ)
    (h1 : a1 = dst + 9 + A.length) (h2 : a2 = a1 + B.length) (h3 : a3 = a2 + C.length)
    (h4 : a4 = a3 + D.length) (h5 : a5 = a4 + E.length) (h6 : a6 = a5 + F.length)
    (hH : H = [7, 9, 9 + A.length, 9 + A.length + B.length, 9 + A.length + B.length + C.length,
        9 + A.length + B.length + C.length + D.length,
        9 + A.length + B.length + C.length + D.length + E.length,
        9 + A.length + B.length + C.length + D.length + E.length + F.length,
        9 + A.length + B.length + C.length + D.length + E.length + F.length + G.length]) :
    Assn.list dst H * Assn.list (dst + 9) A * Assn.list a1 B * Assn.list a2 C *
        Assn.list a3 D * Assn.list a4 E * Assn.list a5 F * Assn.list a6 G =
      Assn.list dst (encParts [A, B, C, D, E, F, G]) := by
  subst h1 h2 h3 h4 h5 h6 hH
  rw [l108_encParts7]
  simp only [Assn.list_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
  simp only [Nat.add_assoc, mul_assoc]

set_option maxHeartbeats 1600000 in
/-- `l108In107W` meets `l108In107WSpec` in time `J.cost`, when its procedures are `copy`,
`l108Offs`, `l108SubTx`, `l108GPairP`, `l108BlkP` and `l108GapP`. -/
theorem l108In107W_meets {w : ℕ} {p : Program} {f copyP offP subP gpairP blkP gapP : ℕ}
    (hp : p.procs[f]? = some (l108In107W copyP offP subP gpairP blkP gapP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hoff : Meets w p offP ((l108OffsSpec w).withCost fun Ps _ => 60 * Ps.length + 30))
    (hsub : Meets w p subP ((l108SubTxSpec w).withCost fun x _ =>
      25 * (Transaction.mk (l108Sub x.1 x.2)).encode.length + 60 * x.2.length + 30))
    (hgpair : Meets w p gpairP ((l108GPairPSpec w).withCost fun x _ => 60 * x.2.1.length + 20))
    (hblk : Meets w p blkP ((l108BlkPSpec w).withCost fun x _ => 80 * x.2.1.length + 40))
    (hgap : Meets w p gapP ((l108GapPSpec w).withCost fun x _ =>
      50 * x.1 + 60 * x.2.2.2.2.2.1 + 30 * x.2.2.2.2.2.2.length + 150)) :
    Meets w p f ((l108In107WSpec w).withCost fun J _ => J.cost) := by
  sep_enter J with hw hr hπl hut hsw hgw hπ ht2 hx ht hcP hqP hpw hswP hgwP hsc hdst
  obtain ⟨Ps, πw, sw, gw, cyl, t, x⟩ := J
  simp only at *
  sep_apply (show Assn.free dst
      ({ Ps := Ps, πw := πw, sw := sw, gw := gw, cyl := cyl, t := t, x := x } : L108In107Idx).room =
    Assn.free dst 9 * Assn.free (dst + 9) cyl.length *
      Assn.free (dst + 9 + cyl.length) (Transaction.mk (l108Sub Ps sw)).encode.length *
      Assn.free (dst + 9 + cyl.length + (Transaction.mk (l108Sub Ps sw)).encode.length)
        (Transaction.mk (l108Sub Ps gw)).encode.length *
      Assn.free (dst + 9 + cyl.length + (Transaction.mk (l108Sub Ps sw)).encode.length +
        (Transaction.mk (l108Sub Ps gw)).encode.length) (2 * gw.length) *
      Assn.free (dst + 9 + cyl.length + (Transaction.mk (l108Sub Ps sw)).encode.length +
        (Transaction.mk (l108Sub Ps gw)).encode.length + 2 * gw.length) (2 * sw.length) *
      Assn.free (dst + 9 + cyl.length + (Transaction.mk (l108Sub Ps sw)).encode.length +
        (Transaction.mk (l108Sub Ps gw)).encode.length + 2 * gw.length + 2 * sw.length) t *
      Assn.free (dst + 9 + cyl.length + (Transaction.mk (l108Sub Ps sw)).encode.length +
        (Transaction.mk (l108Sub Ps gw)).encode.length + 2 * gw.length + 2 * sw.length + t) t by
    simp only [L108In107Idx.room, L108In107Idx.txL, L108In107Idx.txG, Assn.free_add', mul_assoc])
  sep_apply (show Assn.free sc (Ps.length + 1 + t) =
      Assn.free sc (Ps.length + 1) * Assn.free (sc + Ps.length + 1) t by
    rw [Assn.free_add', Nat.add_assoc])
  generalize hB5 : dst + 9 + cyl.length + (Transaction.mk (l108Sub Ps sw)).encode.length +
    (Transaction.mk (l108Sub Ps gw)).encode.length + 2 * gw.length + 2 * sw.length = B5
  sep_apply (show Assn.free (dst + 9) cyl.length =
      Assn.list (dst + 9) (List.replicate cyl.length 0) from rfl)
  have hs0 : sw.getD 0 0 = sw[0] := List.getD_eq_getElem _ _ (by wr_omega)
  have hR : dst + 9 + cyl.length + (Transaction.mk (l108Sub Ps sw)).encode.length +
      (Transaction.mk (l108Sub Ps gw)).encode.length + 2 * gw.length + 2 * sw.length + t + t <
      2 ^ w := by
    simp only [L108In107Idx.room, L108In107Idx.txL, L108In107Idx.txG] at hdst; wr_omega
  have hgwb : ∀ g ∈ gw, g < πw.length ∧ g + t < 2 ^ w := fun g hg => by
    have := hgw g hg; wr_omega
  have hsw0 : sw[0] < πw.length := by
    have := hsw _ (List.getElem_mem (by wr_omega : 0 < sw.length)); wr_omega
  have hswl : sw[sw.length - 1] < πw.length := by
    have := hsw _ (List.getElem_mem (by wr_omega : sw.length - 1 < sw.length)); wr_omega
  have ht0 : 0 < t := by have := hπ _ (List.getElem_mem hsw0); wr_omega
  have hπb : ∀ b ∈ πw, t / 2 + b < 2 ^ w := fun b hb => by have := hπ b hb; wr_omega
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step from (cyl, List.replicate cyl.length 0)
  sep_step
  sep_step from Ps
  sep_step from (Ps, sw)
  sep_step
  sep_step from (Ps, gw)
  sep_step
  sep_step from (πw, gw, t, sw[0])
  sep_step
  sep_step
  sep_step from (πw, sw, t)
  sep_step
  sep_step
  subst ha
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  have hbl : πw[sw[sw.length - 1]] < t / 2 := hπ _ (List.getElem_mem _)
  have hgpl := l108GPairW_length πw gw t sw[0]
  sep_apply (show Assn.free (sc + Ps.length + 1) t =
    Assn.list (sc + Ps.length + 1) (List.replicate t 0) from rfl)
  sep_step from (t, lo, hi, rb, bb, x, l108GPairW πw gw t sw[0])
  have hG0 := l108GapList_length_le t lo hi rb bb x (l108GPairW πw gw t sw[0])
  sep_apply (show Assn.free (B5 + t) t = Assn.free (p5 + t) t by rw [show B5 = p5 by wr_omega])
  sep_apply (l108_free_slide p5 _ t hG0)
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step from (t, lo_1, t, t - sh, bb_1, x, l108GPairW πw gw t sw[0])
  sep_step
  sep_apply (show Assn.free dst 9 = Assn.list dst (List.replicate 9 0) from rfl)
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  simp only [List.replicate_succ, List.replicate_zero, List.set_cons_succ, List.set_cons_zero]
  have hsl : sw.getD (sw.length - 1) 0 = sw[sw.length - 1] := List.getD_eq_getElem _ _ (by wr_omega)
  have hπ1 : πw.getD sw[sw.length - 1] 0 = πw[sw[sw.length - 1]] := List.getD_eq_getElem _ _ hswl
  have hπ0 : πw.getD sw[0] 0 = πw[sw[0]] := List.getD_eq_getElem _ _ hsw0
  have hG0eq : l108GapList t lo hi rb bb x (l108GPairW πw gw t sw[0]) =
      l108GapW πw sw gw t x sw.length 0 := by
    rw [l108GapW_eq πw sw gw sw.length 0 ht2 hx]
    simp only [l108GapLo, l108GapHi, l108RedBase, l108BlueBase, ↓reduceIte, hs0, hsl, hπ1]
    subst hlo hhi hb hrb hbb hsh
    rfl
  have hG1eq : l108GapList t lo_1 t (t - sh) bb_1 x (l108GPairW πw gw t sw[0]) =
      l108GapW πw sw gw t x sw.length 1 := by
    rw [l108GapW_eq πw sw gw sw.length 1 ht2 hx]
    simp only [l108GapLo, l108GapHi, l108RedBase, l108BlueBase, Nat.one_ne_zero, ↓reduceIte, hs0,
      hπ0]
    subst hlo_1 hb_1 hbb_1 hsh
    rfl
  simp only [hG0eq, hG1eq] at hl5 hl6 ⊢
  sep_apply (l108_two_block (a := sc) (b := mk) (n := Ps.length + 1 + t) (l1 := l108OffWords Ps)
    (l2 := l108GapMk t lo_1 t (t - sh) bb_1 x (l108GPairW πw gw t sw[0]))
    (by rw [hmk, l108OffWords_length]; wr_omega) (by rw [l108OffWords_length, l108GapMk_length]))
  have hg0 := l108GapList_length_le t lo hi rb bb x (l108GPairW πw gw t sw[0])
  have hg1 := l108GapList_length_le t lo_1 t (t - sh) bb_1 x (l108GPairW πw gw t sw[0])
  rw [hG0eq] at hg0
  rw [hG1eq] at hg1
  have hbkl := l108BlkW_length πw sw t sw.length
  have hWl : ({ Ps := Ps, πw := πw, sw := sw, gw := gw, cyl := cyl, t := t, x := x } :
      L108In107Idx).words.length = 9 + cyl.length + (Transaction.mk (l108Sub Ps sw)).encode.length +
        (Transaction.mk (l108Sub Ps gw)).encode.length + 2 * gw.length + 2 * sw.length +
        (l108GapW πw sw gw t x sw.length 0).length + (l108GapW πw sw gw t x sw.length 1).length := by
    rw [L108In107Idx.words, L108In107Idx.parts, l108_encParts7]
    simp only [List.length_append, List.length_cons, List.length_nil, L108In107Idx.gp,
      L108In107Idx.txL, L108In107Idx.txG, L108In107Idx.gap, l108GPairW_length, l108BlkW_length]
    wr_omega
  sep_apply (show Assn.list dst [7, 9, p1 - dst, p1 + l1 - dst, p3 - dst, p3 + n2 - dst, p5 - dst,
        p5 + l5 - dst, p7 - dst] * Assn.list (dst + 9) cyl *
      Assn.list p1 (Transaction.mk (l108Sub Ps sw)).encode *
      Assn.list (p1 + l1) (Transaction.mk (l108Sub Ps gw)).encode *
      Assn.list p3 (l108GPairW πw gw t sw[0]) * Assn.list (p3 + n2) (l108BlkW πw sw t sw.length) *
      Assn.list p5 (l108GapW πw sw gw t x sw.length 0) *
      Assn.list (p5 + l5) (l108GapW πw sw gw t x sw.length 1) =
    Assn.list dst (encParts [cyl, (Transaction.mk (l108Sub Ps sw)).encode,
      (Transaction.mk (l108Sub Ps gw)).encode, l108GPairW πw gw t sw[0], l108BlkW πw sw t sw.length,
      l108GapW πw sw gw t x sw.length 0, l108GapW πw sw gw t x sw.length 1]) from
    l108_in107_join dst p1 (p1 + l1) p3 (p3 + n2) p5 (p5 + l5) _ _ _ _ _ _ _ _ (by wr_omega) (by wr_omega)
      (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
      (by simp only [List.cons.injEq, and_true, true_and]; wr_omega))
  sep_apply (show Assn.list dst (encParts [cyl, (Transaction.mk (l108Sub Ps sw)).encode,
      (Transaction.mk (l108Sub Ps gw)).encode, l108GPairW πw gw t sw[0], l108BlkW πw sw t sw.length,
      l108GapW πw sw gw t x sw.length 0, l108GapW πw sw gw t x sw.length 1]) =
    Assn.list dst ({ Ps := Ps, πw := πw, sw := sw, gw := gw, cyl := cyl, t := t, x := x } :
      L108In107Idx).words by
    rw [L108In107Idx.words, L108In107Idx.parts, L108In107Idx.gp, hs0])
  sep_apply (show Assn.free (p5 + l5 + (l108GapW πw sw gw t x sw.length 1).length)
      (t - (l108GapW πw sw gw t x sw.length 1).length) *
    Assn.free (p5 + (l108GapW πw sw gw t x sw.length 0).length + t)
      (t - (l108GapW πw sw gw t x sw.length 0).length) =
    Assn.free (dst + ({ Ps := Ps, πw := πw, sw := sw, gw := gw, cyl := cyl, t := t, x := x } :
        L108In107Idx).words.length)
      (({ Ps := Ps, πw := πw, sw := sw, gw := gw, cyl := cyl, t := t, x := x } :
        L108In107Idx).room -
      ({ Ps := Ps, πw := πw, sw := sw, gw := gw, cyl := cyl, t := t, x := x } :
        L108In107Idx).words.length) by
    rw [l108_free_join (by wr_omega), hWl]
    dsimp only [L108In107Idx.room, L108In107Idx.txL, L108In107Idx.txG]
    congr 1 <;> wr_omega)
  have hb0 : πw[sw[0]] < t / 2 := hπ _ (List.getElem_mem _)
  sep_run
  all_goals first
    | wr_omega
    | (dsimp only [L108In107Idx.cost, L108In107Idx.txL, L108In107Idx.txG]
       rw [l108GPairW_length]
       wr_omega)
    | (rw [hb]; exact hπb _ (List.getElem_mem _))
    | (rw [hb_1]; exact hπb _ (List.getElem_mem _))
    | (have := l108GapList_length_le t lo hi rb bb x (l108GPairW πw gw t sw[0])
       have := l108GapList_length_le t lo_1 t (t - sh) bb_1 x (l108GPairW πw gw t sw[0])
       wr_omega)


/-! ## The input of the split -/

namespace SplitInput.PlanarChoice

variable {p B x M : ℕ} {I : SplitInput p B x M} {r : ℕ} (pc : I.PlanarChoice r)

/-- The input of `l108In107W` for the choice `pc`: the paths of `Q`, the words of `π`, of the group
and of the guards, and the words of the cylinder with its radial paths read from the shift on. -/
noncomputable def in107Idx : L108In107Idx where
  Ps := I.Q.paths
  πw := l108PiWords I.π
  sw := pc.sw
  gw := pc.gw
  cyl := encodeCylinder I.cyl.T I.cyl.hR I.cyl.arcChoice I.cyl.hN (I.rotRay pc.shift)
  t := I.t
  x := x

/-- `l108In107W` writes the words of the input of Lemma 10.7 in the split. -/
theorem in107Idx_words : pc.in107Idx.words = pc.in107.enc := by
  rw [pc.in107_enc, L108In107Idx.words, L108In107Idx.parts]
  simp only [in107Idx, L108In107Idx.txL, L108In107Idx.txG, L108In107Idx.gp, L108In107Idx.gap, l108Sub,
    List.length_ofFn, sw_getD0]

/-- The facts on the input that `l108In107WSpec` needs. -/
theorem in107Idx_pre : 1 ≤ pc.in107Idx.sw.length ∧
    pc.in107Idx.πw.length = pc.in107Idx.Ps.length ∧ pc.in107Idx.Ps.length ≤ pc.in107Idx.t ∧
    (∀ a ∈ pc.in107Idx.sw, a < pc.in107Idx.Ps.length) ∧
    (∀ g ∈ pc.in107Idx.gw, g < pc.in107Idx.Ps.length) ∧
    (∀ b ∈ pc.in107Idx.πw, b < pc.in107Idx.t / 2) ∧ 2 ∣ pc.in107Idx.t ∧
    2 * pc.in107Idx.x + pc.in107Idx.sw.getD 0 0 ≤ pc.in107Idx.t / 2 := by
  have ht := I.t_eq
  have hu := I.u_ge
  have hx := I.x_ge
  have hQ : I.Q.paths.length = I.u := I.hlen
  have hs := pc.sel0_lt
  simp only [in107Idx, sw, gw, List.length_ofFn, l108PiWords, List.mem_ofFn, List.mem_map, hQ,
    sw_getD0]
  have hu' : I.u = M * x / 32 := rfl
  refine ⟨pc.hr, trivial, by wr_omega, ?_, ?_, ?_, ⟨16 * I.u, by wr_omega⟩, by wr_omega⟩
  · rintro a ⟨j, rfl⟩
    exact (pc.sel j).2
  · rintro g ⟨g', _, rfl⟩
    exact g'.2
  · rintro b ⟨i, rfl⟩
    have := (I.π i).2
    wr_omega

end SplitInput.PlanarChoice

end

end MinorDecomp

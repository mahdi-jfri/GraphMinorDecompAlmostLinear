module

public import MinorDecomp.Drivers.SplitWallExtractProcAll
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Wall encoding emission (`SplitWallExtractEmit`)

Implements and verifies `weEmitOnePath` (emits a single joined wall edge path into the output
buffer) and `weEmitWall` (emits the full `LabelledWall.encode` of `wallOfBranchArms`).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-- Emit `Path.encode (joinPaths arm1 jEid (reversePath arm2))` into `wOutP` starting at `pos`,
returning `pos + 1 + 2 * l1 + 2 * l2`. -/
wram_def weEmitOnePath (poolP, off1, l1, off2, l2, jEid, wOutP, pos) {
  mem[wOutP + pos] := l1 + l2
  pos := pos + 1
  for i in 0 .. l1 {
    x := mem[poolP + off1 + i]
    mem[wOutP + pos] := x
    pos := pos + 1
    x := 0
  }
  for i in 0 .. l2 {
    x := mem[poolP + off2 + (l2 - 1 - i)]
    mem[wOutP + pos] := x
    pos := pos + 1
    x := 0
  }
  e1 := l1 - 1
  e2 := l2 - 1
  mem[wOutP + pos] := e1 + 1 + e2
  pos := pos + 1
  for i in 0 .. e1 {
    x := mem[poolP + off1 + l1 + i]
    mem[wOutP + pos] := x
    pos := pos + 1
    x := 0
  }
  mem[wOutP + pos] := jEid
  pos := pos + 1
  for i in 0 .. e2 {
    x := mem[poolP + off2 + l2 + (e2 - 1 - i)]
    mem[wOutP + pos] := x
    pos := pos + 1
    x := 0
  }
  return pos
}

/-- Input bundle for `weEmitOnePath`. -/
structure WeEmitOnePathInput where
  pool : List ℕ
  off1 : ℕ
  l1 : ℕ
  off2 : ℕ
  l2 : ℕ
  jEid : ℕ
  wBuf : List ℕ
  pos : ℕ

/-- Specification of `weEmitOnePath`. -/
def weEmitOnePathSpec (w : ℕ) : Spec WeEmitOnePathInput where
  pre := fun s args =>
    ⨆ (poolP : ℕ) (wOutP : ℕ),
      ⌜args = [poolP, s.off1, s.l1, s.off2, s.l2, s.jEid, wOutP, s.pos] ∧
        1 ≤ s.l1 ∧ 1 ≤ s.l2 ∧
        s.off1 + s.l1 + (s.l1 - 1) ≤ s.pool.length ∧
        s.off2 + s.l2 + (s.l2 - 1) ≤ s.pool.length ∧
        s.pos + 1 + 2 * s.l1 + 2 * s.l2 ≤ s.wBuf.length ∧
        s.wBuf.length < 2 ^ w ∧ s.pool.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list poolP s.pool *
      Assn.list wOutP s.wBuf
  post := fun s args ret =>
    ⨆ (poolP : ℕ) (wOutP : ℕ) (wBuf' : List ℕ),
      let P := joinPaths (decodePoolArm s.pool s.off1 s.l1) s.jEid
        (reversePath (decodePoolArm s.pool s.off2 s.l2))
      ⌜args = [poolP, s.off1, s.l1, s.off2, s.l2, s.jEid, wOutP, s.pos] ∧
        ret = s.pos + P.encode.length ∧
        P.encode.length = 1 + 2 * s.l1 + 2 * s.l2 ∧
        wBuf'.length = s.wBuf.length ∧
        wBuf'.take ret = s.wBuf.take s.pos ++ P.encode⌝ *
      Assn.list poolP s.pool *
      Assn.list wOutP wBuf'

private lemma we_take_slice_step_fwd {l : List ℕ} {off len i : ℕ}
    (hlen : off + len ≤ l.length) (hi : i < len) :
    ((l.drop off).take len).take (i + 1) =
      ((l.drop off).take len).take i ++ [l[off + i]'(by wr_omega)] := by
  have hL : ((l.drop off).take len).length = len := by simp; wr_omega
  rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some,
      List.getElem_take, List.getElem_drop]

private lemma we_take_slice_step_rev {l : List ℕ} {off len i : ℕ}
    (hlen : off + len ≤ l.length) (hi : i < len) :
    ((l.drop off).take len).reverse.take (i + 1) =
      ((l.drop off).take len).reverse.take i ++ [l[off + (len - 1 - i)]'(by wr_omega)] := by
  have hL : ((l.drop off).take len).reverse.length = len := by simp; wr_omega
  rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some,
      List.getElem_reverse, List.getElem_take, List.getElem_drop]
  simp only [List.length_take, List.length_drop, Nat.min_eq_left (by wr_omega : len ≤ l.length - off)]

private abbrev weEmitOneNames : List String :=
  ["poolP", "off1", "l1", "off2", "l2", "jEid", "wOutP", "pos", "i", "x", "e1", "e2"]

/-- Second half of `weEmitOnePath_meets`: emits the edge count, `e1` forward edges, `jEid`,
`e2` reversed edges, and returns `pos`. -/
private lemma weEmitOnePath_edges {w : ℕ} {p : Program}
    {s : WeEmitOnePathInput} {poolP wOutP : ℕ} {wb2 : List ℕ}
    (hl1 : 1 ≤ s.l1) (hl2 : 1 ≤ s.l2)
    (hoff1 : s.off1 + s.l1 + (s.l1 - 1) ≤ s.pool.length)
    (hoff2 : s.off2 + s.l2 + (s.l2 - 1) ≤ s.pool.length)
    (hcap : s.pos + 1 + 2 * s.l1 + 2 * s.l2 ≤ s.wBuf.length)
    (hwF : s.wBuf.length < 2 ^ w) (hpF : s.pool.length < 2 ^ w) (hw1 : 1 < 2 ^ w)
    (hwb2L : wb2.length = s.wBuf.length)
    (htk2a : wb2.take (s.pos + 1 + s.l1 + s.l2) =
      s.wBuf.take s.pos ++ [s.l1 + s.l2] ++ (s.pool.drop s.off1).take s.l1 ++
        ((s.pool.drop s.off2).take s.l2).reverse) :
    SE w p weEmitOneNames
      [poolP, s.off1, s.l1, s.off2, s.l2, s.jEid, wOutP, s.pos + 1 + s.l1 + s.l2, s.l2, 0, 0, 0]
      (35 * (↑s.l2 - ↑s.l2) + 45 * (↑s.l1 - 1) + 45 * (↑s.l2 - 1) + 95)
      [Assn.list poolP s.pool, Assn.list wOutP wb2]
      (Stmt.assign 10 (Expr.bin BinOp.sub (Expr.reg 2) (Expr.const 1)) ;;
       Stmt.assign 11 (Expr.bin BinOp.sub (Expr.reg 4) (Expr.const 1)) ;;
       Stmt.store (Expr.bin BinOp.add (Expr.reg 6) (Expr.reg 7))
         (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 10) (Expr.const 1)) (Expr.reg 11)) ;;
       Stmt.assign 7 (Expr.bin BinOp.add (Expr.reg 7) (Expr.const 1)) ;;
       forRange 8 (Expr.const 0) (Expr.reg 10)
         (Stmt.assign 9 (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 0) (Expr.reg 1)) (Expr.reg 2)) (Expr.reg 8)).load ;;
          Stmt.store (Expr.bin BinOp.add (Expr.reg 6) (Expr.reg 7)) (Expr.reg 9) ;;
          Stmt.assign 7 (Expr.bin BinOp.add (Expr.reg 7) (Expr.const 1)) ;;
          Stmt.assign 9 (Expr.const 0)) ;;
       Stmt.store (Expr.bin BinOp.add (Expr.reg 6) (Expr.reg 7)) (Expr.reg 5) ;;
       Stmt.assign 7 (Expr.bin BinOp.add (Expr.reg 7) (Expr.const 1)) ;;
       forRange 8 (Expr.const 0) (Expr.reg 11)
         (Stmt.assign 9 (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 0) (Expr.reg 3)) (Expr.reg 4))
            (Expr.bin BinOp.sub (Expr.bin BinOp.sub (Expr.reg 11) (Expr.const 1)) (Expr.reg 8))).load ;;
          Stmt.store (Expr.bin BinOp.add (Expr.reg 6) (Expr.reg 7)) (Expr.reg 9) ;;
          Stmt.assign 7 (Expr.bin BinOp.add (Expr.reg 7) (Expr.const 1)) ;;
          Stmt.assign 9 (Expr.const 0)) ;;
       Stmt.ret (Expr.reg 7))
      (fun o _ =>
        ((weEmitOnePathSpec w).withCost fun s _ => 90 * (s.l1 + s.l2) + 180).post s
          [poolP, s.off1, s.l1, s.off2, s.l2, s.jEid, wOutP, s.pos] o.value) := by
  wr_set a1v := (s.pool.drop s.off1).take s.l1
  wr_set a2v := (s.pool.drop s.off2).take s.l2
  wr_set a1e := (s.pool.drop (s.off1 + s.l1)).take (s.l1 - 1)
  wr_set a2e := (s.pool.drop (s.off2 + s.l2)).take (s.l2 - 1)
  have ha1vL : a1v.length = s.l1 := by simp [a1v]; wr_omega
  have ha2vL : a2v.length = s.l2 := by simp [a2v]; wr_omega
  have ha1eL : a1e.length = s.l1 - 1 := by simp [a1e]; wr_omega
  have ha2eL : a2e.length = s.l2 - 1 := by simp [a2e]; wr_omega
  wr_set pref0 := s.wBuf.take s.pos
  obtain ⟨wCap, hwCap⟩ : ∃ c, s.wBuf.length = c := ⟨s.wBuf.length, rfl⟩
  wr_set e1 := s.l1 - 1
  wr_set e2 := s.l2 - 1
  dsimp only [weEmitOneNames]
  sep_step with he1_s; subst he1_s
  sep_step with he2_s; subst he2_s
  sep_step
  sep_step with hpos1; subst hpos1
  have htk2' : (wb2.set (s.pos + 1 + s.l1 + s.l2) (e1 + 1 + e2)).take (s.pos + 1 + s.l1 + s.l2 + 1) =
      pref0 ++ [s.l1 + s.l2] ++ a1v ++ a2v.reverse ++ [e1 + 1 + e2] := by
    rw [we_take_set_append (by wr_omega), htk2a]
  sep_for (fun i (wb : List ℕ) =>
      ⟨[poolP, s.off1, s.l1, s.off2, s.l2, s.jEid, wOutP, s.pos + 1 + s.l1 + s.l2 + 1 + i, i, 0, e1, e2],
        i ≤ e1 ∧ wb.length = wCap ∧
          wb.take (s.pos + 1 + s.l1 + s.l2 + 1 + i) =
            pref0 ++ [s.l1 + s.l2] ++ a1v ++ a2v.reverse ++ [e1 + 1 + e2] ++ a1e.take i,
        35 * (e1 - i) + 45 * e2 + 55,
        [Assn.list poolP s.pool, Assn.list wOutP wb]⟩) with wb3
  · have hwbL := hinv_1; have htk := hinv_2
    sep_step with hx; subst hx
    sep_step; sep_step
    sep_run
    rw [show s.pos + 1 + s.l1 + s.l2 + 1 + (i + 1) = (s.pos + 1 + s.l1 + s.l2 + 1 + i) + 1 by wr_omega,
        we_take_set_append (by wr_omega), htk, we_take_slice_step_fwd (by wr_omega) hhi, List.append_assoc]
  · have hwb3L := hinv_1; have htk3 := hinv_2
    have htk3a : wb3.take (s.pos + 1 + s.l1 + s.l2 + 1 + e1) =
        pref0 ++ [s.l1 + s.l2] ++ a1v ++ a2v.reverse ++ [e1 + 1 + e2] ++ a1e := by
      rwa [List.take_of_length_le (l := a1e) (by wr_omega)] at htk3
    sep_step
    sep_step with hpos2; subst hpos2
    have htk3' : (wb3.set (s.pos + 1 + s.l1 + s.l2 + 1 + e1) s.jEid).take
          (s.pos + 1 + s.l1 + s.l2 + 1 + e1 + 1) =
        pref0 ++ [s.l1 + s.l2] ++ a1v ++ a2v.reverse ++ [e1 + 1 + e2] ++ a1e ++ [s.jEid] := by
      rw [we_take_set_append (by wr_omega), htk3a]
    sep_for (fun i (wb : List ℕ) =>
        ⟨[poolP, s.off1, s.l1, s.off2, s.l2, s.jEid, wOutP,
          s.pos + 1 + s.l1 + s.l2 + 1 + e1 + 1 + i, i, 0, e1, e2],
          i ≤ e2 ∧ wb.length = wCap ∧
            wb.take (s.pos + 1 + s.l1 + s.l2 + 1 + e1 + 1 + i) =
              pref0 ++ [s.l1 + s.l2] ++ a1v ++ a2v.reverse ++ [e1 + 1 + e2] ++ a1e ++ [s.jEid] ++ a2e.reverse.take i,
          35 * (e2 - i) + 20,
          [Assn.list poolP s.pool, Assn.list wOutP wb]⟩) with wb4
    · have hwbL := hinv_3_1; have htk := hinv_3_2
      sep_step with hx; subst hx
      sep_step; sep_step
      sep_run
      rw [show s.pos + 1 + s.l1 + s.l2 + 1 + e1 + 1 + (i + 1) =
            (s.pos + 1 + s.l1 + s.l2 + 1 + e1 + 1 + i) + 1 by wr_omega,
          we_take_set_append (by wr_omega), htk, we_take_slice_step_rev (by wr_omega) hhi, List.append_assoc]
    · have hwb4L := hinv_3_1; have htk4 := hinv_3_2
      have htk4a : wb4.take (s.pos + 1 + s.l1 + s.l2 + 1 + e1 + 1 + e2) =
          pref0 ++ [s.l1 + s.l2] ++ a1v ++ a2v.reverse ++ [e1 + 1 + e2] ++ a1e ++ [s.jEid] ++ a2e.reverse := by
        rwa [List.take_of_length_le (l := a2e.reverse) (by rw [List.length_reverse, ha2eL])] at htk4
      wr_set P := joinPaths (decodePoolArm s.pool s.off1 s.l1) s.jEid
        (reversePath (decodePoolArm s.pool s.off2 s.l2))
      have hP_enc : P.encode =
          [s.l1 + s.l2] ++ a1v ++ a2v.reverse ++ [e1 + 1 + e2] ++ a1e ++ [s.jEid] ++ a2e.reverse := by
        simp only [P, Path.encode, joinPaths, reversePath, decodePoolArm, encList,
          List.length_append, List.length_cons, List.length_reverse]
        rw [show (s.pool.drop s.off1).take s.l1 = a1v from rfl,
            show (s.pool.drop s.off2).take s.l2 = a2v from rfl,
            show (s.pool.drop (s.off1 + s.l1)).take (s.l1 - 1) = a1e from rfl,
            show (s.pool.drop (s.off2 + s.l2)).take (s.l2 - 1) = a2e from rfl,
            ha1vL, ha2vL, ha1eL, ha2eL]
        simp only [e1, e2, List.append_assoc, List.cons_append, List.nil_append]
        have hadd : s.l1 - 1 + (s.l2 - 1 + 1) = s.l1 - 1 + 1 + (s.l2 - 1) := by wr_omega
        rw [hadd]
      have hP_len : P.encode.length = 1 + 2 * s.l1 + 2 * s.l2 := by
        rw [hP_enc]; simp [ha1vL, ha2vL, ha1eL, ha2eL]; wr_omega
      sep_run
      · change s.pos + 1 + s.l1 + s.l2 + 1 + e1 + 1 + e2 = s.pos + P.encode.length
        rw [hP_len]; wr_omega
      · change wb4.take (s.pos + 1 + s.l1 + s.l2 + 1 + e1 + 1 + e2) = pref0 ++ P.encode
        rw [htk4a, hP_enc]; simp [List.append_assoc]
    · simpa [List.take_zero, List.append_nil] using htk3'
  · simpa [List.take_zero, List.append_nil] using htk2'

theorem weEmitOnePath_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some weEmitOnePath) :
    Meets w p f ((weEmitOnePathSpec w).withCost fun s _ => 90 * (s.l1 + s.l2) + 180) := by
  sep_enter s with hl1 hl2 hoff1 hoff2 hcap hwF hpF hw1
  wr_set a1v := (s.pool.drop s.off1).take s.l1
  wr_set a2v := (s.pool.drop s.off2).take s.l2
  have ha1vL : a1v.length = s.l1 := by simp [a1v]; wr_omega
  have ha2vL : a2v.length = s.l2 := by simp [a2v]; wr_omega
  wr_set pref0 := s.wBuf.take s.pos
  obtain ⟨wCap, hwCap⟩ : ∃ c, s.wBuf.length = c := ⟨s.wBuf.length, rfl⟩
  sep_step
  sep_step with hpos0; subst hpos0
  have h0_take : (s.wBuf.set s.pos (s.l1 + s.l2)).take (s.pos + 1) = pref0 ++ [s.l1 + s.l2] :=
    we_take_set_append (by wr_omega)
  sep_for (fun i (wb : List ℕ) =>
      ⟨[poolP, s.off1, s.l1, s.off2, s.l2, s.jEid, wOutP, s.pos + 1 + i, i, 0, 0, 0],
        i ≤ s.l1 ∧ wb.length = wCap ∧
          wb.take (s.pos + 1 + i) = pref0 ++ [s.l1 + s.l2] ++ a1v.take i,
        35 * (s.l1 - i) + 45 * s.l2 + 45 * (s.l1 - 1) + 45 * (s.l2 - 1) + 125,
        [Assn.list poolP s.pool, Assn.list wOutP wb]⟩) with wb1
  · have hwbL := hinv_1; have htk := hinv_2
    sep_step with hx; subst hx
    sep_step; sep_step
    sep_run
    rw [show s.pos + 1 + (i + 1) = (s.pos + 1 + i) + 1 by wr_omega,
        we_take_set_append (by wr_omega), htk, we_take_slice_step_fwd (by wr_omega) hhi, List.append_assoc]
  · have hwb1L := hinv_1; have htk1 := hinv_2
    have htk1' : wb1.take (s.pos + 1 + s.l1) = pref0 ++ [s.l1 + s.l2] ++ a1v := by
      rwa [List.take_of_length_le (l := a1v) (by wr_omega)] at htk1
    sep_for (fun i (wb : List ℕ) =>
        ⟨[poolP, s.off1, s.l1, s.off2, s.l2, s.jEid, wOutP, s.pos + 1 + s.l1 + i, i, 0, 0, 0],
          i ≤ s.l2 ∧ wb.length = wCap ∧
            wb.take (s.pos + 1 + s.l1 + i) = pref0 ++ [s.l1 + s.l2] ++ a1v ++ a2v.reverse.take i,
          35 * (s.l2 - i) + 45 * (s.l1 - 1) + 45 * (s.l2 - 1) + 95,
          [Assn.list poolP s.pool, Assn.list wOutP wb]⟩) with wb2
    · have hwbL := hinv_3_1; have htk := hinv_3_2
      sep_step with hx; subst hx
      sep_step; sep_step
      sep_run
      rw [show s.pos + 1 + s.l1 + (i + 1) = (s.pos + 1 + s.l1 + i) + 1 by wr_omega,
          we_take_set_append (by wr_omega), htk, we_take_slice_step_rev (by wr_omega) hhi, List.append_assoc]
    · have hwb2L := hinv_3_1; have htk2 := hinv_3_2
      have htk2a : wb2.take (s.pos + 1 + s.l1 + s.l2) = pref0 ++ [s.l1 + s.l2] ++ a1v ++ a2v.reverse := by
        rwa [List.take_of_length_le (l := a2v.reverse) (by rw [List.length_reverse, ha2vL])] at htk2
      exact weEmitOnePath_edges hl1 hl2 hoff1 hoff2 hcap hwF hpF hw1 (hwb2L.trans hwCap.symm) htk2a

/-- Emit the complete `LabelledWall.encode` of `wallOfBranchArms Q medOf joinId arm1 arm2`
into `wOutP` (capacity `wallOutCap J.n Q`). Returns `W.encode.length`. -/
wram_def weEmitWall (emitPathP : ℕ)
    (Q, numE, medP, joinIdsP, a1OffP, a1LenP, a2OffP, a2LenP, poolP, wOutP) {
  nWall := 2 * Q * Q
  mem[wOutP] := Q
  mem[wOutP + 1] := nWall
  for u in 0 .. nWall {
    x := mem[medP + u]
    mem[wOutP + 2 + u] := x
    x := 0
  }
  pos := 2 + nWall
  mem[wOutP + pos] := numE
  pos := pos + 1
  for k in 0 .. numE {
    off1 := mem[a1OffP + k]
    l1 := mem[a1LenP + k]
    off2 := mem[a2OffP + k]
    l2 := mem[a2LenP + k]
    jEid := mem[joinIdsP + k]
    pos := emitPathP(poolP, off1, l1, off2, l2, jEid, wOutP, pos)
    off1 := 0; l1 := 0; off2 := 0; l2 := 0; jEid := 0
  }
  return pos
}

/-- Input bundle for `weEmitWall`. -/
structure WeEmitWallInput where
  J : Graph
  Z : List ℕ
  R : ConcreteRow
  W_row : RowWitness
  Q : ℕ
  st : WeIncState
  joinIds : List ℕ
  c1Of : ℕ → ℕ
  c2Of : ℕ → ℕ
  meds : List ℕ
  arms : WeArmTables
  poolPos : ℕ

/-- Specification of `weEmitWall`. -/
def weEmitWallSpec (w : ℕ) : Spec WeEmitWallInput where
  pre := fun s args =>
    ⨆ (medP : ℕ) (joinIdsP : ℕ) (a1OffP : ℕ) (a1LenP : ℕ) (a2OffP : ℕ) (a2LenP : ℕ)
      (poolP : ℕ) (wOutP : ℕ),
      ⌜args = [s.Q, (elemWallEdgePairs s.Q).length, medP, joinIdsP,
          a1OffP, a1LenP, a2OffP, a2LenP, poolP, wOutP] ∧
        s.J.IsSimple ∧ 2 ≤ s.Q ∧ s.R.graph = grid (2 * s.Q) (2 * s.Q) ∧
        s.W_row.IsValid s.J s.Z s.R ∧
        WallEdgeRecInv s.J s.W_row s.Q (elemWallEdgePairs s.Q).length s.st s.joinIds s.c1Of s.c2Of ∧
        s.meds.length = 2 * s.Q * s.Q ∧
        s.arms.a1Off.length = 3 * s.Q * s.Q ∧ s.arms.a1Len.length = 3 * s.Q * s.Q ∧
        s.arms.a2Off.length = 3 * s.Q * s.Q ∧ s.arms.a2Len.length = 3 * s.Q * s.Q ∧
        s.arms.pool.length = 6 * s.J.n ∧ s.poolPos ≤ 6 * s.J.n ∧
        (∀ u < 2 * s.Q * s.Q,
          BranchSlotOk s.J s.W_row s.Q u s.st s.c1Of s.c2Of (s.meds.getD u 0) s.arms s.poolPos) ∧
        wallOutCap s.J.n s.Q < 2 ^ w ∧ 6 * s.J.n < 2 ^ w ∧ 8 * s.Q * s.Q < 2 ^ w⌝ *
      Assn.list medP s.meds *
      Assn.list joinIdsP s.joinIds *
      Assn.list a1OffP s.arms.a1Off *
      Assn.list a1LenP s.arms.a1Len *
      Assn.list a2OffP s.arms.a2Off *
      Assn.list a2LenP s.arms.a2Len *
      Assn.list poolP s.arms.pool *
      Assn.block wOutP (wallOutCap s.J.n s.Q)
  post := fun s args wLen =>
    ⨆ (medP : ℕ) (joinIdsP : ℕ) (a1OffP : ℕ) (a1LenP : ℕ) (a2OffP : ℕ) (a2LenP : ℕ)
      (poolP : ℕ) (wOutP : ℕ),
      let medOf : Fin (2 * s.Q * s.Q) → ℕ := fun u => s.meds.getD u.1 0
      let joinId : Fin (elemWallEdgePairs s.Q).length → ℕ := fun k => s.joinIds.getD k.1 0
      let arm1 : Fin (elemWallEdgePairs s.Q).length → Path := fun k =>
        decodePoolArm s.arms.pool (s.arms.a1Off.getD k.1 0) (s.arms.a1Len.getD k.1 0)
      let arm2 : Fin (elemWallEdgePairs s.Q).length → Path := fun k =>
        decodePoolArm s.arms.pool (s.arms.a2Off.getD k.1 0) (s.arms.a2Len.getD k.1 0)
      let W := wallOfBranchArms s.Q medOf joinId arm1 arm2
      ⌜args = [s.Q, (elemWallEdgePairs s.Q).length, medP, joinIdsP,
          a1OffP, a1LenP, a2OffP, a2LenP, poolP, wOutP] ∧
        wLen = W.encode.length ∧ W.encode.length ≤ wallOutCap s.J.n s.Q⌝ *
      Assn.list medP s.meds *
      Assn.list joinIdsP s.joinIds *
      Assn.list a1OffP s.arms.a1Off *
      Assn.list a1LenP s.arms.a1Len *
      Assn.list a2OffP s.arms.a2Off *
      Assn.list a2LenP s.arms.a2Len *
      Assn.list poolP s.arms.pool *
      Assn.list wOutP W.encode *
      Assn.block (wOutP + W.encode.length) (wallOutCap s.J.n s.Q - W.encode.length)

private lemma we_edge_slot_ok {J : Graph} {W_row : RowWitness} {Q : ℕ}
    {st : WeIncState} {c1Of c2Of : ℕ → ℕ} {meds : List ℕ}
    {arms : WeArmTables} {poolPos : ℕ}
    (hall : ∀ u < 2 * Q * Q, BranchSlotOk J W_row Q u st c1Of c2Of (meds.getD u 0) arms poolPos)
    (k : Fin (elemWallEdgePairs Q).length) :
    let u := (elemWallEdgePairs Q)[k].1
    let v := (elemWallEdgePairs Q)[k].2
    let arm1 := decodePoolArm arms.pool (arms.a1Off.getD k.1 0) (arms.a1Len.getD k.1 0)
    let arm2 := decodePoolArm arms.pool (arms.a2Off.getD k.1 0) (arms.a2Len.getD k.1 0)
    (1 ≤ arms.a1Len.getD k.1 0 ∧ arms.a1Off.getD k.1 0 + arms.a1Len.getD k.1 0 + (arms.a1Len.getD k.1 0 - 1) ≤ poolPos ∧
      arm1.IsPathIn J {x | x < J.n} {e | e < J.m} ∧
      arm1.first = meds.getD u 0 ∧ arm1.last = c1Of k.1 ∧
      ∀ x ∈ arm1.verts, x ∈ (W_row.branches.getD u []).toFinset) ∧
    (1 ≤ arms.a2Len.getD k.1 0 ∧ arms.a2Off.getD k.1 0 + arms.a2Len.getD k.1 0 + (arms.a2Len.getD k.1 0 - 1) ≤ poolPos ∧
      arm2.IsPathIn J {x | x < J.n} {e | e < J.m} ∧
      arm2.first = meds.getD v 0 ∧ arm2.last = c2Of k.1 ∧
      ∀ x ∈ arm2.verts, x ∈ (W_row.branches.getD v []).toFinset) := by
  have huv_lt := elemWallEdgePairs_lt_2QQ k
  have huv_ne : (elemWallEdgePairs Q)[k].1 ≠ (elemWallEdgePairs Q)[k].2 :=
    ne_of_lt (elemWallEdgePairs_lt (List.getElem_mem k.2))
  have hk_getD : (elemWallEdgePairs Q).getD k.1 (0, 0) = (elemWallEdgePairs Q)[k] := we_getD_lt k.2
  constructor
  · have hmem : k.1 ∈ weIncList Q (elemWallEdgePairs Q).length (elemWallEdgePairs Q)[k].1 := by
      unfold weIncList
      rw [List.mem_filter]
      exact ⟨List.mem_range.mpr k.2, by rw [hk_getD]; simp⟩
    obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hmem
    have hok := (hall _ huv_lt.1).2.1 r hr
    dsimp only at hok
    rw [hget, hk_getD] at hok
    simpa only [↓reduceIte] using hok
  · have hmem : k.1 ∈ weIncList Q (elemWallEdgePairs Q).length (elemWallEdgePairs Q)[k].2 := by
      unfold weIncList
      rw [List.mem_filter]
      exact ⟨List.mem_range.mpr k.2, by rw [hk_getD]; simp⟩
    obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hmem
    have hok := (hall _ huv_lt.2).2.1 r hr
    dsimp only at hok
    rw [hget, hk_getD] at hok
    simpa only [huv_ne, ↓reduceIte] using hok

private abbrev weEmitWallNames : List String :=
  ["Q", "numE", "medP", "joinIdsP", "a1OffP", "a1LenP", "a2OffP", "a2LenP", "poolP", "wOutP",
   "nWall", "u", "x", "pos", "k", "off1", "l1", "off2", "l2", "jEid"]

/-- Second half of `weEmitWall_meets`: writes `numE`, loops over all wall edges calling
`emitPathP`, and returns the total wall encoding length. -/
private lemma weEmitWall_paths {w : ℕ} {p : Program} {emitPathP : ℕ}
    (hep : Meets w p emitPathP ((weEmitOnePathSpec w).withCost fun s _ => 90 * (s.l1 + s.l2) + 180))
    {s : WeEmitWallInput}
    {medP joinIdsP a1OffP a1LenP a2OffP a2LenP poolP wOutP : ℕ} {wb1 : List ℕ}
    (hQ : 2 ≤ s.Q) (hRg : s.R.graph = grid (2 * s.Q) (2 * s.Q))
    (hW : s.W_row.IsValid s.J s.Z s.R)
    (hrecInv : WallEdgeRecInv s.J s.W_row s.Q (elemWallEdgePairs s.Q).length s.st s.joinIds s.c1Of s.c2Of)
    (hmedL : s.meds.length = 2 * s.Q * s.Q)
    (ha1O : s.arms.a1Off.length = 3 * s.Q * s.Q) (ha1L : s.arms.a1Len.length = 3 * s.Q * s.Q)
    (ha2O : s.arms.a2Off.length = 3 * s.Q * s.Q) (ha2L : s.arms.a2Len.length = 3 * s.Q * s.Q)
    (hpoolL : s.arms.pool.length = 6 * s.J.n) (hpPos : s.poolPos ≤ 6 * s.J.n)
    (hall : ∀ u < 2 * s.Q * s.Q,
      BranchSlotOk s.J s.W_row s.Q u s.st s.c1Of s.c2Of (s.meds.getD u 0) s.arms s.poolPos)
    (hcapF : wallOutCap s.J.n s.Q < 2 ^ w) (h6nF : 6 * s.J.n < 2 ^ w) (h8Q : 8 * s.Q * s.Q < 2 ^ w)
    (hwb1L : wb1.length = wallOutCap s.J.n s.Q)
    (htk1a : wb1.take (2 + 2 * s.Q * s.Q) = [s.Q, 2 * s.Q * s.Q] ++ s.meds) :
    let Q := s.Q
    let nWall := 2 * Q * Q
    let numE := (elemWallEdgePairs Q).length
    let cap := wallOutCap s.J.n Q
    SE w p weEmitWallNames
      [Q, numE, medP, joinIdsP, a1OffP, a1LenP, a2OffP, a2LenP, poolP, wOutP,
       nWall, nWall, 0, 0, 0, 0, 0, 0, 0, 0]
      (28 * (↑nWall - ↑nWall) + 50 * (↑cap - (2 + ↑nWall)) + 260 * ↑numE + 70)
      [Assn.list medP s.meds, Assn.list joinIdsP s.joinIds,
       Assn.list a1OffP s.arms.a1Off, Assn.list a1LenP s.arms.a1Len,
       Assn.list a2OffP s.arms.a2Off, Assn.list a2LenP s.arms.a2Len,
       Assn.list poolP s.arms.pool, Assn.list wOutP wb1]
      (Stmt.assign 13 (Expr.bin BinOp.add (Expr.const 2) (Expr.reg 10)) ;;
       Stmt.store (Expr.bin BinOp.add (Expr.reg 9) (Expr.reg 13)) (Expr.reg 1) ;;
       Stmt.assign 13 (Expr.bin BinOp.add (Expr.reg 13) (Expr.const 1)) ;;
       forRange 14 (Expr.const 0) (Expr.reg 1)
         (Stmt.assign 15 (Expr.bin BinOp.add (Expr.reg 4) (Expr.reg 14)).load ;;
          Stmt.assign 16 (Expr.bin BinOp.add (Expr.reg 5) (Expr.reg 14)).load ;;
          Stmt.assign 17 (Expr.bin BinOp.add (Expr.reg 6) (Expr.reg 14)).load ;;
          Stmt.assign 18 (Expr.bin BinOp.add (Expr.reg 7) (Expr.reg 14)).load ;;
          Stmt.assign 19 (Expr.bin BinOp.add (Expr.reg 3) (Expr.reg 14)).load ;;
          Stmt.call 13 emitPathP [Expr.reg 8, Expr.reg 15, Expr.reg 16, Expr.reg 17, Expr.reg 18, Expr.reg 19, Expr.reg 9, Expr.reg 13] ;;
          Stmt.assign 15 (Expr.const 0) ;; Stmt.assign 16 (Expr.const 0) ;;
          Stmt.assign 17 (Expr.const 0) ;; Stmt.assign 18 (Expr.const 0) ;; Stmt.assign 19 (Expr.const 0)) ;;
       Stmt.ret (Expr.reg 13))
      (fun o _ =>
        ((weEmitWallSpec w).withCost fun s _ => 300 * s.J.n + 1250 * (s.Q * s.Q) + 120).post s
          [Q, numE, medP, joinIdsP, a1OffP, a1LenP, a2OffP, a2LenP, poolP, wOutP] o.value) := by
  intro Q nWall numE cap
  have ha1O' : s.arms.a1Off.length = 3 * Q * Q := ha1O
  have ha1L' : s.arms.a1Len.length = 3 * Q * Q := ha1L
  have ha2O' : s.arms.a2Off.length = 3 * Q * Q := ha2O
  have ha2L' : s.arms.a2Len.length = 3 * Q * Q := ha2L
  have hmedL' : s.meds.length = nWall := hmedL
  have hw1 : 1 < 2 ^ w := by wr_nlinarith only [hQ, h8Q]
  wr_set medOf : Fin nWall → ℕ := fun u => s.meds.getD u.1 0
  wr_set joinId : Fin numE → ℕ := fun k => s.joinIds.getD k.1 0
  wr_set arm1 : Fin numE → Path := fun k =>
    decodePoolArm s.arms.pool (s.arms.a1Off.getD k.1 0) (s.arms.a1Len.getD k.1 0)
  wr_set arm2 : Fin numE → Path := fun k =>
    decodePoolArm s.arms.pool (s.arms.a2Off.getD k.1 0) (s.arms.a2Len.getD k.1 0)
  wr_set W := wallOfBranchArms Q medOf joinId arm1 arm2
  have hW_cap : W.encode.length ≤ cap := by
    refine wallOfBranchArms_encode_length_le hQ hRg hW medOf joinId arm1 arm2 (fun k => ?_) (fun k => ?_)
    · have hk := (we_edge_slot_ok hall k).1
      exact ⟨hk.2.2.1.2.1, hk.2.2.1.2.2.1, hk.2.2.2.2.2⟩
    · have hk := (we_edge_slot_ok hall k).2
      exact ⟨hk.2.2.1.2.1, hk.2.2.1.2.2.1, hk.2.2.2.2.2⟩
  have hW_vmap : W.vertMap = s.meds := by
    apply List.ext_getElem (by simp [W, wallOfBranchArms, hmedL, nWall, Q])
    intro i h1 h2
    simp only [W, wallOfBranchArms, List.getElem_map, List.getElem_finRange, medOf]
    exact we_getD_lt h2
  have hcap_ge : 2 + nWall + 1 ≤ cap := by
    have h28 : 2 * Q * Q ≤ 8 * Q * Q := by wr_nlinarith only [hQ]
    unfold cap wallOutCap nWall; wr_omega
  have hwb1L' : wb1.length = cap := hwb1L
  dsimp only [weEmitWallNames]
  sep_step -- pos := 2 + nWall
  sep_step -- mem[wOutP + pos] := numE
  sep_step with hpos1; subst hpos1 -- pos := pos + 1
  have htk1' : (wb1.set (2 + nWall) numE).take (2 + nWall + 1) =
      [Q, nWall] ++ s.meds ++ [numE] := by
    rw [we_take_set_append (by wr_omega), htk1a]
  let pathsPref (k : ℕ) : List ℕ := (W.edgePaths.take k).flatMap Path.encode
  let pathsRem (k : ℕ) : List ℕ := (W.edgePaths.drop k).flatMap Path.encode
  have hW_eL : W.edgePaths.length = numE := by simp [W, wallOfBranchArms, numE]
  have hW_enc_eq : W.encode = [Q, nWall] ++ s.meds ++ [numE] ++ pathsPref numE := by
    have htakeW : W.edgePaths.take numE = W.edgePaths := List.take_of_length_le (by rw [hW_eL])
    simp only [LabelledWall.encode, pathsPref, htakeW, hW_vmap, hW_eL, encList, hmedL,
      List.cons_append, List.nil_append, List.append_assoc]
    rfl
  have hpref_rem : ∀ k ≤ numE, (pathsPref k).length + (pathsRem k).length = (pathsPref numE).length := by
    intro k hk
    dsimp only [pathsPref, pathsRem]
    rw [← List.length_append, ← List.flatMap_append, List.take_append_drop,
        List.take_of_length_le (by rw [hW_eL])]
  have hW_tot_bd : 2 + nWall + 1 + (pathsPref numE).length ≤ cap := by
    have := hW_cap
    rw [hW_enc_eq] at this
    simp only [List.length_append, List.length_cons, List.length_nil, hmedL] at this
    wr_omega
  sep_for (fun k (wb : List ℕ) =>
      ⟨[Q, numE, medP, joinIdsP, a1OffP, a1LenP, a2OffP, a2LenP, poolP, wOutP,
        nWall, nWall, 0, 2 + nWall + 1 + (pathsPref k).length, k, 0, 0, 0, 0, 0],
        k ≤ numE ∧ wb.length = cap ∧
          wb.take (2 + nWall + 1 + (pathsPref k).length) =
            [Q, nWall] ++ s.meds ++ [numE] ++ pathsPref k,
        50 * (pathsRem k).length + 245 * (numE - k) + 30,
        [Assn.list medP s.meds, Assn.list joinIdsP s.joinIds,
         Assn.list a1OffP s.arms.a1Off, Assn.list a1LenP s.arms.a1Len,
         Assn.list a2OffP s.arms.a2Off, Assn.list a2LenP s.arms.a2Len,
         Assn.list poolP s.arms.pool, Assn.list wOutP wb]⟩) with wb2
  · have hwbL := hinv_1; have htk := hinv_2
    have hk_3QQ : k < 3 * Q * Q := lt_of_lt_of_le hhi (elemWallEdgePairs_length_le_3QQ Q)
    have hkf := we_edge_slot_ok hall ⟨k, hhi⟩
    have hl1_ge : 1 ≤ s.arms.a1Len.getD k 0 := hkf.1.1
    have hl2_ge : 1 ≤ s.arms.a2Len.getD k 0 := hkf.2.1
    have ho1_le : s.arms.a1Off.getD k 0 + s.arms.a1Len.getD k 0 + (s.arms.a1Len.getD k 0 - 1) ≤ s.poolPos := hkf.1.2.1
    have ho2_le : s.arms.a2Off.getD k 0 + s.arms.a2Len.getD k 0 + (s.arms.a2Len.getD k 0 - 1) ≤ s.poolPos := hkf.2.2.1
    clear hkf
    have hk_path : W.edgePaths[k]'(by rw [hW_eL]; exact hhi) =
        joinPaths (arm1 ⟨k, hhi⟩) (joinId ⟨k, hhi⟩) (reversePath (arm2 ⟨k, hhi⟩)) := by
      simp [W, wallOfBranchArms]
    have hpref_step : pathsPref (k + 1) =
        pathsPref k ++ (joinPaths (arm1 ⟨k, hhi⟩) (joinId ⟨k, hhi⟩) (reversePath (arm2 ⟨k, hhi⟩))).encode := by
      dsimp only [pathsPref]
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hW_eL]; exact hhi),
          Option.toList_some, List.flatMap_append, List.flatMap_singleton, hk_path]
    have hP_len : (joinPaths (arm1 ⟨k, hhi⟩) (joinId ⟨k, hhi⟩) (reversePath (arm2 ⟨k, hhi⟩))).encode.length =
        1 + 2 * s.arms.a1Len.getD k 0 + 2 * s.arms.a2Len.getD k 0 := by
      simp only [arm1, arm2, Path.encode, joinPaths, reversePath, decodePoolArm, encList,
        List.length_append, List.length_cons, List.length_reverse, List.length_take, List.length_drop]
      wr_omega
    have hrem_step : (pathsRem k).length =
        1 + 2 * s.arms.a1Len.getD k 0 + 2 * s.arms.a2Len.getD k 0 + (pathsRem (k + 1)).length := by
      have h1 := hpref_rem k (Nat.le_of_lt hhi)
      have h2 := hpref_rem (k + 1) hhi
      rw [hpref_step, List.length_append, hP_len] at h2; wr_omega
    have hfit_k : 2 + nWall + 1 + (pathsPref k).length + 1 +
        2 * s.arms.a1Len.getD k 0 + 2 * s.arms.a2Len.getD k 0 ≤ cap := by
      have h1 := hpref_rem (k + 1) hhi
      rw [hpref_step, List.length_append, hP_len] at h1; wr_omega
    have hk_join : k < s.joinIds.length := by rw [hrecInv.2.2.2.2.2.1]; exact hk_3QQ
    clear hk_path hW_cap hW_vmap hW_enc_eq hpref_rem hW_tot_bd hall hrecInv hW hRg htk1a htk1'
    sep_step with ho1; rw [← we_getD_lt (d := 0) (by wr_omega : k < s.arms.a1Off.length)] at ho1; subst ho1
    sep_step with hl1; rw [← we_getD_lt (d := 0) (by wr_omega : k < s.arms.a1Len.length)] at hl1; subst hl1
    sep_step with ho2; rw [← we_getD_lt (d := 0) (by wr_omega : k < s.arms.a2Off.length)] at ho2; subst ho2
    sep_step with hl2; rw [← we_getD_lt (d := 0) (by wr_omega : k < s.arms.a2Len.length)] at hl2; subst hl2
    sep_step with hjE; rw [← we_getD_lt (d := 0) hk_join] at hjE; subst hjE
    sep_step from (⟨s.arms.pool, s.arms.a1Off.getD k 0, s.arms.a1Len.getD k 0,
      s.arms.a2Off.getD k 0, s.arms.a2Len.getD k 0, s.joinIds.getD k 0,
      wb2, 2 + nWall + 1 + (pathsPref k).length⟩ : WeEmitOnePathInput) with hP_len' hwb'L hwb'tk
    sep_step; sep_step; sep_step; sep_step
    have hpos_eq : 2 + nWall + 1 + (pathsPref k).length +
        (joinPaths (decodePoolArm s.arms.pool (s.arms.a1Off.getD k 0) (s.arms.a1Len.getD k 0))
          (s.joinIds.getD k 0)
          (reversePath (decodePoolArm s.arms.pool (s.arms.a2Off.getD k 0) (s.arms.a2Len.getD k 0)))).encode.length =
        2 + nWall + 1 + (pathsPref (k + 1)).length := by
      rw [hpref_step, List.length_append]
      change 2 + nWall + 1 + (pathsPref k).length +
          (joinPaths (arm1 ⟨k, hhi⟩) (joinId ⟨k, hhi⟩) (reversePath (arm2 ⟨k, hhi⟩))).encode.length =
        2 + nWall + 1 + ((pathsPref k).length +
          (joinPaths (arm1 ⟨k, hhi⟩) (joinId ⟨k, hhi⟩) (reversePath (arm2 ⟨k, hhi⟩))).encode.length)
      wr_omega
    rw [hpos_eq] at hwb'tk hpos
    subst hpos
    sep_run
    rw [hwb'tk, htk, hpref_step, List.append_assoc]
  · have hwb2L := hinv_1; have htk2 := hinv_2
    have hW_len : W.encode.length = 2 + nWall + 1 + (pathsPref numE).length := by
      rw [hW_enc_eq]; simp [hmedL']; wr_omega
    rw [← hW_len, ← hW_enc_eq] at htk2
    have hwb_split : wb2 = W.encode ++ wb2.drop W.encode.length := by
      conv_lhs => rw [← List.take_append_drop W.encode.length wb2]
      rw [htk2]
    have hdrop_L : (wb2.drop W.encode.length).length = cap - W.encode.length := by
      rw [List.length_drop, hwb2L]
    rw [hwb_split]
    sep_apply Assn.list_append wOutP W.encode (wb2.drop W.encode.length)
    sep_apply Assn.list_le_block (a := wOutP + W.encode.length) hdrop_L
    sep_run
    exact hW_len.symm
  · have hrem0 : (pathsRem 0).length ≤ cap - (2 + nWall) := by
      have h := hpref_rem 0 (Nat.zero_le numE)
      have h0 : (pathsPref 0).length = 0 := by simp [pathsPref]
      wr_omega
    simp only [Nat.sub_zero, Int.ofNat_zero, sub_zero]
    wr_omega
  · simpa [pathsPref] using htk1'

theorem weEmitWall_meets {w : ℕ} {p : Program} {f emitPathP : ℕ}
    (hp : p.procs[f]? = some (weEmitWall emitPathP))
    (hep : Meets w p emitPathP ((weEmitOnePathSpec w).withCost fun s _ => 90 * (s.l1 + s.l2) + 180)) :
    Meets w p f ((weEmitWallSpec w).withCost fun s _ =>
      300 * s.J.n + 1250 * (s.Q * s.Q) + 120) := by
  sep_enter s with hJ hQ hRg hW hrecInv hmedL ha1O ha1L ha2O ha2L hpoolL hpPos hall hcapF h6nF h8Q
  have hw1 : 1 < 2 ^ w := by wr_nlinarith
  wr_set Q := s.Q
  wr_set nWall := 2 * Q * Q
  have h2Q_fit : 2 * Q < 2 ^ w := by wr_nlinarith
  have h2QQ_fit : 2 * Q * Q < 2 ^ w := by wr_nlinarith
  wr_set numE := (elemWallEdgePairs Q).length
  wr_set cap := wallOutCap s.J.n Q
  have hcap_ge : 2 + nWall + 1 ≤ cap := by
    have h28 : 2 * Q * Q ≤ 8 * Q * Q := by wr_nlinarith
    unfold cap wallOutCap nWall; wr_omega
  sep_apply we_list_of_block wOutP cap
  have hwb0L : buf.length = cap := by assumption
  sep_step with hnW_s; rw [show 2 * Q * Q = nWall from rfl] at hnW_s; subst hnW_s
  sep_step
  sep_step
  have htk0 : ((buf.set 0 Q).set 1 nWall).take 2 = [Q, nWall] := by
    rw [we_take_set_append (by simp [hwb0L]; wr_omega), we_take_set_append (by wr_omega),
        List.take_zero, List.nil_append]; rfl
  sep_for (fun u (wb : List ℕ) =>
      ⟨[Q, numE, medP, joinIdsP, a1OffP, a1LenP, a2OffP, a2LenP, poolP, wOutP, nWall, u, 0, 0, 0, 0, 0, 0, 0, 0],
        u ≤ nWall ∧ wb.length = cap ∧ wb.take (2 + u) = [Q, nWall] ++ s.meds.take u,
        28 * (nWall - u) + 50 * (cap - (2 + nWall)) + 260 * numE + 70,
        [Assn.list medP s.meds, Assn.list joinIdsP s.joinIds,
         Assn.list a1OffP s.arms.a1Off, Assn.list a1LenP s.arms.a1Len,
         Assn.list a2OffP s.arms.a2Off, Assn.list a2LenP s.arms.a2Len,
         Assn.list poolP s.arms.pool, Assn.list wOutP wb]⟩) with wb1
  · have hwbL := hinv_1; have htk := hinv_2
    sep_step with hx; subst hx
    sep_step
    sep_run
    rw [show 2 + (u + 1) = (2 + u) + 1 by wr_omega, show u + 2 = 2 + u by wr_omega,
        we_take_set_append (by wr_omega), htk,
        List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some, List.append_assoc]
  · have hwb1L := hinv_1; have htk1 := hinv_2
    have htk1a : wb1.take (2 + nWall) = [Q, nWall] ++ s.meds := by
      rwa [List.take_of_length_le (l := s.meds) (by wr_omega)] at htk1
    exact weEmitWall_paths hep hQ hRg hW hrecInv hmedL ha1O ha1L ha2O ha2L hpoolL hpPos hall
      hcapF h6nF h8Q hwb1L htk1a
  · have hnumE_le : numE ≤ 3 * Q * Q := elemWallEdgePairs_length_le_3QQ Q
    have h826 : 8 * Q * Q = 2 * Q * Q + 6 * Q * Q := by ring
    have hcap_def : cap = 6 * s.J.n + 8 * Q * Q + 4 := rfl
    have h2Q : nWall = 2 * (Q * Q) := by dsimp [nWall]; ring
    have h6Q : 6 * Q * Q = 6 * (Q * Q) := by ring
    have h3Q : 3 * Q * Q = 3 * (Q * Q) := by ring
    have hQ2_ge : 4 ≤ Q * Q := by wr_nlinarith only [hQ]
    clear * - hnumE_le h826 hcap_def h2Q h6Q h3Q hQ2_ge
    simp only [Nat.sub_zero, Int.ofNat_zero, sub_zero]
    wr_omega

end MinorDecomp

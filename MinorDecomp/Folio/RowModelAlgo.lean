module

public import MinorDecomp.Folio.BranchConnAlgo
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM bounded row model checker (Item 1 of Lemma 14.1)

Implements and verifies:
1. `assignIsModelProg`: implements `assignIsRowModel H a R cls` using `labelOfName a R` and
   `branchConnProg` (from `BranchConnAlgo.lean`).
2. `rowHasModelProg`: enumerates `cls ∈ allLists (R.graph.n + 1) H.n` via `gfOdomNext` and returns
   `1` iff `rowHasModelBool H a R = true`.
3. `rowModelMod`: deterministic `Module String` bundling `rm_branchConn`, `rm_assignIsModel`, and
   `rm_rowHasModel`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: `hasEdgeBetweenProg` and `assignIsModelProg` — deciding `assignIsRowModel H a R cls` -/

/-- Decides whether there exist `x, y < hN` with `cls[x] = eu`, `cls[y] = ev`, and `(x, y)` adjacent
in `flatAdjMat H`, in `O(hN²)` steps. -/
wram_def hasEdgeBetweenProg (hN, hMat, cls, eu, ev) {
  x := 0
  while x < hN {
    cx := mem[cls + x]
    if cx == eu {
      y := 0
      while y < hN {
        cy := mem[cls + y]
        if cy == ev {
          adj := mem[hMat + x * hN + y]
          if adj == 1 {
            return 1
          } else {
            skip
          }
        } else {
          skip
        }
        y := y + 1
      }
    } else {
      skip
    }
    x := x + 1
  }
  return 0
}

def hasEdgeBetweenProp (H : Graph) (cls : List ℕ) (eu ev : ℕ) : Prop :=
  ∃ x, ∃ hx : x < H.n, cls.getD x (eu + 1) = eu ∧
    ∃ y, ∃ hy : y < H.n, cls.getD y (ev + 1) = ev ∧
      (flatAdjMat H)[x * H.n + y]'(by rw [flatAdjMat_length]; wr_nlinarith) = 1

def hasEdgeBetweenSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ × ℕ) where
  pre := fun (H, cls, eu, ev) args => ⨆ (hMat : ℕ) (clsPtr : ℕ),
    ⌜args = [H.n, hMat, clsPtr, eu, ev] ∧
      cls.length = H.n ∧
      hMat + H.n * H.n < 2 ^ w ∧
      clsPtr + H.n < 2 ^ w ∧
      H.n + 2 < 2 ^ w ∧ eu < 2 ^ w ∧ ev < 2 ^ w⌝ *
    Assn.list hMat (flatAdjMat H) *
    Assn.list clsPtr cls
  post := fun (H, cls, eu, ev) args res => ⨆ (hMat : ℕ) (clsPtr : ℕ),
    ⌜args = [H.n, hMat, clsPtr, eu, ev] ∧
      ((res = 1 ∧ hasEdgeBetweenProp H cls eu ev) ∨
       (res = 0 ∧ ¬ hasEdgeBetweenProp H cls eu ev))⌝ *
    Assn.list hMat (flatAdjMat H) *
    Assn.list clsPtr cls

def hasEdgeBetweenCost (hN : ℕ) : ℕ :=
  56 * hN * hN + 40 * hN + 35

private lemma gridIdx_lt {x y n : ℕ} (hx : x < n) (hy : y < n) : x * n + y < n * n :=
  calc x * n + y < x * n + n := Nat.add_lt_add_left hy _
    _ = (x + 1) * n := by rw [Nat.succ_mul]
    _ ≤ n * n := Nat.mul_le_mul_right n hx

private theorem se_of_seq_ex_ret {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s t : Stmt} {α : Type} {l' : α → List ℕ} {P : α → Prop}
    {c' : α → ℤ} {Hs' : α → List Assn} {Q : Outcome → Regs → Assn}
    (h₁ : SE w p names l (c - 1) Hs s fun o ρ => match o with
      | .normal => ⨆ x : α, ⌜o = .normal ∧ P x ∧ ρ = argRegs (l' x)⌝ * $ (c' x) * (Hs' x).prod
      | .returned v => Q (.returned v) ρ)
    (h₂ : ∀ x, P x → SE w p names (l' x) (c' x) (Hs' x) t Q) :
    SE w p names l c Hs (.seq s t) Q := by
  refine (Tri.seq h₁
    (Tri.exists_pre fun x => (Tri.pure_pre fun hP => h₂ x hP).mono_pre fun ρ =>
      le_of_eq (by rw [Assn.pure_and, Assn.pure_and, eq_true rfl, Assn.pure_true, one_mul]; ac_rfl))
    fun v ρ => Assn.le_mul_gc _).mono_pre fun ρ => ?_
  rw [Assn.pre_pay _ _ c 1]

private theorem se_of_seq_ret {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s t : Stmt} {l' : List ℕ} {P : Prop}
    {c' : ℤ} {Hs' : List Assn} {Q : Outcome → Regs → Assn}
    (h₁ : SE w p names l (c - 1) Hs s fun o ρ => match o with
      | .normal => ⌜o = .normal ∧ P ∧ ρ = argRegs l'⌝ * $ c' * Hs'.prod
      | .returned v => Q (.returned v) ρ)
    (h₂ : P → SE w p names l' c' Hs' t Q) :
    SE w p names l c Hs (.seq s t) Q := by
  refine (Tri.seq h₁
    ((Tri.pure_pre h₂).mono_pre fun ρ =>
      le_of_eq (by rw [Assn.pure_and, Assn.pure_and, eq_true rfl, Assn.pure_true, one_mul]; ac_rfl))
    fun v ρ => Assn.le_mul_gc _).mono_pre fun ρ => ?_
  rw [Assn.pre_pay _ _ c 1]

set_option maxHeartbeats 800000 in
theorem hasEdgeBetween_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some hasEdgeBetweenProg) :
    Meets w prog f ((hasEdgeBetweenSpec w).withCost fun x _ => hasEdgeBetweenCost x.1.n) := by
  sep_enter ⟨H, cls, eu, ev⟩ with hcls hmatW hclsW hNW heuW hevW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hmat_len : (flatAdjMat H).length = H.n * H.n := flatAdjMat_length H
  sep_step -- x := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let x := st.1; let cx_ := st.2.1; let y_ := st.2.2.1; let cy_ := st.2.2.2.1; let adj_ := st.2.2.2.2
      ⟨[H.n, hMat, clsPtr, eu, ev, x, cx_, y_, cy_, adj_],
       x ≤ H.n ∧
         (∀ x0 (hx0 : x0 < H.n), x0 < x → cls[x0]'(by wr_omega) = eu →
           ∀ y0 (hy0 : y0 < H.n), cls[y0]'(by wr_omega) = ev →
             (flatAdjMat H)[x0 * H.n + y0]'(by rw [flatAdjMat_length]; exact gridIdx_lt hx0 hy0) ≠ 1),
       (H.n - x) * (56 * H.n + 40) + 20,
       [Assn.list hMat (flatAdjMat H), Assn.list clsPtr cls]⟩)
    (fun st => H.n - st.1)
    from (0, 0, 0, 0, 0)
    with ⟨x, cx_, y_, cy_, adj_⟩
  · have hx_lt : x < H.n := by wr_omega
    sep_step -- cx := mem[cls + x]
    refine se_of_seq_ex_ret
      (α := ℕ × ℕ × ℕ)
      (l' := fun r => [H.n, hMat, clsPtr, eu, ev, x, cls[x]'(by wr_omega), r.1, r.2.1, r.2.2])
      (P := fun _ =>
        cls[x]'(by wr_omega) = eu →
          ∀ y0 (hy0 : y0 < H.n), cls[y0]'(by wr_omega) = ev →
            (flatAdjMat H)[x * H.n + y0]'(by rw [flatAdjMat_length]; exact gridIdx_lt hx_lt hy0) ≠ 1)
      (c' := fun _ => (H.n - (x + 1)) * (56 * H.n + 40) + 26)
      (Hs' := fun _ => [Assn.list hMat (flatAdjMat H), Assn.list clsPtr cls])
      ?_ ?_
    · sep_step -- if cx == eu
      · sep_step -- y := 0
        sep_while
          (fun (st2 : ℕ × ℕ × ℕ) =>
            let y := st2.1; let cy2 := st2.2.1; let adj2 := st2.2.2
            ⟨[H.n, hMat, clsPtr, eu, ev, x, cls[x]'(by wr_omega), y, cy2, adj2],
             y ≤ H.n ∧
               (∀ y0 (hy0 : y0 < H.n), y0 < y → cls[y0]'(by wr_omega) = ev →
                 (flatAdjMat H)[x * H.n + y0]'(by rw [flatAdjMat_length]; exact gridIdx_lt hx_lt hy0) ≠ 1),
             54 * (H.n - y) + 8 + (H.n - (x + 1)) * (56 * H.n + 40) + 26,
             [Assn.list hMat (flatAdjMat H), Assn.list clsPtr cls]⟩)
          (fun st2 => H.n - st2.1)
          from (0, cy_, adj_)
          with ⟨y, cy2, adj2⟩
        · have hy_lt : y < H.n := by wr_omega
          have hidx_xy : x * H.n + y < H.n * H.n := gridIdx_lt hx_lt hy_lt
          sep_step -- cy := mem[cls + y]
          refine se_of_seq_ex_ret
            (α := ℕ)
            (l' := fun adj' => [H.n, hMat, clsPtr, eu, ev, x, cls[x]'(by wr_omega), y, cls[y]'(by wr_omega), adj'])
            (P := fun _ =>
              cls[y]'(by wr_omega) = ev →
                (flatAdjMat H)[x * H.n + y]'(by rw [flatAdjMat_length]; exact hidx_xy) ≠ 1)
            (c' := fun _ => 54 * (H.n - (y + 1)) + 16 + (H.n - (x + 1)) * (56 * H.n + 40) + 26)
            (Hs' := fun _ => [Assn.list hMat (flatAdjMat H), Assn.list clsPtr cls])
            ?_ ?_
          · sep_step -- if cy == ev
            · sep_step -- adj := mem[hMat + x*hN + y]
              sep_step -- if adj == 1
              · sep_step -- return 1
                · have hnn : (0 : ℤ) ≤ ((H.n : ℤ) - (↑x + 1)) * (56 * ↑H.n + 40) :=
                    mul_nonneg (by wr_omega) (by positivity)
                  wr_omega
                · left; refine ⟨rfl, x, hx_lt, ?_, y, hy_lt, ?_, by wr_omega⟩
                  · rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
                  · rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
              · sep_step -- skip
            · sep_step -- skip
          · intro adj' hy_ok
            sep_step -- y := y + 1
            · intro y0 hy0 hy0_lt hcy0
              by_cases hyy : y0 = y
              · subst hyy; exact hy_ok hcy0
              · exact hinv_2_1 y0 hy0 (by wr_omega) hcy0
        · dsimp [Expr.size]; wr_omega
      · sep_step -- skip
    · intro ⟨y', cy', adj'⟩ hx_ok
      sep_step -- x := x + 1
      · intro x0 hx0 hx0_lt hcx0 y0 hy0 hcy0
        by_cases hxx : x0 = x
        · subst hxx; exact hx_ok hcx0 y0 hy0 hcy0
        · exact hinv_1 x0 hx0 (by wr_omega) hcx0 y0 hy0 hcy0
  · have hxeq : x = H.n := by wr_omega
    subst hxeq
    sep_step -- return 0
    · right; refine ⟨rfl, ?_⟩
      rintro ⟨x0, hx0, hcx0, y0, hy0, hcy0, hadj⟩
      rw [List.getD_eq_getElem _ _ (by wr_omega)] at hcx0 hcy0
      exact hinv_1 x0 hx0 hx0 hcx0 y0 hy0 hcy0 hadj
  · unfold hasEdgeBetweenCost; push_cast
    have h0 : ((H.n : ℤ) - 0) * (56 * H.n + 40) = 56 * (↑H.n * ↑H.n) + 40 * ↑H.n := by ring
    have h1 : (56 * (H.n : ℤ) * H.n + 40 * H.n + 35) = 56 * (↑H.n * ↑H.n) + 40 * ↑H.n + 35 := by ring
    rw [h0, h1]; wr_omega

/-- Word-RAM procedure deciding `assignIsRowModel H a R cls` given `flatAdjMat H`, `R.graph.encode`,
and `labelOfName a R`. -/
wram_def assignIsModelProg (connP edgeP : ℕ) (a, hN, hMat, rN, rM, rPtr, rLbl, cls, vis0, vis1) {
  i := 0
  while i < a {
    ci := mem[cls + i]
    li := mem[rLbl + i]
    if ci < rN {
      if li == ci {
        skip
      } else {
        return 0
      }
    } else {
      if li == rN {
        skip
      } else {
        return 0
      }
    }
    i := i + 1
  }
  u := 0
  while u < rN {
    ok := connP(hN, hMat, cls, u, vis0, vis1)
    if ok == 0 {
      return 0
    } else {
      skip
    }
    u := u + 1
  }
  j := 0
  while j < rM {
    ePos := rPtr + 2 + j + j
    eu := mem[ePos]
    ev := mem[ePos + 1]
    found := edgeP(hN, hMat, cls, eu, ev)
    if found == 0 {
      return 0
    } else {
      skip
    }
    j := j + 1
  }
  return 1
}

def assignIsModelSpec (w : ℕ) : Spec (ℕ × Graph × ConcreteRow × List ℕ) where
  pre := fun (a, H, R, cls) args => ⨆ (hMat : ℕ) (rPtr : ℕ) (rLbl : ℕ) (clsPtr : ℕ) (vis0 : ℕ) (vis1 : ℕ),
    ⌜args = [a, H.n, hMat, R.graph.n, R.graph.m, rPtr, rLbl, clsPtr, vis0, vis1] ∧
      R.IsValid a ∧ a ≤ H.n ∧ cls.length = H.n ∧
      hMat + H.n * H.n < 2 ^ w ∧
      rPtr + R.graph.encode.length < 2 ^ w ∧
      rLbl + a < 2 ^ w ∧
      clsPtr + H.n < 2 ^ w ∧
      vis0 + H.n < 2 ^ w ∧ vis1 + H.n < 2 ^ w ∧
      H.n + 2 < 2 ^ w ∧ R.graph.n + 2 < 2 ^ w ∧ R.graph.m + 2 < 2 ^ w ∧ a + 2 < 2 ^ w⌝ *
    Assn.list hMat (flatAdjMat H) *
    Assn.list rPtr R.graph.encode *
    Assn.list rLbl (labelOfName a R) *
    Assn.list clsPtr cls *
    Assn.block vis0 H.n *
    Assn.block vis1 H.n
  post := fun (a, H, R, cls) args res => ⨆ (hMat : ℕ) (rPtr : ℕ) (rLbl : ℕ) (clsPtr : ℕ) (vis0 : ℕ) (vis1 : ℕ),
    ⌜args = [a, H.n, hMat, R.graph.n, R.graph.m, rPtr, rLbl, clsPtr, vis0, vis1] ∧
      res = (if assignIsRowModel H a R cls then 1 else 0)⌝ *
    Assn.list hMat (flatAdjMat H) *
    Assn.list rPtr R.graph.encode *
    Assn.list rLbl (labelOfName a R) *
    Assn.list clsPtr cls *
    Assn.block vis0 H.n *
    Assn.block vis1 H.n

def assignIsModelCost (a hN rN rM : ℕ) : ℕ :=
  60 * a + rN * (branchConnCost hN + 40) + rM * (60 * hN * hN + 50 * hN + 90) + 200

private lemma graph_encode_len_eq (G : Graph) : G.encode.length = 2 + 2 * G.m := by
  have hfl : ∀ es : List (ℕ × ℕ), (es.flatMap fun e => [e.1, e.2]).length = 2 * es.length := fun es => by
    induction es with | nil => rfl | cons e t ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]; wr_omega
  change (G.n :: G.m :: G.edges.flatMap fun e => [e.1, e.2]).length = 2 + 2 * G.edges.length
  simp only [List.length_cons, hfl]; wr_omega

private lemma graph_encode_getElem_u (G : Graph) {j : ℕ} (hj : j < G.m) :
    G.encode[2 + j + j]'(by rw [graph_encode_len_eq]; wr_omega) = (G.edges[j]'hj).1 := by
  have hidx : 2 + j + j = ((2 * j) + 1) + 1 := by wr_omega
  change (G.n :: G.m :: G.edges.flatMap fun e => [e.1, e.2])[2 + j + j]'_ = _
  simp only [hidx, List.getElem_cons_succ]
  have hflat : ∀ (es : List (ℕ × ℕ)) (k : ℕ) (hk : k < es.length),
      (es.flatMap fun e => [e.1, e.2])[2 * k]'(by simp; wr_omega) = (es[k]'hk).1 := by
    intro es; induction es with
    | nil => intro _ hk; simp at hk
    | cons e t ih =>
      intro k hk; cases k with
      | zero => simp
      | succ k =>
        simp only [List.flatMap_cons, List.cons_append, show 2 * (k + 1) = (2 * k + 1) + 1 by wr_omega,
          List.getElem_cons_succ]
        exact ih k (by simpa using hk)
  exact hflat G.edges j hj

private lemma graph_encode_getElem_v (G : Graph) {j : ℕ} (hj : j < G.m) :
    G.encode[2 + j + j + 1]'(by rw [graph_encode_len_eq]; wr_omega) = (G.edges[j]'hj).2 := by
  have hidx : 2 + j + j + 1 = ((2 * j + 1) + 1) + 1 := by wr_omega
  change (G.n :: G.m :: G.edges.flatMap fun e => [e.1, e.2])[2 + j + j + 1]'_ = _
  simp only [hidx, List.getElem_cons_succ]
  have hflat : ∀ (es : List (ℕ × ℕ)) (k : ℕ) (hk : k < es.length),
      (es.flatMap fun e => [e.1, e.2])[2 * k + 1]'(by simp; wr_omega) = (es[k]'hk).2 := by
    intro es; induction es with
    | nil => intro _ hk; simp at hk
    | cons e t ih =>
      intro k hk; cases k with
      | zero => simp
      | succ k =>
        simp only [List.flatMap_cons, List.cons_append, show 2 * (k + 1) = (2 * k + 1) + 1 by wr_omega,
          List.getElem_cons_succ]
        exact ih k (by simpa using hk)
  exact hflat G.edges j hj

private def amRest1 (hMat rPtr vis0 vis1 : ℕ) (H : Graph) (R : ConcreteRow) : Assn :=
  Assn.list hMat (flatAdjMat H) * Assn.list rPtr R.graph.encode * Assn.block vis0 H.n * Assn.block vis1 H.n

private lemma amRest1_eq (hMat rPtr vis0 vis1 : ℕ) (H : Graph) (R : ConcreteRow) :
    amRest1 hMat rPtr vis0 vis1 H R =
    Assn.list hMat (flatAdjMat H) * Assn.list rPtr R.graph.encode * Assn.block vis0 H.n * Assn.block vis1 H.n := rfl

private def amRest3 (rLbl vis0 vis1 a : ℕ) (H : Graph) (R : ConcreteRow) : Assn :=
  Assn.list rLbl (labelOfName a R) * Assn.block vis0 H.n * Assn.block vis1 H.n

private lemma amRest3_eq (rLbl vis0 vis1 a : ℕ) (H : Graph) (R : ConcreteRow) :
    amRest3 rLbl vis0 vis1 a H R =
    Assn.list rLbl (labelOfName a R) * Assn.block vis0 H.n * Assn.block vis1 H.n := rfl

set_option maxHeartbeats 800000 in
theorem assignIsModel_meets {w : ℕ} {prog : Program} {f connP edgeP : ℕ}
    (hp : prog.procs[f]? = some (assignIsModelProg connP edgeP))
    (hconn : Meets w prog connP ((branchConnSpec w).withCost fun x _ => branchConnCost x.1.n))
    (hedge : Meets w prog edgeP ((hasEdgeBetweenSpec w).withCost fun x _ => hasEdgeBetweenCost x.1.n)) :
    Meets w prog f ((assignIsModelSpec w).withCost fun x _ =>
      assignIsModelCost x.1 x.2.1.n x.2.2.1.graph.n x.2.2.1.graph.m) := by
  sep_enter ⟨a, H, R, cls⟩ with hR haH hcls hmatW hrW hlblW hclsW hvis0W hvis1W hNW hrNW hrMW haW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hmat_len : (flatAdjMat H).length = H.n * H.n := flatAdjMat_length H
  have hlbl_len : (labelOfName a R).length = a := labelOfName_length a R
  have hrenc_len : R.graph.encode.length = 2 + 2 * R.graph.m := graph_encode_len_eq R.graph
  have hiff := assignIsRowModel_iff_lbl_mat hR haH hcls
  -- Loop 1: check labels on `0 .. a - 1` (pack 4 untouched atoms into `amRest1`)
  sep_apply (amRest1_eq hMat rPtr vis0 vis1 H R).symm
  sep_step -- i := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ) =>
      let i := st.1; let ci_ := st.2.1; let li_ := st.2.2
      ⟨[a, H.n, hMat, R.graph.n, R.graph.m, rPtr, rLbl, clsPtr, vis0, vis1,
        i, ci_, li_, 0, 0, 0, 0, 0, 0, 0],
       i ≤ a ∧
         (∀ k (hk : k < a), k < i →
           let ck := cls[k]'(by wr_omega)
           let lk := (labelOfName a R)[k]'(by simp [labelOfName, hk])
           (ck < R.graph.n ∧ lk = ck) ∨ (R.graph.n ≤ ck ∧ lk = R.graph.n)),
       50 * (a - i) + (R.graph.n * (branchConnCost H.n + 35) +
         R.graph.m * (58 * H.n * H.n + 45 * H.n + 85) + 120),
       [amRest1 hMat rPtr vis0 vis1 H R, Assn.list rLbl (labelOfName a R), Assn.list clsPtr cls]⟩)
    (fun st => a - st.1)
    from (0, 0, 0)
    with ⟨i, ci_, li_⟩
  · have hi_lt : i < a := by wr_omega
    sep_step -- ci := mem[cls + i]
    sep_step -- li := mem[rLbl + i]
    refine se_of_seq_ret
      (l' := [a, H.n, hMat, R.graph.n, R.graph.m, rPtr, rLbl, clsPtr, vis0, vis1,
        i, cls[i]'(by wr_omega), (labelOfName a R)[i]'(by wr_omega), 0, 0, 0, 0, 0, 0, 0])
      (P :=
        (cls[i]'(by wr_omega) < R.graph.n ∧ (labelOfName a R)[i]'(by wr_omega) = cls[i]'(by wr_omega)) ∨
        (R.graph.n ≤ cls[i]'(by wr_omega) ∧ (labelOfName a R)[i]'(by wr_omega) = R.graph.n))
      (c' := 50 * (a - (i + 1)) + (R.graph.n * (branchConnCost H.n + 35) +
        R.graph.m * (58 * H.n * H.n + 45 * H.n + 85) + 132))
      (Hs' := [amRest1 hMat rPtr vis0 vis1 H R, Assn.list rLbl (labelOfName a R), Assn.list clsPtr cls])
      ?_ ?_
    · sep_step -- if ci < rN
      · sep_step -- if li == ci
        · sep_step -- skip
        · have hf : assignIsRowModel H a R cls = false := by
            rw [Bool.eq_false_iff]; intro ht
            rcases (hiff.mp ht).1 i hi_lt with ⟨_, heq⟩ | ⟨hge, _⟩ <;> wr_omega
          sep_apply (amRest1_eq hMat rPtr vis0 vis1 H R)
          sep_step -- return 0
      · sep_step -- if li == rN
        · sep_step -- skip
        · have hf : assignIsRowModel H a R cls = false := by
            rw [Bool.eq_false_iff]; intro ht
            rcases (hiff.mp ht).1 i hi_lt with ⟨hlt, _⟩ | ⟨_, heq⟩ <;> wr_omega
          sep_apply (amRest1_eq hMat rPtr vis0 vis1 H R)
          sep_step -- return 0
    · intro hi_ok
      sep_step -- i := i + 1
      · intro k hka hk
        by_cases hki : k = i
        · subst hki; exact hi_ok
        · exact hinv_1 k hka (by wr_omega)
  · have hlbl_ok : ∀ k (hk : k < a),
        let ck := cls[k]'(by wr_omega)
        let lk := (labelOfName a R)[k]'(by simp [labelOfName, hk])
        (ck < R.graph.n ∧ lk = ck) ∨ (R.graph.n ≤ ck ∧ lk = R.graph.n) :=
      fun k hk => hinv_1 k hk (by wr_omega)
    sep_apply (amRest1_eq hMat rPtr vis0 vis1 H R)
    -- Loop 2: check `branchConnectedBool H cls u` for `u = 0 .. rN - 1`
    sep_step -- u := 0
    sep_while
      (fun (st : ℕ × ℕ) =>
        let u := st.1; let ok_ := st.2
        ⟨[a, H.n, hMat, R.graph.n, R.graph.m, rPtr, rLbl, clsPtr, vis0, vis1,
          i, ci_, li_, u, ok_, 0, 0, 0, 0, 0],
         u ≤ R.graph.n ∧ (∀ w < u, branchConnectedBool H cls w = true),
         (R.graph.n - u) * (branchConnCost H.n + 30) +
           (R.graph.m * (58 * H.n * H.n + 45 * H.n + 85) + 80),
         [Assn.list hMat (flatAdjMat H), Assn.list rPtr R.graph.encode,
          Assn.list rLbl (labelOfName a R), Assn.list clsPtr cls,
          Assn.block vis0 H.n, Assn.block vis1 H.n]⟩)
      (fun st => R.graph.n - st.1)
      from (0, 0)
      with ⟨u, ok_⟩
    · have hu_lt : u < R.graph.n := by wr_omega
      sep_step from (H, cls, u) -- ok := connP(...)
      sep_step -- if ok == 0
      · have hbc_f : branchConnectedBool H cls u = false := by
          cases hb : branchConnectedBool H cls u <;> simp_all
        have hf : assignIsRowModel H a R cls = false := by
          rw [Bool.eq_false_iff]; intro ht
          have := (hiff.mp ht).2.1 u hu_lt
          rw [hbc_f] at this; exact Bool.noConfusion this
        sep_step -- return 0
        · have hsubZ : ((R.graph.n : ℤ) - ↑u) * (↑(branchConnCost H.n) + 30) =
              ((R.graph.n : ℤ) - (↑u + 1)) * (↑(branchConnCost H.n) + 30) + (↑(branchConnCost H.n) + 30) := by ring
          have hnn1 : (0 : ℤ) ≤ ((R.graph.n : ℤ) - (↑u + 1)) * (↑(branchConnCost H.n) + 30) :=
            mul_nonneg (by wr_omega) (by positivity)
          have hnn2 : (0 : ℤ) ≤ ↑R.graph.m * (58 * ↑H.n * ↑H.n + 45 * ↑H.n + 85) := by positivity
          wr_omega
      · have hbc_t : branchConnectedBool H cls u = true := by
          cases hb : branchConnectedBool H cls u <;> simp_all
        sep_step -- skip
        sep_step -- u := u + 1
        · intro w hw
          by_cases hwu : w = u
          · subst hwu; exact hbc_t
          · exact ‹∀ w < u, branchConnectedBool H cls w = true› w (by wr_omega)
    · have hueq : u = R.graph.n := by wr_omega
      subst hueq
      have hconn_ok : ∀ w < R.graph.n, branchConnectedBool H cls w = true :=
        fun w hw => ‹∀ w < R.graph.n, branchConnectedBool H cls w = true› w hw
      -- Loop 3: check joining edges `j = 0 .. rM - 1` (pack 3 untouched atoms into `amRest3`)
      sep_apply (amRest3_eq rLbl vis0 vis1 a H R).symm
      sep_step -- j := 0
      sep_while
        (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
          let j := st.1; let ep_ := st.2.1; let eu_ := st.2.2.1; let ev_ := st.2.2.2.1; let fd_ := st.2.2.2.2
          ⟨[a, H.n, hMat, R.graph.n, R.graph.m, rPtr, rLbl, clsPtr, vis0, vis1,
            i, ci_, li_, R.graph.n, ok_, j, ep_, eu_, ev_, fd_],
           j ≤ R.graph.m ∧
             (∀ k (hk : k < R.graph.m), k < j →
               let e := R.graph.edges[k]'hk
               ∃ x, ∃ hx : x < H.n, cls[x]'(by wr_omega) = e.1 ∧
                 ∃ y, ∃ hy : y < H.n, cls[y]'(by wr_omega) = e.2 ∧
                   (flatAdjMat H)[x * H.n + y]'(by rw [flatAdjMat_length]; exact gridIdx_lt hx hy) = 1),
           (R.graph.m - j) * (58 * H.n * H.n + 45 * H.n + 80) + 35,
           [amRest3 rLbl vis0 vis1 a H R, Assn.list hMat (flatAdjMat H),
            Assn.list rPtr R.graph.encode, Assn.list clsPtr cls]⟩)
        (fun st => R.graph.m - st.1)
        from (0, 0, 0, 0, 0)
        with ⟨j, ep_, eu_, ev_, fd_⟩
      · have hj_lt : j < R.graph.m := by wr_omega
        have hgu := graph_encode_getElem_u R.graph hj_lt
        have hgv := graph_encode_getElem_v R.graph hj_lt
        have he_lt := hR.1.1 (R.graph.edges[j]'hj_lt) (List.getElem_mem hj_lt)
        sep_step -- ePos
        sep_step -- eu
        have heu' : eu = (R.graph.edges[j]'hj_lt).1 := by rw [heu]; convert hgu using 2; wr_omega
        subst heu'
        sep_step -- ev
        have hev' : ev = (R.graph.edges[j]'hj_lt).2 := by rw [hev]; convert hgv using 2; wr_omega
        subst hev'
        sep_step from (H, cls, (R.graph.edges[j]'hj_lt).1, (R.graph.edges[j]'hj_lt).2) -- found := edgeP(...)
        sep_step -- if found == 0
        · rcases ‹(found = 1 ∧ hasEdgeBetweenProp H cls _ _) ∨ (found = 0 ∧ ¬ hasEdgeBetweenProp H cls _ _)› with ⟨h1, _⟩ | ⟨_, hnot⟩
          · wr_omega
          · have hf : assignIsRowModel H a R cls = false := by
              rw [Bool.eq_false_iff]; intro ht
              obtain ⟨x0, hx0, hx1, y0, hy0, hy1, hadj⟩ := (hiff.mp ht).2.2 j hj_lt
              apply hnot
              exact ⟨x0, hx0, by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hx1,
                y0, hy0, by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hy1, hadj⟩
            sep_apply (amRest3_eq rLbl vis0 vis1 a H R)
            sep_step -- return 0
            · unfold hasEdgeBetweenCost
              have hsubZ : ((R.graph.m : ℤ) - ↑j) * (58 * H.n * H.n + 45 * H.n + 80) =
                  ((R.graph.m : ℤ) - (↑j + 1)) * (58 * H.n * H.n + 45 * H.n + 80) +
                  (58 * (↑H.n * ↑H.n) + 45 * ↑H.n + 80) := by ring
              have h1 : (56 * (H.n : ℤ) * H.n + 40 * H.n + 35) = 56 * (↑H.n * ↑H.n) + 40 * ↑H.n + 35 := by ring
              have hnn1 : (0 : ℤ) ≤ ((R.graph.m : ℤ) - (↑j + 1)) * (58 * H.n * H.n + 45 * H.n + 80) :=
                mul_nonneg (by wr_omega) (by positivity)
              have hnn2 : (0 : ℤ) ≤ ↑H.n * ↑H.n := by positivity
              push_cast; rw [hsubZ, h1]; wr_omega
        · rcases ‹(found = 1 ∧ hasEdgeBetweenProp H cls _ _) ∨ (found = 0 ∧ ¬ hasEdgeBetweenProp H cls _ _)› with ⟨_, hhas⟩ | ⟨h0, _⟩
          · obtain ⟨x0, hx0, hx1, y0, hy0, hy1, hadj⟩ := hhas
            rw [List.getD_eq_getElem _ _ (by wr_omega)] at hx1 hy1
            sep_step -- skip
            sep_step -- j := j + 1
            · unfold hasEdgeBetweenCost
              have hsubZ : ((R.graph.m : ℤ) - ↑j) * (58 * H.n * H.n + 45 * H.n + 80) =
                  ((R.graph.m : ℤ) - (↑j + 1)) * (58 * H.n * H.n + 45 * H.n + 80) +
                  (58 * (↑H.n * ↑H.n) + 45 * ↑H.n + 80) := by ring
              have h1 : (56 * (H.n : ℤ) * H.n + 40 * H.n + 35) = 56 * (↑H.n * ↑H.n) + 40 * ↑H.n + 35 := by ring
              have hnn2 : (0 : ℤ) ≤ ↑H.n * ↑H.n := by positivity
              push_cast; rw [hsubZ, h1]; wr_omega
            · intro k hkm hk
              by_cases hkj : k = j
              · subst hkj; exact ⟨x0, hx0, hx1, y0, hy0, hy1, hadj⟩
              · exact hinv_3_1 k hkm (by wr_omega)
          · wr_omega
      · have hjeq : j = R.graph.m := by wr_omega
        subst hjeq
        have ht : assignIsRowModel H a R cls = true :=
          hiff.mpr ⟨hlbl_ok, hconn_ok, fun k hk => hinv_3_1 k hk hk⟩
        sep_apply (amRest3_eq rLbl vis0 vis1 a H R)
        sep_step -- return 1
  · unfold assignIsModelCost
    have h1 : (R.graph.n : ℤ) * (↑(branchConnCost H.n) + 35) ≤ ↑R.graph.n * (↑(branchConnCost H.n) + 40) :=
      mul_le_mul_of_nonneg_left (by wr_omega) (Nat.cast_nonneg _)
    have h2 : (R.graph.m : ℤ) * (58 * ↑H.n * ↑H.n + 45 * ↑H.n + 85) ≤
        ↑R.graph.m * (60 * ↑H.n * ↑H.n + 50 * ↑H.n + 90) :=
      mul_le_mul_of_nonneg_left (by
        have hnn : (0 : ℤ) ≤ ↑H.n * ↑H.n := by positivity
        have h58 : 58 * (H.n : ℤ) * H.n = 58 * (↑H.n * ↑H.n) := by ring
        have h60 : 60 * (H.n : ℤ) * H.n = 60 * (↑H.n * ↑H.n) := by ring
        wr_omega) (Nat.cast_nonneg _)
    push_cast; wr_omega

/-! ## Section 2: `rowHasModelProg` and `rowModelMod` -/

/-- Scratch size needed by `rowHasModelProg a H R`: `a + 3 * H.n`. -/
def rowHasModelScratch (a hN : ℕ) : ℕ :=
  a + hN + hN + hN

/-- Word-RAM procedure deciding `rowHasModelBool H a R`, returning `1` iff `R` has a model in `H`
on names `0 .. a - 1`. -/
wram_def rowHasModelProg (fillP lblP assignP odomP : ℕ) (a, hN, hMat, rPtr, scratch) {
  rN := mem[rPtr]
  rM := mem[rPtr + 1]
  rLbl := scratch
  cls := rLbl + a
  vis0 := cls + hN
  vis1 := vis0 + hN
  x := lblP(a, rPtr + 2 + rM + rM, rLbl)
  x := fillP(cls, hN, 0)
  base := rN + 1
  more := 1
  while more == 1 {
    ok := assignP(a, hN, hMat, rN, rM, rPtr, rLbl, cls, vis0, vis1)
    if ok == 1 {
      return 1
    } else {
      more := odomP(hN, base, cls)
      skip
    }
  }
  return 0
}

def rowHasModelSpec (w : ℕ) : Spec (ℕ × Graph × ConcreteRow) where
  pre := fun (a, H, R) args => ⨆ (hMat : ℕ) (rPtr : ℕ) (scratch : ℕ),
    ⌜args = [a, H.n, hMat, rPtr, scratch] ∧
      R.IsValid a ∧ a ≤ H.n ∧
      hMat + H.n * H.n < 2 ^ w ∧
      rPtr + R.encode.length < 2 ^ w ∧
      scratch + rowHasModelScratch a H.n < 2 ^ w ∧
      H.n + 2 < 2 ^ w ∧ R.graph.n + 3 < 2 ^ w ∧ R.graph.m + 2 < 2 ^ w ∧ a + 2 < 2 ^ w⌝ *
    Assn.list hMat (flatAdjMat H) *
    Assn.list rPtr R.encode *
    Assn.block scratch (rowHasModelScratch a H.n)
  post := fun (a, H, R) args res => ⨆ (hMat : ℕ) (rPtr : ℕ) (scratch : ℕ),
    ⌜args = [a, H.n, hMat, rPtr, scratch] ∧
      res = (if rowHasModelBool H a R then 1 else 0)⌝ *
    Assn.list hMat (flatAdjMat H) *
    Assn.list rPtr R.encode *
    Assn.block scratch (rowHasModelScratch a H.n)

def rowHasModelCost (a hN : ℕ) (R : ConcreteRow) : ℕ :=
  fillLabelOfNameCost a R + 20 * hN +
  (R.graph.n + 1) ^ hN * (assignIsModelCost a hN R.graph.n R.graph.m + gfOdomNextCost hN + 50) + 200

private lemma rowHasModelScratch_split (a hN scratch : ℕ) :
    Assn.block scratch (rowHasModelScratch a hN) =
      Assn.block scratch a *
      Assn.block (scratch + a) hN *
      Assn.block (scratch + a + hN) hN *
      Assn.block (scratch + a + hN + hN) hN := by
  unfold rowHasModelScratch
  rw [Assn.block_add, Assn.block_add, Assn.block_add]
  simp only [Nat.add_assoc]

private lemma mem_allLists_local {base len : ℕ} {l : List ℕ} (h : l ∈ allLists base len) :
    l.length = len ∧ ∀ x ∈ l, x < base := by
  induction len generalizing l with
  | zero =>
    simp only [allLists, List.mem_singleton] at h; subst h; simp
  | succ k ih =>
    simp only [allLists, List.mem_flatMap, List.mem_range, List.mem_map] at h
    rcases h with ⟨d, hd, rest, hrest, rfl⟩
    obtain ⟨hlen, hlt⟩ := ih hrest
    exact ⟨by simp [hlen], fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hd
      · exact hlt x hx'⟩

set_option maxHeartbeats 1200000 in
theorem rowHasModel_meets {w : ℕ} {prog : Program} {f fillP lblP assignP odomP : ℕ}
    (hp : prog.procs[f]? = some (rowHasModelProg fillP lblP assignP odomP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hlbl : Meets w prog lblP ((fillLabelOfNameSpec w).withCost fun x _ => fillLabelOfNameCost x.1 x.2))
    (hassign : Meets w prog assignP ((assignIsModelSpec w).withCost fun x _ =>
      assignIsModelCost x.1 x.2.1.n x.2.2.1.graph.n x.2.2.1.graph.m))
    (hodom : Meets w prog odomP ((gfOdomNextSpec w).withCost fun x _ => gfOdomNextCost x.1)) :
    Meets w prog f ((rowHasModelSpec w).withCost fun x _ => rowHasModelCost x.1 x.2.1.n x.2.2) := by
  sep_enter ⟨a, H, R⟩ with hR haH hmatW hrW hscrW hNW hrNW hrMW haW
  wr_set base := R.graph.n + 1
  have hbase_pos : 1 ≤ base := by wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hr_enc : R.encode = R.graph.encode ++ encLists R.labels := rfl
  have hg_len : R.graph.encode.length = 2 + 2 * R.graph.m := graph_encode_len_eq R.graph
  have hlbl_ptr : rPtr + R.graph.encode.length = rPtr + 2 + R.graph.m + R.graph.m := by rw [hg_len]; wr_omega
  have hr_rejoin : Assn.list rPtr R.graph.encode *
      Assn.list (rPtr + 2 + R.graph.m + R.graph.m) (encLists R.labels) =
      Assn.list rPtr R.encode := by
    rw [← hlbl_ptr, ← Assn.list_append, ← hr_enc]
  sep_apply (congrArg (Assn.list rPtr) hr_enc)
  sep_apply (Assn.list_append (a := rPtr) (l₁ := R.graph.encode) (l₂ := encLists R.labels))
  sep_apply (show Assn.list (rPtr + R.graph.encode.length) (encLists R.labels) =
      Assn.list (rPtr + 2 + R.graph.m + R.graph.m) (encLists R.labels) by rw [hlbl_ptr])
  sep_apply (rowHasModelScratch_split a H.n scratch)
  refine se_unpack_block (pre := [Assn.list hMat (flatAdjMat H), Assn.list rPtr R.graph.encode,
    Assn.list (rPtr + 2 + R.graph.m + R.graph.m) (encLists R.labels), Assn.block scratch a])
    (post := [Assn.block (scratch + a + H.n) H.n, Assn.block (scratch + a + H.n + H.n) H.n])
    fun cls0 hcls0 => ?_
  have hscrW' : scratch + (a + H.n + H.n + H.n) < 2 ^ w := hscrW
  have hr_len : R.encode.length = 2 + 2 * R.graph.m + (encLists R.labels).length := by
    rw [hr_enc, List.length_append, hg_len]
  sep_step -- rN
  have hrN_eq : rN = R.graph.n := hrN
  subst hrN_eq
  sep_step -- rM
  have hrM_eq : rM = R.graph.m := hrM
  subst hrM_eq
  sep_step -- rLbl
  sep_step -- cls
  sep_step -- vis0
  sep_step -- vis1
  sep_step from (a, R) -- lblP(a, ..., rLbl)
  sep_step from (cls0, 0) -- fillP(cls, hN, 0)
  have hall_len : (allLists base H.n).length = base ^ H.n := allLists_length base H.n
  have hall_pos : 0 < (allLists base H.n).length := by rw [hall_len]; exact Nat.pow_pos hbase_pos
  have hhead : (allLists base H.n).getD 0 [] = List.replicate H.n 0 := by
    rw [List.getD_eq_getElem _ _ hall_pos]
    have h0 := allLists_head (base := base) (len := H.n) hbase_pos
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hall_pos, Option.some.injEq] at h0
    exact h0
  sep_apply (show Assn.list (scratch + a) (List.replicate cls0.length 0) =
      Assn.list (scratch + a) ((allLists base H.n).getD 0 []) by rw [hcls0, hhead])
  sep_step -- base := rN + 1
  sep_step -- more := 1
  sep_while
    (fun (st : ℕ × ℕ × ℕ) =>
      let more := st.1; let idx := st.2.1; let ok_ := st.2.2
      ⟨[a, H.n, hMat, rPtr, scratch, R.graph.n, R.graph.m, scratch, scratch + a,
        scratch + a + H.n, scratch + a + H.n + H.n, 0, base, more, ok_],
       (more = 0 ∨ more = 1) ∧
         (more = 1 → idx < base ^ H.n ∧
           ∀ j, j < idx → assignIsRowModel H a R ((allLists base H.n).getD j []) = false) ∧
         (more = 0 → idx = base ^ H.n - 1 ∧
           ∀ j, j < base ^ H.n → assignIsRowModel H a R ((allLists base H.n).getD j []) = false),
       (if more = 1 then (base ^ H.n - idx) *
         (assignIsModelCost a H.n R.graph.n R.graph.m + gfOdomNextCost H.n + 40) else 0) + 25,
       [Assn.list hMat (flatAdjMat H), Assn.list rPtr R.graph.encode,
        Assn.list (rPtr + 2 + R.graph.m + R.graph.m) (encLists R.labels),
        Assn.list scratch (labelOfName a R),
        Assn.list (scratch + a) ((allLists base H.n).getD idx []),
        Assn.block (scratch + a + H.n) H.n, Assn.block (scratch + a + H.n + H.n) H.n]⟩)
    (fun st => if st.1 = 1 then base ^ H.n - st.2.1 else 0)
    from (1, 0, 0)
    with ⟨more, idx, ok_⟩
  · have hmore1 : more = 1 := by wr_omega
    subst hmore1
    obtain ⟨hidx_lt, hprev_f⟩ := hinv_1 rfl
    wr_set curC := (allLists base H.n).getD idx []
    have hcur_eq : curC = (allLists base H.n)[idx]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    have hcur_mem : curC ∈ allLists base H.n := by rw [hcur_eq]; exact List.getElem_mem _
    have hcur_len : curC.length = H.n := (mem_allLists_local hcur_mem).1
    have hcur_lt : ∀ x ∈ curC, x < base := (mem_allLists_local hcur_mem).2
    sep_step from (a, H, R, curC) -- ok := assignP(...)
    sep_step -- if ok == 1
    · have ha_t : assignIsRowModel H a R curC = true := by
        have hok1 : (if assignIsRowModel H a R curC then 1 else 0) = 1 := by wr_omega
        cases h : assignIsRowModel H a R curC
        · rw [h] at hok1; simp at hok1
        · rfl
      have hmod_t : rowHasModelBool H a R = true := by
        unfold rowHasModelBool
        exact List.any_eq_true.mpr ⟨curC, hcur_mem, ha_t⟩
      sep_apply (show Assn.list scratch (labelOfName a R) *
          Assn.list (scratch + a) curC *
          Assn.block (scratch + a + H.n) H.n *
          Assn.block (scratch + a + H.n + H.n) H.n ≤
          Assn.block scratch (rowHasModelScratch a H.n) by
        rw [rowHasModelScratch_split]
        exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.list_le_block (labelOfName_length a R))
          (Assn.list_le_block hcur_len)) le_rfl) le_rfl)
      sep_apply hr_rejoin
      sep_step -- return 1
      · simp only [↓reduceIte]
        wr_set stepC := assignIsModelCost a H.n R.graph.n R.graph.m + gfOdomNextCost H.n + 40
        have hge1 : stepC ≤ (base ^ H.n - idx) * stepC := Nat.le_mul_of_pos_left stepC (by wr_omega)
        have hge1Z : (stepC : ℤ) ≤ ↑((base ^ H.n - idx) * stepC) := by exact_mod_cast hge1
        simp only [Nat.cast_mul] at hge1Z
        dsimp only [stepC] at hge1Z ⊢; wr_omega
    · have ha_f : assignIsRowModel H a R curC = false := by
        have hok0 : (if assignIsRowModel H a R curC then 1 else 0) ≠ 1 := by wr_omega
        cases h : assignIsRowModel H a R curC
        · rfl
        · rw [h] at hok0; simp at hok0
      sep_step from (H.n, base, curC) -- more := odomP(hN, base, cls)
      have hod : odomNext base H.n curC = (allLists base H.n)[idx + 1]? := by
        rw [hcur_eq]; exact odomNext_allLists hbase_pos idx (by wr_omega)
      rcases ‹(_ = 1 ∧ ∃ nxt, odomNext base H.n curC = some nxt) ∨ (_ = 0 ∧ odomNext base H.n curC = none)› with ⟨h1, nxt, hnxt⟩ | ⟨h0, hnone⟩
      · have hidx1 : idx + 1 < base ^ H.n := by
          rw [hod] at hnxt
          by_contra hge
          have : (allLists base H.n)[idx + 1]? = none := List.getElem?_eq_none (by wr_omega)
          rw [this] at hnxt; simp at hnxt
        have hnxt_eq : (odomNext base H.n curC).getD curC = (allLists base H.n).getD (idx + 1) [] := by
          rw [hod, List.getElem?_eq_getElem (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]; rfl
        sep_apply (congrArg (Assn.list (scratch + a)) hnxt_eq)
        subst h1
        sep_step -- skip
        · intro _
          refine ⟨hidx1, fun j hj => ?_⟩
          by_cases hje : j = idx
          · subst hje; exact ha_f
          · exact hprev_f j (by wr_omega)
      · have hidx_end : idx = base ^ H.n - 1 := by
          rw [hod] at hnone
          have := List.getElem?_eq_none_iff.mp hnone; wr_omega
        have hgd : (odomNext base H.n curC).getD curC = (allLists base H.n).getD idx [] := by rw [hnone]; rfl
        sep_apply (congrArg (Assn.list (scratch + a)) hgd)
        subst h0
        sep_step -- skip
        · simp only [↓reduceIte, show ¬ (0 : ℕ) = 1 by wr_omega]
          wr_set stepC := assignIsModelCost a H.n R.graph.n R.graph.m + gfOdomNextCost H.n + 40
          have hge1 : stepC ≤ (base ^ H.n - idx) * stepC := Nat.le_mul_of_pos_left stepC (by wr_omega)
          have hge1Z : (stepC : ℤ) ≤ ↑((base ^ H.n - idx) * stepC) := by exact_mod_cast hge1
          simp only [Nat.cast_mul] at hge1Z
          dsimp only [stepC] at hge1Z ⊢; wr_omega
        · intro _
          refine ⟨hidx_end, fun j hj => ?_⟩
          by_cases hje : j = idx
          · subst hje; exact ha_f
          · exact hprev_f j (by wr_omega)
  · have hmore0 : more = 0 := by wr_omega
    obtain ⟨hidx_end, hall_f⟩ := hinv_2 hmore0
    have hmod_f : rowHasModelBool H a R = false := by
      unfold rowHasModelBool
      rw [Bool.eq_false_iff]; intro ht
      obtain ⟨c, hc_mem, hc_t⟩ := List.any_eq_true.mp ht
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc_mem
      have := hall_f j (by dsimp only [base] at hall_len ⊢; wr_omega)
      rw [List.getD_eq_getElem _ _ hj] at this
      rw [this] at hc_t; exact Bool.noConfusion hc_t
    wr_set lastC := (allLists base H.n).getD idx []
    have hlast_len : lastC.length = H.n := by
      rw [show lastC = (allLists base H.n)[idx]'(by wr_omega) from List.getD_eq_getElem _ _ (by wr_omega)]
      exact (mem_allLists_local (List.getElem_mem _)).1
    sep_apply (show Assn.list scratch (labelOfName a R) *
        Assn.list (scratch + a) lastC *
        Assn.block (scratch + a + H.n) H.n *
        Assn.block (scratch + a + H.n + H.n) H.n ≤
        Assn.block scratch (rowHasModelScratch a H.n) by
      rw [rowHasModelScratch_split]
      exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.list_le_block (labelOfName_length a R))
        (Assn.list_le_block hlast_len)) le_rfl) le_rfl)
    sep_apply hr_rejoin
    sep_step -- return 0
  · unfold rowHasModelCost
    simp only [↓reduceIte, Nat.sub_zero]
    have h1 : base ^ H.n * (assignIsModelCost a H.n R.graph.n R.graph.m + gfOdomNextCost H.n + 40) ≤
        base ^ H.n * (assignIsModelCost a H.n R.graph.n R.graph.m + gfOdomNextCost H.n + 50) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    have h1Z : (↑(base ^ H.n * (assignIsModelCost a H.n R.graph.n R.graph.m + gfOdomNextCost H.n + 40)) : ℤ) ≤
        ↑(base ^ H.n * (assignIsModelCost a H.n R.graph.n R.graph.m + gfOdomNextCost H.n + 50)) := by
      exact_mod_cast h1
    simp only [Nat.cast_mul] at h1Z ⊢
    dsimp only [base] at h1Z ⊢; wr_omega
  · intro _; exact ⟨by wr_omega, fun j hj => by wr_omega⟩

/-- Deterministic linkable module bundling `branchConn`, `assignIsModel`, and `rowHasModel`
(depends externally on `"fill"`, `"copy"`, `"rm_fillLabelOfName"`, and `"gfOdomNext"`). -/
def rowModelMod : Module String := ⟨[
  ("rm_reachStep", fun _ => reachStepProg),
  ("rm_branchConn", fun idx => branchConnProg (idx "fill") (idx "copy") (idx "rm_reachStep")),
  ("rm_hasEdgeBetween", fun _ => hasEdgeBetweenProg),
  ("rm_assignIsModel", fun idx => assignIsModelProg (idx "rm_branchConn") (idx "rm_hasEdgeBetween")),
  ("rm_rowHasModel", fun idx => rowHasModelProg (idx "fill") (idx "rm_fillLabelOfName")
    (idx "rm_assignIsModel") (idx "gfOdomNext"))
]⟩

theorem rowModelMod_noRand : rowModelMod.NoRand := by
  unfold rowModelMod; wram_no_rand

end MinorDecomp

module

public import WordRAM.Sep.Assn
public import WordRAM.Sep.Layouts
public import WordRAM.Sep.Exec
public import WordRAM.Module
public import MinorDecomp.Wram.BlockLayout
import MinorDecomp.Wram.FastArithHook

/-!
# Opaque single-atom framing and heap-range helpers (`PackAtom`)

Provides `packAssn`, an `irreducible_def` identity wrapper on `Assn` so `sep_apply` can pack any
number of untouched memory atoms into a single 2-node opaque atom `packAssn F` (with `F : Assn` a
free variable), eliminating quadratic framing and `Assn.block` matching collisions across long
`sep_step` runs. Also provides small zero-`linarith` arithmetic & `Module.Placed` splitting helpers
reused across `Rim`, `Nest`, and `L107`/`L108` Word-RAM proofs.
-/

@[expose] public section

namespace MinorDecomp.Wram

open WordRAM WordRAM.Sep

/-- Opaque identity wrapper on `Assn` so `WordRAM.Sep`'s `tryArgs` recognizes `packAssn F` as a
single constant-headed atom while never unfolding `F`. -/
irreducible_def packAssn (a : Assn) : Assn := a

theorem packAssn_eq (a : Assn) : packAssn a = a := by rw [packAssn]

/-- Introduce an opaque free variable `F : Assn` with `A = packAssn F`. -/
theorem pack_exists (A : Assn) : ∃ F : Assn, A = packAssn F :=
  ⟨A, (packAssn_eq A).symm⟩

theorem exists_split_add {A B : ℕ} (h : B ≤ A) : ∃ rem, A = B + rem :=
  ⟨A - B, (Nat.add_sub_of_le h).symm⟩

theorem split_rem_lb {A B B' C rem : ℕ} (h1 : B' + C ≤ A) (h2 : A = B + rem) (h3 : B ≤ B') :
    C ≤ rem := by omega

theorem split_rem_lb_eq {A B C rem : ℕ} (h1 : B + C ≤ A) (h2 : A = B + rem) : C ≤ rem := by omega

theorem tot_of_hi {a b s rem T : ℕ} (hhi : a ≤ b + s) (hrem : b + (s + rem) ≤ T) : a + rem ≤ T := by
  omega

theorem finish_with_gc_free {A B : Assn} {c : ℤ} {a n : ℕ}
    (hAB : A ≤ B * Assn.free a n) (hc : 0 ≤ c) :
    $ c * A ≤ B * Assn.gc := by
  calc $ c * A ≤ $ c * (B * Assn.free a n) := Assn.mul_le_mul_of_le le_rfl hAB
    _ = B * (Assn.free a n * $ c) := by ac_rfl
    _ ≤ B * Assn.gc :=
        Assn.mul_le_mul_of_le le_rfl ((Assn.noDebt_free a n).mul (Assn.noDebt_credits hc))

theorem block_merge_sub {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    Assn.block a (b - a) * Assn.block b (c - b) = Assn.block a (c - a) := by
  rw [show Assn.block b (c - b) = Assn.block (a + (b - a)) (c - b) by rw [Nat.add_sub_cancel' h1],
      ← Assn.block_add]
  congr 1; omega

theorem block_merge_sub8 {a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℕ}
    (h1 : a0 ≤ a1) (h2 : a1 ≤ a2) (h3 : a2 ≤ a3) (h4 : a3 ≤ a4)
    (h5 : a4 ≤ a5) (h6 : a5 ≤ a6) (h7 : a6 ≤ a7) (h8 : a7 ≤ a8) :
    Assn.block a0 (a1 - a0) * Assn.block a1 (a2 - a1) * Assn.block a2 (a3 - a2) *
      Assn.block a3 (a4 - a3) * Assn.block a4 (a5 - a4) * Assn.block a5 (a6 - a5) *
      Assn.block a6 (a7 - a6) * Assn.block a7 (a8 - a7) =
    Assn.block a0 (a8 - a0) := by
  rw [block_merge_sub h1 h2, block_merge_sub (le_trans h1 h2) h3,
      block_merge_sub (le_trans (le_trans h1 h2) h3) h4,
      block_merge_sub (le_trans (le_trans (le_trans h1 h2) h3) h4) h5,
      block_merge_sub (le_trans (le_trans (le_trans (le_trans h1 h2) h3) h4) h5) h6,
      block_merge_sub (le_trans (le_trans (le_trans (le_trans (le_trans h1 h2) h3) h4) h5) h6) h7,
      block_merge_sub (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans h1 h2) h3) h4) h5) h6) h7) h8]

theorem placed_append_split {α : Type} {l1 l2 : List (α × ((α → ℕ) → Stmt))}
    {p : Program} {idx : α → ℕ} (h : (WordRAM.Module.mk (l1 ++ l2)).Placed p idx) :
    (WordRAM.Module.mk l1).Placed p idx ∧ (WordRAM.Module.mk l2).Placed p idx :=
  ⟨fun n b hb => h n b (List.mem_append_left l2 hb),
   fun n b hb => h n b (List.mem_append_right l1 hb)⟩

theorem free_split_eq {a n b c : ℕ} (h : n = b + c) :
    Assn.free a n = Assn.free a b * Assn.free (a + b) c := by
  subst h; exact Assn.free_add' a b c

/-! ## Multi-word header store and load rules (`se_store_hdr`, `se_store_hdr_ret`, `se_load_hdr`) -/

/-- Statement storing registers `rs` sequentially at `mem[rBase + off]`, `mem[rBase + off + 1]`, …
(using `Expr.reg rBase` when `off = 0` and `rBase + off` when `off > 0`). -/
def storeHdrStmt (rBase : ℕ) (off : ℕ) : List ℕ → Stmt → Stmt
  | [], t => t
  | r :: rs, t =>
    let addr := if off = 0 then Expr.reg rBase else Expr.bin .add (Expr.reg rBase) (Expr.const off)
    .seq (.store addr (.reg r)) (storeHdrStmt rBase (off + 1) rs t)

/-- Statement loading `mem[rBase + off]`, `mem[rBase + off + 1]`, … into registers `ds`. -/
def loadHdrStmt (rBase : ℕ) (off : ℕ) : List ℕ → Stmt → Stmt
  | [], t => t
  | d :: ds, t =>
    let addr := if off = 0 then Expr.reg rBase else Expr.bin .add (Expr.reg rBase) (Expr.const off)
    .seq (.assign d (.load addr)) (loadHdrStmt rBase (off + 1) ds t)

/-- Sequentially update registers `ds` in register list `l` with values `vs`. -/
def setRegs : List ℕ → List ℕ → List ℕ → List ℕ
  | l, [], _ => l
  | l, _, [] => l
  | l, d :: ds, v :: vs => setRegs (l.set d v) ds vs

private lemma evalsTo_addr_off {w : ℕ} {l : List ℕ} {H : Assn} {rBase h off : ℕ}
    (hrBase : l.getD rBase 0 = h) (hh : h + off < 2 ^ w) :
    EvalsTo w (argRegs l) H
      (if off = 0 then Expr.reg rBase else Expr.bin .add (Expr.reg rBase) (Expr.const off))
      (h + off) := by
  have hreg : EvalsTo w (argRegs l) H (.reg rBase) h :=
    (EvalsTo.reg rBase).congr_val hrBase
  by_cases h0 : off = 0
  · subst h0; simpa using hreg
  · simp only [h0, ite_false]
    exact hreg.add (EvalsTo.const (by omega)) hh

/-- Store registers `rs` into `Assn.free (h + off) rs.length` at the head of `Hs`, producing
`Assn.list (h + off) (rs.map (l.getD · 0))` in one step (cost `6 * rs.length` credits). -/
theorem se_store_hdr {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {rBase h off : ℕ} {rs : List ℕ} {t : Stmt}
    {Q : Outcome → Regs → Assn}
    (hrBase : l.getD rBase 0 = h)
    (hh : h + off + rs.length < 2 ^ w)
    (hcont : SE w p names l (c - (6 * rs.length : ℕ))
      (Assn.list (h + off) (rs.map (fun r => l.getD r 0)) :: Hs) t Q) :
    SE w p names l c (Assn.free (h + off) rs.length :: Hs) (storeHdrStmt rBase off rs t) Q := by
  induction rs generalizing off c Hs with
  | nil =>
    simpa [storeHdrStmt, Assn.free, Assn.list] using hcont
  | cons r rs ih =>
    simp only [storeHdrStmt, List.length_cons, List.map_cons] at hh hcont ⊢
    have hfree : Assn.free (h + off) (rs.length + 1) =
        (h + off ↦ 0) * Assn.free (h + (off + 1)) rs.length := by
      rw [show rs.length + 1 = 1 + rs.length by omega, Assn.free_add']
      simp only [Assn.free, List.replicate, Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]
    have hlist : Assn.list (h + off) (l.getD r 0 :: rs.map (fun r => l.getD r 0)) =
        (h + off ↦ l.getD r 0) * Assn.list (h + (off + 1)) (rs.map (fun r => l.getD r 0)) := by
      simp only [Assn.list_cons, Nat.add_assoc]
    rw [hfree]
    have hstep1 : SE w p names l c ((h + off ↦ 0) :: Assn.free (h + (off + 1)) rs.length :: Hs)
        (.seq (.store (if off = 0 then Expr.reg rBase else Expr.bin .add (Expr.reg rBase) (Expr.const off))
          (.reg r)) (storeHdrStmt rBase (off + 1) rs t)) Q := by
      have ha := evalsTo_addr_off (w := w) (l := l) (off := off)
        (H := ([] ++ (h + off ↦ 0) :: Assn.free (h + (off + 1)) rs.length :: Hs).prod) hrBase (by omega)
      have he : EvalsTo w (argRegs l) ([] ++ (h + off ↦ 0) :: Assn.free (h + (off + 1)) rs.length :: Hs).prod
          (.reg r) (l.getD r 0) := EvalsTo.reg r
      refine SE.store_seq (pre := []) (post := Assn.free (h + (off + 1)) rs.length :: Hs)
        (cellAt_pointsTo rfl) ha he rfl rfl ?_
      have hcost_le : c - 6 ≤ c - ((if off = 0 then Expr.reg rBase else Expr.bin .add (Expr.reg rBase) (Expr.const off)).size +
          (Expr.reg r).size + 2 : ℕ) := by
        split_ifs
        · simp [Expr.size]; omega
        · simp [Expr.size]
      refine SE.credits_le ?_ hcost_le
      have hperm1 : SE w p names l (c - 6)
          (Assn.free (h + (off + 1)) rs.length :: (h + off ↦ l.getD r 0) :: Hs)
          (storeHdrStmt rBase (off + 1) rs t) Q := by
        refine ih (off := off + 1) (c := c - 6) (Hs := (h + off ↦ l.getD r 0) :: Hs) (by omega) ?_
        unfold SE at hcont ⊢
        rw [show (c - 6 - ↑(6 * rs.length)) = (c - ↑(6 * (rs.length + 1))) by push_cast; ring]
        rw [hlist] at hcont
        have heq : (Assn.list (h + (off + 1)) (rs.map fun r => l.getD r 0) ::
            (h + off ↦ l.getD r 0) :: Hs).prod =
            ((h + off ↦ l.getD r 0) * Assn.list (h + (off + 1)) (rs.map fun r => l.getD r 0) :: Hs).prod := by
          simp only [List.prod_cons]; ac_rfl
        rwa [heq]
      unfold SE at hperm1 ⊢
      have heq : ([] ++ (h + off ↦ l.getD r 0) :: Assn.free (h + (off + 1)) rs.length :: Hs).prod =
          (Assn.free (h + (off + 1)) rs.length :: (h + off ↦ l.getD r 0) :: Hs).prod := by
        simp only [List.nil_append, List.prod_cons]; ac_rfl
      rwa [heq]
    unfold SE at hstep1 ⊢
    have heq : (((h + off ↦ 0) * Assn.free (h + (off + 1)) rs.length) :: Hs).prod =
        ((h + off ↦ 0) :: Assn.free (h + (off + 1)) rs.length :: Hs).prod := by
      simp only [List.prod_cons, mul_assoc]
    rwa [heq]

/-- Store registers `rs` at `h, h+1, …` from `Assn.free h rs.length` and immediately execute
`return rRet`, reducing directly to the postcondition entailment (cost `6 * rs.length + 2`). -/
theorem se_store_hdr_ret {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {rBase h rRet : ℕ} {rs : List ℕ}
    {Q : Outcome → Regs → Assn}
    (hrBase : l.getD rBase 0 = h)
    (hh : h + rs.length < 2 ^ w)
    (hQ : $ (c - (6 * rs.length + 2 : ℕ)) *
        (Assn.list h (rs.map (fun r => l.getD r 0)) * Hs.prod) ≤
        Q (.returned (l.getD rRet 0)) (argRegs l) * Assn.gc) :
    SE w p names l c (Assn.free h rs.length :: Hs)
      (storeHdrStmt rBase 0 rs (.ret (.reg rRet))) Q := by
  refine se_store_hdr (off := 0) hrBase (by simpa using hh) ?_
  refine SE.ret (EvalsTo.reg rRet) (n := 2) rfl (c' := c - (6 * rs.length + 2 : ℕ))
    (by push_cast; ring) ?_
  simpa only [Nat.add_zero, List.prod_cons, argRegs] using hQ

/-- Load `vs` from `Assn.list (a + off) vs` at the head of `Hs` into registers `ds` in one step
(cost `6 * vs.length` credits). -/
theorem se_load_hdr {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {rBase a off : ℕ} {ds vs : List ℕ} {t : Stmt}
    {Q : Outcome → Regs → Assn}
    (hrBase : l.getD rBase 0 = a)
    (hdisj : rBase ∉ ds)
    (hlen : ds.length = vs.length)
    (hds : ∀ d ∈ ds, d < l.length)
    (ha : a + off + vs.length < 2 ^ w)
    (hcont : SE w p names (setRegs l ds vs) (c - (6 * vs.length : ℕ))
      (Assn.list (a + off) vs :: Hs) t Q) :
    SE w p names l c (Assn.list (a + off) vs :: Hs) (loadHdrStmt rBase off ds t) Q := by
  induction ds generalizing vs off l c Hs with
  | nil =>
    cases vs with
    | nil => simpa [loadHdrStmt, setRegs] using hcont
    | cons _ _ => simp at hlen
  | cons d ds ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [loadHdrStmt, setRegs, List.length_cons] at hlen ha hcont ⊢
      have hd_lt : d < l.length := hds d (List.mem_cons_self ..)
      have hd_ne : d ≠ rBase := fun h => hdisj (h ▸ List.mem_cons_self ..)
      have hlist : Assn.list (a + off) (v :: vs) = (a + off ↦ v) * Assn.list (a + (off + 1)) vs := by
        simp only [Assn.list_cons, Nat.add_assoc]
      have haddr := evalsTo_addr_off (w := w) (l := l) (off := off)
        (H := (Assn.list (a + off) (v :: vs) :: Hs).prod) hrBase (by omega)
      have hcell : (Assn.list (a + off) (v :: vs) :: Hs).prod ≤ (a + off ↦ v) * ⊤ := by
        rw [List.prod_cons, hlist, mul_assoc]
        exact Assn.mul_le_mul_of_le le_rfl le_top
      refine SE.assign_seq (haddr.load hcell) hd_lt rfl rfl rfl ?_
      have hcost_le : c - 6 ≤ c - (((if off = 0 then Expr.reg rBase else Expr.bin .add (Expr.reg rBase) (Expr.const off)).load).size + 2 : ℕ) := by
        split_ifs
        · simp [Expr.size]; omega
        · simp [Expr.size]
      refine SE.credits_le ?_ hcost_le
      have hrBase' : (l.set d v).getD rBase 0 = a := by
        rw [← hrBase]
        by_cases hr : rBase < l.length
        · rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getD_eq_getElem _ _ hr,
              List.getElem_set_ne hd_ne]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
      have hstep : SE w p names (l.set d v) (c - 6)
          (Assn.list (a + (off + 1)) vs :: (a + off ↦ v) :: Hs) (loadHdrStmt rBase (off + 1) ds t) Q := by
        refine ih (vs := vs) (off := off + 1) (l := l.set d v) (c := c - 6) (Hs := (a + off ↦ v) :: Hs)
          hrBase' (fun h => hdisj (List.mem_cons_of_mem d h)) (by omega)
          (fun d' hd' => by rw [List.length_set]; exact hds d' (List.mem_cons_of_mem d hd'))
          (by omega) ?_
        unfold SE at hcont ⊢
        rw [show (c - 6 - ↑(6 * vs.length)) = (c - ↑(6 * (vs.length + 1))) by push_cast; ring]
        rw [hlist] at hcont
        have heq : (Assn.list (a + (off + 1)) vs :: (a + off ↦ v) :: Hs).prod =
            ((a + off ↦ v) * Assn.list (a + (off + 1)) vs :: Hs).prod := by
          simp only [List.prod_cons]; ac_rfl
        rwa [heq]
      unfold SE at hstep ⊢
      rw [hlist]
      have heq : ((a + off ↦ v) * Assn.list (a + (off + 1)) vs :: Hs).prod =
          (Assn.list (a + (off + 1)) vs :: (a + off ↦ v) :: Hs).prod := by
        simp only [List.prod_cons]; ac_rfl
      rwa [heq]

theorem list4_eq_pts (a v0 v1 v2 v3 : ℕ) :
    Assn.list a [v0, v1, v2, v3] = (a ↦ v0) * (a + 1 ↦ v1) * (a + 2 ↦ v2) * (a + 3 ↦ v3) := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; ac_rfl

theorem list5_eq_pts (a v0 v1 v2 v3 v4 : ℕ) :
    Assn.list a [v0, v1, v2, v3, v4] =
      (a ↦ v0) * (a + 1 ↦ v1) * (a + 2 ↦ v2) * (a + 3 ↦ v3) * (a + 4 ↦ v4) := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; ac_rfl

theorem list7_eq_pts (a v0 v1 v2 v3 v4 v5 v6 : ℕ) :
    Assn.list a [v0, v1, v2, v3, v4, v5, v6] =
      (a ↦ v0) * (a + 1 ↦ v1) * (a + 2 ↦ v2) * (a + 3 ↦ v3) *
      (a + 4 ↦ v4) * (a + 5 ↦ v5) * (a + 6 ↦ v6) := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; ac_rfl

theorem list9_eq_pts (a v0 v1 v2 v3 v4 v5 v6 v7 v8 : ℕ) :
    Assn.list a [v0, v1, v2, v3, v4, v5, v6, v7, v8] =
      (a ↦ v0) * (a + 1 ↦ v1) * (a + 2 ↦ v2) * (a + 3 ↦ v3) * (a + 4 ↦ v4) *
      (a + 5 ↦ v5) * (a + 6 ↦ v6) * (a + 7 ↦ v7) * (a + 8 ↦ v8) := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]; ac_rfl

end MinorDecomp.Wram

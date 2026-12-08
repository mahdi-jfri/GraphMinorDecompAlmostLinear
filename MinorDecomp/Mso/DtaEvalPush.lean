module

public import MinorDecomp.Mso.DtaComb
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Single-instruction Word-RAM steps for the RPN DTA evaluator (`DtaEvalStep`)

This file defines the stack-arena ownership invariant (`stkArenaAssn`, `StkArenaOk`) and proves
two parameter-free Word-RAM procedures implementing one RPN step:

1. `evalRpnPushWram`: executes push instructions (`0` = bot, `1` = sub, `2` = isSingleton,
   `3`/`4` = leftChild/rightChild, `10..19` = labPred).
2. `evalRpnCombWram`: executes combinator instructions (`5` = neg, `6` = and, `7` = project).

All dead automata popped from the stack are collapsed in place into `Assn.block`, preserving
exact ownership of the entire arena `[arenaAddr, arenaAddr + arenaCap)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp.Mso

/-! ## 1. Arena and stack ownership abstractions -/

/-- Transition table length of a DTA entry over alphabet size `σ`. -/
def dtaDeltaLen (σ : ℕ) (e : DtaEntry σ) : ℕ :=
  σ * (2 ^ e.1 * e.2.numStates * e.2.numStates)

/-- Total table words (`deltaTableList ++ acceptTableList`) of a DTA entry over alphabet size `σ`. -/
def dtaSize (σ : ℕ) (e : DtaEntry σ) : ℕ :=
  dtaDeltaLen σ e + e.2.numStates

/-- Exact heap ownership of one live automaton's transition and acceptance tables at `ptr`. -/
def dtaSlotAssn (σ : ℕ) (ptr : ℕ) (e : DtaEntry σ) : Assn :=
  Assn.list ptr (deltaTableList e.2) *
  Assn.list (ptr + dtaDeltaLen σ e) (acceptTableList e.2)

theorem dtaSlotAssn_le_block (σ ptr : ℕ) (e : DtaEntry σ) :
    dtaSlotAssn σ ptr e ≤ Assn.block ptr (dtaSize σ e) := by
  unfold dtaSlotAssn dtaSize dtaDeltaLen
  have h1 : Assn.list ptr (deltaTableList e.2) ≤ Assn.block ptr (σ * (2 ^ e.1 * e.2.numStates * e.2.numStates)) :=
    Assn.list_le_block (length_deltaTableList e.2)
  have h2 : Assn.list (ptr + σ * (2 ^ e.1 * e.2.numStates * e.2.numStates)) (acceptTableList e.2) ≤
      Assn.block (ptr + σ * (2 ^ e.1 * e.2.numStates * e.2.numStates)) e.2.numStates :=
    Assn.list_le_block (length_acceptTableList e.2)
  calc _ ≤ Assn.block ptr (σ * (2 ^ e.1 * e.2.numStates * e.2.numStates)) *
        Assn.block (ptr + σ * (2 ^ e.1 * e.2.numStates * e.2.numStates)) e.2.numStates :=
        Assn.mul_le_mul_of_le h1 h2
    _ = Assn.block ptr (σ * (2 ^ e.1 * e.2.numStates * e.2.numStates) + e.2.numStates) :=
        (Assn.block_add ..).symm

/-- A live automaton on the evaluation stack together with its arena address and trailing dead words. -/
structure LiveSlot (σ : ℕ) where
  entry : DtaEntry σ
  ptr : ℕ
  deadAfter : ℕ

/-- Recursive ownership of `[arenaAddr, arenaAddr + bump)` partitioned into live stack automata
and dead blocks. The head of `slots` is the top of the stack. -/
def stkArenaAssn (σ arenaAddr : ℕ) : List (LiveSlot σ) → ℕ → Assn
  | [], bump => Assn.block arenaAddr bump
  | s :: rest, _ =>
      stkArenaAssn σ arenaAddr rest (s.ptr - arenaAddr) *
      dtaSlotAssn σ s.ptr s.entry *
      Assn.block (s.ptr + dtaSize σ s.entry) s.deadAfter

/-- Geometric well-formedness of a stack-arena partition of `[arenaAddr, arenaAddr + bump)`. -/
def StkArenaOk (σ arenaAddr : ℕ) : List (LiveSlot σ) → ℕ → Prop
  | [], _ => True
  | s :: rest, bump =>
      arenaAddr ≤ s.ptr ∧
      s.ptr + dtaSize σ s.entry + s.deadAfter = arenaAddr + bump ∧
      StkArenaOk σ arenaAddr rest (s.ptr - arenaAddr)

/-- Absorb `d` dead words immediately following the used arena prefix into `slots`. -/
def absorbDead {σ : ℕ} : List (LiveSlot σ) → ℕ → List (LiveSlot σ)
  | [], _ => []
  | s :: rest, d => ⟨s.entry, s.ptr, s.deadAfter + d⟩ :: rest

theorem absorbDead_length {σ : ℕ} (slots : List (LiveSlot σ)) (d : ℕ) :
    (absorbDead slots d).length = slots.length := by
  cases slots <;> rfl

theorem absorbDead_map_entry {σ : ℕ} (slots : List (LiveSlot σ)) (d : ℕ) :
    (absorbDead slots d).map LiveSlot.entry = slots.map LiveSlot.entry := by
  cases slots <;> rfl

theorem absorbDead_map_ptr {σ : ℕ} (slots : List (LiveSlot σ)) (d : ℕ) :
    (absorbDead slots d).map LiveSlot.ptr = slots.map LiveSlot.ptr := by
  cases slots <;> rfl

theorem treeAlphabetSize_pos_eval (k lv le : ℕ) : 0 < treeAlphabetSize k lv le := by
  unfold treeAlphabetSize
  have : 0 < 3 ^ (k + 1) := Nat.pow_pos (by wr_omega)
  wr_omega

theorem stkArenaOk_push {σ arenaAddr bump : ℕ} {slots : List (LiveSlot σ)}
    (hok : StkArenaOk σ arenaAddr slots bump) (e : DtaEntry σ) :
    StkArenaOk σ arenaAddr (⟨e, arenaAddr + bump, 0⟩ :: slots) (bump + dtaSize σ e) := by
  refine ⟨by dsimp only; wr_omega, by dsimp only; wr_omega, ?_⟩
  simpa [Nat.add_sub_cancel_left] using hok

theorem stkArenaAssn_push (σ arenaAddr bump : ℕ) (slots : List (LiveSlot σ)) (e : DtaEntry σ) :
    stkArenaAssn σ arenaAddr slots bump * dtaSlotAssn σ (arenaAddr + bump) e ≤
      stkArenaAssn σ arenaAddr (⟨e, arenaAddr + bump, 0⟩ :: slots) (bump + dtaSize σ e) * Assn.gc := by
  simp only [stkArenaAssn, Nat.add_sub_cancel_left, Assn.block_zero, mul_one]
  exact Assn.le_mul_gc _

theorem stkArenaOk_absorbDead {σ arenaAddr b d : ℕ} {slots : List (LiveSlot σ)}
    (hok : StkArenaOk σ arenaAddr slots b) :
    StkArenaOk σ arenaAddr (absorbDead slots d) (b + d) := by
  cases slots with
  | nil => trivial
  | cons s rest =>
    rcases hok with ⟨hge, heq, hrest⟩
    exact ⟨hge, by dsimp only; wr_omega, hrest⟩

theorem stkArenaAssn_absorbDead {σ arenaAddr b d : ℕ} {slots : List (LiveSlot σ)}
    (hok : StkArenaOk σ arenaAddr slots b) :
    stkArenaAssn σ arenaAddr slots b * Assn.block (arenaAddr + b) d ≤
      stkArenaAssn σ arenaAddr (absorbDead slots d) (b + d) * Assn.gc := by
  cases slots with
  | nil =>
    simp only [stkArenaAssn, absorbDead]
    rw [← Assn.block_add]
    exact Assn.le_mul_gc _
  | cons s rest =>
    rcases hok with ⟨hge, heq, _⟩
    simp only [stkArenaAssn, absorbDead]
    have haddr : arenaAddr + b = s.ptr + dtaSize σ s.entry + s.deadAfter := heq.symm
    rw [haddr, mul_assoc, ← Assn.block_add]
    exact Assn.le_mul_gc _

theorem stkArenaAssn_pop1_push {σ arenaAddr bump : ℕ} {s : LiveSlot σ} {rest : List (LiveSlot σ)}
    (hok : StkArenaOk σ arenaAddr (s :: rest) bump) (eNew : DtaEntry σ) :
    stkArenaAssn σ arenaAddr rest (s.ptr - arenaAddr) *
    dtaSlotAssn σ s.ptr s.entry *
    Assn.block (s.ptr + dtaSize σ s.entry) s.deadAfter *
    dtaSlotAssn σ (arenaAddr + bump) eNew ≤
      stkArenaAssn σ arenaAddr
        (⟨eNew, arenaAddr + bump, 0⟩ :: absorbDead rest (dtaSize σ s.entry + s.deadAfter))
        (bump + dtaSize σ eNew) * Assn.gc := by
  rcases hok with ⟨hge, heq, hrest⟩
  have hkill : dtaSlotAssn σ s.ptr s.entry * Assn.block (s.ptr + dtaSize σ s.entry) s.deadAfter ≤
      Assn.block s.ptr (dtaSize σ s.entry + s.deadAfter) := by
    calc _ ≤ Assn.block s.ptr (dtaSize σ s.entry) * Assn.block (s.ptr + dtaSize σ s.entry) s.deadAfter :=
          Assn.mul_le_mul_of_le (dtaSlotAssn_le_block σ s.ptr s.entry) le_rfl
      _ = Assn.block s.ptr (dtaSize σ s.entry + s.deadAfter) := (Assn.block_add ..).symm
  have hsptr : arenaAddr + (s.ptr - arenaAddr) = s.ptr := by wr_omega
  have hsum : s.ptr - arenaAddr + (dtaSize σ s.entry + s.deadAfter) = bump := by wr_omega
  have habs := stkArenaAssn_absorbDead (d := dtaSize σ s.entry + s.deadAfter) hrest
  rw [hsptr, hsum] at habs
  have h1 : stkArenaAssn σ arenaAddr rest (s.ptr - arenaAddr) *
      dtaSlotAssn σ s.ptr s.entry *
      Assn.block (s.ptr + dtaSize σ s.entry) s.deadAfter ≤
      stkArenaAssn σ arenaAddr (absorbDead rest (dtaSize σ s.entry + s.deadAfter)) bump * Assn.gc := by
    calc _ = stkArenaAssn σ arenaAddr rest (s.ptr - arenaAddr) *
          (dtaSlotAssn σ s.ptr s.entry * Assn.block (s.ptr + dtaSize σ s.entry) s.deadAfter) := by ac_rfl
      _ ≤ stkArenaAssn σ arenaAddr rest (s.ptr - arenaAddr) *
          Assn.block s.ptr (dtaSize σ s.entry + s.deadAfter) := Assn.mul_le_mul_of_le le_rfl hkill
      _ ≤ _ := habs
  have hpush := stkArenaAssn_push σ arenaAddr bump (absorbDead rest (dtaSize σ s.entry + s.deadAfter)) eNew
  calc _ ≤ (stkArenaAssn σ arenaAddr (absorbDead rest (dtaSize σ s.entry + s.deadAfter)) bump * Assn.gc) *
        dtaSlotAssn σ (arenaAddr + bump) eNew := Assn.mul_le_mul_of_le h1 le_rfl
    _ = (stkArenaAssn σ arenaAddr (absorbDead rest (dtaSize σ s.entry + s.deadAfter)) bump *
        dtaSlotAssn σ (arenaAddr + bump) eNew) * Assn.gc := by ac_rfl
    _ ≤ (stkArenaAssn σ arenaAddr (⟨eNew, arenaAddr + bump, 0⟩ ::
          absorbDead rest (dtaSize σ s.entry + s.deadAfter)) (bump + dtaSize σ eNew) * Assn.gc) * Assn.gc :=
        Assn.mul_le_mul_of_le hpush le_rfl
    _ = _ := by rw [mul_assoc, Assn.gc_mul_gc]

theorem stkArenaOk_pop1_push {σ arenaAddr bump : ℕ} {s : LiveSlot σ} {rest : List (LiveSlot σ)}
    (hok : StkArenaOk σ arenaAddr (s :: rest) bump) (eNew : DtaEntry σ) :
    StkArenaOk σ arenaAddr
      (⟨eNew, arenaAddr + bump, 0⟩ :: absorbDead rest (dtaSize σ s.entry + s.deadAfter))
      (bump + dtaSize σ eNew) := by
  rcases hok with ⟨hge, heq, hrest⟩
  have hsum : s.ptr - arenaAddr + (dtaSize σ s.entry + s.deadAfter) = bump := by wr_omega
  have habs := stkArenaOk_absorbDead (d := dtaSize σ s.entry + s.deadAfter) hrest
  rw [hsum] at habs
  exact stkArenaOk_push habs eNew

theorem stkArenaAssn_pop2_push {σ arenaAddr bump : ℕ} {sB sA : LiveSlot σ}
    {rest : List (LiveSlot σ)}
    (hok : StkArenaOk σ arenaAddr (sB :: sA :: rest) bump) (eNew : DtaEntry σ) :
    stkArenaAssn σ arenaAddr rest (sA.ptr - arenaAddr) *
    dtaSlotAssn σ sA.ptr sA.entry *
    Assn.block (sA.ptr + dtaSize σ sA.entry) sA.deadAfter *
    dtaSlotAssn σ sB.ptr sB.entry *
    Assn.block (sB.ptr + dtaSize σ sB.entry) sB.deadAfter *
    dtaSlotAssn σ (arenaAddr + bump) eNew ≤
      stkArenaAssn σ arenaAddr
        (⟨eNew, arenaAddr + bump, 0⟩ ::
          absorbDead rest (dtaSize σ sA.entry + sA.deadAfter + dtaSize σ sB.entry + sB.deadAfter))
        (bump + dtaSize σ eNew) * Assn.gc := by
  rcases hok with ⟨hgeB, heqB, hgeA, heqA, hrest⟩
  have hkillA : dtaSlotAssn σ sA.ptr sA.entry * Assn.block (sA.ptr + dtaSize σ sA.entry) sA.deadAfter ≤
      Assn.block sA.ptr (dtaSize σ sA.entry + sA.deadAfter) := by
    calc _ ≤ Assn.block sA.ptr (dtaSize σ sA.entry) * Assn.block (sA.ptr + dtaSize σ sA.entry) sA.deadAfter :=
          Assn.mul_le_mul_of_le (dtaSlotAssn_le_block σ sA.ptr sA.entry) le_rfl
      _ = Assn.block sA.ptr (dtaSize σ sA.entry + sA.deadAfter) := (Assn.block_add ..).symm
  have hkillB : dtaSlotAssn σ sB.ptr sB.entry * Assn.block (sB.ptr + dtaSize σ sB.entry) sB.deadAfter ≤
      Assn.block sB.ptr (dtaSize σ sB.entry + sB.deadAfter) := by
    calc _ ≤ Assn.block sB.ptr (dtaSize σ sB.entry) * Assn.block (sB.ptr + dtaSize σ sB.entry) sB.deadAfter :=
          Assn.mul_le_mul_of_le (dtaSlotAssn_le_block σ sB.ptr sB.entry) le_rfl
      _ = Assn.block sB.ptr (dtaSize σ sB.entry + sB.deadAfter) := (Assn.block_add ..).symm
  have hsB_eq : sA.ptr + (dtaSize σ sA.entry + sA.deadAfter) = sB.ptr := by wr_omega
  have hkillAB : Assn.block sA.ptr (dtaSize σ sA.entry + sA.deadAfter) *
      Assn.block sB.ptr (dtaSize σ sB.entry + sB.deadAfter) =
      Assn.block sA.ptr (dtaSize σ sA.entry + sA.deadAfter + dtaSize σ sB.entry + sB.deadAfter) := by
    rw [← hsB_eq, ← Assn.block_add]; congr 1; wr_omega
  have hsptr : arenaAddr + (sA.ptr - arenaAddr) = sA.ptr := by wr_omega
  have hsum : sA.ptr - arenaAddr + (dtaSize σ sA.entry + sA.deadAfter + dtaSize σ sB.entry + sB.deadAfter) = bump := by wr_omega
  have habs := stkArenaAssn_absorbDead
    (d := dtaSize σ sA.entry + sA.deadAfter + dtaSize σ sB.entry + sB.deadAfter) hrest
  rw [hsptr, hsum] at habs
  have h1 : stkArenaAssn σ arenaAddr rest (sA.ptr - arenaAddr) *
      dtaSlotAssn σ sA.ptr sA.entry *
      Assn.block (sA.ptr + dtaSize σ sA.entry) sA.deadAfter *
      dtaSlotAssn σ sB.ptr sB.entry *
      Assn.block (sB.ptr + dtaSize σ sB.entry) sB.deadAfter ≤
      stkArenaAssn σ arenaAddr
        (absorbDead rest (dtaSize σ sA.entry + sA.deadAfter + dtaSize σ sB.entry + sB.deadAfter)) bump *
        Assn.gc := by
    calc _ = stkArenaAssn σ arenaAddr rest (sA.ptr - arenaAddr) *
          ((dtaSlotAssn σ sA.ptr sA.entry * Assn.block (sA.ptr + dtaSize σ sA.entry) sA.deadAfter) *
           (dtaSlotAssn σ sB.ptr sB.entry * Assn.block (sB.ptr + dtaSize σ sB.entry) sB.deadAfter)) := by ac_rfl
      _ ≤ stkArenaAssn σ arenaAddr rest (sA.ptr - arenaAddr) *
          (Assn.block sA.ptr (dtaSize σ sA.entry + sA.deadAfter) *
           Assn.block sB.ptr (dtaSize σ sB.entry + sB.deadAfter)) :=
          Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le hkillA hkillB)
      _ = stkArenaAssn σ arenaAddr rest (sA.ptr - arenaAddr) *
          Assn.block sA.ptr (dtaSize σ sA.entry + sA.deadAfter + dtaSize σ sB.entry + sB.deadAfter) := by
          rw [hkillAB]
      _ ≤ _ := habs
  have hpush := stkArenaAssn_push σ arenaAddr bump
    (absorbDead rest (dtaSize σ sA.entry + sA.deadAfter + dtaSize σ sB.entry + sB.deadAfter)) eNew
  calc _ ≤ (stkArenaAssn σ arenaAddr
        (absorbDead rest (dtaSize σ sA.entry + sA.deadAfter + dtaSize σ sB.entry + sB.deadAfter)) bump *
        Assn.gc) * dtaSlotAssn σ (arenaAddr + bump) eNew := Assn.mul_le_mul_of_le h1 le_rfl
    _ = (stkArenaAssn σ arenaAddr
        (absorbDead rest (dtaSize σ sA.entry + sA.deadAfter + dtaSize σ sB.entry + sB.deadAfter)) bump *
        dtaSlotAssn σ (arenaAddr + bump) eNew) * Assn.gc := by ac_rfl
    _ ≤ (stkArenaAssn σ arenaAddr (⟨eNew, arenaAddr + bump, 0⟩ ::
          absorbDead rest (dtaSize σ sA.entry + sA.deadAfter + dtaSize σ sB.entry + sB.deadAfter))
          (bump + dtaSize σ eNew) * Assn.gc) * Assn.gc :=
        Assn.mul_le_mul_of_le hpush le_rfl
    _ = _ := by rw [mul_assoc, Assn.gc_mul_gc]

theorem stkArenaOk_pop2_push {σ arenaAddr bump : ℕ} {sB sA : LiveSlot σ}
    {rest : List (LiveSlot σ)}
    (hok : StkArenaOk σ arenaAddr (sB :: sA :: rest) bump) (eNew : DtaEntry σ) :
    StkArenaOk σ arenaAddr
      (⟨eNew, arenaAddr + bump, 0⟩ ::
        absorbDead rest (dtaSize σ sA.entry + sA.deadAfter + dtaSize σ sB.entry + sB.deadAfter))
      (bump + dtaSize σ eNew) := by
  rcases hok with ⟨hgeB, heqB, hgeA, heqA, hrest⟩
  have hsum : sA.ptr - arenaAddr + (dtaSize σ sA.entry + sA.deadAfter + dtaSize σ sB.entry + sB.deadAfter) = bump := by wr_omega
  have habs := stkArenaOk_absorbDead
    (d := dtaSize σ sA.entry + sA.deadAfter + dtaSize σ sB.entry + sB.deadAfter) hrest
  rw [hsum] at habs
  exact stkArenaOk_push habs eNew

/-! ## 2. Stack backing buffers (`DtaStkBufs`) -/

/-- The 5 parallel backing arrays storing `(nv, 2^nv, Q, initQ, ptr)` for the DTA evaluation stack. -/
structure DtaStkBufs where
  nvB : List ℕ
  vB : List ℕ
  qB : List ℕ
  initB : List ℕ
  ptrB : List ℕ

/-- Heap ownership of the 5 parallel stack backing arrays at `stkBase`. -/
def dtaStkBufsAssn (stkBase cap : ℕ) (b : DtaStkBufs) : Assn :=
  Assn.list stkBase b.nvB *
  Assn.list (stkBase + cap) b.vB *
  Assn.list (stkBase + 2 * cap) b.qB *
  Assn.list (stkBase + 3 * cap) b.initB *
  Assn.list (stkBase + 4 * cap) b.ptrB

/-- Invariant tying `DtaStkBufs` to `slots` (index `0` = bottom, `slots.length - 1` = top). -/
structure DtaStkBufs.Ok {σ : ℕ} (cap : ℕ) (slots : List (LiveSlot σ)) (b : DtaStkBufs) : Prop where
  nv_len : b.nvB.length = cap
  v_len : b.vB.length = cap
  q_len : b.qB.length = cap
  init_len : b.initB.length = cap
  ptr_len : b.ptrB.length = cap
  sp_le : slots.length ≤ cap
  nv_take : b.nvB.take slots.length = slots.reverse.map fun s => s.entry.1
  v_take : b.vB.take slots.length = slots.reverse.map fun s => 2 ^ s.entry.1
  q_take : b.qB.take slots.length = slots.reverse.map fun s => s.entry.2.numStates
  init_take : b.initB.take slots.length = slots.reverse.map fun s => s.entry.2.init.1
  ptr_take : b.ptrB.take slots.length = slots.reverse.map fun s => s.ptr

theorem dtaStkBufs_list_take_set {buf xs : List ℕ} {val : ℕ}
    (htake : buf.take xs.length = xs) (hlen : xs.length < buf.length) :
    (buf.set xs.length val).take (xs.length + 1) = xs ++ [val] := by
  apply List.ext_getElem
  · simp [List.length_take]; wr_omega
  · intro i h1 h2
    simp only [List.getElem_take]
    by_cases hi : i < xs.length
    · rw [List.getElem_set_ne (by wr_omega), List.getElem_append_left hi]
      have h := congrArg (fun l => l[i]?) htake
      simp only [List.getElem?_take_of_lt hi, List.getElem?_eq_getElem (by wr_omega : i < buf.length),
        List.getElem?_eq_getElem hi, Option.some.injEq] at h
      exact h
    · have hieq : i = xs.length := by simp [List.length_take] at h1; wr_omega
      subst hieq
      rw [List.getElem_set_self, List.getElem_append_right le_rfl]
      simp

theorem dtaStkBufs_get_last {buf xs : List ℕ} {v : ℕ}
    (htake : buf.take (xs.length + 1) = xs ++ [v]) :
    (∀ hlt : xs.length < buf.length, buf[xs.length]'hlt = v) ∧ buf.take xs.length = xs := by
  constructor
  · intro hlt
    have h := congrArg (fun l => l[xs.length]?) htake
    simp only [List.getElem?_take_of_lt (Nat.lt_succ_self _), List.getElem?_eq_getElem hlt,
      List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
    exact h
  · have h := congrArg (List.take xs.length) htake
    rw [List.take_take, Nat.min_eq_left (Nat.le_succ _), List.take_left] at h
    exact h

theorem dtaStkBufs_ok_push {σ cap : ℕ} {slots : List (LiveSlot σ)} {b : DtaStkBufs}
    (hok : b.Ok cap slots) (hsp : slots.length < cap) (s : LiveSlot σ) :
    (⟨b.nvB.set slots.length s.entry.1,
      b.vB.set slots.length (2 ^ s.entry.1),
      b.qB.set slots.length s.entry.2.numStates,
      b.initB.set slots.length s.entry.2.init.1,
      b.ptrB.set slots.length s.ptr⟩ : DtaStkBufs).Ok cap (s :: slots) := by
  have push_one : ∀ (buf : List ℕ) (f : LiveSlot σ → ℕ),
      buf.length = cap → buf.take slots.length = slots.reverse.map f →
      (buf.set slots.length (f s)).take (s :: slots).length = (s :: slots).reverse.map f := by
    intro buf f hlen htake
    have hrl : (slots.reverse.map f).length = slots.length := by simp
    have h1 := dtaStkBufs_list_take_set (buf := buf) (xs := slots.reverse.map f) (val := f s)
      (by rw [hrl]; exact htake) (by rw [hrl, hlen]; exact hsp)
    simpa only [hrl, List.length_cons, List.reverse_cons, List.map_append, List.map_singleton] using h1
  exact ⟨by simp [hok.nv_len], by simp [hok.v_len], by simp [hok.q_len],
    by simp [hok.init_len], by simp [hok.ptr_len], by simp; wr_omega,
    push_one _ (fun x => x.entry.1) hok.nv_len hok.nv_take,
    push_one _ (fun x => 2 ^ x.entry.1) hok.v_len hok.v_take,
    push_one _ (fun x => x.entry.2.numStates) hok.q_len hok.q_take,
    push_one _ (fun x => x.entry.2.init.1) hok.init_len hok.init_take,
    push_one _ LiveSlot.ptr hok.ptr_len hok.ptr_take⟩

theorem dtaStkBufs_ok_absorbDead {σ cap d : ℕ} {slots : List (LiveSlot σ)} {b : DtaStkBufs}
    (hok : b.Ok cap slots) : b.Ok cap (absorbDead slots d) := by
  have hlen : (absorbDead slots d).length = slots.length := absorbDead_length slots d
  have hrev_entry : (absorbDead slots d).reverse.map LiveSlot.entry = slots.reverse.map LiveSlot.entry := by
    rw [List.map_reverse, absorbDead_map_entry, ← List.map_reverse]
  have hrev_ptr : (absorbDead slots d).reverse.map LiveSlot.ptr = slots.reverse.map LiveSlot.ptr := by
    rw [List.map_reverse, absorbDead_map_ptr, ← List.map_reverse]
  have hnv : ((absorbDead slots d).reverse.map fun s => s.entry.1) = slots.reverse.map fun s => s.entry.1 := by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map Sigma.fst) hrev_entry
  have hv : ((absorbDead slots d).reverse.map fun s => 2 ^ s.entry.1) = slots.reverse.map fun s => 2 ^ s.entry.1 := by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map fun e : DtaEntry σ => 2 ^ e.1) hrev_entry
  have hq : ((absorbDead slots d).reverse.map fun s => s.entry.2.numStates) = slots.reverse.map fun s => s.entry.2.numStates := by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map fun e : DtaEntry σ => e.2.numStates) hrev_entry
  have hinit : ((absorbDead slots d).reverse.map fun s => s.entry.2.init.1) = slots.reverse.map fun s => s.entry.2.init.1 := by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map fun e : DtaEntry σ => e.2.init.1) hrev_entry
  exact ⟨hok.nv_len, hok.v_len, hok.q_len, hok.init_len, hok.ptr_len, by have := hok.sp_le; wr_omega,
    by rw [hlen, hnv]; exact hok.nv_take,
    by rw [hlen, hv]; exact hok.v_take,
    by rw [hlen, hq]; exact hok.q_take,
    by rw [hlen, hinit]; exact hok.init_take,
    by rw [hlen, hrev_ptr]; exact hok.ptr_take⟩

theorem dtaStkBufs_ok_pop {σ cap : ℕ} {s : LiveSlot σ} {rest : List (LiveSlot σ)} {b : DtaStkBufs}
    (hok : b.Ok cap (s :: rest)) : b.Ok cap rest := by
  have pop_one : ∀ (buf : List ℕ) (f : LiveSlot σ → ℕ),
      buf.take (s :: rest).length = (s :: rest).reverse.map f →
      buf.take rest.length = rest.reverse.map f := by
    intro buf f htake
    have hrl : (rest.reverse.map f).length = rest.length := by simp
    have h1 : buf.take ((rest.reverse.map f).length + 1) = rest.reverse.map f ++ [f s] := by
      simpa only [hrl, List.length_cons, List.reverse_cons, List.map_append, List.map_singleton] using htake
    simpa only [hrl] using (dtaStkBufs_get_last h1).2
  exact ⟨hok.nv_len, hok.v_len, hok.q_len, hok.init_len, hok.ptr_len,
    by have := hok.sp_le; simp at this; wr_omega,
    pop_one _ (fun x => x.entry.1) hok.nv_take,
    pop_one _ (fun x => 2 ^ x.entry.1) hok.v_take,
    pop_one _ (fun x => x.entry.2.numStates) hok.q_take,
    pop_one _ (fun x => x.entry.2.init.1) hok.init_take,
    pop_one _ LiveSlot.ptr hok.ptr_take⟩

theorem dtaStkBufs_top_vals {σ cap : ℕ} {s : LiveSlot σ} {rest : List (LiveSlot σ)} {b : DtaStkBufs}
    (hok : b.Ok cap (s :: rest)) :
    (∀ h : rest.length < b.nvB.length, b.nvB[rest.length]'h = s.entry.1) ∧
    (∀ h : rest.length < b.vB.length, b.vB[rest.length]'h = 2 ^ s.entry.1) ∧
    (∀ h : rest.length < b.qB.length, b.qB[rest.length]'h = s.entry.2.numStates) ∧
    (∀ h : rest.length < b.initB.length, b.initB[rest.length]'h = s.entry.2.init.1) ∧
    (∀ h : rest.length < b.ptrB.length, b.ptrB[rest.length]'h = s.ptr) := by
  have top_one : ∀ (buf : List ℕ) (f : LiveSlot σ → ℕ),
      buf.take (s :: rest).length = (s :: rest).reverse.map f →
      ∀ h : rest.length < buf.length, buf[rest.length]'h = f s := by
    intro buf f htake h
    have hrl : (rest.reverse.map f).length = rest.length := by simp
    have h1 : buf.take ((rest.reverse.map f).length + 1) = rest.reverse.map f ++ [f s] := by
      simpa only [hrl, List.length_cons, List.reverse_cons, List.map_append, List.map_singleton] using htake
    have h2 := (dtaStkBufs_get_last h1).1 (by rw [hrl]; exact h)
    simpa only [hrl] using h2
  exact ⟨top_one _ (fun x => x.entry.1) hok.nv_take,
    top_one _ (fun x => 2 ^ x.entry.1) hok.v_take,
    top_one _ (fun x => x.entry.2.numStates) hok.q_take,
    top_one _ (fun x => x.entry.2.init.1) hok.init_take,
    top_one _ LiveSlot.ptr hok.ptr_take⟩

theorem dtaStkBufs_to_block (stkBase cap : ℕ) (b : DtaStkBufs)
    (h1 : b.nvB.length = cap) (h2 : b.vB.length = cap) (h3 : b.qB.length = cap)
    (h4 : b.initB.length = cap) (h5 : b.ptrB.length = cap) :
    dtaStkBufsAssn stkBase cap b ≤ Assn.block stkBase (5 * cap) * Assn.gc := by
  unfold dtaStkBufsAssn
  have s0 := Assn.list_le_block (a := stkBase) h1
  have s1 := Assn.list_le_block (a := stkBase + cap) h2
  have s2 := Assn.list_le_block (a := stkBase + 2 * cap) h3
  have s3 := Assn.list_le_block (a := stkBase + 3 * cap) h4
  have s4 := Assn.list_le_block (a := stkBase + 4 * cap) h5
  have hblk : Assn.block stkBase cap * Assn.block (stkBase + cap) cap *
      Assn.block (stkBase + 2 * cap) cap * Assn.block (stkBase + 3 * cap) cap *
      Assn.block (stkBase + 4 * cap) cap = Assn.block stkBase (5 * cap) := by
    rw [← Assn.block_add, show cap + cap = 2 * cap by wr_omega,
      ← Assn.block_add, show 2 * cap + cap = 3 * cap by wr_omega,
      ← Assn.block_add, show 3 * cap + cap = 4 * cap by wr_omega,
      ← Assn.block_add, show 4 * cap + cap = 5 * cap by wr_omega]
  calc _ ≤ Assn.block stkBase cap * Assn.block (stkBase + cap) cap *
        Assn.block (stkBase + 2 * cap) cap * Assn.block (stkBase + 3 * cap) cap *
        Assn.block (stkBase + 4 * cap) cap :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le s0 s1) s2) s3) s4
    _ = Assn.block stkBase (5 * cap) := hblk
    _ ≤ Assn.block stkBase (5 * cap) * Assn.gc := Assn.le_mul_gc _

theorem free_arena_split (addr sz rem : ℕ) (h : sz ≤ rem) :
    Assn.free addr rem ≤ Assn.free addr sz * Assn.free (addr + sz) (rem - sz) * Assn.gc := by
  conv_lhs => rw [show rem = sz + (rem - sz) by wr_omega]
  rw [Assn.free_add']
  exact Assn.le_mul_gc _

/-! ## 3. Uniform per-step space and cost bounds -/

/-- Maximum arena words allocated by a single RPN instruction when all intermediate automata
have at most `maxQ` states and `maxNv` set variables. -/
def dtaMaxCell (σ maxQ maxNv : ℕ) : ℕ :=
  σ * (2 ^ maxNv * maxQ * maxQ) + maxQ

/-- Uniform Word-RAM step bound for a single RPN instruction. -/
def evalStepCost (σ maxQ maxNv : ℕ) : ℕ :=
  (150 * (maxQ * maxQ) + 320) * (σ * (2 ^ maxNv * maxQ * maxQ)) +
  (70 * maxQ + 200) * maxQ + 260 * σ + 60 * maxNv + 800

theorem dtaSize_le_maxCell {σ maxQ maxNv : ℕ} (e : DtaEntry σ)
    (hnv : e.1 ≤ maxNv) (hQ : e.2.numStates ≤ maxQ) :
    dtaSize σ e ≤ dtaMaxCell σ maxQ maxNv := by
  unfold dtaSize dtaDeltaLen dtaMaxCell
  have h1 : 2 ^ e.1 ≤ 2 ^ maxNv := Nat.pow_le_pow_right (by wr_omega) hnv
  have h2 : 2 ^ e.1 * e.2.numStates ≤ 2 ^ maxNv * maxQ := Nat.mul_le_mul h1 hQ
  have h3 : 2 ^ e.1 * e.2.numStates * e.2.numStates ≤ 2 ^ maxNv * maxQ * maxQ := Nat.mul_le_mul h2 hQ
  have h4 : σ * (2 ^ e.1 * e.2.numStates * e.2.numStates) ≤ σ * (2 ^ maxNv * maxQ * maxQ) :=
    Nat.mul_le_mul_left σ h3
  wr_omega

/-! ## 4. Atomic DTA allocator (`allocAtomDtaWram`) and push step (`evalRpnPushWram`) -/

/-- Materialize an atomic RPN instruction (`op ∈ {0..4}` or `10 ≤ op < 20`) at `out` and return
its state count `Q`. -/
wram_def allocAtomDtaWram (botP subP singP childP fillP labP : ℕ)
    (k, lv, le, sigma, predBuf, op, a1, a2, a3, V, out) {
  if op == 0 {
    _u := botP(sigma, V, out)
    return 1
  } else {
    if op == 1 {
      _u := subP(sigma, V, a2, a3, out)
      return 2
    } else {
      if op == 2 {
        _u := singP(sigma, V, a2, out)
        return 3
      } else {
        if op == 3 {
          _u := childP(sigma, V, 0, a2, a3, out)
          return 4
        } else {
          if op == 4 {
            _u := childP(sigma, V, 1, a2, a3, out)
            return 4
          } else {
            predId := op - 10
            k1 := k + 1
            glueCode := sigma - 1 - k1 * lv - k1 * k1 * le
            _u := fillP(k, lv, le, glueCode, predId, a2, predBuf)
            _u := labP(sigma, V, a3, predBuf, out)
            return 2
          }
        }
      }
    }
  }
}

/-- Cost bound for `allocAtomDtaWram`. -/
def allocAtomCost (σ maxQ maxNv : ℕ) : ℕ :=
  200 * (σ * (2 ^ maxNv * maxQ * maxQ)) + 260 * σ + 450

/-- Ghost input for `allocAtomDtaSpec` (no `2 ^ boundVar` in its type). -/
structure AllocAtomData (k lv le : ℕ) where
  ins : RpnInstr
  pBuf : List ℕ
  maxQ : ℕ
  maxNv : ℕ
  eNew : DtaEntry (treeAlphabetSize k lv le)

def allocAtomDtaSpec (w : ℕ) : Spec (Σ k lv le : ℕ, AllocAtomData k lv le) where
  pre := fun ⟨k, lv, le, d⟩ args =>
    let σ := treeAlphabetSize k lv le
    ⨆ (predBuf : ℕ) (out : ℕ),
      ⌜args = [k, lv, le, σ, predBuf, d.ins.op, d.ins.a1, d.ins.a2, d.ins.a3, 2 ^ d.ins.a1, out] ∧
        d.ins.Valid k lv le d.maxNv ∧
        (d.ins.op < 5 ∨ 10 ≤ d.ins.op) ∧
        evalRpnStep k lv le d.ins [] = some [d.eNew] ∧
        4 ≤ d.maxQ ∧
        d.pBuf.length = σ ∧
        out + dtaSize σ d.eNew < 2 ^ w ∧
        predBuf + σ < 2 ^ w ∧
        100 < 2 ^ w⌝ *
      Assn.list predBuf d.pBuf *
      Assn.free out (dtaSize σ d.eNew) *
      $ (allocAtomCost σ d.maxQ d.maxNv : ℤ)
  post := fun ⟨k, lv, le, d⟩ args v =>
    let σ := treeAlphabetSize k lv le
    ⨆ (predBuf : ℕ) (out : ℕ) (pBuf' : List ℕ),
      ⌜args = [k, lv, le, σ, predBuf, d.ins.op, d.ins.a1, d.ins.a2, d.ins.a3, 2 ^ d.ins.a1, out] ∧
        v = d.eNew.2.numStates ∧
        pBuf'.length = σ⌝ *
      Assn.list predBuf pBuf' *
      dtaSlotAssn σ out d.eNew

private theorem push_valid_eNew_bounds {k lv le maxQ maxNv : ℕ}
    {ins : RpnInstr} {stk : DtaStack (treeAlphabetSize k lv le)}
    {eNew : DtaEntry (treeAlphabetSize k lv le)}
    (hval : ins.Valid k lv le maxNv)
    (hpush : ins.op < 5 ∨ 10 ≤ ins.op)
    (hstep : evalRpnStep k lv le ins stk = some (eNew :: stk))
    (hQ4 : 4 ≤ maxQ) :
    eNew.1 = ins.a1 ∧ eNew.1 ≤ maxNv ∧ eNew.2.numStates ≤ maxQ ∧ eNew.2.init.1 = 0 ∧
      evalRpnStep k lv le ins [] = some [eNew] := by
  rcases hval with ⟨h0, ha1, _, _⟩ | ⟨h1, ha1, hx, hy⟩ | ⟨h2, ha1, hx, _⟩ |
    ⟨h34, ha1, hx, hy⟩ | ⟨h567, _, _, _⟩ | ⟨h10, h20, ha1, hx, _⟩
  · simp [evalRpnStep, h0] at hstep; subst hstep
    exact ⟨rfl, ha1, by simp [DTA.bot]; wr_omega, rfl, by simp [evalRpnStep, h0]⟩
  · simp [evalRpnStep, h1, hx, hy] at hstep; subst hstep
    exact ⟨rfl, ha1, by simp [DTA.sub]; wr_omega, rfl, by simp [evalRpnStep, h1, hx, hy]⟩
  · simp [evalRpnStep, h2, hx] at hstep; subst hstep
    exact ⟨rfl, ha1, by simp [DTA.isSingleton]; wr_omega, rfl, by simp [evalRpnStep, h2, hx]⟩
  · rcases h34 with h3 | h4
    · simp [evalRpnStep, h3, hx, hy] at hstep; subst hstep
      exact ⟨rfl, ha1, by simp [DTA.childRel]; wr_omega, rfl, by simp [evalRpnStep, h3, hx, hy]⟩
    · simp [evalRpnStep, h4, hx, hy] at hstep; subst hstep
      exact ⟨rfl, ha1, by simp [DTA.childRel]; wr_omega, rfl, by simp [evalRpnStep, h4, hx, hy]⟩
  · wr_omega
  · unfold evalRpnStep at hstep
    match hop : ins.op with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => wr_omega
    | n + 8 =>
      simp only [hop, show 10 ≤ n + 8 ∧ n + 8 < 20 by wr_omega, and_self, ↓reduceIte, hx, ↓reduceDIte,
        Option.some.injEq, List.cons.injEq, and_true] at hstep
      subst hstep
      refine ⟨rfl, ha1, by simp [DTA.labPred]; wr_omega, rfl, ?_⟩
      simp [evalRpnStep, hop, show 10 ≤ n + 8 ∧ n + 8 < 20 by wr_omega, hx]

private theorem k_sq_lt_three_pow_succ_eval (k : ℕ) : (k + 1) * (k + 1) < 3 ^ (k + 1) := by
  match k with
  | 0 => decide
  | 1 => decide
  | k + 2 =>
    have ih := k_sq_lt_three_pow_succ_eval (k + 1)
    have h1 : (k + 3) * (k + 3) ≤ 3 * ((k + 2) * (k + 2)) := by wr_nlinarith
    have h2 : 3 * ((k + 2) * (k + 2)) < 3 * 3 ^ (k + 2) := Nat.mul_lt_mul_of_pos_left ih (by wr_omega)
    have h3 : 3 ^ (k + 3) = 3 * 3 ^ (k + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
    calc (k + 2 + 1) * (k + 2 + 1) = (k + 3) * (k + 3) := rfl
      _ ≤ 3 * ((k + 2) * (k + 2)) := h1
      _ < 3 * 3 ^ (k + 2) := h2
      _ = 3 ^ (k + 2 + 1) := h3.symm

set_option maxHeartbeats 400000 in
theorem allocAtomDtaWram_meets {w : ℕ} {p : Program}
    {f botP subP singP childP fillP labP : ℕ}
    (hp : p.procs[f]? = some (allocAtomDtaWram botP subP singP childP fillP labP))
    (hbot : Meets w p botP (dtaBotSpec w))
    (hsub : Meets w p subP (dtaSubSpec w))
    (hsing : Meets w p singP (dtaIsSingletonSpec w))
    (hchild : Meets w p childP (dtaChildRelSpec w))
    (hfill : Meets w p fillP (fillPredArrSpec w))
    (hlab : Meets w p labP (dtaLabPredSpec w)) :
    Meets w p f (allocAtomDtaSpec w) := by
  sep_enter ⟨k, lv, le, d⟩ with hval hpush hstep hQ4 hpBuf hout_w hpred_w hw100
  dsimp only [allocAtomDtaSpec] at *
  have hσ_pos : 0 < treeAlphabetSize k lv le := treeAlphabetSize_pos_eval k lv le
  obtain ⟨he1, he1_le, _, _, _⟩ := push_valid_eNew_bounds hval hpush hstep hQ4
  have h2nv_le : 2 ^ d.ins.a1 ≤ 2 ^ d.maxNv := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hmul_le : ∀ q ≤ d.maxQ,
      treeAlphabetSize k lv le * (2 ^ d.ins.a1 * q * q) ≤
      treeAlphabetSize k lv le * (2 ^ d.maxNv * d.maxQ * d.maxQ) := fun q hq =>
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h2nv_le hq) hq)
  sep_words
  sep_step -- if op == 0
  · have h0 : d.ins.op = 0 := by wr_omega
    have he_eq : d.eNew = ⟨d.ins.a1, DTA.bot _⟩ := by simp [evalRpnStep, h0] at hstep; exact hstep.symm
    have hdl_le := hmul_le 1 (by wr_omega)
    rw [he_eq] at hout_w ⊢
    simp only [dtaSize, dtaDeltaLen, dtaSlotAssn, DTA.bot] at hout_w ⊢
    sep_step from ⟨treeAlphabetSize k lv le, d.ins.a1⟩
    sep_run
    unfold allocAtomCost; wr_omega
  · sep_step -- if op == 1
    · have h1 : d.ins.op = 1 := by wr_omega
      have hxy : d.ins.a2 < d.ins.a1 ∧ d.ins.a3 < d.ins.a1 := by
        rcases hval with ⟨h, _⟩ | ⟨_, _, hx, hy⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> wr_omega
      have he_eq : d.eNew = ⟨d.ins.a1, DTA.sub (treeAlphabetSize k lv le) d.ins.a1 ⟨d.ins.a2, hxy.1⟩ ⟨d.ins.a3, hxy.2⟩⟩ := by
        simp [evalRpnStep, h1, hxy.1, hxy.2] at hstep; exact hstep.symm
      have hdl_le := hmul_le 2 (by wr_omega)
      rw [he_eq] at hout_w ⊢
      simp only [dtaSize, dtaDeltaLen, dtaSlotAssn, DTA.sub] at hout_w ⊢
      sep_step from ⟨treeAlphabetSize k lv le, d.ins.a1, ⟨d.ins.a2, hxy.1⟩, ⟨d.ins.a3, hxy.2⟩⟩
      sep_run
      unfold allocAtomCost; wr_omega
    · sep_step -- if op == 2
      · have h2 : d.ins.op = 2 := by wr_omega
        have hx : d.ins.a2 < d.ins.a1 := by
          rcases hval with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hx, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> wr_omega
        have he_eq : d.eNew = ⟨d.ins.a1, DTA.isSingleton (treeAlphabetSize k lv le) d.ins.a1 ⟨d.ins.a2, hx⟩⟩ := by
          simp [evalRpnStep, h2, hx] at hstep; exact hstep.symm
        have hdl_le := hmul_le 3 (by wr_omega)
        rw [he_eq] at hout_w ⊢
        simp only [dtaSize, dtaDeltaLen, dtaSlotAssn, DTA.isSingleton] at hout_w ⊢
        sep_step from ⟨treeAlphabetSize k lv le, d.ins.a1, ⟨d.ins.a2, hx⟩⟩
        sep_run
        unfold allocAtomCost; wr_omega
      · sep_step -- if op == 3
        · have h3 : d.ins.op = 3 := by wr_omega
          have hxy : d.ins.a2 < d.ins.a1 ∧ d.ins.a3 < d.ins.a1 := by
            rcases hval with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hx, hy⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> wr_omega
          have he_eq : d.eNew = ⟨d.ins.a1, DTA.childRel (treeAlphabetSize k lv le) d.ins.a1 false ⟨d.ins.a2, hxy.1⟩ ⟨d.ins.a3, hxy.2⟩⟩ := by
            simp [evalRpnStep, h3, hxy.1, hxy.2] at hstep; exact hstep.symm
          have hdl_le := hmul_le 4 (by wr_omega)
          rw [he_eq] at hout_w ⊢
          simp only [dtaSize, dtaDeltaLen, dtaSlotAssn, DTA.childRel] at hout_w ⊢
          sep_step from ⟨treeAlphabetSize k lv le, d.ins.a1, false, ⟨d.ins.a2, hxy.1⟩, ⟨d.ins.a3, hxy.2⟩⟩
          sep_run
          unfold allocAtomCost; wr_omega
        · sep_step -- if op == 4
          · have h4 : d.ins.op = 4 := by wr_omega
            have hxy : d.ins.a2 < d.ins.a1 ∧ d.ins.a3 < d.ins.a1 := by
              rcases hval with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hx, hy⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> wr_omega
            have he_eq : d.eNew = ⟨d.ins.a1, DTA.childRel (treeAlphabetSize k lv le) d.ins.a1 true ⟨d.ins.a2, hxy.1⟩ ⟨d.ins.a3, hxy.2⟩⟩ := by
              simp [evalRpnStep, h4, hxy.1, hxy.2] at hstep; exact hstep.symm
            have hdl_le := hmul_le 4 (by wr_omega)
            rw [he_eq] at hout_w ⊢
            simp only [dtaSize, dtaDeltaLen, dtaSlotAssn, DTA.childRel] at hout_w ⊢
            sep_step from ⟨treeAlphabetSize k lv le, d.ins.a1, true, ⟨d.ins.a2, hxy.1⟩, ⟨d.ins.a3, hxy.2⟩⟩
            sep_run
            unfold allocAtomCost; wr_omega
          · have hlab_v : 10 ≤ d.ins.op ∧ d.ins.op < 20 ∧ d.ins.a3 < d.ins.a1 ∧
                PredParamOk k lv le (d.ins.op - 10) d.ins.a2 ∧ d.ins.a2 < treeAlphabetSize k lv le := by
              rcases hval with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h10, h20, _, hx, hpar⟩ <;> try wr_omega
              have hsig_def : treeAlphabetSize k lv le = 3 ^ (k + 1) + 1 + (k + 1) * lv + (k + 1) * (k + 1) * le := rfl
              have hk1_sq := k_sq_lt_three_pow_succ_eval k
              have ha2_lt : d.ins.a2 < treeAlphabetSize k lv le := by
                rcases hpar with ⟨_, h0⟩ | ⟨_, hlt⟩ | ⟨_, hlt⟩ | ⟨_, hlt⟩
                · wr_omega
                · have : k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_self (k + 1); wr_omega
                · have : lv ≤ (k + 1) * lv := Nat.le_mul_of_pos_left lv (by wr_omega); wr_omega
                · have : le ≤ (k + 1) * (k + 1) * le := Nat.le_mul_of_pos_left le (by positivity); wr_omega
              refine ⟨h10, h20, hx, ⟨by wr_omega, ?_, ?_, ?_⟩, ha2_lt⟩
              · intro h168
                rcases hpar with ⟨h0, _⟩ | ⟨_, hlt⟩ | ⟨h7, _⟩ | ⟨h9, _⟩ <;> wr_omega
              · intro h7
                rcases hpar with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hlt⟩ | ⟨h9, _⟩ <;> wr_omega
              · intro h9
                rcases hpar with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h7, _⟩ | ⟨_, hlt⟩ <;> wr_omega
            obtain ⟨h10, h20, hx, hparam, ha2_lt⟩ := hlab_v
            have he_eq : d.eNew = ⟨d.ins.a1, DTA.labPred (treeAlphabetSize k lv le) d.ins.a1
                (evalPred k lv le (d.ins.op - 10) d.ins.a2) ⟨d.ins.a3, hx⟩⟩ := by
              unfold evalRpnStep at hstep
              match hop : d.ins.op with
              | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => wr_omega
              | n + 8 =>
                simp only [hop, show 10 ≤ n + 8 ∧ n + 8 < 20 by wr_omega, and_self, ↓reduceIte, hx, ↓reduceDIte,
                  Option.some.injEq, List.cons.injEq, and_true] at hstep
                exact hstep.symm
            have hdl_le := hmul_le 2 (by wr_omega)
            have hsig_def : treeAlphabetSize k lv le = 3 ^ (k + 1) + 1 + (k + 1) * lv + (k + 1) * (k + 1) * le := rfl
            have hk1_sq := k_sq_lt_three_pow_succ_eval k
            have hk_lt_sig : k < treeAlphabetSize k lv le := by
              have : k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_self (k + 1); wr_omega
            have hk1_sq_w : (k + 1) * (k + 1) < 2 ^ w := by wr_omega
            have hk1_lv_w : (k + 1) * lv < 2 ^ w := by wr_omega
            have hk1_sq_le_w : (k + 1) * (k + 1) * le < 2 ^ w := by wr_omega
            have hglue_eq : treeAlphabetSize k lv le - 1 - (k + 1) * lv - (k + 1) * (k + 1) * le = 3 ^ (k + 1) := by wr_omega
            have hQ_lab : (DTA.labPred (treeAlphabetSize k lv le) d.ins.a1
                (evalPred k lv le (d.ins.op - 10) d.ins.a2) ⟨d.ins.a3, hx⟩).numStates = 2 := rfl
            rw [he_eq] at hout_w ⊢
            simp only [dtaSize, dtaDeltaLen, dtaSlotAssn, hQ_lab] at hout_w ⊢
            sep_step -- predId := op - 10
            sep_step -- k1 := k + 1
            sep_step; rw [hglue_eq] at hglueCode; subst glueCode -- glueCode := 3^(k+1)
            sep_step from (k, lv, le, d.ins.op - 10, d.ins.a2, d.pBuf) -- fillP
            sep_step from ⟨treeAlphabetSize k lv le, d.ins.a1, evalPred k lv le (d.ins.op - 10) d.ins.a2, ⟨d.ins.a3, hx⟩⟩ -- labP
            sep_run
            unfold allocAtomCost; wr_omega

/-- Execute one atomic push RPN instruction (`op ∈ {0, 1, 2, 3, 4}` or `10 ≤ op < 20`),
allocating the new DTA at `arenaAddr + bump` and pushing it onto the stack. -/
wram_def evalRpnPushWram (pow2P allocP : ℕ)
    (k, lv, le, sigma, stkBase, maxDepth, predBuf, arenaAddr, stAddr, op, a1, a2, a3) {
  sp := mem[stAddr + 0]
  bump := mem[stAddr + 1]
  V := pow2P(a1)
  out := arenaAddr + bump
  Q := allocP(k, lv, le, sigma, predBuf, op, a1, a2, a3, V, out)
  sz := sigma * (V * Q * Q) + Q
  mem[stkBase + sp] := a1
  mem[stkBase + maxDepth + sp] := V
  mem[stkBase + 2 * maxDepth + sp] := Q
  mem[stkBase + 3 * maxDepth + sp] := 0
  mem[stkBase + 4 * maxDepth + sp] := out
  mem[stAddr + 0] := sp + 1
  mem[stAddr + 1] := bump + sz
  return 0
}

/-- Ghost input for `evalRpnPushSpec` (no `2 ^ boundVar` in its type). -/
structure PushStepData (k lv le : ℕ) where
  ins : RpnInstr
  slots : List (LiveSlot (treeAlphabetSize k lv le))
  bufs : DtaStkBufs
  pBuf : List ℕ
  bump : ℕ
  maxQ : ℕ
  maxNv : ℕ
  maxDepth : ℕ
  arenaCap : ℕ
  eNew : DtaEntry (treeAlphabetSize k lv le)

def evalRpnPushSpec (w : ℕ) : Spec (Σ k lv le : ℕ, PushStepData k lv le) where
  pre := fun ⟨k, lv, le, d⟩ args =>
    let σ := treeAlphabetSize k lv le
    ⨆ (stkBase : ℕ) (predBuf : ℕ) (arenaAddr : ℕ) (stAddr : ℕ),
      ⌜args = [k, lv, le, σ, stkBase, d.maxDepth, predBuf, arenaAddr, stAddr,
          d.ins.op, d.ins.a1, d.ins.a2, d.ins.a3] ∧
        d.ins.Valid k lv le d.maxNv ∧
        (d.ins.op < 5 ∨ 10 ≤ d.ins.op) ∧
        evalRpnStep k lv le d.ins (d.slots.map LiveSlot.entry) =
          some (d.eNew :: d.slots.map LiveSlot.entry) ∧
        4 ≤ d.maxQ ∧
        d.slots.length < d.maxDepth ∧
        d.bufs.Ok d.maxDepth d.slots ∧
        StkArenaOk σ arenaAddr d.slots d.bump ∧
        d.pBuf.length = σ ∧
        d.bump + dtaMaxCell σ d.maxQ d.maxNv ≤ d.arenaCap ∧
        stkBase + 5 * d.maxDepth < 2 ^ w ∧
        predBuf + σ < 2 ^ w ∧
        arenaAddr + d.arenaCap < 2 ^ w ∧
        stAddr + 2 < 2 ^ w ∧
        100 < 2 ^ w⌝ *
      dtaStkBufsAssn stkBase d.maxDepth d.bufs *
      Assn.list predBuf d.pBuf *
      stkArenaAssn σ arenaAddr d.slots d.bump *
      Assn.free (arenaAddr + d.bump) (d.arenaCap - d.bump) *
      Assn.list stAddr [d.slots.length, d.bump] *
      $ (evalStepCost σ d.maxQ d.maxNv : ℤ)
  post := fun ⟨k, lv, le, d⟩ args v =>
    let σ := treeAlphabetSize k lv le
    ⨆ (stkBase : ℕ) (predBuf : ℕ) (arenaAddr : ℕ) (stAddr : ℕ) (pBuf' : List ℕ) (bufs' : DtaStkBufs),
      let slots' : List (LiveSlot σ) := ⟨d.eNew, arenaAddr + d.bump, 0⟩ :: d.slots
      let bump' := d.bump + dtaSize σ d.eNew
      ⌜args = [k, lv, le, σ, stkBase, d.maxDepth, predBuf, arenaAddr, stAddr,
          d.ins.op, d.ins.a1, d.ins.a2, d.ins.a3] ∧
        v = 0 ∧
        pBuf'.length = σ ∧
        bufs'.Ok d.maxDepth slots' ∧
        StkArenaOk σ arenaAddr slots' bump' ∧
        bump' ≤ d.bump + dtaMaxCell σ d.maxQ d.maxNv⌝ *
      dtaStkBufsAssn stkBase d.maxDepth bufs' *
      Assn.list predBuf pBuf' *
      stkArenaAssn σ arenaAddr slots' bump' *
      Assn.free (arenaAddr + bump') (d.arenaCap - bump') *
      Assn.list stAddr [d.slots.length + 1, bump']

theorem unpack_dtaStkBufs (stkBase cap : ℕ) (b : DtaStkBufs) :
    dtaStkBufsAssn stkBase cap b ≤
      Assn.list stkBase b.nvB * Assn.list (stkBase + cap) b.vB *
      Assn.list (stkBase + 2 * cap) b.qB * Assn.list (stkBase + 3 * cap) b.initB *
      Assn.list (stkBase + 4 * cap) b.ptrB * Assn.gc := by
  unfold dtaStkBufsAssn; exact Assn.le_mul_gc _

theorem pack_dtaStkBufs (stkBase cap : ℕ) (b : DtaStkBufs) :
    Assn.list stkBase b.nvB * Assn.list (stkBase + cap) b.vB *
    Assn.list (stkBase + 2 * cap) b.qB * Assn.list (stkBase + 3 * cap) b.initB *
    Assn.list (stkBase + 4 * cap) b.ptrB ≤
      dtaStkBufsAssn stkBase cap b * Assn.gc := by
  unfold dtaStkBufsAssn; exact Assn.le_mul_gc _

set_option maxHeartbeats 400000 in
theorem evalRpnPushWram_meets {w : ℕ} {p : Program} {f pow2P allocP : ℕ}
    (hp : p.procs[f]? = some (evalRpnPushWram pow2P allocP))
    (hpow2 : Meets w p pow2P (pow2Spec w))
    (halloc : Meets w p allocP (allocAtomDtaSpec w)) :
    Meets w p f (evalRpnPushSpec w) := by
  sep_enter ⟨k, lv, le, d⟩ with hval hpush hstep hQ4 hsp_lt hbufs harena hpBuf hcap_rem
    hstk_w hpred_w harena_w hst_w hw100
  dsimp only [evalRpnPushSpec] at *
  have hσ_pos : 0 < treeAlphabetSize k lv le := treeAlphabetSize_pos_eval k lv le
  obtain ⟨he1, he1_le, heQ_le, heInit, hstep0⟩ := push_valid_eNew_bounds hval hpush hstep hQ4
  have hsz_le : dtaSize (treeAlphabetSize k lv le) d.eNew ≤
      dtaMaxCell (treeAlphabetSize k lv le) d.maxQ d.maxNv :=
    dtaSize_le_maxCell d.eNew he1_le heQ_le
  have h2nv_le : 2 ^ d.ins.a1 ≤ 2 ^ d.maxNv := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have h2a1_lt : 2 ^ d.ins.a1 < 2 ^ w := by
    have hq : 1 ≤ d.maxQ * d.maxQ := Nat.mul_pos (by wr_omega) (by wr_omega)
    have h1 : 2 ^ d.ins.a1 ≤ 2 ^ d.maxNv * d.maxQ * d.maxQ := by
      calc 2 ^ d.ins.a1 ≤ 2 ^ d.maxNv := h2nv_le
        _ ≤ 2 ^ d.maxNv * (d.maxQ * d.maxQ) := Nat.le_mul_of_pos_right _ hq
        _ = 2 ^ d.maxNv * d.maxQ * d.maxQ := by ring
    have h2 : 2 ^ d.maxNv * d.maxQ * d.maxQ ≤ dtaMaxCell (treeAlphabetSize k lv le) d.maxQ d.maxNv := by
      unfold dtaMaxCell; have := Nat.le_mul_of_pos_left (2 ^ d.maxNv * d.maxQ * d.maxQ) hσ_pos; wr_omega
    wr_omega
  have hsz_eq : treeAlphabetSize k lv le * (2 ^ d.ins.a1 * d.eNew.2.numStates * d.eNew.2.numStates) +
      d.eNew.2.numStates = dtaSize (treeAlphabetSize k lv le) d.eNew := by
    simp only [dtaSize, dtaDeltaLen, he1]
  have hvqq_w : 2 ^ d.ins.a1 * d.eNew.2.numStates * d.eNew.2.numStates < 2 ^ w := by
    have h1 := Nat.le_mul_of_pos_left (2 ^ d.ins.a1 * d.eNew.2.numStates * d.eNew.2.numStates) hσ_pos
    wr_omega
  have hvq_w : 2 ^ d.ins.a1 * d.eNew.2.numStates < 2 ^ w := by
    have h1 := Nat.le_mul_of_pos_right (2 ^ d.ins.a1 * d.eNew.2.numStates) d.eNew.2.init.pos
    wr_omega
  have hdl_w : treeAlphabetSize k lv le * (2 ^ d.ins.a1 * d.eNew.2.numStates * d.eNew.2.numStates) < 2 ^ w := by wr_omega
  have hstk_len : d.bufs.nvB.length = d.maxDepth ∧ d.bufs.vB.length = d.maxDepth ∧
      d.bufs.qB.length = d.maxDepth ∧ d.bufs.initB.length = d.maxDepth ∧
      d.bufs.ptrB.length = d.maxDepth :=
    ⟨hbufs.nv_len, hbufs.v_len, hbufs.q_len, hbufs.init_len, hbufs.ptr_len⟩
  have hstk_ok_push :
      (⟨d.bufs.nvB.set d.slots.length d.eNew.1,
        d.bufs.vB.set d.slots.length (2 ^ d.eNew.1),
        d.bufs.qB.set d.slots.length d.eNew.2.numStates,
        d.bufs.initB.set d.slots.length d.eNew.2.init.1,
        d.bufs.ptrB.set d.slots.length (arenaAddr + d.bump)⟩ : DtaStkBufs).Ok
        d.maxDepth (⟨d.eNew, arenaAddr + d.bump, 0⟩ :: d.slots) :=
    dtaStkBufs_ok_push hbufs hsp_lt ⟨d.eNew, arenaAddr + d.bump, 0⟩
  have harena_ok_push := stkArenaOk_push harena d.eNew
  have hfree_split :
      Assn.free (arenaAddr + d.bump) (d.arenaCap - d.bump) ≤
        Assn.free (arenaAddr + d.bump) (dtaSize (treeAlphabetSize k lv le) d.eNew) *
        Assn.free (arenaAddr + (d.bump + dtaSize (treeAlphabetSize k lv le) d.eNew))
          (d.arenaCap - (d.bump + dtaSize (treeAlphabetSize k lv le) d.eNew)) *
        Assn.gc := by
    simpa only [Nat.add_assoc, Nat.sub_sub] using
      free_arena_split (arenaAddr + d.bump) (dtaSize (treeAlphabetSize k lv le) d.eNew) (d.arenaCap - d.bump) (by wr_omega)
  sep_apply unpack_dtaStkBufs stkBase d.maxDepth d.bufs
  sep_words
  sep_step; simp only [List.getElem_cons_zero] at hsp; subst sp
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hbump; subst bump
  sep_step from d.ins.a1 -- V := pow2P(a1)
  try subst V
  sep_step; subst out -- out := arenaAddr + d.bump
  sep_apply hfree_split
  sep_step from ⟨k, lv, le, (⟨d.ins, d.pBuf, d.maxQ, d.maxNv, d.eNew⟩ : AllocAtomData k lv le)⟩ -- Q := allocP(...)
  try subst Q
  sep_step; rw [hsz_eq] at hsz; subst sz -- sz := dtaSize σ d.eNew
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  let bufs' : DtaStkBufs :=
    ⟨d.bufs.nvB.set d.slots.length d.ins.a1,
     d.bufs.vB.set d.slots.length (2 ^ d.ins.a1),
     d.bufs.qB.set d.slots.length d.eNew.2.numStates,
     d.bufs.initB.set d.slots.length 0,
     d.bufs.ptrB.set d.slots.length (arenaAddr + d.bump)⟩
  sep_apply pack_dtaStkBufs stkBase d.maxDepth bufs'
  sep_apply stkArenaAssn_push (treeAlphabetSize k lv le) arenaAddr d.bump d.slots d.eNew
  sep_run
  · have hle : 200 * (treeAlphabetSize k lv le * (2 ^ d.maxNv * d.maxQ * d.maxQ)) ≤
        (150 * (d.maxQ * d.maxQ) + 320) * (treeAlphabetSize k lv le * (2 ^ d.maxNv * d.maxQ * d.maxQ)) :=
      Nat.mul_le_mul_right _ (by wr_omega)
    unfold evalStepCost allocAtomCost; wr_omega
  · simpa only [bufs', he1, heInit] using hstk_ok_push

end MinorDecomp.Mso

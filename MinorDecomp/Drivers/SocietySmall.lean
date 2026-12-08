module

public import MinorDecomp.Drivers.Contracts
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Small-input helper `societySmall`, block fill, and overlapping copy

This file provides the low-level memory helpers and the small-input driver procedure
`societySmall` used by `MinorDecomp/Drivers/Society.lean`:

* `copyUp`, `copyUpSpec`, `copyUpBlockSpec`: copy `n` words from `src` down to `dst` (`dst ≤ src`,
  allowing overlap).
* `fillBlockSpec`, `fillBlock_meets`: block-owned wrapper around `WordRAM.Std.fill` to zero a
  dirty scratch region before passing it as `Assn.free`.
* `societySmall`, `societySmallSpec`, `societySmall_meets`: prepares `smallSocietySpace d_sm q S.size`
  zeroed scratch cells starting at `len = (q :: S.encode).length`, calls `SmallSociety`, copies the
  tagged answer down to address `0`, and returns its length.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Copying a list down to a lower address (allowing overlap) -/

/-- Copy `n` words from `src` down to `dst`, safe whenever `dst ≤ src` (the ranges may overlap). -/
wram_def copyUp (src, dst, n) {
  for i in 0 .. n {
    mem[dst + i] := mem[src + i]
  }
  return 0
}

/-- Specification of `copyUp` on a contiguous list `pref ++ xs` at `d`: copies `xs` (at
`d + pref.length`) down to `d`. -/
def copyUpSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (pref, xs) args => ⨆ d : ℕ,
    ⌜args = [d + pref.length, d, xs.length] ∧ 1 < 2 ^ w⌝ *
    Assn.list d (pref ++ xs)
  post := fun (pref, xs) args v => ⨆ d : ℕ,
    ⌜args = [d + pref.length, d, xs.length] ∧ v = 0⌝ *
    Assn.list d xs * Assn.list (d + xs.length) ((pref ++ xs).drop xs.length)

private theorem copyUp_getElem {pref xs : List ℕ} {i : ℕ} (hi : i < xs.length)
    (hlt : pref.length + i < (xs.take i ++ (pref ++ xs).drop i).length) :
    (xs.take i ++ (pref ++ xs).drop i)[pref.length + i]'hlt = xs[i] := by
  have ht : (xs.take i).length = i := by rw [List.length_take, Nat.min_eq_left hi.le]
  rw [List.getElem_append_right (by wr_omega), List.getElem_drop]
  have hidx : i + (pref.length + i - (xs.take i).length) = pref.length + i := by wr_omega
  simp only [hidx]
  rw [List.getElem_append_right (by wr_omega)]
  simp

theorem copyUp_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some copyUp) :
    Meets w p f ((copyUpSpec w).withCost fun x _ => 17 * x.2.length + 10) := by
  sep_enter ⟨pref, xs⟩ with hw
  sep_for fun i => ⟨[d + pref.length, d, xs.length, i], i ≤ xs.length, 8 * (xs.length - i) + 2,
    [Assn.list d (xs.take i ++ (pref ++ xs).drop i)]⟩
  · have hlen : (xs.take i ++ (pref ++ xs).drop i).length = pref.length + xs.length := by
      simp only [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left hhi.le]
      wr_omega
    sep_run
    rw [copyUp_getElem hhi]
    exact set_take_append_drop hhi (by simp) rfl
  · rw [List.take_of_length_le le_rfl]
    sep_apply Assn.list_append d xs ((pref ++ xs).drop xs.length)
    sep_run

/-- Block-prefix specification of `copyUp`: owns `Assn.block d k` followed by `Assn.list (d + k) xs`,
and leaves `Assn.list d xs` (discarding the remaining `k` cells into `gc`). -/
def copyUpBlockSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, k) args => ⨆ d : ℕ,
    ⌜args = [d + k, d, xs.length] ∧ 1 < 2 ^ w⌝ *
    Assn.block d k * Assn.list (d + k) xs
  post := fun (xs, k) args v => ⨆ d : ℕ,
    ⌜args = [d + k, d, xs.length] ∧ v = 0⌝ *
    Assn.list d xs

theorem copyUpBlock_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some copyUp) :
    Meets w p f ((copyUpBlockSpec w).withCost fun x _ => 17 * x.1.length + 10) := by
  have hm := copyUp_meets (w := w) hp
  refine ⟨copyUp, hp, fun ⟨xs, k⟩ args => ?_⟩
  refine Tri.mono_pre ?_ (fun ρ => le_rfl)
  intro st ω h hf cr hpre hd hin hok hwok
  obtain ⟨hρ, hpre'⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hsp, hc2⟩ := hpre'
  obtain ⟨d, hd_app⟩ := (Assn.iSup_apply _ _ _).mp hsp
  obtain ⟨h1a, h1b, c1a, c1b, hd1ab, rfl, rfl, hblk_p, hxs⟩ := hd_app
  obtain ⟨⟨hargs, hw2⟩, hblk⟩ := Assn.pure_mul_apply.mp hblk_p
  obtain ⟨pref, hpref_app⟩ := (Assn.iSup_apply _ _ _).mp hblk
  obtain ⟨hlen, hpref⟩ := Assn.pure_mul_apply.mp hpref_app
  have hlist_app : Assn.list d (pref ++ xs) (h1a.union h1b) (c1a + c1b) := by
    rw [Assn.list_append, hlen]
    exact ⟨h1a, h1b, c1a, c1b, hd1ab, rfl, rfl, hpref, hxs⟩
  have hpre_cu : (fun ρ => ⌜ρ = argRegs args⌝ *
      ((copyUpSpec w).withCost fun x _ => 17 * x.2.length + 10).pre (pref, xs) args) st.regs
      ((h1a.union h1b).union h2) ((c1a + c1b) + c2) := by
    refine Assn.pure_mul_apply.mpr ⟨hρ, ?_⟩
    refine ⟨h1a.union h1b, h2, c1a + c1b, c2, hd12, rfl, rfl, ?_, hc2⟩
    refine (Assn.iSup_apply _ _ _).mpr ⟨d, Assn.pure_mul_apply.mpr ⟨⟨?_, hw2⟩, hlist_app⟩⟩
    rw [hlen]; exact hargs
  obtain ⟨o, st', cost, h', c', hrun, hpost, hd', hin', hok', hcost⟩ :=
    (hm.tri hp (pref, xs) args) st ω ((h1a.union h1b).union h2) hf ((c1a + c1b) + c2)
      hpre_cu hd hin hok hwok
  refine ⟨o, st', cost, h', c', hrun, ?_, hd', hin', hok', hcost⟩
  obtain ⟨ha, hb, ca, cb, hdab, rfl, rfl, hp', hgc⟩ := hpost
  obtain ⟨d', hd'app⟩ := (Assn.iSup_apply _ _ _).mp hp'
  obtain ⟨ha1, ha2, ca1, ca2, hda12, rfl, rfl, hpxs, htail⟩ := hd'app
  obtain ⟨⟨hargs', hv⟩, hxs'⟩ := Assn.pure_mul_apply.mp hpxs
  have hgc' : Assn.gc (ha2.union hb) (ca2 + cb) := by
    have hnd := Assn.noDebt_list (d' + xs.length) ((pref ++ xs).drop xs.length) ha2 ca2 htail
    rw [← Assn.gc_mul_gc]
    exact ⟨ha2, hb, ca2, cb, (Heap.disjoint_union_left.mp hdab).2, rfl, rfl, hnd, hgc⟩
  rw [Heap.union_assoc, add_assoc]
  refine ⟨ha1, ha2.union hb, ca1, ca2 + cb,
    Heap.disjoint_union_right.mpr ⟨hda12, (Heap.disjoint_union_left.mp hdab).1⟩, rfl, rfl, ?_, hgc'⟩
  refine (Assn.iSup_apply _ _ _).mpr ⟨d', Assn.pure_mul_apply.mpr ⟨⟨?_, hv⟩, hxs'⟩⟩
  rw [← hlen]; exact hargs'

/-! ## Zeroing an owned block with `WordRAM.Std.fill` -/

/-- Block-owned specification of `WordRAM.Std.fill`: overwrites `Assn.block a n` with `v`. -/
def fillBlockSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (n, v) args => ⨆ a : ℕ,
    ⌜args = [a, n, v] ∧ 1 < 2 ^ w⌝ * Assn.block a n
  post := fun (n, v) args r => ⨆ a : ℕ,
    ⌜args = [a, n, v] ∧ r = 0⌝ * Assn.list a (List.replicate n v)

theorem fillBlock_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some WordRAM.Std.fill) :
    Meets w p f ((fillBlockSpec w).withCost fun x _ => 14 * x.1 + 10) := by
  have hm := WordRAM.Std.fill_meets (w := w) hp
  refine ⟨WordRAM.Std.fill, hp, fun ⟨n, v⟩ args => ?_⟩
  refine Tri.mono_pre ?_ (fun ρ => le_rfl)
  intro st ω h hf cr hpre hd hin hok hwok
  obtain ⟨hρ, hpre'⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hsp, hc2⟩ := hpre'
  obtain ⟨a, ha_app⟩ := (Assn.iSup_apply _ _ _).mp hsp
  obtain ⟨⟨hargs, hw2⟩, hblk⟩ := Assn.pure_mul_apply.mp ha_app
  obtain ⟨xs, hxs_app⟩ := (Assn.iSup_apply _ _ _).mp hblk
  obtain ⟨hlen, hxs⟩ := Assn.pure_mul_apply.mp hxs_app
  have hpre_f : (fun ρ => ⌜ρ = argRegs args⌝ *
      ((WordRAM.Std.fillSpec w).withCost fun x _ => 14 * x.1.length + 10).pre (xs, v) args) st.regs
      (h1.union h2) (c1 + c2) := by
    refine Assn.pure_mul_apply.mpr ⟨hρ, ?_⟩
    refine ⟨h1, h2, c1, c2, hd12, rfl, rfl, ?_, ?_⟩
    · refine (Assn.iSup_apply _ _ _).mpr ⟨a, Assn.pure_mul_apply.mpr ⟨⟨?_, hw2⟩, hxs⟩⟩
      rw [hlen]; exact hargs
    · dsimp only; rw [hlen]; exact hc2
  obtain ⟨o, st', cost, h', c', hrun, hpost, hd', hin', hok', hcost⟩ :=
    (hm.tri hp (xs, v) args) st ω (h1.union h2) hf (c1 + c2) hpre_f hd hin hok hwok
  refine ⟨o, st', cost, h', c', hrun, ?_, hd', hin', hok', hcost⟩
  obtain ⟨ha, hb, ca, cb, hdab, rfl, rfl, hp', hgc⟩ := hpost
  obtain ⟨a', ha'app⟩ := (Assn.iSup_apply _ _ _).mp hp'
  obtain ⟨⟨hargs', hr⟩, hrep⟩ := Assn.pure_mul_apply.mp ha'app
  refine ⟨ha, hb, ca, cb, hdab, rfl, rfl, ?_, hgc⟩
  refine (Assn.iSup_apply _ _ _).mpr ⟨a', Assn.pure_mul_apply.mpr ⟨⟨?_, hr⟩, ?_⟩⟩
  · rw [← hlen]; exact hargs'
  · rw [← hlen]; exact hrep

/-! ## The small-input procedure `societySmall` -/

/-- Step budget of `societySmall` as a function of `q` and `N = S.size`. -/
def societySmallTime (d_sm : ℕ) (T_sm : ℕ → ℕ → ℕ) (q N : ℕ) : ℕ :=
  T_sm q N + 56 * smallSocietySpace d_sm q N + 200

/-- Small-input driver procedure: reads `q`, `n`, `m` from `q :: S.encode` at address `0`,
computes `sp = (q + n + m + 2) ^ (d_sm + 1)`, zeroes `[len, len + sp)` via `fillP`, calls
`smallP(q, 1, len - 1, len)`, copies the tagged answer down to address `0` via `copyUpP`, and
returns its word length. -/
wram_def societySmall (d_sm smallP fillP copyUpP : ℕ) (len) {
  q := mem[0]
  n := mem[1]
  m := mem[2]
  sz := n + m
  sLen := len - 1
  base := q + sz + 2
  sp := 1
  for i in 0 .. d_sm + 1 {
    sp := sp * base
  }
  z := fillP(len, sp, 0)
  h3 := smallP(q, 1, sLen, len)
  outPtr := mem[len]
  outLen := mem[len + 1]
  x := copyUpP(outPtr, 0, outLen)
  return outLen
}

/-- Specification of `societySmall`: starts with `q :: S.encode` at address `0` and dirty owned
scratch `Assn.block len (2 ^ w - len)`, and returns the length of a valid society answer written at
address `0` whose length is bounded by the time budget `T q S`. -/
def societySmallSpec (w : ℕ) (Fit : ℕ → Society → Prop) (T : ℕ → Society → ℕ) :
    Spec (ℕ × Society) where
  pre := fun (q, S) args =>
    ⌜args = [(q :: S.encode).length] ∧ 4 ≤ q ∧ S.IsValid ∧ Fit q S⌝ * $ (T q S : ℤ) *
    (Assn.list 0 (q :: S.encode) *
      Assn.block (q :: S.encode).length (2 ^ w - (q :: S.encode).length))
  post := fun (q, S) _ v =>
    ⨆ out : List ℕ, ⌜v = out.length ∧ out.length ≤ T q S ∧ IsSocietyAnswer q S out⌝ *
      Assn.list 0 out

private theorem society_encode_cons2' (S : Society) :
    ∃ tail, S.encode = S.graph.n :: S.graph.m :: tail :=
  ⟨S.graph.edges.flatMap (fun e => [e.1, e.2]) ++ encList S.sites, rfl⟩

private theorem block_merge' {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h
  exact (Assn.block_add a n m).symm

/-- Merge `(0 ↦ q)`, `Assn.list 1 xs`, `(len ↦ outPtr)`, `(len + 1 ↦ outLen)`, and
`Assn.block (len + 2) (outPtr - (len + 2))` into `Assn.block 0 outPtr`. -/
private theorem small_direct_prefix_to_block {xs : List ℕ} {q len outPtr outLen : ℕ}
    (hlen : len = xs.length + 1) (hout : len + 2 ≤ outPtr) :
    (0 ↦ q) * Assn.list 1 xs *
      (len ↦ outPtr) * (len + 1 ↦ outLen) * Assn.block (len + 2) (outPtr - (len + 2)) ≤
      Assn.block 0 outPtr := by
  have h0 : (0 ↦ q) ≤ Assn.block 0 1 := by
    simpa using (Assn.list_le_block (a := 0) (l := [q]) rfl)
  have h1 : Assn.list 1 xs ≤ Assn.block 1 xs.length := Assn.list_le_block rfl
  have h2 : (len ↦ outPtr) ≤ Assn.block len 1 := by
    simpa using (Assn.list_le_block (a := len) (l := [outPtr]) rfl)
  have h3 : (len + 1 ↦ outLen) ≤ Assn.block (len + 1) 1 := by
    simpa using (Assn.list_le_block (a := len + 1) (l := [outLen]) rfl)
  calc (0 ↦ q) * Assn.list 1 xs *
        (len ↦ outPtr) * (len + 1 ↦ outLen) * Assn.block (len + 2) (outPtr - (len + 2))
      ≤ Assn.block 0 1 * Assn.block 1 xs.length *
        Assn.block len 1 * Assn.block (len + 1) 1 * Assn.block (len + 2) (outPtr - (len + 2)) := by
        apply Assn.mul_le_mul_of_le _ le_rfl
        apply Assn.mul_le_mul_of_le _ h3
        apply Assn.mul_le_mul_of_le _ h2
        exact Assn.mul_le_mul_of_le h0 h1
    _ = Assn.block 0 (1 + xs.length) *
        Assn.block len 1 * Assn.block (len + 1) 1 * Assn.block (len + 2) (outPtr - (len + 2)) := by
        rw [block_merge' (by wr_omega)]
    _ = Assn.block 0 (1 + xs.length + 1) *
        Assn.block (len + 1) 1 * Assn.block (len + 2) (outPtr - (len + 2)) := by
        rw [block_merge' (by wr_omega)]
    _ = Assn.block 0 (1 + xs.length + 1 + 1) *
        Assn.block (len + 2) (outPtr - (len + 2)) := by
        rw [block_merge' (by wr_omega)]
    _ = Assn.block 0 outPtr := by
        rw [block_merge' (by wr_omega)]; congr 1; wr_omega

/-- Verification of `societySmall`: zeroes `smallSocietySpace d_sm q S.size` cells from `len`,
runs `SmallSociety`, and copies its answer to address `0`. -/
theorem societySmall_meets {w d_sm : ℕ} {T_sm : ℕ → ℕ → ℕ} {p : Program}
    {f smallP fillP copyUpP : ℕ}
    (hp : p.procs[f]? = some (societySmall d_sm smallP fillP copyUpP))
    (hsmall : Meets w p smallP (smallSocietySpec w d_sm T_sm))
    (hfill : Meets w p fillP ((fillBlockSpec w).withCost fun x _ => 14 * x.1 + 10))
    (hcopy : Meets w p copyUpP ((copyUpBlockSpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f (societySmallSpec w
      (fun q S => (q :: S.encode).length + smallSocietySpace d_sm q S.size + 2 < 2 ^ w)
      (fun q S => societySmallTime d_sm T_sm q S.size)) := by
  sep_enter ⟨q, S⟩ with hq hvalid hfit
  have hlen_def : (q :: S.encode).length = S.encode.length + 1 := rfl
  have hsp_def : smallSocietySpace d_sm q S.size = (q + S.size + 2) ^ (d_sm + 1) := rfl
  have hbase_ge : 2 ≤ q + S.size + 2 := by wr_omega
  have hbase_le_sp : q + S.size + 2 ≤ smallSocietySpace d_sm q S.size := by
    rw [hsp_def]
    calc q + S.size + 2 = (q + S.size + 2) ^ 1 := (pow_one _).symm
      _ ≤ (q + S.size + 2) ^ (d_sm + 1) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hd_lt_sp : d_sm + 1 < smallSocietySpace d_sm q S.size := by
    rw [hsp_def]
    calc d_sm + 1 < 2 ^ (d_sm + 1) := Nat.lt_two_pow_self
      _ ≤ (q + S.size + 2) ^ (d_sm + 1) := Nat.pow_le_pow_left hbase_ge (d_sm + 1)
  have h1w : 1 < 2 ^ w := by wr_omega
  have h2w : 2 < 2 ^ w := by wr_omega
  have hd_lt_w : d_sm + 1 < 2 ^ w := by wr_omega
  have hsz_eq : S.graph.n + S.graph.m = S.size := rfl
  have hsz_fit : S.graph.n + S.graph.m < 2 ^ w := by wr_omega
  have hqsz_fit : q + (S.graph.n + S.graph.m) < 2 ^ w := by wr_omega
  have hbase_fit : q + (S.graph.n + S.graph.m) + 2 < 2 ^ w := by wr_omega
  -- Read `q := mem[0]`, `n := mem[1]`, `m := mem[2]`
  obtain ⟨tail, htail⟩ := society_encode_cons2' S
  sep_apply (Assn.list_cons 0 q S.encode)
  sep_apply (congrArg (Assn.list 1) htail)
  sep_apply (Assn.list_cons 1 S.graph.n (S.graph.m :: tail))
  sep_apply (Assn.list_cons 2 S.graph.m tail)
  sep_step -- q := mem[0]
  sep_step -- n := mem[1]
  sep_step -- m := mem[2]
  -- Reassemble `Assn.list 1 S.encode`
  sep_apply (Assn.list_cons 2 S.graph.m tail).symm
  sep_apply (Assn.list_cons 1 S.graph.n (S.graph.m :: tail)).symm
  sep_apply (congrArg (Assn.list 1) htail.symm)
  subst hn hm
  sep_step -- sz := n + m
  sep_step -- sLen := len - 1
  subst hsLen
  sep_step -- base := q + sz + 2
  sep_step -- sp := 1
  subst hbase
  have hsLen_eq : (q :: S.encode).length - 1 = S.encode.length := by simp
  -- Compute `sp = (q + S.size + 2) ^ (d_sm + 1)` via the `for` loop
  dsimp only [societySmallTime]
  sep_for fun i =>
      ⟨[S.encode.length + 1, q, S.graph.n, S.graph.m, S.size, S.encode.length,
        q + S.size + 2, (q + S.size + 2) ^ i, i, 0, 0, 0, 0, 0],
       i ≤ d_sm + 1,
       8 * (d_sm + 1 - i) + (T_sm q S.size + 35 * smallSocietySpace d_sm q S.size + 120),
       [0 ↦ q, Assn.list 1 S.encode,
        Assn.block (S.encode.length + 1) (2 ^ w - (S.encode.length + 1))]⟩
  · have hle : (q + S.size + 2) ^ (i + 1) ≤ smallSocietySpace d_sm q S.size := by
      rw [hsp_def]
      exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
    have hmul : (q + S.size + 2) ^ i * (q + S.size + 2) = (q + S.size + 2) ^ (i + 1) :=
      (Nat.pow_succ _ i).symm
    have hfit_mul : (q + S.size + 2) ^ i * (q + S.size + 2) < 2 ^ w := by
      rw [hmul]; wr_omega
    sep_run
  · -- After the loop, `sp = smallSocietySpace d_sm q S.size`
    have hblk_split : 2 ^ w - (S.encode.length + 1) =
        smallSocietySpace d_sm q S.size +
          (2 ^ w - (S.encode.length + 1) - smallSocietySpace d_sm q S.size) := by wr_omega
    rw [hblk_split, Assn.block_add]
    -- Zero `[len, len + sp)` via `fillP`
    sep_step from (smallSocietySpace d_sm q S.size, 0)
    -- `Assn.list len (List.replicate sp 0)` is `Assn.free len (sp + 0)`
    have hfree_eq : Assn.list (S.encode.length + 1) (List.replicate (smallSocietySpace d_sm q S.size) 0) =
        Assn.free (S.encode.length + 1) (smallSocietySpace d_sm q S.size + 0) := by
      simp [Assn.free]
    sep_apply hfree_eq
    -- Call `smallP(q, 1, sLen, len)` with `r := 0`
    sep_step from (q, S, 0) with hlo_sm hhi_sm hv_sm hans_sm
    sep_step -- outPtr := mem[len]
    sep_step -- outLen := mem[len + 1]
    have hmerge := small_direct_prefix_to_block (xs := S.encode) (q := q)
      (len := S.encode.length + 1) (outPtr := outPtr) (outLen := out.length) rfl hlo_sm
    sep_apply hmerge
    have hout_eq : outPtr = 0 + outPtr := (Nat.zero_add outPtr).symm
    rw [hout_eq]
    sep_step from (out, outPtr)
    sep_run
    exact (Assn.noDebt_credits (by wr_omega)).mul
      ((Assn.noDebt_block _ _).mul ((Assn.noDebt_block _ _).mul (Assn.noDebt_free _ _)))

end MinorDecomp

module

public import MinorDecomp.Wall.Claim13ASubwallAlgo
public import WordRAM.Std.Array
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Preparing a reusable cycle membership array

The contact scans in GSW Lemma 7.1 (arXiv:2504.02532v1) use one
vertex mark array for each cycle in turn. This file clears the reusable array
with the standard fill procedure and marks the cycle with the existing
`markSlice` procedure. The array can then be shared by all path scans for that
cycle, so the cycle is not marked separately for each transaction path.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Clear the reusable vertex marks and mark the vertices of one cycle. -/
wram_def flatMarkRing (fillP markP : ℕ) (mx, n, cp, clen) {
  unused := fillP(mx, n, 0)
  unused := markP(cp, 0, clen, mx)
  return 0
}

/-- Marking a cycle preserves its vertex list and replaces the reusable mark array.
Every cycle vertex must index that array. -/
def flatMarkRingSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (old, ring) args => ⨆ (mx : ℕ) (cp : ℕ),
    ⌜args = [mx, old.length, cp, ring.length] ∧
      (∀ v ∈ ring, v < old.length) ∧ mx + old.length < 2 ^ w ∧
      cp + ring.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list mx old * Assn.list cp ring
  post := fun (old, ring) args v => ⨆ (mx : ℕ) (cp : ℕ),
    ⌜args = [mx, old.length, cp, ring.length] ∧ v = 0⌝ *
    Assn.list mx (markSlicePrefix ring (List.replicate old.length 0) 0 ring.length) *
    Assn.list cp ring

/-- Preparing the cycle marks costs at most `14 * old.length + 50 * ring.length + 80` steps. -/
theorem flatMarkRing_meets {w : ℕ} {p : Program} {f fillP markP : ℕ}
    (hp : p.procs[f]? = some (flatMarkRing fillP markP))
    (hfill : Meets w p fillP ((WordRAM.Std.fillSpec w).withCost fun x _ =>
      14 * x.1.length + 10))
    (hmark : Meets w p markP ((markSliceSpec w).withCost fun x _ => 50 * x.2.2.2 + 30)) :
    Meets w p f ((flatMarkRingSpec w).withCost fun x _ =>
      14 * x.1.length + 50 * x.2.length + 80) := by
  sep_enter ⟨old, ring⟩ with hring hmx hcp hw
  have hlen : (List.replicate old.length 0).length = old.length := List.length_replicate
  have hidx : ∀ t < ring.length, ring.getD (0 + t) 0 <
      (List.replicate old.length 0).length := by
    intro t ht
    rw [Nat.zero_add, List.getD_eq_getElem ring 0 ht, hlen]
    exact hring _ (List.getElem_mem ht)
  sep_step from (old, 0)
  sep_step from (ring, List.replicate old.length 0, 0, ring.length)
  sep_run

/-- The cycle mark array is Boolean. -/
theorem flatMarkRing_bool (n : ℕ) (ring : List ℕ) :
    ∀ m ∈ markSlicePrefix ring (List.replicate n 0) 0 ring.length, m ≤ 1 := by
  intro m hm
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
  have hlen := length_markSlicePrefix ring (List.replicate n 0) 0 ring.length
  have hjn : j < n := by simpa only [hlen, List.length_replicate] using hj
  have hb := markSlicePrefix_getD_lt ring (List.replicate n 0) 0 ring.length j 2
    (by intro y hy; simp) (by wr_omega) (by simp; exact hjn)
  rw [List.getD_eq_getElem _ _ hj] at hb
  wr_omega

/-- A vertex is marked exactly when it belongs to the supplied cycle list. -/
theorem flatMarkRing_getD (n : ℕ) (ring : List ℕ) (x : ℕ) (hx : x < n) :
    (markSlicePrefix ring (List.replicate n 0) 0 ring.length).getD x 0 =
      if x ∈ ring then 1 else 0 := by
  have hlen := length_markSlicePrefix ring (List.replicate n 0) 0 ring.length
  have hx' : x < (markSlicePrefix ring (List.replicate n 0) 0 ring.length).length := by
    rw [hlen, List.length_replicate]; exact hx
  have hbool := flatMarkRing_bool n ring _ (List.getElem_mem hx')
  rw [← List.getD_eq_getElem _ 0 hx'] at hbool
  have hn := markSlicePrefix_getD_ne_zero_iff ring (List.replicate n 0) 0 ring.length x
    (by simp; exact hx)
  have hmem : (∃ t < ring.length, ring.getD (0 + t) 0 = x) ↔ x ∈ ring := by
    constructor
    · rintro ⟨t, ht, heq⟩
      rw [Nat.zero_add, List.getD_eq_getElem ring 0 ht] at heq
      exact heq ▸ List.getElem_mem ht
    · intro h
      obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp h
      exact ⟨t, ht, by rw [Nat.zero_add, List.getD_eq_getElem ring 0 ht]; exact heq⟩
  have hzero : (List.replicate n 0).getD x 0 = 0 := by simp
  simp only [hzero, ne_self_iff_false, false_or, hmem] at hn
  by_cases hxr : x ∈ ring
  · have hnonzero := hn.mpr hxr
    simp only [hxr, ↓reduceIte]
    wr_omega
  · have hz : (markSlicePrefix ring (List.replicate n 0) 0 ring.length).getD x 0 = 0 := by
      by_contra hnzero
      exact hxr (hn.mp hnzero)
    simpa only [hxr, ↓reduceIte] using hz

/-- One module prepares cycle marks using the existing fill and slice-marking procedures. -/
def flatRingMarksMod : Module String :=
  ⟨[("flat_mark_ring", fun idx => flatMarkRing (idx "flat_ring_fill") (idx "flat_ring_mark")),
    ("flat_ring_fill", fun _ => WordRAM.Std.fill),
    ("flat_ring_mark", fun _ => markSlice)]⟩

/-- The cycle-marking module meets its specification in every placing program. -/
theorem flatRingMarksMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flatRingMarksMod.Placed p idx) :
    Meets w p (idx "flat_mark_ring") ((flatMarkRingSpec w).withCost fun x _ =>
      14 * x.1.length + 50 * x.2.length + 80) := by
  apply flatMarkRing_meets
  · exact hp.get (n := "flat_mark_ring")
      (b := fun idx => flatMarkRing (idx "flat_ring_fill") (idx "flat_ring_mark"))
      (by first | mem_step | simp [flatRingMarksMod])
  · exact WordRAM.Std.fill_meets (hp.get (n := "flat_ring_fill")
      (b := fun _ => WordRAM.Std.fill) (by first | mem_step | simp [flatRingMarksMod]))
  · exact markSlice_meets (hp.get (n := "flat_ring_mark")
      (b := fun _ => markSlice) (by first | mem_step | simp [flatRingMarksMod]))

/-- The cycle-marking module has no random instructions or repeated names. -/
theorem flatRingMarksMod_deterministic : flatRingMarksMod.NoRand ∧ flatRingMarksMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [flatRingMarksMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;>
      simp [flatMarkRing, WordRAM.Std.fill, markSlice, forRange, forUp, Stmt.NoRand]
  · decide

end

end MinorDecomp.Wall

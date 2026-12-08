module

public import MinorDecomp.Society.DiskRotMath
import MinorDecomp.Maps.KeepSurface
import MinorDecomp.Wram.FastArithHook

/-!
# Surface-preserving local insertions on `PosRot`: parallel edges and loops

This file proves the two surface-preserving local insertion operations on positive rotation
systems `PosRot` (`MinorDecomp/Society/DiskRotMath.lean`), used to construct the digon and
monogon cell faces in Lemmas 8.1 and 8.3:
* `PosRot.addParallel`: splices a parallel copy `(2 * m, 2 * m + 1)` of a non-loop dart `d`
  (after `d` at `origin d`, before `twin d` at `target d`). Proved isomorphic (`Map.Iso`) to
  `Map.addEdge` (`MinorDecomp/Maps/KeepSurface.lean`), preserving `eulerChar`, splitting off a
  dedicated digon face of length `2`, and preserving every old face's length and corner labels.
* `PosRot.addLoopAfter`: splices a loop `[2 * m, 2 * m + 1]` immediately after dart `d` at
  `origin d`. Proved isomorphic (`Map.Iso`) to `Map.addLoop`, preserving `eulerChar`, cutting off
  a dedicated monogon face of length `1`, and leaving every face not containing `(twin d, false)`
  completely untouched.
-/

namespace MinorDecomp

open Planarity

namespace PosRot

@[expose] public section

/-- Add a parallel copy of edge `d / 2` (with dart `2 * P.m` after `d` at `origin d`, and dart
`2 * P.m + 1` before `twin d` at `target d`). -/
def addParallel (P : PosRot) (d : ℕ) : PosRot :=
  let u := P.origin d
  let v := P.target d
  let p0 := 2 * P.m
  let p1 := 2 * P.m + 1
  { n := P.n
    m := P.m + 1
    ends := P.ends ++ [(u, v)]
    rot := P.rot.zipIdx.map fun (l, w) =>
      if w = u then spliceAfter l d [p0]
      else if w = v then spliceBefore l (twin d) [p1]
      else l }

/-- Add a loop `[2 * P.m, 2 * P.m + 1]` at `origin d` immediately after dart `d`. -/
def addLoopAfter (P : PosRot) (d : ℕ) : PosRot :=
  let u := P.origin d
  let p0 := 2 * P.m
  let p1 := 2 * P.m + 1
  { n := P.n
    m := P.m + 1
    ends := P.ends ++ [(u, u)]
    rot := P.rot.zipIdx.map fun (l, w) =>
      if w = u then spliceAfter l d [p0, p1] else l }

end

end PosRot

/-! ## Section 1: Cyclic-order lemmas for `spliceAfter` and `spliceBefore` -/

private theorem nextInList_spliceAfter_singleton {l : List ℕ} (hl : l.Nodup) {d p : ℕ}
    (hd : d ∈ l) (hp : p ∉ l) :
    let l' := spliceAfter l d [p]
    l'.Nodup ∧
    nextInList l' d = p ∧
    nextInList l' p = nextInList l d ∧
    (∀ x ∈ l, x ≠ d → nextInList l' x = nextInList l x) := by
  intro l'
  obtain ⟨pre, suf, rfl, hnot⟩ := split_of_mem_nodup hl hd
  have hl' : l' = pre ++ d :: p :: suf := spliceAfter_eq_split [p] pre suf hnot
  have hperm : l'.Perm (p :: (pre ++ d :: suf)) := spliceAfter_perm hd hl [p]
  have hnd' : l'.Nodup := hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hp, hl⟩)
  have hlen : (pre ++ d :: suf).length = pre.length + 1 + suf.length := by simp; wr_omega
  have hlen' : l'.length = pre.length + 2 + suf.length := by rw [hl']; simp; wr_omega
  have hget_pre' : ∀ i (hi : i < pre.length), l'[i]'(by wr_omega) = pre[i]'hi := fun i hi => by
    simp [hl', List.getElem_append_left hi]
  have hget_d' : l'[pre.length]'(by wr_omega) = d := by
    simp [hl', List.getElem_append_right (le_refl _)]
  have hget_p' : l'[pre.length + 1]'(by wr_omega) = p := by
    simp [hl', List.getElem_append_right (show pre.length ≤ pre.length + 1 by wr_omega)]
  have hget_suf' : ∀ j (hj : j < suf.length), l'[pre.length + 2 + j]'(by wr_omega) = suf[j]'hj := fun j hj => by
    have h1 : l'[pre.length + 2 + j]'(by wr_omega) = (pre ++ d :: p :: suf)[pre.length + 2 + j]'(by
      simp; wr_omega) := by simp [hl']
    rw [h1, List.getElem_append_right (show pre.length ≤ pre.length + 2 + j by wr_omega)]
    have h2 : pre.length + 2 + j - pre.length = j + 2 := by wr_omega
    simp [h2]
  have hget_d : (pre ++ d :: suf)[pre.length]'(by wr_omega) = d := by
    simp [List.getElem_append_right (le_refl _)]
  have hget_suf : ∀ j (hj : j < suf.length), (pre ++ d :: suf)[pre.length + 1 + j]'(by wr_omega) = suf[j]'hj := fun j hj => by
    rw [List.getElem_append_right (show pre.length ≤ pre.length + 1 + j by wr_omega)]
    have h2 : pre.length + 1 + j - pre.length = j + 1 := by wr_omega
    simp [h2]
  refine ⟨hnd', ?_, ?_, ?_⟩
  · conv_lhs => rw [← hget_d']
    rw [nextInList_getElem hnd' (by wr_omega)]
    have hmod : (pre.length + 1) % l'.length = pre.length + 1 := Nat.mod_eq_of_lt (by wr_omega)
    simp [hmod, hget_p']
  · conv_lhs => rw [← hget_p']
    rw [nextInList_getElem hnd' (by wr_omega)]
    conv_rhs => arg 2; rw [← hget_d]
    rw [nextInList_getElem hl (by wr_omega)]
    by_cases hsuf : 0 < suf.length
    · have hm1 : (pre.length + 1 + 1) % l'.length = pre.length + 2 := Nat.mod_eq_of_lt (by wr_omega)
      have hm2 : (pre.length + 1) % (pre ++ d :: suf).length = pre.length + 1 := Nat.mod_eq_of_lt (by wr_omega)
      simp only [hm1, hm2]
      have h1 := hget_suf' 0 hsuf
      have h2 := hget_suf 0 hsuf
      simp only [Nat.add_zero] at h1 h2
      exact h1.trans h2.symm
    · have hs0 : suf.length = 0 := by wr_omega
      have hm1 : (pre.length + 1 + 1) % l'.length = 0 := by
        rw [show pre.length + 1 + 1 = l'.length by wr_omega, Nat.mod_self]
      have hm2 : (pre.length + 1) % (pre ++ d :: suf).length = 0 := by
        rw [show pre.length + 1 = (pre ++ d :: suf).length by wr_omega, Nat.mod_self]
      simp only [hm1, hm2]
      by_cases hpre : 0 < pre.length
      · rw [hget_pre' 0 hpre, List.getElem_append_left hpre]
      · have hpre_nil : pre = [] := List.eq_nil_of_length_eq_zero (by wr_omega)
        subst hpre_nil; simp [hl']
  · intro x hx hxd
    obtain ⟨k, hk, _, rfl⟩ := idxOf?_eq_some_of_mem hx
    have hkne : k ≠ pre.length := fun h => hxd (by subst h; exact hget_d)
    by_cases hlt : k < pre.length
    · have hx_l' : l'[k]'(by wr_omega) = (pre ++ d :: suf)[k]'hk :=
        (hget_pre' k hlt).trans (List.getElem_append_left hlt).symm
      rw [← hx_l', nextInList_getElem hnd' (by wr_omega), hx_l', nextInList_getElem hl hk]
      have hm1 : (k + 1) % l'.length = k + 1 := Nat.mod_eq_of_lt (by wr_omega)
      have hm2 : (k + 1) % (pre ++ d :: suf).length = k + 1 := Nat.mod_eq_of_lt (by wr_omega)
      simp only [hm1, hm2]
      by_cases hlt1 : k + 1 < pre.length
      · rw [hget_pre' (k + 1) hlt1, List.getElem_append_left hlt1]
      · have heq : k + 1 = pre.length := by wr_omega
        simp only [heq, hget_d', hget_d]
    · wr_set j := k - (pre.length + 1)
      have hj : j < suf.length := by wr_omega
      have hk_eq : k = pre.length + 1 + j := by wr_omega
      have hx_l : (pre ++ d :: suf)[k]'hk = suf[j]'hj := by simpa [hk_eq] using hget_suf j hj
      have hx_l' : l'[pre.length + 2 + j]'(by wr_omega) = (pre ++ d :: suf)[k]'hk :=
        (hget_suf' j hj).trans hx_l.symm
      rw [← hx_l', nextInList_getElem hnd' (by wr_omega), hx_l', nextInList_getElem hl hk]
      by_cases hj1 : j + 1 < suf.length
      · have hm1 : (pre.length + 2 + j + 1) % l'.length = pre.length + 2 + (j + 1) := by
          rw [show pre.length + 2 + j + 1 = pre.length + 2 + (j + 1) by wr_omega]
          exact Nat.mod_eq_of_lt (by wr_omega)
        have hm2 : (k + 1) % (pre ++ d :: suf).length = pre.length + 1 + (j + 1) := by
          rw [show k + 1 = pre.length + 1 + (j + 1) by wr_omega]
          exact Nat.mod_eq_of_lt (by wr_omega)
        simp only [hm1, hm2, hget_suf' (j + 1) hj1, hget_suf (j + 1) hj1]
      · have hj_end : j + 1 = suf.length := by wr_omega
        have hm1 : (pre.length + 2 + j + 1) % l'.length = 0 := by
          rw [show pre.length + 2 + j + 1 = l'.length by wr_omega, Nat.mod_self]
        have hm2 : (k + 1) % (pre ++ d :: suf).length = 0 := by
          rw [show k + 1 = (pre ++ d :: suf).length by wr_omega, Nat.mod_self]
        simp only [hm1, hm2]
        by_cases hpre : 0 < pre.length
        · rw [hget_pre' 0 hpre, List.getElem_append_left hpre]
        · have hpre_nil : pre = [] := List.eq_nil_of_length_eq_zero (by wr_omega)
          subst hpre_nil; simp [hl']

private theorem nextInList_spliceBefore_singleton {l : List ℕ} (hl : l.Nodup) {d p : ℕ}
    (hd : d ∈ l) (hp : p ∉ l) :
    let l' := spliceBefore l d [p]
    l'.Nodup ∧
    nextInList l' p = d ∧
    nextInList l' (prevInList l d) = p ∧
    (∀ x ∈ l, x ≠ prevInList l d → nextInList l' x = nextInList l x) := by
  intro l'
  obtain ⟨pre, suf, rfl, hnot⟩ := split_of_mem_nodup hl hd
  have hl' : l' = pre ++ p :: d :: suf := by
    simpa [List.append_assoc] using spliceBefore_eq_split [p] pre suf hnot
  have hperm : l'.Perm (p :: (pre ++ d :: suf)) := spliceBefore_perm hd hl [p]
  have hnd' : l'.Nodup := hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hp, hl⟩)
  have hlen : (pre ++ d :: suf).length = pre.length + 1 + suf.length := by simp; wr_omega
  have hlen' : l'.length = pre.length + 2 + suf.length := by rw [hl']; simp; wr_omega
  have hget_pre' : ∀ i (hi : i < pre.length), l'[i]'(by wr_omega) = pre[i]'hi := fun i hi => by
    simp [hl', List.getElem_append_left hi]
  have hget_p' : l'[pre.length]'(by wr_omega) = p := by
    simp [hl', List.getElem_append_right (le_refl _)]
  have hget_d' : l'[pre.length + 1]'(by wr_omega) = d := by
    simp [hl', List.getElem_append_right (show pre.length ≤ pre.length + 1 by wr_omega)]
  have hget_suf' : ∀ j (hj : j < suf.length), l'[pre.length + 2 + j]'(by wr_omega) = suf[j]'hj := fun j hj => by
    have h1 : l'[pre.length + 2 + j]'(by wr_omega) = (pre ++ p :: d :: suf)[pre.length + 2 + j]'(by
      simp; wr_omega) := by simp [hl']
    rw [h1, List.getElem_append_right (show pre.length ≤ pre.length + 2 + j by wr_omega)]
    have h2 : pre.length + 2 + j - pre.length = j + 2 := by wr_omega
    simp [h2]
  have hget_d : (pre ++ d :: suf)[pre.length]'(by wr_omega) = d := by
    simp [List.getElem_append_right (le_refl _)]
  have hget_suf : ∀ j (hj : j < suf.length), (pre ++ d :: suf)[pre.length + 1 + j]'(by wr_omega) = suf[j]'hj := fun j hj => by
    rw [List.getElem_append_right (show pre.length ≤ pre.length + 1 + j by wr_omega)]
    have h2 : pre.length + 1 + j - pre.length = j + 1 := by wr_omega
    simp [h2]
  have hprev_d : prevInList (pre ++ d :: suf) d =
      (pre ++ d :: suf)[(pre.length + (pre ++ d :: suf).length - 1) % (pre ++ d :: suf).length]'(Nat.mod_lt _ (by wr_omega)) := by
    conv_lhs => arg 2; rw [← hget_d]
    exact prevInList_getElem hl (by wr_omega)
  refine ⟨hnd', ?_, ?_, ?_⟩
  · conv_lhs => rw [← hget_p']
    rw [nextInList_getElem hnd' (by wr_omega)]
    have hm : (pre.length + 1) % l'.length = pre.length + 1 := Nat.mod_eq_of_lt (by wr_omega)
    simp [hm, hget_d']
  · rw [hprev_d]
    by_cases hpre : 0 < pre.length
    · have hidx : (pre.length + (pre ++ d :: suf).length - 1) % (pre ++ d :: suf).length = pre.length - 1 := by
        rw [show pre.length + (pre ++ d :: suf).length - 1 = (pre.length - 1) + (pre ++ d :: suf).length by wr_omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
      simp only [hidx]
      have heq : (pre ++ d :: suf)[pre.length - 1]'(by wr_omega) = l'[pre.length - 1]'(by wr_omega) := by
        rw [List.getElem_append_left (by wr_omega), hget_pre' (pre.length - 1) (by wr_omega)]
      rw [heq, nextInList_getElem hnd' (by wr_omega)]
      have hm : (pre.length - 1 + 1) % l'.length = pre.length := by
        rw [show pre.length - 1 + 1 = pre.length by wr_omega, Nat.mod_eq_of_lt (by wr_omega)]
      simp [hm, hget_p']
    · have hpre_nil : pre = [] := List.eq_nil_of_length_eq_zero (by wr_omega)
      subst hpre_nil
      have hidx : (0 + ([] ++ d :: suf).length - 1) % ([] ++ d :: suf).length = suf.length := by
        simp [Nat.mod_eq_of_lt (show suf.length < suf.length + 1 by wr_omega)]
      simp only [List.nil_append, List.length_nil] at hidx ⊢
      simp only [hidx]
      by_cases hsuf : 0 < suf.length
      · have heq : (d :: suf)[suf.length]'(by simp) = l'[suf.length + 1]'(by wr_omega) := by
          simp [hl']
        rw [heq, nextInList_getElem hnd' (by wr_omega)]
        have hm1 : (suf.length + 1 + 1) % l'.length = 0 := by
          rw [show suf.length + 1 + 1 = l'.length by wr_omega, Nat.mod_self]
        simp only [hm1]
        simpa using hget_p'
      · have hs_nil : suf = [] := List.eq_nil_of_length_eq_zero (by wr_omega)
        subst hs_nil
        have hd_eq : (d :: ([] : List ℕ))[([] : List ℕ).length]'(by simp) = l'[1]'(by wr_omega) := by
          simpa using hget_d'.symm
        rw [hd_eq, nextInList_getElem hnd' (by wr_omega)]
        have hm1 : (1 + 1) % l'.length = 0 := by rw [show 1 + 1 = l'.length by wr_omega, Nat.mod_self]
        simp only [hm1]
        simpa using hget_p'
  · intro x hx hxne
    obtain ⟨k, hk, _, rfl⟩ := idxOf?_eq_some_of_mem hx
    have hkne_prev : k ≠ (pre.length + (pre ++ d :: suf).length - 1) % (pre ++ d :: suf).length := by
      intro h; apply hxne; rw [hprev_d]; congr 1
    by_cases hlt : k < pre.length
    · have hk1_lt : k + 1 < pre.length := by
        by_contra hge
        have hkeq : k = pre.length - 1 := by wr_omega
        apply hkne_prev
        rw [show pre.length + (pre ++ d :: suf).length - 1 = (pre.length - 1) + (pre ++ d :: suf).length by wr_omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega), hkeq]
      have hx_l' : l'[k]'(by wr_omega) = (pre ++ d :: suf)[k]'hk :=
        (hget_pre' k hlt).trans (List.getElem_append_left hlt).symm
      rw [← hx_l', nextInList_getElem hnd' (by wr_omega), hx_l', nextInList_getElem hl hk]
      have hm1 : (k + 1) % l'.length = k + 1 := Nat.mod_eq_of_lt (by wr_omega)
      have hm2 : (k + 1) % (pre ++ d :: suf).length = k + 1 := Nat.mod_eq_of_lt (by wr_omega)
      simp only [hm1, hm2, hget_pre' (k + 1) hk1_lt, List.getElem_append_left hk1_lt]
    · by_cases hkd : k = pre.length
      · subst hkd
        have hx_l' : l'[pre.length + 1]'(by wr_omega) = (pre ++ d :: suf)[pre.length]'hk :=
          hget_d'.trans hget_d.symm
        rw [← hx_l', nextInList_getElem hnd' (by wr_omega), hx_l', nextInList_getElem hl hk]
        by_cases hsuf : 0 < suf.length
        · have hm1 : (pre.length + 1 + 1) % l'.length = pre.length + 2 := Nat.mod_eq_of_lt (by wr_omega)
          have hm2 : (pre.length + 1) % (pre ++ d :: suf).length = pre.length + 1 := Nat.mod_eq_of_lt (by wr_omega)
          simp only [hm1, hm2]
          have h1 := hget_suf' 0 hsuf
          have h2 := hget_suf 0 hsuf
          simp only [Nat.add_zero] at h1 h2
          exact h1.trans h2.symm
        · have hs0 : suf.length = 0 := by wr_omega
          have hpre_pos : 0 < pre.length := by
            by_contra h0
            have hp0 : pre.length = 0 := by wr_omega
            apply hkne_prev
            simp [hlen, hp0, hs0]
          have hm1 : (pre.length + 1 + 1) % l'.length = 0 := by
            rw [show pre.length + 1 + 1 = l'.length by wr_omega, Nat.mod_self]
          have hm2 : (pre.length + 1) % (pre ++ d :: suf).length = 0 := by
            rw [show pre.length + 1 = (pre ++ d :: suf).length by wr_omega, Nat.mod_self]
          simp only [hm1, hm2, hget_pre' 0 hpre_pos, List.getElem_append_left hpre_pos]
      · wr_set j := k - (pre.length + 1)
        have hj : j < suf.length := by wr_omega
        have hk_eq : k = pre.length + 1 + j := by wr_omega
        have hx_l : (pre ++ d :: suf)[k]'hk = suf[j]'hj := by simpa [hk_eq] using hget_suf j hj
        have hx_l' : l'[pre.length + 2 + j]'(by wr_omega) = (pre ++ d :: suf)[k]'hk :=
          (hget_suf' j hj).trans hx_l.symm
        rw [← hx_l', nextInList_getElem hnd' (by wr_omega), hx_l', nextInList_getElem hl hk]
        by_cases hj1 : j + 1 < suf.length
        · have hm1 : (pre.length + 2 + j + 1) % l'.length = pre.length + 2 + (j + 1) := by
            rw [show pre.length + 2 + j + 1 = pre.length + 2 + (j + 1) by wr_omega]
            exact Nat.mod_eq_of_lt (by wr_omega)
          have hm2 : (k + 1) % (pre ++ d :: suf).length = pre.length + 1 + (j + 1) := by
            rw [show k + 1 = pre.length + 1 + (j + 1) by wr_omega]
            exact Nat.mod_eq_of_lt (by wr_omega)
          simp only [hm1, hm2, hget_suf' (j + 1) hj1, hget_suf (j + 1) hj1]
        · have hj_end : j + 1 = suf.length := by wr_omega
          have hpre_pos : 0 < pre.length := by
            by_contra h0
            have hp0 : pre.length = 0 := by wr_omega
            apply hkne_prev
            rw [hp0, hlen, hp0]; simp only [Nat.zero_add]
            rw [Nat.mod_eq_of_lt (by wr_omega)]; wr_omega
          have hm1 : (pre.length + 2 + j + 1) % l'.length = 0 := by
            rw [show pre.length + 2 + j + 1 = l'.length by wr_omega, Nat.mod_self]
          have hm2 : (k + 1) % (pre ++ d :: suf).length = 0 := by
            rw [show k + 1 = (pre ++ d :: suf).length by wr_omega, Nat.mod_self]
          simp only [hm1, hm2, hget_pre' 0 hpre_pos, List.getElem_append_left hpre_pos]

private theorem nextInList_spliceAfter_pair {l : List ℕ} (hl : l.Nodup) {d p0 p1 : ℕ}
    (hd : d ∈ l) (hp0 : p0 ∉ l) (hp1 : p1 ∉ l) (hne : p0 ≠ p1) :
    let l' := spliceAfter l d [p0, p1]
    l'.Nodup ∧
    nextInList l' d = p0 ∧
    nextInList l' p0 = p1 ∧
    nextInList l' p1 = nextInList l d ∧
    (∀ x ∈ l, x ≠ d → nextInList l' x = nextInList l x) := by
  intro l'
  have h1 := nextInList_spliceAfter_singleton hl hd hp0
  have hp0_mem : p0 ∈ spliceAfter l d [p0] :=
    (spliceAfter_perm hd hl [p0]).symm.subset List.mem_cons_self
  have hp1_not : p1 ∉ spliceAfter l d [p0] := fun h => by
    have := (spliceAfter_perm hd hl [p0]).mem_iff.mp h
    simp [hne.symm, hp1] at this
  have h2 := nextInList_spliceAfter_singleton h1.1 hp0_mem hp1_not
  have heq : spliceAfter (spliceAfter l d [p0]) p0 [p1] = l' := by
    obtain ⟨pre, suf, rfl, hnot⟩ := split_of_mem_nodup hl hd
    rw [spliceAfter_eq_split [p0] pre suf hnot]
    have hp0_not_pre : p0 ∉ pre ++ [d] := fun h => by
      simp at h; rcases h with h | rfl
      · exact hp0 (List.mem_append_left _ h)
      · exact hp0 (List.mem_append_right _ List.mem_cons_self)
    have hsplit : pre ++ d :: ([p0] ++ suf) = (pre ++ [d]) ++ p0 :: suf := by simp [List.append_assoc]
    dsimp only [l']
    rw [hsplit, spliceAfter_eq_split [p1] (pre ++ [d]) suf hp0_not_pre,
      spliceAfter_eq_split [p0, p1] pre suf hnot]
    simp [List.append_assoc]
  dsimp only at h2
  rw [heq] at h2
  refine ⟨h2.1, ?_, h2.2.1, ?_, ?_⟩
  · have hd_mem : d ∈ spliceAfter l d [p0] :=
      (spliceAfter_perm hd hl [p0]).symm.subset (List.mem_cons_of_mem p0 hd)
    have hdp0 : d ≠ p0 := fun h => hp0 (h ▸ hd)
    rw [h2.2.2.2 d hd_mem hdp0, h1.2.1]
  · rw [h2.2.2.1, h1.2.2.1]
  · intro x hx hxd
    have hx_mem : x ∈ spliceAfter l d [p0] :=
      (spliceAfter_perm hd hl [p0]).symm.subset (List.mem_cons_of_mem p0 hx)
    have hxp0 : x ≠ p0 := fun h => hp0 (h ▸ hx)
    rw [h2.2.2.2 x hx_mem hxp0, h1.2.2.2 x hx hxd]

/-! ## Section 2: `PosRot.addParallel` via `Map.addEdge` -/

namespace PosRot

private theorem addParallel_rot_getD {P : PosRot} (hP : P.IsValid) (d w : ℕ) (hw : w < P.n) :
    (P.addParallel d).rot.getD w [] =
      if w = P.origin d then spliceAfter (P.rot.getD (P.origin d) []) d [2 * P.m]
      else if w = P.target d then spliceBefore (P.rot.getD (P.target d) []) (twin d) [2 * P.m + 1]
      else P.rot.getD w [] := by
  have hw_len : w < (P.addParallel d).rot.length := by simp [addParallel, hP.rot_len, hw]
  have hw_rot : w < P.rot.length := by rw [hP.rot_len]; exact hw
  rw [list_getD_eq_getElem _ _ _ hw_len]
  simp only [addParallel, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  split_ifs with h1 h2
  · subst h1; rw [list_getD_eq_getElem _ _ _ hw_rot]
  · subst h2; rw [list_getD_eq_getElem _ _ _ hw_rot]
  · rw [list_getD_eq_getElem _ _ _ hw_rot]

private theorem addParallel_origin_old {P : PosRot} (hP : P.IsValid) (d z : ℕ) (hz : z < 2 * P.m) :
    (P.addParallel d).origin z = P.origin z := by
  have he : z / 2 < P.ends.length := by rw [hP.ends_len]; wr_omega
  have he' : z / 2 < (P.ends ++ [(P.origin d, P.target d)]).length := by simp; wr_omega
  change (if z % 2 = 0 then ((P.ends ++ [(P.origin d, P.target d)]).getD (z / 2) (0, 0)).1
    else ((P.ends ++ [(P.origin d, P.target d)]).getD (z / 2) (0, 0)).2) =
    if z % 2 = 0 then (P.ends.getD (z / 2) (0, 0)).1 else (P.ends.getD (z / 2) (0, 0)).2
  rw [list_getD_eq_getElem _ _ _ he', list_getD_eq_getElem _ _ _ he, List.getElem_append_left he]

private theorem addParallel_origin_p0 {P : PosRot} (hP : P.IsValid) (d : ℕ) :
    (P.addParallel d).origin (2 * P.m) = P.origin d := by
  have hlen : P.ends.length = P.m := hP.ends_len
  have hlt : P.m < (P.ends ++ [(P.origin d, P.target d)]).length := by simp [hlen]
  change (if (2 * P.m) % 2 = 0 then ((P.ends ++ [(P.origin d, P.target d)]).getD ((2 * P.m) / 2) (0, 0)).1
    else ((P.ends ++ [(P.origin d, P.target d)]).getD ((2 * P.m) / 2) (0, 0)).2) = P.origin d
  rw [show (2 * P.m) % 2 = 0 by wr_omega, show (2 * P.m) / 2 = P.m by wr_omega]
  simp only [↓reduceIte]
  rw [list_getD_eq_getElem _ _ _ hlt, List.getElem_append_right (le_of_eq hlen)]
  simp [hlen]

private theorem addParallel_origin_p1 {P : PosRot} (hP : P.IsValid) (d : ℕ) :
    (P.addParallel d).origin (2 * P.m + 1) = P.target d := by
  have hlen : P.ends.length = P.m := hP.ends_len
  have hlt : P.m < (P.ends ++ [(P.origin d, P.target d)]).length := by simp [hlen]
  change (if (2 * P.m + 1) % 2 = 0 then ((P.ends ++ [(P.origin d, P.target d)]).getD ((2 * P.m + 1) / 2) (0, 0)).1
    else ((P.ends ++ [(P.origin d, P.target d)]).getD ((2 * P.m + 1) / 2) (0, 0)).2) = P.target d
  rw [show (2 * P.m + 1) % 2 = 1 by wr_omega, show (2 * P.m + 1) / 2 = P.m by wr_omega]
  simp only [Nat.one_ne_zero, ↓reduceIte]
  rw [list_getD_eq_getElem _ _ _ hlt, List.getElem_append_right (le_of_eq hlen)]
  simp [hlen]

public section

theorem addParallel_isValid {P : PosRot} (hP : P.IsValid) {d : ℕ} (hd : d < 2 * P.m)
    (hne_uv : P.origin d ≠ P.target d) :
    (P.addParallel d).IsValid := by
  wr_set u := P.origin d
  wr_set v := P.target d
  wr_set p0 := 2 * P.m
  wr_set p1 := 2 * P.m + 1
  have hu : u < P.n := P.origin_lt hP hd
  have hv : v < P.n := P.target_lt hP hd
  have hd_mem : d ∈ P.rot.getD u [] := P.mem_rot_of_lt hP hd
  have htw_mem : twin d ∈ P.rot.getD v [] := P.mem_rot_of_lt hP (twin_lt hd)
  have hrot_get := fun w hw => P.addParallel_rot_getD hP d w hw
  have horig_old := fun x hx => P.addParallel_origin_old hP d x hx
  have horig_p0 := P.addParallel_origin_p0 hP d
  have horig_p1 := P.addParallel_origin_p1 hP d
  have hperm_flat : (P.addParallel d).rot.flatten.Perm (List.range (2 * (P.m + 1))) := by
    have hrange : List.range (2 * (P.m + 1)) = List.range (2 * P.m) ++ [p0, p1] := by
      rw [show 2 * (P.m + 1) = 2 * P.m + 1 + 1 by wr_omega, List.range_succ, List.range_succ,
        List.append_assoc]; rfl
    rw [hrange]
    have hperm_step : ∀ (ls : List (List ℕ)) (off : ℕ),
        (∀ i < ls.length, (ls.getD i []).Nodup) →
        (∀ i < ls.length, off + i = u → d ∈ ls.getD i []) →
        (∀ i < ls.length, off + i = v → twin d ∈ ls.getD i []) →
        ((ls.zipIdx off).map fun (l, w) =>
          if w = u then spliceAfter l d [p0]
          else if w = v then spliceBefore l (twin d) [p1]
          else l).flatten.Perm
          ((if off ≤ u ∧ u < off + ls.length then [p0] else []) ++
           (if off ≤ v ∧ v < off + ls.length then [p1] else []) ++ ls.flatten) := by
      intro ls
      induction ls with
      | nil => intro off _ _ _; simp
      | cons l t ih =>
        intro off hnd hd_in htw_in
        simp only [List.zipIdx_cons, List.map_cons, List.flatten_cons]
        have ih' := ih (off + 1)
          (fun i hi => by simpa using hnd (i + 1) (by simp; wr_omega))
          (fun i hi heq => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hd_in (i + 1) (by simp; wr_omega) (by wr_omega))
          (fun i hi heq => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using htw_in (i + 1) (by simp; wr_omega) (by wr_omega))
        have hnd0 : l.Nodup := by simpa using hnd 0 (by simp)
        by_cases h1 : off = u
        · subst h1
          have hd0 : d ∈ l := by simpa using hd_in 0 (by simp) (by wr_omega)
          have hsp := spliceAfter_perm hd0 hnd0 [p0]
          simp only [↓reduceIte]
          have hcomb := hsp.append ih'
          split_ifs at hcomb ⊢ <;> simp only [List.length_cons] at * <;> try wr_omega
          · simp only [List.nil_append] at hcomb ⊢
            refine hcomb.trans ?_
            simp only [List.append_assoc]
            apply List.Perm.append_left [p0]
            rw [← List.append_assoc, ← List.append_assoc]
            exact List.Perm.append_right t.flatten List.perm_append_comm
          · simp only [List.nil_append, List.append_nil] at hcomb ⊢
            simpa only [List.append_assoc] using hcomb
        · by_cases h2 : off = v
          · subst h2
            have htw0 : twin d ∈ l := by simpa using htw_in 0 (by simp) (by wr_omega)
            have hsp := spliceBefore_perm htw0 hnd0 [p1]
            simp only [h1, ↓reduceIte]
            have hcomb := hsp.append ih'
            split_ifs at hcomb ⊢ <;> simp only [List.length_cons] at * <;> try wr_omega
            · simp only [List.append_nil] at hcomb ⊢
              refine hcomb.trans ?_
              have hmid : (([p1] ++ l) ++ ([p0] ++ t.flatten)).Perm (([p1] ++ [p0]) ++ (l ++ t.flatten)) := by
                simp only [List.append_assoc]
                apply List.Perm.append_left [p1]
                rw [← List.append_assoc, ← List.append_assoc]
                exact List.Perm.append_right t.flatten List.perm_append_comm
              exact hmid.trans (List.Perm.append_right (l ++ t.flatten) List.perm_append_comm)
            · simp only [List.nil_append, List.append_nil] at hcomb ⊢
              simpa only [List.append_assoc] using hcomb
          · simp only [h1, h2, ↓reduceIte]
            have hcomb := (List.Perm.refl l).append ih'
            have hcu : (off ≤ u ∧ u < off + (l :: t).length) ↔ (off + 1 ≤ u ∧ u < off + 1 + t.length) := by
              simp; wr_omega
            have hcv : (off ≤ v ∧ v < off + (l :: t).length) ↔ (off + 1 ≤ v ∧ v < off + 1 + t.length) := by
              simp; wr_omega
            simp only [hcu, hcv]
            wr_set A := (if off + 1 ≤ u ∧ u < off + 1 + t.length then [p0] else []) ++
                        (if off + 1 ≤ v ∧ v < off + 1 + t.length then [p1] else [])
            have hrearr : (l ++ (A ++ t.flatten)).Perm (A ++ (l ++ t.flatten)) := by
              rw [← List.append_assoc l A t.flatten, ← List.append_assoc A l t.flatten]
              exact List.Perm.append_right t.flatten List.perm_append_comm
            exact hcomb.trans (by simpa only [A, List.append_assoc] using hrearr)
    have hflat := hperm_step P.rot 0
      (fun i hi => P.rot_nodup hP (by rw [← hP.rot_len]; exact hi))
      (fun i _ heq => by rw [show i = u by wr_omega]; exact hd_mem)
      (fun i _ heq => by rw [show i = v by wr_omega]; exact htw_mem)
    simp only [Nat.zero_le, true_and, Nat.zero_add, hP.rot_len, hu, hv, ↓reduceIte] at hflat
    exact hflat.trans ((List.Perm.append_left [p0, p1] hP.rot_perm).trans List.perm_append_comm)
  refine ⟨by dsimp [addParallel]; wr_omega, by simp [addParallel, hP.ends_len], by simp [addParallel, hP.rot_len], ?_, ?_, ?_, hperm_flat⟩
  · intro e he
    simp only [addParallel, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hP.ends_lt e he
    · exact ⟨hu, hv⟩
  · intro w hw
    rw [hrot_get w hw]
    split_ifs with h1 h2
    · have hlen_sp := (spliceAfter_perm hd_mem (P.rot_nodup hP hu) [p0]).length_eq
      dsimp only [u, p0] at hlen_sp; rw [hlen_sp]; simp
    · have hlen_sp := (spliceBefore_perm htw_mem (P.rot_nodup hP hv) [p1]).length_eq
      dsimp only [v, p1] at hlen_sp; rw [hlen_sp]; simp
    · exact hP.deg_pos w hw
  · intro w hw x hx
    rw [hrot_get w hw] at hx
    split_ifs at hx with h1 h2
    · subst h1
      have hmem := (spliceAfter_perm hd_mem (P.rot_nodup hP hu) [p0]).mem_iff.mp hx
      simp only [List.singleton_append, List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact ⟨by dsimp [addParallel, p0]; wr_omega, horig_p0⟩
      · have h := hP.rot_mem u hu x hmem
        exact ⟨by dsimp [addParallel]; wr_omega, (horig_old x h.1).trans h.2⟩
    · subst h2
      have hmem := (spliceBefore_perm htw_mem (P.rot_nodup hP hv) [p1]).mem_iff.mp hx
      simp only [List.singleton_append, List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact ⟨by dsimp [addParallel, p1]; wr_omega, horig_p1⟩
      · have h := hP.rot_mem v hv x hmem
        exact ⟨by dsimp [addParallel]; wr_omega, (horig_old x h.1).trans h.2⟩
    · have h := hP.rot_mem w hw x hx
      exact ⟨by dsimp [addParallel]; wr_omega, (horig_old x h.1).trans h.2⟩

end

/-- Explicit `Map.Iso` between `(P.addParallel d).toMap` and
`P.toMap.addEdge (2 * P.nextDart d) (2 * twin d)`. -/
private def addParallel_iso {P : PosRot} (hP : P.IsValid) (hCl : P.toMap.IsClosed) {d : ℕ}
    (hd : d < 2 * P.m) (hne_uv : P.origin d ≠ P.target d) :
    Map.Iso (P.addParallel d).toMap
      (P.toMap.addEdge
        ⟨2 * P.nextDart d, by dsimp [toMap]; have := P.nextDart_lt hP hd; wr_omega⟩
        ⟨2 * twin d, by dsimp [toMap]; have := twin_lt hd; wr_omega⟩) := by
  wr_set P' := P.addParallel d
  have hP' := P.addParallel_isValid hP hd hne_uv
  wr_set u := P.origin d
  wr_set v := P.target d
  wr_set p0 := 2 * P.m
  wr_set p1 := 2 * P.m + 1
  wr_set x : Fin P.toMap.F := ⟨2 * P.nextDart d, by dsimp [toMap]; have := P.nextDart_lt hP hd; wr_omega⟩
  wr_set y : Fin P.toMap.F := ⟨2 * twin d, by dsimp [toMap]; have := twin_lt hd; wr_omega⟩
  have hne_xy : x ≠ y := fun h => by
    have hdiv : P.nextDart d = twin d := by have := congrArg Fin.val h; dsimp [x, y] at this; wr_omega
    have horg := congrArg P.origin hdiv
    rw [P.nextDart_origin hP hd] at horg
    exact hne_uv horg
  have hu : u < P.n := P.origin_lt hP hd
  have hv : v < P.n := P.target_lt hP hd
  have hd_mem : d ∈ P.rot.getD u [] := P.mem_rot_of_lt hP hd
  have htw_mem : twin d ∈ P.rot.getD v [] := P.mem_rot_of_lt hP (twin_lt hd)
  have hp0_not : p0 ∉ P.rot.getD u [] := fun h => by have := (hP.rot_mem u hu p0 h).1; wr_omega
  have hp1_not : p1 ∉ P.rot.getD v [] := fun h => by have := (hP.rot_mem v hv p1 h).1; wr_omega
  have hrot_get := fun w hw => P.addParallel_rot_getD hP d w hw
  have horig_old := fun z hz => P.addParallel_origin_old hP d z hz
  have horig_p0 := P.addParallel_origin_p0 hP d
  have horig_p1 := P.addParallel_origin_p1 hP d
  have hsp_u := nextInList_spliceAfter_singleton (P.rot_nodup hP hu) hd_mem hp0_not
  have hsp_v := nextInList_spliceBefore_singleton (P.rot_nodup hP hv) htw_mem hp1_not
  have hne_vu : P.target d ≠ P.origin d := hne_uv.symm
  have hv_eq : v = P.target d := rfl
  have hnx_p0 : P'.nextDart p0 = P.nextDart d := by
    unfold nextDart; rw [horig_p0, hrot_get u hu]; simp only [u, ↓reduceIte]; exact hsp_u.2.2.1
  have hnx_d : P'.nextDart d = p0 := by
    unfold nextDart; rw [horig_old d hd, hrot_get u hu]; simp only [u, ↓reduceIte]; exact hsp_u.2.1
  have hnx_p1 : P'.nextDart p1 = twin d := by
    unfold nextDart; rw [horig_p1, hrot_get v hv]; simp only [hv_eq, hne_vu, ↓reduceIte]
    exact hsp_v.2.1
  have hnx_prev_tw : P'.nextDart (P.prevDart (twin d)) = p1 := by
    unfold nextDart
    rw [horig_old _ (P.prevDart_lt hP (twin_lt hd)), P.prevDart_origin hP (twin_lt hd)]
    change nextInList (P'.rot.getD v []) (prevInList (P.rot.getD v []) (twin d)) = p1
    rw [hrot_get v hv]; simp only [hv_eq, hne_vu, ↓reduceIte]
    exact hsp_v.2.2.1
  have hnx_other : ∀ z < 2 * P.m, z ≠ d → z ≠ P.prevDart (twin d) → P'.nextDart z = P.nextDart z := by
    intro z hz hzd hzp
    unfold nextDart; rw [horig_old z hz, hrot_get _ (P.origin_lt hP hz)]
    split_ifs with h1 h2
    · rw [h1]; exact hsp_u.2.2.2 z (by dsimp only [u]; rw [← h1]; exact P.mem_rot_of_lt hP hz) hzd
    · rw [h2]; exact hsp_v.2.2.2 z (by dsimp only [v]; rw [← h2]; exact P.mem_rot_of_lt hP hz) hzp
    · rfl
  have hpr_p0 : P'.prevDart p0 = d := by rw [← hnx_d, P'.prevDart_nextDart hP' (by dsimp [P', addParallel]; wr_omega)]
  have hpr_nx_d : P'.prevDart (P.nextDart d) = p0 := by
    rw [← hnx_p0, P'.prevDart_nextDart hP' (by dsimp [P', addParallel, p0]; wr_omega)]
  have hpr_tw : P'.prevDart (twin d) = p1 := by
    rw [← hnx_p1, P'.prevDart_nextDart hP' (by dsimp [P', addParallel, p1]; wr_omega)]
  have hpr_p1 : P'.prevDart p1 = P.prevDart (twin d) := by
    rw [← hnx_prev_tw, P'.prevDart_nextDart hP' (by dsimp [P', addParallel]; have := P.prevDart_lt hP (twin_lt hd); wr_omega)]
  have hpr_other : ∀ z < 2 * P.m, z ≠ P.nextDart d → z ≠ twin d → P'.prevDart z = P.prevDart z := by
    intro z hz hzn hzt
    have hprz_lt := P.prevDart_lt hP hz
    have hne1 : P.prevDart z ≠ d := fun h => hzn (by rw [← h, P.nextDart_prevDart hP hz])
    have hne2 : P.prevDart z ≠ P.prevDart (twin d) := fun h => hzt (by
      have := congrArg P.nextDart h
      rw [P.nextDart_prevDart hP hz, P.nextDart_prevDart hP (twin_lt hd)] at this
      exact this)
    conv_lhs => rw [← P.nextDart_prevDart hP hz]
    rw [← hnx_other _ hprz_lt hne1 hne2,
      P'.prevDart_nextDart hP' (by dsimp [P', addParallel]; wr_omega)]
  let F_old := P.toMap.F
  have hF1 : P'.toMap.F = F_old + 4 := by dsimp [P', addParallel, toMap, F_old]; wr_omega
  let toFun : Fin P'.toMap.F → Fin (P.toMap.addEdge x y).F := fun z =>
    if hz : z.1 < F_old then P.toMap.oldFlag ⟨z.1, hz⟩
    else if z.1 = F_old then P.toMap.newFlag2
    else if z.1 = F_old + 1 then P.toMap.newFlag0
    else if z.1 = F_old + 2 then P.toMap.newFlag1
    else P.toMap.newFlag3
  let invFun : Fin (P.toMap.addEdge x y).F → Fin P'.toMap.F := fun z =>
    if hz : z.1 < F_old then ⟨z.1, by wr_omega⟩
    else if z.1 = F_old then ⟨F_old + 1, by wr_omega⟩
    else if z.1 = F_old + 1 then ⟨F_old + 2, by wr_omega⟩
    else if z.1 = F_old + 2 then ⟨F_old, by wr_omega⟩
    else ⟨F_old + 3, by wr_omega⟩
  have hto_old : ∀ (z : Fin P'.toMap.F) (hz : z.1 < F_old), toFun z = P.toMap.oldFlag ⟨z.1, hz⟩ := fun z hz => by
    simp [toFun, hz]
  have hto_0 : toFun ⟨F_old, by wr_omega⟩ = P.toMap.newFlag2 := by simp [toFun]
  have hto_1 : toFun ⟨F_old + 1, by wr_omega⟩ = P.toMap.newFlag0 := by simp [toFun]
  have hto_2 : toFun ⟨F_old + 2, by wr_omega⟩ = P.toMap.newFlag1 := by simp [toFun]
  have hto_3 : toFun ⟨F_old + 3, by wr_omega⟩ = P.toMap.newFlag3 := by simp [toFun]
  have hinv_old : ∀ (z : Fin P.toMap.F), invFun (P.toMap.oldFlag z) = ⟨z.1, by have := z.2; wr_omega⟩ := fun z => by
    have hz : z.1 < F_old := z.2
    simp [invFun, Map.oldFlag, hz]
  have hinv_0 : invFun P.toMap.newFlag0 = ⟨F_old + 1, by wr_omega⟩ := by simp [invFun, Map.newFlag0, F_old]
  have hinv_1 : invFun P.toMap.newFlag1 = ⟨F_old + 2, by wr_omega⟩ := by simp [invFun, Map.newFlag1, F_old]
  have hinv_2 : invFun P.toMap.newFlag2 = ⟨F_old, by wr_omega⟩ := by simp [invFun, Map.newFlag2, F_old]
  have hinv_3 : invFun P.toMap.newFlag3 = ⟨F_old + 3, by wr_omega⟩ := by simp [invFun, Map.newFlag3, F_old]
  let eqv : Fin P'.toMap.F ≃ Fin (P.toMap.addEdge x y).F :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun z => by
        by_cases hz : z.1 < F_old
        · rw [hto_old z hz, hinv_old]
        · have hc : z.1 = F_old ∨ z.1 = F_old + 1 ∨ z.1 = F_old + 2 ∨ z.1 = F_old + 3 := by wr_omega
          rcases hc with h | h | h | h
          · have : z = ⟨F_old, by wr_omega⟩ := Fin.ext h; rw [this, hto_0, hinv_2]
          · have : z = ⟨F_old + 1, by wr_omega⟩ := Fin.ext h; rw [this, hto_1, hinv_0]
          · have : z = ⟨F_old + 2, by wr_omega⟩ := Fin.ext h; rw [this, hto_2, hinv_1]
          · have : z = ⟨F_old + 3, by wr_omega⟩ := Fin.ext h; rw [this, hto_3, hinv_3]
      right_inv := fun z => by
        rcases P.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · rw [hinv_old, hto_old _ w.2]
        · rw [hinv_0, hto_1]
        · rw [hinv_1, hto_2]
        · rw [hinv_2, hto_0]
        · rw [hinv_3, hto_3] }
  have ht1_x : P.toMap.t1 x = ⟨2 * d + 1, by dsimp [toMap]; wr_omega⟩ := by
    apply Fin.ext
    have h := congrArg Fin.val (P.toMap_t1_even hP (P.nextDart d) (P.nextDart_lt hP hd))
    dsimp only [x] at h ⊢
    rw [h, P.prevDart_nextDart hP hd]
  have ht1_y : P.toMap.t1 y = ⟨2 * P.prevDart (twin d) + 1, by dsimp [toMap]; have := P.prevDart_lt hP (twin_lt hd); wr_omega⟩ :=
    P.toMap_t1_even hP (twin d) (twin_lt hd)
  refine ⟨eqv, ?_, ?_, ?_⟩
  · intro z
    change toFun (P'.toMap.t0 z) = P.toMap.extT0 (toFun z)
    by_cases hz : z.1 < F_old
    · have htw : twin (z.1 / 2) < 2 * P.m := twin_lt (by dsimp [F_old, toMap] at hz; wr_omega)
      have hlt : (P'.toMap.t0 z).1 < F_old := by dsimp [toMap, F_old]; wr_omega
      rw [hto_old _ hlt, hto_old _ hz, Map.extT0_old]
      ext; dsimp [Map.oldFlag, toMap]
    · have hcases : z.1 = F_old ∨ z.1 = F_old + 1 ∨ z.1 = F_old + 2 ∨ z.1 = F_old + 3 := by wr_omega
      have htw0 : twin p0 = p1 := by unfold twin; dsimp only [p0, p1]; split_ifs <;> wr_omega
      have htw1 : twin p1 = p0 := by unfold twin; dsimp only [p0, p1]; split_ifs <;> wr_omega
      rcases hcases with h0 | h1 | h2 | h3
      · have hz' : z = ⟨2 * p0, by dsimp [P', addParallel, toMap, p0]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0] at h0 ⊢; wr_omega)
        rw [hz', P'.toMap_t0_even p0 (by dsimp [P', addParallel, p0]; wr_omega)]; simp only [htw0]
        have heq1 : (⟨2 * p0, by dsimp [P', addParallel, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
        have heq2 : (⟨2 * p1 + 1, by dsimp [P', addParallel, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 3, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
        rw [heq1, heq2, hto_0, hto_3, Map.extT0_new2]
      · have hz' : z = ⟨2 * p0 + 1, by dsimp [P', addParallel, toMap, p0]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0] at h1 ⊢; wr_omega)
        rw [hz', P'.toMap_t0_odd p0 (by dsimp [P', addParallel, p0]; wr_omega)]; simp only [htw0]
        have heq1 : (⟨2 * p0 + 1, by dsimp [P', addParallel, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 1, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
        have heq2 : (⟨2 * p1, by dsimp [P', addParallel, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 2, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
        rw [heq1, heq2, hto_1, hto_2, Map.extT0_new0]
      · have hz' : z = ⟨2 * p1, by dsimp [P', addParallel, toMap, p1]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1] at h2 ⊢; wr_omega)
        rw [hz', P'.toMap_t0_even p1 (by dsimp [P', addParallel, p1]; wr_omega)]; simp only [htw1]
        have heq1 : (⟨2 * p1, by dsimp [P', addParallel, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 2, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
        have heq2 : (⟨2 * p0 + 1, by dsimp [P', addParallel, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 1, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
        rw [heq1, heq2, hto_2, hto_1, Map.extT0_new1]
      · have hz' : z = ⟨2 * p1 + 1, by dsimp [P', addParallel, toMap, p1]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1] at h3 ⊢; wr_omega)
        rw [hz', P'.toMap_t0_odd p1 (by dsimp [P', addParallel, p1]; wr_omega)]; simp only [htw1]
        have heq1 : (⟨2 * p1 + 1, by dsimp [P', addParallel, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 3, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
        have heq2 : (⟨2 * p0, by dsimp [P', addParallel, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
        rw [heq1, heq2, hto_3, hto_0, Map.extT0_new3]
  · intro z
    change toFun (P'.toMap.t1 z) = (P.toMap.addEdge x y).t1 (toFun z)
    by_cases hz : z.1 < F_old
    · wr_set z0 : Fin P.toMap.F := ⟨z.1, hz⟩
      have hzd : z.1 / 2 < 2 * P.m := by dsimp [F_old, toMap] at hz; wr_omega
      have hto_z : toFun z = P.toMap.oldFlag z0 := hto_old z hz
      rw [hto_z]
      by_cases h1 : z0 = x
      · have hz_eq : z = ⟨2 * P.nextDart d, by dsimp [P', addParallel, toMap]; have := P.nextDart_lt hP hd; wr_omega⟩ :=
          Fin.ext (by have := congrArg Fin.val h1; simpa [z0, x] using this)
        conv_lhs => rw [hz_eq]
        rw [P'.toMap_t1_even hP' _ (by dsimp [P', addParallel]; have := P.nextDart_lt hP hd; wr_omega), h1]
        simp only [hpr_nx_d]
        have heq : (⟨2 * p0 + 1, by dsimp [P', addParallel, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 1, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
        rw [heq, hto_1]; simp [Map.oldFlag, x.2]
      · by_cases h2 : z0 = P.toMap.t1 x
        · have hz_eq : z = ⟨2 * d + 1, by dsimp [P', addParallel, toMap]; wr_omega⟩ :=
            Fin.ext (by have := congrArg Fin.val (h2.trans ht1_x); simpa [z0] using this)
          conv_lhs => rw [hz_eq]
          rw [P'.toMap_t1_odd hP' _ (by dsimp [P', addParallel]; wr_omega), h2]; simp only [hnx_d]
          have heq : (⟨2 * p0, by dsimp [P', addParallel, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old, by wr_omega⟩ :=
            Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
          rw [heq, hto_0]; simp [Map.oldFlag, (P.toMap.t1 x).2, (hCl.2.2.1 x).2.1]
        · by_cases h3 : z0 = y
          · have hz_eq : z = ⟨2 * twin d, by dsimp [P', addParallel, toMap]; have := twin_lt hd; wr_omega⟩ :=
              Fin.ext (by have := congrArg Fin.val h3; simpa [z0, y] using this)
            conv_lhs => rw [hz_eq]
            rw [P'.toMap_t1_even hP' _ (by dsimp [P', addParallel]; have := twin_lt hd; wr_omega), h3]
            simp only [hpr_tw]
            have hne_yt1x : y ≠ P.toMap.t1 x := fun h => by
              have := congrArg Fin.val (h.trans ht1_x); dsimp [y] at this; wr_omega
            have heq : (⟨2 * p1 + 1, by dsimp [P', addParallel, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 3, by wr_omega⟩ :=
              Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
            rw [heq, hto_3]; simp [Map.oldFlag, y.2, hne_xy.symm, hne_yt1x]
          · by_cases h4 : z0 = P.toMap.t1 y
            · have hz_eq : z = ⟨2 * P.prevDart (twin d) + 1, by
                  dsimp [P', addParallel, toMap]; have := P.prevDart_lt hP (twin_lt hd); wr_omega⟩ :=
                Fin.ext (by have := congrArg Fin.val (h4.trans ht1_y); simpa [z0] using this)
              conv_lhs => rw [hz_eq]
              rw [P'.toMap_t1_odd hP' _ (by dsimp [P', addParallel]; have := P.prevDart_lt hP (twin_lt hd); wr_omega), h4]
              simp only [hnx_prev_tw]
              have hne1 : P.toMap.t1 y ≠ x := fun h => by
                have := congrArg Fin.val (ht1_y.symm.trans h); dsimp [x] at this; wr_omega
              have hne2 : P.toMap.t1 y ≠ P.toMap.t1 x := fun h => hne_xy (hCl.t1_injective h).symm
              have heq : (⟨2 * p1, by dsimp [P', addParallel, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 2, by wr_omega⟩ :=
                Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
              rw [heq, hto_2]; simp [Map.oldFlag, (P.toMap.t1 y).2, hne1, hne2, hCl.t1_ne y]
            · have hrhs : (P.toMap.addEdge x y).t1 (P.toMap.oldFlag z0) = P.toMap.oldFlag (P.toMap.t1 z0) := by
                simp [Map.addEdge, Map.oldFlag, z0.2, h1, h2, h3, h4]
              rw [hrhs]
              rcases Nat.mod_two_eq_zero_or_one z.1 with hm | hm
              · have hz_eq : z = ⟨2 * (z.1 / 2), by dsimp [P', addParallel, toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
                have hz0_eq : z0 = ⟨2 * (z.1 / 2), by dsimp [toMap]; wr_omega⟩ := Fin.ext (by dsimp [z0]; wr_omega)
                have hne_nx : z.1 / 2 ≠ P.nextDart d := fun h => h1 (Fin.ext (by dsimp [z0, x]; wr_omega))
                have hne_tw : z.1 / 2 ≠ twin d := fun h => h3 (Fin.ext (by dsimp [z0, y]; wr_omega))
                rw [hz_eq, P'.toMap_t1_even hP' _ (by dsimp [P', addParallel]; wr_omega),
                  hz0_eq, P.toMap_t1_even hP _ hzd]
                simp only [hpr_other _ hzd hne_nx hne_tw]
                have hlt : 2 * P.prevDart (z.1 / 2) + 1 < F_old := by
                  have := P.prevDart_lt hP hzd; dsimp [F_old, toMap]; wr_omega
                rw [hto_old _ hlt]
              · have hz_eq : z = ⟨2 * (z.1 / 2) + 1, by dsimp [P', addParallel, toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
                have hz0_eq : z0 = ⟨2 * (z.1 / 2) + 1, by dsimp [toMap]; wr_omega⟩ := Fin.ext (by dsimp [z0]; wr_omega)
                have hne_d : z.1 / 2 ≠ d := fun h => h2 (Fin.ext (by
                  have := congrArg Fin.val ht1_x; dsimp [z0] at *; wr_omega))
                have hne_ptw : z.1 / 2 ≠ P.prevDart (twin d) := fun h => h4 (Fin.ext (by
                  have := congrArg Fin.val ht1_y; dsimp [z0] at *; wr_omega))
                rw [hz_eq, P'.toMap_t1_odd hP' _ (by dsimp [P', addParallel]; wr_omega),
                  hz0_eq, P.toMap_t1_odd hP _ hzd]
                simp only [hnx_other _ hzd hne_d hne_ptw]
                have hlt : 2 * P.nextDart (z.1 / 2) < F_old := by
                  have := P.nextDart_lt hP hzd; dsimp [F_old, toMap]; wr_omega
                rw [hto_old _ hlt]
    · have hcases : z.1 = F_old ∨ z.1 = F_old + 1 ∨ z.1 = F_old + 2 ∨ z.1 = F_old + 3 := by wr_omega
      rcases hcases with h0 | h1 | h2 | h3
      · have hz' : z = ⟨2 * p0, by dsimp [P', addParallel, toMap, p0]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0] at h0 ⊢; wr_omega)
        rw [hz', P'.toMap_t1_even hP' p0 (by dsimp [P', addParallel, p0]; wr_omega)]; simp only [hpr_p0]
        have heq : (⟨2 * p0, by dsimp [P', addParallel, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
        rw [heq, hto_0]
        simp only [Map.newFlag2, show ¬ P.toMap.F + 2 < P.toMap.F by wr_omega, ↓reduceDIte,
          show P.toMap.F + 2 ≠ P.toMap.F by wr_omega, show P.toMap.F + 2 ≠ P.toMap.F + 1 by wr_omega,
          ↓reduceIte, ht1_x]
        rw [hto_old _ (by dsimp [F_old, toMap]; wr_omega)]
      · have hz' : z = ⟨2 * p0 + 1, by dsimp [P', addParallel, toMap, p0]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0] at h1 ⊢; wr_omega)
        rw [hz', P'.toMap_t1_odd hP' p0 (by dsimp [P', addParallel, p0]; wr_omega)]; simp only [hnx_p0]
        have heq : (⟨2 * p0 + 1, by dsimp [P', addParallel, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 1, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
        rw [heq, hto_1]
        simp only [Map.newFlag0, show ¬ P.toMap.F < P.toMap.F by wr_omega, ↓reduceDIte, ↓reduceIte]
        rw [hto_old _ (by have := P.nextDart_lt hP hd; dsimp [F_old, toMap]; wr_omega)]
      · have hz' : z = ⟨2 * p1, by dsimp [P', addParallel, toMap, p1]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1] at h2 ⊢; wr_omega)
        rw [hz', P'.toMap_t1_even hP' p1 (by dsimp [P', addParallel, p1]; wr_omega)]; simp only [hpr_p1]
        have heq : (⟨2 * p1, by dsimp [P', addParallel, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 2, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
        rw [heq, hto_2]
        simp only [Map.newFlag1, show ¬ P.toMap.F + 1 < P.toMap.F by wr_omega, ↓reduceDIte,
          show P.toMap.F + 1 ≠ P.toMap.F by wr_omega, ↓reduceIte, ht1_y]
        rw [hto_old _ (by have := P.prevDart_lt hP (twin_lt hd); dsimp [F_old, toMap]; wr_omega)]
      · have hz' : z = ⟨2 * p1 + 1, by dsimp [P', addParallel, toMap, p1]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1] at h3 ⊢; wr_omega)
        rw [hz', P'.toMap_t1_odd hP' p1 (by dsimp [P', addParallel, p1]; wr_omega)]; simp only [hnx_p1]
        have heq : (⟨2 * p1 + 1, by dsimp [P', addParallel, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 3, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
        rw [heq, hto_3]
        simp only [Map.newFlag3, show ¬ P.toMap.F + 3 < P.toMap.F by wr_omega, ↓reduceDIte,
          show P.toMap.F + 3 ≠ P.toMap.F by wr_omega, show P.toMap.F + 3 ≠ P.toMap.F + 1 by wr_omega,
          show P.toMap.F + 3 ≠ P.toMap.F + 2 by wr_omega, ↓reduceIte]
        rw [hto_old _ (by have := twin_lt hd; dsimp [F_old, toMap]; wr_omega)]
  · intro z
    change toFun (P'.toMap.t2 z) = P.toMap.extT2 (toFun z)
    by_cases hz : z.1 < F_old
    · have hlt : (P'.toMap.t2 z).1 < F_old := by dsimp [toMap, F_old] at hz ⊢; wr_omega
      rw [hto_old _ hlt, hto_old _ hz, Map.extT2_old]
      ext; dsimp [Map.oldFlag, toMap]
    · have hcases : z.1 = F_old ∨ z.1 = F_old + 1 ∨ z.1 = F_old + 2 ∨ z.1 = F_old + 3 := by wr_omega
      rcases hcases with h0 | h1 | h2 | h3
      · have hz' : z = ⟨2 * p0, by dsimp [P', addParallel, toMap, p0]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0] at h0 ⊢; wr_omega)
        rw [hz', P'.toMap_t2_even p0 (by dsimp [P', addParallel, p0]; wr_omega)]
        have heq1 : (⟨2 * p0, by dsimp [P', addParallel, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
        have heq2 : (⟨2 * p0 + 1, by dsimp [P', addParallel, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 1, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
        rw [heq1, heq2, hto_0, hto_1, Map.extT2_new2]
      · have hz' : z = ⟨2 * p0 + 1, by dsimp [P', addParallel, toMap, p0]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0] at h1 ⊢; wr_omega)
        rw [hz', P'.toMap_t2_odd p0 (by dsimp [P', addParallel, p0]; wr_omega)]
        have heq1 : (⟨2 * p0 + 1, by dsimp [P', addParallel, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 1, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
        have heq2 : (⟨2 * p0, by dsimp [P', addParallel, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
        rw [heq1, heq2, hto_1, hto_0, Map.extT2_new0]
      · have hz' : z = ⟨2 * p1, by dsimp [P', addParallel, toMap, p1]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1] at h2 ⊢; wr_omega)
        rw [hz', P'.toMap_t2_even p1 (by dsimp [P', addParallel, p1]; wr_omega)]
        have heq1 : (⟨2 * p1, by dsimp [P', addParallel, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 2, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
        have heq2 : (⟨2 * p1 + 1, by dsimp [P', addParallel, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 3, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
        rw [heq1, heq2, hto_2, hto_3, Map.extT2_new1]
      · have hz' : z = ⟨2 * p1 + 1, by dsimp [P', addParallel, toMap, p1]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1] at h3 ⊢; wr_omega)
        rw [hz', P'.toMap_t2_odd p1 (by dsimp [P', addParallel, p1]; wr_omega)]
        have heq1 : (⟨2 * p1 + 1, by dsimp [P', addParallel, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 3, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
        have heq2 : (⟨2 * p1, by dsimp [P', addParallel, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 2, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
        rw [heq1, heq2, hto_3, hto_2, Map.extT2_new3]

public section

/-- `PosRot.addParallel` preserves `IsValid`, `IsClosed`, and `eulerChar`. -/
theorem addParallel_sphere {P : PosRot} (hP : P.IsValid) (hCl : P.toMap.IsClosed) {d : ℕ}
    (hd : d < 2 * P.m) (hne_uv : P.origin d ≠ P.target d) :
    (P.addParallel d).IsValid ∧
    (P.addParallel d).toMap.IsClosed ∧
    (P.addParallel d).toMap.eulerChar = P.toMap.eulerChar := by
  have iso := P.addParallel_iso hP hCl hd hne_uv
  wr_set x : Fin P.toMap.F := ⟨2 * P.nextDart d, by dsimp [toMap]; have := P.nextDart_lt hP hd; wr_omega⟩
  wr_set y : Fin P.toMap.F := ⟨2 * twin d, by dsimp [toMap]; have := twin_lt hd; wr_omega⟩
  have hxy : P.toMap.SameFaceOrbit x y := by
    have hf : P.toMap.faceStep y = x := by
      simpa [x, y, twin_invol] using P.toMap_faceStep_even hP (twin d) (twin_lt hd)
    exact hCl.sameFaceOrbit_symm ⟨1, by simpa using hf⟩
  have hne_xy : x ≠ y := fun h => by
    have hdiv : P.nextDart d = twin d := by have := congrArg Fin.val h; dsimp [x, y] at this; wr_omega
    have horg := congrArg P.origin hdiv
    rw [P.nextDart_origin hP hd] at horg
    exact hne_uv horg
  exact ⟨P.addParallel_isValid hP hd hne_uv,
    iso.isClosed_iff.mpr (Map.addEdge_isClosed hCl hxy hne_xy),
    iso.eulerChar_eq.trans (Map.eulerChar_addEdge hCl hxy hne_xy)⟩

/-- Exact face behavior of `PosRot.addParallel`:
* the new digon at flag `4 * P.m` (`(2 * P.m, false)`) has `faceLength = 2` with steps
  `(2 * P.m, false) ↦ (twin d, false) ↦ (2 * P.m, false)` (corners `origin d, target d`),
* substituting `twin d ↦ 2 * P.m + 1` on old even flags commutes with `faceStep`, preserves
  `origin`, and is disjoint from the new digon. -/
theorem addParallel_faces {P : PosRot} (hP : P.IsValid) (hCl : P.toMap.IsClosed) {d : ℕ}
    (hd : d < 2 * P.m) (hne_uv : P.origin d ≠ P.target d) :
    let P' := P.addParallel d
    let p0 := 2 * P.m
    let p1 := 2 * P.m + 1
    let enter : ℕ → ℕ := fun z => if z = twin d then p1 else z
    let fDigon : Fin P'.toMap.F := ⟨2 * p0, by dsimp [P', addParallel, toMap, p0]; wr_omega⟩
    let fTwin : Fin P'.toMap.F := ⟨2 * twin d, by dsimp [P', addParallel, toMap]; have := twin_lt hd; wr_omega⟩
    P'.toMap.faceStep fDigon = fTwin ∧
    P'.toMap.faceStep fTwin = fDigon ∧
    P'.toMap.faceLength fDigon = 2 ∧
    (∀ z (hz : z < 2 * P.m),
      let z' : Fin P'.toMap.F := ⟨2 * enter z, by dsimp [P', addParallel, toMap, enter, p1]; split_ifs <;> wr_omega⟩
      P'.origin (enter z) = P.origin z ∧
      P'.toMap.faceStep z' = ⟨2 * enter (P.nextDart (twin z)), by
        dsimp [P', addParallel, toMap, enter, p1]; have := P.nextDart_lt hP (twin_lt hz); split_ifs <;> wr_omega⟩ ∧
      ¬ P'.toMap.SameFace fDigon z') := by
  intro P' p0 p1 enter fDigon fTwin
  have hP' := P.addParallel_isValid hP hd hne_uv
  have hCl' := (P.addParallel_sphere hP hCl hd hne_uv).2.1
  wr_set u := P.origin d
  wr_set v := P.target d
  have hu : u < P.n := P.origin_lt hP hd
  have hv : v < P.n := P.target_lt hP hd
  have hd_mem : d ∈ P.rot.getD u [] := P.mem_rot_of_lt hP hd
  have htw_mem : twin d ∈ P.rot.getD v [] := P.mem_rot_of_lt hP (twin_lt hd)
  have hp0_not : p0 ∉ P.rot.getD u [] := fun h => by have := (hP.rot_mem u hu p0 h).1; wr_omega
  have hp1_not : p1 ∉ P.rot.getD v [] := fun h => by have := (hP.rot_mem v hv p1 h).1; wr_omega
  have hrot_get := fun w hw => P.addParallel_rot_getD hP d w hw
  have horig_old := fun z hz => P.addParallel_origin_old hP d z hz
  have horig_p0 := P.addParallel_origin_p0 hP d
  have horig_p1 := P.addParallel_origin_p1 hP d
  have hsp_u := nextInList_spliceAfter_singleton (P.rot_nodup hP hu) hd_mem hp0_not
  have hsp_v := nextInList_spliceBefore_singleton (P.rot_nodup hP hv) htw_mem hp1_not
  have hne_vu : P.target d ≠ P.origin d := hne_uv.symm
  have hv_eq : v = P.target d := rfl
  have hnx_p0 : P'.nextDart p0 = P.nextDart d := by
    unfold nextDart; rw [horig_p0, hrot_get u hu]; simp only [u, ↓reduceIte]; exact hsp_u.2.2.1
  have hnx_d : P'.nextDart d = p0 := by
    unfold nextDart; rw [horig_old d hd, hrot_get u hu]; simp only [u, ↓reduceIte]; exact hsp_u.2.1
  have hnx_p1 : P'.nextDart p1 = twin d := by
    unfold nextDart; rw [horig_p1, hrot_get v hv]; simp only [hv_eq, hne_vu, ↓reduceIte]; exact hsp_v.2.1
  have hnx_prev_tw : P'.nextDart (P.prevDart (twin d)) = p1 := by
    unfold nextDart
    rw [horig_old _ (P.prevDart_lt hP (twin_lt hd)), P.prevDart_origin hP (twin_lt hd)]
    change nextInList (P'.rot.getD v []) (prevInList (P.rot.getD v []) (twin d)) = p1
    rw [hrot_get v hv]; simp only [hv_eq, hne_vu, ↓reduceIte]; exact hsp_v.2.2.1
  have hnx_other : ∀ z < 2 * P.m, z ≠ d → z ≠ P.prevDart (twin d) → P'.nextDart z = P.nextDart z := by
    intro z hz hzd hzp
    unfold nextDart; rw [horig_old z hz, hrot_get _ (P.origin_lt hP hz)]
    split_ifs with h1 h2
    · rw [h1]; exact hsp_u.2.2.2 z (by dsimp only [u]; rw [← h1]; exact P.mem_rot_of_lt hP hz) hzd
    · rw [h2]; exact hsp_v.2.2.2 z (by dsimp only [v]; rw [← h2]; exact P.mem_rot_of_lt hP hz) hzp
    · rfl
  have htw0 : twin p0 = p1 := by unfold twin; dsimp only [p0, p1]; split_ifs <;> wr_omega
  have htw1 : twin p1 = p0 := by unfold twin; dsimp only [p0, p1]; split_ifs <;> wr_omega
  have hf1 : P'.toMap.faceStep fDigon = fTwin := by
    apply Fin.ext
    have h := congrArg Fin.val (P'.toMap_faceStep_even hP' p0 (by dsimp [P', addParallel, p0]; wr_omega))
    dsimp only [fDigon, fTwin] at h ⊢
    rw [h, htw0, hnx_p1]
  have hf2 : P'.toMap.faceStep fTwin = fDigon := by
    apply Fin.ext
    have h := congrArg Fin.val (P'.toMap_faceStep_even hP' (twin d) (by dsimp [P', addParallel]; have := twin_lt hd; wr_omega))
    dsimp only [fDigon, fTwin] at h ⊢
    rw [h, twin_invol, hnx_d]
  have hfl : P'.toMap.faceLength fDigon = 2 := by
    have hper : P'.toMap.faceStep^[2] fDigon = fDigon := by
      simp [Function.iterate_succ_apply', hf1, hf2]
    have hdvd : P'.toMap.faceLength fDigon ∣ 2 :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
    have hpos := hCl'.faceLength_pos fDigon
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hne1 : P'.toMap.faceLength fDigon ≠ 1 := fun h => by
      have := P'.toMap.faceStep_iterate_faceLength fDigon
      rw [h, Function.iterate_one, hf1] at this
      have := congrArg Fin.val this; dsimp [fDigon, fTwin, p0] at this; have := twin_lt hd; wr_omega
    unfold Map.faceLength at hpos hle hne1 ⊢
    dsimp only [P'] at hle hne1 ⊢
    wr_omega
  refine ⟨hf1, hf2, hfl, fun z hz => ?_⟩
  have horg_ent : P'.origin (enter z) = P.origin z := by
    dsimp [enter]; split_ifs with h
    · rw [h, horig_p1]; rfl
    · exact horig_old z hz
  have hstep_ent : P'.toMap.faceStep
      ⟨2 * enter z, by dsimp [P', addParallel, toMap, enter, p1]; split_ifs <;> wr_omega⟩ =
      ⟨2 * enter (P.nextDart (twin z)), by
        dsimp [P', addParallel, toMap, enter, p1]; have := P.nextDart_lt hP (twin_lt hz); split_ifs <;> wr_omega⟩ := by
    rw [P'.toMap_faceStep_even hP' (enter z) (by dsimp [P', addParallel, enter, p1]; split_ifs <;> wr_omega)]
    ext; dsimp only
    congr 1
    by_cases hzt : z = twin d
    · have hent : enter z = p1 := by simp [enter, hzt]
      rw [hent, htw1, hnx_p0, hzt, twin_invol]
      have hne : P.nextDart d ≠ twin d := fun h => by
        have := congrArg P.origin h; rw [P.nextDart_origin hP hd] at this; exact hne_uv this
      simp [enter, hne]
    · have hent : enter z = z := by simp [enter, hzt]
      rw [hent]
      have htw_ne_d : twin z ≠ d := fun h => hzt (by rw [← h, twin_invol])
      by_cases htw_prev : twin z = P.prevDart (twin d)
      · rw [htw_prev, hnx_prev_tw, P.nextDart_prevDart hP (twin_lt hd)]
        simp [enter]
      · rw [hnx_other (twin z) (twin_lt hz) htw_ne_d htw_prev]
        have hne : P.nextDart (twin z) ≠ twin d := fun h =>
          htw_prev (by rw [← h, P.prevDart_nextDart hP (twin_lt hz)])
        simp [enter, hne]
  have hnsf : ¬ P'.toMap.SameFace fDigon
      ⟨2 * enter z, by dsimp [P', addParallel, toMap, enter, p1]; split_ifs <;> wr_omega⟩ := by
    intro hsf
    rcases (hCl'.sameFace_iff_orbits).mp hsf with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk' : P'.toMap.faceStep^[k % 2] fDigon =
          ⟨2 * enter z, by dsimp [P', addParallel, toMap, enter, p1]; split_ifs <;> wr_omega⟩ := by
        rw [← hk, show (2 : ℕ) = P'.toMap.faceLength fDigon from hfl.symm]
        exact P'.toMap.faceStep_iterate_mod_faceLength fDigon k
      have hm : k % 2 = 0 ∨ k % 2 = 1 := by wr_omega
      rcases hm with hm | hm
      · rw [hm, Function.iterate_zero_apply] at hk'
        have := congrArg Fin.val hk'; dsimp [fDigon, enter, p0, p1] at this; split_ifs at this <;> wr_omega
      · rw [hm, Function.iterate_one, hf1] at hk'
        have := congrArg Fin.val hk'; dsimp [fTwin, enter, p1] at this; split_ifs at this <;> wr_omega
    · have ht0_odd : (P'.toMap.t0 fDigon).1 % 2 = 1 := by
        dsimp [fDigon, toMap]; wr_omega
      have hstep_odd : ∀ (w : Fin P'.toMap.F), w.1 % 2 = 1 → (P'.toMap.faceStep w).1 % 2 = 1 := by
        intro w hw
        have hw' : w = ⟨2 * (w.1 / 2) + 1, by have := w.2; dsimp [toMap] at *; wr_omega⟩ := Fin.ext (by dsimp only; wr_omega)
        have hltw : w.1 / 2 < 2 * P'.m := by have := w.2; dsimp [toMap] at *; wr_omega
        have ht0w : P'.toMap.t0 w = ⟨2 * twin (w.1 / 2), by dsimp [toMap]; have := twin_lt hltw; wr_omega⟩ := by
          conv_lhs => rw [hw']
          exact P'.toMap_t0_odd _ hltw
        change (P'.toMap.t1 (P'.toMap.t0 w)).1 % 2 = 1
        rw [ht0w, P'.toMap_t1_even hP' _ (twin_lt hltw)]; dsimp only; wr_omega
      have hiter_odd : ∀ m, (P'.toMap.faceStep^[m] (P'.toMap.t0 fDigon)).1 % 2 = 1 := by
        intro m; induction m with
        | zero => exact ht0_odd
        | succ m ih => rw [Function.iterate_succ_apply']; exact hstep_odd _ ih
      have hmod := hiter_odd k
      rw [hk] at hmod; dsimp at hmod; wr_omega
  exact ⟨horg_ent, hstep_ent, hnsf⟩

end

end PosRot

/-! ## Section 3: `PosRot.addLoopAfter` via `Map.addLoop` -/

namespace PosRot

private theorem addLoopAfter_rot_getD {P : PosRot} (hP : P.IsValid) (d w : ℕ) (hw : w < P.n) :
    (P.addLoopAfter d).rot.getD w [] =
      if w = P.origin d then spliceAfter (P.rot.getD (P.origin d) []) d [2 * P.m, 2 * P.m + 1]
      else P.rot.getD w [] := by
  have hw_len : w < (P.addLoopAfter d).rot.length := by simp [addLoopAfter, hP.rot_len, hw]
  have hw_rot : w < P.rot.length := by rw [hP.rot_len]; exact hw
  rw [list_getD_eq_getElem _ _ _ hw_len]
  simp only [addLoopAfter, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  split_ifs with h1
  · subst h1; rw [list_getD_eq_getElem _ _ _ hw_rot]
  · rw [list_getD_eq_getElem _ _ _ hw_rot]

private theorem addLoopAfter_origin_old {P : PosRot} (hP : P.IsValid) (d z : ℕ) (hz : z < 2 * P.m) :
    (P.addLoopAfter d).origin z = P.origin z := by
  have he : z / 2 < P.ends.length := by rw [hP.ends_len]; wr_omega
  have he' : z / 2 < (P.ends ++ [(P.origin d, P.origin d)]).length := by simp; wr_omega
  change (if z % 2 = 0 then ((P.ends ++ [(P.origin d, P.origin d)]).getD (z / 2) (0, 0)).1
    else ((P.ends ++ [(P.origin d, P.origin d)]).getD (z / 2) (0, 0)).2) =
    if z % 2 = 0 then (P.ends.getD (z / 2) (0, 0)).1 else (P.ends.getD (z / 2) (0, 0)).2
  rw [list_getD_eq_getElem _ _ _ he', list_getD_eq_getElem _ _ _ he, List.getElem_append_left he]

private theorem addLoopAfter_origin_p0 {P : PosRot} (hP : P.IsValid) (d : ℕ) :
    (P.addLoopAfter d).origin (2 * P.m) = P.origin d := by
  have hlen : P.ends.length = P.m := hP.ends_len
  have hlt : P.m < (P.ends ++ [(P.origin d, P.origin d)]).length := by simp [hlen]
  change (if (2 * P.m) % 2 = 0 then ((P.ends ++ [(P.origin d, P.origin d)]).getD ((2 * P.m) / 2) (0, 0)).1
    else ((P.ends ++ [(P.origin d, P.origin d)]).getD ((2 * P.m) / 2) (0, 0)).2) = P.origin d
  rw [show (2 * P.m) % 2 = 0 by wr_omega, show (2 * P.m) / 2 = P.m by wr_omega]
  simp only [↓reduceIte]
  rw [list_getD_eq_getElem _ _ _ hlt, List.getElem_append_right (le_of_eq hlen)]
  simp [hlen]

private theorem addLoopAfter_origin_p1 {P : PosRot} (hP : P.IsValid) (d : ℕ) :
    (P.addLoopAfter d).origin (2 * P.m + 1) = P.origin d := by
  have hlen : P.ends.length = P.m := hP.ends_len
  have hlt : P.m < (P.ends ++ [(P.origin d, P.origin d)]).length := by simp [hlen]
  change (if (2 * P.m + 1) % 2 = 0 then ((P.ends ++ [(P.origin d, P.origin d)]).getD ((2 * P.m + 1) / 2) (0, 0)).1
    else ((P.ends ++ [(P.origin d, P.origin d)]).getD ((2 * P.m + 1) / 2) (0, 0)).2) = P.origin d
  rw [show (2 * P.m + 1) % 2 = 1 by wr_omega, show (2 * P.m + 1) / 2 = P.m by wr_omega]
  simp only [Nat.one_ne_zero, ↓reduceIte]
  rw [list_getD_eq_getElem _ _ _ hlt, List.getElem_append_right (le_of_eq hlen)]
  simp [hlen]

public section

theorem addLoopAfter_isValid {P : PosRot} (hP : P.IsValid) {d : ℕ} (hd : d < 2 * P.m) :
    (P.addLoopAfter d).IsValid := by
  wr_set u := P.origin d
  wr_set p0 := 2 * P.m
  wr_set p1 := 2 * P.m + 1
  have hu : u < P.n := P.origin_lt hP hd
  have hd_mem : d ∈ P.rot.getD u [] := P.mem_rot_of_lt hP hd
  have hrot_get := fun w hw => P.addLoopAfter_rot_getD hP d w hw
  have horig_old := fun x hx => P.addLoopAfter_origin_old hP d x hx
  have horig_p0 := P.addLoopAfter_origin_p0 hP d
  have horig_p1 := P.addLoopAfter_origin_p1 hP d
  have hperm_flat : (P.addLoopAfter d).rot.flatten.Perm (List.range (2 * (P.m + 1))) := by
    have hrange : List.range (2 * (P.m + 1)) = List.range (2 * P.m) ++ [p0, p1] := by
      rw [show 2 * (P.m + 1) = 2 * P.m + 1 + 1 by wr_omega, List.range_succ, List.range_succ,
        List.append_assoc]; rfl
    rw [hrange]
    have hperm_step : ∀ (ls : List (List ℕ)) (off : ℕ),
        (∀ i < ls.length, (ls.getD i []).Nodup) →
        (∀ i < ls.length, off + i = u → d ∈ ls.getD i []) →
        ((ls.zipIdx off).map fun (l, w) =>
          if w = u then spliceAfter l d [p0, p1] else l).flatten.Perm
          ((if off ≤ u ∧ u < off + ls.length then [p0, p1] else []) ++ ls.flatten) := by
      intro ls
      induction ls with
      | nil => intro off _ _; simp
      | cons l t ih =>
        intro off hnd hd_in
        simp only [List.zipIdx_cons, List.map_cons, List.flatten_cons]
        have ih' := ih (off + 1)
          (fun i hi => by simpa using hnd (i + 1) (by simp; wr_omega))
          (fun i hi heq => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hd_in (i + 1) (by simp; wr_omega) (by wr_omega))
        have hnd0 : l.Nodup := by simpa using hnd 0 (by simp)
        by_cases h1 : off = u
        · subst h1
          have hd0 : d ∈ l := by simpa using hd_in 0 (by simp) (by wr_omega)
          have hsp := spliceAfter_perm hd0 hnd0 [p0, p1]
          simp only [↓reduceIte]
          have hcomb := hsp.append ih'
          split_ifs at hcomb ⊢ <;> simp only [List.length_cons] at * <;> try wr_omega
          simp only [List.nil_append] at hcomb ⊢
          simpa only [List.append_assoc] using hcomb
        · have hc : (off ≤ u ∧ u < off + (l :: t).length) ↔ (off + 1 ≤ u ∧ u < off + 1 + t.length) := by
            simp; wr_omega
          simp only [hc, h1, ↓reduceIte] at ih' ⊢
          have hcomb := (List.Perm.refl l).append ih'
          wr_set A := if off + 1 ≤ u ∧ u < off + 1 + t.length then [p0, p1] else []
          have hrearr : (l ++ (A ++ t.flatten)).Perm (A ++ (l ++ t.flatten)) := by
            rw [← List.append_assoc, ← List.append_assoc]
            exact List.Perm.append_right t.flatten List.perm_append_comm
          exact hcomb.trans hrearr
    have hflat := hperm_step P.rot 0
      (fun i hi => P.rot_nodup hP (by rw [← hP.rot_len]; exact hi))
      (fun i _ heq => by rw [show i = u by wr_omega]; exact hd_mem)
    simp only [Nat.zero_le, true_and, Nat.zero_add, hP.rot_len, hu, ↓reduceIte] at hflat
    exact hflat.trans ((List.Perm.append_left [p0, p1] hP.rot_perm).trans List.perm_append_comm)
  refine ⟨by dsimp [addLoopAfter]; wr_omega, by simp [addLoopAfter, hP.ends_len], by simp [addLoopAfter, hP.rot_len], ?_, ?_, ?_, hperm_flat⟩
  · intro e he
    simp only [addLoopAfter, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hP.ends_lt e he
    · exact ⟨hu, hu⟩
  · intro w hw
    rw [hrot_get w hw]
    split_ifs with h1
    · have hlen_sp := (spliceAfter_perm hd_mem (P.rot_nodup hP hu) [p0, p1]).length_eq
      dsimp only [u, p0, p1] at hlen_sp; rw [hlen_sp]; simp
    · exact hP.deg_pos w hw
  · intro w hw x hx
    rw [hrot_get w hw] at hx
    split_ifs at hx with h1
    · subst h1
      have hmem := (spliceAfter_perm hd_mem (P.rot_nodup hP hu) [p0, p1]).mem_iff.mp hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (rfl | rfl) | hmem
      · exact ⟨by dsimp [addLoopAfter, p0]; wr_omega, horig_p0⟩
      · exact ⟨by dsimp [addLoopAfter, p1]; wr_omega, horig_p1⟩
      · have h := hP.rot_mem u hu x hmem
        exact ⟨by dsimp [addLoopAfter]; wr_omega, (horig_old x h.1).trans h.2⟩
    · have h := hP.rot_mem w hw x hx
      exact ⟨by dsimp [addLoopAfter]; wr_omega, (horig_old x h.1).trans h.2⟩

end

/-- Explicit `Map.Iso` between `(P.addLoopAfter d).toMap` and
`P.toMap.addLoop (2 * P.nextDart d)`. -/
private def addLoopAfter_iso {P : PosRot} (hP : P.IsValid) (hCl : P.toMap.IsClosed) {d : ℕ}
    (hd : d < 2 * P.m) :
    Map.Iso (P.addLoopAfter d).toMap
      (P.toMap.addLoop ⟨2 * P.nextDart d, by dsimp [toMap]; have := P.nextDart_lt hP hd; wr_omega⟩) := by
  wr_set P' := P.addLoopAfter d
  have hP' := P.addLoopAfter_isValid hP hd
  wr_set u := P.origin d
  wr_set p0 := 2 * P.m
  wr_set p1 := 2 * P.m + 1
  wr_set x : Fin P.toMap.F := ⟨2 * P.nextDart d, by dsimp [toMap]; have := P.nextDart_lt hP hd; wr_omega⟩
  have hu : u < P.n := P.origin_lt hP hd
  have hd_mem : d ∈ P.rot.getD u [] := P.mem_rot_of_lt hP hd
  have hp0_not : p0 ∉ P.rot.getD u [] := fun h => by have := (hP.rot_mem u hu p0 h).1; wr_omega
  have hp1_not : p1 ∉ P.rot.getD u [] := fun h => by have := (hP.rot_mem u hu p1 h).1; wr_omega
  have hrot_get := fun w hw => P.addLoopAfter_rot_getD hP d w hw
  have horig_old := fun z hz => P.addLoopAfter_origin_old hP d z hz
  have horig_p0 := P.addLoopAfter_origin_p0 hP d
  have horig_p1 := P.addLoopAfter_origin_p1 hP d
  have hsp := nextInList_spliceAfter_pair (P.rot_nodup hP hu) hd_mem hp0_not hp1_not (by wr_omega)
  have hnx_d : P'.nextDart d = p0 := by
    unfold nextDart; rw [horig_old d hd, hrot_get u hu]; simp only [u, ↓reduceIte]; exact hsp.2.1
  have hnx_p0 : P'.nextDart p0 = p1 := by
    unfold nextDart; rw [horig_p0, hrot_get u hu]; simp only [u, ↓reduceIte]; exact hsp.2.2.1
  have hnx_p1 : P'.nextDart p1 = P.nextDart d := by
    unfold nextDart; rw [horig_p1, hrot_get u hu]; simp only [u, ↓reduceIte]; exact hsp.2.2.2.1
  have hnx_other : ∀ z < 2 * P.m, z ≠ d → P'.nextDart z = P.nextDart z := by
    intro z hz hzd
    unfold nextDart; rw [horig_old z hz, hrot_get _ (P.origin_lt hP hz)]
    split_ifs with h1
    · rw [h1]; exact hsp.2.2.2.2 z (by dsimp only [u]; rw [← h1]; exact P.mem_rot_of_lt hP hz) hzd
    · rfl
  have hpr_p0 : P'.prevDart p0 = d := by rw [← hnx_d, P'.prevDart_nextDart hP' (by dsimp [P', addLoopAfter]; wr_omega)]
  have hpr_p1 : P'.prevDart p1 = p0 := by rw [← hnx_p0, P'.prevDart_nextDart hP' (by dsimp [P', addLoopAfter, p0]; wr_omega)]
  have hpr_nx_d : P'.prevDart (P.nextDart d) = p1 := by
    rw [← hnx_p1, P'.prevDart_nextDart hP' (by dsimp [P', addLoopAfter, p1]; wr_omega)]
  have hpr_other : ∀ z < 2 * P.m, z ≠ P.nextDart d → P'.prevDart z = P.prevDart z := by
    intro z hz hzn
    have hprz_lt := P.prevDart_lt hP hz
    have hne : P.prevDart z ≠ d := fun h => hzn (by rw [← h, P.nextDart_prevDart hP hz])
    conv_lhs => rw [← P.nextDart_prevDart hP hz]
    rw [← hnx_other _ hprz_lt hne,
      P'.prevDart_nextDart hP' (by dsimp [P', addLoopAfter]; wr_omega)]
  let F_old := P.toMap.F
  have hF1 : P'.toMap.F = F_old + 4 := by dsimp [P', addLoopAfter, toMap, F_old]; wr_omega
  let toFun : Fin P'.toMap.F → Fin (P.toMap.addLoop x).F := fun z =>
    if hz : z.1 < F_old then P.toMap.oldFlag ⟨z.1, hz⟩
    else if z.1 = F_old then P.toMap.newFlag1
    else if z.1 = F_old + 1 then P.toMap.newFlag3
    else if z.1 = F_old + 2 then P.toMap.newFlag2
    else P.toMap.newFlag0
  let invFun : Fin (P.toMap.addLoop x).F → Fin P'.toMap.F := fun z =>
    if hz : z.1 < F_old then ⟨z.1, by wr_omega⟩
    else if z.1 = F_old then ⟨F_old + 3, by wr_omega⟩
    else if z.1 = F_old + 1 then ⟨F_old, by wr_omega⟩
    else if z.1 = F_old + 2 then ⟨F_old + 2, by wr_omega⟩
    else ⟨F_old + 1, by wr_omega⟩
  have hto_old : ∀ (z : Fin P'.toMap.F) (hz : z.1 < F_old), toFun z = P.toMap.oldFlag ⟨z.1, hz⟩ := fun z hz => by
    simp [toFun, hz]
  have hto_0 : toFun ⟨F_old, by wr_omega⟩ = P.toMap.newFlag1 := by simp [toFun]
  have hto_1 : toFun ⟨F_old + 1, by wr_omega⟩ = P.toMap.newFlag3 := by simp [toFun]
  have hto_2 : toFun ⟨F_old + 2, by wr_omega⟩ = P.toMap.newFlag2 := by simp [toFun]
  have hto_3 : toFun ⟨F_old + 3, by wr_omega⟩ = P.toMap.newFlag0 := by simp [toFun]
  have hinv_old : ∀ (z : Fin P.toMap.F), invFun (P.toMap.oldFlag z) = ⟨z.1, by have := z.2; wr_omega⟩ := fun z => by
    have hz : z.1 < F_old := z.2
    simp [invFun, Map.oldFlag, hz]
  have hinv_0 : invFun P.toMap.newFlag0 = ⟨F_old + 3, by wr_omega⟩ := by simp [invFun, Map.newFlag0, F_old]
  have hinv_1 : invFun P.toMap.newFlag1 = ⟨F_old, by wr_omega⟩ := by simp [invFun, Map.newFlag1, F_old]
  have hinv_2 : invFun P.toMap.newFlag2 = ⟨F_old + 2, by wr_omega⟩ := by simp [invFun, Map.newFlag2, F_old]
  have hinv_3 : invFun P.toMap.newFlag3 = ⟨F_old + 1, by wr_omega⟩ := by simp [invFun, Map.newFlag3, F_old]
  let eqv : Fin P'.toMap.F ≃ Fin (P.toMap.addLoop x).F :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun z => by
        by_cases hz : z.1 < F_old
        · rw [hto_old z hz, hinv_old]
        · have hc : z.1 = F_old ∨ z.1 = F_old + 1 ∨ z.1 = F_old + 2 ∨ z.1 = F_old + 3 := by wr_omega
          rcases hc with h | h | h | h
          · have : z = ⟨F_old, by wr_omega⟩ := Fin.ext h; rw [this, hto_0, hinv_1]
          · have : z = ⟨F_old + 1, by wr_omega⟩ := Fin.ext h; rw [this, hto_1, hinv_3]
          · have : z = ⟨F_old + 2, by wr_omega⟩ := Fin.ext h; rw [this, hto_2, hinv_2]
          · have : z = ⟨F_old + 3, by wr_omega⟩ := Fin.ext h; rw [this, hto_3, hinv_0]
      right_inv := fun z => by
        rcases P.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · rw [hinv_old, hto_old _ w.2]
        · rw [hinv_0, hto_3]
        · rw [hinv_1, hto_0]
        · rw [hinv_2, hto_2]
        · rw [hinv_3, hto_1] }
  have ht1_x : P.toMap.t1 x = ⟨2 * d + 1, by dsimp [toMap]; wr_omega⟩ := by
    apply Fin.ext
    have h := congrArg Fin.val (P.toMap_t1_even hP (P.nextDart d) (P.nextDart_lt hP hd))
    dsimp only [x] at h ⊢
    rw [h, P.prevDart_nextDart hP hd]
  refine ⟨eqv, ?_, ?_, ?_⟩
  · intro z
    change toFun (P'.toMap.t0 z) = P.toMap.extT0 (toFun z)
    by_cases hz : z.1 < F_old
    · have htw : twin (z.1 / 2) < 2 * P.m := twin_lt (by dsimp [F_old, toMap] at hz; wr_omega)
      have hlt : (P'.toMap.t0 z).1 < F_old := by dsimp [toMap, F_old]; wr_omega
      rw [hto_old _ hlt, hto_old _ hz, Map.extT0_old]
      ext; dsimp [Map.oldFlag, toMap]
    · have hcases : z.1 = F_old ∨ z.1 = F_old + 1 ∨ z.1 = F_old + 2 ∨ z.1 = F_old + 3 := by wr_omega
      have htw0 : twin p0 = p1 := by unfold twin; dsimp only [p0, p1]; split_ifs <;> wr_omega
      have htw1 : twin p1 = p0 := by unfold twin; dsimp only [p0, p1]; split_ifs <;> wr_omega
      rcases hcases with h0 | h1 | h2 | h3
      · have hz' : z = ⟨2 * p0, by dsimp [P', addLoopAfter, toMap, p0]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0] at h0 ⊢; wr_omega)
        rw [hz', P'.toMap_t0_even p0 (by dsimp [P', addLoopAfter, p0]; wr_omega)]; simp only [htw0]
        have heq1 : (⟨2 * p0, by dsimp [P', addLoopAfter, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
        have heq2 : (⟨2 * p1 + 1, by dsimp [P', addLoopAfter, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 3, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
        rw [heq1, heq2, hto_0, hto_3, Map.extT0_new1]
      · have hz' : z = ⟨2 * p0 + 1, by dsimp [P', addLoopAfter, toMap, p0]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0] at h1 ⊢; wr_omega)
        rw [hz', P'.toMap_t0_odd p0 (by dsimp [P', addLoopAfter, p0]; wr_omega)]; simp only [htw0]
        have heq1 : (⟨2 * p0 + 1, by dsimp [P', addLoopAfter, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 1, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
        have heq2 : (⟨2 * p1, by dsimp [P', addLoopAfter, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 2, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
        rw [heq1, heq2, hto_1, hto_2, Map.extT0_new3]
      · have hz' : z = ⟨2 * p1, by dsimp [P', addLoopAfter, toMap, p1]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1] at h2 ⊢; wr_omega)
        rw [hz', P'.toMap_t0_even p1 (by dsimp [P', addLoopAfter, p1]; wr_omega)]; simp only [htw1]
        have heq1 : (⟨2 * p1, by dsimp [P', addLoopAfter, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 2, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
        have heq2 : (⟨2 * p0 + 1, by dsimp [P', addLoopAfter, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 1, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
        rw [heq1, heq2, hto_2, hto_1, Map.extT0_new2]
      · have hz' : z = ⟨2 * p1 + 1, by dsimp [P', addLoopAfter, toMap, p1]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1] at h3 ⊢; wr_omega)
        rw [hz', P'.toMap_t0_odd p1 (by dsimp [P', addLoopAfter, p1]; wr_omega)]; simp only [htw1]
        have heq1 : (⟨2 * p1 + 1, by dsimp [P', addLoopAfter, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 3, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
        have heq2 : (⟨2 * p0, by dsimp [P', addLoopAfter, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
        rw [heq1, heq2, hto_3, hto_0, Map.extT0_new0]
  · intro z
    change toFun (P'.toMap.t1 z) = (P.toMap.addLoop x).t1 (toFun z)
    by_cases hz : z.1 < F_old
    · wr_set z0 : Fin P.toMap.F := ⟨z.1, hz⟩
      have hzd : z.1 / 2 < 2 * P.m := by dsimp [F_old, toMap] at hz; wr_omega
      have hto_z : toFun z = P.toMap.oldFlag z0 := hto_old z hz
      rw [hto_z]
      by_cases h1 : z0 = x
      · have hz_eq : z = ⟨2 * P.nextDart d, by dsimp [P', addLoopAfter, toMap]; have := P.nextDart_lt hP hd; wr_omega⟩ :=
          Fin.ext (by have := congrArg Fin.val h1; simpa [z0, x] using this)
        conv_lhs => rw [hz_eq]
        rw [P'.toMap_t1_even hP' _ (by dsimp [P', addLoopAfter]; have := P.nextDart_lt hP hd; wr_omega), h1]
        simp only [hpr_nx_d]
        have heq : (⟨2 * p1 + 1, by dsimp [P', addLoopAfter, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 3, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
        rw [heq, hto_3]; simp [Map.oldFlag, x.2]
      · by_cases h2 : z0 = P.toMap.t1 x
        · have hz_eq : z = ⟨2 * d + 1, by dsimp [P', addLoopAfter, toMap]; wr_omega⟩ :=
            Fin.ext (by have := congrArg Fin.val (h2.trans ht1_x); simpa [z0] using this)
          conv_lhs => rw [hz_eq]
          rw [P'.toMap_t1_odd hP' _ (by dsimp [P', addLoopAfter]; wr_omega), h2]; simp only [hnx_d]
          have heq : (⟨2 * p0, by dsimp [P', addLoopAfter, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old, by wr_omega⟩ :=
            Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
          rw [heq, hto_0]; simp [Map.oldFlag, (P.toMap.t1 x).2, (hCl.2.2.1 x).2.1]
        · have hrhs : (P.toMap.addLoop x).t1 (P.toMap.oldFlag z0) = P.toMap.oldFlag (P.toMap.t1 z0) := by
            simp [Map.addLoop, Map.oldFlag, z0.2, h1, h2]
          rw [hrhs]
          rcases Nat.mod_two_eq_zero_or_one z.1 with hm | hm
          · have hz_eq : z = ⟨2 * (z.1 / 2), by dsimp [P', addLoopAfter, toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
            have hz0_eq : z0 = ⟨2 * (z.1 / 2), by dsimp [toMap]; wr_omega⟩ := Fin.ext (by dsimp [z0]; wr_omega)
            have hne_nx : z.1 / 2 ≠ P.nextDart d := fun h => h1 (Fin.ext (by dsimp [z0, x]; wr_omega))
            rw [hz_eq, P'.toMap_t1_even hP' _ (by dsimp [P', addLoopAfter]; wr_omega),
              hz0_eq, P.toMap_t1_even hP _ hzd]
            simp only [hpr_other _ hzd hne_nx]
            rw [hto_old _ (by have := P.prevDart_lt hP hzd; dsimp [F_old, toMap]; wr_omega)]
          · have hz_eq : z = ⟨2 * (z.1 / 2) + 1, by dsimp [P', addLoopAfter, toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
            have hz0_eq : z0 = ⟨2 * (z.1 / 2) + 1, by dsimp [toMap]; wr_omega⟩ := Fin.ext (by dsimp [z0]; wr_omega)
            have hne_d : z.1 / 2 ≠ d := fun h => h2 (Fin.ext (by
              have := congrArg Fin.val ht1_x; dsimp [z0] at *; wr_omega))
            rw [hz_eq, P'.toMap_t1_odd hP' _ (by dsimp [P', addLoopAfter]; wr_omega),
              hz0_eq, P.toMap_t1_odd hP _ hzd]
            simp only [hnx_other _ hzd hne_d]
            rw [hto_old _ (by have := P.nextDart_lt hP hzd; dsimp [F_old, toMap]; wr_omega)]
    · have hcases : z.1 = F_old ∨ z.1 = F_old + 1 ∨ z.1 = F_old + 2 ∨ z.1 = F_old + 3 := by wr_omega
      rcases hcases with h0 | h1 | h2 | h3
      · have hz' : z = ⟨2 * p0, by dsimp [P', addLoopAfter, toMap, p0]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0] at h0 ⊢; wr_omega)
        rw [hz', P'.toMap_t1_even hP' p0 (by dsimp [P', addLoopAfter, p0]; wr_omega)]; simp only [hpr_p0]
        have heq : (⟨2 * p0, by dsimp [P', addLoopAfter, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
        rw [heq, hto_0]
        simp only [Map.newFlag1, show ¬ P.toMap.F + 1 < P.toMap.F by wr_omega,
          ↓reduceDIte, show P.toMap.F + 1 ≠ P.toMap.F by wr_omega, ↓reduceIte, ht1_x]
        rw [hto_old _ (by dsimp [F_old, toMap]; wr_omega)]
      · have hz' : z = ⟨2 * p0 + 1, by dsimp [P', addLoopAfter, toMap, p0]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0] at h1 ⊢; wr_omega)
        rw [hz', P'.toMap_t1_odd hP' p0 (by dsimp [P', addLoopAfter, p0]; wr_omega)]; simp only [hnx_p0]
        have heq1 : (⟨2 * p0 + 1, by dsimp [P', addLoopAfter, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 1, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
        have heq2 : (⟨2 * p1, by dsimp [P', addLoopAfter, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 2, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
        rw [heq1, heq2, hto_1, hto_2]
        simp [Map.newFlag3, Map.newFlag2]
      · have hz' : z = ⟨2 * p1, by dsimp [P', addLoopAfter, toMap, p1]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1] at h2 ⊢; wr_omega)
        rw [hz', P'.toMap_t1_even hP' p1 (by dsimp [P', addLoopAfter, p1]; wr_omega)]; simp only [hpr_p1]
        have heq1 : (⟨2 * p1, by dsimp [P', addLoopAfter, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 2, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
        have heq2 : (⟨2 * p0 + 1, by dsimp [P', addLoopAfter, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 1, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
        rw [heq1, heq2, hto_2, hto_1]
        simp [Map.newFlag2, Map.newFlag3]
      · have hz' : z = ⟨2 * p1 + 1, by dsimp [P', addLoopAfter, toMap, p1]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1] at h3 ⊢; wr_omega)
        rw [hz', P'.toMap_t1_odd hP' p1 (by dsimp [P', addLoopAfter, p1]; wr_omega)]; simp only [hnx_p1]
        have heq : (⟨2 * p1 + 1, by dsimp [P', addLoopAfter, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 3, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
        rw [heq, hto_3]
        simp only [Map.newFlag0, show ¬ P.toMap.F < P.toMap.F by wr_omega,
          ↓reduceDIte, ↓reduceIte]
        rw [hto_old _ (by have := P.nextDart_lt hP hd; dsimp [F_old, toMap]; wr_omega)]
  · intro z
    change toFun (P'.toMap.t2 z) = P.toMap.extT2 (toFun z)
    by_cases hz : z.1 < F_old
    · have hlt : (P'.toMap.t2 z).1 < F_old := by dsimp [toMap, F_old] at hz ⊢; wr_omega
      rw [hto_old _ hlt, hto_old _ hz, Map.extT2_old]
      ext; dsimp [Map.oldFlag, toMap]
    · have hcases : z.1 = F_old ∨ z.1 = F_old + 1 ∨ z.1 = F_old + 2 ∨ z.1 = F_old + 3 := by wr_omega
      rcases hcases with h0 | h1 | h2 | h3
      · have hz' : z = ⟨2 * p0, by dsimp [P', addLoopAfter, toMap, p0]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0] at h0 ⊢; wr_omega)
        rw [hz', P'.toMap_t2_even p0 (by dsimp [P', addLoopAfter, p0]; wr_omega)]
        have heq1 : (⟨2 * p0, by dsimp [P', addLoopAfter, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
        have heq2 : (⟨2 * p0 + 1, by dsimp [P', addLoopAfter, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 1, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
        rw [heq1, heq2, hto_0, hto_1, Map.extT2_new1]
      · have hz' : z = ⟨2 * p0 + 1, by dsimp [P', addLoopAfter, toMap, p0]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0] at h1 ⊢; wr_omega)
        rw [hz', P'.toMap_t2_odd p0 (by dsimp [P', addLoopAfter, p0]; wr_omega)]
        have heq1 : (⟨2 * p0 + 1, by dsimp [P', addLoopAfter, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 1, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
        have heq2 : (⟨2 * p0, by dsimp [P', addLoopAfter, toMap, p0]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p0]; wr_omega)
        rw [heq1, heq2, hto_1, hto_0, Map.extT2_new3]
      · have hz' : z = ⟨2 * p1, by dsimp [P', addLoopAfter, toMap, p1]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1] at h2 ⊢; wr_omega)
        rw [hz', P'.toMap_t2_even p1 (by dsimp [P', addLoopAfter, p1]; wr_omega)]
        have heq1 : (⟨2 * p1, by dsimp [P', addLoopAfter, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 2, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
        have heq2 : (⟨2 * p1 + 1, by dsimp [P', addLoopAfter, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 3, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
        rw [heq1, heq2, hto_2, hto_3, Map.extT2_new2]
      · have hz' : z = ⟨2 * p1 + 1, by dsimp [P', addLoopAfter, toMap, p1]; wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1] at h3 ⊢; wr_omega)
        rw [hz', P'.toMap_t2_odd p1 (by dsimp [P', addLoopAfter, p1]; wr_omega)]
        have heq1 : (⟨2 * p1 + 1, by dsimp [P', addLoopAfter, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 3, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
        have heq2 : (⟨2 * p1, by dsimp [P', addLoopAfter, toMap, p1]; wr_omega⟩ : Fin P'.toMap.F) = ⟨F_old + 2, by wr_omega⟩ :=
          Fin.ext (by dsimp [F_old, toMap, p1]; wr_omega)
        rw [heq1, heq2, hto_3, hto_2, Map.extT2_new0]

private theorem addLoopAfter_iso_eval {P : PosRot} (hP : P.IsValid) (hCl : P.toMap.IsClosed)
    {d : ℕ} (hd : d < 2 * P.m) :
    let iso := P.addLoopAfter_iso hP hCl hd
    (iso.equiv ⟨2 * (2 * P.m + 1), by dsimp [addLoopAfter, toMap]; wr_omega⟩ = P.toMap.newFlag2) ∧
    (∀ z : Fin P.toMap.F,
      iso.equiv ⟨z.1, by have := z.2; dsimp [addLoopAfter, toMap] at *; wr_omega⟩ = P.toMap.oldFlag z) := by
  refine ⟨?_, fun z => ?_⟩
  · change (if h : 2 * (2 * P.m + 1) < P.toMap.F then _ else _) = P.toMap.newFlag2
    have hF : P.toMap.F = 4 * P.m := rfl
    have hval : 2 * (2 * P.m + 1) = 4 * P.m + 2 := by wr_omega
    simp only [hF, hval, show ¬ 4 * P.m + 2 < 4 * P.m by wr_omega, ↓reduceDIte,
      show 4 * P.m + 2 ≠ 4 * P.m by wr_omega,
      show 4 * P.m + 2 ≠ 4 * P.m + 1 by wr_omega, ↓reduceIte]
  · change (if h : z.1 < P.toMap.F then _ else _) = P.toMap.oldFlag z
    simp [z.2]

public section

/-- `PosRot.addLoopAfter` preserves `IsValid`, `IsClosed`, and `eulerChar`. -/
theorem addLoopAfter_sphere {P : PosRot} (hP : P.IsValid) (hCl : P.toMap.IsClosed) {d : ℕ}
    (hd : d < 2 * P.m) :
    (P.addLoopAfter d).IsValid ∧
    (P.addLoopAfter d).toMap.IsClosed ∧
    (P.addLoopAfter d).toMap.eulerChar = P.toMap.eulerChar := by
  have iso := P.addLoopAfter_iso hP hCl hd
  exact ⟨P.addLoopAfter_isValid hP hd,
    iso.isClosed_iff.mpr (Map.addLoop_isClosed hCl _),
    iso.eulerChar_eq.trans (Map.eulerChar_addLoop hCl _)⟩

/-- Exact face behavior of `PosRot.addLoopAfter`:
* the new monogon at flag `4 * P.m + 2` (`(2 * P.m + 1, false)`) is fixed by `faceStep`, has
  `faceLength = 1`, and has `origin = P.origin d`,
* every old face not containing `(twin d, false)` is completely untouched (`faceStep`,
  `faceLength`, `SameFace`) and disjoint from the new monogon. -/
theorem addLoopAfter_faces {P : PosRot} (hP : P.IsValid) (hCl : P.toMap.IsClosed) {d : ℕ}
    (hd : d < 2 * P.m) :
    let P' := P.addLoopAfter d
    let p1 := 2 * P.m + 1
    let fMono : Fin P'.toMap.F := ⟨2 * p1, by dsimp [P', addLoopAfter, toMap, p1]; wr_omega⟩
    let emb : Fin P.toMap.F → Fin P'.toMap.F := fun z => ⟨z.1, by have := z.2; dsimp [P', addLoopAfter, toMap] at *; wr_omega⟩
    P'.origin p1 = P.origin d ∧
    P'.toMap.faceStep fMono = fMono ∧
    P'.toMap.faceLength fMono = 1 ∧
    (∀ f : Fin P.toMap.F,
      ¬ P.toMap.SameFace ⟨2 * twin d, by dsimp [toMap]; have := twin_lt hd; wr_omega⟩ f →
      (∀ k, P'.toMap.faceStep^[k] (emb f) = emb (P.toMap.faceStep^[k] f)) ∧
      P'.toMap.faceLength (emb f) = P.toMap.faceLength f ∧
      ¬ P'.toMap.SameFace fMono (emb f) ∧
      ∀ g : Fin P.toMap.F, P'.toMap.SameFace (emb f) (emb g) ↔ P.toMap.SameFace f g) := by
  intro P' p1 fMono emb
  have hP' := P.addLoopAfter_isValid hP hd
  have hCl' := (P.addLoopAfter_sphere hP hCl hd).2.1
  let x : Fin P.toMap.F := ⟨2 * P.nextDart d, by dsimp [toMap]; have := P.nextDart_lt hP hd; wr_omega⟩
  let iso : Map.Iso P'.toMap (P.toMap.addLoop x) := P.addLoopAfter_iso hP hCl hd
  have hMono_iso : iso.equiv fMono = P.toMap.newFlag2 := (P.addLoopAfter_iso_eval hP hCl hd).1
  have hemb_iso : ∀ z : Fin P.toMap.F, iso.equiv (emb z) = P.toMap.oldFlag z :=
    (P.addLoopAfter_iso_eval hP hCl hd).2
  have horig_p1 : P'.origin p1 = P.origin d := P.addLoopAfter_origin_p1 hP d
  have hsf_x_tw : P.toMap.SameFace ⟨2 * twin d, by dsimp [toMap]; have := twin_lt hd; wr_omega⟩ x := by
    have hf : P.toMap.faceStep ⟨2 * twin d, by dsimp [toMap]; have := twin_lt hd; wr_omega⟩ = x := by
      simpa [x, twin_invol] using P.toMap_faceStep_even hP (twin d) (twin_lt hd)
    rw [← hf]; exact P.toMap.sameFace_faceStep _
  have hmono_fix : P'.toMap.faceStep fMono = fMono := by
    apply iso.equiv.injective
    rw [iso.map_faceStep, hMono_iso]
    change (P.toMap.addLoop x).t1 (P.toMap.extT0 P.toMap.newFlag2) = P.toMap.newFlag2
    rw [Map.extT0_new2]
    simp [Map.addLoop, Map.newFlag3, Map.newFlag2]
  have hmono_len : P'.toMap.faceLength fMono = 1 := by
    have hper : Function.IsPeriodicPt P'.toMap.faceStep 1 fMono := hmono_fix
    have hle := hper.minimalPeriod_le (by decide : 0 < 1)
    have hpos := hCl'.faceLength_pos fMono
    unfold Map.faceLength at hpos ⊢
    dsimp only [P'] at hle ⊢
    wr_omega
  have hstep_any : ∀ (z : Fin P.toMap.F), ¬ P.toMap.SameFace x z →
      ∀ k, P'.toMap.faceStep^[k] (emb z) = emb (P.toMap.faceStep^[k] z) := by
    intro z hnz k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      apply iso.equiv.injective
      rw [iso.map_faceStep, hemb_iso, hemb_iso]
      wr_set w := P.toMap.faceStep^[k] z
      have hsfw : ¬ P.toMap.SameFace x w := fun h =>
        hnz (h.trans (P.toMap.sameFace_faceStep_iterate z k).symm)
      have hne1 : P.toMap.t0 w ≠ x := fun h => hsfw (h ▸ (P.toMap.sameFace_t0 w).symm)
      have hne2 : P.toMap.t0 w ≠ P.toMap.t1 x := fun h =>
        hsfw ((P.toMap.sameFace_t1 x).trans (h ▸ (P.toMap.sameFace_t0 w).symm))
      change (P.toMap.addLoop x).t1 (P.toMap.extT0 (P.toMap.oldFlag w)) = P.toMap.oldFlag (P.toMap.t1 (P.toMap.t0 w))
      rw [Map.extT0_old]
      simp [Map.addLoop, Map.oldFlag, (P.toMap.t0 w).2, hne1, hne2]
  refine ⟨horig_p1, hmono_fix, hmono_len, fun f hnf => ?_⟩
  have hnfx : ¬ P.toMap.SameFace x f := fun h => hnf (hsf_x_tw.trans h)
  have hstep_k : ∀ k, P'.toMap.faceStep^[k] (emb f) = emb (P.toMap.faceStep^[k] f) := hstep_any f hnfx
  have hfl : P'.toMap.faceLength (emb f) = P.toMap.faceLength f := by
    unfold Map.faceLength
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro k
    change P'.toMap.faceStep^[k] (emb f) = emb f ↔ P.toMap.faceStep^[k] f = f
    rw [hstep_k k]
    constructor
    · intro h; exact Fin.ext (by simpa [emb] using congrArg Fin.val h)
    · intro h; rw [h]
  have hnsf_mono : ¬ P'.toMap.SameFace fMono (emb f) := by
    intro hsf
    have hsf' : (P.toMap.addLoop x).SameFace P.toMap.newFlag2 (P.toMap.oldFlag f) := by
      rw [← hMono_iso, ← hemb_iso]; exact iso.sameFace_iff.mp hsf
    have hCl_al := Map.addLoop_isClosed (x := x) hCl
    have hfix2 : (P.toMap.addLoop x).faceStep P.toMap.newFlag2 = P.toMap.newFlag2 := by
      rw [← hMono_iso, ← iso.map_faceStep, hmono_fix]
    have hiter2 : ∀ k, (P.toMap.addLoop x).faceStep^[k] P.toMap.newFlag2 = P.toMap.newFlag2 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, hfix2]
    have ht0_2 : (P.toMap.addLoop x).t0 P.toMap.newFlag2 = P.toMap.newFlag3 := Map.extT0_new2 _
    have hfix3 : (P.toMap.addLoop x).faceStep P.toMap.newFlag3 = P.toMap.newFlag3 := by
      change (P.toMap.addLoop x).t1 (P.toMap.extT0 P.toMap.newFlag3) = P.toMap.newFlag3
      rw [Map.extT0_new3]; simp [Map.addLoop, Map.newFlag2, Map.newFlag3]
    have hiter3 : ∀ k, (P.toMap.addLoop x).faceStep^[k] P.toMap.newFlag3 = P.toMap.newFlag3 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, hfix3]
    rcases (hCl_al.sameFace_iff_orbits).mp hsf' with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hiter2 k] at hk; exact P.toMap.oldFlag_ne_newFlag2 f hk.symm
    · rw [ht0_2, hiter3 k] at hk; exact P.toMap.oldFlag_ne_newFlag3 f hk.symm
  have hsf_iff : ∀ g : Fin P.toMap.F, P'.toMap.SameFace (emb f) (emb g) ↔ P.toMap.SameFace f g := by
    intro g
    have ht0_emb : P'.toMap.t0 (emb f) = emb (P.toMap.t0 f) := by
      apply iso.equiv.injective
      rw [iso.map_t0, hemb_iso, hemb_iso]; exact P.toMap.extT0_old _
    have hnfx0 : ¬ P.toMap.SameFace x (P.toMap.t0 f) := fun h =>
      hnfx (h.trans (P.toMap.sameFace_t0 f).symm)
    have hstep_k0 := hstep_any (P.toMap.t0 f) hnfx0
    rw [hCl'.sameFace_iff_orbits, hCl.sameFace_iff_orbits]
    constructor
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · left; refine ⟨k, ?_⟩
        rw [hstep_k k] at hk; exact Fin.ext (by simpa [emb] using congrArg Fin.val hk)
      · right; refine ⟨k, ?_⟩
        change P'.toMap.faceStep^[k] (P'.toMap.t0 (emb f)) = emb g at hk
        rw [ht0_emb, hstep_k0 k] at hk
        exact Fin.ext (by simpa [emb] using congrArg Fin.val hk)
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · left; exact ⟨k, by rw [hstep_k k, hk]⟩
      · right; refine ⟨k, ?_⟩
        change P'.toMap.faceStep^[k] (P'.toMap.t0 (emb f)) = emb g
        rw [ht0_emb, hstep_k0 k, hk]
  exact ⟨hstep_k, hfl, hnsf_mono, hsf_iff⟩

end

end PosRot

end MinorDecomp

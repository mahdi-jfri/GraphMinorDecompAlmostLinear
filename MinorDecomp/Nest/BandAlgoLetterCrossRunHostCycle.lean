/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGluePiece
public import MinorDecomp.Nest.BandAlgoLetterCrossDet
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Two-Chord Cycle Builder (`BandAlgoLetterCrossRunHostCycle`)

Word-RAM procedure `lcRunHostTwoChordCycle` implementing `lcTwoChordCycleDet`
(`BandAlgoLetterCrossDet.lean`) in `O(len + |Φ1| + |Φ2| + 1)` time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wram

@[expose] public section

/-- Build the two-chord far-side cycle `lcTwoChordCycleDet M ⟨f, hf⟩ len s1 e1 s2 e2 Φ1 Φ2`
at `pCyc` using a scratch face-ring buffer `pRing` of length `len`, and return the side flag
`M.t2 (M.faceStep^[s2] f)`. -/
wram_def lcRunHostTwoChordCycle
    (pT0, pT1, pT2, f, len, s1, e1, s2, e2, pPhi1, l1, pPhi2, l2, pRing, pCyc) {
  cur := f
  for r in 0 .. len {
    mem[pRing + r] := cur
    a := mem[pT0 + cur]
    cur := mem[pT1 + a]
  }
  s12 := (e1 + len - s2) % len
  for d1 in 0 .. s12 {
    ix1 := (s2 + d1) % len
    z1 := mem[pRing + ix1]
    mem[pCyc + d1] := z1
  }
  off1 := pCyc + s12
  for k1 in 0 .. l1 {
    j1 := l1 - 1 - k1
    u1 := mem[pPhi1 + j1]
    t1 := mem[pT0 + u1]
    mem[off1 + k1] := t1
  }
  s21 := (e2 + len - s1) % len
  off2 := off1 + l1
  for d2 in 0 .. s21 {
    ix2 := (s1 + d2) % len
    z2 := mem[pRing + ix2]
    mem[off2 + d2] := z2
  }
  off3 := off2 + s21
  for k2 in 0 .. l2 {
    j2 := l2 - 1 - k2
    u2 := mem[pPhi2 + j2]
    t2 := mem[pT0 + u2]
    mem[off3 + k2] := t2
  }
  zf := mem[pRing + s2]
  fSide := mem[pT2 + zf]
  return fSide
}

/-- Input of `lcRunHostTwoChordCycle`. -/
structure LcRunHostTwoChordIn where
  M : NodeMap
  f : ℕ
  hf : f < M.F
  len : ℕ
  s1 : ℕ
  e1 : ℕ
  s2 : ℕ
  e2 : ℕ
  Φ1 : List ℕ
  Φ2 : List ℕ

/-- Specification of `lcRunHostTwoChordCycle`: writes `cyc.1.map Fin.val` to `pCyc` and returns
`cyc.2.1`, where `cyc = lcTwoChordCycleDet x.M ⟨x.f, x.hf⟩ x.len x.s1 x.e1 x.s2 x.e2 x.Φ1 x.Φ2`. -/
def lcRunHostTwoChordCycleSpec (w : ℕ) : Spec LcRunHostTwoChordIn where
  pre := fun x args =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pPhi1 : ℕ) (pPhi2 : ℕ) (pRing : ℕ) (pCyc : ℕ),
      let s12 := (x.e1 + x.len - x.s2) % x.len
      let s21 := (x.e2 + x.len - x.s1) % x.len
      let cycLen := s12 + x.Φ1.length + s21 + x.Φ2.length
      ⌜args = [pT0, pT1, pT2, x.f, x.len, x.s1, x.e1, x.s2, x.e2,
               pPhi1, x.Φ1.length, pPhi2, x.Φ2.length, pRing, pCyc] ∧
        0 < x.len ∧ x.s1 < x.len ∧ x.e1 < x.len ∧ x.s2 < x.len ∧ x.e2 < x.len ∧
        (∀ z ∈ x.Φ1, z < x.M.F) ∧ (∀ z ∈ x.Φ2, z < x.M.F) ∧
        x.e1 + x.len < 2 ^ w ∧ x.e2 + x.len < 2 ^ w ∧
        x.s1 + x.len < 2 ^ w ∧ x.s2 + x.len < 2 ^ w ∧
        pT0 + x.M.F < 2 ^ w ∧ pT1 + x.M.F < 2 ^ w ∧ pT2 + x.M.F < 2 ^ w ∧
        pPhi1 + x.Φ1.length < 2 ^ w ∧ pPhi2 + x.Φ2.length < 2 ^ w ∧
        pRing + x.len < 2 ^ w ∧ pCyc + cycLen < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) *
      Assn.list pPhi1 x.Φ1 * Assn.list pPhi2 x.Φ2 *
      Assn.free pRing x.len * Assn.free pCyc cycLen
  post := fun x args ret =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pPhi1 : ℕ) (pPhi2 : ℕ) (pRing : ℕ) (pCyc : ℕ),
      let cyc := lcTwoChordCycleDet x.M ⟨x.f, x.hf⟩ x.len x.s1 x.e1 x.s2 x.e2 x.Φ1 x.Φ2
      ⌜args = [pT0, pT1, pT2, x.f, x.len, x.s1, x.e1, x.s2, x.e2,
               pPhi1, x.Φ1.length, pPhi2, x.Φ2.length, pRing, pCyc] ∧
        ret = cyc.2.1⌝ *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) *
      Assn.list pPhi1 x.Φ1 * Assn.list pPhi2 x.Φ2 *
      Assn.list pRing (lcFaceRing x.M.toMap ⟨x.f, x.hf⟩ x.len) *
      Assn.list pCyc (cyc.1.map Fin.val)

/-- Linear cost of `lcRunHostTwoChordCycle`: `O(len + |Φ1| + |Φ2| + 1)`. -/
def lcRunHostTwoChordCycleCost (len l1 l2 : ℕ) : ℕ :=
  250 * len + 85 * l1 + 85 * l2 + 250

end

private lemma mapT0Table_getElem_eq (M : Map) (z : ℕ) (hz : z < M.F) :
    (mapT0Table M)[z]'(by rw [mapT0Table_length]; exact hz) = (M.t0 ⟨z, hz⟩).1 := by
  simp [mapT0Table]

private lemma mapT1Table_getElem_eq (M : Map) (z : ℕ) (hz : z < M.F) :
    (mapT1Table M)[z]'(by rw [mapT1Table_length]; exact hz) = (M.t1 ⟨z, hz⟩).1 := by
  simp [mapT1Table]

private lemma mapT2Table_getElem_eq (M : Map) (z : ℕ) (hz : z < M.F) :
    (mapT2Table M)[z]'(by rw [mapT2Table_length]; exact hz) = (M.t2 ⟨z, hz⟩).1 := by
  simp [mapT2Table]

private lemma lcFlagsFin_map_val_of_lt (M : NodeMap) (Φ : List ℕ) (hΦ : ∀ z ∈ Φ, z < M.F) :
    (lcFlagsFin M Φ).map Fin.val = Φ := by
  induction Φ with
  | nil => simp [lcFlagsFin]
  | cons a tl ih =>
    have ha : a < M.F := hΦ a (by simp)
    have htl : ∀ z ∈ tl, z < M.F := fun z hz => hΦ z (by simp [hz])
    simp [lcFlagsFin, ha]; exact ih htl

private lemma lcFlagsFin_rev_t0_map_val (M : NodeMap) (Φ : List ℕ) (hΦ : ∀ z ∈ Φ, z < M.F) :
    (((lcFlagsFin M Φ).reverse.map M.t0).map Fin.val) =
      List.ofFn (fun k : Fin Φ.length =>
        (mapT0Table M.toMap).getD (Φ.getD (Φ.length - 1 - k.1) 0) 0) := by
  have h1 := lcFlagsFin_map_val_of_lt M Φ hΦ
  have hL : (lcFlagsFin M Φ).length = Φ.length := by
    have := congrArg List.length h1; simpa using this
  have hElem : ∀ i (hi : i < Φ.length),
      ((lcFlagsFin M Φ)[i]'(by wr_omega)).1 = Φ[i] := by
    intro i hi
    have := congrArg (fun l => l[i]?) h1
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (show i < (lcFlagsFin M Φ).length by wr_omega), Option.map_some,
      Option.some.injEq] at this
    exact this
  apply List.ext_getElem (by simp [hL])
  intro k hk1 hk2
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_ofFn]
  have hk : k < Φ.length := by simpa using hk2
  have hj : Φ.length - 1 - k < Φ.length := by wr_omega
  have he : ((lcFlagsFin M Φ)[(lcFlagsFin M Φ).length - 1 - k]'(by wr_omega)).1 =
      Φ[Φ.length - 1 - k] := by
    have hidx : (lcFlagsFin M Φ).length - 1 - k = Φ.length - 1 - k := by wr_omega
    simp only [hidx]
    exact hElem _ hj
  have hlt : Φ[Φ.length - 1 - k] < M.F := hΦ _ (List.getElem_mem hj)
  rw [List.getD_eq_getElem Φ 0 hj,
    List.getD_eq_getElem (mapT0Table M.toMap) 0 (by rw [mapT0Table_length]; exact hlt),
    mapT0Table_getElem_eq M.toMap _ hlt]
  congr 1; congr 1
  exact Fin.ext he

private lemma glue_tab_ofFn_getD (n : ℕ) (f : Fin n → ℕ) :
    glueTabPref n n (fun k => if hk : k < n then f ⟨k, hk⟩ else 0) = List.ofFn f := by
  rw [glueTabPref_self]
  apply List.ext_getElem (by simp [tab])
  intro i hi1 hi2
  have hi : i < n := by simpa using hi2
  simp [tab, hi]

set_option maxHeartbeats 4000000 in
public theorem lcRunHostTwoChordCycle_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcRunHostTwoChordCycle) :
    Meets w p fn ((lcRunHostTwoChordCycleSpec w).withCost fun x _ =>
      lcRunHostTwoChordCycleCost x.len x.Φ1.length x.Φ2.length) := by
  sep_enter x with hlen hs1 he1 hs2 he2 hΦ1 hΦ2 he1w he2w hs1w hs2w hp0 hp1 hp2 hpP1 hpP2 hpR hpC hw
  rcases x with ⟨M, f, hf, len, s1, e1, s2, e2, Φ1, Φ2⟩
  dsimp only [lcRunHostTwoChordCycleCost] at *
  wr_set f0 : Fin M.F := ⟨f, hf⟩
  wr_set ring := lcFaceRing M.toMap f0 len with hring
  wr_set s12 := (e1 + len - s2) % len with hs12
  wr_set s21 := (e2 + len - s1) % len with hs21
  have hs12_lt : s12 < len := Nat.mod_lt _ hlen
  have hs21_lt : s21 < len := Nat.mod_lt _ hlen
  have hringL : ring.length = len := lcFaceRing_length M.toMap f0 len
  have hT0L : (mapT0Table M.toMap).length = M.F := mapT0Table_length M.toMap
  have hT1L : (mapT1Table M.toMap).length = M.F := mapT1Table_length M.toMap
  have hT2L : (mapT2Table M.toMap).length = M.F := mapT2Table_length M.toMap
  -- Split `Assn.free pCyc (s12 + Φ1.length + s21 + Φ2.length)` into 4 contiguous segments
  sep_apply (show Assn.free pCyc (s12 + Φ1.length + s21 + Φ2.length) =
      Assn.free pCyc s12 * Assn.free (pCyc + s12) Φ1.length *
      Assn.free (pCyc + s12 + Φ1.length) s21 *
      Assn.free (pCyc + s12 + Φ1.length + s21) Φ2.length by
    simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate, Nat.add_assoc]
    ac_rfl)
  let gr : ℕ → ℕ := fun r => ring.getD r 0
  sep_apply (show Assn.free pRing len = Assn.list pRing (glueTabPref len 0 gr) by
    rw [glueTabPref_zero]; rfl)
  -- Loop 1: build `ring`
  sep_step
  sep_for (fun r (st : ℕ) =>
    ⟨[pT0, pT1, pT2, f, len, s1, e1, s2, e2, pPhi1, Φ1.length, pPhi2, Φ2.length, pRing, pCyc,
      (M.toMap.faceStep^[r] f0).1, r, st,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     r ≤ len, 55 * (len - r) + 170 * len + 85 * Φ1.length + 85 * Φ2.length + 220,
     [Assn.list pT0 (mapT0Table M.toMap), Assn.list pT1 (mapT1Table M.toMap),
      Assn.list pT2 (mapT2Table M.toMap), Assn.list pPhi1 Φ1, Assn.list pPhi2 Φ2,
      Assn.list pRing (glueTabPref len r gr),
      Assn.free pCyc s12, Assn.free (pCyc + s12) Φ1.length,
      Assn.free (pCyc + s12 + Φ1.length) s21,
      Assn.free (pCyc + s12 + Φ1.length + s21) Φ2.length]⟩) with a0
  · have hr : r < len := by wr_omega
    have hPL := glueTabPref_length gr (le_of_lt hr)
    have hcur_lt : (M.toMap.faceStep^[r] f0).1 < M.F := (M.toMap.faceStep^[r] f0).2
    have hset := glueTabPref_set_of gr hr (v := (M.toMap.faceStep^[r] f0).1) (by
      show _ = ring.getD r 0
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact (lcFaceRing_getElem M.toMap f0 hr).symm)
    sep_step
    sep_step
    have ha' : a = (M.toMap.t0 (M.toMap.faceStep^[r] f0)).1 := by
      rw [ha, mapT0Table_getElem_eq M.toMap _ (by wr_omega)]
    subst ha'
    have halt : (M.toMap.t0 (M.toMap.faceStep^[r] f0)).1 < M.F :=
      (M.toMap.t0 (M.toMap.faceStep^[r] f0)).2
    have hnext : (mapT1Table M.toMap)[(M.toMap.t0 (M.toMap.faceStep^[r] f0)).1]'(by wr_omega) =
        (M.toMap.faceStep^[r + 1] f0).1 := by
      rw [mapT1Table_getElem_eq M.toMap _ (by wr_omega), Function.iterate_succ_apply']
      rfl
    sep_step
  · have hring_fin : glueTabPref len len gr = ring := by
      rw [glueTabPref_self, show len = ring.length from hringL.symm, glue_tab_getD]
    rw [hring_fin]
    -- Loop 2: `arc12`
    let g1 : ℕ → ℕ := fun d => (M.toMap.faceStep^[(s2 + d) % len] f0).1
    sep_apply (show Assn.free pCyc s12 = Assn.list pCyc (glueTabPref s12 0 g1) by
      rw [glueTabPref_zero]; rfl)
    sep_step
    sep_for (fun d1 (st : ℕ × ℕ) =>
      ⟨[pT0, pT1, pT2, f, len, s1, e1, s2, e2, pPhi1, Φ1.length, pPhi2, Φ2.length, pRing, pCyc,
        (M.toMap.faceStep^[len] f0).1, len, a0, s12, d1, st.1, st.2,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
       d1 ≤ s12, 65 * (s12 - d1) + 90 * len + 85 * Φ1.length + 85 * Φ2.length + 180,
       [Assn.list pT0 (mapT0Table M.toMap), Assn.list pT1 (mapT1Table M.toMap),
        Assn.list pT2 (mapT2Table M.toMap), Assn.list pPhi1 Φ1, Assn.list pPhi2 Φ2,
        Assn.list pRing ring, Assn.list pCyc (glueTabPref s12 d1 g1),
        Assn.free (pCyc + s12) Φ1.length,
        Assn.free (pCyc + s12 + Φ1.length) s21,
        Assn.free (pCyc + s12 + Φ1.length + s21) Φ2.length]⟩) with st1_0
    · have hd1 : d1 < s12 := by wr_omega
      have hPL := glueTabPref_length g1 (le_of_lt hd1)
      have hix_lt : (s2 + d1) % len < len := Nat.mod_lt _ hlen
      sep_step
      sep_step
      have hset := glueTabPref_set_of g1 hd1 (v := ring[(s2 + d1) % len]'(by wr_omega)) (by
        exact lcFaceRing_getElem M.toMap f0 hix_lt)
      sep_step
    · -- Loop 3: `rev1`
      let gr1 : ℕ → ℕ := fun k =>
        if hk : k < Φ1.length then
          (mapT0Table M.toMap).getD (Φ1.getD (Φ1.length - 1 - k) 0) 0
        else 0
      sep_apply (show Assn.free (pCyc + s12) Φ1.length =
          Assn.list (pCyc + s12) (glueTabPref Φ1.length 0 gr1) by
        rw [glueTabPref_zero]; rfl)
      sep_step
      sep_for (fun k1 (st : ℕ × ℕ × ℕ) =>
        ⟨[pT0, pT1, pT2, f, len, s1, e1, s2, e2, pPhi1, Φ1.length, pPhi2, Φ2.length, pRing, pCyc,
          (M.toMap.faceStep^[len] f0).1, len, a0, s12, s12, st1_0.1, st1_0.2, pCyc + s12,
          k1, st.1, st.2.1, st.2.2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
         k1 ≤ Φ1.length, 70 * (Φ1.length - k1) + 90 * len + 85 * Φ2.length + 140,
         [Assn.list pT0 (mapT0Table M.toMap), Assn.list pT1 (mapT1Table M.toMap),
          Assn.list pT2 (mapT2Table M.toMap), Assn.list pPhi1 Φ1, Assn.list pPhi2 Φ2,
          Assn.list pRing ring, Assn.list pCyc (glueTabPref s12 s12 g1),
          Assn.list (pCyc + s12) (glueTabPref Φ1.length k1 gr1),
          Assn.free (pCyc + s12 + Φ1.length) s21,
          Assn.free (pCyc + s12 + Φ1.length + s21) Φ2.length]⟩) with st2_0
      · have hk1 : k1 < Φ1.length := by wr_omega
        have hPL := glueTabPref_length gr1 (le_of_lt hk1)
        have hj1 : Φ1.length - 1 - k1 < Φ1.length := by wr_omega
        sep_step
        sep_step
        have hu1_lt : Φ1[j1]'(by wr_omega) < M.F := hΦ1 _ (List.getElem_mem _)
        sep_step
        have hset := glueTabPref_set_of gr1 hk1 (v := (mapT0Table M.toMap)[Φ1[j1]'(by wr_omega)]'(by wr_omega)) (by
          simp only [gr1, hk1, ↓reduceDIte]
          subst hj1_1
          rw [List.getD_eq_getElem Φ1 0 hj1,
            List.getD_eq_getElem (mapT0Table M.toMap) 0 (by wr_omega)])
        sep_step
      · -- Loop 4: `arc21`
        let g2 : ℕ → ℕ := fun d => (M.toMap.faceStep^[(s1 + d) % len] f0).1
        sep_apply (show Assn.free (pCyc + s12 + Φ1.length) s21 =
            Assn.list (pCyc + s12 + Φ1.length) (glueTabPref s21 0 g2) by
          rw [glueTabPref_zero]; rfl)
        sep_step
        sep_step
        sep_for (fun d2 (st : ℕ × ℕ) =>
          ⟨[pT0, pT1, pT2, f, len, s1, e1, s2, e2, pPhi1, Φ1.length, pPhi2, Φ2.length, pRing, pCyc,
            (M.toMap.faceStep^[len] f0).1, len, a0, s12, s12, st1_0.1, st1_0.2, pCyc + s12,
            Φ1.length, st2_0.1, st2_0.2.1, st2_0.2.2, s21, pCyc + s12 + Φ1.length,
            d2, st.1, st.2, 0, 0, 0, 0, 0, 0, 0],
           d2 ≤ s21, 65 * (s21 - d2) + 85 * Φ2.length + 100,
           [Assn.list pT0 (mapT0Table M.toMap), Assn.list pT1 (mapT1Table M.toMap),
            Assn.list pT2 (mapT2Table M.toMap), Assn.list pPhi1 Φ1, Assn.list pPhi2 Φ2,
            Assn.list pRing ring, Assn.list pCyc (glueTabPref s12 s12 g1),
            Assn.list (pCyc + s12) (glueTabPref Φ1.length Φ1.length gr1),
            Assn.list (pCyc + s12 + Φ1.length) (glueTabPref s21 d2 g2),
            Assn.free (pCyc + s12 + Φ1.length + s21) Φ2.length]⟩) with st3_0
        · have hd2 : d2 < s21 := by wr_omega
          have hPL := glueTabPref_length g2 (le_of_lt hd2)
          have hix_lt : (s1 + d2) % len < len := Nat.mod_lt _ hlen
          sep_step
          sep_step
          have hset := glueTabPref_set_of g2 hd2 (v := ring[(s1 + d2) % len]'(by wr_omega)) (by
            exact lcFaceRing_getElem M.toMap f0 hix_lt)
          sep_step
        · -- Loop 5: `rev2`
          let gr2 : ℕ → ℕ := fun k =>
            if hk : k < Φ2.length then
              (mapT0Table M.toMap).getD (Φ2.getD (Φ2.length - 1 - k) 0) 0
            else 0
          sep_apply (show Assn.free (pCyc + s12 + Φ1.length + s21) Φ2.length =
              Assn.list (pCyc + s12 + Φ1.length + s21) (glueTabPref Φ2.length 0 gr2) by
            rw [glueTabPref_zero]; rfl)
          sep_step
          sep_for (fun k2 (st : ℕ × ℕ × ℕ) =>
            ⟨[pT0, pT1, pT2, f, len, s1, e1, s2, e2, pPhi1, Φ1.length, pPhi2, Φ2.length, pRing, pCyc,
              (M.toMap.faceStep^[len] f0).1, len, a0, s12, s12, st1_0.1, st1_0.2, pCyc + s12,
              Φ1.length, st2_0.1, st2_0.2.1, st2_0.2.2, s21, pCyc + s12 + Φ1.length,
              s21, st3_0.1, st3_0.2, pCyc + s12 + Φ1.length + s21,
              k2, st.1, st.2.1, st.2.2, 0, 0],
             k2 ≤ Φ2.length, 70 * (Φ2.length - k2) + 55,
             [Assn.list pT0 (mapT0Table M.toMap), Assn.list pT1 (mapT1Table M.toMap),
              Assn.list pT2 (mapT2Table M.toMap), Assn.list pPhi1 Φ1, Assn.list pPhi2 Φ2,
              Assn.list pRing ring, Assn.list pCyc (glueTabPref s12 s12 g1),
              Assn.list (pCyc + s12) (glueTabPref Φ1.length Φ1.length gr1),
              Assn.list (pCyc + s12 + Φ1.length) (glueTabPref s21 s21 g2),
              Assn.list (pCyc + s12 + Φ1.length + s21) (glueTabPref Φ2.length k2 gr2)]⟩) with st4_0
          · have hk2 : k2 < Φ2.length := by wr_omega
            have hPL := glueTabPref_length gr2 (le_of_lt hk2)
            have hj2 : Φ2.length - 1 - k2 < Φ2.length := by wr_omega
            sep_step
            sep_step
            have hu2_lt : Φ2[j2]'(by wr_omega) < M.F := hΦ2 _ (List.getElem_mem _)
            sep_step
            have hset := glueTabPref_set_of gr2 hk2 (v := (mapT0Table M.toMap)[Φ2[j2]'(by wr_omega)]'(by wr_omega)) (by
              simp only [gr2, hk2, ↓reduceDIte]
              subst hj2_1
              rw [List.getD_eq_getElem Φ2 0 hj2,
                List.getD_eq_getElem (mapT0Table M.toMap) 0 (by wr_omega)])
            sep_step
          · -- Read `fSide = M.t2 (M.faceStep^[s2] f0)`
            sep_step
            rw [lcFaceRing_getElem M.toMap f0 hs2]
            have hzflt : (M.toMap.faceStep^[s2] f0).1 < M.F := (M.toMap.faceStep^[s2] f0).2
            sep_step
            have hfS' : fSide = (M.toMap.t2 (M.toMap.faceStep^[s2] f0)).1 := by
              rw [hfSide, mapT2Table_getElem_eq M.toMap _ hzflt]
            subst hfS'
            -- Stitch the 4 segments into `cyc.1.map Fin.val`
            have hseg1 : glueTabPref s12 s12 g1 =
                ((List.range s12).map fun d => M.faceStep^[(s2 + d) % len] f0).map Fin.val := by
              rw [glueTabPref_self]
              apply List.ext_getElem (by simp [tab])
              intro i hi1 _
              simp [tab, g1]
            have hseg2 : glueTabPref Φ1.length Φ1.length gr1 =
                (((lcFlagsFin M Φ1).reverse.map M.t0).map Fin.val) := by
              rw [lcFlagsFin_rev_t0_map_val M Φ1 hΦ1]
              exact glue_tab_ofFn_getD Φ1.length (fun k =>
                (mapT0Table M.toMap).getD (Φ1.getD (Φ1.length - 1 - k.1) 0) 0)
            have hseg3 : glueTabPref s21 s21 g2 =
                ((List.range s21).map fun d => M.faceStep^[(s1 + d) % len] f0).map Fin.val := by
              rw [glueTabPref_self]
              apply List.ext_getElem (by simp [tab])
              intro i hi1 _
              simp [tab, g2]
            have hseg4 : glueTabPref Φ2.length Φ2.length gr2 =
                (((lcFlagsFin M Φ2).reverse.map M.t0).map Fin.val) := by
              rw [lcFlagsFin_rev_t0_map_val M Φ2 hΦ2]
              exact glue_tab_ofFn_getD Φ2.length (fun k =>
                (mapT0Table M.toMap).getD (Φ2.getD (Φ2.length - 1 - k.1) 0) 0)
            have hcycEq :
                (lcTwoChordCycleDet M f0 len s1 e1 s2 e2 Φ1 Φ2).1.map Fin.val =
                  glueTabPref s12 s12 g1 ++ glueTabPref Φ1.length Φ1.length gr1 ++
                  glueTabPref s21 s21 g2 ++ glueTabPref Φ2.length Φ2.length gr2 := by
              rw [hseg1, hseg2, hseg3, hseg4]
              simp only [lcTwoChordCycleDet, List.map_append]
              rfl
            have hL1 : (glueTabPref s12 s12 g1).length = s12 := glueTabPref_length g1 le_rfl
            have hL2 : (glueTabPref Φ1.length Φ1.length gr1).length = Φ1.length :=
              glueTabPref_length gr1 le_rfl
            have hL3 : (glueTabPref s21 s21 g2).length = s21 := glueTabPref_length g2 le_rfl
            sep_apply (show
                Assn.list pCyc (glueTabPref s12 s12 g1) *
                Assn.list (pCyc + s12) (glueTabPref Φ1.length Φ1.length gr1) *
                Assn.list (pCyc + s12 + Φ1.length) (glueTabPref s21 s21 g2) *
                Assn.list (pCyc + s12 + Φ1.length + s21) (glueTabPref Φ2.length Φ2.length gr2) =
                Assn.list pCyc ((lcTwoChordCycleDet M f0 len s1 e1 s2 e2 Φ1 Φ2).1.map Fin.val) by
              rw [hcycEq, Assn.list_append, Assn.list_append, Assn.list_append]
              simp only [List.length_append, hL1, hL2, hL3, Nat.add_assoc])
            sep_run

end MinorDecomp

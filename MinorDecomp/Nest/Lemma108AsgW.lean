module

public import MinorDecomp.Nest.Lemma108SideCut
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The words of the assignment (a step of `splitEntry`)

The cuts of both sides give the assignment of the picture at level `2x` (`Cuts.isAssignment`): it
deletes `Z₂ = Z ∪ S_L ∪ S_R`, gives no side to the sets `A` of the cuts, and gives every other
vertex its side before the fans (`Cuts.side`). The children entry of Lemma 10.7 reads this
assignment as words, `encParts [Z₂l, sideWords n side]` (`PlanarChildrenIdx.asgEnc`).

* `l108AsgSide`: the side words from the masks of both sets `A` and the side words before the
  fans.
* `l108Asg`: the words of the assignment, with `Z₂l` the list of `Z` followed by both cuts.
* `Drawn.asgSide_eq`, `Drawn.asgZ_nodup`, `Drawn.asgZ_toFinset`: these words are those of the
  assignment of the cuts (`cutsOf`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## The side words -/

/-- The side words of the assignment: `0` on both masks, and the old side word elsewhere. -/
def l108AsgSideW (n : ℕ) (A0 A1 SW : List ℕ) : List ℕ :=
  List.ofFn fun v : Fin n => if A0.getD v 0 ≠ 0 ∨ A1.getD v 0 ≠ 0 then 0 else SW.getD v 0

theorem l108AsgSideW_length (n : ℕ) (A0 A1 SW : List ℕ) : (l108AsgSideW n A0 A1 SW).length = n := by
  simp [l108AsgSideW]

theorem l108AsgSideW_getElem (n : ℕ) (A0 A1 SW : List ℕ) {v : ℕ}
    (hv : v < (l108AsgSideW n A0 A1 SW).length) :
    (l108AsgSideW n A0 A1 SW)[v] =
      if A0.getD v 0 ≠ 0 ∨ A1.getD v 0 ≠ 0 then 0 else SW.getD v 0 := by
  simp [l108AsgSideW]

/-- Write the side words of the assignment at `dst`. -/
wram_def l108AsgSide (dA0, dA1, sw, n, dst) {
  for v in 0 .. n {
    a := mem[dA0 + v]
    b := mem[dA1 + v]
    s := mem[sw + v]
    if 0 < a {
      s := 0
    }
    if 0 < b {
      s := 0
    }
    mem[dst + v] := s
  }
  return 0
}

/-- `l108AsgSide` writes `l108AsgSideW` in a free block of `n` words. -/
def l108AsgSideSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (A0, A1, SW) args => ⨆ (dA0 : ℕ) (dA1 : ℕ) (sw : ℕ) (dst : ℕ),
    ⌜args = [dA0, dA1, sw, SW.length, dst] ∧ 1 < 2 ^ w ∧ A0.length = SW.length ∧
      A1.length = SW.length ∧ dst + SW.length < 2 ^ w⌝ *
    Assn.list dA0 A0 * Assn.list dA1 A1 * Assn.list sw SW * Assn.free dst SW.length
  post := fun (A0, A1, SW) args r => ⨆ (dA0 : ℕ) (dA1 : ℕ) (sw : ℕ) (dst : ℕ),
    ⌜args = [dA0, dA1, sw, SW.length, dst] ∧ r = 0⌝ *
    Assn.list dA0 A0 * Assn.list dA1 A1 * Assn.list sw SW *
    Assn.list dst (l108AsgSideW SW.length A0 A1 SW)

/-- `l108AsgSide` meets `l108AsgSideSpec` in time `50 n + 20`. -/
theorem l108AsgSide_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108AsgSide) :
    Meets w p f ((l108AsgSideSpec w).withCost fun x _ => 50 * x.2.2.length + 20) := by
  sep_enter ⟨A0, A1, SW⟩ with hw h0 h1 hdst
  have hWl := l108AsgSideW_length SW.length A0 A1 SW
  sep_apply (show Assn.free dst SW.length = Assn.list dst
      ((l108AsgSideW SW.length A0 A1 SW).take 0 ++ (List.replicate SW.length 0).drop 0) by
    simp [Assn.free])
  sep_for (fun v (st : ℕ × ℕ × ℕ) => ⟨[dA0, dA1, sw, SW.length, dst, v, st.1, st.2.1, st.2.2],
    v ≤ SW.length, 40 * (SW.length - v) + 5,
    [Assn.list dA0 A0, Assn.list dA1 A1, Assn.list sw SW,
      Assn.list dst ((l108AsgSideW SW.length A0 A1 SW).take v ++
        (List.replicate SW.length 0).drop v)]⟩) with ⟨a0, b0, s0⟩
  · have hll : ((l108AsgSideW SW.length A0 A1 SW).take v ++
        (List.replicate SW.length 0).drop v).length = SW.length := by simp [hWl]; wr_omega
    have hg := l108AsgSideW_getElem SW.length A0 A1 SW (v := v) (by wr_omega)
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
      List.getD_eq_getElem _ _ (by wr_omega)] at hg
    sep_run
    all_goals first
      | wr_omega
      | exact set_take_append_drop (by wr_omega) (by simp only [hWl, List.length_replicate, le_refl])
          (by rw [hg]; split_ifs <;> wr_omega)
  · sep_run

/-! ## The words of the assignment -/

/-- Two parts as words: the header, then the parts. -/
theorem l108_encParts2 (a b : List ℕ) :
    encParts [a, b] = [2, 4, 4 + a.length, 4 + a.length + b.length] ++ (a ++ b) := by
  simp [encParts, partStarts]

/-- The pieces of the words of the assignment, as one list. -/
theorem l108_asg_merge (dst : ℕ) (H Z S0 S1 W : List ℕ) (hH : H.length = 4) :
    Assn.list dst H * Assn.list (dst + 4) Z * Assn.list (dst + 4 + Z.length) S0 *
      Assn.list (dst + 4 + Z.length + S0.length) S1 *
      Assn.list (dst + 4 + (Z.length + S0.length + S1.length)) W =
    Assn.list dst (H ++ (Z ++ S0 ++ S1 ++ W)) := by
  rw [Assn.list_append, Assn.list_append, Assn.list_append, Assn.list_append, hH]
  simp only [List.length_append, mul_assoc]
  rw [show dst + 4 + (Z.length + S0.length) = dst + 4 + Z.length + S0.length by wr_omega,
    show dst + 4 + (Z.length + S0.length + S1.length) =
      dst + 4 + Z.length + S0.length + S1.length by wr_omega]

/-- Write the words of the assignment, `encParts [Zl ++ S0 ++ S1, l108AsgSideW n A0 A1 SW]`, at
`dst`, and return their number. -/
wram_def l108Asg (copyP sideP : ℕ) (zo, zl, so0, s0, so1, s1, dA0, dA1, sw, n, dst) {
  L := zl + s0 + s1
  mem[dst] := 2
  mem[dst + 1] := 4
  mem[dst + 2] := 4 + L
  mem[dst + 3] := 4 + L + n
  y := copyP(zo, dst + 4, zl)
  y := copyP(so0, dst + 4 + zl, s0)
  y := copyP(so1, dst + 4 + zl + s0, s1)
  y := sideP(dA0, dA1, sw, n, dst + 4 + L)
  return 4 + L + n
}

/-- The words of the assignment. -/
def l108AsgWords (Zl S0 S1 A0 A1 SW : List ℕ) : List ℕ :=
  encParts [Zl ++ S0 ++ S1, l108AsgSideW SW.length A0 A1 SW]

/-- `l108Asg` writes the words of the assignment in a free block. -/
def l108AsgSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (Zl, S0, S1, A0, A1, SW) args => ⨆ (zo : ℕ) (so0 : ℕ) (so1 : ℕ) (dA0 : ℕ)
      (dA1 : ℕ) (sw : ℕ) (dst : ℕ),
    ⌜args = [zo, Zl.length, so0, S0.length, so1, S1.length, dA0, dA1, sw, SW.length, dst] ∧
      3 < 2 ^ w ∧ A0.length = SW.length ∧ A1.length = SW.length ∧
      dst + (4 + (Zl.length + S0.length + S1.length) + SW.length) < 2 ^ w⌝ *
    Assn.list zo Zl * Assn.list so0 S0 * Assn.list so1 S1 * Assn.list dA0 A0 * Assn.list dA1 A1 *
    Assn.list sw SW * Assn.free dst (4 + (Zl.length + S0.length + S1.length) + SW.length)
  post := fun (Zl, S0, S1, A0, A1, SW) args r => ⨆ (zo : ℕ) (so0 : ℕ) (so1 : ℕ) (dA0 : ℕ)
      (dA1 : ℕ) (sw : ℕ) (dst : ℕ),
    ⌜args = [zo, Zl.length, so0, S0.length, so1, S1.length, dA0, dA1, sw, SW.length, dst] ∧
      r = (l108AsgWords Zl S0 S1 A0 A1 SW).length⌝ *
    Assn.list zo Zl * Assn.list so0 S0 * Assn.list so1 S1 * Assn.list dA0 A0 * Assn.list dA1 A1 *
    Assn.list sw SW * Assn.list dst (l108AsgWords Zl S0 S1 A0 A1 SW)

theorem l108AsgWords_length (Zl S0 S1 A0 A1 SW : List ℕ) :
    (l108AsgWords Zl S0 S1 A0 A1 SW).length =
      4 + (Zl.length + S0.length + S1.length) + SW.length := by
  rw [l108AsgWords, l108_encParts2]
  simp [l108AsgSideW_length]
  wr_omega

/-- `l108Asg` meets `l108AsgSpec` in time `20 (|Zl| + |S0| + |S1|) + 50 n + 200`. -/
theorem l108Asg_meets {w : ℕ} {p : Program} {f copyP sideP : ℕ}
    (hp : p.procs[f]? = some (l108Asg copyP sideP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hside : Meets w p sideP ((l108AsgSideSpec w).withCost fun x _ => 50 * x.2.2.length + 20)) :
    Meets w p f ((l108AsgSpec w).withCost fun x _ =>
      20 * (x.1.length + x.2.1.length + x.2.2.1.length) + 50 * x.2.2.2.2.2.length + 200) := by
  sep_enter ⟨Zl, S0, S1, A0, A1, SW⟩ with hw h0 h1 hdst
  rw [show 4 + (Zl.length + S0.length + S1.length) + SW.length =
    4 + (Zl.length + (S0.length + (S1.length + SW.length))) by wr_omega]
  rw [Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
  sep_apply (show Assn.free dst 4 = Assn.list dst (List.replicate 4 0) from rfl)
  sep_apply (show Assn.free (dst + 4) Zl.length =
    Assn.list (dst + 4) (List.replicate Zl.length 0) from rfl)
  sep_apply (show Assn.free (dst + 4 + Zl.length) S0.length =
    Assn.list (dst + 4 + Zl.length) (List.replicate S0.length 0) from rfl)
  sep_apply (show Assn.free (dst + 4 + Zl.length + S0.length) S1.length =
    Assn.list (dst + 4 + Zl.length + S0.length) (List.replicate S1.length 0) from rfl)
  sep_apply (show Assn.free (dst + 4 + Zl.length + S0.length + S1.length) SW.length =
    Assn.free (dst + 4 + (Zl.length + S0.length + S1.length)) SW.length by congr 1; wr_omega)
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step from (Zl, List.replicate Zl.length 0)
  sep_step from (S0, List.replicate S0.length 0)
  sep_step from (S1, List.replicate S1.length 0)
  sep_step from (A0, A1, SW)
  subst L
  sep_apply (show Assn.list dst (((((List.replicate 4 0).set 0 2).set 1 4).set 2
      (4 + (Zl.length + S0.length + S1.length))).set 3
        (4 + (Zl.length + S0.length + S1.length) + SW.length)) =
    Assn.list dst [2, 4, 4 + (Zl.length + S0.length + S1.length),
      4 + (Zl.length + S0.length + S1.length) + SW.length] from rfl)
  sep_apply (l108_asg_merge dst [2, 4, 4 + (Zl.length + S0.length + S1.length),
    4 + (Zl.length + S0.length + S1.length) + SW.length] Zl S0 S1
    (l108AsgSideW SW.length A0 A1 SW) rfl)
  sep_apply (show Assn.list dst ([2, 4, 4 + (Zl.length + S0.length + S1.length),
      4 + (Zl.length + S0.length + S1.length) + SW.length] ++
        (Zl ++ S0 ++ S1 ++ l108AsgSideW SW.length A0 A1 SW)) =
    Assn.list dst (l108AsgWords Zl S0 S1 A0 A1 SW) by
    rw [l108AsgWords, l108_encParts2, l108AsgSideW_length]
    simp [Nat.add_assoc])
  have hlen := l108AsgWords_length Zl S0 S1 A0 A1 SW
  sep_run

/-! ## The words are those of the assignment of the cuts -/

theorem l108_sideWords_length {k : ℕ} (N : ℕ) (side : ℕ → Option (Fin k)) :
    (sideWords N side).length = N := by
  simp [sideWords]

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}

namespace Drawn

variable {dr : I.Drawn D} {sp : dr.Sep} {sc : (c : Fin 2) → SideCut sp c}

/-- A vertex lies in a set `A` of the cuts exactly when one of the two masks is nonzero on it. -/
theorem asg_mem_A {A0 A1 : List ℕ} (h0 : (sc 0).A = l108Fin A0) (h1 : (sc 1).A = l108Fin A1)
    {v : ℕ} (hv0 : v < A0.length) (hv1 : v < A1.length) :
    (∃ o, v ∈ (cutsOf sc).A o) ↔ A0.getD v 0 ≠ 0 ∨ A1.getD v 0 ≠ 0 := by
  constructor
  · rintro ⟨o, ho⟩
    rcases op_cases o with rfl | rfl
    · have h : v ∈ (sc 0).A := ho
      rw [h0, mem_l108Fin] at h
      exact Or.inl h.2
    · have h : v ∈ (sc 1).A := ho
      rw [h1, mem_l108Fin] at h
      exact Or.inr h.2
  · rintro (h | h)
    · have hA : v ∈ (sc 0).A := by rw [h0, mem_l108Fin]; exact ⟨hv0, h⟩
      exact ⟨opL, hA⟩
    · have hA : v ∈ (sc 1).A := by rw [h1, mem_l108Fin]; exact ⟨hv1, h⟩
      exact ⟨opR, hA⟩

/-- The side words of `l108AsgSide` are those of the side of the cuts. -/
theorem asgSide_eq {A0 A1 : List ℕ} {n : ℕ} (hA0 : A0.length = n) (hA1 : A1.length = n)
    (h0 : (sc 0).A = l108Fin A0) (h1 : (sc 1).A = l108Fin A1) :
    l108AsgSideW n A0 A1 (sideWords n (preSide sp)) = sideWords n (cutsOf sc).side := by
  apply List.ext_getElem
  · rw [l108AsgSideW_length, l108_sideWords_length]
  intro v hv _
  have hvn : v < n := by rwa [l108AsgSideW_length] at hv
  simp only [l108AsgSideW, sideWords, List.getElem_ofFn]
  by_cases hA : ∃ o, v ∈ (cutsOf sc).A o
  · obtain ⟨o, ho⟩ := hA
    rw [(cutsOf sc).side_of_A ho,
      ite_eq_left ((asg_mem_A h0 h1 (by wr_omega) (by wr_omega)).mp ⟨o, ho⟩)]
  · rw [(cutsOf sc).side_of_not_A (fun o ho => hA ⟨o, ho⟩),
      ite_eq_right (fun h => hA ((asg_mem_A h0 h1 (by wr_omega) (by wr_omega)).mpr h)),
      List.getD_eq_getElem _ _ (by simpa using hvn)]
    simp

/-- The deleted list `Zl ++ S0 ++ S1` has no repeats: the cuts miss `Z`, and the cut of each
side lies on that side. -/
theorem asgZ_nodup {Zl S0 S1 : List ℕ} (hZl : Zl.Nodup) (hS0 : S0.Nodup) (hS1 : S1.Nodup)
    (hZ : ∀ v, v ∈ Zl ↔ v ∈ sp.Z) (e0 : (sc 0).S = S0.toFinset) (e1 : (sc 1).S = S1.toFinset) :
    (Zl ++ S0 ++ S1).Nodup := by
  have hHV : ∀ (c : Fin 2) (S : List ℕ), (sc c).S = S.toFinset → ∀ v ∈ S,
      v ∉ sp.Z ∧ preSide sp v = some (toOp c) := by
    intro c S hS v hv
    have hA := (sc c).A_HV v ((sc c).S_sub (by rw [hS]; exact List.mem_toFinset.mpr hv))
    exact ⟨hA.2.1, hA.2.2⟩
  refine List.Nodup.append (List.Nodup.append hZl hS0 ?_) hS1 ?_
  · intro v hv hv0
    exact (hHV 0 S0 e0 v hv0).1 ((hZ v).mp hv)
  · intro v hv hv1
    rcases List.mem_append.mp hv with hv | hv
    · exact (hHV 1 S1 e1 v hv1).1 ((hZ v).mp hv)
    · have a := (hHV 0 S0 e0 v hv).2
      have b := (hHV 1 S1 e1 v hv1).2
      rw [a] at b
      exact opL_ne_opR (Option.some_injective _ b)

/-- The deleted list `Zl ++ S0 ++ S1` lists the deleted set `Z₂` of the cuts. -/
theorem asgZ_toFinset {Zl S0 S1 : List ℕ} (hZ : ∀ v, v ∈ Zl ↔ v ∈ sp.Z)
    (e0 : (sc 0).S = S0.toFinset) (e1 : (sc 1).S = S1.toFinset) :
    (Zl ++ S0 ++ S1).toFinset = (cutsOf sc).Z₂ := by
  have f0 : (cutsOf sc).S opL = S0.toFinset := e0
  have f1 : (cutsOf sc).S opR = S1.toFinset := e1
  ext v
  rw [Cuts.Z₂, f0, f1]
  simp [hZ]

/-- The words written by `l108Asg` are those of the assignment of the cuts. -/
theorem asgWords_eq {Zl S0 S1 A0 A1 : List ℕ} (hA0 : A0.length = I.S.graph.n)
    (hA1 : A1.length = I.S.graph.n) (h0 : (sc 0).A = l108Fin A0) (h1 : (sc 1).A = l108Fin A1) :
    l108AsgWords Zl S0 S1 A0 A1 (sideWords I.S.graph.n (preSide sp)) =
      encParts [Zl ++ S0 ++ S1, sideWords I.S.graph.n (cutsOf sc).side] := by
  rw [l108AsgWords, l108_sideWords_length, asgSide_eq hA0 hA1 h0 h1]

end Drawn

end SplitInput

end

end MinorDecomp

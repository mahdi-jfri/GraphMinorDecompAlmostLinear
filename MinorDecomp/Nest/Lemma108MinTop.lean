module

public import MinorDecomp.Nest.Lemma108MinStep
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The growth of the fan cut, the program (a step of `splitEntry`)

The program `l108MinSide` runs the witness step of Lemma 10.8 on masks. It builds
the incidence lists of the graph, starts with the mask of `P = {z}`, and runs rounds of
`l108MinStep` (`Lemma108MinStep.lean`) until a round returns `0`.

Each round raises the lower bound of the cuts between `T` and `P` by one, and the bound stays at
most `k` (`L108MinInv.c_le`). So there are at most `k` rounds. Each round leaves the area of its
flow behind, so the tank must hold the incidence lists and `k` such areas (`l108MinRoom`).

Its spec is `l108MinSideSpec`. The output is the mask of the set `A` and the list of the cut `S`,
with `L108MinSideOut` (`Lemma108MinSide.lean`), the conclusion of `largestMinSourceSide`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The growth of the fan cut. The graph is at `g`, the masks of `V_H` and `T` at `mV` and `mT`.
The mask of the output set is written at `dst` and the cut at `so`. The scratch space starts at
`h`. -/
wram_def l108MinSide (incP fillP stepP : ℕ) (g, mV, mT, z, k, dst, so, h) {
  n := mem[g]
  m := mem[g + 1]
  r := incP(g, h)
  hc := h + n + 1 + (m + m) + (m + m)
  r := fillP(dst, n, 0)
  mem[dst + z] := 1
  d := 1
  while 0 < d {
    d := stepP(h, h + n + 1, h + n + 1 + (m + m), n, mT, dst, mV, k, hc, g, so)
    hc := hc + 14 * n + 5
  }
  return 0
}

/-- The input of the fan cut: the graph, the masks of `V_H` and `T`, the old words at `dst` and
at `so`, the vertex `z`, the order `k`, and the rest of the tank. -/
structure L108MinArg where
  /-- The graph. -/
  G : Graph
  /-- The mask of `V_H`. -/
  MV : List ℕ
  /-- The mask of the targets `T`. -/
  MT : List ℕ
  /-- The old words at the output mask. -/
  D : List ℕ
  /-- The old words at the output cut. -/
  SL : List ℕ
  /-- The first vertex `z`. -/
  z : ℕ
  /-- The order `k` of the cut. -/
  k : ℕ
  /-- The rest of the tank. -/
  r : ℕ

/-- The scratch space of the fan cut: the incidence lists, and the areas of `k` flows. -/
def l108MinRoom (n m k : ℕ) : ℕ := n + 1 + (m + m) + (m + m) + k * Flow.flowSpace n

/-- The time of one round of the loop. -/
def l108MinRoundCost (n m k : ℕ) : ℕ :=
  Flow.disjointPathsCost n m (k + 1) + 47 * n + 47 * k + 70 * m + 300

/-- The time of the fan cut. -/
def l108MinSideCost (a : L108MinArg) (_ : List ℕ) : ℕ :=
  Wram.incBuildCost a.G.n a.G.m + 14 * a.G.n + 100 + a.k * l108MinRoundCost a.G.n a.G.m a.k

/-- The spec of the fan cut. -/
def l108MinSideSpec (w : ℕ) : Spec L108MinArg where
  pre a args := ⨆ (g : ℕ) (mV : ℕ) (mT : ℕ) (dst : ℕ) (so : ℕ) (h : ℕ),
    ⌜args = [g, mV, mT, a.z, a.k, dst, so, h] ∧ 1 < 2 ^ w ∧ L108MinPre a.G a.MV a.MT a.z a.k ∧
      a.D.length = a.G.n ∧ a.SL.length = a.k ∧ g + 2 + (a.G.m + a.G.m) < 2 ^ w ∧
      h + l108MinRoom a.G.n a.G.m a.k < 2 ^ w ∧ mV + a.G.n < 2 ^ w ∧ dst + a.G.n < 2 ^ w ∧
      so + a.k < 2 ^ w ∧ a.k + 1 < 2 ^ w⌝ *
    Assn.list g a.G.encode * Assn.list mV a.MV * Assn.list mT a.MT * Assn.list dst a.D *
    Assn.list so a.SL * Assn.tank h (l108MinRoom a.G.n a.G.m a.k + a.r)
  post a args _ := ⨆ (g : ℕ) (mV : ℕ) (mT : ℕ) (dst : ℕ) (so : ℕ) (h : ℕ) (A : List ℕ)
      (S : List ℕ),
    ⌜args = [g, mV, mT, a.z, a.k, dst, so, h] ∧ A.length = a.G.n ∧ S.Nodup ∧ S.length = a.k ∧
      L108MinSideOut a.G (l108Fin a.MV) (l108Fin a.MT) a.z a.k (l108Fin A) S.toFinset⌝ *
    Assn.list g a.G.encode * Assn.list mV a.MV * Assn.list mT a.MT * Assn.list dst A *
    Assn.list so S * Assn.block h (l108MinRoom a.G.n a.G.m a.k) *
    Assn.tank (h + l108MinRoom a.G.n a.G.m a.k) a.r

/-- The lower bound of the cuts is at most `k`, since some cut has at most `k` vertices. -/
theorem L108MinInv.c_le {G : Graph} {MV MT M : List ℕ} {z k c : ℕ}
    (hinv : L108MinInv G MV MT z k c M) : c ≤ k := by
  obtain ⟨U, hU, hUk⟩ := hinv.sep
  exact le_trans (hinv.low U hU) hUk

/-- The state of the loop after `j` rounds: either (`d = 1`) the invariant of the next round, with
the lower bound `j + 1`, or (`d = 0`) the output. -/
def L108MinLoop (G : Graph) (MV MT : List ℕ) (z k d j : ℕ) (M SL : List ℕ) : Prop :=
  SL.length = k ∧ ((d = 1 ∧ L108MinInv G MV MT z k (j + 1) M) ∨
    (d = 0 ∧ j ≤ k ∧ M.length = G.n ∧ SL.Nodup ∧
      L108MinSideOut G (l108Fin MV) (l108Fin MT) z k (l108Fin M) SL.toFinset))

/-- One round keeps the state of the loop. -/
theorem l108_min_loop_step {G : Graph} {MV MT M SL M' SL' : List ℕ} {z k j d : ℕ}
    (hinv : L108MinInv G MV MT z k (j + 1) M) (hSL : SL.length = k)
    (hout : L108MinStepOut G MV MT z k (j + 1) SL d M' SL') :
    L108MinLoop G MV MT z k d (j + 1) M' SL' ∧ d ≤ 1 := by
  have hjk := hinv.c_le
  rcases hout with ⟨rfl, hl, hnd, hlen, hside⟩ | ⟨rfl, rfl, hinv'⟩
  · exact ⟨⟨hlen, Or.inr ⟨rfl, hjk, hl, hnd, hside⟩⟩, by wr_omega⟩
  · exact ⟨⟨hSL, Or.inl ⟨rfl, hinv'⟩⟩, le_rfl⟩

/-- The incidence lists fill a block. -/
theorem l108_incAssn_le_block {h : ℕ} {G : Graph} (hG : G.IsValid) :
    Wram.incAssn h (h + G.n + 1) (h + G.n + 1 + (G.m + G.m)) G ≤
      Assn.block h (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
  rw [Wram.incAssn_eq, ← adj_eq]
  have h1 : Assn.list h (offsets G.n (Wram.incNbrList G)) ≤ Assn.block h (G.n + 1) :=
    Assn.list_le_block (length_offsets G.n _)
  have h2 : Assn.list (h + G.n + 1) (targets G.n (Wram.incNbrList G)) ≤
      Assn.block (h + (G.n + 1)) (G.m + G.m) := by
    rw [show h + (G.n + 1) = h + G.n + 1 by wr_omega]
    exact Assn.list_le_block (by rw [length_targets, Wram.start_incNbrList_eq hG])
  have h3 : Assn.list (h + G.n + 1 + (G.m + G.m)) (targets G.n (Wram.incEidList G)) ≤
      Assn.block (h + (G.n + 1 + (G.m + G.m))) (G.m + G.m) := by
    rw [show h + (G.n + 1 + (G.m + G.m)) = h + G.n + 1 + (G.m + G.m) by wr_omega]
    exact Assn.list_le_block (Wram.length_targets_incEidList hG)
  rw [Assn.block_add, Assn.block_add]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2) h3

/-- An empty block in front of the tank. -/
theorem l108_tank_zero (a x : ℕ) : Assn.tank a x ≤ Assn.block a 0 * Assn.tank a x := by
  rw [Assn.block_zero, one_mul]

/-- The areas of `j` flows and of the next one make the areas of `j + 1` flows. -/
theorem l108_block_rounds (a j f b : ℕ) (hb : b = a + j * f) :
    Assn.block a (j * f) * Assn.block b f ≤ Assn.block a ((j + 1) * f) := by
  rw [Nat.add_one_mul, Assn.block_add, hb]

/-- Three blocks in a row make one block. -/
theorem l108_block3 (a x y u b c : ℕ) (hb : b = a + x) (hc : c = a + x + y) :
    Assn.block a x * Assn.block b y * Assn.block c u ≤ Assn.block a (x + y + u) := by
  rw [Assn.block_add, Assn.block_add, hb, hc, ← Nat.add_assoc]

set_option maxHeartbeats 2000000 in
/-- `l108MinSide` meets `l108MinSideSpec` in time `l108MinSideCost`. -/
theorem l108MinSide_meets {w : ℕ} {p : Program} {f incP fillP stepP : ℕ}
    (hp : p.procs[f]? = some (l108MinSide incP fillP stepP))
    (hinc : Meets w p incP ((Wram.incBuildSpec w).withCost fun x _ =>
      Wram.incBuildCost x.1.n x.1.m))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hstep : Meets w p stepP ((l108MinStepSpec w).withCost fun a _ =>
      Flow.disjointPathsCost a.G.n a.G.m (a.k + 1) + 47 * a.G.n + 47 * a.k + 70 * a.G.m + 200)) :
    Meets w p f ((l108MinSideSpec w).withCost l108MinSideCost) := by
  sep_enter ⟨G, MV, MT, D, SL, z, k, r⟩ with hw hpre hD hSL hg hh hmV hdst hso hk1
  dsimp only [l108MinSideCost]
  have hroom : l108MinRoom G.n G.m k =
      G.n + 1 + (G.m + G.m) + (G.m + G.m) + k * Flow.flowSpace G.n := rfl
  have hfs : Flow.flowSpace G.n = 14 * G.n + 5 := rfl
  have hGv := hpre.valid
  have hzn : z < G.n := hpre.lenV ▸ (mem_l108Fin.mp hpre.z_mem).1
  sep_apply Wram.list_encode_eq g G
  sep_step
  sep_step
  sep_apply (Wram.list_encode_eq g G).symm
  sep_step from (G, k * Flow.flowSpace G.n + r)
  sep_step
  sep_step from (D, 0)
  have hzD : z < (List.replicate D.length 0).length := by rw [List.length_replicate, hD]; exact hzn
  sep_step
  sep_step
  sep_apply l108_tank_zero (h + (G.n + 1 + (G.m + G.m) + (G.m + G.m))) (k * Flow.flowSpace G.n + r)
  have hk0 : (k - 0) * l108MinRoundCost G.n G.m k = k * l108MinRoundCost G.n G.m k := by
    rw [Nat.sub_zero]
  have hk0' : (k - 0) * Flow.flowSpace G.n = k * Flow.flowSpace G.n := by rw [Nat.sub_zero]
  have hfirst : L108MinLoop G MV MT z k 1 0 ((List.replicate D.length 0).set z 1) SL :=
    ⟨hSL, Or.inl ⟨rfl, hD ▸ l108_min_first hpre⟩⟩
  sep_while (fun (st : ℕ × ℕ × ℕ × List ℕ × List ℕ) =>
      (⟨[g, mV, mT, z, k, dst, so, h, G.n, G.m, 0, st.2.1, st.1],
        st.2.1 = h + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) + st.2.2.1 * Flow.flowSpace G.n ∧
          L108MinLoop G MV MT z k st.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2,
        (k - st.2.2.1) * l108MinRoundCost G.n G.m k + 20,
        [Assn.list mV MV, Assn.list mT MT, Assn.list dst st.2.2.2.1, Assn.list so st.2.2.2.2,
          Assn.list g G.encode, Wram.incAssn h (h + G.n + 1) (h + G.n + 1 + (G.m + G.m)) G,
          Assn.block (h + (G.n + 1 + (G.m + G.m) + (G.m + G.m))) (st.2.2.1 * Flow.flowSpace G.n),
          Assn.tank st.2.1 ((k - st.2.2.1) * Flow.flowSpace G.n + r)]⟩ : SInv))
      (fun st => k + st.1 - st.2.2.1)
      from (1, h + (G.n + 1 + (G.m + G.m) + (G.m + G.m)), 0,
        (List.replicate D.length 0).set z 1, SL)
      with ⟨d, hc', j, M, SL'⟩
  · obtain ⟨hSLk, ⟨rfl, hI⟩ | ⟨rfl, -⟩⟩ := hinv_1
    · have hjk : j + 1 ≤ k := hI.c_le
      have e1 : (k - j) * Flow.flowSpace G.n =
          Flow.flowSpace G.n + (k - (j + 1)) * Flow.flowSpace G.n := by
        rw [show k - j = (k - (j + 1)) + 1 by wr_omega, Nat.add_one_mul]; wr_omega
      have e3 : (j + 1) * Flow.flowSpace G.n = j * Flow.flowSpace G.n + Flow.flowSpace G.n :=
        Nat.add_one_mul _ _
      have e4 : (j + 1) * Flow.flowSpace G.n ≤ k * Flow.flowSpace G.n :=
        Nat.mul_le_mul_right _ hjk
      have e5 : ((k : ℤ) - j) * (l108MinRoundCost G.n G.m k : ℤ) =
          ((k : ℤ) - (j + 1)) * (l108MinRoundCost G.n G.m k : ℤ) + l108MinRoundCost G.n G.m k := by
        ring
      have e6 : ((k : ℤ) - ((j + 1 : ℕ) : ℤ)) = (k : ℤ) - (j + 1) := by push_cast; ring
      have hR : l108MinRoundCost G.n G.m k = Flow.disjointPathsCost G.n G.m (k + 1) + 47 * G.n +
          47 * k + 70 * G.m + 300 := rfl
      have hcfs : hc' + Flow.flowSpace G.n < 2 ^ w := by wr_omega
      sep_step from (⟨G, MV, MT, M, SL', z, k, j + 1, (k - (j + 1)) * Flow.flowSpace G.n + r⟩ :
        L108StepArg)
      obtain ⟨hloop, hd1⟩ := l108_min_loop_step hI hSLk ‹L108MinStepOut _ _ _ _ _ _ _ _ _ _›
      sep_apply l108_block_rounds (h + (G.n + 1 + (G.m + G.m) + (G.m + G.m))) j
        (Flow.flowSpace G.n) hc' hinv
      sep_run
      rw [e6]
      wr_omega
    · exact absurd hcond (lt_irrefl 0)
  · obtain ⟨hSLk, ⟨rfl, -⟩ | ⟨-, hjk, hMl, hnd, hout⟩⟩ := hinv_1
    · wr_omega
    have e7 : j * Flow.flowSpace G.n + (k - j) * Flow.flowSpace G.n = k * Flow.flowSpace G.n := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hjk]
    have e8 : 0 ≤ ((k : ℤ) - j) * (l108MinRoundCost G.n G.m k : ℤ) :=
      mul_nonneg (by wr_omega) (by positivity)
    sep_apply Assn.tank_take hc' ((k - j) * Flow.flowSpace G.n) r
    sep_apply (Assn.list_le_block (a := hc') (l := List.replicate ((k - j) * Flow.flowSpace G.n) 0)
      (n := (k - j) * Flow.flowSpace G.n) (by simp))
    sep_apply l108_incAssn_le_block (h := h) hGv
    sep_apply l108_block3 h (G.n + 1 + (G.m + G.m) + (G.m + G.m)) (j * Flow.flowSpace G.n)
      ((k - j) * Flow.flowSpace G.n) (h + (G.n + 1 + (G.m + G.m) + (G.m + G.m))) hc' rfl hinv
    sep_step

end

end MinorDecomp

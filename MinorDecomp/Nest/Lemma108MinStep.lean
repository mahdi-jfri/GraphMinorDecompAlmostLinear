module

public import MinorDecomp.Nest.Lemma108MinExt
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# One round of the fan cut, the program (a step of `splitEntry`)

One round of the growth of the fan cut on the mask of the current set `P`:

1. `disjointPaths` from the targets `T` to `P` in `G[V_H]`, with target `k + 1`
   (`l108DisjointPaths_meetsX`). It returns a cut `S` and its side `W` closest to `T`.
2. The mask of the source side `l108F V_H S W` replaces the mask of `P`: a copy of the mask of
   `V_H`, with `0` on `W` and then `1` on `S` (`l108MarkSeg`).
3. If `|S| = k`, the round copies `S` to the output and returns `0`. Otherwise the scan `l108Ext`
   finds a vertex `w` next to the source side, the round adds `w` to the mask and returns `1`.

Its post is `L108MinStepOut`, by `l108_min_step` (`Lemma108MinSideM.lean`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- One round of the fan cut, on the mask of `P` at `dst`. -/
wram_def l108MinStep (flowP copyP segP extP : ℕ) (o, nb, eb, n, mT, dst, mV, k, h, g, so) {
  z := flowP(o, nb, eb, n, mT, dst, mV, k + 1, h)
  s := mem[h + 1]
  z := copyP(mV, dst, n)
  wl := mem[h + 2 + s]
  z := segP(h + 3 + s, 0, wl, dst, 0)
  z := segP(h + 2, 0, s, dst, 1)
  if s == k {
    z := copyP(h + 2, so, k)
    return 0
  }
  r := extP(g, dst, mV)
  mem[dst + (r - 1)] := 1
  return 1
}

/-- The input of one round: the graph, the masks of `V_H`, `T` and `P`, the words at the output
of the cut, the vertex `z`, the order `k`, the lower bound `c` of the cuts, and the rest of the
tank. -/
structure L108StepArg where
  /-- The graph. -/
  G : Graph
  /-- The mask of `V_H`. -/
  MV : List ℕ
  /-- The mask of the targets `T`. -/
  MT : List ℕ
  /-- The mask of `P`. -/
  M : List ℕ
  /-- The words at the output of the cut. -/
  SL : List ℕ
  /-- The first vertex `z`. -/
  z : ℕ
  /-- The order `k` of the cut. -/
  k : ℕ
  /-- A lower bound of the cuts between `T` and `P`. -/
  c : ℕ
  /-- The rest of the tank. -/
  r : ℕ

/-- The result of one round: either (`d = 0`) the mask of the output side `A` and the list of the
cut `S`, or (`d = 1`) the mask of the next set, with the lower bound `c + 1`. -/
def L108MinStepOut (G : Graph) (MV MT : List ℕ) (z k c : ℕ) (SL : List ℕ) (d : ℕ)
    (M' SL' : List ℕ) : Prop :=
  (d = 0 ∧ M'.length = G.n ∧ SL'.Nodup ∧ SL'.length = k ∧
      L108MinSideOut G (l108Fin MV) (l108Fin MT) z k (l108Fin M') SL'.toFinset) ∨
    (d = 1 ∧ SL' = SL ∧ L108MinInv G MV MT z k (c + 1) M')

/-- The spec of one round. -/
def l108MinStepSpec (w : ℕ) : Spec L108StepArg where
  pre a args := ⨆ (o : ℕ) (nb : ℕ) (eb : ℕ) (mT : ℕ) (dst : ℕ) (mV : ℕ) (h : ℕ) (g : ℕ) (so : ℕ),
    ⌜args = [o, nb, eb, a.G.n, mT, dst, mV, a.k, h, g, so] ∧ 1 < 2 ^ w ∧
      L108MinPre a.G a.MV a.MT a.z a.k ∧ L108MinInv a.G a.MV a.MT a.z a.k a.c a.M ∧
      a.SL.length = a.k ∧ h + Flow.flowSpace a.G.n < 2 ^ w ∧ g + 2 + (a.G.m + a.G.m) < 2 ^ w ∧
      mV + a.G.n < 2 ^ w ∧ dst + a.G.n < 2 ^ w ∧ so + a.k < 2 ^ w ∧ a.k + 1 < 2 ^ w⌝ *
    Wram.incAssn o nb eb a.G * Assn.list mT a.MT * Assn.list dst a.M * Assn.list mV a.MV *
    Assn.list g a.G.encode * Assn.list so a.SL * Assn.tank h (Flow.flowSpace a.G.n + a.r)
  post a args d := ⨆ (o : ℕ) (nb : ℕ) (eb : ℕ) (mT : ℕ) (dst : ℕ) (mV : ℕ) (h : ℕ) (g : ℕ)
      (so : ℕ) (M' : List ℕ) (SL' : List ℕ),
    ⌜args = [o, nb, eb, a.G.n, mT, dst, mV, a.k, h, g, so] ∧
      L108MinStepOut a.G a.MV a.MT a.z a.k a.c a.SL d M' SL'⌝ *
    Wram.incAssn o nb eb a.G * Assn.list mT a.MT * Assn.list dst M' * Assn.list mV a.MV *
    Assn.list g a.G.encode * Assn.list so SL' * Assn.block h (Flow.flowSpace a.G.n) *
    Assn.tank (h + Flow.flowSpace a.G.n) a.r

/-- The time of one round. -/
def l108MinStepCost (a : L108StepArg) (_ : List ℕ) : ℕ :=
  Flow.disjointPathsCost a.G.n a.G.m (a.k + 1) + 47 * a.G.n + 47 * a.k + 70 * a.G.m + 200

/-- The answer of the flow, as its four parts: the head, the cut `S`, the length of `W`, and
`W`. -/
theorem l108_min_split (h : ℕ) (S W : List ℕ) :
    Assn.list h (1 :: encList S ++ encList W) = Assn.list h [1, S.length] *
      Assn.list (h + 2) S * Assn.list (h + 2 + S.length) [W.length] *
      Assn.list (h + 2 + S.length + 1) W := by
  rw [show 1 :: encList S ++ encList W = [1, S.length] ++ S ++ [W.length] ++ W by simp [encList],
    Assn.list_append, Assn.list_append, Assn.list_append]
  have a1 : h + [1, S.length].length = h + 2 := rfl
  have a2 : h + ([1, S.length] ++ S).length = h + 2 + S.length := by simp; wr_omega
  have a3 : h + ([1, S.length] ++ S ++ [W.length]).length = h + 2 + S.length + 1 := by
    simp; wr_omega
  rw [a1, a2, a3]

/-- The answer of the flow and the rest of its area make one block again. -/
theorem l108_min_merge (h : ℕ) (S W : List ℕ) (n : ℕ)
    (hlen : (1 :: encList S ++ encList W).length ≤ Flow.flowSpace n) :
    Assn.list h [1, S.length] * Assn.list (h + 2) S * Assn.list (h + 2 + S.length) [W.length] *
      Assn.list (h + 2 + S.length + 1) W *
      Assn.block (h + (1 :: encList S ++ encList W).length)
        (Flow.flowSpace n - (1 :: encList S ++ encList W).length) ≤
    Assn.block h (Flow.flowSpace n) := by
  rw [← l108_min_split]
  calc _ ≤ Assn.block h (1 :: encList S ++ encList W).length *
        Assn.block (h + (1 :: encList S ++ encList W).length)
          (Flow.flowSpace n - (1 :: encList S ++ encList W).length) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
    _ = Assn.block h (Flow.flowSpace n) := by
        rw [← Assn.block_add]
        congr 1
        wr_omega

set_option maxHeartbeats 2000000 in
/-- `l108MinStep` meets `l108MinStepSpec` in time `l108MinStepCost`. -/
theorem l108MinStep_meets {w : ℕ} {p : Program} {f flowP copyP segP extP : ℕ}
    (hp : p.procs[f]? = some (l108MinStep flowP copyP segP extP))
    (hflow : Meets w p flowP ((Flow.l108DisjointPathsSpecX w).withCost fun x _ =>
      Flow.disjointPathsCost x.G.n x.G.m x.k))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hseg : Meets w p segP ((l108MarkSegSpec w).withCost fun x _ => 30 * x.2.2.1 + 20))
    (hext : Meets w p extP ((l108ExtSpec w).withCost fun x _ => 70 * x.1.m + 30)) :
    Meets w p f ((l108MinStepSpec w).withCost l108MinStepCost) := by
  sep_enter ⟨G, MV, MT, M, SL, z, k, c, r⟩ with hw hpre hinv hSL hh hg hmV hdst hso hk1
  unfold l108MinStepCost
  have hVl := hpre.lenV
  have hTl := hpre.lenT
  have hMl := hinv.len
  have hGv := hpre.valid
  sep_step from (Flow.FlowInput.mk G MT M MV (k + 1) r)
  obtain ⟨S, W, hout, hSnd, hcS, hSk, hSn, hWn, hWl, hdone, hnext⟩ :=
    l108_min_step hpre hinv ‹Flow.L108AnswerX G _ _ _ _ _›
  subst hout
  have hol : (1 :: encList S ++ encList W).length = 3 + S.length + W.length := by
    simp [encList]; wr_omega
  sep_apply l108_min_split h S W
  sep_step
  obtain rfl : s = S.length := hs
  sep_step from (MV, M)
  sep_step
  obtain rfl : wl = W.length := hwl
  have hSn' : S.length ≤ G.n := l108_nodup_length_le hSnd hSn
  have hh3 : h + 3 + S.length + W.length < 2 ^ w := by unfold Flow.flowSpace at hh; wr_omega
  have hw3 : 3 < 2 ^ w := by wr_omega
  have hWV : ∀ i < W.length, W.getD (0 + i) 0 < MV.length := fun i hi => by
    rw [Nat.zero_add, List.getD_eq_getElem _ _ hi, hVl]; exact hWn _ (List.getElem_mem hi)
  have hSV : ∀ i < S.length, S.getD (0 + i) 0 < (l108Put MV W 0).length := fun i hi => by
    rw [Nat.zero_add, List.getD_eq_getElem _ _ hi, l108Put_length, hVl]
    exact hSn _ (List.getElem_mem hi)
  sep_step from (W, 0, W.length, MV, 0)
  sep_apply (show Assn.list dst (l108Put MV ((W.drop 0).take W.length) 0) =
    Assn.list dst (l108Put MV W 0) by simp)
  sep_step from (S, 0, S.length, l108Put MV W 0, 1)
  sep_apply (show Assn.list dst (l108Put (l108Put MV W 0) ((S.drop 0).take S.length) 1) =
    Assn.list dst (l108Put (l108Put MV W 0) S 1) by simp)
  have hFl : (l108Put (l108Put MV W 0) S 1).length = G.n := by
    rw [l108Put_length, l108Put_length, hVl]
  have hmerge := l108_min_merge h S W G.n (by rw [hol]; unfold Flow.flowSpace; wr_omega)
  sep_step
  · sep_step
    sep_step from (S, SL)
    sep_apply hmerge
    sep_step
    · exact Or.inl ⟨rfl, hFl, hSnd, hcond, hdone hcond⟩
  · have hlt : S.length < k := by wr_omega
    sep_step
    sep_step from (G, l108Put (l108Put MV W 0) S 1, MV)
    obtain ⟨hr0, hrn, hinv'⟩ := hnext hlt r_1 h_1
    have hrl : r_1 - 1 < (l108Put (l108Put MV W 0) S 1).length := by rw [hFl]; exact hrn
    sep_step
    sep_apply hmerge
    sep_step
    · exact Or.inr ⟨rfl, rfl, hinv'⟩

end

end MinorDecomp

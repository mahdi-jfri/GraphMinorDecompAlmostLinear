module

public import MinorDecomp.Society.DiskSuppliedDefs
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.3 (`Disk`, supplied `B`) — `diskPrepSub` (incidence, `C_B`, and `embR`)

Stage 1 of piece preparation for the supplied-bag branch of **Lemma 8.3**: builds incidence arrays
of `G` (`Wram.incBuild`), extracts `C_B = G[B]` with `origV, origE` (`Wram.inducedSubgraph`), and
computes the inverse vertex map `embR` (`buildEmbR`), returning `h4 = h3 + G.n`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Stage 1 of `diskPrepPieces`: build incidence arrays of `G`, induced subgraph `C_B = G[B]`,
and inverse map `embR`, returning `h4 = h3 + n`. -/
wram_def diskPrepSub (incP indP embP : ℕ) (gPtr, mbPtr, n, m, buf) {
  h2 := incP(gPtr, buf)
  h3 := indP(gPtr, mbPtr, h2)
  nB := mem[h2]
  ovPtr := h2 + 2 + m + m
  d1 := embP(ovPtr, nB, h3)
  h4 := h3 + n
  return h4
}

def diskPrepSubSpec (w : ℕ) : Spec (Graph × List ℕ) where
  pre := fun (G, M_B) args => ⨆ (gPtr : ℕ) (mbPtr : ℕ) (buf : ℕ),
    ⌜args = [gPtr, mbPtr, G.n, G.m, buf] ∧
      G.IsValid ∧ M_B.length = G.n ∧
      gPtr + 2 + 2 * G.m < 2 ^ w ∧
      buf + diskPiecesSpace G.n G.m + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list gPtr G.encode * Assn.list mbPtr M_B *
    Assn.free buf ((G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
      (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) + G.n)
  post := fun (G, M_B) args ret => ⨆ (gPtr : ℕ) (mbPtr : ℕ) (buf : ℕ),
    let C_B := Wram.inducedGraph G M_B
    let origV := Wram.inducedOrigV G M_B
    let origE := Wram.inducedOrigE G M_B
    let embR := embRListStep origV G.n origV.length
    let h2 := buf + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
    ⌜args = [gPtr, mbPtr, G.n, G.m, buf] ∧ ret = h3 + G.n⌝ *
    Assn.list gPtr G.encode * Assn.list mbPtr M_B *
    Wram.incAssn buf (buf + G.n + 1) (buf + G.n + 1 + (G.m + G.m)) G *
    Assn.list h2 C_B.encode *
    Assn.list (h2 + 1 + 1 + (G.m + G.m)) origV *
    Assn.list (h2 + 1 + 1 + (G.m + G.m) + G.n) origE *
    Assn.list h3 embR *
    diskSubTailAssn h2 G C_B origV origE

theorem diskPrepSub_meets {w : ℕ} {p : Program} {f incP indP embP : ℕ}
    (hw1 : 1 < 2 ^ w)
    (hproc : p.procs[f]? = some (diskPrepSub incP indP embP))
    (hinc : Meets w p incP ((Wram.incBuildSpec w).withCost fun x _ => Wram.incBuildCost x.1.n x.1.m))
    (hind : Meets w p indP ((Wram.inducedSubgraphSpec w).withCost fun x _ => Wram.inducedSubgraphCost x.1.n x.1.m))
    (hemb : Meets w p embP ((buildEmbRSpec w).withCost fun x _ => 40 * x.1.length + 20)) :
    Meets w p f ((diskPrepSubSpec w).withCost fun x _ => 600 * (x.1.size + 1)) := by
  sep_enter ⟨G, M_B⟩ with hG hMlen hgPtr hbuf hw4
  have _ := hw1
  wr_set u_inc := G.n + 1 + (G.m + G.m) + (G.m + G.m)
  wr_set u_ind := 1 + 1 + (G.m + G.m) + G.n + G.m + G.n
  obtain ⟨h2V, hh2V⟩ : ∃ x, x = buf + u_inc := ⟨_, rfl⟩
  obtain ⟨h3V, hh3V⟩ : ∃ x, x = h2V + u_ind := ⟨_, rfl⟩
  have hbuf' : buf + (13 * G.n + 12 * G.m + 9) + 4 < 2 ^ w := hbuf
  have hsp : Assn.free buf (u_inc + u_ind + G.n) =
      Assn.free buf u_inc * Assn.free h2V u_ind * Assn.free h3V G.n := by
    rw [free_split, free_split, ← hh2V, show buf + (u_inc + u_ind) = h3V by wr_linarith only [hh2V, hh3V]]
  sep_apply hsp; clear hsp
  apply SE.pull_free_to_tank (a := buf) (n := u_inc)
  sep_apply (show Assn.tank buf u_inc = Assn.tank buf (G.n + 1 + (G.m + G.m) + (G.m + G.m) + 0) by
    simp only [u_inc, Nat.add_zero])
  have hinc_w : buf + G.n + 1 + (G.m + G.m) + (G.m + G.m) < 2 ^ w := by wr_linarith only [hbuf']
  sep_step from (G, 0)
  have hh2_eq : h2 = h2V := by dsimp only [u_inc] at hh2V; wr_linarith only [hh2, hh2V]
  subst hh2_eq; clear hh2 hinc_w
  sep_apply (show Assn.tank (buf + u_inc) 0 = 1 by simp [Assn.tank, Assn.free])
  apply SE.pull_free_to_tank (a := h2) (n := u_ind)
  sep_apply (show Assn.tank h2 u_ind = Assn.tank h2 (1 + 1 + (G.m + G.m) + G.n + G.m + G.n + 0) by
    simp only [u_ind, Nat.add_zero])
  have hind_w : h2 + 1 + 1 + (G.m + G.m) + G.n + G.m + G.n < 2 ^ w := by
    dsimp only [u_inc] at hh2V; wr_linarith only [hbuf', hh2V]
  sep_step from (G, M_B, 0)
  have hh3_eq : h3 = h3V := by dsimp only [u_ind] at hh3V; wr_linarith only [hh3, hh3V]
  subst hh3_eq; clear hh3 hind_w
  sep_apply (show Assn.tank (h2 + u_ind) 0 = 1 by simp [Assn.tank, Assn.free])
  wr_set C_B := Wram.inducedGraph G M_B
  wr_set origV := Wram.inducedOrigV G M_B
  wr_set origE := Wram.inducedOrigE G M_B
  have hCBn : C_B.n = origV.length := rfl
  have hov_le : origV.length ≤ G.n := Wram.subOrigV_length_le G.n _
  have hov_lt : ∀ i < origV.length, origV.getD i 0 < G.n := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact (Wram.mem_subOrigV_iff.mp (List.getElem_mem hi)).1
  have hsub_pack : Wram.subGraphAssn h2 G.n G.m C_B origV origE =
      Assn.list h2 C_B.encode *
      Assn.list (h2 + 1 + 1 + (G.m + G.m)) origV *
      Assn.list (h2 + 1 + 1 + (G.m + G.m) + G.n) origE *
      diskSubTailAssn h2 G C_B origV origE := by
    unfold Wram.subGraphAssn diskSubTailAssn; ac_rfl
  sep_apply hsub_pack; clear hsub_pack
  sep_apply (Wram.list_encode_eq h2 C_B)
  sep_step
  sep_apply (Wram.list_encode_eq h2 C_B).symm
  have hov_w : h2 + 2 + G.m + G.m < 2 ^ w := by dsimp only [u_inc] at hh2V; wr_linarith only [hbuf', hh2V]
  sep_step
  have hovP_eq : ovPtr = h2 + 1 + 1 + (G.m + G.m) := by wr_linarith only [hovPtr]
  rw [hovP_eq]; clear hov_w hovP_eq
  sep_apply (show Assn.free h3 G.n = Assn.list h3 (List.replicate G.n 0) from rfl)
  sep_step from (origV, G.n)
  clear hov_lt
  have hh4_w : h3 + G.n < 2 ^ w := by dsimp only [u_inc, u_ind] at hh2V hh3V; wr_linarith only [hbuf', hh2V, hh3V]
  sep_step
  have hsz : G.size = G.n + G.m := rfl
  have hcost_inc : Wram.incBuildCost G.n G.m = 181 * G.m + 30 * G.n + 140 := rfl
  have hcost_ind : Wram.inducedSubgraphCost G.n G.m = 50 * G.n + 110 * G.m + 115 := rfl
  sep_step

end MinorDecomp

module

public import MinorDecomp.Society.DiskSuppliedSub
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.3 (`Disk`, supplied `B`) — `diskPrepPieces` (components off `B` and piece bucketing)

Stage 2 of piece preparation for the supplied-bag branch of **Lemma 8.3**: invokes `diskPrepSub`,
computes components off `B` and their terminal lists (`Wram.compOff`), and buckets component
vertices and edges (`compactBucket`), returning `numC`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Build `C_B = G[B]` (`origV, origE`), `embR`, components off `B` `(numC, L, N)`, and bucketed
component vertices `V` and edges `E` inside `[buf, buf + diskPiecesSpace n m)`. Returns `numC`. -/
wram_def diskPrepPieces (prepSubP offP bktP : ℕ) (gPtr, mbPtr, n, m, buf) {
  h4 := prepSubP(gPtr, mbPtr, n, m, buf)
  numC := offP(buf, buf + n + 1, n, mbPtr, h4)
  h5 := h4 + n + n + 1 + m + m + n + n + 1
  h9 := bktP(gPtr + 2, n, m, h4, numC, h5)
  return numC
}

def diskPrepPiecesSpec (w : ℕ) : Spec (Graph × List ℕ) where
  pre := fun (G, M_B) args => ⨆ (gPtr : ℕ) (mbPtr : ℕ) (buf : ℕ),
    ⌜args = [gPtr, mbPtr, G.n, G.m, buf] ∧
      G.IsValid ∧ M_B.length = G.n ∧
      gPtr + 2 + 2 * G.m < 2 ^ w ∧
      buf + diskPiecesSpace G.n G.m + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list gPtr G.encode * Assn.list mbPtr M_B *
    Assn.free buf (diskPiecesSpace G.n G.m)
  post := fun (G, M_B) args numC => ⨆ (gPtr : ℕ) (mbPtr : ℕ) (buf : ℕ) (L : List ℕ) (N : ℕ → List ℕ),
    let C_B := Wram.inducedGraph G M_B
    let origV := Wram.inducedOrigV G M_B
    let origE := Wram.inducedOrigE G M_B
    let embR := embRListStep origV G.n origV.length
    let h2 := buf + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
    let h4 := h3 + G.n
    ⌜args = [gPtr, mbPtr, G.n, G.m, buf] ∧
      Wram.IsCompOff G (Wram.markSet M_B) numC L N ∧ start N numC ≤ G.m + G.m⌝ *
    Assn.list gPtr G.encode * Assn.list mbPtr M_B *
    Assn.list h2 C_B.encode *
    Assn.list h3 embR *
    Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
    diskPiecesIdleAssn buf G C_B numC L N origV origE

private lemma diskPieces_free_split {buf n m h4 h5 : ℕ}
    (hh4 : h4 = buf + ((n + 1 + (m + m) + (m + m)) + (1 + 1 + (m + m) + n + m + n) + n))
    (hh5 : h5 = h4 + (n + (n + 1) + (m + m) + n + n + 1)) :
    Assn.free buf (diskPiecesSpace n m) =
      Assn.free buf ((n + 1 + (m + m) + (m + m)) + (1 + 1 + (m + m) + n + m + n) + n) *
      Assn.free h4 (n + (n + 1) + (m + m) + n + n + 1) *
      Assn.free h5 (5 * n + 3 * m + 4) := by
  have h1 : diskPiecesSpace n m =
      ((n + 1 + (m + m) + (m + m)) + (1 + 1 + (m + m) + n + m + n) + n) +
      ((n + (n + 1) + (m + m) + n + n + 1) + (5 * n + 3 * m + 4)) := by
    unfold diskPiecesSpace; wr_omega
  conv_lhs => rw [h1, free_split buf _, free_split (buf + _) _]
  rw [← hh4, ← hh5, mul_assoc]

private lemma diskPieces_bkt_free_split {h5 n m numC : ℕ} (hnumC : numC ≤ n) :
    Assn.free h5 (5 * n + 3 * m + 4) =
      Assn.free h5 (bucketSpace n m numC) *
      Assn.free (h5 + bucketSpace n m numC) (2 * (n - numC)) := by
  conv_lhs => rw [show 5 * n + 3 * m + 4 = bucketSpace n m numC + 2 * (n - numC) by
    unfold bucketSpace; wr_omega]
  exact free_split ..

private lemma diskPieces_bucketCost_le {n m numC : ℕ} (hnumC : numC ≤ n) :
    bucketCost n m numC ≤ 1200 * n + 1200 * m + 500 := by
  unfold bucketCost adjBuildCost; wr_omega

private lemma diskPieces_pack_idle {buf h2 h3 h4 h5 : ℕ} {G C_B : Graph} {numC : ℕ}
    {L : List ℕ} {N : ℕ → List ℕ} {origV origE : List ℕ}
    (hh2 : h2 = buf + (G.n + 1 + (G.m + G.m) + (G.m + G.m)))
    (hh3 : h3 = h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n))
    (hh4 : h4 = h3 + G.n)
    (hh5 : h5 = h4 + (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1)) :
    let h6 := h5 + (G.n + G.n)
    let h7 := h6 + (numC + 1 + 1 + G.n)
    let h8 := h7 + (G.m + G.m)
    Assn.list (h2 + 1 + 1 + (G.m + G.m)) origV *
    Assn.list (h2 + 1 + 1 + (G.m + G.m) + G.n) origE *
    Assn.adj h6 (h6 + numC + 2) numC (pieceVerts L G.n numC) *
    Assn.adj h8 (h8 + numC + 2) numC (pieceEdgeIds G L numC) *
    Assn.block buf (G.n + 1 + (G.m + G.m) + (G.m + G.m)) *
    diskSubTailAssn h2 G C_B origV origE *
    diskCompTailAssn h4 G numC L N *
    diskBktTailAssn h5 G numC L =
    diskPiecesIdleAssn buf G C_B numC L N origV origE := by
  subst hh2 hh3 hh4 hh5
  unfold diskPiecesIdleAssn diskPiecesRestAssn; dsimp only; ac_rfl

theorem diskPrepPieces_meets {w : ℕ} {p : Program} {f prepSubP offP bktP : ℕ}
    (hw1 : 1 < 2 ^ w)
    (hproc : p.procs[f]? = some (diskPrepPieces prepSubP offP bktP))
    (hsub : Meets w p prepSubP ((diskPrepSubSpec w).withCost fun x _ => 600 * (x.1.size + 1)))
    (hoff : Meets w p offP ((Wram.compOffSpec w).withCost fun x _ => Wram.compOffCost x.1.n x.1.m))
    (hbkt : Meets w p bktP (compactBucketSpec w)) :
    Meets w p f ((diskPrepPiecesSpec w).withCost fun x _ => 2500 * (x.1.size + 1)) := by
  sep_enter ⟨G, M_B⟩ with hG hMlen hgPtr hbuf hw4
  have _ := hw1
  obtain ⟨h2V, hh2V⟩ : ∃ x, x = buf + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := ⟨_, rfl⟩
  obtain ⟨h3V, hh3V⟩ : ∃ x, x = h2V + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) := ⟨_, rfl⟩
  obtain ⟨h4V, hh4V⟩ : ∃ x, x = h3V + G.n := ⟨_, rfl⟩
  obtain ⟨h5V, hh5V⟩ : ∃ x, x = h4V + (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1) := ⟨_, rfl⟩
  have hbuf' : buf + (13 * G.n + 12 * G.m + 9) + 4 < 2 ^ w := hbuf
  sep_apply (diskPieces_free_split (buf := buf) (n := G.n) (m := G.m)
    (by wr_linarith only [hh2V, hh3V, hh4V]) hh5V)
  -- 1. `h4 := prepSubP(gPtr, mbPtr, n, m, buf)`
  sep_step from (G, M_B)
  have hh4_eq : h4 = h4V := by wr_linarith only [hh4, hh4V, hh3V, hh2V]
  subst hh4_eq; clear hh4 hsub
  wr_set C_B := Wram.inducedGraph G M_B
  wr_set origV := Wram.inducedOrigV G M_B
  wr_set origE := Wram.inducedOrigE G M_B
  -- 2. `numC := offP(buf, buf + n + 1, n, mbPtr, h4)`
  sep_apply (Wram.incAssn_eq buf (buf + G.n + 1) (buf + G.n + 1 + (G.m + G.m)) G)
  apply SE.pull_free_to_tank (a := h4) (n := G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1)
  have hoff_w : h4 + G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1 < 2 ^ w := by
    wr_linarith only [hbuf', hh2V, hh3V, hh4V]
  unfold Wram.compOffSpec Wram.compOffAssn at hoff
  sep_step from (G, M_B, 0) with hComp hstartN
  clear hoff_w hoff
  sep_apply (show Assn.tank (h4 + (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1)) 0 = 1 by
    simp [Assn.tank, Assn.free])
  sep_apply (Wram.incAssn_eq buf (buf + G.n + 1) (buf + G.n + 1 + (G.m + G.m)) G).symm
  sep_apply (incAssn_le_block (h := buf) hG)
  have hnumC_le : numC ≤ G.n := hComp.2.1
  have hL_len : L.length = G.n := hComp.1
  -- 3. `compactBucket(gPtr + 2, n, m, h4, numC, h5)`
  have hh5_w : h4 + G.n + G.n + 1 + G.m + G.m + G.n + G.n + 1 < 2 ^ w := by
    wr_linarith only [hbuf', hh2V, hh3V, hh4V]
  sep_step
  have hh5_eq : h5 = h5V := by wr_linarith only [hh5, hh5V]
  subst hh5_eq; clear hh5 hh5_w
  sep_apply (diskPieces_bkt_free_split (h5 := h5) (m := G.m) hnumC_le)
  sep_apply (Wram.list_encode_eq gPtr G)
  have hbkt_w : h5 + bucketSpace G.n G.m numC < 2 ^ w := by
    unfold bucketSpace; wr_linarith only [hbuf', hh2V, hh3V, hh4V, hh5V, hnumC_le]
  sep_step from (G, L, numC, h5)
  clear hbkt_w hbkt
  sep_apply (Wram.list_encode_eq gPtr G).symm
  -- Pack tail bundles cleanly into `diskPiecesIdleAssn`.
  have hct_pack :
      Assn.list h4 L *
      Assn.block (h4 + G.n + (numC + 1)) (G.n - numC) *
      Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) *
      Assn.block (h4 + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) =
      diskCompTailAssn h4 G numC L N := rfl
  sep_apply hct_pack; clear hct_pack
  wr_set h6 := h5 + (G.n + G.n)
  wr_set h7 := h6 + (numC + 1 + 1 + G.n)
  wr_set h8 := h7 + (G.m + G.m)
  sep_apply (adj_succ_split h6 (h6 + numC + 2) numC (pieceVerts L G.n numC))
  sep_apply (adj_succ_split h8 (h8 + numC + 2) numC (pieceEdgeIds G L numC))
  have hh9_eq : h5 + bucketSpace G.n G.m numC = h8 + (numC + 1 + 1 + G.m) := by
    unfold bucketSpace; dsimp only [h8, h7, h6]; ring
  sep_apply (congrArg (fun a => Assn.free a (2 * (G.n - numC))) hh9_eq)
  have hbt_pack :
      Assn.block h5 (G.n + G.n) *
      (h6 + (numC + 1) ↦ start (pieceVerts L G.n numC) (numC + 1)) *
      Assn.list (h6 + numC + 2 + start (pieceVerts L G.n numC) numC) (pieceVerts L G.n numC numC) *
      Assn.block h7 (G.m + G.m) *
      (h8 + (numC + 1) ↦ start (pieceEdgeIds G L numC) (numC + 1)) *
      Assn.list (h8 + numC + 2 + start (pieceEdgeIds G L numC) numC) (pieceEdgeIds G L numC numC) *
      Assn.free (h8 + (numC + 1 + 1 + G.m)) (2 * (G.n - numC)) =
      diskBktTailAssn h5 G numC L := rfl
  sep_apply hbt_pack; clear hbt_pack hh9_eq
  sep_apply (diskPieces_pack_idle hh2V hh3V hh4V hh5V)
  rw [hh4V, hh3V, hh2V]
  have hsz : G.size = G.n + G.m := rfl
  have hcost_bkt := diskPieces_bucketCost_le (m := G.m) hnumC_le
  have hcost_off : Wram.compOffCost G.n G.m = 260 * G.n + 150 * G.m + 130 := rfl
  sep_step -- return numC

end MinorDecomp

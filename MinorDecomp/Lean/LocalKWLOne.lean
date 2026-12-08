module

public import MinorDecomp.Lean.LocalKWLCheck
import MinorDecomp.Wram.FastArithHook

/-!
# One listed set (for Korhonen's Lemma 7.4)

The search of Lemma 7.4 keeps the best candidate found so far. It is
stored as a value `bv` and a list: `bv = kwSum + 1` for the candidate written at the start of
the best array (`KwBest`). At the start `bv = 2 λ(A)`, which is above `kwSum(B) + 1` for every
candidate `B` (`kwSum_lt`), so `bv < 2 λ(A)` says that a candidate was found.

The program `kwOne` reads one listed set `B`, written as `|B|` followed by `B`, copies it after
`A`, tests it (`kwCheck`), and makes it the best candidate when its value is smaller. After the
call, `bv` is at most `kwSum(B) + 1` when `B` is a candidate, and it never grows.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

/-- The best candidate so far: when `bv < 2 λ(A)`, the first `bl` entries of `best` list a
candidate `B` with `bv = kwSum(B) + 1`. -/
@[expose] def KwBest (G : HGraph ℕ ℕ) (s k : ℕ) (A : List ℕ) (bv bl : ℕ) (best : List ℕ) : Prop :=
  bv < 2 * G.lam A.toFinset → bl ≤ best.length ∧ (best.take bl).Nodup ∧
    KwCand G s k A.toFinset (best.take bl).toFinset ∧
    bv = kwSum G A.toFinset (best.take bl).toFinset + 1

lemma kwBest_init (G : HGraph ℕ ℕ) (s k : ℕ) (A : List ℕ) (bl : ℕ) (best : List ℕ) :
    KwBest G s k A (2 * G.lam A.toFinset) bl best := fun h => absurd h (lt_irrefl _)

/-- Every candidate has `kwSum + 1 < 2 λ(A)`. -/
lemma kwSum_lt {G : HGraph ℕ ℕ} {s k : ℕ} {A B : Finset ℕ} (h : KwCand G s k A B) :
    kwSum G A B + 1 < 2 * G.lam A := by
  have h1 := h.1.2.2.1
  have h2 := h.1.2.2.2.1
  rw [lam_compl] at h1 h2
  rw [lam_compl_sdiff] at h2
  unfold kwSum
  wr_omega

private lemma kwOne_upd {G : HGraph ℕ ℕ} {s k : ℕ} {A B best : List ℕ} {bv c : ℕ}
    (hc : KwCheckOut G s k A B c) (hpos : 0 < c) (hlt : c < bv) (hB : B.Nodup) :
    KwBest G s k A c B.length (B ++ best.drop B.length) ∧ c ≤ bv ∧
      (KwCand G s k A.toFinset B.toFinset → c ≤ kwSum G A.toFinset B.toFinset + 1) := by
  rcases hc with ⟨h0, -⟩ | ⟨hc, hcand⟩
  · wr_omega
  refine ⟨fun _ => ?_, hlt.le, fun _ => hc.le⟩
  rw [List.take_left' rfl]
  exact ⟨by simp, hB, hcand, hc⟩

private lemma kwOne_keep {G : HGraph ℕ ℕ} {s k : ℕ} {A B : List ℕ} {bv c : ℕ}
    (hc : KwCheckOut G s k A B c) (hnot : ¬ (0 < c ∧ c < bv)) :
    KwCand G s k A.toFinset B.toFinset → bv ≤ kwSum G A.toFinset B.toFinset + 1 := by
  intro hcand
  rcases hc with ⟨-, hn⟩ | ⟨hc, -⟩
  · exact absurd hcand hn
  · wr_omega

lemma kw_join3 (a : ℕ) (A B R : List ℕ) :
    Assn.list a A * Assn.list (a + A.length) B * Assn.list (a + A.length + B.length) R =
      Assn.list a (A ++ (B ++ R)) := by
  rw [Assn.list_append, Assn.list_append, Nat.add_assoc, mul_assoc]

private lemma kw_join2 (a : ℕ) (A B R : List ℕ) :
    Assn.list a (A ++ B) * Assn.list (a + A.length + B.length) R = Assn.list a (A ++ (B ++ R)) := by
  rw [← List.append_assoc, Assn.list_append (l₁ := A ++ B), List.length_append, Nat.add_assoc]

/-- The input of `kwOne`. -/
structure KwOneIn where
  L : HGLayout
  S : HGState
  A : List ℕ
  arest : List ℕ
  B : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  best : List ℕ
  bv : ℕ
  bl : ℕ
  s : ℕ
  k : ℕ

/-- The facts that `kwOne` needs. -/
structure KwOneIn.Ok (w : ℕ) (x : KwOneIn) : Prop where
  hV : x.S.Valid
  hAn : x.A.Nodup
  hBn : x.B.Nodup
  hAE : ∀ e ∈ x.A, e ∈ x.S.toHGraph.edges
  hBE : ∀ e ∈ x.B, e ∈ x.S.toHGraph.edges
  hBa : x.B.length ≤ x.arest.length
  hBb : x.B.length ≤ x.best.length
  hsv : ((x.A ++ x.B).map fun e => (x.S.toHGraph.inc e).card).sum ≤ x.vOut.length
  hsb : ((x.A ++ x.B).map fun e => (x.S.toHGraph.inc e).card).sum ≤ x.bdOut.length
  hwA : x.A.length + x.arest.length + 2 < 2 ^ w
  hws : x.s + 1 < 2 ^ w
  hwv : x.vOut.length + 1 < 2 ^ w
  hwb : 2 * x.bdOut.length + 2 < 2 ^ w
  hbest : KwBest x.S.toHGraph x.s x.k x.A x.bv x.bl x.best
  hA : LcAddrs w x.L x.S

wram_def kwOne (copyP checkP : ℕ)
    (descP, aP, aLen, emP, src, bestP, resP, vOutP, bdOutP, hdrP, s, k, lamA) {
  n := mem[src]
  s1 := src + 1
  dst := aP + aLen
  x := copyP(s1, dst, n)
  c := checkP(descP, aP, aLen, n, emP, vOutP, bdOutP, hdrP, s, k, lamA)
  if 0 < c {
    bv := mem[resP]
    if c < bv {
      mem[resP] := c
      mem[resP + 1] := n
      y := copyP(dst, bestP, n)
    }
  }
  return n + 1
}

/-- **One listed set.** The record `|B|, B` is at `src`. -/
@[expose] def kwOneSpec (w : ℕ) : Spec KwOneIn where
  pre := fun x args => ⨆ (aP : ℕ) (emP : ℕ) (src : ℕ) (bestP : ℕ) (resP : ℕ) (vOutP : ℕ)
      (bdOutP : ℕ) (hdrP : ℕ) (a0 : ℕ) (a1 : ℕ),
    ⌜args = [x.L.descP, aP, x.A.length, emP, src, bestP, resP, vOutP, bdOutP, hdrP, x.s, x.k,
        x.S.toHGraph.lam x.A.toFinset] ∧ x.Ok w ∧
      aP + (x.A.length + x.arest.length) < 2 ^ w ∧ src + (x.B.length + 1) < 2 ^ w ∧
      bestP + x.best.length < 2 ^ w ∧ resP + 2 < 2 ^ w ∧ vOutP + x.vOut.length < 2 ^ w ∧
      bdOutP + x.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list emP (lcMarks (List.replicate x.S.capE 0) x.A 1) *
    Assn.list aP (x.A ++ x.arest) * Assn.list src (x.B.length :: x.B) *
    Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list bestP x.best * (resP ↦ x.bv) * (resP + 1 ↦ x.bl)
  post := fun x args r => ⨆ (aP : ℕ) (emP : ℕ) (src : ℕ) (bestP : ℕ) (resP : ℕ) (vOutP : ℕ)
      (bdOutP : ℕ) (hdrP : ℕ) (a0 : ℕ) (a1 : ℕ) (arest' : List ℕ) (vOut' : List ℕ)
      (bdOut' : List ℕ) (best' : List ℕ) (bv' : ℕ) (bl' : ℕ),
    ⌜args = [x.L.descP, aP, x.A.length, emP, src, bestP, resP, vOutP, bdOutP, hdrP, x.s, x.k,
        x.S.toHGraph.lam x.A.toFinset] ∧ r = x.B.length + 1 ∧
      arest'.length = x.arest.length ∧ vOut'.length = x.vOut.length ∧
      bdOut'.length = x.bdOut.length ∧ best'.length = x.best.length ∧
      KwBest x.S.toHGraph x.s x.k x.A bv' bl' best' ∧ bv' ≤ x.bv ∧
      (KwCand x.S.toHGraph x.s x.k x.A.toFinset x.B.toFinset →
        bv' ≤ kwSum x.S.toHGraph x.A.toFinset x.B.toFinset + 1)⌝ *
    hgAssn x.L x.S * Assn.list emP (lcMarks (List.replicate x.S.capE 0) x.A 1) *
    Assn.list aP (x.A ++ arest') * Assn.list src (x.B.length :: x.B) *
    Assn.list vOutP vOut' * Assn.list bdOutP bdOut' * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list bestP best' * (resP ↦ bv') * (resP + 1 ↦ bl')

/-- The cost of `kwOne`. -/
@[expose] def kwOneCost (G : HGraph ℕ ℕ) (A B : List ℕ) : ℕ := 34 * B.length + kwCheckCost G A B + 100

set_option maxHeartbeats 1000000 in
theorem kwOne_meets {w : ℕ} {p : Program} {f copyP checkP : ℕ}
    (hp : p.procs[f]? = some (kwOne copyP checkP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hcheck : Meets w p checkP ((kwCheckSpec w).withCost fun x _ =>
      kwCheckCost x.2.1.toHGraph x.2.2.1 x.2.2.2.1)) :
    Meets w p f ((kwOneSpec w).withCost fun x _ => kwOneCost x.S.toHGraph x.A x.B) := by
  sep_enter ⟨L, S, A, arest, B, vOut, bdOut, best, bv, bl, s, k⟩
    with hOk haP hsrc hbestP hresP hvOutP hbdOutP hhdrP
  obtain ⟨hV, hAn, hBn, hAE, hBE, hBa, hBb, hsv, hsb, hwA, hws, hwv, hwb, hbest, hA⟩ := hOk
  simp only at *
  sep_apply (Assn.list_cons src B.length B)
  sep_step
  sep_step
  sep_step
  have hsplit : A ++ arest = A ++ (arest.take B.length ++ arest.drop B.length) := by
    rw [List.take_append_drop]
  sep_apply (show Assn.list aP (A ++ arest) = Assn.list aP A *
      Assn.list (aP + A.length) (arest.take B.length) *
      Assn.list (aP + A.length + B.length) (arest.drop B.length) by
    rw [hsplit, Assn.list_append, Assn.list_append, List.length_take, Nat.min_eq_left hBa,
      mul_assoc])
  have hlt : (arest.take B.length).length = B.length := by simp; wr_omega
  sep_step from (B, arest.take B.length)
  sep_apply (Assn.list_append aP A B).symm
  sep_step from (L, S, A, B, vOut, bdOut, s, k)
  have hco : KwCheckOut S.toHGraph s k A B c := by assumption
  have hvO1 : vOut'.length = vOut.length := by assumption
  have hbO1 : bdOut'.length = bdOut.length := by assumption
  sep_apply (kw_join2 aP A B (arest.drop B.length))
  sep_apply (Assn.list_cons src B.length B).symm
  have hlen' : (B ++ arest.drop B.length).length = arest.length := by simp; wr_omega
  sep_step
  · have hpos : 0 < c := by assumption
    sep_step
    sep_step
    sep_step
    · -- the new best candidate
      have hlt' : c < bv := by assumption
      have hupd := kwOne_upd (best := best) hco hpos hlt' hBn
      sep_step
      sep_step
      sep_step
      sep_step
      sep_apply (kw_join3 aP A B (arest.drop B.length)).symm
      have hbt : (best.take B.length).length = B.length := by simp; wr_omega
      sep_apply (show Assn.list bestP best = Assn.list bestP (best.take B.length) *
          Assn.list (bestP + B.length) (best.drop B.length) by
        rw [show bestP + B.length = bestP + (best.take B.length).length by rw [hbt],
          ← Assn.list_append, List.take_append_drop])
      sep_step from (B, best.take B.length)
      sep_apply (show Assn.list bestP B * Assn.list (bestP + B.length) (best.drop B.length) =
          Assn.list bestP (B ++ best.drop B.length) by rw [Assn.list_append])
      sep_apply (kw_join3 aP A B (arest.drop B.length))
      sep_run
      all_goals first | (unfold kwOneCost; wr_omega) | exact hupd.1
    · have hge : bv ≤ c := by wr_omega
      have hkeep := kwOne_keep (bv := bv) hco (fun h => absurd h.2 (by wr_omega))
      sep_step
      sep_step
      all_goals unfold kwOneCost; wr_omega
  · have hc0 : c = 0 := by wr_omega
    have hkeep := kwOne_keep (bv := bv) hco (fun h => absurd h.1 (by wr_omega))
    sep_step
    sep_run
    all_goals unfold kwOneCost; wr_omega

end MinorDecomp

module

public import MinorDecomp.Drivers.PlanarIncidenceWords
public import MinorDecomp.TreeDecomp.BagOwnershipSub1
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Building incidence arrays for the target

Build adjacency arrays twice, once for the opposite endpoints and once
for the original edge indices. The two offset arrays describe the same
incidences, so the planarity test uses only the first one.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Planarity

/-- Space for both directed streams followed by their adjacency arrays. -/
def planarIncidenceSpace (n m : ℕ) : ℕ :=
  8 * m + (n + 1 + 2 * m) + (n + 1 + 2 * m)

/-- Convert the input edge array to the three arrays of the planarity test. -/
wram_def buildPlanarIncidence (doubleP indicesP adjP : ℕ) (e, n, m, h) {
  other := h + 4 * m
  off := other + 4 * m
  tmp := doubleP(e, m, h)
  tmp := indicesP(e, m, other)
  next := adjP(h, n, 2 * m, off)
  last := adjP(other, n, 2 * m, next)
  return last
}

/-- The incidence arrays have fixed positions in the linear workspace. -/
def buildPlanarIncidenceSpec (w : ℕ) : Spec (Graph × ℕ) where
  pre := fun (G, r) args => ⨆ (e : ℕ) (h : ℕ),
    ⌜args = [e, G.n, G.m, h] ∧ G.IsSimple ∧ 4 < 2 ^ w ∧
      h + planarIncidenceSpace G.n G.m < 2 ^ w⌝ *
    Assn.list e (edgeCells G.edges) * Assn.tank h (planarIncidenceSpace G.n G.m + r)
  post := fun (G, r) args v => ⨆ (e : ℕ) (h : ℕ),
    let o := h + 4 * G.m + 4 * G.m
    let next := o + (G.n + 1 + 2 * G.m)
    ⌜args = [e, G.n, G.m, h] ∧ v = h + planarIncidenceSpace G.n G.m⌝ *
    Assn.list e (edgeCells G.edges) * incArrays o (o + G.n + 1) (next + G.n + 1) G *
    Assn.tank (h + planarIncidenceSpace G.n G.m) r

private theorem double_eq_planar {G : Graph} :
    doubleEdgeList G.edges = planarIncidenceStream (fun x _ => x) G := by
  unfold planarIncidenceStream
  generalize G.edges = es
  suffices ∀ k, doubleEdgeList es =
      (es.zipIdx k).flatMap (fun ((a, b), _) => [(a, b), (b, a)]) by exact this 0
  induction es with
  | nil => intro; rfl
  | cons x es ih =>
    rcases x with ⟨a, b⟩
    intro k
    simp [doubleEdgeList, List.zipIdx_cons, ← ih]

private theorem incArrays_of_adj (G : Graph) (o next : ℕ) :
    incArrays o (o + G.n + 1) (next + G.n + 1) G *
        Assn.list next (offsets G.n (incEdgeList G)) =
      Assn.adj o (o + G.n + 1) G.n (incNbrList G) *
        Assn.adj next (next + G.n + 1) G.n (incEdgeList G) := by
  simp only [incArrays, incOffsets, incNbrs, incEdges, ← adj_eq]
  ac_rfl

/-- Both incidence arrays are built in linear time with the standard
adjacency builder. -/
theorem buildPlanarIncidence_meets {w : ℕ} {p : Program} {f doubleP indicesP adjP : ℕ}
    (hp : p.procs[f]? = some (buildPlanarIncidence doubleP indicesP adjP))
    (hd : Meets w p doubleP ((doubleEdgesSpec w).withCost fun x _ => 80 * x.1.length + 25))
    (hi : Meets w p indicesP ((writePlanarEdgeIndicesSpec w).withCost fun x _ => 80 * x.1.m + 25))
    (ha : Meets w p adjP ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length)) :
    Meets w p f ((buildPlanarIncidenceSpec w).withCost fun x _ =>
      600 * (x.1.n + x.1.m + 1)) := by
  sep_enter ⟨G, r⟩ with hG hw hspace
  let A := planarIncidenceStream (fun x _ => x) G
  let B := planarIncidenceStream (fun _ i => i) G
  let k := G.n + 1 + 2 * G.m
  have hk : k = G.n + 1 + 2 * G.m := rfl
  have hA : A.length = 2 * G.m := planarIncidenceStream_length ..
  have hB : B.length = 2 * G.m := planarIncidenceStream_length ..
  have htailA : ∀ x ∈ A, x.1 < G.n := fun _ hx => planarIncidenceStream_tail hG.1 _ hx
  have htailB : ∀ x ∈ B, x.1 < G.n := fun _ hx => planarIncidenceStream_tail hG.1 _ hx
  have hfit : h + (4 * G.m + 4 * G.m) + k + k < 2 ^ w := by
    unfold planarIncidenceSpace at hspace
    wr_omega
  clear hspace
  have h4fit : 4 * G.m < 2 ^ w := by wr_omega
  -- 4 * |E| fits in a word with `G.m` unfolded
  have h4efit : 4 * G.edges.length < 2 ^ w := h4fit
  have hsplit : planarIncidenceSpace G.n G.m + r = 4 * G.m + (4 * G.m + (k + (k + r))) := by
    unfold planarIncidenceSpace
    wr_omega
  rw [hsplit]
  sep_apply Assn.tank_take h (4 * G.m) (4 * G.m + (k + (k + r)))
  sep_apply Assn.tank_take (h + 4 * G.m) (4 * G.m) (k + (k + r))
  sep_step
  sep_step
  rw [hother] at hoff ⊢
  sep_step from (G.edges, List.replicate (4 * G.m) 0) <;> try (rw [List.length_replicate]; rfl)
  sep_step from (G, List.replicate (4 * G.m) 0)
  rw [hoff, double_eq_planar]
  rw [← hA] at hk
  sep_step from (G.n, A, k + r)
  rw [hnext]
  rw [hA] at hk
  rw [← hB] at hk
  sep_step from (G.n, B, r)
  rw [hA, hB, hlast]
  have hNbr : adjOf A = incNbrList G :=
    funext (adjOf_planarIncidenceStream hG (fun x _ => x))
  have hIdx : adjOf B = incEdgeList G :=
    funext (adjOf_planarIncidenceStream hG (fun _ i => i))
  rw [hNbr, hIdx]
  sep_apply (incArrays_of_adj G (h + 4 * G.m + 4 * G.m)
    (h + 4 * G.m + 4 * G.m + (G.n + 1 + 2 * G.m))).symm
  sep_run
  simp only [adjBuildCost]
  wr_omega

end MinorDecomp

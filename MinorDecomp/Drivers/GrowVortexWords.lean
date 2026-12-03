module

public import MinorDecomp.Drivers.GrowVertexWords
public import MinorDecomp.Drivers.GrowBagWords
public import MinorDecomp.Drivers.GrowRelabel
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Restoring the vertex labels of a vortex

Visit the society vertices, vertices, edge endpoints and path bags in encoded order.
The face flag is an index in the map.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Restore the society vertex, vertex and edge lists at the start of a vortex. -/
wram_def restoreGrowVortexFront (recordsP : ℕ) (table, a) {
  p1 := recordsP(table, a, 1)
  p2 := recordsP(table, p1, 1)
  p3 := recordsP(table, p2, 2)
  return p3
}

def growVortexFront (W : Vortex) : List ℕ :=
  encList W.sites ++ encList W.verts ++ encPairs W.edges

def restoreGrowVortexFrontSpec (w : ℕ) : Spec (List ℕ × Vortex) where
  pre := fun (labels, W) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b] ∧ 2 < 2 ^ w ∧ a + labels.length < 2 ^ w ∧
      b + (growVortexFront W).length < 2 ^ w ∧
      (∀ v ∈ W.sites, v < labels.length) ∧ (∀ v ∈ W.verts, v < labels.length) ∧
      (∀ e ∈ W.edges, e.1 < labels.length ∧ e.2 < labels.length)⌝ *
    Assn.list a labels * Assn.list b (growVortexFront W)
  post := fun (labels, W) args finish => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b] ∧ finish = b + (growVortexFront W).length⌝ *
    Assn.list a labels *
    Assn.list b (growVortexFront (W.relabel fun v => labels.getD v 0))

private theorem edge_word_count (es : List (ℕ × ℕ)) :
    (es.flatMap fun e => [e.1, e.2]).length = es.length * 2 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    wr_omega

private theorem map_edge_words (es : List (ℕ × ℕ)) (f : ℕ → ℕ) :
    (es.flatMap fun e => [e.1, e.2]).map f =
      (es.map fun e => (f e.1, f e.2)).flatMap fun e => [e.1, e.2] := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [ih]

/-- The three counted records are restored in linear time. -/
theorem restoreGrowVortexFront_meets {w : ℕ} {p : Program} {f recordsP : ℕ}
    (hp : p.procs[f]? = some (restoreGrowVortexFront recordsP))
    (hr : Meets w p recordsP ((restoreGrowRecordsSpec w).withCost
      fun x _ => 45 * x.2.1.length + 65)) :
    Meets w p f ((restoreGrowVortexFrontSpec w).withCost
      fun x _ => 45 * (growVortexFront x.2).length + 220) := by
  sep_enter ⟨labels, W⟩ with hw ha hfit hs hv he
  let S := encList W.sites
  let V := encList W.verts
  let E := encPairs W.edges
  let edgeWords := W.edges.flatMap fun e => [e.1, e.2]
  have hwhole : growVortexFront W = (S ++ V) ++ E := rfl
  have hS : S.length = W.sites.length + 1 := rfl
  have hV : V.length = W.verts.length + 1 := rfl
  have hE : E.length = edgeWords.length + 1 := rfl
  have hcnt : edgeWords.length = W.edges.length * 2 := edge_word_count W.edges
  have htotal : (growVortexFront W).length = S.length + V.length + E.length := by
    rw [hwhole, List.length_append, List.length_append]
  have heIdx : ∀ v ∈ edgeWords, v < labels.length := by
    intro v hv
    obtain ⟨e, hm, hl⟩ := List.mem_flatMap.mp hv
    have he' := he e hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    exact hl.elim (fun h => h ▸ he'.1) (fun h => h ▸ he'.2)
  have hw1 : 1 < 2 ^ w := by wr_omega
  rw [hwhole]
  sep_apply Assn.list_append b (S ++ V) E
  sep_apply Assn.list_append b S V
  simp only [List.length_append]
  sep_step from (labels, W.sites, W.sites.length, 1)
  have hp1' : p1 = b + S.length := by wr_omega
  rw [hp1']
  sep_step from (labels, W.verts, W.verts.length, 1)
  have hp2' : p2 = b + (S.length + V.length) := by wr_omega
  rw [hp2']
  sep_step from (labels, edgeWords, W.edges.length, 2)
  have hfinal : p3 = b + (growVortexFront W).length := by wr_omega
  have hfinalFit : p3 < 2 ^ w := by wr_omega
  let g := fun v => labels.getD v 0
  let S' := encList (W.sites.map g)
  let V' := encList (W.verts.map g)
  let E' := encPairs (W.edges.map fun e => (g e.1, g e.2))
  have hS' : S'.length = S.length := by simp [S', S, encList]
  have hV' : V'.length = V.length := by simp [V', V, encList]
  have hrestoredEdges : W.edges.length :: edgeWords.map g = E' := by
    rw [show edgeWords.map g = _ from map_edge_words W.edges g]
    simp [E', encPairs]
  rw [hrestoredEdges]
  have hmerge : Assn.list b (growVortexFront (W.relabel g)) =
      Assn.list b (W.sites.length :: W.sites.map g) *
        Assn.list (b + S.length) (W.verts.length :: W.verts.map g) *
        Assn.list (b + (S.length + V.length)) E' := by
    change Assn.list b ((S' ++ V') ++ E') = _
    rw [Assn.list_append, Assn.list_append]
    simp only [List.length_append, hS', hV']
    simp [S', V', encList]
  sep_apply hmerge.symm
  sep_run

/-- Restore one vortex and return the address after its face flag. -/
wram_def restoreGrowVortex (frontP bagsP : ℕ) (table, a) {
  p3 := frontP(table, a)
  p4 := bagsP(table, p3)
  return p4 + 1
}

def restoreGrowVortexSpec (w : ℕ) : Spec (List ℕ × Vortex) where
  pre := fun (labels, W) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b] ∧ 2 < 2 ^ w ∧ a + labels.length < 2 ^ w ∧ b + W.encode.length < 2 ^ w ∧
      (∀ v ∈ W.sites, v < labels.length) ∧ (∀ v ∈ W.verts, v < labels.length) ∧
      (∀ e ∈ W.edges, e.1 < labels.length ∧ e.2 < labels.length) ∧
      (∀ bag ∈ W.bags, ∀ v ∈ bag, v < labels.length)⌝ *
    Assn.list a labels * Assn.list b W.encode
  post := fun (labels, W) args finish => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b] ∧ finish = b + W.encode.length⌝ *
    Assn.list a labels * Assn.list b (W.relabel fun v => labels.getD v 0).encode

/-- Relabeling an encoded vortex takes linear time in its word length. -/
theorem restoreGrowVortex_meets {w : ℕ} {p : Program} {f frontP bagsP : ℕ}
    (hp : p.procs[f]? = some (restoreGrowVortex frontP bagsP))
    (hr : Meets w p frontP ((restoreGrowVortexFrontSpec w).withCost
      fun x _ => 45 * (growVortexFront x.2).length + 220))
    (hb : Meets w p bagsP ((restoreGrowBagsSpec w).withCost
      fun x _ => 110 * (encLists x.2).length + 25)) :
    Meets w p f ((restoreGrowVortexSpec w).withCost
      fun x _ => 110 * x.2.encode.length + 270) := by
  sep_enter ⟨labels, W⟩ with hw ha hfit hs hv he hbList
  let F := growVortexFront W
  let B := encLists W.bags
  have hwhole : W.encode = (F ++ B) ++ [W.face] := rfl
  have hlen : W.encode.length = F.length + B.length + 1 := by simp [hwhole, Nat.add_assoc]
  have hFfit : b + F.length < 2 ^ w := by wr_omega
  have hBfit : b + F.length + B.length < 2 ^ w := by wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  rw [hwhole]
  sep_apply Assn.list_append b (F ++ B) [W.face]
  sep_apply Assn.list_append b F B
  simp only [List.length_append]
  sep_step from (labels, W)
  rw [hp3]
  sep_step from (labels, W.bags)
  change p4 = b + F.length + B.length at hp4
  have hfinal : p4 + 1 = b + W.encode.length := by wr_omega
  have hretFit : p4 + 1 < 2 ^ w := by wr_omega
  let g := fun v => labels.getD v 0
  have hF' : (growVortexFront (W.relabel g)).length = F.length := by
    simp only [growVortexFront, F, Vortex.relabel, encList, encPairs, List.length_append,
      List.length_cons, List.length_map, edge_word_count]
  have hmerge : Assn.list b (W.relabel g).encode =
      Assn.list b (growVortexFront (W.relabel g)) *
        Assn.list (b + F.length) (encLists (W.bags.map (List.map g))) *
        Assn.list (b + (F.length + B.length)) [W.face] := by
    change Assn.list b ((growVortexFront (W.relabel g) ++
      encLists (W.bags.map (List.map g))) ++ [W.face]) = _
    rw [Assn.list_append, Assn.list_append]
    simp only [List.length_append, hF', encLists_relabel_length, B]
  sep_apply hmerge.symm
  sep_run
  change (0 : ℤ) ≤ ((110 * (F.length + B.length + 1) + 270 : ℕ) : ℤ) -
    ((45 * F.length + 220 : ℕ) : ℤ) - 4 - ((110 * B.length + 25 : ℕ) : ℤ) - 8
  wr_omega

end MinorDecomp

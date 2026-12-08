module

public import MinorDecomp.Drivers.SmallSocietyPathList
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Checking the proper paths of a candidate transaction

After checking the layout of the path list, visit the paths in order.
For each path, test its vertex and edge arrays and its internal vertices.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Visit the valid path layouts and check each one in the input graph and society. -/
wram_def checkedProperPathList (layout pathTest : ℕ) (ea, m, sites, ns, cap, a, n, k) {
  cursor := 0
  for j in 0 .. k {
    next := layout(a, n, cursor)
    ok := pathTest(ea, m, a + cursor, sites, ns, cap)
    if ok == 0 { return 0 }
    cursor := next
  }
  return 1
}

/-- The single-path conditions of a transaction in Section 4. -/
def ProperGraphPath (S : Society) (P : Path) : Prop :=
  P.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} ∧
    ∀ v ∈ P.inner, v ∉ S.sites

/-- Per-path credits can be bounded using the entire candidate length. -/
def pathListRoundCost (n s : ℕ) : ℕ :=
  (20 * n + 100) * n + 150 * n + (20 * s + 100) * n + 500

/-- The path list and all input arrays are preserved. -/
def checkedProperPathListSpec (w : ℕ) : Spec (Society × List Path) where
  pre := fun (S, ps) args => ⨆ (ea : ℕ) (sites : ℕ) (a : ℕ),
    let words := ps.flatMap Path.encode
    ⌜args = [ea, S.graph.m, sites, S.sites.length, S.graph.n, a, words.length, ps.length] ∧
      ea + S.graph.m + S.graph.m < 2 ^ w ∧ sites + S.sites.length < 2 ^ w ∧
      a + words.length < 2 ^ w ∧ 2 < 2 ^ w ∧
      (∀ P ∈ ps, P.edges.length + 1 = P.verts.length)⌝ *
    Assn.list ea (edgeCells S.graph.edges) * Assn.list sites S.sites * Assn.list a words *
    $ (((pathListRoundCost words.length S.sites.length + 15) * ps.length + 40 : ℕ) : ℤ)
  post := fun (S, ps) args r => ⨆ (ea : ℕ) (sites : ℕ) (a : ℕ),
    let words := ps.flatMap Path.encode
    ⌜args = [ea, S.graph.m, sites, S.sites.length, S.graph.n, a, words.length, ps.length] ∧
      r ≤ 1 ∧ (r = 1 ↔ ∀ P ∈ ps, ProperGraphPath S P)⌝ *
    Assn.list ea (edgeCells S.graph.edges) * Assn.list sites S.sites * Assn.list a words

private theorem pathListRoundCost_le {P : Path} {n s : ℕ}
    (hv : P.verts.length ≤ n) (he : P.edges.length ≤ n) :
    (20 * P.verts.length + 100) * P.verts.length + 150 * P.edges.length +
      (20 * s + 100) * P.verts.length + 470 ≤ pathListRoundCost n s := by
  have h1 := Nat.mul_le_mul (show 20 * P.verts.length + 100 ≤ 20 * n + 100 by wr_omega) hv
  have h2 := Nat.mul_le_mul_left (20 * s + 100) hv
  unfold pathListRoundCost
  wr_omega

/-- The encoded list scan enforces every single-path condition. -/
theorem checkedProperPathList_meets {w : ℕ} {p : Program} {f layout pathTest : ℕ}
    (hp : p.procs[f]? = some (checkedProperPathList layout pathTest))
    (hLayout : Meets w p layout (checkedPathEndSpec w))
    (hPath : Meets w p pathTest (checkedEncodedPathSpec w)) :
    Meets w p f (checkedProperPathListSpec w) := by
  sep_enter ⟨S, ps⟩ with he hs ha hw hshape
  let words := ps.flatMap Path.encode
  change a + words.length < 2 ^ w at ha
  let offset (i : ℕ) := ((ps.take i).flatMap Path.encode).length
  let round := pathListRoundCost words.length S.sites.length
  sep_step
  sep_for (fun j (r : ℕ × ℕ) =>
    ⟨[ea, S.graph.m, sites, S.sites.length, S.graph.n, a, words.length, ps.length,
        offset j, j, r.1, r.2],
      j ≤ ps.length ∧ (∀ i < j, ∀ hi : i < ps.length, ProperGraphPath S ps[i]),
      round * (ps.length - j) + 5,
      [Assn.list ea (edgeCells S.graph.edges), Assn.list sites S.sites, Assn.list a words]⟩)
    with ⟨oldNext, oldOk⟩
  · let P := ps[j]
    let pre := (ps.take j).flatMap Path.encode
    let suffix := (ps.drop (j + 1)).flatMap Path.encode
    have hdiv : words = pre ++ (P.encode ++ suffix) := by
      have h := List.take_append_drop j ps
      rw [List.drop_eq_getElem_cons hhi] at h
      simpa only [List.flatMap_append, List.flatMap_cons] using
        congrArg (List.flatMap Path.encode) h.symm
    have hpre : pre.length = offset j := rfl
    have hnext : offset (j + 1) = offset j + P.encode.length := by
      unfold offset
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, P]
    have hdrop : words.drop (offset j) = P.encode ++ suffix := by
      rw [hdiv, ← hpre]
      simp
    have hP : P.edges.length + 1 = P.verts.length := hshape P (List.getElem_mem hhi)
    have hlen : P.encode.length = P.verts.length + P.edges.length + 2 := by
      simp only [Path.encode, encList, List.length_append, List.length_cons]
      wr_omega
    have hn := congrArg List.length hdiv
    simp only [List.length_append] at hn
    have hbudget := pathListRoundCost_le (P := P) (s := S.sites.length) (n := words.length)
      (by wr_omega) (by wr_omega)
    have hbudgetZ : (20 * (P.verts.length : ℤ) + 100) * P.verts.length +
        150 * P.edges.length + (20 * (S.sites.length : ℤ) + 100) * P.verts.length + 470 ≤ round := by
      exact_mod_cast hbudget
    have hcursor : checkedPathEndOffset words (offset j) = offset (j + 1) :=
      (checkedPathEndOffset_eq_iff (by wr_omega)).mpr ⟨P, suffix, hdrop, hP, hnext⟩
    have hsplit : Assn.list a words = Assn.list a pre *
        Assn.list (a + offset j) P.encode * Assn.list (a + offset (j + 1)) suffix := by
      rw [hdiv, Assn.list_append, hpre, Assn.list_append, hnext,
        Nat.add_assoc, mul_assoc]
    sep_step from (words, offset j) with hLayoutResult
    change next = checkedPathEndOffset words (offset j) at hLayoutResult
    rw [hcursor] at hLayoutResult
    sep_apply hsplit
    sep_step from (S, P) with hbit hgood
    change ok = 1 ↔ ProperGraphPath S P at hgood
    sep_apply hsplit.symm
    sep_step
    · sep_run
      · have hd : (1 : ℤ) ≤ (ps.length : ℤ) - j := by wr_omega
        have hm := mul_le_mul_of_nonneg_left hd (show (0 : ℤ) ≤ round by positivity)
        push_cast
        wr_nlinarith only [hm, hbudgetZ]
      exact ⟨fun hz => by wr_omega, fun hall => by
        have := hgood.mpr (hall P (List.getElem_mem hhi))
        wr_omega⟩
    · sep_run
      · push_cast
        wr_nlinarith only [hbudgetZ]
      · intro i hi hi'
        rcases Nat.lt_or_eq_of_le (show i ≤ j by wr_omega) with hlt | rfl
        · exact hinv_1 i hlt hi'
        · exact hgood.mp (by wr_omega)
  · sep_run
    refine ⟨fun _ P hP => ?_, fun _ => rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hP
    exact hinv_1 i (by wr_omega) hi
  all_goals dsimp only [round, words]
  all_goals simp only [Nat.sub_zero]
  all_goals push_cast
  all_goals wr_nlinarith only [show (0 : ℤ) ≤ round by positivity,
    show (0 : ℤ) ≤ ps.length by positivity]

/-- Copy the vertices of one path and record its two endpoints. -/
wram_def copyPathVerticesEnds (copy : ℕ) (s, b, e) {
  n := mem[s]
  vertices := s + 1
  first := mem[vertices]
  last := mem[vertices + (n - 1)]
  copied := copy(vertices, b, n)
  mem[e] := first
  mem[e + 1] := last
  return n
}

/-- The two output lists are used by the disjointness and crookedness tests. -/
def copyPathVerticesEndsSpec (w : ℕ) : Spec Path where
  pre := fun P args => ⨆ (s : ℕ) (b : ℕ) (e : ℕ),
    ⌜args = [s, b, e] ∧ 0 < P.verts.length ∧ s + 1 + P.verts.length < 2 ^ w ∧
      b + P.verts.length < 2 ^ w ∧ e + 2 < 2 ^ w⌝ *
    Assn.list s (encList P.verts) * Assn.block b P.verts.length * Assn.block e 2 *
    $ ((17 * P.verts.length + 100 : ℕ) : ℤ)
  post := fun P args r => ⨆ (s : ℕ) (b : ℕ) (e : ℕ),
    ⌜args = [s, b, e] ∧ r = P.verts.length⌝ *
    Assn.list s (encList P.verts) * Assn.list b P.verts * Assn.list e [P.first, P.last]

/-- The copy uses the list header and copies just the vertex payload. -/
theorem copyPathVerticesEnds_meets {w : ℕ} {p : Program} {f copy : ℕ}
    (hp : p.procs[f]? = some (copyPathVerticesEnds copy))
    (hCopy : p.procs[copy]? = some WordRAM.Std.copy) :
    Meets w p f (copyPathVerticesEndsSpec w) := by
  have hcall := copy_meets (w := w) hCopy
  sep_enter P with hn hs hb he
  have hw : 1 < 2 ^ w := by wr_omega
  sep_apply Assn.list_cons s P.verts.length P.verts
  sep_apply (show Assn.block b P.verts.length =
      ⨆ ys : List ℕ, ⌜ys.length = P.verts.length⌝ * Assn.list b ys from rfl)
  sep_apply Assn.block_succ e 1
  sep_apply Assn.block_succ (e + 1) 0
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step from (P.verts, ys)
  sep_step
  sep_step
  sep_apply (Assn.list_cons s P.verts.length P.verts).symm
  have hhead (xs : List ℕ) (hp : 0 < xs.length) : xs.headD 0 = xs[0] := by
    cases xs with
    | nil => simp at hp
    | cons u us => rfl
  have hfirst : P.first = P.verts[0]'hn := hhead P.verts hn
  have hlast : P.last = P.verts[P.verts.length - 1]'(by wr_omega) := by
    unfold Path.last
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by wr_omega : P.verts.length - 1 < P.verts.length)]
    rfl
  sep_run
  all_goals simp_all [Assn.list_cons]
  sep_entail

end MinorDecomp

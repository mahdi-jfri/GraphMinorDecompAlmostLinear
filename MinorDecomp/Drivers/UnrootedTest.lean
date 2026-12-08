module

public import MinorDecomp.Drivers.UnrootedProgram
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Testing the target before decomposition

Theorem 2.1 asks for the target in the whole input graph. The program
prepares the singleton unrooted request and calls the shared rooted-minor
query. A miss is interpreted using the minor-model bridge.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Prepare and run the target query in the first step of Theorem 2.1.
The query header follows the encoded allowed list at the heap pointer. -/
wram_def testUnrooted (prepareP queryP : ℕ) (target, targetLen, graph, h) {
  n := mem[target]
  tmp := prepareP(target, targetLen, h)
  queryHeap := h + 1 + targetLen + 1 + n
  v := queryP(n, graph, queryHeap, 0, h, queryHeap)
  return v
}

theorem unrootedAllowed_length (H : Graph) :
    (encodeConcreteRows [unrootedRow H]).length = H.encode.length + H.n + 2 := by
  have h (n : ℕ) : ((List.replicate n ([] : List ℕ)).flatMap encList).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, encList, ih]
  simp only [encodeConcreteRows, unrootedRow, ConcreteRow.encode, encLists, List.length_cons,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, h]
  wr_omega

/-- Specification of the whole-graph rooted-minor request in Theorem 2.1. -/
def testUnrootedSpec (w : ℕ) (T : ℕ × ℕ → ℕ → ℕ) : Spec (Graph × Graph × ℕ) where
  pre := fun (H, G, r) args => ⨆ (a : ℕ) (g : ℕ) (h : ℕ),
    let rows := (encodeConcreteRows [unrootedRow H]).length
    let budget := T (0, H.n) (G.size + rows)
    ⌜args = [a, H.encode.length, g, h] ∧ H.IsSimple ∧ G.IsSimple ∧ 1 < 2 ^ w ∧
      a + H.encode.length < 2 ^ w ∧ g + G.encode.length < 2 ^ w ∧
      h + rows + budget + r < 2 ^ w⌝ *
    Assn.list a H.encode * Assn.list g G.encode * Assn.free h (rows + (budget + r)) *
    $ ((budget + 17 * H.encode.length + 100 : ℕ) : ℤ)
  post := fun (H, G, r) args v => ⨆ (a : ℕ) (g : ℕ) (h : ℕ) (outPtr : ℕ)
      (res : Option (ConcreteRow × RowWitness)),
    let queryHeap := h + (encodeConcreteRows [unrootedRow H]).length
    let words := rootedQueryWords res
    ⌜args = [a, H.encode.length, g, h] ∧ queryHeap + 2 ≤ outPtr ∧
      outPtr + words.length ≤ v ∧
      v ≤ queryHeap + T (0, H.n) (G.size + (encodeConcreteRows [unrootedRow H]).length) ∧
      RootedQueryResult G [] (by simp) [unrootedRow H] res⌝ *
    Assn.list a H.encode * Assn.list g G.encode * Assn.list h (encodeConcreteRows [unrootedRow H]) *
    (queryHeap ↦ outPtr) * (queryHeap + 1 ↦ words.length) *
    Assn.block (queryHeap + 2) (outPtr - (queryHeap + 2)) * Assn.list outPtr words *
    Assn.block (outPtr + words.length) (v - (outPtr + words.length)) * Assn.free v r

/-- A verified call of the unrooted query, with linear overhead in the size
of the encoded target. -/
theorem testUnrooted_meets {w : ℕ} {p : Program} {f prepareP queryP : ℕ}
    {T : ℕ × ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (testUnrooted prepareP queryP))
    (hprep : Meets w p prepareP ((prepareUnrootedSpec w).withCost
      fun H _ => 17 * H.encode.length + 40))
    (hquery : Meets w p queryP (rootedQuerySpec w T)) :
    Meets w p f (testUnrootedSpec w T) := by
  sep_enter ⟨H, G, r⟩ with hH hG hw ha hg hh
  let rows := (encodeConcreteRows [unrootedRow H]).length
  let bud := T (0, H.n) (G.size + rows)
  have hr : rows = 1 + H.encode.length + 1 + H.n := by
    change (encodeConcreteRows [unrootedRow H]).length = _
    rw [unrootedAllowed_length]
    wr_omega
  have hlen : 0 < H.encode.length := by simp [Graph.encode]
  have hfirst : H.encode[0]'hlen = H.n := rfl
  have hHfit : h + H.encode.length + H.n + 2 < 2 ^ w := by wr_omega
  have hGvalid := hG.1
  have hvalid : ∀ R ∈ [unrootedRow H], R.IsValid ([] : List ℕ).length ∧ R.detail ≤ H.n := by
    intro R hR
    obtain rfl := List.mem_singleton.mp hR
    exact ⟨unrootedRow_valid hH, (unrootedRow_detail H).le⟩
  sep_apply Assn.free_add' h rows (bud + r)
  rw [hr]
  sep_apply Assn.free_succ h (H.encode.length + 1 + H.n)
  sep_apply Assn.free_add (h + 1) H.encode.length (1 + H.n)
  sep_apply Assn.free_succ (h + 1 + H.encode.length) H.n
  sep_apply (show Assn.free (h + 1 + H.encode.length + 1) H.n =
      Assn.list (h + 1 + H.encode.length + 1) (List.replicate H.n 0) from rfl)
  sep_step
  have hn' : n = H.n := hn.trans hfirst
  rw [hn']
  sep_step from H
  sep_step
  have hq : queryHeap = h + rows := by wr_omega
  rw [hq, ← hr]
  sep_apply (show Assn.list h (encodeConcreteRows [unrootedRow H]) =
      Assn.list h (encodeConcreteRows [unrootedRow H]) * Assn.list (h + rows) [] by simp)
  have hb : bud = T (([] : List ℕ).length, H.n)
      (G.size + (encodeConcreteRows [unrootedRow H]).length) := rfl
  rw [hb]
  have hEmpty : ∀ v ∈ ([] : List ℕ), v < G.n := by simp
  sep_step from (H.n, G, ([] : List ℕ), [unrootedRow H], r)
  change v ≤ h + rows + bud at h_3
  change h + rows + bud + r < 2 ^ w at hh
  have hvfit : v < 2 ^ w := by wr_omega
  have hresult : RootedQueryResult G [] (by simp) [unrootedRow H] res :=
    h_5.choose_spec
  simp only [List.length_nil]
  sep_run

end MinorDecomp

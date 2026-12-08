module

public import MinorDecomp.Wall.FlatTransAlgoDisjointSearch
public import MinorDecomp.Wall.FlatTransAlgoPairEscape
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Realizing a selected disjoint extension path

GSW Lemma 7.1 selects an available independent terminal pair by
its direct-edge and component searches. The stored witness proves that the
singleton-endpoint escape search succeeds. This file composes selection
with that search, returning the actual path in the output buffer. A zero
result retains the selection pass's absence certificates.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-- Select disjoint extension terminals and realize their escape path. -/
wram_def flatFindDisjointPath (fillP searchP pairP : ℕ)
    (ep, m, o, nb, n, mx, labels, columns, cols, h, lp, hp, lv, hv, pair, cp,
      src, tgt, work, out) {
  unused := fillP(out, n, 0)
  found := searchP(ep, m, o, nb, n, mx, labels, columns, cols, h, lp, hp, lv, hv, pair, cp)
  if found {
    left := mem[pair]
    right := mem[pair + 1]
    len := pairP(o, nb, n, src, tgt, mx, work, out, left, right)
    return len
  }
  return 0
}

/-- A nonzero result is the exact stored disjoint extension path between the
available independent terminals. A zero result carries both absence certificates. -/
def flatFindDisjointPathSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × List ℕ) where
  pre := fun (G, barrier, labels, columns) args =>
    ⨆ (ep : ℕ) (o : ℕ) (nb : ℕ) (mx : ℕ) (labelPtr : ℕ) (blockPtr : ℕ) (h : ℕ)
      (lp : ℕ) (hp : ℕ) (lv : ℕ) (hv : ℕ) (pair : ℕ) (cp : ℕ) (src : ℕ) (tgt : ℕ) (work : ℕ) (out : ℕ),
    ⌜args = [ep, G.m, o, nb, G.n, mx, labelPtr, blockPtr, columns.length, h, lp, hp, lv, hv, pair, cp, src, tgt, work, out] ∧
      G.IsValid ∧ barrier.length = G.n ∧ labels.length = G.n ∧ 0 < columns.length ∧
      columns.length + 1 < 2 ^ w ∧ (∀ v < G.n, labels.getD v 0 ≤ columns.length) ∧
      G.m + G.m < 2 ^ w ∧
      h + G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1 < 2 ^ w ∧
      o + G.n + 1 < 2 ^ w ∧ nb + start (incNbrList G) G.n < 2 ^ w ∧
      src + G.n < 2 ^ w ∧ tgt + G.n < 2 ^ w ∧ mx + G.n < 2 ^ w ∧
      work + G.n + G.n < 2 ^ w ∧ out + G.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list ep (edgeCells G.edges) * Assn.adj o nb G.n (incNbrList G) *
    Assn.list mx barrier * Assn.list labelPtr labels * Assn.list blockPtr columns *
    Assn.block h (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1) *
    Assn.block lp G.n * Assn.block hp G.n * Assn.block lv G.n * Assn.block hv G.n *
    Assn.block pair 2 * Assn.block cp 1 * Assn.block src G.n * Assn.block tgt G.n *
    Assn.block work (G.n + G.n) * Assn.block out G.n
  post := fun (G, barrier, labels, columns) args ret =>
    ⨆ (ep : ℕ) (o : ℕ) (nb : ℕ) (mx : ℕ) (labelPtr : ℕ) (blockPtr : ℕ) (h : ℕ)
      (lp : ℕ) (hp : ℕ) (lv : ℕ) (hv : ℕ) (pair : ℕ) (cp : ℕ) (src : ℕ) (tgt : ℕ) (work : ℕ) (out : ℕ) (a : ℕ) (b : ℕ) (vs : List ℕ),
    ⌜args = [ep, G.m, o, nb, G.n, mx, labelPtr, blockPtr, columns.length, h, lp, hp, lv, hv, pair, cp, src, tgt, work, out] ∧
      ret = vs.length ∧ vs.length ≤ G.n ∧
      (ret ≠ 0 → a < G.n ∧ b < G.n ∧ FlatAvailablePair labels columns a b ∧
        IsEscapePath G {b} {a} (markSet barrier) vs) ∧
      (ret = 0 →
        (∀ e < G.m, ¬ FlatAvailablePair labels columns
          (G.edges.getD e (0, 0)).1 (G.edges.getD e (0, 0)).2) ∧
        ∃ (count : ℕ) (L : List ℕ) (rows : ℕ → List ℕ)
          (low high lowSite highSite : List ℕ),
          IsCompOff G (markSet barrier) count L rows ∧
          FlatExtremaRep count columns.length (flatAllAttachmentTrace labels columns rows count)
            low high lowSite highSite ∧
          ∀ c < count, ¬ (low.getD c 0 + 1 < high.getD c 0))⌝ *
    Assn.list ep (edgeCells G.edges) * Assn.adj o nb G.n (incNbrList G) *
    Assn.list mx barrier * Assn.list labelPtr labels * Assn.list blockPtr columns *
    Assn.block h (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1) *
    Assn.block lp G.n * Assn.block hp G.n * Assn.block lv G.n * Assn.block hv G.n *
    Assn.list pair [a, b] * Assn.block cp 1 * Assn.block src G.n * Assn.block tgt G.n *
    Assn.block work (G.n + G.n) * Assn.list out (padList G.n vs)

/-- Selecting and realizing a disjoint extension takes at most
`3000n + 3000m + 4500` credits. -/
theorem flatFindDisjointPath_meets {w : ℕ} {p : Program} {f fillP searchP pairP : ℕ}
    (hproc : p.procs[f]? = some (flatFindDisjointPath fillP searchP pairP))
    (hfill : Meets w p fillP ((flatFillBlockSpec w).withCost fun x _ => 14 * x.1 + 10))
    (hsearch : Meets w p searchP ((flatSearchDisjointSpec w).withCost fun x _ =>
      2000 * x.1.n + 2000 * x.1.m + 3000))
    (hpair : Meets w p pairP ((flatFindPairEscapeSpec w).withCost fun x _ =>
      450 * x.1.n + 200 * x.1.m + 500)) :
    Meets w p f ((flatFindDisjointPathSpec w).withCost fun x _ =>
      3000 * x.1.n + 3000 * x.1.m + 4500) := by
  sep_enter ⟨G, barrier, labels, columns⟩ with hG hbar hlabels hcols hfit hcap hm hspace
    ho hnb hsrc htgt hmx hwork hout hw
  sep_step from (G.n, 0)
  sep_step from (G, barrier, labels, columns)
  sep_step
  · have hdata := h_2 hcond
    have hab : a ≠ b := hdata.2.2.1.ne
    sep_apply (Assn.list_le_block (a := out) (l := List.replicate G.n 0) List.length_replicate)
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    subst_vars
    sep_step from (G, barrier, a, b)
    have hnonempty : vs.length ≠ 0 := by
      intro hz
      obtain ⟨ws, hws⟩ := hdata.2.2.2
      exact h_6 hz ws hws
    sep_apply (Assn.list_le_block (a := src)
      (l := (List.replicate G.n 0).set b 1) (by simp))
    sep_apply (Assn.list_le_block (a := tgt)
      (l := (List.replicate G.n 0).set a 1) (by simp))
    sep_run
  · sep_step
    sep_run
    sep_exists ep, o, nb, mx, labelPtr, blockPtr, h, lp, hp, lv, hv, pair, cp,
      src, tgt, work, out, a, b, ([] : List ℕ)
    -- the `found = 0` branch returns the absence certificate
    exact fun _ => h_3 hcond

/-- One uniform module returns the selected disjoint extension as a stored path. -/
def flatDisjointPathMod : Module String :=
  ⟨[("flat_find_disjoint_path", fun idx => flatFindDisjointPath
      (idx "flat_pair_fill") (idx "flat_search_disjoint") (idx "flat_find_pair_escape"))] ++
    flatDisjointSearchMod.procs ++ flatPairEscapeMod.procs⟩

/-- Every placing program returns the actual path or the absence certificates
within the explicit linear bound. -/
theorem flatDisjointPathMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 1 < 2 ^ w) (hp : flatDisjointPathMod.Placed p idx) :
    Meets w p (idx "flat_find_disjoint_path")
      ((flatFindDisjointPathSpec w).withCost fun x _ =>
        3000 * x.1.n + 3000 * x.1.m + 4500) := by
  have hs : flatDisjointSearchMod.Placed p idx := by
    intro n b hb
    exact hp n b (List.mem_append_left _ (List.mem_append_right _ hb))
  have he : flatPairEscapeMod.Placed p idx := by
    intro n b hb
    exact hp n b (List.mem_append_right _ hb)
  apply flatFindDisjointPath_meets
  · exact hp.get (n := "flat_find_disjoint_path")
      (b := fun idx => flatFindDisjointPath (idx "flat_pair_fill")
        (idx "flat_search_disjoint") (idx "flat_find_pair_escape"))
      (by first | mem_step | simp [flatDisjointPathMod])
  · exact flatFillBlock_meets (he.get (n := "flat_pair_fill")
      (b := fun _ => fill) (by first | mem_step | simp [flatPairEscapeMod]))
  · exact flatDisjointSearchMod_meets hw hs
  · exact flatPairEscapeMod_meets he

/-- Disjoint path selection and realization are deterministic, with distinct names. -/
theorem flatDisjointPathMod_deterministic :
    flatDisjointPathMod.NoRand ∧ flatDisjointPathMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    rcases List.mem_append.mp hmem with hl | he
    · rcases List.mem_append.mp hl with hm | hs
      · simp only [List.mem_singleton] at hm
        subst pair
        simp [flatFindDisjointPath, Stmt.NoRand]
      · exact flatDisjointSearchMod_deterministic.1 pair hs idx
    · exact flatPairEscapeMod_deterministic.1 pair he idx
  · decide

end

end MinorDecomp.Wall

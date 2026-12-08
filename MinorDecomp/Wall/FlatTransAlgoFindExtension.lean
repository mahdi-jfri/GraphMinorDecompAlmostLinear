module

public import MinorDecomp.Wall.FlatTransAlgoFindGraft
public import MinorDecomp.Wall.FlatTransAlgoDisjointPathSearch
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Choosing a forest extension

The forest search for GSW Lemma 7.1 first seeks a graft from a
degree-two forest vertex to an available terminal. When that search fails,
it seeks a disjoint path between independent available terminals. This file
composes the two searches, clears their reusable BFS buffers, and records
which kind of extension was found. A zero result retains all three absence
certificates needed by the stopping proof.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-- Try a graft, then a disjoint path, and store zero or one as its kind. -/
wram_def flatFindExtension (fillP graftP disjointP : ℕ)
    (ep, m, o, nb, n, fp, kp, ap, lp, bp, cols, src, tgt, blk, work, out,
      h, tl, th, tv, tw, pair, kind) {
  unused := fillP(work, n + n, 0)
  unused := fillP(out, n, 0)
  len := graftP(o, nb, n, fp, kp, ap, lp, bp, src, tgt, blk, work, out)
  if len {
    mem[kind] := 0
    return len
  }
  len := disjointP(ep, m, o, nb, n, blk, lp, bp, cols, h, tl, th, tv, tw, pair, kind,
    src, tgt, work, out)
  mem[kind] := 1
  return len
}

/-- The core forest arrays are preserved. A nonzero result is a graft (kind
zero) or a disjoint path (kind one). A zero result carries graft, direct-edge,
and component absence certificates. The barrier is the prepared forest and
terminal mask, and all other search workspace is reusable. -/
def flatFindExtensionSpec (w : ℕ) : Spec (Graph × FlatSearchMarksData) where
  pre := fun (G, x) args =>
    ⨆ (ep : ℕ) (o : ℕ) (nb : ℕ) (fp : ℕ) (kp : ℕ) (ap : ℕ) (lp : ℕ) (bp : ℕ)
      (src : ℕ) (tgt : ℕ) (blk : ℕ) (work : ℕ) (out : ℕ) (h : ℕ)
      (tl : ℕ) (th : ℕ) (tv : ℕ) (tw : ℕ) (pair : ℕ) (kind : ℕ),
    let S := flatWriteMaskPrefix (flatAvailableVertexBit x.labels x.columns) x.source G.n
    let T := flatWriteMaskPrefix (flatAttachmentVertexBit G.n x.parents x.kids x.active) x.target G.n
    ⌜args = [ep, G.m, o, nb, G.n, fp, kp, ap, lp, bp, x.columns.length, src, tgt, blk, work, out,
      h, tl, th, tv, tw, pair, kind] ∧ G.IsValid ∧
      x.parents.length = G.n ∧ x.kids.length = G.n ∧ x.active.length = G.n ∧ x.labels.length = G.n ∧
      x.source.length = G.n ∧ x.target.length = G.n ∧ x.barrier.length = G.n ∧ 0 < x.columns.length ∧
      (∀ v < G.n, x.labels.getD v 0 ≤ x.columns.length) ∧
      (∀ v < G.n, flatForestDegree G.n x.parents x.kids v < 2 ^ w) ∧
      Disjoint (markSet S) (markSet T) ∧ x.columns.length + 1 < 2 ^ w ∧ G.m + G.m < 2 ^ w ∧
      o + G.n + 1 < 2 ^ w ∧ nb + start (incNbrList G) G.n < 2 ^ w ∧
      src + G.n < 2 ^ w ∧ tgt + G.n < 2 ^ w ∧ blk + G.n < 2 ^ w ∧
      work + G.n + G.n < 2 ^ w ∧ out + G.n < 2 ^ w ∧
      h + G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list ep (edgeCells G.edges) * Assn.adj o nb G.n (incNbrList G) *
    Assn.list fp x.parents * Assn.list kp x.kids * Assn.list ap x.active *
    Assn.list lp x.labels * Assn.list bp x.columns *
    Assn.list src x.source * Assn.list tgt x.target * Assn.list blk x.barrier *
    Assn.block work (G.n + G.n) * Assn.block out G.n *
    Assn.block h (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1) *
    Assn.block tl G.n * Assn.block th G.n * Assn.block tv G.n * Assn.block tw G.n *
    Assn.block pair 2 * Assn.block kind 1
  post := fun (G, x) args len =>
    ⨆ (ep : ℕ) (o : ℕ) (nb : ℕ) (fp : ℕ) (kp : ℕ) (ap : ℕ) (lp : ℕ) (bp : ℕ)
      (src : ℕ) (tgt : ℕ) (blk : ℕ) (work : ℕ) (out : ℕ) (h : ℕ)
      (tl : ℕ) (th : ℕ) (tv : ℕ) (tw : ℕ) (pair : ℕ) (kind : ℕ)
      (mode : ℕ) (vs : List ℕ),
    let S := flatWriteMaskPrefix (flatAvailableVertexBit x.labels x.columns) x.source G.n
    let T := flatWriteMaskPrefix (flatAttachmentVertexBit G.n x.parents x.kids x.active) x.target G.n
    let B := flatWriteMaskPrefix (flatBarrierVertexBit x.active x.labels) x.barrier G.n
    ⌜args = [ep, G.m, o, nb, G.n, fp, kp, ap, lp, bp, x.columns.length, src, tgt, blk, work, out,
      h, tl, th, tv, tw, pair, kind] ∧ len = vs.length ∧ vs.length ≤ G.n ∧ mode ≤ 1 ∧
      (len ≠ 0 → (mode = 0 ∧ IsEscapePath G (markSet S) (markSet T) (markSet B) vs) ∨
        (mode = 1 ∧ ∃ a b, FlatAvailablePair x.labels x.columns a b ∧
          IsEscapePath G {b} {a} (markSet B) vs)) ∧
      (len = 0 → (∀ ws, ¬ IsEscapePath G (markSet S) (markSet T) (markSet B) ws) ∧
        (∀ e < G.m, ¬ FlatAvailablePair x.labels x.columns
          (G.edges.getD e (0, 0)).1 (G.edges.getD e (0, 0)).2) ∧
        ∃ (count : ℕ) (L : List ℕ) (rows : ℕ → List ℕ)
          (low high lowSite highSite : List ℕ),
          IsCompOff G (markSet B) count L rows ∧
          FlatExtremaRep count x.columns.length (flatAllAttachmentTrace x.labels x.columns rows count)
            low high lowSite highSite ∧ ∀ c < count, ¬ (low.getD c 0 + 1 < high.getD c 0))⌝ *
    Assn.list ep (edgeCells G.edges) * Assn.adj o nb G.n (incNbrList G) *
    Assn.list fp x.parents * Assn.list kp x.kids * Assn.list ap x.active *
    Assn.list lp x.labels * Assn.list bp x.columns * Assn.block src G.n * Assn.block tgt G.n *
    Assn.list blk B * Assn.block work (G.n + G.n) * Assn.list out (padList G.n vs) *
    Assn.block h (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1) *
    Assn.block tl G.n * Assn.block th G.n * Assn.block tv G.n * Assn.block tw G.n *
    Assn.block pair 2 * (kind ↦ mode)

set_option maxHeartbeats 600000 in
/-- Trying both kinds of extension takes at most `5000n + 5000m + 7000` credits. -/
theorem flatFindExtension_meets {w : ℕ} {p : Program} {f fillP graftP disjointP : ℕ}
    (hproc : p.procs[f]? = some (flatFindExtension fillP graftP disjointP))
    (hfill : Meets w p fillP ((flatFillBlockSpec w).withCost fun x _ => 14 * x.1 + 10))
    (hgraft : Meets w p graftP ((flatFindForestGraftSpec w).withCost fun x _ =>
      600 * x.1.n + 200 * x.1.m + 400))
    (hdisjoint : Meets w p disjointP ((flatFindDisjointPathSpec w).withCost fun x _ =>
      3000 * x.1.n + 3000 * x.1.m + 4500)) :
    Meets w p f ((flatFindExtensionSpec w).withCost fun x _ =>
      5000 * x.1.n + 5000 * x.1.m + 7000) := by
  sep_enter ⟨G, x⟩ with hG hparents hkids hactive hlabels hsource htarget hbarrier hcols
    hcap hdegree hdisj hcolfit hm ho hnb hsrc htgt hblk hwork hout hspace hw
  have hw1 : 1 < 2 ^ w := by wr_omega
  let S := flatWriteMaskPrefix (flatAvailableVertexBit x.labels x.columns) x.source G.n
  let T := flatWriteMaskPrefix (flatAttachmentVertexBit G.n x.parents x.kids x.active) x.target G.n
  let B := flatWriteMaskPrefix (flatBarrierVertexBit x.active x.labels) x.barrier G.n
  have hSL : S.length = G.n := (flatWriteMaskPrefix_length _ _ _).trans hsource
  have hTL : T.length = G.n := (flatWriteMaskPrefix_length _ _ _).trans htarget
  have hBL : B.length = G.n := (flatWriteMaskPrefix_length _ _ _).trans hbarrier
  sep_step from (G.n + G.n, 0)
  sep_step from (G.n, 0)
  sep_step from (G, x)
  sep_apply (Assn.list_le_block (a := src) hSL)
  sep_apply (Assn.list_le_block (a := tgt) hTL)
  sep_step
  · sep_apply Assn.block_succ kind 0
    simp only [Assn.block_zero]
    sep_run
    exact fun hne => Or.inl ⟨rfl, h_4 hne⟩
  · have hnoGraft := h_3 hcond
    sep_step
    sep_apply (Assn.list_le_block (a := out) (length_padList h_2))
    sep_step from (G, B, x.labels, x.columns)
    sep_apply (Assn.list_le_block (a := pair) (l := [a, b]) (n := 2) rfl)
    sep_apply Assn.block_succ kind 0
    simp only [Assn.block_zero]
    sep_run
    · intro hz
      exact ⟨hnoGraft, (h_7 hz).1, (h_7 hz).2⟩
    · intro hnonempty
      have hdata := h_6 hnonempty
      exact Or.inr ⟨rfl, a, b, hdata.2.2.1, hdata.2.2.2⟩

/-- One module tries both extension kinds, sharing the existing escape BFS. -/
def flatFindExtensionMod : Module String :=
  ⟨[("flat_find_extension", fun idx => flatFindExtension (idx "flat_pair_fill")
      (idx "flat_find_forest_graft") (idx "flat_find_disjoint_path")),
    ("flat_find_forest_graft", fun idx => flatFindForestGraft
      (idx "flat_prepare_search_marks") (idx "flat_escape_bfs"))] ++
    flatSearchMarksMod.procs ++ flatDisjointPathMod.procs⟩

/-- Every placing program implements the complete extension search with its
explicit linear bound. -/
theorem flatFindExtensionMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 1 < 2 ^ w) (hp : flatFindExtensionMod.Placed p idx) :
    Meets w p (idx "flat_find_extension")
      ((flatFindExtensionSpec w).withCost fun x _ =>
        5000 * x.1.n + 5000 * x.1.m + 7000) := by
  have hm : flatSearchMarksMod.Placed p idx := by
    intro n b hb
    exact hp n b (List.mem_append_left _ (List.mem_append_right _ hb))
  have hd : flatDisjointPathMod.Placed p idx := by
    intro n b hb
    exact hp n b (List.mem_append_right _ hb)
  have hpairs : flatPairEscapeMod.Placed p idx := by
    intro n b hb
    exact hd n b (List.mem_append_right _ hb)
  have he : flatEscapeMod.Placed p idx := by
    intro n b hb
    exact hpairs n b (List.mem_append_right _ hb)
  apply flatFindExtension_meets
  · exact hp.get (n := "flat_find_extension")
      (b := fun idx => flatFindExtension (idx "flat_pair_fill")
        (idx "flat_find_forest_graft") (idx "flat_find_disjoint_path"))
      (by first | mem_step | simp [flatFindExtensionMod])
  · exact flatFillBlock_meets (hpairs.get (n := "flat_pair_fill")
      (b := fun _ => fill) (by first | mem_step | simp [flatPairEscapeMod]))
  · apply flatFindForestGraft_meets
    · exact hp.get (n := "flat_find_forest_graft")
        (b := fun idx => flatFindForestGraft (idx "flat_prepare_search_marks") (idx "flat_escape_bfs"))
        (by first | mem_step | simp [flatFindExtensionMod])
    · exact flatSearchMarksMod_meets hm
    · exact flatEscapeMod_meets he
  · exact flatDisjointPathMod_meets hw hd

/-- The extension search is deterministic and has distinct procedure names. -/
theorem flatFindExtensionMod_deterministic :
    flatFindExtensionMod.NoRand ∧ flatFindExtensionMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    rcases List.mem_append.mp hmem with hl | hd
    · rcases List.mem_append.mp hl with hm | hmarks
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · simp [flatFindExtension, Stmt.NoRand]
        · simp [flatFindForestGraft, Stmt.NoRand]
      · exact flatSearchMarksMod_deterministic.1 pair hmarks idx
    · exact flatDisjointPathMod_deterministic.1 pair hd idx
  · decide

end

end MinorDecomp.Wall

module

public import MinorDecomp.Torso.Lemma61VortexProcs
public import MinorDecomp.Flow.ProgramDefs
public import MinorDecomp.Wram.Module
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM algorithm for Lemma 6.1 (An almost embedded supergraph of the torso)

This file completes the Word-RAM implementation and verification of **Lemma 6.1** (Section 6):

1. `vortProcessOne`: processes one vortex cell `c` by calling `vortBuildLoc`, `orderedBagsMain`
   (Lemma 11.1), and `vortEmitOne`, collapsing all scratch memory back into a contiguous
   `Assn.block`.
2. `lemma61VortLoop`: scans all cells of `R.cells`, skipping non-vortex cells (`ports.length < 4`)
   and running `vortProcessOne` on every vortex cell.
3. `lemma61MarkNodes`: marks all labeled nodes of `R.map` in `k0Mark[0..J.n-1]`.
4. `lemma61Main`: combines `ordCellsBuildMap` (`lemma61ChordsMod`), `lemma61VortLoop`, and apex/node
   marking to construct `(k0Mark, E₀.encode)` with 100% block-preserving memory management and
   `O((σ + 1)^2 * (J.n + R.encode.length + A.length + 1) * (log(J.n + 1) + 1))` running time.
5. `lemma61Mod`, `lemma61Mod_noRand`: linkable deterministic Word-RAM module.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram MinorDecomp.Flow

/-! ## Private helpers -/

private lemma block_split_a (a k m : ℕ) :
    Assn.block a (k + m) = Assn.block a k * Assn.block (a + k) m :=
  Assn.block_add a k m

private lemma block_add_eq_a {a b k m : ℕ} (h : b = a + k) :
    Assn.block a k * Assn.block b m = Assn.block a (k + m) := by
  subst h; exact (Assn.block_add a k m).symm

private lemma pt_le_block_a (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  simpa [Assn.list_singleton] using Assn.list_le_block (a := a) (l := [v]) rfl

private lemma graph_encode_split_a (p : ℕ) (G : Graph) :
    Assn.list p G.encode = (p ↦ G.n) * (p + 1 ↦ G.m) * Assn.list (p + 2) (edgeCells G.edges) := by
  have h1 : G.encode = G.n :: G.m :: edgeCells G.edges := rfl
  rw [h1, Assn.list_cons, Assn.list_cons, show p + 1 + 1 = p + 2 by wr_omega, mul_assoc]

private lemma markListRun_append (ms xs ys : List ℕ) :
    markListRun ms (xs ++ ys) = markListRun (markListRun ms xs) ys := by
  unfold markListRun
  exact List.foldl_append

private lemma list_split_flatMap_cell_a (p : ℕ) (cs : List Cell) {i : ℕ} (hi : i < cs.length) :
    Assn.list p (cs.flatMap Cell.encode) =
      Assn.list p ((cs.take i).flatMap Cell.encode) *
      Assn.list (p + ((cs.take i).flatMap Cell.encode).length) (cs[i]'hi).encode *
      Assn.list (p + ((cs.take i).flatMap Cell.encode).length + (cs[i]'hi).encode.length)
        ((cs.drop (i + 1)).flatMap Cell.encode) := by
  have hcat : cs = cs.take i ++ [cs[i]'hi] ++ cs.drop (i + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  conv_lhs => rw [hcat, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  simp only [Assn.list_append, List.length_append, ← Nat.add_assoc]

private lemma flatMap_cell_take_succ (cs : List Cell) {i : ℕ} (hi : i < cs.length) :
    (cs.take (i + 1)).flatMap Cell.encode = (cs.take i).flatMap Cell.encode ++ (cs[i]'hi).encode := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.flatMap_append,
    List.flatMap_singleton]

private lemma surfaceWords_split (p : ℕ) (A : List ℕ) (R : SurfaceRendition) :
    Assn.list p (surfaceWords A R) =
      (p ↦ A.length) *
      Assn.list (p + 1) A *
      Assn.list (p + 1 + A.length) R.encode := by
  unfold surfaceWords encList
  rw [Assn.list_append, Assn.list_cons, List.length_cons, mul_assoc,
    show p + (A.length + 1) = p + 1 + A.length by wr_omega]
  ac_rfl

private lemma surfaceRendition_encode_split_a (p : ℕ) (R : SurfaceRendition) :
    Assn.list p R.encode =
      Assn.list p R.map.encode *
      (p + (1 + 4 * R.map.F) ↦ R.cells.length) *
      Assn.list (p + (1 + 4 * R.map.F) + 1) (R.cells.flatMap Cell.encode) := by
  unfold SurfaceRendition.encode
  have hlen : R.map.encode.length = 1 + 4 * R.map.F := by
    simp [NodeMap.encode, Map.encode]; wr_omega
  rw [Assn.list_append, hlen, Assn.list_cons, mul_assoc]

private lemma nodeMap_encode_split_a (p : ℕ) (M : NodeMap) :
    Assn.list p M.encode =
      (p ↦ M.F) *
      Assn.list (p + 1) (List.ofFn fun z : Fin M.F => (M.t0 z).1) *
      Assn.list (p + 1 + M.F) (List.ofFn fun z : Fin M.F => (M.t1 z).1) *
      Assn.list (p + 1 + M.F + M.F) (List.ofFn fun z : Fin M.F => (M.t2 z).1) *
      Assn.list (p + 1 + M.F + M.F + M.F) (List.ofFn fun z : Fin M.F => labCode (M.lab z)) := by
  unfold NodeMap.encode Map.encode
  simp only [List.cons_append, Assn.list_cons, Assn.list_append, List.length_append, List.length_ofFn,
    ← Nat.add_assoc]
  ac_rfl

/-! ## 1. `vortProcessOne`: process a single vortex cell end-to-end -/

/-- Process one vortex cell `c` at `cPtr`:
1. Calls `buildLocP` (`vortBuildLoc`) to construct the compact local society `S_loc` at `workH`.
2. Calls `ordBagsP` (`orderedBagsMain`) on `S_loc` with depth bound `σ`.
3. Calls `emitOneP` (`vortEmitOne`) to mark `W.verts` in `k0Mark` and emit `W.encode` at `outCur`.
4. Updates `stPtr[0] := outEnd`, `stPtr[1] := hNext`, `stPtr[2] := vCnt + 1`.
Returns `nextCell = cPtr + c.encode.length`. -/
wram_def vortProcessOne (buildLocP ordBagsP emitOneP : ℕ)
    (jPtr, n, σ, cPtr, vmap, k0Mark, stPtr) {
  outCur := mem[stPtr]
  workH := mem[stPtr + 1]
  vCnt := mem[stPtr + 2]
  kP := mem[cPtr]
  vPtr := cPtr + 1 + kP
  vLen := mem[vPtr]
  ePtr := vPtr + 1 + vLen
  eLen := mem[ePtr]
  nextCell := ePtr + 1 + eLen + 1
  nLoc := buildLocP(jPtr, n, cPtr, vmap, workH)
  gLoc := workH + vLen
  ysLoc := gLoc + 2 + eLen + eLen
  ordH := ysLoc + kP
  hNext := ordBagsP(gLoc, ysLoc, kP, σ, ordH)
  outEnd := emitOneP(cPtr, workH, ordH, k0Mark, outCur)
  mem[stPtr] := outEnd
  mem[stPtr + 1] := hNext
  mem[stPtr + 2] := vCnt + 1
  return nextCell
}

/-- Input bundle for `vortProcessOne`. -/
structure VortProcessOneInput where
  J : Graph
  A : Finset ℕ
  R : SurfaceRendition
  c : Cell
  σ : ℕ
  k0Mark : List ℕ
  vCnt : ℕ
  outCur : ℕ
  workH : ℕ
  outCap : ℕ
  r : ℕ

/-- Space budget for one vortex cell in `vortProcessOne`:
`vortBuildLocSpace c + orderedBagsSpace σ |c.verts.toFinset| |c.edges| |c.ports|`. -/
def vortOneSpace (σ : ℕ) (c : Cell) : ℕ :=
  vortBuildLocSpace c + orderedBagsSpace σ c.verts.toFinset.card c.edges.length c.ports.length

/-- Specification of `vortProcessOne` (100% block-preserving on `[workH, workH + used)`). -/
def vortProcessOneSpec (w : ℕ) : Spec VortProcessOneInput where
  pre := fun s args => ⨆ (jPtr : ℕ) (cPtr : ℕ) (vmap : ℕ) (k0Ptr : ℕ) (stPtr : ℕ),
    let nLoc := s.c.verts.toFinset.card
    let eCap := 5 + (2 * (2 * s.σ + 1) ^ 2 + 2 * s.σ + 4) * nLoc
    ⌜args = [jPtr, s.J.n, s.σ, cPtr, vmap, k0Ptr, stPtr] ∧
      s.R.IsRenditionOff s.J s.A ∧ s.c ∈ s.R.cells ∧ s.c.IsVortex ∧
      (s.c.toSociety s.J).depth ≤ s.σ ∧
      s.k0Mark.length = s.J.n ∧
      eCap ≤ s.outCap ∧
      s.J.n + 1 < 2 ^ w ∧ s.σ + 1 < 2 ^ w ∧ 2 < 2 ^ w ∧
      s.vCnt + 1 < 2 ^ w ∧
      jPtr + s.J.encode.length < 2 ^ w ∧
      cPtr + s.c.encode.length < 2 ^ w ∧
      s.outCur + s.outCap < 2 ^ w ∧
      s.workH + vortOneSpace s.σ s.c < 2 ^ w⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list cPtr s.c.encode *
    Assn.list vmap (List.replicate s.J.n s.J.n) *
    Assn.list k0Ptr s.k0Mark *
    (stPtr ↦ s.outCur) * (stPtr + 1 ↦ s.workH) * (stPtr + 2 ↦ s.vCnt) *
    Assn.block s.outCur s.outCap *
    Assn.tank s.workH (vortOneSpace s.σ s.c + s.r)
  post := fun s args nextCell => ⨆ (jPtr : ℕ) (cPtr : ℕ) (vmap : ℕ) (k0Ptr : ℕ) (stPtr : ℕ)
      (W : Vortex) (used : ℕ),
    ⌜args = [jPtr, s.J.n, s.σ, cPtr, vmap, k0Ptr, stPtr] ∧
      nextCell = cPtr + s.c.encode.length ∧
      W.encode.length ≤ s.outCap ∧
      used ≤ vortOneSpace s.σ s.c ∧
      VortexResult s.J s.c s.σ W⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list cPtr s.c.encode *
    Assn.list vmap (List.replicate s.J.n s.J.n) *
    Assn.list k0Ptr (markListRun s.k0Mark W.verts) *
    (stPtr ↦ s.outCur + W.encode.length) * (stPtr + 1 ↦ s.workH + used) * (stPtr + 2 ↦ s.vCnt + 1) *
    Assn.list s.outCur W.encode *
    Assn.block (s.outCur + W.encode.length) (s.outCap - W.encode.length) *
    Assn.block s.workH used *
    Assn.tank (s.workH + used) (vortOneSpace s.σ s.c - used + s.r)

set_option maxHeartbeats 800000 in
theorem vortProcessOne_meets {w : ℕ} {p : Program} {f buildLocP ordBagsP emitOneP Kord : ℕ}
    (hp : p.procs[f]? = some (vortProcessOne buildLocP ordBagsP emitOneP))
    (hbuild : Meets w p buildLocP ((vortBuildLocSpec w).withCost fun s _ =>
      140 * (s.c.verts.length + s.c.edges.length + s.c.ports.length) + 250))
    (hord : Meets w p ordBagsP ((orderedBagsSpec w).withCost fun x _ =>
      Kord * orderedBagsCostShape x.d x.F.graph.n x.F.graph.m x.F.sites.length))
    (hemit : Meets w p emitOneP ((vortEmitOneSpec w).withCost fun s _ =>
      (70 * (s.bound * s.bound) + 140 * s.bound + 310) * s.c.ports.length +
        80 * s.retAll.length + 300)) :
    Meets w p f ((vortProcessOneSpec w).withCost fun s _ =>
      Kord * orderedBagsCostShape s.σ s.c.verts.toFinset.card s.c.edges.length s.c.ports.length +
        (70 * ((2 * s.σ + 1) * (2 * s.σ + 1)) + 140 * (2 * s.σ + 1) + 310) * s.c.ports.length +
        220 * (s.c.verts.length + s.c.edges.length + s.c.ports.length) + 700) := by
  sep_enter s with hR hc hvo hdepth hk0Len houtCap hnFit hσFit hw2 hvCntFit hjFit hcFit houtFit hworkFit
  wr_set outCur := s.outCur
  wr_set workH := s.workH
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set blSp := vortBuildLocSpace s.c
  have hbl_def : blSp = s.c.verts.length + (2 + 2 * s.c.edges.length) + s.c.ports.length := by
    unfold blSp vortBuildLocSpace; wr_omega
  have hc_enc_len := l61_cell_encode_length s.c
  wr_set nLoc := s.c.verts.toFinset.card
  wr_set ordSp := orderedBagsSpace s.σ nLoc s.c.edges.length s.c.ports.length
  have hsp_eq : vortOneSpace s.σ s.c + s.r = blSp + (ordSp + s.r) := by
    unfold vortOneSpace; dsimp only [blSp, ordSp, nLoc]; wr_omega
  rw [hsp_eq]
  sep_apply Assn.tank_take workH blSp (ordSp + s.r)
  sep_apply Assn.list_le_block (a := workH) (List.length_replicate (n := blSp) (a := 0))
  sep_apply cell_encode_split cPtr s.c
  sep_step -- outCur
  sep_step -- workH
  sep_step -- vCnt
  sep_step with hkP; subst hkP -- kP
  sep_step with hvPtr; subst hvPtr -- vPtr
  sep_step with hvLen; subst hvLen -- vLen
  sep_step with hePtr; subst hePtr -- ePtr
  sep_step with heLen; subst heLen -- eLen
  sep_step with hnextCell; subst hnextCell -- nextCell
  sep_apply (cell_encode_split cPtr s.c).symm
  have hverts_lt : ∀ v ∈ s.c.verts, v < s.J.n := fun v hv =>
    Finset.mem_range.mp (Finset.sdiff_subset (hR.cell_verts_subset hc hv))
  have hports_lt : ∀ p ∈ s.c.ports, p < s.J.n := fun p hp =>
    hverts_lt p (hR.cell_ports_subset_verts hc hp)
  have hedges_lt : ∀ ej ∈ s.c.edges, ej < s.J.m ∧
      (s.J.edges.getD ej (0, 0)).1 < s.J.n ∧ (s.J.edges.getD ej (0, 0)).2 < s.J.n := by
    intro ej hej
    obtain ⟨hjm, h1, h2⟩ := hR.cell_edge_ends hc hej
    rw [List.getD_eq_getElem _ _ hjm]
    exact ⟨hjm, hverts_lt _ h1, hverts_lt _ h2⟩
  have hbl_fit : workH + blSp < 2 ^ w := by unfold vortOneSpace at hworkFit; dsimp only [blSp] at *; wr_omega
  sep_step from ⟨s.J, s.c⟩ with hvm hnLoc -- buildLocP
  subst hnLoc
  wr_set orig := dedupFirst s.c.verts
  wr_set Sloc := mkLocalVortexSociety s.J s.c orig vm
  have horig_eq : orig.toFinset = s.c.verts.toFinset := dedupFirst_toFinset s.c.verts
  have horig_card : orig.length = s.c.verts.toFinset.card := dedupFirst_length_eq_card s.c.verts
  have hSloc_val : Sloc.IsValid := mkLocalVortexSociety_isValid hR hc hvm horig_eq
  have hSloc_depth : Sloc.depth ≤ s.σ := (mkLocalVortexSociety_depth_le hR hc hvm horig_eq).trans hdepth
  have hSloc_ne : Sloc.sites ≠ [] := by
    intro h; have := congrArg List.length h
    simp only [Sloc, mkLocalVortexSociety, List.length_map, List.length_nil] at this
    unfold Cell.IsVortex at hvo; wr_omega
  have hSloc_n : Sloc.graph.n = orig.length := rfl
  have hSloc_m : Sloc.graph.m = s.c.edges.length := by simp [Sloc, mkLocalVortexSociety, Graph.m]
  have hSloc_t : Sloc.sites.length = s.c.ports.length := by simp [Sloc, mkLocalVortexSociety]
  sep_step with hgLoc; subst hgLoc -- gLoc
  sep_step with hysLoc; subst hysLoc -- ysLoc
  sep_step with hordH; subst hordH -- ordH
  have hys_addr : workH + s.c.verts.length + 2 + s.c.edges.length + s.c.edges.length =
      workH + s.c.verts.length + (1 + 1 + (s.c.edges.length + s.c.edges.length)) := by wr_omega
  have hordH_addr : workH + s.c.verts.length + 2 + s.c.edges.length + s.c.edges.length + s.c.ports.length =
      workH + blSp := by unfold blSp vortBuildLocSpace; wr_omega
  rw [hordH_addr, hys_addr]
  have hord_fit : workH + blSp + orderedBagsSpace s.σ Sloc.graph.n Sloc.graph.m Sloc.sites.length < 2 ^ w := by
    rw [hSloc_n, horig_card, hSloc_m, hSloc_t]; unfold vortOneSpace at hworkFit; dsimp only [blSp] at *; wr_omega
  have hgLoc_fit : workH + s.c.verts.length + 1 + 1 < 2 ^ w := by
    unfold vortOneSpace vortBuildLocSpace at hworkFit; wr_omega
  have hordSp_eq : ordSp = orderedBagsSpace s.σ Sloc.graph.n Sloc.graph.m Sloc.sites.length := by
    rw [hSloc_n, horig_card, hSloc_m, hSloc_t]
  rw [hordSp_eq]
  sep_step from ⟨Sloc, s.σ, s.r⟩
    with hhNext hused_le hbp_len hDs_len hPs_len hB_len hPD hsites hadh hlist hret_inter hret_card
      hpriv_uniq hopen_sub hret_nd hret_len hret_fin hrm_len hrm_iff hremOrd -- ordBagsP
  -- Lift `orderedBagsMain` output to `W : Vortex` with `VortexResult s.J s.c s.σ W`
  wr_set W := liftedVortex s.c orig retAll Ds
  have hVres : VortexResult s.J s.c s.σ W :=
    vortexResult_of_orderedBags hR hc hvm horig_eq hDs_len hPs_len hPD hsites hadh
      (fun i => ⟨(hlist i).1, (hlist i).2.2.2.1, (hlist i).2.2.2.2.1⟩) hret_nd hret_len hret_fin
  have hW_len_le : W.encode.length ≤ s.outCap := hVres.2.2.2.2.2.2.1.trans houtCap
  have hout_split : s.outCap = W.encode.length + (s.outCap - W.encode.length) := by wr_omega
  rw [hout_split]
  sep_apply block_split_a outCur W.encode.length (s.outCap - W.encode.length)
  -- Prepare preconditions for `vortEmitOne`
  have hret_lt : ∀ x ∈ retAll, x < orig.length := by
    intro x hx
    have hx' : x ∈ retainedSet Sloc.sites (ordBagsOf Ds Ps) := hret_fin ▸ List.mem_toFinset.mpr hx
    simp only [retainedSet, Finset.mem_union, List.mem_toFinset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_inter] at hx'
    rcases hx' with hxS | ⟨k, hk, hxk, _⟩
    · exact hSloc_val.2.2 x hxS
    · have hk' : k < (ordBagsOf Ds Ps).length := by wr_omega
      rw [List.getD_eq_getElem _ _ hk'] at hxk
      exact Finset.mem_range.mp (hPD.2.2.1 ⟨k, hk'⟩ hxk)
  have hD_all : ∀ D ∈ Ds, D.length ≤ 2 * s.σ + 1 ∧ ∀ x ∈ D, x < orig.length := by
    intro D hD
    rcases List.mem_iff_getElem.mp hD with ⟨i, hi, rfl⟩
    have hi' : i < Sloc.sites.length := hDs_len ▸ hi
    have hli := hlist ⟨i, hi'⟩
    rw [List.getD_eq_getElem _ _ hi] at hli
    refine ⟨hli.2.2.2.2.1, fun x hx => ?_⟩
    have hx' : x ∈ retainedBag Sloc.sites (ordBagsOf Ds Ps) i := hli.2.2.2.1 ▸ List.mem_toFinset.mpr hx
    rw [hret_inter ⟨i, hi'⟩] at hx'
    exact hret_lt x (List.mem_toFinset.mp (hret_fin.symm ▸ (Finset.mem_inter.mp hx').1))
  have horig_k0 : ∀ v ∈ orig, v < s.k0Mark.length := fun v hv => by
    rw [hk0Len]; exact hvm.2.2.1 v hv
  have hordH_fit : workH + blSp + 1 + s.c.ports.length + s.c.ports.length + s.c.ports.length < 2 ^ w := by
    unfold orderedBagsSpace at hord_fit; rw [hSloc_t] at hord_fit; wr_omega
  have houtW_fit : outCur + W.encode.length < 2 ^ w := by wr_omega
  have hbp_len' : bagPtrs.length = s.c.ports.length := hbp_len.trans hSloc_t
  have hDs_len' : Ds.length = s.c.ports.length := hDs_len.trans hSloc_t
  have hPs_len' : Ps.length = s.c.ports.length := hPs_len.trans hSloc_t
  sep_step from ⟨s.c, orig, bagPtrs, Ds, Ps, retAll, s.k0Mark, 2 * s.σ + 1⟩ with houtEnd -- emitOneP
  subst houtEnd
  sep_step -- mem[stPtr] := outEnd
  sep_step -- mem[stPtr + 1] := hNext
  sep_step -- mem[stPtr + 2] := vCnt + 1
  -- Collapse `[workH, workH + blSp + used)` into `Assn.block workH (blSp + used)`!
  have hblk_bl :
      Assn.list workH orig *
      Assn.block (workH + orig.length) (s.c.verts.length - orig.length) *
      Assn.list (workH + s.c.verts.length) Sloc.graph.encode *
      Assn.list (workH + s.c.verts.length + (1 + 1 + (s.c.edges.length + s.c.edges.length))) Sloc.sites ≤
      Assn.block workH blSp := by
    have hded_le : orig.length ≤ s.c.verts.length := dedupFirst_length_le _
    have b1 := Assn.list_le_block (a := workH) (l := orig) rfl
    have b2 := Assn.list_le_block (a := workH + s.c.verts.length) (graph_encode_length Sloc.graph)
    have b3 := Assn.list_le_block
      (a := workH + s.c.verts.length + (1 + 1 + (s.c.edges.length + s.c.edges.length))) hSloc_t
    have hle1 := Assn.mul_le_mul_of_le b1 (le_refl (Assn.block (workH + orig.length) (s.c.verts.length - orig.length)))
    have hle2 := Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hle1 b2) b3
    refine hle2.trans_eq ?_
    rw [block_add_eq_a (by wr_omega), block_add_eq_a (by wr_omega), block_add_eq_a (by rw [hSloc_m]; wr_omega)]
    congr 1; unfold blSp vortBuildLocSpace; rw [hSloc_m]; wr_omega
  sep_apply hblk_bl
  have hnext_c : cPtr + 1 + s.c.ports.length + 1 + s.c.verts.length + 1 + s.c.edges.length + 1 =
      cPtr + s.c.encode.length := by rw [l61_cell_encode_length]; wr_omega
  have hused_tot : blSp + used ≤ vortOneSpace s.σ s.c := by
    unfold vortOneSpace; dsimp only [blSp] at *; rw [hSloc_n, horig_card, hSloc_m, hSloc_t] at hused_le; wr_omega
  have htank_rem : orderedBagsSpace s.σ Sloc.graph.n Sloc.graph.m Sloc.sites.length - used + s.r =
      vortOneSpace s.σ s.c - (blSp + used) + s.r := by
    unfold vortOneSpace; dsimp only [blSp] at *; rw [hSloc_n, horig_card, hSloc_m, hSloc_t]; wr_omega
  have haddr_tot : workH + blSp + used = workH + (blSp + used) := by wr_omega
  have hremOrd' :
      ((workH + blSp ↦ retAll.length) *
        Assn.list (workH + blSp + 1) bagPtrs *
        Assn.list (workH + blSp + 1 + s.c.ports.length) (Ds.map List.length) *
        Assn.list (workH + blSp + 1 + s.c.ports.length + s.c.ports.length)
          (List.zipWith (fun D P => D.length + P.length) Ds Ps) *
        Assn.list (workH + blSp + 1 + s.c.ports.length + s.c.ports.length + s.c.ports.length) retAll *
        Assn.block (workH + blSp + 1 + s.c.ports.length + s.c.ports.length + s.c.ports.length + retAll.length)
          (Sloc.graph.n - retAll.length) *
        Assn.list (workH + blSp + 1 + s.c.ports.length + s.c.ports.length + s.c.ports.length + Sloc.graph.n)
          retMark *
        bagsAssn bagPtrs Ds Ps) * rem ≤ Assn.block (workH + blSp) used := by
    simpa [hSloc_t] using hremOrd
  rw [hnext_c, htank_rem, haddr_tot, hhNext, haddr_tot]
  sep_run
  calc _ ≤ Assn.gc * (Assn.block workH blSp * Assn.block (workH + blSp) used) := by
          refine Assn.mul_le_mul_of_le (Assn.credits_le_gc (by
            rw [hSloc_n, horig_card, hSloc_m, hSloc_t]
            have hret_v : retAll.length ≤ s.c.verts.length := by
              have h1 := dedupFirst_length_le s.c.verts
              dsimp only [orig] at horig_card hSloc_n
              wr_omega
            dsimp only [nLoc]
            wr_omega)) ?_
          calc _ = Assn.block workH blSp *
                (((workH + blSp ↦ retAll.length) *
                  Assn.list (workH + blSp + 1) bagPtrs *
                  Assn.list (workH + blSp + 1 + s.c.ports.length) (Ds.map List.length) *
                  Assn.list (workH + blSp + 1 + s.c.ports.length + s.c.ports.length)
                    (List.zipWith (fun D P => D.length + P.length) Ds Ps) *
                  Assn.list (workH + blSp + 1 + s.c.ports.length + s.c.ports.length + s.c.ports.length) retAll *
                  Assn.block (workH + blSp + 1 + s.c.ports.length + s.c.ports.length + s.c.ports.length + retAll.length)
                    (Sloc.graph.n - retAll.length) *
                  Assn.list (workH + blSp + 1 + s.c.ports.length + s.c.ports.length + s.c.ports.length + Sloc.graph.n)
                    retMark *
                  bagsAssn bagPtrs Ds Ps) * rem) := by
                    simp only [hSloc_t]; ac_rfl
            _ ≤ Assn.block workH blSp * Assn.block (workH + blSp) used :=
                Assn.mul_le_mul_of_le le_rfl hremOrd'
    _ = Assn.block workH (blSp + used) * Assn.gc := by
          rw [← Assn.block_add workH blSp used, mul_comm]

/-! ## 2. `lemma61VortLoop`: scan all cells and process every vortex cell -/

/-- Scan all `cCnt` cells of `R.cells` starting at `cellsPtr`: skip non-vortex cells (`kP < 4`)
and call `procOneP` (`vortProcessOne`) on every vortex cell (`4 ≤ kP`). Returns `vCnt`. -/
wram_def lemma61VortLoop (procOneP : ℕ) (jPtr, n, σ, cellsPtr, cCnt, vmap, k0Mark, stPtr) {
  cur := cellsPtr
  for i in 0 .. cCnt {
    kP := mem[cur]
    if kP < 4 {
      vPtr := cur + 1 + kP
      vLen := mem[vPtr]
      ePtr := vPtr + 1 + vLen
      eLen := mem[ePtr]
      cur := ePtr + 1 + eLen + 1
      vPtr := 0
      vLen := 0
      ePtr := 0
      eLen := 0
    } else {
      cur := procOneP(jPtr, n, σ, cur, vmap, k0Mark, stPtr)
    }
    kP := 0
  }
  vCnt := mem[stPtr + 2]
  return vCnt
}

/-- Helper: vortex cells in a list `cs`. -/
def vortexCellsOf (cs : List Cell) : List Cell :=
  cs.filter fun c => decide (4 ≤ c.ports.length)

private lemma vortexCellsOf_eq (R : SurfaceRendition) :
    vortexCellsOf R.cells = R.vortices := rfl

private lemma vortexCellsOf_take_succ {cs : List Cell} {i : ℕ} (hi : i < cs.length) :
    vortexCellsOf (cs.take (i + 1)) =
      if 4 ≤ (cs[i]'hi).ports.length then vortexCellsOf (cs.take i) ++ [cs[i]'hi]
      else vortexCellsOf (cs.take i) := by
  unfold vortexCellsOf
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append]
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
  split_ifs <;> simp

/-- Remaining output capacity needed for vortex cells in `cs.drop i`. -/
def remOutCap (σ : ℕ) (cs : List Cell) (i : ℕ) : ℕ :=
  ((vortexCellsOf (cs.drop i)).map fun c =>
    5 + (2 * (2 * σ + 1) ^ 2 + 2 * σ + 4) * c.verts.toFinset.card).sum

/-- Remaining work space needed for vortex cells in `cs.drop i`. -/
def remWorkSpace (σ : ℕ) (cs : List Cell) (i : ℕ) : ℕ :=
  ((vortexCellsOf (cs.drop i)).map fun c => vortOneSpace σ c).sum

/-- Remaining cost of `lemma61VortLoop` on `cs.drop i`. -/
def remVortLoopCost (Kord σ : ℕ) (cs : List Cell) (i : ℕ) : ℕ :=
  ((cs.drop i).map fun c =>
    if 4 ≤ c.ports.length then
      Kord * orderedBagsCostShape σ c.verts.toFinset.card c.edges.length c.ports.length +
        (70 * ((2 * σ + 1) * (2 * σ + 1)) + 140 * (2 * σ + 1) + 310) * c.ports.length +
        220 * (c.verts.length + c.edges.length + c.ports.length) + 800
    else 100).sum

private lemma remOutCap_step (σ : ℕ) (cs : List Cell) {i : ℕ} (hi : i < cs.length) :
    remOutCap σ cs i =
      (if 4 ≤ (cs[i]'hi).ports.length then
        5 + (2 * (2 * σ + 1) ^ 2 + 2 * σ + 4) * (cs[i]'hi).verts.toFinset.card
      else 0) + remOutCap σ cs (i + 1) := by
  unfold remOutCap vortexCellsOf
  rw [List.drop_eq_getElem_cons hi, List.filter_cons]
  by_cases h : 4 ≤ (cs[i]'hi).ports.length <;> simp [h]

private lemma remWorkSpace_step (σ : ℕ) (cs : List Cell) {i : ℕ} (hi : i < cs.length) :
    remWorkSpace σ cs i =
      (if 4 ≤ (cs[i]'hi).ports.length then vortOneSpace σ (cs[i]'hi) else 0) +
      remWorkSpace σ cs (i + 1) := by
  unfold remWorkSpace vortexCellsOf
  rw [List.drop_eq_getElem_cons hi, List.filter_cons]
  by_cases h : 4 ≤ (cs[i]'hi).ports.length <;> simp [h]

private lemma remVortLoopCost_step (Kord σ : ℕ) (cs : List Cell) {i : ℕ} (hi : i < cs.length) :
    remVortLoopCost Kord σ cs i =
      (if 4 ≤ (cs[i]'hi).ports.length then
        Kord * orderedBagsCostShape σ (cs[i]'hi).verts.toFinset.card (cs[i]'hi).edges.length (cs[i]'hi).ports.length +
          (70 * ((2 * σ + 1) * (2 * σ + 1)) + 140 * (2 * σ + 1) + 310) * (cs[i]'hi).ports.length +
          220 * ((cs[i]'hi).verts.length + (cs[i]'hi).edges.length + (cs[i]'hi).ports.length) + 800
      else 100) + remVortLoopCost Kord σ cs (i + 1) := by
  unfold remVortLoopCost
  rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons]

/-- Input bundle for `lemma61VortLoop`. -/
structure Lemma61VortLoopInput where
  J : Graph
  A : Finset ℕ
  R : SurfaceRendition
  σ : ℕ
  k0Mark : List ℕ
  outStart : ℕ
  workStart : ℕ
  outCap : ℕ
  workCap : ℕ
  r : ℕ

/-- Specification of `lemma61VortLoop`. -/
def lemma61VortLoopSpec (w : ℕ) : Spec Lemma61VortLoopInput where
  pre := fun s args => ⨆ (jPtr : ℕ) (cellsPtr : ℕ) (vmap : ℕ) (k0Ptr : ℕ) (stPtr : ℕ),
    ⌜args = [jPtr, s.J.n, s.σ, cellsPtr, s.R.cells.length, vmap, k0Ptr, stPtr] ∧
      s.R.IsRenditionOff s.J s.A ∧ s.R.DepthAtMost s.J s.σ ∧
      s.k0Mark.length = s.J.n ∧
      remOutCap s.σ s.R.cells 0 ≤ s.outCap ∧
      remWorkSpace s.σ s.R.cells 0 ≤ s.workCap ∧
      s.J.n + 1 < 2 ^ w ∧ s.σ + 1 < 2 ^ w ∧ 4 < 2 ^ w ∧
      s.R.cells.length + 1 < 2 ^ w ∧
      jPtr + s.J.encode.length < 2 ^ w ∧
      cellsPtr + (s.R.cells.flatMap Cell.encode).length < 2 ^ w ∧
      s.outStart + s.outCap < 2 ^ w ∧
      s.workStart + s.workCap < 2 ^ w⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list cellsPtr (s.R.cells.flatMap Cell.encode) *
    Assn.list vmap (List.replicate s.J.n s.J.n) *
    Assn.list k0Ptr s.k0Mark *
    (stPtr ↦ s.outStart) * (stPtr + 1 ↦ s.workStart) * (stPtr + 2 ↦ 0) *
    Assn.block s.outStart s.outCap *
    Assn.tank s.workStart (s.workCap + s.r)
  post := fun s args vCnt => ⨆ (jPtr : ℕ) (cellsPtr : ℕ) (vmap : ℕ) (k0Ptr : ℕ) (stPtr : ℕ)
      (vortices : List Vortex) (workUsed : ℕ),
    ⌜args = [jPtr, s.J.n, s.σ, cellsPtr, s.R.cells.length, vmap, k0Ptr, stPtr] ∧
      vCnt = vortices.length ∧
      (∃ hlen : vortices.length = s.R.vortices.length,
        ∀ i : Fin s.R.vortices.length,
          VortexResult s.J s.R.vortices[i] s.σ (vortices[i.1]'(by wr_omega))) ∧
      (vortices.flatMap Vortex.encode).length ≤ s.outCap ∧
      workUsed ≤ s.workCap⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list cellsPtr (s.R.cells.flatMap Cell.encode) *
    Assn.list vmap (List.replicate s.J.n s.J.n) *
    Assn.list k0Ptr (markListRun s.k0Mark (vortices.flatMap Vortex.verts)) *
    (stPtr ↦ s.outStart + (vortices.flatMap Vortex.encode).length) *
    (stPtr + 1 ↦ s.workStart + workUsed) * (stPtr + 2 ↦ vortices.length) *
    Assn.list s.outStart (vortices.flatMap Vortex.encode) *
    Assn.block (s.outStart + (vortices.flatMap Vortex.encode).length)
      (s.outCap - (vortices.flatMap Vortex.encode).length) *
    Assn.block s.workStart workUsed *
    Assn.tank (s.workStart + workUsed) (s.workCap - workUsed + s.r)

set_option maxHeartbeats 1200000 in
theorem lemma61VortLoop_meets {w : ℕ} {p : Program} {f procOneP Kord : ℕ}
    (hp : p.procs[f]? = some (lemma61VortLoop procOneP))
    (hproc : Meets w p procOneP ((vortProcessOneSpec w).withCost fun s _ =>
      Kord * orderedBagsCostShape s.σ s.c.verts.toFinset.card s.c.edges.length s.c.ports.length +
        (70 * ((2 * s.σ + 1) * (2 * s.σ + 1)) + 140 * (2 * s.σ + 1) + 310) * s.c.ports.length +
        220 * (s.c.verts.length + s.c.edges.length + s.c.ports.length) + 700)) :
    Meets w p f ((lemma61VortLoopSpec w).withCost fun s _ =>
      remVortLoopCost Kord s.σ s.R.cells 0 + 10 * s.R.cells.length + 60) := by
  sep_enter s with hR hdepth hk0Len houtCap hworkCap hnFit hσFit hw4 hcCntFit hjFit hcellsFit houtFit hworkFit
  wr_set outStart := s.outStart
  wr_set workStart := s.workStart
  have hw2 : 2 < 2 ^ w := by wr_omega
  sep_step -- cur := cellsPtr
  have hcur0 : cellsPtr = cellsPtr + ((s.R.cells.take 0).flatMap Cell.encode).length := by simp
  have hout0 : Assn.block outStart s.outCap =
      Assn.list outStart (([] : List Vortex).flatMap Vortex.encode) *
      Assn.block (outStart + (([] : List Vortex).flatMap Vortex.encode).length)
        (s.outCap - (([] : List Vortex).flatMap Vortex.encode).length) := by simp
  have hwk0 : Assn.tank workStart (s.workCap + s.r) =
      Assn.block workStart 0 * Assn.tank (workStart + 0) (s.workCap - 0 + s.r) := by simp
  have hst0 : (stPtr ↦ outStart) * (stPtr + 2 ↦ 0) =
      (stPtr ↦ outStart + (([] : List Vortex).flatMap Vortex.encode).length) *
      (stPtr + 2 ↦ ([] : List Vortex).length) := by simp
  sep_apply hout0
  sep_apply hwk0
  sep_apply hst0
  sep_for (fun i (st : List Vortex × ℕ) =>
      let vs := st.1
      let wu := st.2
      let vPref := vortexCellsOf (s.R.cells.take i)
      ⟨[jPtr, s.J.n, s.σ, cellsPtr, s.R.cells.length, vmap, k0Ptr, stPtr,
        cellsPtr + ((s.R.cells.take i).flatMap Cell.encode).length, i, 0, 0, 0, 0, 0, 0],
        i ≤ s.R.cells.length ∧
          (∃ hlen : vs.length = vPref.length,
            ∀ j : Fin vPref.length, VortexResult s.J vPref[j] s.σ (vs[j.1]'(by wr_omega))) ∧
          (vs.flatMap Vortex.encode).length + remOutCap s.σ s.R.cells i ≤ s.outCap ∧
          wu + remWorkSpace s.σ s.R.cells i ≤ s.workCap,
        remVortLoopCost Kord s.σ s.R.cells i + 30,
        [Assn.list jPtr s.J.encode,
         Assn.list cellsPtr (s.R.cells.flatMap Cell.encode),
         Assn.list vmap (List.replicate s.J.n s.J.n),
         Assn.list k0Ptr (markListRun s.k0Mark (vs.flatMap Vortex.verts)),
         (stPtr ↦ outStart + (vs.flatMap Vortex.encode).length),
         (stPtr + 1 ↦ workStart + wu),
         (stPtr + 2 ↦ vs.length),
         Assn.list outStart (vs.flatMap Vortex.encode),
         Assn.block (outStart + (vs.flatMap Vortex.encode).length)
           (s.outCap - (vs.flatMap Vortex.encode).length),
         Assn.block workStart wu,
         Assn.tank (workStart + wu) (s.workCap - wu + s.r)]⟩) with ⟨vs, wu⟩
  · rcases hinv_1 with ⟨hvs_len, hvs_res⟩; have hout_inv := hinv_2; have hwk_inv := hinv_3
    wr_set ci := s.R.cells[i]'hhi
    have hci_mem : ci ∈ s.R.cells := List.getElem_mem hhi
    have hsplit_len : ((s.R.cells.take i).flatMap Cell.encode).length + ci.encode.length ≤
        (s.R.cells.flatMap Cell.encode).length := by
      have hcat : s.R.cells = s.R.cells.take i ++ [ci] ++ s.R.cells.drop (i + 1) := by
        rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hhi, List.take_append_drop]
      conv_rhs => rw [hcat, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
      simp [List.length_append]
    have hci_fit : cellsPtr + ((s.R.cells.take i).flatMap Cell.encode).length + ci.encode.length < 2 ^ w := by wr_omega
    have hremO := remOutCap_step s.σ s.R.cells hhi
    have hremW := remWorkSpace_step s.σ s.R.cells hhi
    have hremC := remVortLoopCost_step Kord s.σ s.R.cells hhi
    sep_apply list_split_flatMap_cell_a cellsPtr s.R.cells hhi
    sep_apply cell_encode_split (cellsPtr + ((s.R.cells.take i).flatMap Cell.encode).length) ci
    sep_step with hkP; subst hkP -- kP := mem[cur]
    sep_step -- if kP < 4
    · -- Non-vortex cell (`ci.ports.length < 4`): skip
      have hci_len := l61_cell_encode_length ci
      have hnot4 : ¬ (4 ≤ ci.ports.length) := by wr_omega
      dsimp only [ci] at hnot4
      simp only [hnot4, ↓reduceIte] at hremO hremW hremC
      sep_step; sep_step -- vPtr
      sep_step; sep_step with hvLen; subst hvLen -- vLen
      sep_step; sep_step -- ePtr
      sep_step; sep_step with heLen; subst heLen -- eLen
      sep_step; sep_step -- cur := ...
      sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- zero 4 temps
      sep_apply (cell_encode_split (cellsPtr + ((s.R.cells.take i).flatMap Cell.encode).length) ci).symm
      sep_apply (list_split_flatMap_cell_a cellsPtr s.R.cells hhi).symm
      have hcur_next : cellsPtr + ((s.R.cells.take i).flatMap Cell.encode).length + 1 + ci.ports.length +
          1 + ci.verts.length + 1 + ci.edges.length + 1 =
          cellsPtr + ((s.R.cells.take (i + 1)).flatMap Cell.encode).length := by
        rw [flatMap_cell_take_succ s.R.cells hhi, List.length_append, l61_cell_encode_length]; dsimp [ci]; wr_omega
      have hvp_next : vortexCellsOf (s.R.cells.take (i + 1)) = vortexCellsOf (s.R.cells.take i) := by
        rw [vortexCellsOf_take_succ hhi, ite_eq_right hnot4]
      subst hvPtr; subst hePtr; subst hcur
      rw [hcur_next]
      sep_run
      refine ⟨by rw [hvp_next]; exact hvs_len, fun j => ?_⟩
      have hj' : j.1 < (vortexCellsOf (s.R.cells.take i)).length := by rw [← hvp_next]; exact j.2
      have heq : (vortexCellsOf (s.R.cells.take (i + 1)))[j.1]'j.2 = (vortexCellsOf (s.R.cells.take i))[j.1]'hj' :=
        List.getElem_of_eq hvp_next j.2
      simpa only [Fin.getElem_fin, heq] using hvs_res ⟨j.1, hj'⟩
    · -- Vortex cell (`4 ≤ ci.ports.length`): call `procOneP`
      have hge4 : 4 ≤ ci.ports.length := by wr_omega
      dsimp only [ci] at hge4
      simp only [hge4, ↓reduceIte] at hremO hremW hremC
      sep_apply (cell_encode_split (cellsPtr + ((s.R.cells.take i).flatMap Cell.encode).length) ci).symm
      have hci_vo : ci.IsVortex := hge4
      have hci_vmem : ci ∈ s.R.vortices := SurfaceRendition.mem_vortices_iff.mpr ⟨hci_mem, hci_vo⟩
      have hci_dep : (ci.toSociety s.J).depth ≤ s.σ := hdepth ci hci_vmem
      have hvs_le_cnt : vs.length ≤ s.R.cells.length := by
        rw [hvs_len]; exact (List.length_filter_le _ _).trans (by simp)
      have htk_split : s.workCap - wu + s.r = vortOneSpace s.σ ci + (s.workCap - wu - vortOneSpace s.σ ci + s.r) := by
        dsimp only [ci]; wr_omega
      rw [htk_split]
      have hk0_cur_len : (markListRun s.k0Mark (vs.flatMap Vortex.verts)).length = s.J.n := by
        rw [length_markListRun, hk0Len]
      have hwk_ci : workStart + wu + vortOneSpace s.σ ci < 2 ^ w := by dsimp only [ci] at *; wr_omega
      have hout_ci : 5 + (2 * (2 * s.σ + 1) ^ 2 + 2 * s.σ + 4) * ci.verts.toFinset.card ≤
          s.outCap - (vs.flatMap Vortex.encode).length := by dsimp only [ci] at *; wr_omega
      sep_step from ⟨s.J, s.A, s.R, ci, s.σ, markListRun s.k0Mark (vs.flatMap Vortex.verts),
          vs.length, outStart + (vs.flatMap Vortex.encode).length, workStart + wu,
          s.outCap - (vs.flatMap Vortex.encode).length,
          s.workCap - wu - vortOneSpace s.σ ci + s.r⟩
        with hWlen hused_le hWres hnext_eq -- procOneP
      sep_apply (list_split_flatMap_cell_a cellsPtr s.R.cells hhi).symm
      -- Merge `W.encode` into `vs ++ [W]` and `Assn.block workStart wu * Assn.block (workStart + wu) used`
      sep_apply (Assn.list_append outStart (vs.flatMap Vortex.encode) W.encode).symm
      sep_apply block_add_eq_a (a := workStart) (b := workStart + wu) (k := wu) (m := used) rfl
      have hflat_enc : (vs ++ [W]).flatMap Vortex.encode = vs.flatMap Vortex.encode ++ W.encode := by simp
      have hflat_verts : (vs ++ [W]).flatMap Vortex.verts = vs.flatMap Vortex.verts ++ W.verts := by simp
      have hvp_next : vortexCellsOf (s.R.cells.take (i + 1)) = vortexCellsOf (s.R.cells.take i) ++ [ci] := by
        rw [vortexCellsOf_take_succ hhi, ite_eq_left hge4]
      have hcur_next : cellsPtr + ((s.R.cells.take i).flatMap Cell.encode).length + ci.encode.length =
          cellsPtr + ((s.R.cells.take (i + 1)).flatMap Cell.encode).length := by
        rw [flatMap_cell_take_succ s.R.cells hhi, List.length_append]; dsimp [ci]; wr_omega
      rw [← hflat_enc, ← markListRun_append, ← hflat_verts,
        show outStart + (vs.flatMap Vortex.encode).length + W.encode.length =
          outStart + ((vs ++ [W]).flatMap Vortex.encode).length by rw [hflat_enc, List.length_append]; wr_omega,
        show s.outCap - (vs.flatMap Vortex.encode).length - W.encode.length =
          s.outCap - ((vs ++ [W]).flatMap Vortex.encode).length by rw [hflat_enc, List.length_append]; wr_omega,
        show workStart + wu + used = workStart + (wu + used) by wr_omega,
        show vortOneSpace s.σ ci - used + (s.workCap - wu - vortOneSpace s.σ ci + s.r) =
          s.workCap - (wu + used) + s.r by wr_omega,
        show vs.length + 1 = (vs ++ [W]).length by simp,
        hnext_eq, hcur_next]
      sep_run
      · dsimp only [ci] at hremC ⊢; wr_omega
      · refine ⟨by rw [hvp_next]; simp [hvs_len], fun j => ?_⟩
        have hj' : j.1 < (vortexCellsOf (s.R.cells.take i) ++ [ci]).length := by rw [← hvp_next]; exact j.2
        by_cases hjlt : j.1 < (vortexCellsOf (s.R.cells.take i)).length
        · have h1 : (vortexCellsOf (s.R.cells.take (i + 1)))[j.1]'j.2 = (vortexCellsOf (s.R.cells.take i))[j.1]'hjlt := by
            simp [hvp_next, List.getElem_append_left hjlt]
          have h2 : (vs ++ [W])[j.1]'(by simp; wr_omega) = vs[j.1]'(by wr_omega) := List.getElem_append_left (by wr_omega)
          simp only [Fin.getElem_fin]; rw [h1, h2]; exact hvs_res ⟨j.1, hjlt⟩
        · have hjeq : j.1 = (vortexCellsOf (s.R.cells.take i)).length := by simp at hj'; wr_omega
          have h1 : (vortexCellsOf (s.R.cells.take (i + 1)))[j.1]'j.2 = ci := by
            simp [hvp_next, hjeq]
          have h2 : (vs ++ [W])[j.1]'(by simp; wr_omega) = W := by
            simp [hjeq, hvs_len]
          simp only [Fin.getElem_fin]; rw [h1, h2]; exact hWres
      · have hW_cap := hWres.2.2.2.2.2.2.1
        rw [hflat_enc, List.length_append]; dsimp only [ci] at *; wr_omega
      · dsimp only [ci] at *; wr_omega
  · rcases hinv_1 with ⟨hvs_len, hvs_res⟩; have hout_inv := hinv_2; have hwk_inv := hinv_3
    have hvp_full : vortexCellsOf (s.R.cells.take s.R.cells.length) = s.R.vortices := by
      rw [List.take_length, vortexCellsOf_eq]
    have hvs_len' : vs.length = s.R.vortices.length := by rwa [hvp_full] at hvs_len
    have hvs_res' : ∀ i : Fin s.R.vortices.length,
        VortexResult s.J s.R.vortices[i] s.σ (vs[i]'(by wr_omega)) := by
      intro i
      have hi' : i.1 < (vortexCellsOf (s.R.cells.take s.R.cells.length)).length := by
        rw [hvp_full]; exact i.2
      have h0 := hvs_res ⟨i.1, hi'⟩
      have heq : (vortexCellsOf (s.R.cells.take s.R.cells.length))[i.1]'hi' = s.R.vortices[i.1]'i.2 :=
        List.getElem_of_eq hvp_full hi'
      simpa only [Fin.getElem_fin, heq] using h0
    sep_step -- vCnt := mem[stPtr + 2]
    sep_run
    exact ⟨hvs_len', hvs_res'⟩
  · exact ⟨rfl, fun j => Fin.elim0 j⟩
  · simpa using houtCap

/-! ## 3. `lemma61MarkNodes`: mark every labeled node of `R.map` in `k0Mark` -/

/-- Scan `labPtr[0..F0-1]` (`labCode (R.map.lab z)`): whenever `lv > 0`, set `k0Mark[lv - 1] := 1`. -/
wram_def lemma61MarkNodes (labPtr, F0, k0Mark) {
  for z in 0 .. F0 {
    lv := mem[labPtr + z]
    if 0 < lv {
      mem[k0Mark + (lv - 1)] := 1
    }
    lv := 0
  }
  return 0
}

/-- Specification of `lemma61MarkNodes`. -/
def lemma61MarkNodesSpec (w : ℕ) : Spec (NodeMap × List ℕ) where
  pre := fun (M, ms) args => ⨆ (labPtr : ℕ) (k0Ptr : ℕ),
    ⌜args = [labPtr, M.F, k0Ptr] ∧
      (∀ z : Fin M.F, ∀ v, M.lab z = some v → v < ms.length) ∧
      1 < 2 ^ w⌝ *
    Assn.list labPtr (List.ofFn fun z : Fin M.F => labCode (M.lab z)) *
    Assn.list k0Ptr ms
  post := fun (M, ms) args ret => ⨆ (labPtr : ℕ) (k0Ptr : ℕ) (ms' : List ℕ),
    ⌜args = [labPtr, M.F, k0Ptr] ∧ ret = 0 ∧
      ms'.length = ms.length ∧
      (∀ u < ms.length, ms'.getD u 0 ≠ 0 ↔ ms.getD u 0 ≠ 0 ∨ M.IsNode u)⌝ *
    Assn.list labPtr (List.ofFn fun z : Fin M.F => labCode (M.lab z)) *
    Assn.list k0Ptr ms'

private def markNodesRun (M : NodeMap) (ms : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).foldl (fun acc z =>
    if hz : z < M.F then
      match M.lab ⟨z, hz⟩ with
      | none => acc
      | some v => acc.set v 1
    else acc) ms

private lemma length_markNodesRun (M : NodeMap) (ms : List ℕ) (k : ℕ) :
    (markNodesRun M ms k).length = ms.length := by
  induction k with
  | zero => simp [markNodesRun]
  | succ k ih =>
    unfold markNodesRun at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs with h
    · cases M.lab ⟨k, h⟩ <;> simp [ih]
    · exact ih

private lemma markNodesRun_getD_ne_zero (M : NodeMap) (ms : List ℕ) {k : ℕ} (hk : k ≤ M.F)
    (_hbound : ∀ z : Fin M.F, ∀ v, M.lab z = some v → v < ms.length) {u : ℕ} (hu : u < ms.length) :
    (markNodesRun M ms k).getD u 0 ≠ 0 ↔
      ms.getD u 0 ≠ 0 ∨ ∃ z : Fin M.F, z.1 < k ∧ M.lab z = some u := by
  induction k with
  | zero => simp [markNodesRun]
  | succ k ih =>
    have hk_lt : k < M.F := by wr_omega
    have hprev := ih (by wr_omega)
    have hlen := length_markNodesRun M ms k
    unfold markNodesRun
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (if hz : k < M.F then match M.lab ⟨k, hz⟩ with | none => markNodesRun M ms k | some v => (markNodesRun M ms k).set v 1 else markNodesRun M ms k).getD u 0 ≠ 0 ↔ _
    simp only [hk_lt, ↓reduceDIte]
    cases hlab : M.lab ⟨k, hk_lt⟩ with
    | none =>
      rw [hprev]
      constructor
      · rintro (h | ⟨z, hz, hzl⟩); exact Or.inl h; exact Or.inr ⟨z, by wr_omega, hzl⟩
      · rintro (h | ⟨z, hz, hzl⟩)
        · exact Or.inl h
        · right
          have hne : z.1 ≠ k := fun heq => by
            have : z = ⟨k, hk_lt⟩ := Fin.ext heq; rw [this, hlab] at hzl; cases hzl
          exact ⟨z, by wr_omega, hzl⟩
    | some v =>
      by_cases huv : u = v
      · subst huv
        rw [List.getD_eq_getElem _ _ (by simp [hlen, hu]), List.getElem_set_self]
        exact iff_of_true (by decide) (Or.inr ⟨⟨k, hk_lt⟩, Nat.lt_succ_self k, hlab⟩)
      · rw [List.getD_eq_getElem _ _ (by simp [hlen, hu]), List.getElem_set_ne (Ne.symm huv),
          ← List.getD_eq_getElem _ _ (by wr_omega), hprev]
        constructor
        · rintro (h | ⟨z, hz, hzl⟩); exact Or.inl h; exact Or.inr ⟨z, by wr_omega, hzl⟩
        · rintro (h | ⟨z, hz, hzl⟩)
          · exact Or.inl h
          · right
            have hne : z.1 ≠ k := fun heq => by
              have : z = ⟨k, hk_lt⟩ := Fin.ext heq; rw [this, hlab] at hzl; exact huv (Option.some.inj hzl).symm
            exact ⟨z, by wr_omega, hzl⟩

theorem lemma61MarkNodes_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some lemma61MarkNodes) :
    Meets w p f ((lemma61MarkNodesSpec w).withCost fun x _ => 60 * x.1.F + 30) := by
  sep_enter ⟨M, ms⟩ with hbound hw1
  wr_set labs := List.ofFn fun z : Fin M.F => labCode (M.lab z)
  have hlabs_len : labs.length = M.F := List.length_ofFn
  sep_for (fun z =>
      ⟨[labPtr, M.F, k0Ptr, z, 0],
        z ≤ M.F,
        45 * (M.F - z) + 10,
        [Assn.list labPtr labs, Assn.list k0Ptr (markNodesRun M ms z)]⟩)
  · have hlen := length_markNodesRun M ms z
    have hlab_el : labs[z]'(by wr_omega) = labCode (M.lab ⟨z, hhi⟩) := List.getElem_ofFn ..
    have hstep_run : markNodesRun M ms (z + 1) =
        match M.lab ⟨z, hhi⟩ with
        | none => markNodesRun M ms z
        | some v => (markNodesRun M ms z).set v 1 := by
      unfold markNodesRun
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [hhi]
    sep_step -- lv := mem[labPtr + z]
    rw [hlab_el]
    sep_step -- if 0 < lv
    · cases hlab : M.lab ⟨z, hhi⟩ with
      | none => rw [hlab] at hcond; simp [labCode] at hcond
      | some v =>
        have hv_lt : v < ms.length := hbound ⟨z, hhi⟩ v hlab
        rw [hlab] at hstep_run; dsimp only at hstep_run
        simp only [labCode]
        sep_step -- mem[k0Ptr + v] := 1
        rw [← hstep_run]
        sep_step -- lv := 0
    · cases hlab : M.lab ⟨z, hhi⟩ with
      | none =>
        rw [hlab] at hstep_run; dsimp only at hstep_run
        rw [← hstep_run]
        sep_step -- nop
        sep_step -- lv := 0
      | some v => rw [hlab] at hcond; simp [labCode] at hcond
  · have hiff : ∀ u < ms.length, (markNodesRun M ms M.F).getD u 0 ≠ 0 ↔
        ms.getD u 0 ≠ 0 ∨ M.IsNode u := by
      intro u hu
      rw [markNodesRun_getD_ne_zero M ms le_rfl hbound hu]
      constructor
      · rintro (h | ⟨z, _, hzl⟩); exact Or.inl h; exact Or.inr ⟨z, hzl⟩
      · rintro (h | ⟨z, hzl⟩); exact Or.inl h; exact Or.inr ⟨z, z.2, hzl⟩
    have hlenF := length_markNodesRun M ms M.F
    sep_run

/-! ## 4. `lemma61Main`: full Word-RAM procedure of Lemma 6.1 -/

/-- Full Word-RAM procedure of **Lemma 6.1 (An almost embedded supergraph of the torso)**:
Given `J.encode` at `jPtr`, `surfaceWords A R` at `srPtr`, parameter `σ`, and heap tank `h`:
1. Allocates `k0Mark` at `h` (`n` zero words), `E₀.encode` buffer at `h + n` (`e0Cap` words),
   `vmap` at `h + n + e0Cap` (`n` words initialized to `n`), `stPtr` (`3` words), and `workH`.
2. Writes `0` at `e0Ptr` (`E₀.apex = []`), calls `chordsP` (`ordCellsBuildMap`) to build `M'.encode`
   at `e0Ptr + 1`, then calls `vortLoopP` (`lemma61VortLoop`) to process all vortex cells and write
   `E₀.vortices` immediately after `M'.encode`.
3. Marks `A` and all nodes of `R.map` in `k0Mark`.
4. Returns `E₀.encode.length` (with 100% block-preserving memory layout). -/
wram_def lemma61Main (fillP chordsP vortLoopP markListP markNodesP : ℕ) (jPtr, srPtr, σ, h) {
  n := mem[jPtr]
  aLen := mem[srPtr]
  rPtr := srPtr + 1 + aLen
  F0 := mem[rPtr]
  cellsHdr := rPtr + 1 + F0 + F0 + F0 + F0
  cCnt := mem[cellsHdr]
  cellsPtr := cellsHdr + 1
  w1 := 2 * σ + 1
  e0Cap := 1 + (1 + 5 * (F0 + 12 * cCnt)) + 1 + 5 * cCnt + (2 * (w1 * w1) + 2 * σ + 4) * n
  spChords := 5 * (F0 + 12 * cCnt) + 2 * n + 30 * cCnt + 10
  k0Mark := h
  e0Ptr := h + n
  vmap := e0Ptr + e0Cap
  stPtr := vmap + n
  workH := stPtr + 3
  u := fillP(vmap, n, n)
  mem[e0Ptr] := 0
  mLen := chordsP(n, rPtr, e0Ptr + 1, workH)
  vCntPtr := e0Ptr + 1 + mLen
  mem[stPtr] := vCntPtr + 1
  mem[stPtr + 1] := workH + spChords
  mem[stPtr + 2] := 0
  vCnt := vortLoopP(jPtr, n, σ, cellsPtr, cCnt, vmap, k0Mark, stPtr)
  mem[vCntPtr] := vCnt
  outEnd := mem[stPtr]
  u := markListP(srPtr + 1, aLen, k0Mark)
  u := markNodesP(rPtr + 1 + F0 + F0 + F0, F0, k0Mark)
  return outEnd - e0Ptr
}

/-- Input bundle for `lemma61Main`. -/
structure Lemma61Input where
  J : Graph
  A : List ℕ
  R : SurfaceRendition
  σ : ℕ
  r : ℕ

/-- Mathematical postcondition of `lemma61Main`, matching the exact guarantees of Lemma 6.1
needed by Lemma 7.1 and Lemma 5.1. -/
def Lemma61Result (J : Graph) (A : List ℕ) (R : SurfaceRendition) (σ : ℕ)
    (K₀ : Finset ℕ) (E₀ : AlmostEmbedding) : Prop :=
  ∃ L : SimpleGraph ℕ,
    A.toFinset ⊆ K₀ ∧
    K₀ ⊆ Finset.range J.n ∧
    (∀ v, R.map.IsNode v → v ∈ K₀) ∧
    (∀ (w : ℕ) (hw : w < J.n ∧ w ∉ K₀), (J.compOffNbr K₀ w hw).card ≤ 3 * σ + 3) ∧
    deleteSet (J.torso K₀) A.toFinset ≤ L ∧
    E₀.IsAlmostEmbedding L (K₀ \ A.toFinset) ∧
    E₀.apex = [] ∧
    E₀.map.eulerChar = R.map.eulerChar ∧
    (E₀.map.IsOrientable ↔ R.map.IsOrientable) ∧
    E₀.vortices.length ≤ σ ∧
    (∀ W ∈ E₀.vortices, ∀ b ∈ W.bags, b.toFinset.card ≤ 2 * σ + 1)

/-- Specification of `lemma61Main` (**Lemma 6.1**, Section 6). -/
def lemma61Spec (w : ℕ) : Spec Lemma61Input where
  pre := fun s args => ⨆ (jPtr : ℕ) (srPtr : ℕ) (h : ℕ),
    let sp := lemma61Space s.σ s.J.n s.R.map.F s.R.cells.length s.R.encode.length
    ⌜args = [jPtr, srPtr, s.σ, h] ∧
      s.J.IsValid ∧
      s.A.toFinset ⊆ Finset.range s.J.n ∧ s.A.toFinset.card ≤ s.σ ∧
      s.R.IsRenditionOff s.J s.A.toFinset ∧
      s.R.DepthAtMost s.J s.σ ∧ s.R.breadth ≤ s.σ ∧ s.R.DisjointVortexDisks ∧
      s.J.n + 1 < 2 ^ w ∧ 2 * (2 * s.σ + 1) * (2 * s.σ + 1) + 2 * s.σ + 30 < 2 ^ w ∧
      jPtr + s.J.encode.length < 2 ^ w ∧
      srPtr + (surfaceWords s.A s.R).length < 2 ^ w ∧
      h + sp + s.r < 2 ^ w⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list srPtr (surfaceWords s.A s.R) *
    Assn.tank h (sp + s.r)
  post := fun s args e0Len => ⨆ (jPtr : ℕ) (srPtr : ℕ) (h : ℕ)
      (k0Mark : List ℕ) (K₀ : Finset ℕ) (E₀ : AlmostEmbedding),
    let sp := lemma61Space s.σ s.J.n s.R.map.F s.R.cells.length s.R.encode.length
    ⌜args = [jPtr, srPtr, s.σ, h] ∧
      e0Len = E₀.encode.length ∧
      E₀.encode.length ≤ lemma61E0Cap s.σ s.J.n s.R.map.F s.R.cells.length ∧
      k0Mark.length = s.J.n ∧
      (∀ u < s.J.n, k0Mark.getD u 0 ≠ 0 ↔ u ∈ K₀) ∧
      Lemma61Result s.J s.A s.R s.σ K₀ E₀⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list srPtr (surfaceWords s.A s.R) *
    Assn.list h k0Mark *
    Assn.list (h + s.J.n) E₀.encode *
    Assn.block (h + s.J.n + E₀.encode.length) (sp - s.J.n - E₀.encode.length) *
    Assn.tank (h + sp) s.r

/-- Asymptotic running-time shape of Lemma 6.1:
`(σ + 1)^2 * (J.n + R.encode.length + A.length + 1) * (Nat.log 2 (J.n + 1) + 1)`. -/
def lemma61CostShape (s : Lemma61Input) : ℕ :=
  (s.σ + 1) * (s.σ + 1) * (s.J.n + s.R.encode.length + s.A.length + 1) *
    (Nat.log 2 (s.J.n + 1) + 1)

private lemma remOutCap_le_bound {J : Graph} {A : Finset ℕ} {R : SurfaceRendition}
    (hR : R.IsRenditionOff J A) (hdisj : R.DisjointVortexDisks) (σ : ℕ) :
    remOutCap σ R.cells 0 ≤ 5 * R.cells.length + (2 * (2 * σ + 1) ^ 2 + 2 * σ + 4) * J.n := by
  unfold remOutCap
  rw [List.drop_zero, vortexCellsOf_eq]
  have hsum : ∀ cs : List Cell,
      (cs.map fun c => 5 + (2 * (2 * σ + 1) ^ 2 + 2 * σ + 4) * c.verts.toFinset.card).sum =
        5 * cs.length + (2 * (2 * σ + 1) ^ 2 + 2 * σ + 4) *
          (cs.map fun c => c.verts.toFinset.card).sum := by
    intro cs
    induction cs with
    | nil => simp
    | cons c ts ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      ring
  rw [hsum]
  have h1 : R.vortices.length ≤ R.cells.length := List.length_filter_le _ _
  have h2 := sum_vortex_card_le hR hdisj
  have h3 := Nat.mul_le_mul_left (2 * (2 * σ + 1) ^ 2 + 2 * σ + 4) h2
  wr_omega

private lemma remWorkSpace_le_vortWork {J : Graph} {A : Finset ℕ} {R : SurfaceRendition}
    (hR : R.IsRenditionOff J A) (hdisj : R.DisjointVortexDisks) (σ : ℕ) :
    remWorkSpace σ R.cells 0 ≤ lemma61VortWorkSpace σ J.n R.cells.length R.encode.length := by
  unfold remWorkSpace
  rw [List.drop_zero, vortexCellsOf_eq]
  have hle : ∀ cs : List Cell,
      (cs.map fun c => vortOneSpace σ c).sum ≤
        (cs.map fun c => 2 * c.encode.length +
          orderedBagsSpace σ c.verts.toFinset.card c.edges.length c.ports.length).sum := by
    intro cs
    induction cs with
    | nil => simp
    | cons c ts ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := vortBuildLocSpace_le_encode c
      have h2 : c.edges.length ≤ c.encode.length := by unfold Cell.encode encList; simp; wr_omega
      dsimp only [vortOneSpace] at ih ⊢; wr_omega
  exact (hle R.vortices).trans (sum_vortex_workSpace_le hR hdisj σ)

private lemma remVortLoopCost_le {J : Graph} {A : Finset ℕ} {R : SurfaceRendition}
    (hR : R.IsRenditionOff J A) (hdisj : R.DisjointVortexDisks) (Kord σ : ℕ) :
    remVortLoopCost Kord σ R.cells 0 ≤
      (2 * Kord + 2200) * ((σ + 1) * (σ + 1) * (J.n + R.encode.length + 1) *
        (Nat.log 2 (J.n + 1) + 1)) := by
  unfold remVortLoopCost
  rw [List.drop_zero]
  have hsplit : ∀ cs : List Cell,
      (cs.map fun c =>
        if 4 ≤ c.ports.length then
          Kord * orderedBagsCostShape σ c.verts.toFinset.card c.edges.length c.ports.length +
            (70 * ((2 * σ + 1) * (2 * σ + 1)) + 140 * (2 * σ + 1) + 310) * c.ports.length +
            220 * (c.verts.length + c.edges.length + c.ports.length) + 800
        else 100).sum ≤
      Kord * ((vortexCellsOf cs).map fun c =>
        orderedBagsCostShape σ c.verts.toFinset.card c.edges.length c.ports.length).sum +
      (70 * ((2 * σ + 1) * (2 * σ + 1)) + 140 * (2 * σ + 1) + 310) *
        ((vortexCellsOf cs).map fun c => c.ports.length).sum +
      220 * (cs.map fun c => c.encode.length).sum + 800 * cs.length := by
    intro cs
    induction cs with
    | nil => simp [vortexCellsOf]
    | cons c ts ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, vortexCellsOf, List.filter_cons]
      have hce : c.verts.length + c.edges.length + c.ports.length ≤ c.encode.length := by
        unfold Cell.encode encList; simp; wr_omega
      by_cases h : 4 ≤ c.ports.length
      · simp only [h, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
        have hm1 : Kord * (orderedBagsCostShape σ c.verts.toFinset.card c.edges.length c.ports.length +
            ((List.filter (fun c => decide (4 ≤ c.ports.length)) ts).map fun c =>
              orderedBagsCostShape σ c.verts.toFinset.card c.edges.length c.ports.length).sum) =
            Kord * orderedBagsCostShape σ c.verts.toFinset.card c.edges.length c.ports.length +
            Kord * ((List.filter (fun c => decide (4 ≤ c.ports.length)) ts).map fun c =>
              orderedBagsCostShape σ c.verts.toFinset.card c.edges.length c.ports.length).sum :=
          Nat.mul_add ..
        have hm2 : (70 * ((2 * σ + 1) * (2 * σ + 1)) + 140 * (2 * σ + 1) + 310) *
            (c.ports.length + ((List.filter (fun c => decide (4 ≤ c.ports.length)) ts).map fun c =>
              c.ports.length).sum) =
            (70 * ((2 * σ + 1) * (2 * σ + 1)) + 140 * (2 * σ + 1) + 310) * c.ports.length +
            (70 * ((2 * σ + 1) * (2 * σ + 1)) + 140 * (2 * σ + 1) + 310) *
              ((List.filter (fun c => decide (4 ≤ c.ports.length)) ts).map fun c => c.ports.length).sum :=
          Nat.mul_add ..
        dsimp only [vortexCellsOf] at ih; wr_omega
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        dsimp only [vortexCellsOf] at ih; wr_omega
  have h1 := hsplit R.cells
  rw [vortexCellsOf_eq] at h1
  have hord_sum := sum_vortex_ordCost_le hR hdisj σ
  have hports_sum : (R.vortices.map fun c => c.ports.length).sum ≤ J.n := by
    have hle : ∀ cs : List Cell, (∀ c ∈ cs, c.ports.length ≤ c.verts.toFinset.card) →
        (cs.map fun c => c.ports.length).sum ≤ (cs.map fun c => c.verts.toFinset.card).sum := by
      intro cs hcs
      induction cs with
      | nil => simp
      | cons c ts ih =>
        simp only [List.map_cons, List.sum_cons]
        have := hcs c (List.mem_cons_self ..)
        have := ih fun x hx => hcs x (List.mem_cons_of_mem c hx); wr_omega
    refine (hle R.vortices fun c hc => ?_).trans (sum_vortex_card_le hR hdisj)
    have hc_mem := (SurfaceRendition.mem_vortices_iff.mp hc).1
    rw [← List.toFinset_card_of_nodup (hR.cell_ports_nodup hc_mem)]
    exact Finset.card_le_card fun v hv =>
      List.mem_toFinset.mpr (hR.cell_ports_subset_verts hc_mem (List.mem_toFinset.mp hv))
  have hcells_enc : (R.cells.map fun c => c.encode.length).sum ≤ R.encode.length := by
    rw [← List.length_flatMap]; exact sum_cells_encode_le R
  have hcCnt_le : R.cells.length ≤ R.encode.length := by
    have hge : ∀ cs : List Cell, cs.length ≤ (cs.flatMap Cell.encode).length := by
      intro cs
      induction cs with
      | nil => simp
      | cons c ts ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have hc1 : 1 ≤ c.encode.length := by rw [l61_cell_encode_length]; wr_omega
        wr_omega
    exact (hge R.cells).trans (sum_cells_encode_le R)
  wr_set S := (σ + 1) * (σ + 1) * (J.n + R.encode.length + 1) * (Nat.log 2 (J.n + 1) + 1)
  have hS1 : (σ + 1) * ((σ + 2) * J.n + R.encode.length) * Nat.log 2 (J.n + 1) ≤ 2 * S := by
    have ha : (σ + 2) * J.n + R.encode.length ≤ 2 * (σ + 1) * (J.n + R.encode.length + 1) := by
      have : (σ + 2) ≤ 2 * (σ + 1) := by wr_omega
      have h1' := Nat.mul_le_mul_right J.n this
      wr_nlinarith
    have hb : (σ + 1) * ((σ + 2) * J.n + R.encode.length) ≤
        2 * ((σ + 1) * (σ + 1) * (J.n + R.encode.length + 1)) := by
      have := Nat.mul_le_mul_left (σ + 1) ha; wr_linarith
    have hc : Nat.log 2 (J.n + 1) ≤ Nat.log 2 (J.n + 1) + 1 := Nat.le_succ _
    have hd := Nat.mul_le_mul hb hc
    dsimp only [S]; wr_linarith
  have hS2 : (70 * ((2 * σ + 1) * (2 * σ + 1)) + 140 * (2 * σ + 1) + 310) * J.n ≤ 870 * S := by
    have ha : 70 * ((2 * σ + 1) * (2 * σ + 1)) + 140 * (2 * σ + 1) + 310 ≤ 870 * ((σ + 1) * (σ + 1)) := by
      wr_nlinarith
    have hb : J.n ≤ (J.n + R.encode.length + 1) * (Nat.log 2 (J.n + 1) + 1) :=
      (by wr_omega : J.n ≤ J.n + R.encode.length + 1).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have hc := Nat.mul_le_mul ha hb
    dsimp only [S]; wr_linarith
  have hS3 : 220 * R.encode.length + 800 * R.encode.length ≤ 1020 * S := by
    have ha : R.encode.length ≤ S := by
      calc R.encode.length ≤ J.n + R.encode.length + 1 := by wr_omega
        _ ≤ (σ + 1) * (σ + 1) * (J.n + R.encode.length + 1) :=
            Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos σ) (Nat.succ_pos σ))
        _ ≤ S := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    wr_omega
  have hKord_le : Kord * ((R.vortices.map fun c =>
      orderedBagsCostShape σ c.verts.toFinset.card c.edges.length c.ports.length).sum) ≤ 2 * Kord * S := by
    have := Nat.mul_le_mul_left Kord (hord_sum.trans hS1); wr_linarith
  have hP_le := Nat.mul_le_mul_left (70 * ((2 * σ + 1) * (2 * σ + 1)) + 140 * (2 * σ + 1) + 310) hports_sum
  have hring : (2 * Kord + 2200) * S = 2 * Kord * S + 2200 * S := by ring
  wr_omega

set_option maxHeartbeats 1200000 in
theorem lemma61Main_meets {w : ℕ} {p : Program}
    {f fillP chordsP vortLoopP markListP markNodesP Kch Kord : ℕ}
    (hp : p.procs[f]? = some (lemma61Main fillP chordsP vortLoopP markListP markNodesP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hch : Meets w p chordsP ((ordCellsBuildMapSpec w).withCost fun s _ =>
      Kch * (s.n + s.R.map.F + s.R.cells.length + 1)))
    (hvl : Meets w p vortLoopP ((lemma61VortLoopSpec w).withCost fun s _ =>
      remVortLoopCost Kord s.σ s.R.cells 0 + 10 * s.R.cells.length + 60))
    (hmk : Meets w p markListP ((ordMarkListSpec w).withCost fun x _ => 35 * x.1.length + 25))
    (hnd : Meets w p markNodesP ((lemma61MarkNodesSpec w).withCost fun x _ => 60 * x.1.F + 30)) :
    Meets w p f ((lemma61Spec w).withCost fun s _ =>
      (Kch + 2 * Kord + 3000) * lemma61CostShape s) := by
  sep_enter s with hJ hAsub hAcard hR hdepth hbreadth hdisj hnFit hσQuadFit hjFit hsrFit hspFit
  have hσFit : s.σ + 1 < 2 ^ w := by wr_nlinarith
  have hw12 : 12 < 2 ^ w := by wr_nlinarith
  have hw30 : 30 < 2 ^ w := by wr_nlinarith
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hw4 : 4 < 2 ^ w := by wr_omega
  have h2σ_fit : 2 * s.σ < 2 ^ w := by wr_nlinarith
  have h2σ1_fit : 2 * s.σ + 1 < 2 ^ w := by wr_nlinarith
  have hw1sq_fit : (2 * s.σ + 1) * (2 * s.σ + 1) < 2 ^ w := by wr_nlinarith
  have h2w1sq_fit : 2 * ((2 * s.σ + 1) * (2 * s.σ + 1)) < 2 ^ w := by wr_nlinarith
  have h2w1sq2σ_fit : 2 * ((2 * s.σ + 1) * (2 * s.σ + 1)) + 2 * s.σ < 2 ^ w := by wr_nlinarith
  have h2w1sq4_fit : 2 * ((2 * s.σ + 1) * (2 * s.σ + 1)) + 2 * s.σ + 4 < 2 ^ w := by wr_nlinarith
  wr_set n := s.J.n
  wr_set F0 := s.R.map.F
  wr_set cCnt := s.R.cells.length
  wr_set Fcap := F0 + 12 * cCnt
  wr_set e0Cap := lemma61E0Cap s.σ n F0 cCnt
  wr_set spChords := ordCellsMapSpace n F0 cCnt
  wr_set spVort := lemma61VortWorkSpace s.σ n cCnt s.R.encode.length
  wr_set sp := lemma61Space s.σ n F0 cCnt s.R.encode.length
  -- Split `Assn.tank h (sp + s.r)` into `k0Mark (n)`, `e0Buf (e0Cap)`, `vmap (n)`, `stPtr (3)`, `workH (spChords + spVort)`
  have hsp_eq : sp + s.r = (n + e0Cap + n + 3) + (spChords + (spVort + s.r)) := by
    unfold sp lemma61Space; dsimp only [e0Cap, spChords, spVort]; wr_omega
  rw [hsp_eq]
  sep_apply Assn.tank_take h (n + e0Cap + n + 3) (spChords + (spVort + s.r))
  have hrep_split : ∀ a k m : ℕ,
      Assn.list a (List.replicate (k + m) 0) =
        Assn.list a (List.replicate k 0) * Assn.list (a + k) (List.replicate m 0) := fun a k m => by
    rw [List.replicate_add, Assn.list_append, List.length_replicate]
  sep_apply hrep_split h (n + e0Cap + n) 3
  sep_apply hrep_split h (n + e0Cap) n
  sep_apply hrep_split h n e0Cap
  sep_apply Assn.list_le_block (a := h + n) (List.length_replicate (n := e0Cap) (a := 0))
  have hst3 : Assn.list (h + n + e0Cap + n) (List.replicate 3 0) =
      (h + n + e0Cap + n ↦ 0) * (h + n + e0Cap + n + 1 ↦ 0) * (h + n + e0Cap + n + 2 ↦ 0) := by
    simp [List.replicate_succ, Assn.list_cons, mul_assoc]
  sep_apply hst3
  -- Split `e0Cap` into `1` (`encList []`), `1 + 5 * Fcap` (`ordCellsBuildMap`), and tail `e0Rest`
  wr_set e0Rest := 1 + 5 * cCnt + (2 * (2 * s.σ + 1) ^ 2 + 2 * s.σ + 4) * n
  have he0_split : e0Cap = 1 + ((1 + 5 * Fcap) + e0Rest) := by
    unfold e0Cap lemma61E0Cap; dsimp only [Fcap, e0Rest]; wr_omega
  sep_apply (show Assn.block (h + n) e0Cap = Assn.block (h + n) (1 + ((1 + 5 * Fcap) + e0Rest)) by
    rw [he0_split])
  sep_apply block_split_a (h + n) 1 ((1 + 5 * Fcap) + e0Rest)
  sep_apply block_split_a (h + n + 1) (1 + 5 * Fcap) e0Rest
  sep_apply (show Assn.block (h + n) 1 = ⨆ l : List ℕ, ⌜l.length = 1⌝ * Assn.list (h + n) l from rfl)
  rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨zApex, rfl⟩
  sep_apply Assn.list_singleton (h + n) zApex
  -- Unpack `J.encode` and `surfaceWords A R` to read headers
  sep_apply graph_encode_split_a jPtr s.J
  sep_apply surfaceWords_split srPtr s.A s.R
  sep_apply surfaceRendition_encode_split_a (srPtr + 1 + s.A.length) s.R
  sep_apply nodeMap_encode_split_a (srPtr + 1 + s.A.length) s.R.map
  sep_step with hn_1; subst hn_1 -- n := mem[jPtr]
  sep_apply (graph_encode_split_a jPtr s.J).symm
  sep_step with haLen; subst haLen -- aLen := mem[srPtr]
  sep_step with hrPtr; subst hrPtr -- rPtr
  sep_step with hF0_1; subst hF0_1 -- F0 := mem[rPtr]
  sep_apply (nodeMap_encode_split_a (srPtr + 1 + s.A.length) s.R.map).symm
  sep_step with hcellsHdr; subst hcellsHdr -- cellsHdr
  have hchdr_eq : srPtr + 1 + s.A.length + 1 + F0 + F0 + F0 + F0 =
      srPtr + 1 + s.A.length + (1 + 4 * F0) := by wr_omega
  rw [hchdr_eq]
  sep_step with hcCnt_1; subst hcCnt_1 -- cCnt := mem[cellsHdr]
  have hcellsP_fit : srPtr + 1 + s.A.length + (1 + 4 * F0) + 1 < 2 ^ w := by
    have hRlen : s.R.encode.length = 1 + 4 * F0 + 1 + (s.R.cells.flatMap Cell.encode).length := by
      unfold SurfaceRendition.encode NodeMap.encode Map.encode; simp [F0]; wr_omega
    have hSW : (surfaceWords s.A s.R).length = 1 + s.A.length + s.R.encode.length := by
      unfold surfaceWords encList; simp; wr_omega
    wr_omega
  sep_step with hcellsPtr; subst hcellsPtr -- cellsPtr
  sep_apply (surfaceRendition_encode_split_a (srPtr + 1 + s.A.length) s.R).symm
  sep_step with hw1_eq; subst hw1_eq -- w1 := 2 * σ + 1
  have he0Cap_val : 1 + (1 + 5 * (F0 + 12 * cCnt)) + 1 + 5 * cCnt +
      (2 * ((2 * s.σ + 1) * (2 * s.σ + 1)) + 2 * s.σ + 4) * n = e0Cap := by
    unfold e0Cap lemma61E0Cap; rw [sq]
  have he0Cap_lt : e0Cap < 2 ^ w := by wr_omega
  have he0_prod_fit : (2 * ((2 * s.σ + 1) * (2 * s.σ + 1)) + 2 * s.σ + 4) * n < 2 ^ w := by wr_omega
  have he0_sum_fit : 1 + (1 + 5 * (F0 + 12 * cCnt)) + 1 + 5 * cCnt +
      (2 * ((2 * s.σ + 1) * (2 * s.σ + 1)) + 2 * s.σ + 4) * n < 2 ^ w := by wr_omega
  sep_step with he0Cap_eq; subst he0Cap_eq -- e0Cap
  rw [he0Cap_val]
  have hspCh_val : 5 * (F0 + 12 * cCnt) + 2 * n + 30 * cCnt + 10 = spChords := by
    unfold spChords ordCellsMapSpace; wr_omega
  have hspCh_lt : spChords < 2 ^ w := by wr_omega
  have hspCh_sub_fit : 5 * (F0 + 12 * cCnt) + 2 * n + 30 * cCnt < 2 ^ w := by wr_omega
  have hspCh_full_fit : 5 * (F0 + 12 * cCnt) + 2 * n + 30 * cCnt + 10 < 2 ^ w := by wr_omega
  sep_step with hspCh_eq; subst hspCh_eq -- spChords
  rw [hspCh_val]
  sep_step -- k0Mark := h
  sep_step with he0_ptr; subst he0_ptr -- e0Ptr := h + n
  sep_step with hvmap; subst hvmap -- vmap := e0Ptr + e0Cap
  sep_step with hst_ptr; subst hst_ptr -- stPtr := vmap + n
  sep_step with hworkH; subst hworkH -- workH := stPtr + 3
  -- Fill `vmap` with `n`
  sep_step from (List.replicate n 0, n) -- fillP
  simp only [List.length_replicate]
  sep_step -- mem[e0Ptr] := 0
  -- Call `ordCellsBuildMap` (`chordsP`)
  have hR_cells_pre : ∀ c ∈ s.R.cells, c.ports.Nodup ∧ (∀ p ∈ c.ports, p < n) ∧
      ∃ hf : c.face < F0, s.R.map.AppearsAround ⟨c.face, hf⟩ c.ports := fun c hc =>
    ⟨hR.cell_ports_nodup hc,
     fun p hp => Finset.mem_range.mp (Finset.sdiff_subset (hR.cell_verts_subset hc (hR.cell_ports_subset_verts hc hp))),
     hR.cell_appearsAround hc⟩
  have hR_dist_pre : ∀ i j : Fin cCnt, i ≠ j →
      ∀ (hi : s.R.cells[i].face < F0) (hj : s.R.cells[j].face < F0),
        ¬ s.R.map.SameFace ⟨s.R.cells[i].face, hi⟩ ⟨s.R.cells[j].face, hj⟩ :=
    fun i j hij hi hj => hR.distinct_faces hij hi hj
  have hrPtr_fit : srPtr + 1 + s.A.length + s.R.encode.length < 2 ^ w := by
    have hsw : (surfaceWords s.A s.R).length = 1 + s.A.length + s.R.encode.length := by
      unfold surfaceWords encList; simp; wr_omega
    wr_omega
  have houtM_fit : h + n + 1 + (1 + 5 * Fcap) < 2 ^ w := by wr_omega
  have hwh_addr : h + n + e0Cap + n + 3 = h + (n + e0Cap + n + 3) := by wr_omega
  have hRmap_val : s.R.map.IsValid := hR.1
  have hspCh_spV_fit : h + (n + e0Cap + n + 3) + ordCellsMapSpace n s.R.map.F s.R.cells.length + (spVort + s.r) < 2 ^ w := by
    dsimp only [spChords, F0, cCnt] at hsp_eq ⊢; wr_omega
  rw [hwh_addr]
  sep_step from ⟨n, s.R, spVort + s.r⟩ with hM'_res hmLen_eq -- chordsP
  subst hmLen_eq
  -- Merge leftover `5 * (Fcap - M'.F)` block with `e0Rest` block, split off 1 cell for `vCntPtr`
  have hM'_F_le : M'.F ≤ Fcap := hM'_res.choose_spec.1
  sep_apply block_add_eq_a (a := h + n + 1 + (1 + 5 * M'.F))
    (b := h + n + 1 + (1 + 5 * Fcap)) (k := 5 * (Fcap - M'.F)) (m := e0Rest) (by wr_omega)
  wr_set vOutCap := 5 * (Fcap - M'.F) + e0Rest - 1
  have hvOut_eq : 5 * (Fcap - M'.F) + e0Rest = 1 + vOutCap := by dsimp only [vOutCap, e0Rest]; wr_omega
  rw [hvOut_eq]
  sep_apply block_split_a (h + n + 1 + (1 + 5 * M'.F)) 1 vOutCap
  sep_apply (show Assn.block (h + n + 1 + (1 + 5 * M'.F)) 1 =
      ⨆ l : List ℕ, ⌜l.length = 1⌝ * Assn.list (h + n + 1 + (1 + 5 * M'.F)) l from rfl)
  rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨zvCnt, rfl⟩
  sep_apply Assn.list_singleton (h + n + 1 + (1 + 5 * M'.F)) zvCnt
  sep_step with hvCntPtr; subst hvCntPtr -- vCntPtr
  sep_step -- mem[stPtr] := vCntPtr + 1
  sep_step -- mem[stPtr + 1] := workH + spChords
  sep_step -- mem[stPtr + 2] := 0
  -- Split `R.encode` to expose `Assn.list cellsPtr (s.R.cells.flatMap Cell.encode)` for `vortLoopP`
  sep_apply surfaceRendition_encode_split_a (srPtr + 1 + s.A.length) s.R
  have hremO_le : remOutCap s.σ s.R.cells 0 ≤ vOutCap := by
    have := remOutCap_le_bound hR hdisj s.σ
    dsimp only [vOutCap, e0Rest, n, cCnt]; wr_omega
  have hremW_le : remWorkSpace s.σ s.R.cells 0 ≤ spVort := remWorkSpace_le_vortWork hR hdisj s.σ
  have hcCnt_fit : cCnt + 1 < 2 ^ w := by
    have hge : cCnt ≤ (s.R.cells.flatMap Cell.encode).length := by
      have haux : ∀ cs : List Cell, cs.length ≤ (cs.flatMap Cell.encode).length := by
        intro cs; induction cs with
        | nil => simp
        | cons c ts ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have : 1 ≤ c.encode.length := by rw [l61_cell_encode_length]; wr_omega
          wr_omega
      exact haux s.R.cells
    have := sum_cells_encode_le s.R; wr_omega
  have hcells_fit : srPtr + 1 + s.A.length + (1 + 4 * F0) + 1 + (s.R.cells.flatMap Cell.encode).length < 2 ^ w := by
    have hRlen : s.R.encode.length = 1 + 4 * F0 + 1 + (s.R.cells.flatMap Cell.encode).length := by
      unfold SurfaceRendition.encode NodeMap.encode Map.encode; simp [F0]; wr_omega
    wr_omega
  have hvOut_fit : h + n + 1 + (1 + 5 * M'.F) + 1 + vOutCap < 2 ^ w := by
    dsimp only [vOutCap, e0Rest]; wr_omega
  have hwk2_fit : h + (n + e0Cap + n + 3) + spChords + spVort < 2 ^ w := by wr_omega
  sep_step from ⟨s.J, s.A.toFinset, s.R, s.σ, List.replicate n 0,
      h + n + 1 + (1 + 5 * M'.F) + 1, h + (n + e0Cap + n + 3) + spChords, vOutCap, spVort, s.r⟩
    with hvPair hvEnc_le hwu_le -- vortLoopP
  rcases hvPair with ⟨hvLen_eq, hvRes⟩
  sep_step -- mem[vCntPtr] := vCnt
  sep_step -- outEnd := mem[stPtr]
  -- Mark `A` in `k0Mark`
  have hA_lt : ∀ a ∈ s.A, a < (markListRun (List.replicate n 0) (vortices.flatMap Vortex.verts)).length := by
    intro a ha; rw [length_markListRun, List.length_replicate]
    exact Finset.mem_range.mp (hAsub (List.mem_toFinset.mpr ha))
  sep_step from (s.A, markListRun (List.replicate n 0) (vortices.flatMap Vortex.verts)) -- markListP
  -- Mark nodes of `R.map` in `k0Mark`
  sep_apply nodeMap_encode_split_a (srPtr + 1 + s.A.length) s.R.map
  have hlab_addr : srPtr + 1 + s.A.length + 1 + F0 + F0 + F0 =
      srPtr + 1 + s.A.length + 1 + F0 + F0 + F0 := rfl
  have hnd_bound : ∀ z : Fin F0, ∀ v, s.R.map.lab z = some v →
      v < (markListRun (markListRun (List.replicate n 0) (vortices.flatMap Vortex.verts)) s.A).length := by
    intro z v hz
    rw [length_markListRun, length_markListRun, List.length_replicate]
    exact Finset.mem_range.mp (Finset.sdiff_subset (hR.node_mem ⟨z, hz⟩))
  sep_step from (s.R.map, markListRun (markListRun (List.replicate n 0) (vortices.flatMap Vortex.verts)) s.A)
    with hms'_len hms'_iff -- markNodesP
  -- Reassemble `surfaceWords s.A s.R`
  sep_apply (nodeMap_encode_split_a (srPtr + 1 + s.A.length) s.R.map).symm
  sep_apply (surfaceRendition_encode_split_a (srPtr + 1 + s.A.length) s.R).symm
  sep_apply (surfaceWords_split srPtr s.A s.R).symm
  -- Assemble `E₀ = ⟨[], M', vortices⟩` and `K₀`
  classical
  wr_set E₀ : AlmostEmbedding := ⟨[], M', vortices⟩
  wr_set K₀ : Finset ℕ := s.A.toFinset ∪ (Finset.range n).filter (fun v => s.R.map.IsNode v) ∪
    (vortices.flatMap Vortex.verts).toFinset
  have hE0_enc_split :
      (h + n ↦ 0) *
      Assn.list (h + n + 1) M'.encode *
      (h + n + 1 + (1 + 5 * M'.F) ↦ vortices.length) *
      Assn.list (h + n + 1 + (1 + 5 * M'.F) + 1) (vortices.flatMap Vortex.encode) =
      Assn.list (h + n) E₀.encode := by
    have hM'_len : M'.encode.length = 1 + 5 * M'.F := by
      unfold BaseMap.encode NodeMap.encode Map.encode; simp; wr_omega
    unfold AlmostEmbedding.encode encList
    simp only [E₀, List.length_nil, List.cons_append, List.nil_append, Assn.list_cons,
      Assn.list_append, hM'_len, Nat.add_assoc]
    ac_rfl
  sep_apply hE0_enc_split
  have hE0_len : E₀.encode.length = 1 + (1 + 5 * M'.F) + 1 + (vortices.flatMap Vortex.encode).length := by
    have hM'_len : M'.encode.length = 1 + 5 * M'.F := by
      unfold BaseMap.encode NodeMap.encode Map.encode; simp; wr_omega
    unfold AlmostEmbedding.encode encList
    simp [E₀, hM'_len]; wr_omega
  -- Collapse all remaining scratch `[h + n + E₀.encode.length, h + sp)` into `Assn.block`
  sep_apply Assn.list_le_block (a := h + n + e0Cap) (List.length_replicate (n := n) (a := n))
  sep_apply pt_le_block_a (h + n + e0Cap + n) (h + n + 1 + (1 + 5 * M'.F) + 1 + (vortices.flatMap Vortex.encode).length)
  sep_apply pt_le_block_a (h + n + e0Cap + n + 1) (h + (n + e0Cap + n + 3) + spChords + workUsed)
  sep_apply pt_le_block_a (h + n + e0Cap + n + 2) vortices.length
  sep_apply Assn.tank_take (h + (n + e0Cap + n + 3) + spChords + workUsed) (spVort - workUsed) s.r
  sep_apply Assn.list_le_block (a := h + (n + e0Cap + n + 3) + spChords + workUsed)
    (List.length_replicate (n := spVort - workUsed) (a := 0))
  have hmerge_tail :
      Assn.block (h + n + 1 + (1 + 5 * M'.F) + 1 + (vortices.flatMap Vortex.encode).length)
        (vOutCap - (vortices.flatMap Vortex.encode).length) *
      Assn.block (h + n + e0Cap) n *
      Assn.block (h + n + e0Cap + n) 1 *
      Assn.block (h + n + e0Cap + n + 1) 1 *
      Assn.block (h + n + e0Cap + n + 2) 1 *
      Assn.block (h + (n + e0Cap + n + 3)) spChords *
      Assn.block (h + (n + e0Cap + n + 3) + spChords) workUsed *
      Assn.block (h + (n + e0Cap + n + 3) + spChords + workUsed) (spVort - workUsed) =
      Assn.block (h + n + E₀.encode.length) (sp - n - E₀.encode.length) := by
    have h1 : h + n + 1 + (1 + 5 * M'.F) + 1 + (vortices.flatMap Vortex.encode).length =
        h + n + E₀.encode.length := by rw [hE0_len]; wr_omega
    rw [h1]
    rw [block_add_eq_a (by dsimp only [vOutCap, e0Rest]; wr_omega),
      block_add_eq_a (by dsimp only [vOutCap, e0Rest]; wr_omega),
      block_add_eq_a (by dsimp only [vOutCap, e0Rest]; wr_omega),
      block_add_eq_a (by dsimp only [vOutCap, e0Rest]; wr_omega),
      block_add_eq_a (by dsimp only [vOutCap, e0Rest]; wr_omega),
      block_add_eq_a (by dsimp only [vOutCap, e0Rest]; wr_omega),
      block_add_eq_a (by dsimp only [vOutCap, e0Rest]; wr_omega)]
    congr 1; unfold sp lemma61Space; dsimp only [e0Cap, spChords, spVort, vOutCap, e0Rest]; wr_omega
  sep_apply hmerge_tail
  -- Verify `k0Mark` exact membership `u ∈ K₀` and `Lemma61Result`
  have hk0_len_fin : ms'.length = n := by
    rw [hms'_len, length_markListRun, length_markListRun, List.length_replicate]
  have hk0_iff : ∀ u < n, ms'.getD u 0 ≠ 0 ↔ u ∈ K₀ := by
    intro u hu
    have hu' : u < (markListRun (markListRun (List.replicate n 0) (vortices.flatMap Vortex.verts)) s.A).length := by
      rw [length_markListRun, length_markListRun, List.length_replicate]; exact hu
    rw [hms'_iff u hu',
      markListRun_getD_ne_zero _ s.A (by rw [length_markListRun, List.length_replicate]; exact hu),
      markListRun_getD_ne_zero _ (vortices.flatMap Vortex.verts) (by simp [hu])]
    have hrep0 : (List.replicate n 0).getD u 0 = 0 := by simp [List.getD_eq_getElem?_getD, hu]
    rw [hrep0]
    simp only [K₀, ne_eq, not_true_eq_false, false_or, Finset.mem_union, Finset.mem_filter,
      Finset.mem_range, hu, true_and, List.mem_toFinset]
    tauto
  have hL61 : Lemma61Result s.J s.A s.R s.σ K₀ E₀ := by
    have hcor := lemma61Algo_correct hJ hAsub hR hAcard hbreadth hdisj hM'_res hvLen_eq hvRes
    dsimp only at hcor
    exact ⟨_, hcor⟩
  have hE0_cap_le : E₀.encode.length ≤ lemma61E0Cap s.σ n F0 cCnt := by
    rw [hE0_len]; unfold lemma61E0Cap; dsimp only [vOutCap, e0Rest, Fcap] at *; wr_omega
  have hret_val : h + n + 1 + (1 + 5 * M'.F) + 1 + (vortices.flatMap Vortex.encode).length - (h + n) =
      E₀.encode.length := by rw [hE0_len]; wr_omega
  have hsp_addr : h + (n + e0Cap + n + 3) + spChords + workUsed + (spVort - workUsed) = h + sp := by
    unfold sp lemma61Space; dsimp only [e0Cap, spChords, spVort]; wr_omega
  subst houtEnd
  rw [hsp_addr]
  sep_step
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of jPtr (Assn.le_iSup_of srPtr
    (Assn.le_iSup_of h (Assn.le_iSup_of ms' (Assn.le_iSup_of K₀ (Assn.le_iSup_of E₀ le_rfl)))))) le_rfl)
  sep_entail
  -- Credit bound: `(Kch + 2 * Kord + 3000) * lemma61CostShape s`
  have hvl_le := remVortLoopCost_le hR hdisj Kord s.σ
  have hF0_le : F0 ≤ s.R.encode.length := by
    unfold SurfaceRendition.encode NodeMap.encode Map.encode; simp [F0]; wr_omega
  have haux_cs : ∀ cs : List Cell, cs.length ≤ (cs.flatMap Cell.encode).length := by
    intro cs; induction cs with
    | nil => simp
    | cons c ts ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have : 1 ≤ c.encode.length := by rw [l61_cell_encode_length]; wr_omega
      wr_omega
  have hcCnt_le : cCnt ≤ s.R.encode.length :=
    (haux_cs s.R.cells).trans (sum_cells_encode_le s.R)
  have hcs_ge : n + s.R.encode.length + s.A.length + 1 ≤ lemma61CostShape s := by
    unfold lemma61CostShape
    have h1 : 1 ≤ (s.σ + 1) * (s.σ + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have h2 : 1 ≤ Nat.log 2 (s.J.n + 1) + 1 := Nat.succ_pos _
    dsimp only [n]
    exact (Nat.le_mul_of_pos_left _ h1).trans (Nat.le_mul_of_pos_right _ h2)
  have hFc_le : F0 + cCnt ≤ s.R.encode.length := by
    have h1 : s.R.encode.length = 1 + 4 * F0 + 1 + (s.R.cells.flatMap Cell.encode).length := by
      unfold SurfaceRendition.encode NodeMap.encode Map.encode; simp [F0]; wr_omega
    have := haux_cs s.R.cells; wr_omega
  have hch_le1 : Kch * (n + F0 + cCnt + 1) ≤ Kch * lemma61CostShape s :=
    Nat.mul_le_mul_left Kch (by wr_omega)
  have hvl_le' : remVortLoopCost Kord s.σ s.R.cells 0 ≤ (2 * Kord + 2200) * lemma61CostShape s := by
    have hmono : (s.σ + 1) * (s.σ + 1) * (n + s.R.encode.length + 1) * (Nat.log 2 (n + 1) + 1) ≤
        lemma61CostShape s := by
      unfold lemma61CostShape; dsimp only [n]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by wr_omega))
    exact hvl_le.trans (Nat.mul_le_mul_left _ hmono)
  have hring : (Kch + 2 * Kord + 3000) * lemma61CostShape s =
      Kch * lemma61CostShape s + (2 * Kord + 2200) * lemma61CostShape s +
      800 * lemma61CostShape s := by ring
  dsimp only [F0, cCnt] at hch_le1
  wr_omega

/-! ## 5. Linkable module `lemma61Mod` -/

/-- Linkable Word-RAM module for **Lemma 6.1**.
Link alongside `lemma61ChordsMod`, `orderedBagsMod`, `flowMod`, `wramGraphMod`, `arrayMod`, and
`stackMod`. -/
def lemma61Mod : Module String :=
  ⟨[("vortDedupVerts", fun _ => vortDedupVerts),
    ("vortMapEdges", fun _ => vortMapEdges),
    ("vortClearVmap", fun _ => vortClearVmap),
    ("vortBuildLoc", fun idx => vortBuildLoc (idx "vortDedupVerts") (idx "vortMapEdges")
      (idx "ordMapList") (idx "vortClearVmap")),
    ("vortEmitCliqueFrom", fun _ => vortEmitCliqueFrom),
    ("vortEmitCliqueBag", fun idx => vortEmitCliqueBag (idx "vortEmitCliqueFrom")),
    ("vortEmitEdgesLoop", fun idx => vortEmitEdgesLoop (idx "vortEmitCliqueBag")),
    ("vortEmitBagsLoop", fun idx => vortEmitBagsLoop (idx "ordMapList")),
    ("vortEmitOne", fun idx => vortEmitOne (idx "copy") (idx "ordMapList") (idx "ordMarkList")
      (idx "vortEmitEdgesLoop") (idx "vortEmitBagsLoop")),
    ("vortProcessOne", fun idx => vortProcessOne (idx "vortBuildLoc") (idx "orderedBagsMain")
      (idx "vortEmitOne")),
    ("lemma61VortLoop", fun idx => lemma61VortLoop (idx "vortProcessOne")),
    ("lemma61MarkNodes", fun _ => lemma61MarkNodes),
    ("lemma61Main", fun idx => lemma61Main (idx "fill") (idx "ordCellsBuildMap")
      (idx "lemma61VortLoop") (idx "ordMarkList") (idx "lemma61MarkNodes"))]⟩

theorem lemma61Mod_noRand : lemma61Mod.NoRand := by
  intro q hq idx
  simp only [lemma61Mod, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [vortDedupVerts, vortMapEdges, vortClearVmap, vortBuildLoc,
    vortEmitCliqueFrom, vortEmitCliqueBag, vortEmitEdgesLoop, vortEmitBagsLoop, vortEmitOne,
    vortProcessOne, lemma61VortLoop, lemma61MarkNodes, lemma61Main, forRange, forUp, Stmt.NoRand]

end MinorDecomp

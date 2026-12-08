module

public import MinorDecomp.Nest.L107ChildPackA
public import MinorDecomp.Nest.L107ChildPackB
public import MinorDecomp.Nest.L107ChildPackHdr
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The answer of the children step

`l107ChildPack` writes the answer of the children step, `encParts (x.ansParts c0 c1)`, after the
two openings and the free step have written their words. It writes the filled host
(`l107ChildHost`) right after the twelve words of the header, then the next five parts
(`l107ChildPackA`), then the last four parts (`l107ChildPackB`), and then the header
(`l107ChildPackHdr`). Last it writes where the answer is and how long it is at `oc`, as the
children step must.

`l107ChildPack_meets` proves the spec `l107ChildPackSpec` from the specs of the four procedures.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Write the answer in the memory at `sc`, and its place and length at `oc`. It returns the end
of the memory it used. -/
wram_def l107ChildPack (hostP packAP packBP hdrP : ℕ) (n, drP, nV, nE, c0, c1, fr, sc, oc) {
  L := 3 * n + 2
  hS := mem[drP + 18 + 4 * L]
  hE := mem[drP + 19 + 4 * L]
  hostLen := hE - hS
  outP := sc + 10 + hostLen + 16 * (hostLen + 3)
  hl := hostP(n, drP, nV, nE, c0, c1, fr, sc, outP + 12)
  q := outP + 12 + hl
  k := packAP(n, drP, c0, c1, q)
  t := packBP(c0, c1, q, k)
  len := hdrP(c0, c1, hl, outP)
  mem[oc] := outP
  mem[oc + 1] := len
  return outP + 12 + (hostLen + 3 * (nV + nE) + 20) + (2 + (fr - c0))
}

/-- The time of `l107ChildPack`. -/
noncomputable abbrev L107ChildIn2.packCost {D : ℕ → ℕ} (y : L107ChildIn2 D) : ℕ :=
  l107ChildHostCost y.x.idx.d.host.encode.length y.x.idx.I.S.graph.n y.x.idx.I.S.graph.m +
    y.packACost + y.packBCost + 700

/-- **The spec of `l107ChildPack`.**

* **Arguments:** `[n, drP, |V(G)|, |E(G)|, c0, c1, fr, sc, oc]`.
* **Precondition:** the drawing at `drP`, the words of the two openings at `c0` and `c1` (they
  fit in the `fr - c0` words from `c0` on), the words of the free step at `fr`, the free memory
  of the step at `sc` (the memory of the host step, the header, the room of the filled host, and
  room for the other nine parts), and two free words at `oc`.
* **Postcondition:** all lists are kept, the memory of the host step is a block, the answer
  `encParts (y.x.ansParts y.c0 y.c1)` is right after it, and its place and length are at `oc`.
  The rest of the memory of the step is a block. The value is the end of that memory. -/
noncomputable def l107ChildPackSpec (w : ℕ) (D : ℕ → ℕ) : Spec (L107ChildIn2 D) where
  pre := fun y args =>
    let x := y.x
    let nV := x.idx.I.S.graph.n
    let nE := x.idx.I.S.graph.m
    let vf := l107ChildSetList nV (x.idx.d.freeV x.idx.m x.idx.Z₂l.toFinset x.idx.side)
    let ef := l107ChildSetList nE (x.idx.d.freeE x.idx.m x.idx.Z₂l.toFinset x.idx.side)
    ⨆ (drP : ℕ) (c0 : ℕ) (c1 : ℕ) (fr : ℕ) (sc : ℕ) (oc : ℕ),
      ⌜args = [x.idx.I.n, drP, nV, nE, c0, c1, fr, sc, oc] ∧
        drP + x.idx.d.words.length < 2 ^ w ∧
        c0 + (l107ChildOpenWords x l107Op0 c0 y.c0).length < 2 ^ w ∧
        c1 + (l107ChildOpenWords x l107Op1 c1 y.c1).length < 2 ^ w ∧
        (l107ChildOpenWords x l107Op0 c0 y.c0).length +
          (l107ChildOpenWords x l107Op1 c1 y.c1).length ≤ fr - c0 ∧
        fr + 2 + nV + nE < 2 ^ w ∧
        sc + (l107ChildHostSize x.idx.d.host.encode.length + 12 +
          l107ChildHostCap x.idx.d.host.encode.length nV nE + (2 + (fr - c0))) < 2 ^ w ∧
        oc + 2 < 2 ^ w⌝ *
      Assn.list drP x.idx.d.words *
      Assn.list c0 (l107ChildOpenWords x l107Op0 c0 y.c0) *
      Assn.list c1 (l107ChildOpenWords x l107Op1 c1 y.c1) *
      Assn.list fr [vf.length, ef.length] * Assn.list (fr + 2) vf * Assn.list (fr + 2 + nV) ef *
      Assn.free sc (l107ChildHostSize x.idx.d.host.encode.length + 12 +
        l107ChildHostCap x.idx.d.host.encode.length nV nE + (2 + (fr - c0))) *
      Assn.free oc 2
  post := fun y args v =>
    let x := y.x
    let nV := x.idx.I.S.graph.n
    let nE := x.idx.I.S.graph.m
    let vf := l107ChildSetList nV (x.idx.d.freeV x.idx.m x.idx.Z₂l.toFinset x.idx.side)
    let ef := l107ChildSetList nE (x.idx.d.freeE x.idx.m x.idx.Z₂l.toFinset x.idx.side)
    ⨆ (drP : ℕ) (c0 : ℕ) (c1 : ℕ) (fr : ℕ) (sc : ℕ) (oc : ℕ),
      ⌜args = [x.idx.I.n, drP, nV, nE, c0, c1, fr, sc, oc] ∧
        v = sc + (l107ChildHostSize x.idx.d.host.encode.length + 12 +
          l107ChildHostCap x.idx.d.host.encode.length nV nE + (2 + (fr - c0)))⌝ *
      Assn.list drP x.idx.d.words *
      Assn.list c0 (l107ChildOpenWords x l107Op0 c0 y.c0) *
      Assn.list c1 (l107ChildOpenWords x l107Op1 c1 y.c1) *
      Assn.list fr [vf.length, ef.length] * Assn.list (fr + 2) vf * Assn.list (fr + 2 + nV) ef *
      Assn.block sc (l107ChildHostSize x.idx.d.host.encode.length) *
      (oc ↦ sc + l107ChildHostSize x.idx.d.host.encode.length) *
      (oc + 1 ↦ (encParts (x.ansParts y.c0 y.c1)).length) *
      Assn.list (sc + l107ChildHostSize x.idx.d.host.encode.length)
        (encParts (x.ansParts y.c0 y.c1)) *
      Assn.block (sc + l107ChildHostSize x.idx.d.host.encode.length +
          (encParts (x.ansParts y.c0 y.c1)).length)
        (v - (sc + l107ChildHostSize x.idx.d.host.encode.length +
          (encParts (x.ansParts y.c0 y.c1)).length))

end

public section

/-- The memory of `l107ChildPack`, cut into its four regions. -/
theorem l107cm_pack_split (a h nV nE k : ℕ) :
    Assn.free a (l107ChildHostSize h + 12 + l107ChildHostCap h nV nE + (2 + k)) =
      Assn.free a (l107ChildHostSize h) * Assn.free (a + l107ChildHostSize h) 12 *
        Assn.free (a + (l107ChildHostSize h + 12)) (l107ChildHostCap h nV nE) *
        Assn.free (a + (l107ChildHostSize h + 12 + l107ChildHostCap h nV nE)) (2 + k) := by
  rw [Assn.free_add', Assn.free_add', Assn.free_add']

/-- Two words written in a list of two zeros are two cells. -/
theorem l107cm_list_set_two (a u v : ℕ) :
    Assn.list a (([0, 0].set 0 u).set 1 v) = (a ↦ u) * (a + 1 ↦ v) := by
  simp

/-- The nine parts after the host, joined from the left. -/
theorem l107cm_reassoc (P e f g h : List ℕ) (r : ℕ) :
    P ++ (e ++ f ++ g ++ h) ++ List.replicate r 0 =
      P ++ e ++ f ++ g ++ h ++ List.replicate r 0 := by
  simp only [List.append_assoc]

/-- The length of the words of ten parts, when the second part has two words. -/
theorem l107cm_encParts10_length (B H a b c d e f g h : List ℕ) (hH : H.length = 2) :
    (encParts [B, H, a, b, c, d, e, f, g, h]).length = 12 + B.length + 2 + a.length + b.length +
      c.length + d.length + e.length + f.length + g.length + h.length := by
  simp only [encParts, partStarts, List.length_cons, List.length_nil, List.length_append,
    List.flatten_cons, List.flatten_nil, List.append_nil, hH]
  wr_omega

variable {D : ℕ → ℕ}

set_option hygiene false in
/-- The number of vertices of the graph, in the proof below. -/
local notation "xnV" => x.idx.I.S.graph.n
set_option hygiene false in
/-- The number of edges of the graph, in the proof below. -/
local notation "xnE" => x.idx.I.S.graph.m
set_option hygiene false in
/-- The length of the words of the host, in the proof below. -/
local notation "xhL" => x.idx.d.host.encode.length
set_option hygiene false in
/-- The vertices of the vortex cell of an opening, in the proof below. -/
local notation "xvL" o => (l107CoreVList (x.core o))
set_option hygiene false in
/-- The edges of the vortex cell of an opening, in the proof below. -/
local notation "xeL" o => (l107CoreEList (x.core o))
set_option hygiene false in
/-- The ends of the gap radial paths of an opening, in the proof below. -/
local notation "xre" o => (l107CoreRayEnds (x.core o))
set_option hygiene false in
/-- The child cylinder of the first opening, in the proof below. -/
local notation "xcy0" => (l107CoreChildCyl (x.core l107Op0) ch0)
set_option hygiene false in
/-- The child cylinder of the second opening, in the proof below. -/
local notation "xcy1" => (l107CoreChildCyl (x.core l107Op1) ch1)
set_option hygiene false in
/-- The holes, in the proof below. -/
local notation "xHo" => (List.ofFn fun o => (x.idx.d.hole o).1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- `l107ChildPack` meets its spec, when its four procedures meet theirs. -/
theorem l107ChildPack_meets {w : ℕ} {p : Program} {f hostP packAP packBP hdrP : ℕ}
    (hp : p.procs[f]? = some (l107ChildPack hostP packAP packBP hdrP))
    (hH : Meets w p hostP ((l107ChildHostSpec w D).withCost fun y _ =>
      l107ChildHostCost y.x.idx.d.host.encode.length y.x.idx.I.S.graph.n y.x.idx.I.S.graph.m))
    (hA : Meets w p packAP ((l107ChildPackASpec w D).withCost fun yR _ => yR.1.packACost))
    (hB : Meets w p packBP ((l107ChildPackBSpec w D).withCost fun yPR _ => yPR.1.packBCost))
    (hR : Meets w p hdrP ((l107ChildPackHdrSpec w D).withCost fun _ _ => 300)) :
    Meets w p f ((l107ChildPackSpec w D).withCost fun y _ => y.packCost) := by
  sep_enter y with hdr hc0 hc1 hW hfr hsc hoc
  rcases y with ⟨x, ch0, ch1⟩
  dsimp only [L107ChildIn2.packCost, L107ChildIn2.packACost, L107ChildIn2.packBCost,
    L107ChildIn2.packALen, L107ChildIn2.packBLen, L107ChildIn2.packA, L107ChildIn2.packB] at *
  -- The facts about the lists.
  have hpl := x.dr_parts_length
  have hWl : x.idx.d.parts.length + 2 ≤ x.idx.d.words.length := by
    have := encParts_length x.idx.d.parts
    rw [show x.idx.d.words = encParts x.idx.d.parts from rfl, this]
    wr_omega
  have hhl := x.host_len
  have hgS : ∀ h, x.idx.d.words[4 * (3 * x.idx.I.n + 2) + 18]'h =
      partStart x.idx.d.parts (17 + 4 * (3 * x.idx.I.n + 2)) :=
    fun h => x.dr_get (by wr_omega) (by wr_omega) h
  have hgE : ∀ h, x.idx.d.words[4 * (3 * x.idx.I.n + 2) + 19]'h =
      partStart x.idx.d.parts (17 + 4 * (3 * x.idx.I.n + 2) + 1) :=
    fun h => x.dr_get (by wr_omega) (by wr_omega) h
  have hsz : l107ChildHostSize xhL = 10 + xhL + 16 * (xhL + 3) := rfl
  have hcap : l107ChildHostCap xhL xnV xnE = xhL + 3 * (xnV + xnE) + 20 := rfl
  have hk : BandKind.planar.openings = 2 := rfl
  have hho : (xHo).length = 2 := List.length_ofFn
  have hl0 : (l107ChildOpenWords x l107Op0 c0 ch0).length = 8 + (xvL l107Op0).length +
      (xeL l107Op0).length + (xre l107Op0).length + (xcy0).length := l107RegionWords_length _ _ _ _ _
  have hl1 : (l107ChildOpenWords x l107Op1 c1 ch1).length = 8 + (xvL l107Op1).length +
      (xeL l107Op1).length + (xre l107Op1).length + (xcy1).length := l107RegionWords_length _ _ _ _ _
  have hBc : x.hostEnc.length ≤ l107ChildHostCap xhL xnV xnE := by
    have h := l107ChildHostRend_encode_length_le x.idx.d.host_rend.2.2.1.1 x.idx.d.hole
      (x.idx.d.holeV x.idx.m x.idx.Z₂l.toFinset x.idx.side)
      (x.idx.d.holeE x.idx.m x.idx.Z₂l.toFinset x.idx.side)
      (x.idx.d.freeV x.idx.m x.idx.Z₂l.toFinset x.idx.side)
      (x.idx.d.freeE x.idx.m x.idx.Z₂l.toFinset x.idx.side) (G := x.idx.I.S.graph)
    have h2 : BandKind.planar.openings * (xnV + xnE) = 2 * (xnV + xnE) := by rw [hk]
    rw [hcap]
    exact le_trans h (by wr_omega)
  have hans := l107cm_encParts10_length x.hostEnc (xHo) (xvL l107Op0) (xvL l107Op1) (xeL l107Op0)
    (xeL l107Op1) (xcy0) (xcy1) (xre l107Op0) (xre l107Op1) hho
  have hansP : encParts (x.ansParts ch0 ch1) = encParts [x.hostEnc, xHo, xvL l107Op0,
      xvL l107Op1, xeL l107Op0, xeL l107Op1, xcy0, xcy1, xre l107Op0, xre l107Op1] := rfl
  rw [← hansP] at hans
  -- The words of the drawing and the starts of its parts are not unfolded below.
  generalize hWd : x.idx.d.words = W at *
  generalize partStart x.idx.d.parts (17 + 4 * (3 * x.idx.I.n + 2) + 1) = s18 at *
  generalize partStart x.idx.d.parts (17 + 4 * (3 * x.idx.I.n + 2)) = s17 at *
  sep_apply (l107cm_pack_split sc xhL xnV xnE (fr - c0))
  -- The filled host.
  sep_step
  subst hL
  sep_step
  obtain rfl : hS = s17 := hhS.trans (hgS _)
  sep_step
  obtain rfl : hE = s18 := hhE.trans (hgE _)
  iterate 2 sep_step
  sep_step from (⟨x, ch0, ch1⟩ : L107ChildIn2 D)
  sep_step
  sep_apply (Assn.free_add' (sc + l107ChildHostSize xhL + 12 + x.hostEnc.length)
    (l107ChildHostCap xhL xnV xnE - x.hostEnc.length) (2 + (fr - c0))).symm
  -- The next five parts, then the last four.
  sep_step from ((⟨x, ch0, ch1⟩, l107ChildHostCap xhL xnV xnE - x.hostEnc.length +
    (2 + (fr - c0))) : L107ChildIn2 D × ℕ)
  sep_step from ((⟨x, ch0, ch1⟩, ((((xHo ++ xvL l107Op0) ++ xvL l107Op1) ++ xeL l107Op0) ++
      xeL l107Op1), l107ChildHostCap xhL xnV xnE - x.hostEnc.length + (2 + (fr - c0)) -
      (2 + (xvL l107Op0).length + (xvL l107Op1).length + (xeL l107Op0).length +
        (xeL l107Op1).length)) : L107ChildIn2 D × List ℕ × ℕ)
  dsimp only [L107ChildIn2.packA, L107ChildIn2.packALen, L107ChildIn2.packB,
    L107ChildIn2.packBLen]
  -- The header.
  sep_step from (⟨x, ch0, ch1⟩ : L107ChildIn2 D)
  dsimp only [L107ChildIn2.ansHdr, L107ChildIn2.ansLen]
  -- The place and the length of the answer.
  sep_apply (show Assn.free oc 2 = Assn.list oc [0, 0] from rfl)
  iterate 2 sep_step
  sep_apply (l107cm_list_set_two oc _ _)
  -- The answer, as one list.
  sep_apply (l107cm_list_eq (a := sc + l107ChildHostSize xhL + 12 + x.hostEnc.length)
    (l107cm_reassoc _ _ _ _ _ _))
  sep_apply (l107cm_pack_join (sc + l107ChildHostSize xhL) _ x.hostEnc (xHo) (xvL l107Op0)
    (xvL l107Op1) (xeL l107Op0) (xeL l107Op1) (xcy0) (xcy1) (xre l107Op0) (xre l107Op1) hho)
  rw [← hansP]
  sep_apply (Assn.free_le_block
    (sc + l107ChildHostSize xhL + (encParts (x.ansParts ch0 ch1)).length) _)
  obtain rfl : len = (encParts (x.ansParts ch0 ch1)).length := by
    rw [hans, hlen]
  subst hWd
  sep_run
  all_goals first
    | (subst hk_1; simp only [L107ChildIn2.packALen, List.length_append, hho])
    | (subst hWd; exact hdr)

end

end MinorDecomp

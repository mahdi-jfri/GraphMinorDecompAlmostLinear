module

public import MinorDecomp.Nest.L107ChildOpen
public import MinorDecomp.Nest.L107ChildHostProg
public import MinorDecomp.Wall.Lemma131Math
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The filled host of the planar children step

`l107ChildHost` writes the words of the filled host (`L107ChildIn.hostEnc`). It copies the two
holes and the host out of the drawing, writes the tables of the vertices and the edges of the
two vortex cells (their places in the words of the two openings, `l107ChildOpenWords`), and calls
the procedure of the filled host (`l107ChildHostFillWords`, W4). The free vertices and edges are
those that `l107ChildFree` wrote.

`l107ChildHost_meets` proves the spec `l107ChildHostSpec` from the spec of W4.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The input of the steps after the two openings: the input of the children step, and the
children of the spheres of the two openings that the core chose. -/
structure L107ChildIn2 (D : ℕ → ℕ) where
  /-- The input of the children step. -/
  x : L107ChildIn D
  /-- The child of the sphere of the first opening. -/
  c0 : L107CoreChData (x.core l107Op0)
  /-- The child of the sphere of the second opening. -/
  c1 : L107CoreChData (x.core l107Op1)

/-- A value for each of the two openings. -/
def l107OpPair {α : Type*} (a0 a1 : α) : Fin BandKind.planar.openings → α := ![a0, a1]

/-- The free memory of the host step: five tables of two words, the host, and the scratch of
W4. -/
def l107ChildHostSize (hostLen : ℕ) : ℕ := 10 + hostLen + 16 * (hostLen + 3)

/-- The room for the words of the filled host (`l107ChildHostRend_encode_length_le`). -/
def l107ChildHostCap (hostLen nV nE : ℕ) : ℕ := hostLen + 3 * (nV + nE) + 20

/-- The filled host, in the free memory at `sc` and the room at `dst`: the tables, the copy of
the host, and the call of W4. It returns the length of the words of the filled host. -/
wram_def l107ChildHost (copyP fillP : ℕ) (n, drP, nV, nE, c0, c1, fr, sc, dst) {
  L := 3 * n + 2
  hS := mem[drP + 18 + 4 * L]
  hE := mem[drP + 19 + 4 * L]
  hostLen := hE - hS
  t := copyP(drP, hE, sc, 0, 2)
  lv0 := mem[c0 + 5]
  lv1 := mem[c1 + 5]
  le0 := mem[c0 + 7]
  le1 := mem[c1 + 7]
  mem[sc + 2] := c0 + 8
  mem[sc + 3] := c1 + 8
  mem[sc + 4] := lv0
  mem[sc + 5] := lv1
  mem[sc + 6] := c0 + 8 + lv0
  mem[sc + 7] := c1 + 8 + lv1
  mem[sc + 8] := le0
  mem[sc + 9] := le1
  hP := sc + 10
  t := copyP(drP, hS, hP, 0, hostLen)
  lvf := mem[fr]
  lef := mem[fr + 1]
  r := fillP(2, hP, hostLen, sc, sc + 2, sc + 4, sc + 6, sc + 8, fr + 2, lvf, fr + 2 + nV, lef,
    dst, hP + hostLen)
  return r
}

/-- The time of `l107ChildHost`. -/
def l107ChildHostCost (hostLen nV nE : ℕ) : ℕ :=
  l107ChildHostFillCost hostLen nV nE BandKind.planar.openings + 21 * hostLen + 400

/-- **The spec of `l107ChildHost`.**

* **Arguments:** `[n, drP, |V(G)|, |E(G)|, c0, c1, fr, sc, dst]`.
* **Precondition:** the drawing at `drP`, the words of the two openings at `c0` and `c1`, the
  words of `l107ChildFree` at `fr`, the free memory of the step at `sc`, and the room for the
  filled host at `dst`.
* **Postcondition:** all lists are kept, the memory at `sc` is a block, and the words of the
  filled host are at `dst`. The value is their length. -/
noncomputable def l107ChildHostSpec (w : ℕ) (D : ℕ → ℕ) : Spec (L107ChildIn2 D) where
  pre := fun y args =>
    let x := y.x
    let nV := x.idx.I.S.graph.n
    let nE := x.idx.I.S.graph.m
    let hostLen := x.idx.d.host.encode.length
    let vf := l107ChildSetList nV (x.idx.d.freeV x.idx.m x.idx.Z₂l.toFinset x.idx.side)
    let ef := l107ChildSetList nE (x.idx.d.freeE x.idx.m x.idx.Z₂l.toFinset x.idx.side)
    ⨆ (drP : ℕ) (c0 : ℕ) (c1 : ℕ) (fr : ℕ) (sc : ℕ) (dst : ℕ),
      ⌜args = [x.idx.I.n, drP, nV, nE, c0, c1, fr, sc, dst] ∧
        drP + x.idx.d.words.length < 2 ^ w ∧
        c0 + (l107ChildOpenWords x l107Op0 c0 y.c0).length < 2 ^ w ∧
        c1 + (l107ChildOpenWords x l107Op1 c1 y.c1).length < 2 ^ w ∧
        fr + 2 + nV + nE < 2 ^ w ∧ sc + l107ChildHostSize hostLen < 2 ^ w ∧
        dst + l107ChildHostCap hostLen nV nE < 2 ^ w⌝ *
      Assn.list drP x.idx.d.words *
      Assn.list c0 (l107ChildOpenWords x l107Op0 c0 y.c0) *
      Assn.list c1 (l107ChildOpenWords x l107Op1 c1 y.c1) *
      Assn.list fr [vf.length, ef.length] * Assn.list (fr + 2) vf * Assn.list (fr + 2 + nV) ef *
      Assn.free sc (l107ChildHostSize hostLen) * Assn.free dst (l107ChildHostCap hostLen nV nE)
  post := fun y args v =>
    let x := y.x
    let nV := x.idx.I.S.graph.n
    let nE := x.idx.I.S.graph.m
    let hostLen := x.idx.d.host.encode.length
    let vf := l107ChildSetList nV (x.idx.d.freeV x.idx.m x.idx.Z₂l.toFinset x.idx.side)
    let ef := l107ChildSetList nE (x.idx.d.freeE x.idx.m x.idx.Z₂l.toFinset x.idx.side)
    ⨆ (drP : ℕ) (c0 : ℕ) (c1 : ℕ) (fr : ℕ) (sc : ℕ) (dst : ℕ),
      ⌜args = [x.idx.I.n, drP, nV, nE, c0, c1, fr, sc, dst] ∧ v = x.hostEnc.length⌝ *
      Assn.list drP x.idx.d.words *
      Assn.list c0 (l107ChildOpenWords x l107Op0 c0 y.c0) *
      Assn.list c1 (l107ChildOpenWords x l107Op1 c1 y.c1) *
      Assn.list fr [vf.length, ef.length] * Assn.list (fr + 2) vf * Assn.list (fr + 2 + nV) ef *
      Assn.block sc (l107ChildHostSize hostLen) * Assn.list dst x.hostEnc *
      Assn.free (dst + x.hostEnc.length) (l107ChildHostCap hostLen nV nE - x.hostEnc.length)

end

public section

/-- A list of one value for each opening, written out. -/
theorem l107cm_ofFn_op {α : Type*} (f : Fin BandKind.planar.openings → α) :
    List.ofFn f = [f l107Op0, f l107Op1] := rfl

/-- One assertion for each opening, as the product `assnSepFin`. -/
theorem l107cm_sepFin_op (P : Fin BandKind.planar.openings → Assn) :
    P l107Op0 * P l107Op1 = assnSepFin P := by
  show _ = (List.ofFn P).foldr (· * ·) Assn.emp
  rw [l107cm_ofFn_op]
  simp only [List.foldr_cons, List.foldr_nil, ← Assn.one_def, mul_one]

/-- Two lists, one for each opening, as the product `assnSepFin`. -/
theorem l107cm_sepFin_lists (a0 a1 : ℕ) (L : Fin BandKind.planar.openings → List ℕ)
    (l0 l1 : List ℕ) (h0 : L l107Op0 = l0) (h1 : L l107Op1 = l1) :
    Assn.list a0 l0 * Assn.list a1 l1 =
      assnSepFin (fun o => Assn.list (l107OpPair a0 a1 o) (L o)) := by
  rw [← l107cm_sepFin_op, ← h0, ← h1]
  rfl

/-- The memory of the host step, filled, is one block. -/
theorem l107cm_host_fold (a h : ℕ) (l0 l1 l2 l3 l4 B : List ℕ) (h0 : l0.length = 2)
    (h1 : l1.length = 2) (h2 : l2.length = 2) (h3 : l3.length = 2) (h4 : l4.length = 2)
    (hB : B.length = h) :
    Assn.list a l0 * Assn.list (a + 2) l1 * Assn.list (a + 4) l2 * Assn.list (a + 6) l3 *
        Assn.list (a + 8) l4 * Assn.list (a + 10) B * Assn.block (a + 10 + h) (16 * (h + 3)) ≤
      Assn.block a (l107ChildHostSize h) := by
  have e : Assn.list a l0 * Assn.list (a + 2) l1 * Assn.list (a + 4) l2 * Assn.list (a + 6) l3 *
      Assn.list (a + 8) l4 * Assn.list (a + 10) B =
      Assn.list a (l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ B) := by
    simp only [Assn.list_append, List.length_append, h0, h1, h2, h3, h4]
  rw [e, show l107ChildHostSize h = (l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ B).length + 16 * (h + 3) by
    simp only [List.length_append, h0, h1, h2, h3, h4, hB, l107ChildHostSize]]
  exact l107cm_list_block _ (by simp only [List.length_append, h0, h1, h2, h3, h4, hB]; wr_omega)

/-- Each opening is the first or the second. -/
theorem l107Op_cases (o : Fin BandKind.planar.openings) : o = l107Op0 ∨ o = l107Op1 := by
  rcases o with ⟨i, hi⟩
  simp only [BandKind.openings] at hi
  interval_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Two lists at the same place with equal words. -/
theorem l107cm_list_eq {a : ℕ} {l l' : List ℕ} (h : l = l') : Assn.list a l = Assn.list a l' :=
  h ▸ rfl

/-- The free memory of the host step, cut into its seven regions. -/
theorem l107cm_host_split (a h : ℕ) :
    Assn.free a (l107ChildHostSize h) =
      Assn.free a 2 * Assn.free (a + 2) 2 * Assn.free (a + (2 + 2)) 2 *
        Assn.free (a + (2 + 2 + 2)) 2 * Assn.free (a + (2 + 2 + 2 + 2)) 2 *
        Assn.free (a + (2 + 2 + 2 + 2 + 2)) h *
        Assn.free (a + (2 + 2 + 2 + 2 + 2 + h)) (16 * (h + 3)) := by
  rw [show l107ChildHostSize h = 2 + 2 + 2 + 2 + 2 + h + 16 * (h + 3) by
    unfold l107ChildHostSize; wr_omega]
  rw [Assn.free_add' a (2 + 2 + 2 + 2 + 2 + h) (16 * (h + 3)),
    Assn.free_add' a (2 + 2 + 2 + 2 + 2) h, Assn.free_add' a (2 + 2 + 2 + 2) 2,
    Assn.free_add' a (2 + 2 + 2) 2, Assn.free_add' a (2 + 2) 2, Assn.free_add' a 2 2]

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
/-- The vertices of the vortex cell of `o`, in the proof below. -/
local notation "xVh" => x.idx.d.holeV x.idx.m x.idx.Z₂l.toFinset x.idx.side
set_option hygiene false in
/-- The edges of the vortex cell of `o`, in the proof below. -/
local notation "xEh" => x.idx.d.holeE x.idx.m x.idx.Z₂l.toFinset x.idx.side
set_option hygiene false in
/-- The free vertices, in the proof below. -/
local notation "xVF" => (l107ChildSetList x.idx.I.S.graph.n
  (x.idx.d.freeV x.idx.m x.idx.Z₂l.toFinset x.idx.side))
set_option hygiene false in
/-- The free edges, in the proof below. -/
local notation "xEF" => (l107ChildSetList x.idx.I.S.graph.m
  (x.idx.d.freeE x.idx.m x.idx.Z₂l.toFinset x.idx.side))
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
/-- The words of the filled host, in the proof below. -/
local notation "xOut" => (l107ChildHostRend x.idx.I.S.graph x.idx.d.host
  x.idx.d.host_rend.2.2.1.1 x.idx.d.hole xVh xEh
  (x.idx.d.freeV x.idx.m x.idx.Z₂l.toFinset x.idx.side)
  (x.idx.d.freeE x.idx.m x.idx.Z₂l.toFinset x.idx.side)).encode

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- `l107ChildHost` meets its spec, when W4 meets its spec. -/
theorem l107ChildHost_meets {w : ℕ} {p : Program} {f copyP fillP : ℕ}
    (hp : p.procs[f]? = some (l107ChildHost copyP fillP))
    (hC : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15))
    (hF : Meets w p fillP (l107ChildHostFillSpec w)) :
    Meets w p f ((l107ChildHostSpec w D).withCost fun y _ =>
      l107ChildHostCost y.x.idx.d.host.encode.length y.x.idx.I.S.graph.n
        y.x.idx.I.S.graph.m) := by
  sep_enter y with hdr hc0 hc1 hfr hsc hdst
  rcases y with ⟨x, ch0, ch1⟩
  dsimp only [l107ChildHostCost] at *
  -- The facts about the lists.
  have hpl := x.dr_parts_length
  have hWl : x.idx.d.parts.length + 2 ≤ x.idx.d.words.length := by
    have := encParts_length x.idx.d.parts
    rw [show x.idx.d.words = encParts x.idx.d.parts from rfl, this]
    wr_omega
  have hhl := x.host_len
  have hhostfit : partStart x.idx.d.parts (17 + 4 * (3 * x.idx.I.n + 2)) + xhL ≤
      x.idx.d.words.length := by
    have h := partStart_add_le x.idx.d.parts (i := 17 + 4 * (3 * x.idx.I.n + 2)) (by wr_omega)
    rwa [x.dr_getD_host] at h
  have hholefit : partStart x.idx.d.parts (17 + 4 * (3 * x.idx.I.n + 2) + 1) + 2 ≤
      x.idx.d.words.length := by
    have h := partStart_add_le x.idx.d.parts (i := 18 + 4 * (3 * x.idx.I.n + 2)) (by wr_omega)
    rw [x.dr_getD_holes, List.length_ofFn] at h
    rw [show 17 + 4 * (3 * x.idx.I.n + 2) + 1 = 18 + 4 * (3 * x.idx.I.n + 2) by wr_omega]
    exact h
  have hgS : ∀ h, x.idx.d.words[4 * (3 * x.idx.I.n + 2) + 18]'h =
      partStart x.idx.d.parts (17 + 4 * (3 * x.idx.I.n + 2)) :=
    fun h => x.dr_get (by wr_omega) (by wr_omega) h
  have hgE : ∀ h, x.idx.d.words[4 * (3 * x.idx.I.n + 2) + 19]'h =
      partStart x.idx.d.parts (17 + 4 * (3 * x.idx.I.n + 2) + 1) :=
    fun h => x.dr_get (by wr_omega) (by wr_omega) h
  have hslH := x.host_slice
  have hslO := x.holes_slice
  have hsz : l107ChildHostSize xhL = 10 + xhL + 16 * (xhL + 3) := rfl
  have hcap : l107ChildHostCap xhL xnV xnE = xhL + 3 * (xnV + xnE) + 20 := rfl
  have hscr : l107ChildHostFillScratch xhL BandKind.planar.openings = 16 * (xhL + 3) := rfl
  have hk : BandKind.planar.openings = 2 := rfl
  have hl0 : (l107ChildOpenWords x l107Op0 c0 ch0).length = 8 + (xvL l107Op0).length +
      (xeL l107Op0).length + (xre l107Op0).length + (l107CoreChildCyl (x.core l107Op0) ch0).length :=
    l107RegionWords_length _ _ _ _ _
  have hl1 : (l107ChildOpenWords x l107Op1 c1 ch1).length = 8 + (xvL l107Op1).length +
      (xeL l107Op1).length + (xre l107Op1).length + (l107CoreChildCyl (x.core l107Op1) ch1).length :=
    l107RegionWords_length _ _ _ _ _
  have hvf := l107ChildSetList_length_le xnV
    (x.idx.d.freeV x.idx.m x.idx.Z₂l.toFinset x.idx.side)
  have hef := l107ChildSetList_length_le xnE
    (x.idx.d.freeE x.idx.m x.idx.Z₂l.toFinset x.idx.side)
  have hmapF := MinorDecomp.Wall.rendition_F_le_encode x.idx.d.host
  have hcl := MinorDecomp.Wall.rendition_cells_le_encode x.idx.d.host
  have hout : (xOut).length ≤ l107ChildHostCap xhL xnV xnE := by
    have h := l107ChildHostRend_encode_length_le x.idx.d.host_rend.2.2.1.1 x.idx.d.hole xVh xEh
      (x.idx.d.freeV x.idx.m x.idx.Z₂l.toFinset x.idx.side)
      (x.idx.d.freeE x.idx.m x.idx.Z₂l.toFinset x.idx.side) (G := x.idx.I.S.graph)
    have h2 : BandKind.planar.openings * (xnV + xnE) = 2 * (xnV + xnE) := by rw [hk]
    rw [hcap]
    wr_omega
  have hptr : ∀ o : Fin BandKind.planar.openings,
      l107OpPair (c0 + 8) (c1 + 8) o + (l107ChildSetList xnV (xVh o)).length < 2 ^ w ∧
      l107OpPair (c0 + 8 + (xvL l107Op0).length) (c1 + 8 + (xvL l107Op1).length) o +
        (l107ChildSetList xnE (xEh o)).length < 2 ^ w := by
    intro o
    rcases l107Op_cases o with rfl | rfl
    · show c0 + 8 + (xvL l107Op0).length < 2 ^ w ∧
        c0 + 8 + (xvL l107Op0).length + (xeL l107Op0).length < 2 ^ w
      wr_omega
    · show c1 + 8 + (xvL l107Op1).length < 2 ^ w ∧
        c1 + 8 + (xvL l107Op1).length + (xeL l107Op1).length < 2 ^ w
      wr_omega
  -- The words of the drawing and the starts of its parts are not unfolded below.
  generalize hWd : x.idx.d.words = W at *
  generalize partStart x.idx.d.parts (17 + 4 * (3 * x.idx.I.n + 2) + 1) = s18 at *
  generalize partStart x.idx.d.parts (17 + 4 * (3 * x.idx.I.n + 2)) = s17 at *
  -- The words of the two openings, cut into their header and their lists.
  sep_apply (show Assn.list c0 (l107ChildOpenWords x l107Op0 c0 ch0) = Assn.list c0
    (l107RegionWords c0 (xvL l107Op0) (xeL l107Op0) (xre l107Op0)
      (l107CoreChildCyl (x.core l107Op0) ch0)) from rfl)
  sep_apply (l107RegionWords_split c0 (xvL l107Op0) (xeL l107Op0) (xre l107Op0)
    (l107CoreChildCyl (x.core l107Op0) ch0))
  sep_apply (show Assn.list c1 (l107ChildOpenWords x l107Op1 c1 ch1) = Assn.list c1
    (l107RegionWords c1 (xvL l107Op1) (xeL l107Op1) (xre l107Op1)
      (l107CoreChildCyl (x.core l107Op1) ch1)) from rfl)
  sep_apply (l107RegionWords_split c1 (xvL l107Op1) (xeL l107Op1) (xre l107Op1)
    (l107CoreChildCyl (x.core l107Op1) ch1))
  sep_apply (l107cm_host_split sc xhL)
  -- The host and the holes in the drawing.
  sep_step
  subst hL
  sep_step
  obtain rfl : hS = s17 := hhS.trans (hgS _)
  sep_step
  obtain rfl : hE = s18 := hhE.trans (hgE _)
  sep_step
  sep_apply (show Assn.free sc 2 = Assn.list sc (List.replicate 2 0) from rfl)
  sep_step from (W, List.replicate 2 0, hE, 0, 2)
  rw [l107cm_copy_fresh, hslO]
  -- The tables of the vortex cells.
  sep_step
  obtain rfl : lv0 = (xvL l107Op0).length := hlv0.trans rfl
  sep_step
  obtain rfl : lv1 = (xvL l107Op1).length := hlv1.trans rfl
  sep_step
  obtain rfl : le0 = (xeL l107Op0).length := hle0.trans rfl
  sep_step
  obtain rfl : le1 = (xeL l107Op1).length := hle1.trans rfl
  sep_apply (show Assn.free (sc + 2) 2 = Assn.list (sc + 2) [0, 0] from rfl)
  sep_apply (show Assn.free (sc + (2 + 2)) 2 = Assn.list (sc + (2 + 2)) [0, 0] from rfl)
  sep_apply (show Assn.free (sc + (2 + 2 + 2)) 2 = Assn.list (sc + (2 + 2 + 2)) [0, 0] from rfl)
  sep_apply (show Assn.free (sc + (2 + 2 + 2 + 2)) 2 =
    Assn.list (sc + (2 + 2 + 2 + 2)) [0, 0] from rfl)
  iterate 8 sep_step
  sep_apply (l107cm_list_eq (a := sc + 2)
    (l' := List.ofFn (l107OpPair (c0 + 8) (c1 + 8))))
  on_goal 2 => rfl
  sep_apply (l107cm_list_eq (a := sc + (2 + 2))
    (l' := List.ofFn fun o : Fin BandKind.planar.openings => (l107ChildSetList xnV (xVh o)).length))
  on_goal 2 => rfl
  sep_apply (l107cm_list_eq (a := sc + (2 + 2 + 2)) (l' := List.ofFn
    (l107OpPair (c0 + 8 + (xvL l107Op0).length) (c1 + 8 + (xvL l107Op1).length))))
  on_goal 2 => rfl
  sep_apply (l107cm_list_eq (a := sc + (2 + 2 + 2 + 2))
    (l' := List.ofFn fun o : Fin BandKind.planar.openings => (l107ChildSetList xnE (xEh o)).length))
  on_goal 2 => rfl
  -- The copy of the host.
  sep_step
  sep_apply (show Assn.free (sc + (2 + 2 + 2 + 2 + 2)) xhL =
    Assn.list (sc + (2 + 2 + 2 + 2 + 2)) (List.replicate xhL 0) from rfl)
  have hr1 : (List.replicate xhL 0).length = xhL := List.length_replicate
  sep_step from (W, List.replicate xhL 0, hS, 0, xhL)
  rw [l107cm_copy_fresh, hslH]
  -- The free vertices and edges, and the call of W4.
  sep_step
  obtain rfl : lvf = (xVF).length := hlvf.trans rfl
  sep_step
  obtain rfl : lef = (xEF).length := hlef.trans rfl
  sep_apply (l107cm_sepFin_lists (c0 + 8) (c1 + 8) (fun o => l107ChildSetList xnV (xVh o))
    (xvL l107Op0) (xvL l107Op1) rfl rfl)
  sep_apply (l107cm_sepFin_lists (c0 + 8 + (xvL l107Op0).length) (c1 + 8 + (xvL l107Op1).length)
    (fun o => l107ChildSetList xnE (xEh o)) (xeL l107Op0) (xeL l107Op1) rfl rfl)
  sep_step from (⟨x.idx.I.S.graph, x.idx.d.host, x.idx.d.host_rend.2.2.1.1,
    BandKind.planar.openings, x.idx.d.hole, x.idx.d.hole_inj, xVh, xEh,
    x.idx.d.freeV x.idx.m x.idx.Z₂l.toFinset x.idx.side,
    x.idx.d.freeE x.idx.m x.idx.Z₂l.toFinset x.idx.side, l107ChildHostCap xhL xnV xnE,
    l107OpPair (c0 + 8) (c1 + 8),
    l107OpPair (c0 + 8 + (xvL l107Op0).length) (c1 + 8 + (xvL l107Op1).length)⟩ :
    L107HostFillInput)
  -- The lists back in the words of the two openings.
  sep_apply (l107cm_sepFin_lists (c0 + 8) (c1 + 8) (fun o => l107ChildSetList xnV (xVh o))
    (xvL l107Op0) (xvL l107Op1) rfl rfl).symm
  sep_apply (l107cm_sepFin_lists (c0 + 8 + (xvL l107Op0).length) (c1 + 8 + (xvL l107Op1).length)
    (fun o => l107ChildSetList xnE (xEh o)) (xeL l107Op0) (xeL l107Op1) rfl rfl).symm
  sep_apply (l107RegionWords_split c0 (xvL l107Op0) (xeL l107Op0) (xre l107Op0)
    (l107CoreChildCyl (x.core l107Op0) ch0)).symm
  sep_apply (show Assn.list c0 (l107RegionWords c0 (xvL l107Op0) (xeL l107Op0) (xre l107Op0)
      (l107CoreChildCyl (x.core l107Op0) ch0)) =
    Assn.list c0 (l107ChildOpenWords x l107Op0 c0 ch0) from rfl)
  sep_apply (l107RegionWords_split c1 (xvL l107Op1) (xeL l107Op1) (xre l107Op1)
    (l107CoreChildCyl (x.core l107Op1) ch1)).symm
  sep_apply (show Assn.list c1 (l107RegionWords c1 (xvL l107Op1) (xeL l107Op1) (xre l107Op1)
      (l107CoreChildCyl (x.core l107Op1) ch1)) =
    Assn.list c1 (l107ChildOpenWords x l107Op1 c1 ch1) from rfl)
  -- The memory of the step, as one block.
  sep_apply (l107cm_host_fold sc xhL (List.ofFn fun o => (x.idx.d.hole o).1)
    (List.ofFn (l107OpPair (c0 + 8) (c1 + 8)))
    (List.ofFn fun o : Fin BandKind.planar.openings => (l107ChildSetList xnV (xVh o)).length)
    (List.ofFn (l107OpPair (c0 + 8 + (xvL l107Op0).length) (c1 + 8 + (xvL l107Op1).length)))
    (List.ofFn fun o : Fin BandKind.planar.openings => (l107ChildSetList xnE (xEh o)).length)
    x.idx.d.host.encode (List.length_ofFn.trans rfl) (List.length_ofFn.trans rfl)
    (List.length_ofFn.trans rfl) (List.length_ofFn.trans rfl) (List.length_ofFn.trans rfl) rfl)
  have hBl : x.hostEnc.length = (xOut).length := rfl
  sep_apply (show Assn.list dst xOut = Assn.list dst x.hostEnc from rfl)
  subst hWd
  sep_run

end

end MinorDecomp

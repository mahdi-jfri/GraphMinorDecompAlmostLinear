module

public import MinorDecomp.Nest.L107ChildPack
public import MinorDecomp.Nest.L107ChildMainBounds
public import MinorDecomp.Nest.L107ChildMainAns
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The children step of Lemma 10.7 for the planar kind

`l107ChildMain` is the entry of the children step: it reads the numbers of vertices and edges of
the graph from the drawing, runs the step at the two openings (`l107ChildOpen`, which calls the
core), lists the free vertices and edges (`l107ChildFree`), and writes the answer
(`l107ChildPack`). Its time and memory are at most `l107ChildCostConst (p, n)` times the length of
its input plus one.

`l107ChildMain_meets` proves that it meets `planarChildrenSpec`, the spec of the children entry of
`Lemma107PlanarContract`, from the specs of the three procedures that it calls.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The constant of the children step: its time and memory are at most `10^6 (n + 1)` times the
length of its input plus one. -/
def l107ChildCostConst (pn : ℕ × ℕ) : ℕ := 1000000 * (pn.2 + 1)

/-- The children step. Its arguments are those of `planarChildrenSpec`. It returns the end of the
memory that it may use. -/
wram_def l107ChildMain (openP freeP packP : ℕ)
    (pp, n, cc, rr, m, inP, inLen, drP, drLen, asgP, asgLen, hp) {
  vS := mem[drP + 3]
  vE := mem[drP + 4]
  eE := mem[drP + 5]
  nV := vE - vS
  nE := eE - vE
  c1 := openP(0, n, m, inP, drP, asgP, nV, nE, hp + 2)
  fr := openP(1, n, m, inP, drP, asgP, nV, nE, c1)
  t := freeP(n, m, inP, drP, asgP, nV, nE, fr)
  e := packP(n, drP, nV, nE, hp + 2, c1, fr, fr + 2 + 6 * nV + 6 * nE, hp)
  return hp + 1000000 * (n + 1) * (inLen + drLen + asgLen + 1)
}

end

public section

/-- A list is a block, at an equal place. -/
theorem l107cm_list_le_block' {a b n : ℕ} {l : List ℕ} (hab : a = b) (hn : l.length = n) :
    Assn.list a l ≤ Assn.block b n :=
  hab ▸ Assn.list_le_block hn

/-- A block is a block, at an equal place and of an equal size. -/
theorem l107cm_block_le' {a b n k : ℕ} (hab : a = b) (hn : n = k) :
    Assn.block a n ≤ Assn.block b k :=
  hab ▸ hn ▸ le_rfl

/-- The memory of the children step, cut into the two words at `a`, the memory of the two
openings, of the free step and of `l107ChildPack`, and the rest. -/
theorem l107cm_main_split (a s0 s1 s2 s3 N : ℕ) (h : 2 + s0 + s1 + s2 + s3 ≤ N) :
    Assn.free a N =
      Assn.free a 2 * Assn.free (a + 2) s0 * Assn.free (a + 2 + s0) s1 *
        Assn.free (a + 2 + s0 + s1) s2 * Assn.free (a + 2 + s0 + s1 + s2) s3 *
        Assn.free (a + 2 + s0 + s1 + s2 + s3) (N - (2 + s0 + s1 + s2 + s3)) := by
  obtain ⟨r, rfl⟩ : ∃ r, N = 2 + s0 + s1 + s2 + s3 + r := ⟨N - (2 + s0 + s1 + s2 + s3), by wr_omega⟩
  rw [show 2 + s0 + s1 + s2 + s3 + r - (2 + s0 + s1 + s2 + s3) = r by wr_omega,
    Assn.free_add' a (2 + s0 + s1 + s2 + s3), Assn.free_add' a (2 + s0 + s1 + s2),
    Assn.free_add' a (2 + s0 + s1), Assn.free_add' a (2 + s0), Assn.free_add' a 2]
  simp only [Nat.add_assoc]

/-- The memory from the words of the first opening to the end of the memory of the host step is
one block. -/
theorem l107cm_main_fold (a s0 s1 nV nE t5 hs : ℕ) (W0 W1 L2 vf ef : List ℕ)
    (h0 : W0.length ≤ s0) (h1 : W1.length ≤ s1) (hL : L2.length = 2) (hvf : vf.length ≤ nV)
    (hef : ef.length ≤ nE) :
    Assn.list a W0 * Assn.block (a + W0.length) (s0 - W0.length) *
        Assn.list (a + s0) W1 * Assn.block (a + s0 + W1.length) (s1 - W1.length) *
        Assn.list (a + s0 + s1) L2 * Assn.list (a + s0 + s1 + 2) vf *
        Assn.block (a + s0 + s1 + 2 + vf.length) (nV - vf.length) *
        Assn.list (a + s0 + s1 + 2 + nV) ef *
        Assn.block (a + s0 + s1 + 2 + nV + ef.length) (nE - ef.length) *
        Assn.block (a + s0 + s1 + 2 + nV + nE) t5 *
        Assn.block (a + s0 + s1 + 2 + nV + nE + t5) hs ≤
      Assn.block a (s0 + s1 + 2 + nV + nE + t5 + hs) := by
  rw [show s0 + s1 + 2 + nV + nE + t5 + hs = W0.length + (s0 - W0.length) + W1.length +
    (s1 - W1.length) + L2.length + vf.length + (nV - vf.length) + ef.length +
    (nE - ef.length) + t5 + hs by wr_omega]
  rw [Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add,
    Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add]
  gcongr
  all_goals first
    | exact l107cm_list_le_block' (by wr_omega) rfl
    | exact l107cm_block_le' (by wr_omega) rfl

/-- The end of the block of the answer and the free memory after it are one block. -/
theorem l107cm_tail_fold (X e E : ℕ) (hX : X ≤ e) (hE : e ≤ E) :
    Assn.block X (e - X) * Assn.free e (E - e) ≤ Assn.block X (E - X) := by
  rw [show E - X = (e - X) + (E - e) by wr_omega, Assn.block_add, show X + (e - X) = e by wr_omega]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block _ _)

variable {D : ℕ → ℕ}

set_option hygiene false in
/-- The size of the memory of the step at the first opening, in the proof below. -/
local notation "xS0" => l107ChildOpenSize x l107Op0
set_option hygiene false in
/-- The size of the memory of the step at the second opening, in the proof below. -/
local notation "xS1" => l107ChildOpenSize x l107Op1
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
/-- The free vertices, in the proof below. -/
local notation "xvf" => l107ChildSetList xnV (x.idx.d.freeV x.idx.m x.idx.Z₂l.toFinset x.idx.side)
set_option hygiene false in
/-- The free edges, in the proof below. -/
local notation "xef" => l107ChildSetList xnE (x.idx.d.freeE x.idx.m x.idx.Z₂l.toFinset x.idx.side)
set_option hygiene false in
/-- The memory of `l107ChildPack`, in the proof below. -/
local notation "xS3" => l107ChildHostSize xhL + 12 + l107ChildHostCap xhL xnV xnE +
  (2 + (hp + 2 + xS0 + xS1 - (hp + 2)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- **The children step meets the children entry of `Lemma107PlanarContract`**, when its four
procedures meet their specs. -/
theorem l107ChildMain_meets {w : ℕ} {p : Program} {f openP freeP packP : ℕ}
    (hf : p.procs[f]? = some (l107ChildMain openP freeP packP))
    (hO : Meets w p openP ((l107ChildOpenSpec w D).withCost fun xo _ =>
      l107ChildOpenCost xo.1 xo.2))
    (hFr : Meets w p freeP ((l107ChildFreeSpec w D).withCost fun x _ =>
      l107ChildFreeCost x.idx.I.S.graph.n x.idx.I.S.graph.m x.idx.Z₂l.length))
    (hPk : Meets w p packP ((l107ChildPackSpec w D).withCost fun y _ => y.packCost)) :
    Meets w p f (planarChildrenSpec w D l107ChildCostConst) := by
  sep_enter idx with hPre hin hdr hasg hhp
  obtain ⟨x, rfl⟩ : ∃ x : L107ChildIn D, x.idx = idx := ⟨⟨idx, hPre⟩, rfl⟩
  have hdr' : drPtr + x.idx.d.words.length < 2 ^ w := hdr
  sep_apply (show Assn.list drPtr x.idx.drEnc = Assn.list drPtr x.idx.d.words from rfl)
  -- The facts about the words of the drawing.
  have kpl := x.dr_parts_length
  have kWl : x.idx.d.parts.length + 2 ≤ x.idx.d.words.length := by
    have := encParts_length x.idx.d.parts
    rw [show x.idx.d.words = encParts x.idx.d.parts from rfl, this]
    wr_omega
  have kg3 : ∀ h, x.idx.d.words[3]'h = partStart x.idx.d.parts 2 :=
    fun h => x.dr_get (by wr_omega) (by wr_omega) h
  have kg4 : ∀ h, x.idx.d.words[4]'h = partStart x.idx.d.parts 3 :=
    fun h => x.dr_get (by wr_omega) (by wr_omega) h
  have kg5 : ∀ h, x.idx.d.words[5]'h = partStart x.idx.d.parts 4 :=
    fun h => x.dr_get (by wr_omega) (by wr_omega) h
  have knV := x.nV_len
  have knE := x.nE_len
  -- The bounds on the time and the memory.
  have kv := x.nV_le
  have ke := x.nE_le
  have kh := x.host_le
  have kO0 := x.open_size_le l107Op0
  have kO1 := x.open_size_le l107Op1
  have kc0 := x.open_cost_le l107Op0
  have kc1 := x.open_cost_le l107Op1
  have kfc := x.free_cost_le
  have khc := x.host_cost_le
  have ktot : x.tot = x.idx.I.enc.length + x.idx.d.words.length + x.idx.asgEnc.length + 1 :=
    rfl
  have kdr : x.idx.drEnc.length = x.idx.d.words.length := rfl
  have kP : x.tot ≤ (x.idx.I.n + 1) * x.tot := Nat.le_mul_of_pos_left _ (by wr_omega)
  have kn1 : x.idx.I.n + 1 ≤ (x.idx.I.n + 1) * x.tot := Nat.le_mul_of_pos_right _ (by wr_omega)
  have kcost : x.idx.cost l107ChildCostConst = 1000000 * ((x.idx.I.n + 1) * x.tot) := by
    simp only [PlanarChildrenIdx.cost, l107ChildCostConst, L107ChildIn.tot,
      PlanarChildrenIdx.drEnc]
    ring
  have kret : 1000000 * (x.idx.I.n + 1) * (x.idx.I.enc.length + x.idx.drEnc.length +
      x.idx.asgEnc.length + 1) = 1000000 * ((x.idx.I.n + 1) * x.tot) := by
    simp only [L107ChildIn.tot, PlanarChildrenIdx.drEnc]
    ring
  have kFS : l107ChildFreeSize xnV xnE = 2 + 6 * xnV + 6 * xnE := rfl
  have kHS : l107ChildHostSize xhL = 10 + xhL + 16 * (xhL + 3) := rfl
  have kCap : l107ChildHostCap xhL xnV xnE = xhL + 3 * (xnV + xnE) + 20 := rfl
  have kfit : 2 + xS0 + xS1 + l107ChildFreeSize xnV xnE + (xS3) ≤
      x.idx.cost l107ChildCostConst := by
    wr_omega
  have kBc : x.hostEnc.length ≤ l107ChildHostCap xhL xnV xnE := by
    have h := l107ChildHostRend_encode_length_le x.idx.d.host_rend.2.2.1.1 x.idx.d.hole
      (x.idx.d.holeV x.idx.m x.idx.Z₂l.toFinset x.idx.side)
      (x.idx.d.holeE x.idx.m x.idx.Z₂l.toFinset x.idx.side)
      (x.idx.d.freeV x.idx.m x.idx.Z₂l.toFinset x.idx.side)
      (x.idx.d.freeE x.idx.m x.idx.Z₂l.toFinset x.idx.side) (G := x.idx.I.S.graph)
    have h2 : BandKind.planar.openings * (xnV + xnE) = 2 * (xnV + xnE) := rfl
    rw [kCap]
    exact le_trans h (by wr_omega)
  have k0 : (l107Op0 : Fin BandKind.planar.openings).1 = 0 := rfl
  have k1 : (l107Op1 : Fin BandKind.planar.openings).1 = 1 := rfl
  -- The memory, cut into its regions.
  sep_apply (Assn.free_add' hp (x.idx.cost l107ChildCostConst) x.idx.rem)
  sep_apply (l107cm_main_split hp xS0 xS1 (l107ChildFreeSize xnV xnE) (xS3)
    (x.idx.cost l107ChildCostConst) kfit)
  -- The numbers of vertices and edges.
  sep_step
  have kvS := hvS.trans (kg3 _)
  sep_step
  have kvE := hvE.trans (kg4 _)
  sep_step
  have keE := heE.trans (kg5 _)
  clear hvS hvE heE kg3 kg4 kg5
  iterate 2 sep_step
  -- The two openings.
  sep_step from ((x, l107Op0) : L107ChildIn D × Fin BandKind.planar.openings)
  rename' ch => ch0
  obtain rfl : c1 = hp + 2 + xS0 := by wr_omega
  sep_step from ((x, l107Op1) : L107ChildIn D × Fin BandKind.planar.openings)
  rename' ch => ch1
  obtain rfl : fr = hp + 2 + xS0 + xS1 := by wr_omega
  -- The free vertices and edges.
  sep_step from x
  -- The answer.
  have kl0 : (l107ChildOpenWords x l107Op0 (hp + 2) ch0).length = 8 +
      (l107CoreVList (x.core l107Op0)).length + (l107CoreEList (x.core l107Op0)).length +
      (l107CoreRayEnds (x.core l107Op0)).length + (l107CoreChildCyl (x.core l107Op0) ch0).length :=
    l107RegionWords_length _ _ _ _ _
  have kl1 : (l107ChildOpenWords x l107Op1 (hp + 2 + xS0) ch1).length = 8 +
      (l107CoreVList (x.core l107Op1)).length + (l107CoreEList (x.core l107Op1)).length +
      (l107CoreRayEnds (x.core l107Op1)).length + (l107CoreChildCyl (x.core l107Op1) ch1).length :=
    l107RegionWords_length _ _ _ _ _
  have kho : (List.ofFn fun o => (x.idx.d.hole o).1).length = 2 := List.length_ofFn
  have kans : (encParts (x.ansParts ch0 ch1)).length = 12 + x.hostEnc.length + 2 +
      (l107CoreVList (x.core l107Op0)).length + (l107CoreVList (x.core l107Op1)).length +
      (l107CoreEList (x.core l107Op0)).length + (l107CoreEList (x.core l107Op1)).length +
      (l107CoreChildCyl (x.core l107Op0) ch0).length +
      (l107CoreChildCyl (x.core l107Op1) ch1).length +
      (l107CoreRayEnds (x.core l107Op0)).length + (l107CoreRayEnds (x.core l107Op1)).length :=
    l107cm_encParts10_length _ _ _ _ _ _ _ _ _ _ kho
  have kpk : (⟨x, ch0, ch1⟩ : L107ChildIn2 D).packCost ≤ l107ChildHostCost xhL xnV xnE +
      21 * ((l107ChildOpenWords x l107Op0 (hp + 2) ch0).length +
        (l107ChildOpenWords x l107Op1 (hp + 2 + xS0) ch1).length) + 1200 := by
    simp only [L107ChildIn2.packCost, L107ChildIn2.packACost, L107ChildIn2.packBCost,
      L107ChildIn2.packALen, L107ChildIn2.packBLen]
    wr_omega
  sep_step from (⟨x, ch0, ch1⟩ : L107ChildIn2 D)
  sep_step
  -- The side condition: the answer.
  on_goal 2 => exact x.answer ch0 ch1
  -- The time of the four calls fits in the time of the step.
  have kbud : l107ChildOpenCost x l107Op0 + l107ChildOpenCost x l107Op1 +
      l107ChildFreeCost xnV xnE x.idx.Z₂l.length + (⟨x, ch0, ch1⟩ : L107ChildIn2 D).packCost + 101 ≤
      x.idx.cost l107ChildCostConst := by
    wr_omega
  -- The memory before the answer, and the memory after it, are blocks.
  sep_apply (l107cm_main_fold (hp + 2) xS0 xS1 xnV xnE (5 * xnV + 5 * xnE) (l107ChildHostSize xhL)
    (l107ChildOpenWords x l107Op0 (hp + 2) ch0) (l107ChildOpenWords x l107Op1 (hp + 2 + xS0) ch1)
    [(xvf).length, (xef).length] xvf xef (by wr_omega) (by wr_omega) rfl
    (l107ChildSetList_length_le _ _) (l107ChildSetList_length_le _ _))
  sep_apply (l107cm_block_le' (a := hp + 2) (b := hp + 2)
    (n := xS0 + xS1 + 2 + xnV + xnE + (5 * xnV + 5 * xnE) + l107ChildHostSize xhL)
    (k := hp + 2 + xS0 + xS1 + 2 + 6 * (vE - vS) + 6 * (eE - vE) + l107ChildHostSize xhL -
      (hp + 2)) rfl (by wr_omega))
  sep_apply (l107cm_tail_fold (hp + 2 + xS0 + xS1 + 2 + 6 * (vE - vS) + 6 * (eE - vE) +
      l107ChildHostSize xhL + (encParts (x.ansParts ch0 ch1)).length) e
    (hp + 1000000 * (x.idx.I.n + 1) * (x.idx.I.enc.length + x.idx.drEnc.length +
      x.idx.asgEnc.length + 1)) (by wr_omega) (by wr_omega))
  -- The rest of the time is not a debt.
  simp only [List.prod_cons, List.prod_nil, mul_one]
  rw [show ∀ c A B : Assn, c * (A * B) = B * A * c from fun c A B => by ac_rfl]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))

end

end MinorDecomp

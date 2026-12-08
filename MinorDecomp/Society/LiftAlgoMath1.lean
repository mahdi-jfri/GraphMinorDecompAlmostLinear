module

public import MinorDecomp.Society.LiftAlgoSpec
public import MinorDecomp.Society.Cap
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematical model of Lemma 8.7 Word-RAM algorithm — Part 1 (Phase 1 & `Disk` transport)

This file defines the pure functional model of Phase 1 of the linear-time word-RAM algorithm for
**Lemma 8.7 (Lifting through terminal partitions)** (Section 8) and proves its
exact equivalence with the capped society construction `LiftInput.G_cap` of `CapSetup.lean`:

* `LiftInputData.toLiftInput`: packages a valid `LiftInputData` into a `LiftInput`.
* `LiftInputData.extFlag`: decidable exterior-piece classifier matching the three linear scans over
  `c_H.edges`, `c_H.verts`, and `portsList` (`extFlag_eq_true_iff_isExteriorPiece`).
* `LiftInputData.G_cap_algo`, `capKind`, `capOrig`, `fromG`, `toG`: the concrete capped graph on
  `nCap = J.n + mC + G.n` vertices (keeping `J` vertices at `0 .. J.n - 1`, `C'` at
  `J.n .. J.n + mC - 1`, and exterior `P_G` private vertices at `J.n + mC + w`), together with
  edge-kind and original-edge tags.
* `psiToAlgo` / `psiFromAlgo`: explicit vertex bijection between active vertices of `I.G_cap` and
  `D.G_cap_algo` preserving `Ω`, `C`, `C'`, and adjacency (`G_cap_algo_adj_iff`).
* `S_cap_algo_isValid`, `S_cap_algo_not_hasProperCross`, `S_cap_algo_size_le`: validity,
  cross-freeness (so `DiskContract` MUST return `flag = 1`), and linear size bound `≤ 6 * (N + 1)`.
* `disk_bag_transport`: transports `Disk`'s returned 4-linked bag `B_cap` back to `I.G_cap`,
  showing `C ∪ C' ⊆ B_cap`, zero isolated dummy vertices in `B_cap`, and an exact `setTorso`
  isomorphism `B_cap_I ≃ B_cap`.
-/

namespace MinorDecomp

@[expose] public section

namespace LiftInputData

/-! ## Conversion to `LiftInput` and Phase 1 pure definitions -/

/-- Package a valid `LiftInputData` into a `LiftInput` (`CapSetup.lean`). -/
def toLiftInput (D : LiftInputData) (hD : D.IsValid) : LiftInput where
  G := D.G
  J := D.J
  base := D.base
  Ω := D.Ω
  R := D.R
  k := D.k
  s := D.s
  d := D.d
  ports := D.ports
  P_G := D.P_G
  P_J := D.P_J
  A_G := D.A_G
  A_J := D.A_J
  hSG := hD.1
  hSJ := hD.2.1
  hΩR := hD.2.2.1
  hports_s := hD.2.2.2.1
  hfolio := hD.2.2.2.2.1
  hcompact := hD.2.2.2.2.2.1
  hnonrural := hD.2.2.2.2.2.2.1
  R_J := D.R_J
  hRJ_rend := hD.2.2.2.2.2.2.2.1
  hRJ_cyl := hD.2.2.2.2.2.2.2.2.1
  hRJ_depth := hD.2.2.2.2.2.2.2.2.2.1

/-- Distinguished vortex cell `c_H` of `D.R_J` (with default empty cell if invalid). -/
def cH (D : LiftInputData) : Cell :=
  D.R_J.cells.getD D.R_J.center ⟨[], [], [], 0⟩

/-- Cyclic vortex contact list `C = c_H.ports`. -/
def C (D : LiftInputData) : List ℕ := D.cH.ports

/-- Length `m_C = |C|`. -/
def mC (D : LiftInputData) : ℕ := D.C.length

/-- Offset `J.n + m_C` where exterior `P_G` private vertices are placed in `G_cap_algo`. -/
def baseG (D : LiftInputData) : ℕ := D.J.n + D.mC

/-- Vertex count `J.n + m_C + G.n` of `G_cap_algo`. -/
def nCap (D : LiftInputData) : ℕ := D.J.n + D.mC + D.G.n

/-- Fresh cap vertex list `C' = [J.n, …, J.n + m_C - 1]`. -/
def C' (D : LiftInputData) : List ℕ :=
  (List.range D.mC).map (fun r => D.J.n + r)

/-- Decidable exterior-piece classifier computed by Phase 1's three scans over `c_H.edges`,
`c_H.verts`, and `portsList`. -/
def extFlag (D : LiftInputData) (i : ℕ) : Bool :=
  decide (i < D.k ∧
    (∀ e ∈ D.cH.edges, D.ownerEJ.getD e 0 ≠ i + 1) ∧
    (∀ v ∈ D.cH.verts, D.ownerVJ.getD v 0 ≠ i + 1) ∧
    (∀ p ∈ D.portsList.getD i [], ¬ (p ∈ D.cH.verts ∧ p ∉ D.C)))

/-- Map a vertex `u` of `G` into `G_cap_algo`: fixes `R` (`ownerVG[u] = 0`) and shifts private
vertices of `G` by `baseG = J.n + m_C`. -/
def fromG (D : LiftInputData) (u : ℕ) : ℕ :=
  if D.ownerVG.getD u 0 = 0 then u else D.baseG + u

/-- Relabel a non-remaining, non-dummy vertex of `G_cap_algo` back to `G`: fixes `< J.n` and
subtracts `baseG` on `≥ baseG`. -/
def toG (D : LiftInputData) (v : ℕ) : ℕ :=
  if v < D.J.n then v else v - D.baseG

/-- Kept `J`-edges emitted into `G_cap_algo`, tagged with `(kind, orig)`:
`kind = 0, orig = baseJtoG[eJ]` for base edges, `kind = 1, orig = eJ` for remaining `P_J` edges. -/
def capKeepJTagged (D : LiftInputData) : List ((ℕ × ℕ) × ℕ × ℕ) :=
  (List.range D.J.m).filterMap fun eJ =>
    let ow := D.ownerEJ.getD eJ 0
    if decide (eJ ∉ D.cH.edges ∧ (ow = 0 ∨ D.extFlag (ow - 1) = false)) then
      let kind := if ow = 0 then 0 else 1
      let orig := if ow = 0 then D.baseJtoG.getD eJ 0 else eJ
      some (D.J.edges.getD eJ (0, 0), kind, orig)
    else none

/-- Exterior `P_G` edges emitted into `G_cap_algo`, tagged with `(kind = 2, orig = eG)`. -/
def capExtGTagged (D : LiftInputData) : List ((ℕ × ℕ) × ℕ × ℕ) :=
  (List.range D.G.m).filterMap fun eG =>
    let ow := D.ownerEG.getD eG 0
    if decide (0 < ow ∧ D.extFlag (ow - 1) = true) then
      let e := D.G.edges.getD eG (0, 0)
      some ((D.fromG e.1, D.fromG e.2), 2, eG)
    else none

/-- Auxiliary boundary cycle and cap edges (`Ω`-boundary cycle, `C`-boundary cycle, `C'`-boundary
cycle, spoke1, spoke2). -/
def capAuxEdges (D : LiftInputData) : List (ℕ × ℕ) :=
  ((List.range D.Ω.length).map fun t => (D.Ω.getD t 0, D.Ω.getD ((t + 1) % D.Ω.length) 0)) ++
  ((List.range D.mC).map fun r => (D.C.getD r 0, D.C.getD ((r + 1) % D.mC) 0)) ++
  ((List.range D.mC).map fun r => (D.J.n + r, D.J.n + (r + 1) % D.mC)) ++
  ((List.range D.mC).map fun r => (D.J.n + r, D.C.getD r 0)) ++
  ((List.range D.mC).map fun r => (D.J.n + r, D.C.getD ((r + 1) % D.mC) 0))

/-- Full tagged edge list of `G_cap_algo`. -/
def capEdgesTagged (D : LiftInputData) : List ((ℕ × ℕ) × ℕ × ℕ) :=
  D.capKeepJTagged ++ D.capExtGTagged ++ D.capAuxEdges.map fun e => (e, 3, 0)

/-- The concrete capped graph built by Phase 1 of the Word-RAM algorithm. -/
def G_cap_algo (D : LiftInputData) : Graph where
  n := D.nCap
  edges := D.capEdgesTagged.map Prod.fst

/-- Parallel edge-kind array of `G_cap_algo` (`0` = base, `1` = rem `P_J`, `2` = ext `P_G`,
`3` = auxiliary). -/
def capKind (D : LiftInputData) : List ℕ :=
  D.capEdgesTagged.map fun x => x.2.1

/-- Parallel original-edge array of `G_cap_algo` (`G`-edge index for `kind ∈ {0, 2}`, `J`-edge
index for `kind = 1`, `0` for `kind = 3`). -/
def capOrig (D : LiftInputData) : List ℕ :=
  D.capEdgesTagged.map fun x => x.2.2

/-- The concrete capped society `(G_cap_algo, Ω)` passed to `Disk`. -/
def S_cap_algo (D : LiftInputData) : Society :=
  ⟨D.G_cap_algo, D.Ω⟩

end LiftInputData

end

/-! ## Mathematical equivalence between `G_cap_algo` and `I.G_cap` -/

public section

namespace LiftInputData

theorem cH_eq (D : LiftInputData) (hD : D.IsValid) :
    D.cH = (D.toLiftInput hD).cH := by
  unfold cH LiftInput.cH toLiftInput
  exact List.getD_eq_getElem _ _ hD.2.2.2.2.2.2.2.2.1.1

theorem C_eq (D : LiftInputData) (hD : D.IsValid) :
    D.C = (D.toLiftInput hD).C := by
  unfold C LiftInput.C; rw [D.cH_eq hD]

theorem C'_eq (D : LiftInputData) (hD : D.IsValid) :
    D.C' = (D.toLiftInput hD).C' := by
  unfold C' LiftInput.C' mC; rw [D.C_eq hD]; rfl

theorem four_le_Ω_and_C (D : LiftInputData) (hD : D.IsValid) :
    4 ≤ D.Ω.length ∧ 4 ≤ D.mC := by
  have h := (D.toLiftInput hD).four_le_Ω_and_C
  simpa [mC, D.C_eq hD, toLiftInput] using h

/-- Exact correctness of Phase 1's exterior-piece classifier `extFlag`. -/
theorem extFlag_eq_true_iff (D : LiftInputData) (hD : D.IsValid) (i : Fin D.k) :
    D.extFlag i.1 = true ↔ (D.toLiftInput hD).IsExteriorPiece i := by
  have hArr := hD.2.2.2.2.2.2.2.2.2.2
  have hcH := D.cH_eq hD
  have hC := D.C_eq hD
  unfold extFlag LiftInput.IsExteriorPiece
  simp only [decide_eq_true_eq, i.2, true_and, hcH, hC]
  constructor
  · rintro ⟨hE, hV, hP⟩
    refine ⟨fun f hf => ?_, fun v hv hvH => ?_⟩
    · have h1 := hE _ hf
      have h2 := ((hArr.2.2.2.2.2.2.2.2.2.1 (D.A_J.pieceEdge i f)).2 i).mpr ⟨f, rfl⟩
      exact h1 h2
    · have hw_lt : D.A_J.emb i v < D.J.n := D.A_J.emb_lt i v hv
      have hR : D.A_J.emb i v ∈ D.R := by
        by_contra hnotR
        have h1 := hV _ hvH
        have h2 := ((hArr.2.2.2.2.2.1 _ hw_lt).2 i).mpr ⟨hnotR, v, hv, rfl⟩
        exact h1 h2
      have hport : D.A_J.emb i v ∈ D.ports i := by
        obtain ⟨p, hp, hpeq⟩ := (D.A_J.emb_mem_R i v hv).mp hR
        rw [← hpeq, D.A_J.emb_port i p hp]
        exact hp
      have hpmem : D.A_J.emb i v ∈ D.portsList.getD i.1 [] := by
        rw [← List.mem_toFinset, (hArr.2.1 i).2]
        exact hport
      have hpC : D.A_J.emb i v ∈ (D.toLiftInput hD).C := by
        by_contra hnotC
        exact hP _ hpmem ⟨hvH, hnotC⟩
      exact ⟨hport, hpC⟩
  · rintro ⟨hE, hV⟩
    refine ⟨fun e he how => ?_, fun v hv how => ?_, fun p hp ⟨hpH, hpC⟩ => ?_⟩
    · have he_lt : e < D.J.m :=
        (hD.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 _ (D.toLiftInput hD).cH_mem e he).1
      obtain ⟨f, hf⟩ := ((hArr.2.2.2.2.2.2.2.2.2.1 ⟨e, he_lt⟩).2 i).mp how
      have heq : (D.A_J.pieceEdge i f).1 = e := congrArg Fin.val hf
      exact hE f (heq.symm ▸ he)
    · have hv_lt : v < D.J.n :=
        (hD.2.2.2.2.2.2.2.1.2.2.2.2.1 _ (D.toLiftInput hD).cH_mem).2.2.1 v hv
      obtain ⟨hnotR, x, hx, hxv⟩ := ((hArr.2.2.2.2.2.1 v hv_lt).2 i).mp how
      have hport := (hV x hx (hxv.symm ▸ hv)).1
      exact hnotR (hxv ▸ D.A_J.ports_subset i hport)
    · have hp_port : p ∈ D.ports i := by
        rw [← (hArr.2.1 i).2]; exact List.mem_toFinset.mpr hp
      have hplt := (D.P_J i).portVert_lt p hp_port
      have hemb := D.A_J.emb_port i p hp_port
      exact hpC (hemb ▸ (hV _ hplt (hemb.symm ▸ hpH)).2)

theorem extFlag_eq_false_iff (D : LiftInputData) (hD : D.IsValid) (i : Fin D.k) :
    D.extFlag i.1 = false ↔ ¬ (D.toLiftInput hD).IsExteriorPiece i := by
  rw [← D.extFlag_eq_true_iff hD i]; simp

/-- Vertex map `ψ : V(I.G_cap) → V(D.G_cap_algo)` fixing `< J.n + m_C` and sending each assembled
private vertex `assembleEmb ... j x` of exterior `P_G` piece `j` to `baseG + A_G.emb (extList[j]) x`. -/
noncomputable def psiToAlgo (D : LiftInputData) (hD : D.IsValid) (v : ℕ) : ℕ := by
  classical
  let I := D.toLiftInput hD
  exact if h : ∃ j : Fin I.kExt, ∃ x < (I.PGext j).graph.n,
      assembleEmb I.C_cap_graph I.portsExt I.PGext j x = v ∧
      ¬ ∃ p ∈ I.portsExt j, (I.PGext j).portVert p = x then
    D.baseG + D.A_G.emb (I.extList[h.choose]) h.choose_spec.choose
  else v

/-- Inverse vertex map `ψ⁻¹ : V(D.G_cap_algo) → V(I.G_cap)` fixing `< J.n + m_C` and sending each
shifted private vertex `baseG + w` of an exterior `P_G` piece back to `assembleEmb ... j x`. -/
noncomputable def psiFromAlgo (D : LiftInputData) (hD : D.IsValid) (v : ℕ) : ℕ := by
  classical
  let I := D.toLiftInput hD
  exact if h : D.baseG ≤ v ∧ v < D.nCap ∧
      ∃ j : Fin I.kExt, ∃ x < (I.PGext j).graph.n,
        D.A_G.emb (I.extList[j]) x = v - D.baseG ∧ v - D.baseG ∉ D.R then
    let j := h.2.2.choose
    let x := h.2.2.choose_spec.choose
    assembleEmb I.C_cap_graph I.portsExt I.PGext j x
  else v

private theorem assembleEmb_ge_baseG (D : LiftInputData) (hD : D.IsValid)
    (j : Fin (D.toLiftInput hD).kExt) {x : ℕ}
    (hnp : ¬ ∃ p ∈ (D.toLiftInput hD).portsExt j, ((D.toLiftInput hD).PGext j).portVert p = x) :
    D.baseG ≤ assembleEmb (D.toLiftInput hD).C_cap_graph (D.toLiftInput hD).portsExt
      (D.toLiftInput hD).PGext j x := by
  rw [assembleEmb_priv j hnp]
  have h1 : (D.toLiftInput hD).C_cap_graph.n ≤
      assembleOffset (D.toLiftInput hD).C_cap_graph (D.toLiftInput hD).portsExt
        (D.toLiftInput hD).PGext j := Nat.le_add_right _ _
  have h2 : (D.toLiftInput hD).C_cap_graph.n = D.baseG := by
    change D.J.n + (D.toLiftInput hD).C.length = D.J.n + D.C.length
    rw [D.C_eq hD]
  wr_omega

theorem psiToAlgo_of_lt_baseG (D : LiftInputData) (hD : D.IsValid) {v : ℕ} (hv : v < D.baseG) :
    D.psiToAlgo hD v = v := by
  classical
  unfold psiToAlgo
  have hno : ¬ ∃ j : Fin (D.toLiftInput hD).kExt, ∃ x < ((D.toLiftInput hD).PGext j).graph.n,
      assembleEmb (D.toLiftInput hD).C_cap_graph (D.toLiftInput hD).portsExt
        (D.toLiftInput hD).PGext j x = v ∧
      ¬ ∃ p ∈ (D.toLiftInput hD).portsExt j, ((D.toLiftInput hD).PGext j).portVert p = x := by
    rintro ⟨j, x, _, hxv, hnp⟩
    have hge := D.assembleEmb_ge_baseG hD j hnp
    wr_omega
  simp only [hno, ↓reduceDIte]

theorem psiFromAlgo_of_lt_baseG (D : LiftInputData) (hD : D.IsValid) {v : ℕ} (hv : v < D.baseG) :
    D.psiFromAlgo hD v = v := by
  classical
  unfold psiFromAlgo
  dsimp only
  rw [dite_eq_right (fun h => by wr_omega)]

theorem psiToAlgo_assembleEmb (D : LiftInputData) (hD : D.IsValid)
    (j : Fin (D.toLiftInput hD).kExt) {x : ℕ} (hx : x < ((D.toLiftInput hD).PGext j).graph.n) :
    D.psiToAlgo hD
      (assembleEmb (D.toLiftInput hD).C_cap_graph (D.toLiftInput hD).portsExt
        (D.toLiftInput hD).PGext j x) =
      D.fromG (D.A_G.emb ((D.toLiftInput hD).extList[j]) x) := by
  classical
  let I := D.toLiftInput hD
  have hArr := hD.2.2.2.2.2.2.2.2.2.2
  let hA := assemble_assembly I.C_cap_graph_isValid I.portsExt I.PGext I.portsExt_subset_cap
  by_cases hp : ∃ p ∈ I.portsExt j, (I.PGext j).portVert p = x
  · obtain ⟨p, hp_mem, rfl⟩ := hp
    rw [assembleEmb_port j hp_mem]
    have hpR : p ∈ D.R := D.A_G.ports_subset _ hp_mem
    have hp_lt_J : p < D.J.n := D.A_J.R_lt p hpR
    have hp_lt_G : p < D.G.n := D.A_G.R_lt p hpR
    have hp_lt : p < D.baseG := by unfold baseG; wr_omega
    rw [D.psiToAlgo_of_lt_baseG hD hp_lt]
    change p = D.fromG (D.A_G.emb (I.extList[j]) ((D.P_G (I.extList[j])).portVert p))
    rw [D.A_G.emb_port _ p hp_mem]
    unfold fromG
    have h0 : D.ownerVG.getD p 0 = 0 := (hArr.2.2.2.1 p hp_lt_G).1.mpr hpR
    rw [ite_eq_left h0]
  · have hnotR : D.A_G.emb (I.extList[j]) x ∉ D.R := fun hR =>
      hp ((D.A_G.emb_mem_R (I.extList[j]) x hx).mp hR)
    have hemb_lt : D.A_G.emb (I.extList[j]) x < D.G.n := D.A_G.emb_lt _ x hx
    have how_ne0 : D.ownerVG.getD (D.A_G.emb (I.extList[j]) x) 0 ≠ 0 :=
      fun h0 => hnotR ((hArr.2.2.2.1 _ hemb_lt).1.mp h0)
    have hfrom : D.fromG (D.A_G.emb (I.extList[j]) x) = D.baseG + D.A_G.emb (I.extList[j]) x := by
      unfold fromG; rw [ite_eq_right how_ne0]
    rw [hfrom]
    unfold psiToAlgo
    have hex : ∃ j' : Fin I.kExt, ∃ x' < (I.PGext j').graph.n,
        assembleEmb I.C_cap_graph I.portsExt I.PGext j' x' =
          assembleEmb I.C_cap_graph I.portsExt I.PGext j x ∧
        ¬ ∃ p ∈ I.portsExt j', (I.PGext j').portVert p = x' := ⟨j, x, hx, rfl, hp⟩
    dsimp only
    rw [dite_eq_left hex]
    let j' := hex.choose
    let x' := hex.choose_spec.choose
    have hx' : x' < (I.PGext j').graph.n := hex.choose_spec.choose_spec.1
    have heq : assembleEmb I.C_cap_graph I.portsExt I.PGext j' x' =
        assembleEmb I.C_cap_graph I.portsExt I.PGext j x := hex.choose_spec.choose_spec.2.1
    have hj_eq : j' = j := by
      by_contra hne
      have hmem := hA.private_disjoint j' j hne x' hx' x hx heq
      have hge : D.baseG ≤ assembleEmb I.C_cap_graph I.portsExt I.PGext j x :=
        D.assembleEmb_ge_baseG hD j hp
      change assembleEmb I.C_cap_graph I.portsExt I.PGext j' x' ∈ Finset.range I.C_cap_graph.n at hmem
      rw [heq, Finset.mem_range] at hmem
      have hCn : I.C_cap_graph.n = D.baseG := by
        change D.J.n + I.C.length = D.J.n + D.C.length; rw [D.C_eq hD]
      wr_omega
    have hfn : ∀ (a b : Fin I.kExt) (_ : a = b) (u : ℕ) (hu : u < (I.PGext a).graph.n)
        (hv : x < (I.PGext b).graph.n),
        assembleEmb I.C_cap_graph I.portsExt I.PGext a u =
          assembleEmb I.C_cap_graph I.portsExt I.PGext b x →
        D.A_G.emb (I.extList[a]) u = D.A_G.emb (I.extList[b]) x := by
      rintro a _ rfl u hu hv heq'
      rw [hA.emb_inj a hu hv heq']
    exact congrArg (D.baseG + ·) (hfn j' j hj_eq x' hx' hx heq)

theorem psiFromAlgo_fromG_ext (D : LiftInputData) (hD : D.IsValid)
    (j : Fin (D.toLiftInput hD).kExt) {x : ℕ} (hx : x < ((D.toLiftInput hD).PGext j).graph.n) :
    D.psiFromAlgo hD (D.fromG (D.A_G.emb ((D.toLiftInput hD).extList[j]) x)) =
      assembleEmb (D.toLiftInput hD).C_cap_graph (D.toLiftInput hD).portsExt
        (D.toLiftInput hD).PGext j x := by
  classical
  let I := D.toLiftInput hD
  have hArr := hD.2.2.2.2.2.2.2.2.2.2
  have hemb_lt : D.A_G.emb (I.extList[j]) x < D.G.n := D.A_G.emb_lt _ x hx
  by_cases hR : D.A_G.emb (I.extList[j]) x ∈ D.R
  · obtain ⟨p, hp, hpeq⟩ := (D.A_G.emb_mem_R _ x hx).mp hR
    have h0 : D.ownerVG.getD (D.A_G.emb (I.extList[j]) x) 0 = 0 :=
      (hArr.2.2.2.1 _ hemb_lt).1.mpr hR
    have hfrom : D.fromG (D.A_G.emb (I.extList[j]) x) = p := by
      unfold fromG; rw [ite_eq_left h0, ← hpeq, D.A_G.emb_port _ p hp]
    have hp' : p ∈ I.portsExt j := hp
    have hpeq' : (I.PGext j).portVert p = x := hpeq
    rw [hfrom, ← hpeq', assembleEmb_port j hp']
    exact D.psiFromAlgo_of_lt_baseG hD (by
      have := D.A_J.R_lt p (D.A_G.ports_subset _ hp); unfold baseG; wr_omega)
  · have how_ne0 : D.ownerVG.getD (D.A_G.emb (I.extList[j]) x) 0 ≠ 0 :=
      fun h0 => hR ((hArr.2.2.2.1 _ hemb_lt).1.mp h0)
    have hfrom : D.fromG (D.A_G.emb (I.extList[j]) x) = D.baseG + D.A_G.emb (I.extList[j]) x := by
      unfold fromG; rw [ite_eq_right how_ne0]
    rw [hfrom]
    unfold psiFromAlgo
    have hsub : D.baseG + D.A_G.emb (I.extList[j]) x - D.baseG = D.A_G.emb (I.extList[j]) x :=
      Nat.add_sub_cancel_left _ _
    have hex : D.baseG ≤ D.baseG + D.A_G.emb (I.extList[j]) x ∧
        D.baseG + D.A_G.emb (I.extList[j]) x < D.nCap ∧
        ∃ j' : Fin I.kExt, ∃ x' < (I.PGext j').graph.n,
          D.A_G.emb (I.extList[j']) x' = D.baseG + D.A_G.emb (I.extList[j]) x - D.baseG ∧
          D.baseG + D.A_G.emb (I.extList[j]) x - D.baseG ∉ D.R :=
      ⟨Nat.le_add_right _ _, by unfold baseG nCap; wr_omega, j, x, hx, by rw [hsub], by rw [hsub]; exact hR⟩
    dsimp only
    rw [dite_eq_left hex]
    let j' := hex.2.2.choose
    let x' := hex.2.2.choose_spec.choose
    have hx' : x' < (I.PGext j').graph.n := hex.2.2.choose_spec.choose_spec.1
    have heq : D.A_G.emb (I.extList[j']) x' = D.A_G.emb (I.extList[j]) x :=
      hex.2.2.choose_spec.choose_spec.2.1.trans hsub
    have hj_eq : j' = j := by
      by_contra hne
      have hne_i : I.extList[j'] ≠ I.extList[j] := fun h => hne (I.extList_inj h)
      have hmemR := D.A_G.private_disjoint _ _ hne_i x' hx' x hx heq
      exact hR (heq ▸ hmemR)
    have hfn : ∀ (a b : Fin I.kExt) (_ : a = b) (u : ℕ) (hu : u < (I.PGext a).graph.n)
        (hv : x < (I.PGext b).graph.n),
        D.A_G.emb (I.extList[a]) u = D.A_G.emb (I.extList[b]) x →
        assembleEmb I.C_cap_graph I.portsExt I.PGext a u =
          assembleEmb I.C_cap_graph I.portsExt I.PGext b x := by
      rintro a _ rfl u hu hv heq'
      rw [D.A_G.emb_inj _ hu hv heq']
    exact hfn j' j hj_eq x' hx' hx heq

theorem psiFromAlgo_psiToAlgo (D : LiftInputData) (hD : D.IsValid) {v : ℕ}
    (hv : v < (D.toLiftInput hD).G_cap.n) :
    D.psiFromAlgo hD (D.psiToAlgo hD v) = v := by
  let I := D.toLiftInput hD
  let hA := assemble_assembly I.C_cap_graph_isValid I.portsExt I.PGext I.portsExt_subset_cap
  rcases hA.vert_cover v hv with hctx | ⟨j, x, hx, rfl⟩
  · change v ∈ Finset.range I.C_cap_graph.n at hctx
    rw [Finset.mem_range] at hctx
    have hlt : v < D.baseG := by
      have hCn : I.C_cap_graph.n = D.baseG := by
        change D.J.n + I.C.length = D.J.n + D.C.length; rw [D.C_eq hD]
      wr_omega
    rw [D.psiToAlgo_of_lt_baseG hD hlt, D.psiFromAlgo_of_lt_baseG hD hlt]
  · change D.psiFromAlgo hD (D.psiToAlgo hD (assembleEmb I.C_cap_graph I.portsExt I.PGext j x)) =
      assembleEmb I.C_cap_graph I.portsExt I.PGext j x
    rw [D.psiToAlgo_assembleEmb hD j hx, D.psiFromAlgo_fromG_ext hD j hx]

theorem psiToAlgo_lt_nCap (D : LiftInputData) (hD : D.IsValid) {v : ℕ}
    (hv : v < (D.toLiftInput hD).G_cap.n) :
    D.psiToAlgo hD v < D.nCap := by
  let I := D.toLiftInput hD
  let hA := assemble_assembly I.C_cap_graph_isValid I.portsExt I.PGext I.portsExt_subset_cap
  rcases hA.vert_cover v hv with hctx | ⟨j, x, hx, rfl⟩
  · change v ∈ Finset.range I.C_cap_graph.n at hctx
    rw [Finset.mem_range] at hctx
    have hlt : v < D.baseG := by
      have hCn : I.C_cap_graph.n = D.baseG := by
        change D.J.n + I.C.length = D.J.n + D.C.length; rw [D.C_eq hD]
      wr_omega
    rw [D.psiToAlgo_of_lt_baseG hD hlt]; unfold baseG nCap at *; wr_omega
  · change D.psiToAlgo hD (assembleEmb I.C_cap_graph I.portsExt I.PGext j x) < D.nCap
    rw [D.psiToAlgo_assembleEmb hD j hx]
    unfold fromG
    split_ifs with h0
    · have hR := (hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (D.A_G.emb_lt _ x hx)).1.mp h0
      have h1 : D.A_G.emb ((D.toLiftInput hD).extList[j]) x < D.J.n := D.A_J.R_lt _ hR
      unfold nCap; wr_omega
    · have h1 : D.A_G.emb ((D.toLiftInput hD).extList[j]) x < D.G.n := D.A_G.emb_lt _ x hx
      unfold baseG nCap; wr_omega

/-- Active vertices of `D.G_cap_algo`: either `< baseG` or `baseG + w` for a private vertex `w`
of an exterior `P_G` piece. -/
@[expose] def IsActiveAlgoVert (D : LiftInputData) (hD : D.IsValid) (v : ℕ) : Prop :=
  v < D.baseG ∨
  (D.baseG ≤ v ∧ v < D.nCap ∧
    ∃ j : Fin (D.toLiftInput hD).kExt, ∃ x < ((D.toLiftInput hD).PGext j).graph.n,
      D.A_G.emb ((D.toLiftInput hD).extList[j]) x = v - D.baseG ∧ v - D.baseG ∉ D.R)

theorem psiToAlgo_psiFromAlgo (D : LiftInputData) (hD : D.IsValid) {v : ℕ}
    (hv : D.IsActiveAlgoVert hD v) :
    D.psiToAlgo hD (D.psiFromAlgo hD v) = v := by
  rcases hv with hlt | ⟨hge, hlt, j, x, hx, hxv, hnotR⟩
  · rw [D.psiFromAlgo_of_lt_baseG hD hlt, D.psiToAlgo_of_lt_baseG hD hlt]
  · have how_ne0 : D.ownerVG.getD (D.A_G.emb ((D.toLiftInput hD).extList[j]) x) 0 ≠ 0 := fun h0 =>
      hnotR (hxv ▸ (hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (D.A_G.emb_lt _ x hx)).1.mp h0)
    have hveq : v = D.fromG (D.A_G.emb ((D.toLiftInput hD).extList[j]) x) := by
      unfold fromG; rw [ite_eq_right how_ne0, hxv]; wr_omega
    rw [hveq, D.psiFromAlgo_fromG_ext hD j hx, D.psiToAlgo_assembleEmb hD j hx]

theorem psiFromAlgo_lt_G_cap (D : LiftInputData) (hD : D.IsValid) {v : ℕ}
    (hv : D.IsActiveAlgoVert hD v) :
    D.psiFromAlgo hD v < (D.toLiftInput hD).G_cap.n := by
  let I := D.toLiftInput hD
  let hA := assemble_assembly I.C_cap_graph_isValid I.portsExt I.PGext I.portsExt_subset_cap
  rcases hv with hlt | ⟨hge, _, j, x, hx, hxv, hnotR⟩
  · rw [D.psiFromAlgo_of_lt_baseG hD hlt]
    have hCn : I.C_cap_graph.n = D.baseG := by
      change D.J.n + I.C.length = D.J.n + D.C.length; rw [D.C_eq hD]
    exact hA.ctx_lt v (Finset.mem_range.mpr (by wr_omega))
  · have how_ne0 : D.ownerVG.getD (D.A_G.emb (I.extList[j]) x) 0 ≠ 0 := fun h0 =>
      hnotR (hxv ▸ (hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (D.A_G.emb_lt _ x hx)).1.mp h0)
    have hveq : v = D.fromG (D.A_G.emb (I.extList[j]) x) := by
      unfold fromG; rw [ite_eq_right how_ne0, hxv]; wr_omega
    rw [hveq, D.psiFromAlgo_fromG_ext hD j hx]
    exact hA.emb_lt j x hx

/-- Exact edge-set correspondence between `I.G_cap` and `D.G_cap_algo` under `psiToAlgo`. -/
theorem mem_G_cap_algo_edges_iff (D : LiftInputData) (hD : D.IsValid) (e : ℕ × ℕ) :
    e ∈ D.G_cap_algo.edges ↔
      ∃ e' ∈ (D.toLiftInput hD).G_cap.edges,
        e = (D.psiToAlgo hD e'.1, D.psiToAlgo hD e'.2) := by
  let I := D.toLiftInput hD
  have hArr := hD.2.2.2.2.2.2.2.2.2.2
  have hΩ4 := (D.four_le_Ω_and_C hD).1
  have hC4 := (D.four_le_Ω_and_C hD).2
  have hcH : D.cH = I.cH := D.cH_eq hD
  have hC : D.C = I.C := D.C_eq hD
  have hctx_lt : ∀ p ∈ I.C_cap_graph.edges, p.1 < D.baseG ∧ p.2 < D.baseG := by
    intro p hp
    have hv := I.C_cap_graph_isValid p hp
    have hCn : I.C_cap_graph.n = D.baseG := by
      change D.J.n + I.C.length = D.J.n + D.C.length; rw [hC]
    wr_omega
  have hkeepJ_iff : ∀ eJ : Fin I.J.m,
      (eJ.1 ∉ D.cH.edges ∧
        (D.ownerEJ.getD eJ.1 0 = 0 ∨ D.extFlag (D.ownerEJ.getD eJ.1 0 - 1) = false)) ↔
      I.keepCapEdge eJ = true := by
    intro eJ
    rw [I.keepCapEdge_eq_true_iff, ← hcH]
    constructor
    · rintro ⟨hnotH, how⟩
      refine ⟨hnotH, fun j f hf => ?_⟩
      have h1 : D.ownerEJ.getD eJ.1 0 = (I.extList[j]).1 + 1 :=
        ((hArr.2.2.2.2.2.2.2.2.2.1 eJ).2 (I.extList[j])).mpr ⟨f, hf⟩
      rcases how with h0 | hf_ext
      · wr_omega
      · have hext := (I.mem_extList_iff _).mp (List.getElem_mem j.2)
        have htrue := (D.extFlag_eq_true_iff hD (I.extList[j])).mpr hext
        rw [h1, Nat.add_sub_cancel] at hf_ext
        rw [htrue] at hf_ext; cases hf_ext
    · rintro ⟨hnotH, hnoExt⟩
      refine ⟨hnotH, ?_⟩
      rcases D.A_J.edge_cover eJ with ⟨b, hb⟩ | ⟨i, f, hf⟩
      · exact Or.inl (((hArr.2.2.2.2.2.2.2.2.2.1 eJ).1).mpr ⟨b, hb⟩)
      · right
        have h1 : D.ownerEJ.getD eJ.1 0 = i.1 + 1 :=
          ((hArr.2.2.2.2.2.2.2.2.2.1 eJ).2 i).mpr ⟨f, hf⟩
        rw [h1, Nat.add_sub_cancel, D.extFlag_eq_false_iff hD i]
        intro hext
        obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp ((I.mem_extList_iff i).mpr hext)
        let j' : Fin I.kExt := ⟨j, hj⟩
        have hji' : I.extList[j'] = i := hji
        have hex : ∃ f' : Fin (I.PJext j').graph.m, I.A_J.pieceEdge (I.extList[j']) f' = eJ := by
          change ∃ f' : Fin (D.P_J (I.extList[j'])).graph.m, D.A_J.pieceEdge (I.extList[j']) f' = eJ
          cases hji'
          exact ⟨f, hf⟩
        obtain ⟨f', hf'⟩ := hex
        exact hnoExt j' f' hf'
  have haux_eq : D.capAuxEdges =
      I.ΩRimEdges ++ I.CRimEdges ++ I.C'RimEdges ++ I.spoke1Edges ++ I.spoke2Edges := by
    unfold capAuxEdges LiftInput.ΩRimEdges LiftInput.CRimEdges LiftInput.C'RimEdges
      LiftInput.spoke1Edges LiftInput.spoke2Edges
    congr 1; congr 1; congr 1; congr 1
    · refine List.ext_getElem (by simp; rfl) fun t ht _ => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
      have ht' : t < D.Ω.length := by simpa using ht
      have hmod : (t + 1) % D.Ω.length < D.Ω.length := Nat.mod_lt _ (by wr_omega)
      rw [List.getD_eq_getElem _ _ ht', List.getD_eq_getElem _ _ hmod]; rfl
    · refine List.ext_getElem (by simp [mC, hC]) fun r hr _ => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
      have hr' : r < D.mC := by simpa using hr
      have hmod : (r + 1) % D.mC < D.mC := Nat.mod_lt _ (by wr_omega)
      rw [List.getD_eq_getElem _ _ hr', List.getD_eq_getElem _ _ hmod]
      simp [mC, hC]
    · refine List.ext_getElem (by simp [mC, hC]) fun r hr _ => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, mC, hC]; rfl
    · refine List.ext_getElem (by simp [mC, hC]) fun r hr _ => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
      have hr' : r < D.mC := by simpa using hr
      rw [List.getD_eq_getElem _ _ hr']
      exact Prod.ext rfl (by simp [hC])
    · refine List.ext_getElem (by simp [mC, hC]) fun r hr _ => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
      have hr' : r < D.mC := by simpa using hr
      have hmod : (r + 1) % D.mC < D.mC := Nat.mod_lt _ (by wr_omega)
      rw [List.getD_eq_getElem _ _ hmod]
      exact Prod.ext rfl (by simp [mC, hC])
  have hkeep_eq : D.capKeepJTagged.map Prod.fst = I.capKeepEdges := by
    unfold capKeepJTagged LiftInput.capKeepEdges
    have h1 : ∀ (l : List ℕ),
        (l.filterMap fun eJ =>
          let ow := D.ownerEJ.getD eJ 0
          if decide (eJ ∉ D.cH.edges ∧ (ow = 0 ∨ D.extFlag (ow - 1) = false)) then
            some (D.J.edges.getD eJ (0, 0), if ow = 0 then 0 else 1,
              if ow = 0 then D.baseJtoG.getD eJ 0 else eJ)
          else none).map Prod.fst =
        (l.filter fun eJ =>
          let ow := D.ownerEJ.getD eJ 0
          decide (eJ ∉ D.cH.edges ∧ (ow = 0 ∨ D.extFlag (ow - 1) = false))).map
          (fun eJ => D.J.edges.getD eJ (0, 0)) := by
      intro l; induction l with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        cases hb : decide (a ∉ D.cH.edges ∧ (D.ownerEJ.getD a 0 = 0 ∨ D.extFlag (D.ownerEJ.getD a 0 - 1) = false))
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
        · simp only [↓reduceIte, List.map_cons]; exact congrArg _ ih
    rw [h1]
    have hfin : List.range D.J.m = (List.finRange D.J.m).map Fin.val := by
      refine List.ext_getElem (by simp) fun i hi _ => by simp
    rw [hfin, List.filter_map, List.map_map]
    have hf_eq : (List.finRange D.J.m).filter
        ((fun eJ =>
          let ow := D.ownerEJ.getD eJ 0
          decide (eJ ∉ D.cH.edges ∧ (ow = 0 ∨ D.extFlag (ow - 1) = false))) ∘ Fin.val) =
        (List.finRange D.J.m).filter I.keepCapEdge := by
      refine List.filter_congr fun eJ _ => ?_
      simp only [Function.comp_apply]
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact hkeepJ_iff eJ
    rw [hf_eq]
    refine List.map_congr_left fun eJ _ => ?_
    simp only [Function.comp_apply]
    exact List.getD_eq_getElem _ _ eJ.2
  -- Now prove the `↔`!
  constructor
  · intro he
    simp only [G_cap_algo, capEdgesTagged, List.map_append, List.map_map, List.mem_append] at he
    rcases he with (heJ | heExt) | heAux
    · rw [hkeep_eq] at heJ
      have hmem_ctx : e ∈ I.C_cap_graph.edges := by
        simp only [LiftInput.C_cap_graph, List.mem_append]; left; left; left; left; left; exact heJ
      have hlt := hctx_lt e hmem_ctx
      refine ⟨e, List.mem_append_left _ hmem_ctx, ?_⟩
      rw [D.psiToAlgo_of_lt_baseG hD hlt.1, D.psiToAlgo_of_lt_baseG hD hlt.2]
    · simp only [capExtGTagged, List.mem_map, List.mem_filterMap, List.mem_range] at heExt
      obtain ⟨⟨e_out, _, _⟩, ⟨eG, heG_lt, hsome⟩, rfl⟩ := heExt
      split_ifs at hsome with hcond
      · simp only [Option.some.injEq, Prod.mk.injEq] at hsome
        obtain ⟨rfl, _, _⟩ := hsome
        rw [decide_eq_true_eq] at hcond
        obtain ⟨how_pos, hext_true⟩ := hcond
        rcases D.A_G.edge_cover ⟨eG, heG_lt⟩ with ⟨b, hb⟩ | ⟨i, f, hf⟩
        · have h0 := ((hArr.2.2.2.2.2.2.2.1 ⟨eG, heG_lt⟩).1).mpr ⟨b, hb⟩
          dsimp only at h0; wr_omega
        · have how_eq : D.ownerEG.getD eG 0 = i.1 + 1 :=
            ((hArr.2.2.2.2.2.2.2.1 ⟨eG, heG_lt⟩).2 i).mpr ⟨f, hf⟩
          rw [how_eq, Nat.add_sub_cancel, D.extFlag_eq_true_iff hD i] at hext_true
          obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp ((I.mem_extList_iff i).mpr hext_true)
          let j' : Fin I.kExt := ⟨j, hj⟩
          have hji' : I.extList[j'] = i := hji
          have hex_f' : ∃ f' : Fin (I.PGext j').graph.m,
              D.G.edges.getD eG (0, 0) =
                (D.A_G.emb (I.extList[j']) ((I.PGext j').graph.edge f').1,
                 D.A_G.emb (I.extList[j']) ((I.PGext j').graph.edge f').2) := by
            have h1 : D.G.edges.getD eG (0, 0) =
                (D.A_G.emb i ((D.P_G i).graph.edge f).1, D.A_G.emb i ((D.P_G i).graph.edge f).2) := by
              rw [List.getD_eq_getElem _ _ heG_lt]
              change D.G.edge ⟨eG, heG_lt⟩ = _
              rw [← hf]; exact D.A_G.pieceEdge_eq i f
            rw [h1]
            change ∃ f' : Fin (D.P_G (I.extList[j'])).graph.m, _
            cases hji'
            exact ⟨f, rfl⟩
          obtain ⟨hf', hfeq⟩ := hex_f'
          let e' := (assembleEmb I.C_cap_graph I.portsExt I.PGext j' ((I.PGext j').graph.edge hf').1,
                     assembleEmb I.C_cap_graph I.portsExt I.PGext j' ((I.PGext j').graph.edge hf').2)
          have hvalid_f : ((I.PGext j').graph.edge hf').1 < (I.PGext j').graph.n ∧
              ((I.PGext j').graph.edge hf').2 < (I.PGext j').graph.n :=
            (I.PGext j').valid _ (List.getElem_mem hf'.2)
          refine ⟨e', ?_, ?_⟩
          · apply List.mem_append_right
            simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
            exact ⟨j', (I.PGext j').graph.edge hf', List.getElem_mem hf'.2, rfl⟩
          · dsimp only [e']
            rw [D.psiToAlgo_assembleEmb hD j' hvalid_f.1,
                D.psiToAlgo_assembleEmb hD j' hvalid_f.2, hfeq]
    · have heAux' : e ∈ D.capAuxEdges := by
        simpa [Function.comp_def] using heAux
      rw [haux_eq] at heAux'
      have hmem_ctx : e ∈ I.C_cap_graph.edges := by
        simp only [LiftInput.C_cap_graph, List.mem_append] at heAux' ⊢
        rcases heAux' with (((h1 | h2) | h3) | h4) | h5
        · left; left; left; left; right; exact h1
        · left; left; left; right; exact h2
        · left; left; right; exact h3
        · left; right; exact h4
        · right; exact h5
      have hlt := hctx_lt e hmem_ctx
      refine ⟨e, List.mem_append_left _ hmem_ctx, ?_⟩
      rw [D.psiToAlgo_of_lt_baseG hD hlt.1, D.psiToAlgo_of_lt_baseG hD hlt.2]
  · rintro ⟨e', he', rfl⟩
    simp only [LiftInput.G_cap, assemble, List.mem_append] at he'
    simp only [G_cap_algo, capEdgesTagged, List.map_append, List.map_map, List.mem_append]
    rcases he' with hctx | hpiece
    · have hlt := hctx_lt e' hctx
      rw [D.psiToAlgo_of_lt_baseG hD hlt.1, D.psiToAlgo_of_lt_baseG hD hlt.2]
      simp only [LiftInput.C_cap_graph, List.mem_append] at hctx
      rcases hctx with ((((hkeep | h1) | h2) | h3) | h4) | h5
      · left; left; rwa [hkeep_eq]
      · right; simp only [Function.comp_def, List.map_id']; rw [haux_eq]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h1)))
      · right; simp only [Function.comp_def, List.map_id']; rw [haux_eq]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h2)))
      · right; simp only [Function.comp_def, List.map_id']; rw [haux_eq]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h3))
      · right; simp only [Function.comp_def, List.map_id']; rw [haux_eq]
        exact List.mem_append_left _ (List.mem_append_right _ h4)
      · right; simp only [Function.comp_def, List.map_id']; rw [haux_eq]
        exact List.mem_append_right _ h5
    · left; right
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hpiece
      obtain ⟨j, ep, hep, rfl⟩ := hpiece
      have hvalid_ep := (I.PGext j).valid ep hep
      rw [D.psiToAlgo_assembleEmb hD j hvalid_ep.1, D.psiToAlgo_assembleEmb hD j hvalid_ep.2]
      obtain ⟨fidx, hfidx, hfget⟩ := List.mem_iff_getElem.mp hep
      let f : Fin (I.PGext j).graph.m := ⟨fidx, hfidx⟩
      let eG : Fin D.G.m := D.A_G.pieceEdge (I.extList[j]) f
      have how_eq : D.ownerEG.getD eG.1 0 = (I.extList[j]).1 + 1 :=
        ((hArr.2.2.2.2.2.2.2.1 eG).2 (I.extList[j])).mpr ⟨f, rfl⟩
      have hext_true : D.extFlag (I.extList[j]).1 = true :=
        (D.extFlag_eq_true_iff hD (I.extList[j])).mpr ((I.mem_extList_iff _).mp (List.getElem_mem j.2))
      have heG_eq : D.G.edges.getD eG.1 (0, 0) =
          (D.A_G.emb (I.extList[j]) ep.1, D.A_G.emb (I.extList[j]) ep.2) := by
        rw [List.getD_eq_getElem _ _ eG.2]
        change D.G.edge eG = _
        rw [D.A_G.pieceEdge_eq (I.extList[j]) f]
        change (D.A_G.emb (I.extList[j]) ((I.PGext j).graph.edges[fidx]'hfidx).1,
                D.A_G.emb (I.extList[j]) ((I.PGext j).graph.edges[fidx]'hfidx).2) = _
        rw [hfget]
      simp only [capExtGTagged, List.mem_map, List.mem_filterMap, List.mem_range]
      refine ⟨((D.fromG (D.A_G.emb (I.extList[j]) ep.1), D.fromG (D.A_G.emb (I.extList[j]) ep.2)),
          2, eG.1), ⟨eG.1, eG.2, ?_⟩, rfl⟩
      have hcond : 0 < D.ownerEG.getD eG.1 0 ∧ D.extFlag (D.ownerEG.getD eG.1 0 - 1) = true := by
        rw [how_eq, Nat.add_sub_cancel]; exact ⟨Nat.succ_pos _, hext_true⟩
      simp only [decide_eq_true hcond, ↓reduceIte, heG_eq]

/-- Every endpoint of an edge in `D.G_cap_algo` is an active vertex `< D.nCap`. -/
theorem edge_active_of_mem_G_cap_algo (D : LiftInputData) (hD : D.IsValid) {e : ℕ × ℕ}
    (he : e ∈ D.G_cap_algo.edges) :
    D.IsActiveAlgoVert hD e.1 ∧ D.IsActiveAlgoVert hD e.2 := by
  let I := D.toLiftInput hD
  obtain ⟨e', he', rfl⟩ := (D.mem_G_cap_algo_edges_iff hD e).mp he
  have hv := I.G_cap_isValid e' he'
  have hact : ∀ w < I.G_cap.n, D.IsActiveAlgoVert hD (D.psiToAlgo hD w) := by
    intro w hw
    let hA := assemble_assembly I.C_cap_graph_isValid I.portsExt I.PGext I.portsExt_subset_cap
    rcases hA.vert_cover w hw with hctx | ⟨j, x, hx, rfl⟩
    · change w ∈ Finset.range I.C_cap_graph.n at hctx
      rw [Finset.mem_range] at hctx
      have hlt : w < D.baseG := by
        have hCn : I.C_cap_graph.n = D.baseG := by
          change D.J.n + I.C.length = D.J.n + D.C.length; rw [D.C_eq hD]
        wr_omega
      rw [D.psiToAlgo_of_lt_baseG hD hlt]; exact Or.inl hlt
    · change D.IsActiveAlgoVert hD (D.psiToAlgo hD
        (assembleEmb I.C_cap_graph I.portsExt I.PGext j x))
      rw [D.psiToAlgo_assembleEmb hD j hx]
      by_cases hR : D.A_G.emb ((D.toLiftInput hD).extList[j]) x ∈ D.R
      · have h0 := (hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (D.A_G.emb_lt _ x hx)).1.mpr hR
        unfold fromG; rw [ite_eq_left h0]
        left; have h1 : D.A_G.emb ((D.toLiftInput hD).extList[j]) x < D.J.n := D.A_J.R_lt _ hR
        unfold baseG; wr_omega
      · have hne0 : D.ownerVG.getD (D.A_G.emb ((D.toLiftInput hD).extList[j]) x) 0 ≠ 0 := fun h0 =>
          hR ((hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (D.A_G.emb_lt _ x hx)).1.mp h0)
        unfold fromG; rw [ite_eq_right hne0]
        right
        have hltG : D.A_G.emb ((D.toLiftInput hD).extList[j]) x < D.G.n := D.A_G.emb_lt _ x hx
        refine ⟨Nat.le_add_right _ _, by unfold baseG nCap; wr_omega, j, x, hx,
          by simp, by simpa using hR⟩
  exact ⟨hact e'.1 hv.1, hact e'.2 hv.2⟩

theorem G_cap_algo_isValid (D : LiftInputData) (hD : D.IsValid) : D.G_cap_algo.IsValid := by
  intro e he
  obtain ⟨e', he', rfl⟩ := (D.mem_G_cap_algo_edges_iff hD e).mp he
  have hv := (D.toLiftInput hD).G_cap_isValid e' he'
  exact ⟨D.psiToAlgo_lt_nCap hD hv.1, D.psiToAlgo_lt_nCap hD hv.2⟩

theorem S_cap_algo_isValid (D : LiftInputData) (hD : D.IsValid) : D.S_cap_algo.IsValid :=
  ⟨D.G_cap_algo_isValid hD, hD.2.1.2.1, fun v hv => by
    have h1 : v < D.J.n := hD.2.1.2.2 v hv; change v < D.J.n + D.mC + D.G.n; wr_omega⟩

/-- Exact adjacency transport: `D.G_cap_algo.adj` and `(D.toLiftInput hD).G_cap.adj` are
isomorphic via `psiToAlgo` / `psiFromAlgo`. -/
theorem G_cap_algo_adj_psiToAlgo_iff (D : LiftInputData) (hD : D.IsValid) {u v : ℕ}
    (hu : u < (D.toLiftInput hD).G_cap.n) (hv : v < (D.toLiftInput hD).G_cap.n) :
    D.G_cap_algo.adj.Adj (D.psiToAlgo hD u) (D.psiToAlgo hD v) ↔
      (D.toLiftInput hD).G_cap.adj.Adj u v := by
  let I := D.toLiftInput hD
  constructor
  · rintro ⟨hne, e, he, hJ⟩
    obtain ⟨e', he', rfl⟩ := (D.mem_G_cap_algo_edges_iff hD e).mp he
    have he'_v := I.G_cap_isValid e' he'
    have hne' : u ≠ v := fun h => hne (congrArg (D.psiToAlgo hD) h)
    refine ⟨hne', e', he', ?_⟩
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : e'.1 = u := by
        have := congrArg (D.psiFromAlgo hD) h1
        rwa [D.psiFromAlgo_psiToAlgo hD he'_v.1, D.psiFromAlgo_psiToAlgo hD hu] at this
      have h2' : e'.2 = v := by
        have := congrArg (D.psiFromAlgo hD) h2
        rwa [D.psiFromAlgo_psiToAlgo hD he'_v.2, D.psiFromAlgo_psiToAlgo hD hv] at this
      exact Or.inl ⟨h1', h2'⟩
    · have h1' : e'.1 = v := by
        have := congrArg (D.psiFromAlgo hD) h1
        rwa [D.psiFromAlgo_psiToAlgo hD he'_v.1, D.psiFromAlgo_psiToAlgo hD hv] at this
      have h2' : e'.2 = u := by
        have := congrArg (D.psiFromAlgo hD) h2
        rwa [D.psiFromAlgo_psiToAlgo hD he'_v.2, D.psiFromAlgo_psiToAlgo hD hu] at this
      exact Or.inr ⟨h1', h2'⟩
  · rintro ⟨hne, e', he', hJ⟩
    have hne' : D.psiToAlgo hD u ≠ D.psiToAlgo hD v := fun h => hne (by
      have := congrArg (D.psiFromAlgo hD) h
      rwa [D.psiFromAlgo_psiToAlgo hD hu, D.psiFromAlgo_psiToAlgo hD hv] at this)
    refine ⟨hne', (D.psiToAlgo hD e'.1, D.psiToAlgo hD e'.2),
      (D.mem_G_cap_algo_edges_iff hD _).mpr ⟨e', he', rfl⟩, ?_⟩
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg (D.psiToAlgo hD) h1, congrArg (D.psiToAlgo hD) h2⟩
    · exact Or.inr ⟨congrArg (D.psiToAlgo hD) h1, congrArg (D.psiToAlgo hD) h2⟩

theorem G_cap_algo_adj_active (D : LiftInputData) (hD : D.IsValid) {u v : ℕ}
    (huv : D.G_cap_algo.adj.Adj u v) :
    D.IsActiveAlgoVert hD u ∧ D.IsActiveAlgoVert hD v := by
  rcases huv with ⟨_, e, he, hJ⟩
  have hact := D.edge_active_of_mem_G_cap_algo hD he
  rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hact
  · exact ⟨hact.2, hact.1⟩

theorem G_cap_algo_adj_psiFromAlgo (D : LiftInputData) (hD : D.IsValid) {u v : ℕ}
    (huv : D.G_cap_algo.adj.Adj u v) :
    (D.toLiftInput hD).G_cap.adj.Adj (D.psiFromAlgo hD u) (D.psiFromAlgo hD v) := by
  obtain ⟨hu, hv⟩ := D.G_cap_algo_adj_active hD huv
  rw [← D.G_cap_algo_adj_psiToAlgo_iff hD (D.psiFromAlgo_lt_G_cap hD hu)
    (D.psiFromAlgo_lt_G_cap hD hv),
    D.psiToAlgo_psiFromAlgo hD hu, D.psiToAlgo_psiFromAlgo hD hv]
  exact huv

/-- **Cross-freeness of `S_cap_algo`:** `(G_cap_algo, Ω)` has no proper cross, so calling
`DiskContract` on `S_cap_algo` is guaranteed to take the hit branch (`flag = 1`). -/
theorem S_cap_algo_not_hasProperCross (D : LiftInputData) (hD : D.IsValid) :
    ¬ D.S_cap_algo.HasProperCross := by
  let I := D.toLiftInput hD
  intro hcr
  apply I.cap_not_hasProperCross
  rw [Society.hasProperCross_iff_hasCross I.S_cap_isValid]
  obtain ⟨P₁, P₂, hP₁, hP₂, hdisj, hne1, hne2, hf1, hl1, hf2, hl2, hcross⟩ := hcr
  have liftP : ∀ (P : Path), P.IsPathIn D.G_cap_algo {v | v < D.nCap} {j | j < D.G_cap_algo.m} →
      P.first ≠ P.last → P.first ∈ D.Ω → P.last ∈ D.Ω →
      ∃ Q : Path,
        Q.IsPathIn I.G_cap {v | v < I.G_cap.n} {j | j < I.G_cap.m} ∧
        Q.verts = P.verts.map (D.psiFromAlgo hD) ∧ Q.first = P.first ∧ Q.last = P.last := by
    intro P hP hne hf hl
    have hact_all : ∀ v ∈ P.verts, D.IsActiveAlgoVert hD v := by
      intro v hv
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
      have hlen2 : 2 ≤ P.verts.length := by
        by_contra hlt
        have hlen1 : P.verts.length = 1 := by
          have := List.length_pos_of_ne_nil hP.1; wr_omega
        cases hvl : P.verts with
        | nil => exact hP.1 hvl
        | cons a tl =>
          cases tl with
          | nil => exact hne (by simp [Path.first, Path.last, hvl])
          | cons b tl' => simp [hvl] at hlen1
      by_cases hlast : idx + 1 < P.verts.length
      · have he := hP.2.2.2.2 ⟨idx, by have := hP.2.2.1; wr_omega⟩
        have hmem : D.G_cap_algo.edge ⟨P.edges[idx]'(by have := hP.2.2.1; wr_omega), he.1⟩ ∈
            D.G_cap_algo.edges := List.getElem_mem _
        have hact := D.edge_active_of_mem_G_cap_algo hD hmem
        have hj := he.2.2
        rw [List.getD_eq_getElem _ _ hidx] at hj
        rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1 ▸ hact.1
        · exact h2 ▸ hact.2
      · have hidx_pos : 0 < idx := by wr_omega
        have he := hP.2.2.2.2 ⟨idx - 1, by have := hP.2.2.1; wr_omega⟩
        have hmem : D.G_cap_algo.edge ⟨P.edges[idx - 1]'(by have := hP.2.2.1; wr_omega), he.1⟩ ∈
            D.G_cap_algo.edges := List.getElem_mem _
        have hact := D.edge_active_of_mem_G_cap_algo hD hmem
        have hj := he.2.2
        have hidx1 : idx - 1 + 1 = idx := by wr_omega
        rw [hidx1, List.getD_eq_getElem _ _ hidx] at hj
        rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2 ▸ hact.2
        · exact h1 ▸ hact.1
    -- Build walk in `I.G_cap.adj` by induction on `P.verts` positions:
    have hstep : ∀ k (hk : k + 1 < P.verts.length),
        I.G_cap.adj.Adj (D.psiFromAlgo hD (P.verts[k]'(by wr_omega)))
          (D.psiFromAlgo hD (P.verts[k + 1]'hk)) := by
      intro k hk
      have he := hP.2.2.2.2 ⟨k, by have := hP.2.2.1; wr_omega⟩
      have hne_uv : P.verts[k]'(by wr_omega) ≠ P.verts[k + 1]'hk := fun h => by
        have := (List.Nodup.getElem_inj_iff hP.2.1).mp h; wr_omega
      have hadj : D.G_cap_algo.adj.Adj (P.verts[k]'(by wr_omega)) (P.verts[k + 1]'hk) := by
        refine ⟨hne_uv, D.G_cap_algo.edge ⟨P.edges[k]'(by have := hP.2.2.1; wr_omega), he.1⟩,
          List.getElem_mem _, ?_⟩
        have hj := he.2.2
        dsimp only at hj
        rwa [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hk] at hj
      exact D.G_cap_algo_adj_psiFromAlgo hD hadj
    have hwalk : ∀ k (hk : k < P.verts.length),
        ∃ w : I.G_cap.adj.Walk (D.psiFromAlgo hD (P.verts[k]'hk))
          (D.psiFromAlgo hD (P.verts[P.verts.length - 1]'(by wr_omega))),
          w.support = (P.verts.drop k).map (D.psiFromAlgo hD) := by
      intro k hk
      induction hrem : P.verts.length - 1 - k generalizing k with
      | zero =>
        have hk_eq : k = P.verts.length - 1 := by wr_omega
        subst hk_eq
        refine ⟨.nil, ?_⟩
        rw [SimpleGraph.Walk.support_nil, List.drop_eq_getElem_cons hk]
        simp [List.drop_eq_nil_of_le (show P.verts.length ≤ P.verts.length - 1 + 1 by wr_omega)]
      | succ r ih =>
        have hk1 : k + 1 < P.verts.length := by wr_omega
        obtain ⟨w', hw'⟩ := ih (k + 1) hk1 (by wr_omega)
        refine ⟨.cons (hstep k hk1) w', ?_⟩
        rw [SimpleGraph.Walk.support_cons, hw', List.drop_eq_getElem_cons hk, List.map_cons]
    have h0 : 0 < P.verts.length := List.length_pos_of_ne_nil hP.1
    obtain ⟨w, hw⟩ := hwalk 0 h0
    rw [List.drop_zero] at hw
    have hf_eq : P.verts[0]'h0 = P.first := by
      have h1 : ∀ (l : List ℕ) (hl : 0 < l.length), l[0]'hl = l.headD 0 := fun l hl => by
        cases l with | nil => simp at hl | cons _ _ => rfl
      exact h1 P.verts h0
    have hl_eq : P.verts[P.verts.length - 1]'(by wr_omega) = P.last := by
      unfold Path.last
      have hgd : ∀ (l : List ℕ) (hne : l ≠ []), l.getLastD 0 = l.getLast hne := by
        intro l; induction l with
        | nil => intro h; exact (h rfl).elim
        | cons a t ih => intro _; cases t with | nil => rfl | cons b t' => exact ih (List.cons_ne_nil b t')
      rw [hgd P.verts hP.1, List.getLast_eq_getElem]
    have hpf : D.psiFromAlgo hD P.first = P.first :=
      D.psiFromAlgo_of_lt_baseG hD (by have h1 : P.first < D.J.n := hD.2.1.2.2 _ hf; unfold baseG; wr_omega)
    have hpl : D.psiFromAlgo hD P.last = P.last :=
      D.psiFromAlgo_of_lt_baseG hD (by have h1 : P.last < D.J.n := hD.2.1.2.2 _ hl; unfold baseG; wr_omega)
    let w' := w.copy (by rw [hf_eq, hpf]) (by rw [hl_eq, hpl])
    have hsupp : w'.support = P.verts.map (D.psiFromAlgo hD) := by
      rw [SimpleGraph.Walk.support_copy]; exact hw
    have hnd : w'.support.Nodup := by
      rw [hsupp]
      exact hP.2.1.map_on fun a ha b hb h => by
        have := congrArg (D.psiToAlgo hD) h
        rwa [D.psiToAlgo_psiFromAlgo hD (hact_all a ha),
             D.psiToAlgo_psiFromAlgo hD (hact_all b hb)] at this
    obtain ⟨Q, hQ, hQv, hQf, hQl⟩ := walk_to_societyPath I.G_cap_isValid w'
      (SimpleGraph.Walk.IsPath.mk' hnd) (I.S_cap_isValid.2.2 _ hf)
    exact ⟨Q, hQ, hQv.trans hsupp, hQf, hQl⟩
  obtain ⟨Q₁, hQ₁, hQ₁v, hQ₁f, hQ₁l⟩ := liftP P₁ hP₁.1 hne1 hf1 hl1
  obtain ⟨Q₂, hQ₂, hQ₂v, hQ₂f, hQ₂l⟩ := liftP P₂ hP₂.1 hne2 hf2 hl2
  have hact1 : ∀ v ∈ P₁.verts, D.IsActiveAlgoVert hD v := fun v hv => by
    -- if `v ∈ P₁.verts`, either `v = P₁.first ∈ Ω` or incident to an edge
    by_cases h1 : P₁.verts.length ≤ 1
    · cases hvP : P₁.verts with
      | nil => exact (hP₁.1.1 hvP).elim
      | cons a tl =>
        cases tl with
        | nil =>
          simp [hvP] at hv; subst hv
          left
          have h1 : v < D.J.n := hD.2.1.2.2 _ (by simpa [S_cap_algo, Path.first, hvP] using hf1)
          unfold baseG; wr_omega
        | cons _ _ => simp [hvP] at h1
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
      by_cases hlast : idx + 1 < P₁.verts.length
      · have he := hP₁.1.2.2.2.2 ⟨idx, by have := hP₁.1.2.2.1; wr_omega⟩
        have hact := D.edge_active_of_mem_G_cap_algo hD (List.getElem_mem he.1)
        have hj := he.2.2; rw [List.getD_eq_getElem _ _ hidx] at hj
        rcases hj with ⟨h, _⟩ | ⟨_, h⟩
        · exact h ▸ hact.1
        · exact h ▸ hact.2
      · have he := hP₁.1.2.2.2.2 ⟨idx - 1, by have := hP₁.1.2.2.1; wr_omega⟩
        have hact := D.edge_active_of_mem_G_cap_algo hD (List.getElem_mem he.1)
        have hj := he.2.2; rw [show idx - 1 + 1 = idx by wr_omega, List.getD_eq_getElem _ _ hidx] at hj
        rcases hj with ⟨_, h⟩ | ⟨h, _⟩
        · exact h ▸ hact.2
        · exact h ▸ hact.1
  have hact2 : ∀ v ∈ P₂.verts, D.IsActiveAlgoVert hD v := fun v hv => by
    by_cases h1 : P₂.verts.length ≤ 1
    · cases hvP : P₂.verts with
      | nil => exact (hP₂.1.1 hvP).elim
      | cons a tl =>
        cases tl with
        | nil =>
          simp [hvP] at hv; subst hv
          left
          have h1 : v < D.J.n := hD.2.1.2.2 _ (by simpa [S_cap_algo, Path.first, hvP] using hf2)
          unfold baseG; wr_omega
        | cons _ _ => simp [hvP] at h1
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
      by_cases hlast : idx + 1 < P₂.verts.length
      · have he := hP₂.1.2.2.2.2 ⟨idx, by have := hP₂.1.2.2.1; wr_omega⟩
        have hact := D.edge_active_of_mem_G_cap_algo hD (List.getElem_mem he.1)
        have hj := he.2.2; rw [List.getD_eq_getElem _ _ hidx] at hj
        rcases hj with ⟨h, _⟩ | ⟨_, h⟩
        · exact h ▸ hact.1
        · exact h ▸ hact.2
      · have he := hP₂.1.2.2.2.2 ⟨idx - 1, by have := hP₂.1.2.2.1; wr_omega⟩
        have hact := D.edge_active_of_mem_G_cap_algo hD (List.getElem_mem he.1)
        have hj := he.2.2; rw [show idx - 1 + 1 = idx by wr_omega, List.getD_eq_getElem _ _ hidx] at hj
        rcases hj with ⟨_, h⟩ | ⟨h, _⟩
        · exact h ▸ hact.2
        · exact h ▸ hact.1
  refine ⟨Q₁, Q₂, hQ₁, hQ₂, fun v hv1 hv2 => ?_, hQ₁f ▸ hQ₁l ▸ hne1, hQ₂f ▸ hQ₂l ▸ hne2,
    hQ₁f ▸ hf1, hQ₁l ▸ hl1, hQ₂f ▸ hf2, hQ₂l ▸ hl2, hQ₁f ▸ hQ₁l ▸ hQ₂f ▸ hQ₂l ▸ hcross⟩
  rw [hQ₁v, List.mem_map] at hv1
  rw [hQ₂v, List.mem_map] at hv2
  obtain ⟨u₁, hu₁, rfl⟩ := hv1
  obtain ⟨u₂, hu₂, heq⟩ := hv2
  have hu_eq : u₂ = u₁ := by
    have := congrArg (D.psiToAlgo hD) heq
    rwa [D.psiToAlgo_psiFromAlgo hD (hact2 u₂ hu₂),
         D.psiToAlgo_psiFromAlgo hD (hact1 u₁ hu₁)] at this
  exact hdisj u₁ hu₁ (hu_eq ▸ hu₂)

/-! ## Linear size bounds for `G_cap_algo`, `S_cap_algo`, and `portsList` -/

theorem mC_le_RJ_encode (D : LiftInputData) (hD : D.IsValid) :
    D.mC ≤ D.R_J.encode.length := by
  have hmem : D.cH ∈ D.R_J.cells := by
    rw [D.cH_eq hD]; exact (D.toLiftInput hD).cH_mem
  have h1 : D.cH.encode.length ≤ (D.R_J.cells.flatMap Cell.encode).length := by
    obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hmem
    rw [hsplit, List.flatMap_append, List.flatMap_cons]
    simp only [List.length_append]; wr_omega
  have h2 : D.mC ≤ D.cH.encode.length := by
    unfold mC C Cell.encode encList
    simp only [List.length_append, List.length_cons]; wr_omega
  have h3 : (D.R_J.cells.flatMap Cell.encode).length ≤ D.R_J.encode.length := by
    unfold Rendition.encode
    simp only [List.length_append, List.length_cons]; wr_omega
  wr_omega

theorem Ω_length_le_Jn (D : LiftInputData) (hD : D.IsValid) :
    D.Ω.length ≤ D.J.n := by
  have hsub : D.Ω.toFinset ⊆ Finset.range D.J.n := fun v hv =>
    Finset.mem_range.mpr (hD.2.1.2.2 v (List.mem_toFinset.mp hv))
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hD.2.1.2.1, Finset.card_range] at hc
  exact hc

theorem G_cap_algo_m_le (D : LiftInputData) :
    D.G_cap_algo.m ≤ D.J.m + D.G.m + D.Ω.length + 4 * D.mC := by
  change (D.capEdgesTagged.map Prod.fst).length ≤ _
  rw [List.length_map]
  unfold capEdgesTagged
  simp only [List.length_append, List.length_map]
  have h1 : D.capKeepJTagged.length ≤ D.J.m :=
    le_trans (List.length_filterMap_le _ _) (by simp)
  have h2 : D.capExtGTagged.length ≤ D.G.m :=
    le_trans (List.length_filterMap_le _ _) (by simp)
  have h3 : D.capAuxEdges.length = D.Ω.length + 4 * D.mC := by
    unfold capAuxEdges
    simp only [List.length_append, List.length_map, List.length_range]; wr_omega
  wr_omega

theorem S_cap_algo_size_le (D : LiftInputData) (hD : D.IsValid) :
    D.S_cap_algo.size ≤ 6 * (D.inputSize + 1) := by
  have hmC := D.mC_le_RJ_encode hD
  have hΩ := D.Ω_length_le_Jn hD
  have hm := D.G_cap_algo_m_le
  have hS : D.S_cap_algo.size = D.nCap + D.G_cap_algo.m := rfl
  have hN : D.inputSize = (D.G.n + D.G.m) + (D.J.n + D.J.m) + D.R_J.encode.length + D.k := rfl
  have hn : D.nCap = D.J.n + D.mC + D.G.n := rfl
  wr_omega

theorem encLists_portsList_length_le (D : LiftInputData) (hD : D.IsValid) :
    (encLists D.portsList).length ≤ (D.s + 1) * D.k + 1 := by
  have hArr := hD.2.2.2.2.2.2.2.2.2.2
  have hps := hD.2.2.2.1
  unfold encLists
  simp only [List.length_cons, List.length_flatMap]
  have hsum : (D.portsList.map fun l => (encList l).length).sum ≤ D.portsList.length * (D.s + 1) := by
    have hbound : ∀ x ∈ D.portsList.map (fun l => (encList l).length), x ≤ D.s + 1 := by
      intro x hx
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
      have hi' : i < D.k := hArr.1 ▸ hi
      have hget : D.portsList.getD i [] = D.portsList[i]'hi := List.getD_eq_getElem _ _ hi
      obtain ⟨hnd, htf⟩ := hArr.2.1 ⟨i, hi'⟩
      rw [hget] at hnd htf
      have hlen : (D.portsList[i]'hi).length ≤ D.s := by
        rw [← List.toFinset_card_of_nodup hnd, htf]; exact hps ⟨i, hi'⟩
      unfold encList; simp only [List.length_cons]; wr_omega
    calc (D.portsList.map fun l => (encList l).length).sum
        ≤ (D.portsList.map fun l => (encList l).length).length * (D.s + 1) :=
          List.sum_le_length_nsmul _ _ hbound
      _ = D.portsList.length * (D.s + 1) := by simp
  rw [hArr.1] at hsum
  have hmul : D.k * (D.s + 1) = (D.s + 1) * D.k := Nat.mul_comm _ _
  wr_omega

/-! ## Transporting `Disk`'s returned bag `B_cap` to `I.G_cap` -/

/-- Every vertex in `B_cap` (satisfying `DiskBagGuarantees D.S_cap_algo B_cap`) is an active vertex
of `D.G_cap_algo` (so `B_cap` contains zero isolated dummy vertices). -/
theorem mem_B_cap_active (D : LiftInputData) (hD : D.IsValid) {B_cap : Finset ℕ}
    (hBG : DiskBagGuarantees D.S_cap_algo B_cap) {v : ℕ} (hv : v ∈ B_cap) :
    D.IsActiveAlgoVert hD v := by
  by_cases hΩ : v ∈ D.Ω
  · left; have h1 : v < D.J.n := hD.2.1.2.2 v hΩ; unfold baseG; wr_omega
  · have h4 : 4 ≤ (torsoNbrs D.G_cap_algo B_cap {v}).card :=
      hBG.2 {v} (Finset.singleton_nonempty v) (Finset.singleton_subset_iff.mpr hv)
        (Finset.disjoint_singleton_left.mpr (by simpa [S_cap_algo] using hΩ))
    have hne : (torsoNbrs D.G_cap_algo B_cap {v}).Nonempty :=
      Finset.card_pos.mp (by wr_omega)
    obtain ⟨w, hw⟩ := hne
    have hadj : (setTorso D.G_cap_algo B_cap).Adj v w := by
      simp only [torsoNbrs, Finset.mem_filter] at hw
      obtain ⟨_, _, u, hu, hadj⟩ := hw
      simp only [Finset.mem_singleton] at hu; subst hu; exact hadj
    rcases hadj.2.2.2 with hdir | ⟨x, _, _, _, _, hxv, _⟩
    · exact (D.G_cap_algo_adj_active hD hdir).1
    · exact (D.G_cap_algo_adj_active hD hxv).2

/-- Transport `B_cap` from `D.G_cap_algo` to `I.G_cap` via `psiFromAlgo`: preserves `IsLinkedBag`,
the 4-neighbour guarantee, `C ∪ C' ⊆ B_cap`, and `setTorso` adjacency. -/
theorem disk_bag_transport (D : LiftInputData) (hD : D.IsValid) {B_cap : Finset ℕ}
    (hBG : DiskBagGuarantees D.S_cap_algo B_cap) :
    let I := D.toLiftInput hD
    let B_I : Finset ℕ := B_cap.image (D.psiFromAlgo hD)
    (∀ v ∈ B_cap, D.psiToAlgo hD (D.psiFromAlgo hD v) = v) ∧
    (∀ v ∈ B_I, D.psiToAlgo hD v ∈ B_cap ∧ D.psiFromAlgo hD (D.psiToAlgo hD v) = v) ∧
    IsLinkedBag I.G_cap I.Ω.toFinset B_I 4 ∧
    (∀ U : Finset ℕ, U.Nonempty → U ⊆ B_I → Disjoint U I.Ω.toFinset →
      4 ≤ (torsoNbrs I.G_cap B_I U).card) ∧
    (∀ v ∈ D.C, v ∈ B_cap) ∧
    (∀ v ∈ D.C', v ∈ B_cap) ∧
    (∀ u ∈ B_I, ∀ v ∈ B_I,
      (setTorso D.G_cap_algo B_cap).Adj (D.psiToAlgo hD u) (D.psiToAlgo hD v) ↔
        (setTorso I.G_cap B_I).Adj u v) := by
  classical
  let I := D.toLiftInput hD
  let B_I : Finset ℕ := B_cap.image (D.psiFromAlgo hD)
  have hinv_B : ∀ v ∈ B_cap, D.psiToAlgo hD (D.psiFromAlgo hD v) = v := fun v hv =>
    D.psiToAlgo_psiFromAlgo hD (D.mem_B_cap_active hD hBG hv)
  have hBI_sub : B_I ⊆ Finset.range I.G_cap.n := fun u hu => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_range.mpr (D.psiFromAlgo_lt_G_cap hD (D.mem_B_cap_active hD hBG hv))
  have hinv_BI : ∀ u ∈ B_I, D.psiToAlgo hD u ∈ B_cap ∧ D.psiFromAlgo hD (D.psiToAlgo hD u) = u := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    rw [hinv_B v hv]
    exact ⟨hv, rfl⟩
  have hΩ_BI : I.Ω.toFinset ⊆ B_I := fun w hw => by
    have hwB : w ∈ B_cap := hBG.1.1 hw
    have hw_lt : w < D.baseG := by
      have h1 : w < D.J.n := hD.2.1.2.2 w (List.mem_toFinset.mp hw); unfold baseG; wr_omega
    exact Finset.mem_image.mpr ⟨w, hwB, D.psiFromAlgo_of_lt_baseG hD hw_lt⟩
  -- Helper: transport walks between `I.G_cap.adj` and `D.G_cap_algo.adj`!
  have hwalk_to : ∀ {a b : ℕ} (w : I.G_cap.adj.Walk a b), a < I.G_cap.n →
      ∃ w' : D.G_cap_algo.adj.Walk (D.psiToAlgo hD a) (D.psiToAlgo hD b),
        w'.support = w.support.map (D.psiToAlgo hD) := by
    intro a b w ha
    induction w with
    | nil => exact ⟨.nil, rfl⟩
    | @cons x y z hxy rest ih =>
      have hy : y < I.G_cap.n := (I.G_cap_isValid.adj_lt hxy).2
      obtain ⟨w', hw'⟩ := ih hy
      exact ⟨.cons ((D.G_cap_algo_adj_psiToAlgo_iff hD ha hy).mpr hxy) w', by simp [hw']⟩
  have hwalk_from : ∀ {a b : ℕ} (w : D.G_cap_algo.adj.Walk a b),
      ∃ w' : I.G_cap.adj.Walk (D.psiFromAlgo hD a) (D.psiFromAlgo hD b),
        w'.support = w.support.map (D.psiFromAlgo hD) := by
    intro a b w
    induction w with
    | nil => exact ⟨.nil, rfl⟩
    | @cons x y z hxy rest ih =>
      obtain ⟨w', hw'⟩ := ih
      exact ⟨.cons (D.G_cap_algo_adj_psiFromAlgo hD hxy) w', by simp [hw']⟩
  -- `IsLinkedBag` transport:
  have hBI_link : IsLinkedBag I.G_cap I.Ω.toFinset B_I 4 := by
    refine ⟨hΩ_BI, hBI_sub, ?_, ?_⟩
    · intro w hw hwBI
      have hw' : D.psiToAlgo hD w < D.G_cap_algo.n := D.psiToAlgo_lt_nCap hD hw
      have hw'B : D.psiToAlgo hD w ∉ B_cap := fun hmem =>
        hwBI (Finset.mem_image.mpr ⟨D.psiToAlgo hD w, hmem, D.psiFromAlgo_psiToAlgo hD hw⟩)
      have hcard_algo := hBG.1.2.2.1 (D.psiToAlgo hD w) hw' hw'B
      have hinj : (omittedCompNbrs I.G_cap B_I w).image (D.psiToAlgo hD) ⊆
          omittedCompNbrs D.G_cap_algo B_cap (D.psiToAlgo hD w) := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rw [mem_omittedCompNbrs_iff ⟨hw, hwBI⟩] at hx
        obtain ⟨hxBI, u, ⟨hu_lt, huBI⟩, ⟨p⟩, hux⟩ := hx
        rw [mem_omittedCompNbrs_iff ⟨hw', hw'B⟩]
        refine ⟨(hinv_BI x hxBI).1, D.psiToAlgo hD u,
          ⟨D.psiToAlgo_lt_nCap hD hu_lt, fun hm =>
            huBI (Finset.mem_image.mpr ⟨_, hm, D.psiFromAlgo_psiToAlgo hD hu_lt⟩)⟩, ?_,
          (D.G_cap_algo_adj_psiToAlgo_iff hD hu_lt (Finset.mem_range.mp (hBI_sub hxBI))).mpr hux⟩
        let p_G : I.G_cap.adj.Walk w u := p.map (SimpleGraph.Embedding.induce _).toHom
        obtain ⟨q, hq⟩ := hwalk_to p_G hw
        have hq_off : ∀ z ∈ q.support, z ∈ {v : ℕ | v < D.G_cap_algo.n ∧ v ∉ B_cap} := by
          intro z hz
          rw [hq, List.mem_map] at hz
          obtain ⟨t, ht, rfl⟩ := hz
          obtain ⟨⟨t', ht'⟩, _, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map _ p ▸ ht)
          exact ⟨D.psiToAlgo_lt_nCap hD ht'.1, fun hm =>
            ht'.2 (Finset.mem_image.mpr ⟨_, hm, D.psiFromAlgo_psiToAlgo hD ht'.1⟩)⟩
        exact ⟨q.induce _ hq_off⟩
      have hle : (omittedCompNbrs I.G_cap B_I w).card ≤
          ((omittedCompNbrs I.G_cap B_I w).image (D.psiToAlgo hD)).card := by
        rw [Finset.card_image_of_injOn]
        intro a ha b hb hab
        have ha' : a ∈ B_I := (mem_omittedCompNbrs_iff ⟨hw, hwBI⟩).mp ha |>.1
        have hb' : b ∈ B_I := (mem_omittedCompNbrs_iff ⟨hw, hwBI⟩).mp hb |>.1
        rw [← (hinv_BI a ha').2, ← (hinv_BI b hb').2, hab]
      exact lt_of_le_of_lt (le_trans hle (Finset.card_le_card hinj)) hcard_algo
    · intro X hX hX4
      let X' : Finset ℕ := X.image (D.psiToAlgo hD)
      have hX'sub : X' ⊆ B_cap := fun y hy => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact (hinv_BI x (hX hx)).1
      have hX'card : X'.card = X.card := by
        refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
        rw [← (hinv_BI a (hX ha)).2, ← (hinv_BI b (hX hb)).2, hab]
      obtain ⟨P, hPdisj⟩ := hBG.1.2.2.2 X' hX'sub (by wr_omega)
      have hact_walk : ∀ {a b : ℕ} (q : D.G_cap_algo.adj.Walk a b), a ∈ B_cap →
          ∀ z ∈ q.support, D.IsActiveAlgoVert hD z := by
        intro a b q haB z hz
        induction q with
        | nil =>
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; subst hz
          exact D.mem_B_cap_active hD hBG haB
        | cons h1 rest ih =>
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact (D.G_cap_algo_adj_active hD h1).1
          · cases rest with
            | nil =>
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz'; subst hz'
              exact (D.G_cap_algo_adj_active hD h1).2
            | cons h2 rest' =>
              have : ∀ {r s : ℕ} (w : D.G_cap_algo.adj.Walk r s),
                  D.IsActiveAlgoVert hD r → ∀ c ∈ w.support, D.IsActiveAlgoVert hD c := by
                intro r s w hr c hc
                induction w with
                | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hc; exact hc ▸ hr
                | cons h3 tl ih' =>
                  rcases List.mem_cons.mp hc with rfl | hc'
                  · exact (D.G_cap_algo_adj_active hD h3).1
                  · exact ih' (D.G_cap_algo_adj_active hD h3).2 hc'
              exact this (.cons h2 rest') (D.G_cap_algo_adj_active hD h1).2 z hz'
      have he : ∀ t : Fin X.card, ∃ p : I.G_cap.XYPath X I.Ω.toFinset,
          p.walk.support = (P ⟨t.1, by wr_omega⟩).walk.support.map (D.psiFromAlgo hD) := by
        intro t
        let pt := P ⟨t.1, by wr_omega⟩
        obtain ⟨w, hw⟩ := hwalk_from pt.walk
        have hs : D.psiFromAlgo hD pt.start ∈ X := by
          obtain ⟨x, hx, hxEq⟩ := Finset.mem_image.mp pt.start_mem
          rw [← hxEq, (hinv_BI x (hX hx)).2]; exact hx
        have hf : D.psiFromAlgo hD pt.finish ∈ I.Ω.toFinset := by
          have hlt : pt.finish < D.baseG := by
            have h1 : pt.finish < D.J.n := hD.2.1.2.2 pt.finish (List.mem_toFinset.mp pt.finish_mem)
            unfold baseG; wr_omega
          rw [D.psiFromAlgo_of_lt_baseG hD hlt]; exact pt.finish_mem
        have hnd : w.support.Nodup := by
          rw [hw]
          refine pt.isPath.support_nodup.map_on fun a ha b hb hab => ?_
          have hact := hact_walk pt.walk (hX'sub pt.start_mem)
          have := congrArg (D.psiToAlgo hD) hab
          rwa [D.psiToAlgo_psiFromAlgo hD (hact a ha), D.psiToAlgo_psiFromAlgo hD (hact b hb)] at this
        exact ⟨⟨_, _, hs, hf, w, SimpleGraph.Walk.IsPath.mk' hnd⟩, hw⟩
      refine ⟨fun t => (he t).choose, fun i j hij v hvi hvj => ?_⟩
      rw [(he i).choose_spec, List.mem_map] at hvi
      rw [(he j).choose_spec, List.mem_map] at hvj
      obtain ⟨a, ha, rfl⟩ := hvi
      obtain ⟨b, hb, hab⟩ := hvj
      have hba : b = a := by
        have := congrArg (D.psiToAlgo hD) hab
        rwa [D.psiToAlgo_psiFromAlgo hD (hact_walk (P ⟨j.1, by wr_omega⟩).walk (hX'sub (P _).start_mem) b hb),
             D.psiToAlgo_psiFromAlgo hD (hact_walk (P ⟨i.1, by wr_omega⟩).walk (hX'sub (P _).start_mem) a ha)] at this
      exact hPdisj ⟨i.1, by wr_omega⟩ ⟨j.1, by wr_omega⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) a ha (hba ▸ hb)
  -- `setTorso` adjacency equivalence on `B_I ↔ B_cap`:
  have htorso_iff : ∀ u ∈ B_I, ∀ v ∈ B_I,
      (setTorso D.G_cap_algo B_cap).Adj (D.psiToAlgo hD u) (D.psiToAlgo hD v) ↔
        (setTorso I.G_cap B_I).Adj u v := by
    intro u hu v hv
    have hu_lt := Finset.mem_range.mp (hBI_sub hu)
    have hv_lt := Finset.mem_range.mp (hBI_sub hv)
    have huB := (hinv_BI u hu).1
    have hvB := (hinv_BI v hv).1
    constructor
    · rintro ⟨hne, _, _, hdir | ⟨x, hx, y, hy, ⟨p⟩, hxu, hyv⟩⟩
      · have hne' : u ≠ v := fun h => hne (congrArg _ h)
        exact ⟨hne', hu, hv, Or.inl ((D.G_cap_algo_adj_psiToAlgo_iff hD hu_lt hv_lt).mp hdir)⟩
      · have hne' : u ≠ v := fun h => hne (congrArg _ h)
        have hx_act : D.IsActiveAlgoVert hD x := (D.G_cap_algo_adj_active hD hxu).1
        have hy_act : D.IsActiveAlgoVert hD y := (D.G_cap_algo_adj_active hD hyv).1
        have hxI : D.psiFromAlgo hD x < I.G_cap.n ∧ D.psiFromAlgo hD x ∉ B_I :=
          ⟨D.psiFromAlgo_lt_G_cap hD hx_act, fun hm =>
            hx.2 (by have := (hinv_BI _ hm).1; rwa [D.psiToAlgo_psiFromAlgo hD hx_act] at this)⟩
        have hyI : D.psiFromAlgo hD y < I.G_cap.n ∧ D.psiFromAlgo hD y ∉ B_I :=
          ⟨D.psiFromAlgo_lt_G_cap hD hy_act, fun hm =>
            hy.2 (by have := (hinv_BI _ hm).1; rwa [D.psiToAlgo_psiFromAlgo hD hy_act] at this)⟩
        let pG := p.map (SimpleGraph.Embedding.induce _).toHom
        obtain ⟨q, hq⟩ := hwalk_from pG
        have hq_off : ∀ z ∈ q.support, z ∈ {w : ℕ | w < I.G_cap.n ∧ w ∉ B_I} := by
          intro z hz
          rw [hq, List.mem_map] at hz
          obtain ⟨t, ht, rfl⟩ := hz
          obtain ⟨⟨t', ht'⟩, _, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map _ p ▸ ht)
          have ht'_act : D.IsActiveAlgoVert hD t' := by
            cases hpl : p with
            | nil =>
              simp [pG, hpl] at ht; subst ht; exact hx_act
            | cons _ _ =>
              have hinc : ∀ {r s : ℕ} (w : D.G_cap_algo.adj.Walk r s), ¬ w.Nil →
                  ∀ c ∈ w.support, ∃ y', D.G_cap_algo.adj.Adj c y' := by
                intro r s w hnn c hc
                induction w with
                | nil => exact (hnn SimpleGraph.Walk.Nil.nil).elim
                | cons h1 rest ih =>
                  rcases List.mem_cons.mp hc with rfl | hc'
                  · exact ⟨_, h1⟩
                  · cases rest with
                    | nil => simp at hc'; subst hc'; exact ⟨_, h1.symm⟩
                    | cons _ _ => exact ih (fun h => by cases h) hc'
              obtain ⟨y', hy'⟩ := hinc pG (by simp [pG, hpl]; intro h; cases h) t' ht
              exact (D.G_cap_algo_adj_active hD hy').1
          exact ⟨D.psiFromAlgo_lt_G_cap hD ht'_act, fun hm =>
            ht'.2 (by
              have h1 : D.psiToAlgo hD (D.psiFromAlgo hD t') ∈ B_cap := (hinv_BI _ hm).1
              rwa [D.psiToAlgo_psiFromAlgo hD ht'_act] at h1)⟩
        refine ⟨hne', hu, hv, Or.inr ⟨D.psiFromAlgo hD x, hxI, D.psiFromAlgo hD y, hyI,
          ⟨q.induce _ hq_off⟩, ?_, ?_⟩⟩
        · simpa [(hinv_BI u hu).2] using D.G_cap_algo_adj_psiFromAlgo hD hxu
        · simpa [(hinv_BI v hv).2] using D.G_cap_algo_adj_psiFromAlgo hD hyv
    · rintro ⟨hne, _, _, hdir | ⟨x, hx, y, hy, ⟨p⟩, hxu, hyv⟩⟩
      · have hne' : D.psiToAlgo hD u ≠ D.psiToAlgo hD v := fun h => hne (by
          rw [← (hinv_BI u hu).2, ← (hinv_BI v hv).2, h])
        exact ⟨hne', huB, hvB, Or.inl ((D.G_cap_algo_adj_psiToAlgo_iff hD hu_lt hv_lt).mpr hdir)⟩
      · have hne' : D.psiToAlgo hD u ≠ D.psiToAlgo hD v := fun h => hne (by
          rw [← (hinv_BI u hu).2, ← (hinv_BI v hv).2, h])
        have hx' : D.psiToAlgo hD x < D.G_cap_algo.n ∧ D.psiToAlgo hD x ∉ B_cap :=
          ⟨D.psiToAlgo_lt_nCap hD hx.1, fun hm =>
            hx.2 (Finset.mem_image.mpr ⟨_, hm, D.psiFromAlgo_psiToAlgo hD hx.1⟩)⟩
        have hy' : D.psiToAlgo hD y < D.G_cap_algo.n ∧ D.psiToAlgo hD y ∉ B_cap :=
          ⟨D.psiToAlgo_lt_nCap hD hy.1, fun hm =>
            hy.2 (Finset.mem_image.mpr ⟨_, hm, D.psiFromAlgo_psiToAlgo hD hy.1⟩)⟩
        let pG := p.map (SimpleGraph.Embedding.induce _).toHom
        obtain ⟨q, hq⟩ := hwalk_to pG hx.1
        have hq_off : ∀ z ∈ q.support, z ∈ {w : ℕ | w < D.G_cap_algo.n ∧ w ∉ B_cap} := by
          intro z hz
          rw [hq, List.mem_map] at hz
          obtain ⟨t, ht, rfl⟩ := hz
          obtain ⟨⟨t', ht'⟩, _, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map _ p ▸ ht)
          exact ⟨D.psiToAlgo_lt_nCap hD ht'.1, fun hm =>
            ht'.2 (Finset.mem_image.mpr ⟨_, hm, D.psiFromAlgo_psiToAlgo hD ht'.1⟩)⟩
        refine ⟨hne', huB, hvB, Or.inr ⟨D.psiToAlgo hD x, hx', D.psiToAlgo hD y, hy',
          ⟨q.induce _ hq_off⟩,
          (D.G_cap_algo_adj_psiToAlgo_iff hD hx.1 hu_lt).mpr hxu,
          (D.G_cap_algo_adj_psiToAlgo_iff hD hy.1 hv_lt).mpr hyv⟩⟩
  -- 4-neighbour guarantee on `B_I`:
  have hBI_4 : ∀ U : Finset ℕ, U.Nonempty → U ⊆ B_I → Disjoint U I.Ω.toFinset →
      4 ≤ (torsoNbrs I.G_cap B_I U).card := by
    intro U hUne hUB hUΩ
    let U' : Finset ℕ := U.image (D.psiToAlgo hD)
    have hU'sub : U' ⊆ B_cap := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact (hinv_BI x (hUB hx)).1
    have hU'Ω : Disjoint U' D.Ω.toFinset := by
      rw [Finset.disjoint_left]
      intro y hyU' hyΩ
      obtain ⟨x, hxU, rfl⟩ := Finset.mem_image.mp hyU'
      have hy_lt : D.psiToAlgo hD x < D.baseG := by
        have h1 : D.psiToAlgo hD x < D.J.n := hD.2.1.2.2 _ (List.mem_toFinset.mp hyΩ)
        unfold baseG; wr_omega
      have hxe : x = D.psiToAlgo hD x := by
        calc x = D.psiFromAlgo hD (D.psiToAlgo hD x) := (hinv_BI x (hUB hxU)).2.symm
          _ = D.psiToAlgo hD x := D.psiFromAlgo_of_lt_baseG hD hy_lt
      exact Finset.disjoint_left.mp hUΩ hxU (hxe ▸ hyΩ)
    have h4 : 4 ≤ (torsoNbrs D.G_cap_algo B_cap U').card := hBG.2 U' (hUne.image _) hU'sub hU'Ω
    have himg : (torsoNbrs D.G_cap_algo B_cap U').image (D.psiFromAlgo hD) ⊆
        torsoNbrs I.G_cap B_I U := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      simp only [torsoNbrs, Finset.mem_filter] at hy ⊢
      obtain ⟨hyB, hyU', u', hu', hadj⟩ := hy
      obtain ⟨u, huU, rfl⟩ := Finset.mem_image.mp hu'
      have hzBI : D.psiFromAlgo hD y ∈ B_I := Finset.mem_image_of_mem _ hyB
      refine ⟨hzBI, fun hzU => hyU' (Finset.mem_image.mpr ⟨_, hzU, hinv_B y hyB⟩), u, huU, ?_⟩
      exact (htorso_iff u (hUB huU) _ hzBI).mp (by rwa [hinv_B y hyB])
    have hcard_eq : ((torsoNbrs D.G_cap_algo B_cap U').image (D.psiFromAlgo hD)).card =
        (torsoNbrs D.G_cap_algo B_cap U').card := by
      refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
      have haB := (Finset.mem_filter.mp ha).1
      have hbB := (Finset.mem_filter.mp hb).1
      rw [← hinv_B a haB, ← hinv_B b hbB, hab]
    have hle := Finset.card_le_card himg
    wr_omega
  -- `C ∪ C' ⊆ B_cap` via `CC'_subset_B_cap` on `B_I`!
  obtain ⟨hCI, hC'I⟩ := CC'_subset_B_cap I hBI_link
  have hC_sub : ∀ v ∈ D.C, v ∈ B_cap := fun v hv => by
    have hvI : v ∈ B_I := hCI v (D.C_eq hD ▸ hv)
    have hv_lt : v < D.baseG := by
      have h1 : v < D.J.n := I.C_lt (D.C_eq hD ▸ hv); unfold baseG; wr_omega
    simpa [D.psiToAlgo_of_lt_baseG hD hv_lt] using (hinv_BI v hvI).1
  have hC'_sub : ∀ v ∈ D.C', v ∈ B_cap := fun v hv => by
    have hvI : v ∈ B_I := hC'I v (D.C'_eq hD ▸ hv)
    have hv_lt : v < D.baseG := by
      have := (I.mem_C'_iff.mp (D.C'_eq hD ▸ hv)).2
      unfold baseG mC; rw [D.C_eq hD]; exact this
    simpa [D.psiToAlgo_of_lt_baseG hD hv_lt] using (hinv_BI v hvI).1
  exact ⟨hinv_B, hinv_BI, hBI_link, hBI_4, hC_sub, hC'_sub, htorso_iff⟩

end LiftInputData

end

end MinorDecomp

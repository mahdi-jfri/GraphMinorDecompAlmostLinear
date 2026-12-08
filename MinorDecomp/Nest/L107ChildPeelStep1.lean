module

public import MinorDecomp.Nest.L107ChildPeelMath
import Mathlib.Data.List.FinRange
import MinorDecomp.Wram.FastArithHook

/-!
# Peel-1 Intermediate Data for 2-Cut Sphere Peeling (`L107ChildPeelStep1`)

Packages the result of Peel 1 (`Γ ⟨m - 1, _⟩` toward `B.fOut`) on `M₁ := B.l107Peel1Map m hm1`
into an opaque `BandSphere.L107Peel1Data` structure so Peel 2 in `L107ChildPeelBuild` never unfolds
`CellRefinement.splitSide` or `List.map` during `isDefEq`.
-/

namespace MinorDecomp

open scoped Classical

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n)

public section

/-- Bundled Peel-1 data on `M₁ := B.l107Peel1Map m hm1` for `m > 0`, `m ≤ 3 * n`. -/
structure L107Peel1Data (m : ℕ) (hm : m ≠ 0) (hm1 : m - 1 < 3 * n + 2) where
  iso₁ : L107NodeMapIso
    (B.M.splitSide B.valid B.sphere (B.Γ ⟨m - 1, hm1⟩) (B.Γ_cyc ⟨m - 1, hm1⟩) B.fOut)
    (B.l107Peel1Map m hm1)
  hiso₁_in : ∀ (z : Fin B.M.F)
      (hz : onChosenSide B.M.toMap (B.Γ ⟨m - 1, hm1⟩) B.fOut z ∨ B.M.OnCycle (B.Γ ⟨m - 1, hm1⟩) z),
    iso₁.equiv (B.M.toMap.splitIn B.valid.1 B.sphere (B.Γ ⟨m - 1, hm1⟩) (B.Γ_cyc ⟨m - 1, hm1⟩) B.fOut z hz) =
      l107IdxFin (B.l107Peel1Kept m hm1) z (B.l107Peel1Kept_pos m hm1)
  hiso₁_bdry :
    iso₁.equiv (B.M.toMap.splitBdryFlag B.valid.1 B.sphere (B.Γ ⟨m - 1, hm1⟩) (B.Γ_cyc ⟨m - 1, hm1⟩) B.fOut) =
      B.l107Peel1Bdry m hm1
  hM₁_valid : (B.l107Peel1Map m hm1).IsValid
  hM₁_sphere : (B.l107Peel1Map m hm1).eulerChar = 2
  hM₁_lt : ∀ v, (B.l107Peel1Map m hm1).IsNode v → v < G.n
  hlab₁_otn : ∀ z : Fin B.M.F, B.outM m z ∨ B.M.OnCycle (B.Γ ⟨m - 1, hm1⟩) z →
    (B.l107Peel1Map m hm1).lab (l107IdxFin (B.l107Peel1Kept m hm1) z (B.l107Peel1Kept_pos m hm1)) = B.M.lab z
  lift1 : ∀ (k : Fin (3 * n + 2)), (⟨m - 1, hm1⟩ : Fin (3 * n + 2)) < k →
    let otn₁ := fun z => l107IdxFin (B.l107Peel1Kept m hm1) z (B.l107Peel1Kept_pos m hm1)
    let Γ₁ := (B.Γ k).map otn₁
    (B.l107Peel1Map m hm1).IsCycle Γ₁ ∧
    (Γ₁.map (B.l107Peel1Map m hm1).lab = (B.Γ k).map B.M.lab) ∧
    (∀ z : Fin B.M.F, B.outM m z ∨ B.M.OnCycle (B.Γ ⟨m - 1, hm1⟩) z →
      ((B.l107Peel1Map m hm1).OnCycle Γ₁ (otn₁ z) ↔ B.M.OnCycle (B.Γ k) z)) ∧
    (∀ a b : Fin B.M.F, B.outM m a → B.outM m b →
      ((B.l107Peel1Map m hm1).SameFaceSide Γ₁ (otn₁ a) (otn₁ b) ↔ B.M.SameFaceSide (B.Γ k) a b)) ∧
    (∀ z : Fin B.M.F, B.outM m z →
      ((B.l107Peel1Map m hm1).SameFaceSide Γ₁ (B.l107Peel1Bdry m hm1) (otn₁ z) ↔
        B.M.SameFaceSide (B.Γ k) B.fOpen z))
  surfCells1 : List Cell
  orig1 : Fin surfCells1.length → Fin B.cells.length
  cellFace1 : Fin surfCells1.length → Fin (B.l107Peel1Map m hm1).F
  isRef1 : Fin surfCells1.length → Bool
  refs1 : ∀ r : Fin surfCells1.length, isRef1 r = true →
    CellRefinement (B.l107Peel1Map m hm1) surfCells1[r]
  horig1_out : ∀ r : Fin surfCells1.length, B.outM m (B.refs (orig1 r)).faceA
  horig1_inj : Function.Injective orig1
  horig1_surj : ∀ k : Fin B.cells.length, B.outM m (B.refs k).faceA →
    ∃ r : Fin surfCells1.length, orig1 r = k
  hsurf1_get : ∀ r : Fin surfCells1.length,
    surfCells1[r] = ⟨B.cells[orig1 r].ports, B.cells[orig1 r].verts, B.cells[orig1 r].edges,
      (l107IdxFin (B.l107Peel1Kept m hm1) (B.refs (orig1 r)).faceA (B.l107Peel1Kept_pos m hm1)).1⟩
  hcellFace1_eq : ∀ r : Fin surfCells1.length,
    cellFace1 r = l107IdxFin (B.l107Peel1Kept m hm1) (B.refs (orig1 r)).faceA (B.l107Peel1Kept_pos m hm1)
  hisRef1_iff : ∀ r : Fin surfCells1.length, isRef1 r = true ↔ B.outM m (B.refs (orig1 r)).faceB
  href1_faceA : ∀ r hr, (refs1 r hr).faceA = cellFace1 r
  href1_faceB : ∀ r hr, (refs1 r hr).faceB =
    l107IdxFin (B.l107Peel1Kept m hm1) (B.refs (orig1 r)).faceB (B.l107Peel1Kept_pos m hm1)
  href1_chord : ∀ r hr, ∀ a ∈ B.cells[orig1 r].ports, ∀ b ∈ B.cells[orig1 r].ports, a ≠ b →
    (refs1 r hr).chord a b =
      l107IdxFin (B.l107Peel1Kept m hm1) ((B.refs (orig1 r)).chord a b) (B.l107Peel1Kept_pos m hm1)
  hcell1_ord : ∀ c ∈ surfCells1, c.ports.length ≤ 3
  hcell1_nd : ∀ c ∈ surfCells1, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧ (∀ v ∈ c.verts, v < G.n)
  hcell1_bdry : ∀ r : Fin surfCells1.length, isRef1 r = false →
    surfCells1[r].ports.length = 2 ∧
    (B.l107Peel1Map m hm1).AppearsAround (cellFace1 r) surfCells1[r].ports
  hcell1_faces : ∀ r₁ r₂ : Fin surfCells1.length, r₁ ≠ r₂ →
    ¬ (B.l107Peel1Map m hm1).SameFace (cellFace1 r₁) (cellFace1 r₂) ∧
    (∀ h₁ : isRef1 r₁ = true, ¬ (B.l107Peel1Map m hm1).SameFace (refs1 r₁ h₁).faceB (cellFace1 r₂)) ∧
    (∀ h₂ : isRef1 r₂ = true, ¬ (B.l107Peel1Map m hm1).SameFace (cellFace1 r₁) (refs1 r₂ h₂).faceB) ∧
    (∀ (h₁ : isRef1 r₁ = true) (h₂ : isRef1 r₂ = true),
      ¬ (B.l107Peel1Map m hm1).SameFace (refs1 r₁ h₁).faceB (refs1 r₂ h₂).faceB)
  hcell1_ne_fm : ∀ r : Fin surfCells1.length,
    ¬ (B.l107Peel1Map m hm1).SameFace (cellFace1 r) (B.l107Peel1Bdry m hm1) ∧
    (∀ hr : isRef1 r = true, ¬ (B.l107Peel1Map m hm1).SameFace (refs1 r hr).faceB (B.l107Peel1Bdry m hm1))
  hcell1_chords : ∀ (r₁ r₂ : Fin surfCells1.length) (h₁ : isRef1 r₁ = true) (h₂ : isRef1 r₂ = true),
    r₁ ≠ r₂ →
    ∀ a ∈ surfCells1[r₁].ports, ∀ b ∈ surfCells1[r₁].ports, a ≠ b →
    ∀ a' ∈ surfCells1[r₂].ports, ∀ b' ∈ surfCells1[r₂].ports, a' ≠ b' →
      ¬ (B.l107Peel1Map m hm1).SameEdge ((refs1 r₁ h₁).chord a b) ((refs1 r₂ h₂).chord a' b')
  hcell1_edges : ∀ c ∈ surfCells1, ∀ e ∈ c.edges,
    ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts
  hcell1_edisj : ∀ r₁ r₂ : Fin surfCells1.length, r₁ ≠ r₂ →
    ∀ e, e ∈ surfCells1[r₁].edges → e ∉ surfCells1[r₂].edges
  hcell1_np : ∀ c ∈ surfCells1, ∀ v ∈ c.verts, (B.l107Peel1Map m hm1).IsNode v → v ∈ c.ports
  hcell1_sh : ∀ r₁ r₂ : Fin surfCells1.length, r₁ ≠ r₂ →
    ∀ v ∈ surfCells1[r₁].verts, v ∈ surfCells1[r₂].verts → (B.l107Peel1Map m hm1).IsNode v

theorem l107Peel1Build {m : ℕ} (hm : m ≠ 0) (hm1 : m - 1 < 3 * n + 2) :
    Nonempty (B.L107Peel1Data m hm hm1) := by
  have hpos : 0 < m := Nat.pos_of_ne_zero hm
  let iM : Fin (3 * n + 2) := ⟨m - 1, hm1⟩
  have hout : ∀ z, B.outM m z ↔ onChosenSide B.M.toMap (B.Γ iM) B.fOut z :=
    fun z => ⟨fun h => h hm1 hpos, fun h => B.outM_of hpos hm1 h⟩
  let otn₁ : Fin B.M.F → Fin (B.l107Peel1Map m hm1).F :=
    fun z => l107IdxFin (B.l107Peel1Kept m hm1) z (B.l107Peel1Kept_pos m hm1)
  have hside1 := l107ChildSideMask_getD B.M (B.Γ iM) B.fOut
  let raw := l107ChildPeelIsoSplit B.valid B.sphere (B.Γ_cyc iM) B.fOut (B.l107Peel1Side m hm1) hside1
  let iso₁ : L107NodeMapIso (B.M.splitSide B.valid B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut) (B.l107Peel1Map m hm1) :=
    raw.1
  have hiso₁_in_raw : ∀ (z : Fin B.M.F)
      (hz : onChosenSide B.M.toMap (B.Γ iM) B.fOut z ∨ B.M.OnCycle (B.Γ iM) z),
      (iso₁.equiv (B.M.toMap.splitIn B.valid.1 B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut z hz)).1 =
        (B.l107Peel1Kept m hm1).idxOf z := raw.2.1
  have hiso₁_out : ∀ x : Fin (B.l107Peel1Map m hm1).F,
      B.M.toMap.splitOut B.valid.1 B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut (iso₁.equiv.symm x) =
        (B.l107Peel1Kept m hm1)[x.1]'x.2 := raw.2.2.1
  have hiso₁_bdry_raw :
      (iso₁.equiv (B.M.toMap.splitBdryFlag B.valid.1 B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut)).1 =
        (B.l107Peel1Kept m hm1).idxOf (B.M.t2 ((B.l107Peel1Align m hm1)[0]'(by
          dsimp only [l107Peel1Align]; rw [Map.alignCycleToSide_length]; exact (B.Γ_cyc iM).1))) :=
    raw.2.2.2
  have hkept1_mem := (keptFlagsBySide_spec (B.Γ iM) B.fOut (B.l107Peel1Side m hm1) hside1).2
  have hiso₁_in : ∀ (z : Fin B.M.F) (hz : onChosenSide B.M.toMap (B.Γ iM) B.fOut z ∨ B.M.OnCycle (B.Γ iM) z),
      iso₁.equiv (B.M.toMap.splitIn B.valid.1 B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut z hz) = otn₁ z := fun z hz => by
    apply Fin.ext; rw [hiso₁_in_raw z hz]
    have hzm : z ∈ B.l107Peel1Kept m hm1 := by
      let y := iso₁.equiv (B.M.toMap.splitIn B.valid.1 B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut z hz)
      have h1 := hiso₁_out y
      have h2 := congrArg (B.M.toMap.splitOut B.valid.1 B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut)
        (iso₁.equiv.symm_apply_apply (B.M.toMap.splitIn B.valid.1 B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut z hz))
      have h3 : z = (B.l107Peel1Kept m hm1)[y.1]'y.2 := (Map.splitOut_splitIn ..).symm.trans (h2.symm.trans h1)
      rw [h3]; exact List.getElem_mem _
    exact (l107IdxFin_val_of_mem (B.l107Peel1Kept_pos m hm1) hzm).symm
  have hiso₁_bdry : iso₁.equiv (B.M.toMap.splitBdryFlag B.valid.1 B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut) =
      B.l107Peel1Bdry m hm1 := by
    apply Fin.ext; rw [hiso₁_bdry_raw]
    have hbm : B.M.t2 ((B.l107Peel1Align m hm1)[0]'(by
        dsimp only [l107Peel1Align]; rw [Map.alignCycleToSide_length]; exact (B.Γ_cyc iM).1)) ∈
        B.l107Peel1Kept m hm1 := by
      change _ ∈ keptFlagsBySide B.M.toMap (B.l107Peel1Side m hm1)
      rw [hkept1_mem]; right; rw [B.valid.1.t2_t2]
      exact (B.M.toMap.alignCycleToSide_sameFaceSide_iff (B.Γ iM) B.fOut _ _).mp
        (B.M.toMap.alignCycleToSide_on_side B.valid.1 B.sphere (B.Γ_cyc iM) B.fOut _ (List.getElem_mem _))
    exact (l107IdxFin_val_of_mem (B.l107Peel1Kept_pos m hm1) hbm).symm
  have hM₁_valid : (B.l107Peel1Map m hm1).IsValid :=
    iso₁.isValid_iff.mp (NodeMap.splitSide_isValid B.valid B.sphere (B.Γ_cyc iM))
  have hM₁_sphere : (B.l107Peel1Map m hm1).eulerChar = 2 :=
    iso₁.eulerChar_eq.symm.trans (NodeMap.splitSide_eulerChar_eq_two B.valid B.sphere (B.Γ_cyc iM))
  have hM₁_lt : ∀ v, (B.l107Peel1Map m hm1).IsNode v → v < G.n := fun v hv => by
    obtain ⟨w, hlw⟩ := (iso₁.isNode_iff v).mp hv
    exact B.nodes_lt v ⟨B.M.toMap.splitOut B.valid.1 B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut w, hlw⟩
  have hlab₁_otn : ∀ z : Fin B.M.F, B.outM m z ∨ B.M.OnCycle (B.Γ iM) z →
      (B.l107Peel1Map m hm1).lab (otn₁ z) = B.M.lab z := fun z hz => by
    have hz' : onChosenSide B.M.toMap (B.Γ iM) B.fOut z ∨ B.M.OnCycle (B.Γ iM) z :=
      hz.imp (hout z).mp id
    have h1 := iso₁.map_lab (B.M.toMap.splitIn B.valid.1 B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut z hz')
    have h2 := hiso₁_in z hz'
    have h3 : (B.M.splitSide B.valid B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut).lab
        (B.M.toMap.splitIn B.valid.1 B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut z hz') = B.M.lab z :=
      congrArg B.M.lab (Map.splitOut_splitIn ..)
    exact (congrArg (B.l107Peel1Map m hm1).lab h2.symm).trans (h1.trans h3)
  obtain ⟨cm0, hcm0_or, hcm0_in, hcm0_mbout⟩ :=
    Map.splitSide_bdry_mirror_flag B.valid.1 B.sphere (B.Γ_cyc iM) B.fOut
  have lift1 : ∀ (k : Fin (3 * n + 2)), iM < k →
      let Γ₁ := (B.Γ k).map otn₁
      (B.l107Peel1Map m hm1).IsCycle Γ₁ ∧
      (Γ₁.map (B.l107Peel1Map m hm1).lab = (B.Γ k).map B.M.lab) ∧
      (∀ z : Fin B.M.F, B.outM m z ∨ B.M.OnCycle (B.Γ iM) z →
        ((B.l107Peel1Map m hm1).OnCycle Γ₁ (otn₁ z) ↔ B.M.OnCycle (B.Γ k) z)) ∧
      (∀ a b : Fin B.M.F, B.outM m a → B.outM m b →
        ((B.l107Peel1Map m hm1).SameFaceSide Γ₁ (otn₁ a) (otn₁ b) ↔ B.M.SameFaceSide (B.Γ k) a b)) ∧
      (∀ z : Fin B.M.F, B.outM m z →
        ((B.l107Peel1Map m hm1).SameFaceSide Γ₁ (B.l107Peel1Bdry m hm1) (otn₁ z) ↔
          B.M.SameFaceSide (B.Γ k) B.fOpen z)) := by
    intro k hk Γ₁
    have hkin : ∀ c ∈ B.Γ k, onChosenSide B.M.toMap (B.Γ iM) B.fOut c ∧
        onChosenSide B.M.toMap (B.Γ iM) B.fOut (B.M.t2 c) := fun c hc => B.out_t2 hk hc
    let Γ_s : List (Fin (B.M.splitSide B.valid B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut).F) :=
      (B.Γ k).pmap (fun c hc => B.M.toMap.splitIn B.valid.1 B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut c (Or.inl (hkin c hc).1))
        (fun _ h => h)
    have hlen_s : Γ_s.length = (B.Γ k).length := List.length_pmap
    have hΓ₁_eq : Γ₁ = Γ_s.map iso₁.equiv := by
      apply List.ext_getElem (by simp [Γ₁, hlen_s])
      intro idx h1 h2
      have hidx : idx < (B.Γ k).length := by simpa [Γ₁] using h1
      have hL : Γ₁[idx]'h1 = otn₁ ((B.Γ k)[idx]'hidx) := List.getElem_map _
      have hR1 : (Γ_s.map iso₁.equiv)[idx]'h2 = iso₁.equiv (Γ_s[idx]'(hlen_s.symm ▸ hidx)) := List.getElem_map _
      have hR2 : Γ_s[idx]'(hlen_s.symm ▸ hidx) =
          B.M.toMap.splitIn B.valid.1 B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut
            ((B.Γ k)[idx]'hidx) (Or.inl (hkin _ (List.getElem_mem hidx)).1) := List.getElem_pmap ..
      rw [hL, hR1, hR2, hiso₁_in]
    obtain ⟨hcyc_s, hlab_s, hon_s, hsfs_s, hbdry_s⟩ :=
      NodeMap.splitSide_liftCycle_props B.valid B.sphere (B.Γ_cyc iM) (B.Γ_cyc k) hkin
    have hcyc₁ : (B.l107Peel1Map m hm1).IsCycle Γ₁ := hΓ₁_eq ▸ iso₁.isCycle_iff.mpr hcyc_s
    have hlab₁ : Γ₁.map (B.l107Peel1Map m hm1).lab = (B.Γ k).map B.M.lab := by
      rw [hΓ₁_eq, List.map_map, ← hlab_s]
      exact List.map_congr_left fun x _ => iso₁.map_lab x
    have hon₁ : ∀ z, B.outM m z ∨ B.M.OnCycle (B.Γ iM) z →
        ((B.l107Peel1Map m hm1).OnCycle Γ₁ (otn₁ z) ↔ B.M.OnCycle (B.Γ k) z) := fun z hz => by
      rw [hΓ₁_eq, ← hiso₁_in z (hz.imp (hout z).mp id)]
      exact (iso₁.onCycle_iff _).trans ((hon_s _).trans (by rw [Map.splitOut_splitIn]))
    have hsfs₁ : ∀ a b, B.outM m a → B.outM m b →
        ((B.l107Peel1Map m hm1).SameFaceSide Γ₁ (otn₁ a) (otn₁ b) ↔ B.M.SameFaceSide (B.Γ k) a b) :=
      fun a b ha hb => by
        rw [hΓ₁_eq, ← hiso₁_in a (Or.inl ((hout a).mp ha)), ← hiso₁_in b (Or.inl ((hout b).mp hb))]
        exact (iso₁.sameFaceSide_iff _ _).trans (hsfs_s a b ((hout a).mp ha) ((hout b).mp hb))
    have hbdry_cm0 : (B.l107Peel1Map m hm1).SameFaceSide Γ₁ (B.l107Peel1Bdry m hm1) (otn₁ cm0) := by
      rw [hΓ₁_eq, ← hiso₁_bdry, ← hiso₁_in cm0 (Or.inl hcm0_in)]
      exact (iso₁.sameFaceSide_iff _ _).mpr (hbdry_s cm0 hcm0_in hcm0_mbout)
    have hcm0_open : B.M.SameFaceSide (B.Γ k) B.fOpen cm0 := by
      have h0 := B.trace_in hk (List.getElem_mem (B.Γ_cyc iM).1)
      rcases hcm0_or with rfl | rfl; exact h0.1.symm; exact h0.2.symm
    refine ⟨hcyc₁, hlab₁, hon₁, hsfs₁, fun z hz => ?_⟩
    calc (B.l107Peel1Map m hm1).SameFaceSide Γ₁ (B.l107Peel1Bdry m hm1) (otn₁ z)
        ↔ (B.l107Peel1Map m hm1).SameFaceSide Γ₁ (otn₁ cm0) (otn₁ z) :=
          ⟨fun h => Relation.EqvGen.trans _ (B.l107Peel1Bdry m hm1) _ hbdry_cm0.symm h,
           fun h => Relation.EqvGen.trans _ (otn₁ cm0) _ hbdry_cm0 h⟩
      _ ↔ B.M.SameFaceSide (B.Γ k) cm0 z := hsfs₁ cm0 z ((hout cm0).mpr hcm0_in) hz
      _ ↔ B.M.SameFaceSide (B.Γ k) B.fOpen z :=
          ⟨fun h => Relation.EqvGen.trans _ cm0 _ hcm0_open h,
           fun h => Relation.EqvGen.trans _ B.fOpen _ hcm0_open.symm h⟩
  let keep1 : List (Fin B.cells.length) :=
    (List.finRange B.cells.length).filter (fun k => decide (B.outM m (B.refs k).faceA))
  have hkeep1_nd : keep1.Nodup := (List.nodup_finRange _).filter _
  have hkeep1_mem : ∀ k : Fin B.cells.length, k ∈ keep1 ↔ B.outM m (B.refs k).faceA := fun k => by
    simp [keep1]
  let surfCells1 : List Cell :=
    keep1.map fun k => ⟨B.cells[k].ports, B.cells[k].verts, B.cells[k].edges, (otn₁ (B.refs k).faceA).1⟩
  have hlen1 : surfCells1.length = keep1.length := List.length_map _
  let orig1 (r : Fin surfCells1.length) : Fin B.cells.length := keep1[r.1]'(hlen1 ▸ r.2)
  have horig1_out : ∀ r : Fin surfCells1.length, B.outM m (B.refs (orig1 r)).faceA :=
    fun r => (hkeep1_mem _).mp (List.getElem_mem (hlen1 ▸ r.2))
  have horig1_inj : Function.Injective orig1 := fun a b h =>
    Fin.ext ((List.Nodup.getElem_inj_iff hkeep1_nd).mp h)
  have horig1_surj : ∀ k : Fin B.cells.length, B.outM m (B.refs k).faceA →
      ∃ r : Fin surfCells1.length, orig1 r = k := fun k hk => by
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((hkeep1_mem k).mpr hk)
    exact ⟨⟨idx, hlen1.symm ▸ hidx⟩, hget⟩
  have hsurf1_get : ∀ r : Fin surfCells1.length,
      surfCells1[r] = ⟨B.cells[orig1 r].ports, B.cells[orig1 r].verts, B.cells[orig1 r].edges,
        (otn₁ (B.refs (orig1 r)).faceA).1⟩ := fun r => by
    simp only [surfCells1, orig1, Fin.getElem_fin, List.getElem_map]
  let cellFace1 (r : Fin surfCells1.length) : Fin (B.l107Peel1Map m hm1).F := otn₁ (B.refs (orig1 r)).faceA
  let isRef1 (r : Fin surfCells1.length) : Bool := decide (B.outM m (B.refs (orig1 r)).faceB)
  let refs1 : ∀ r : Fin surfCells1.length, isRef1 r = true → CellRefinement (B.l107Peel1Map m hm1) surfCells1[r] :=
    fun r hr =>
      let hA := (hout _).mp (horig1_out r)
      let hB := (hout _).mp (decide_eq_true_eq.mp hr)
      (iso₁.mapCellRefinement ((B.refs (orig1 r)).splitSide B.valid B.sphere (B.Γ_cyc iM) hA hB)
        (cellFace1 r).1).cast (hsurf1_get r).symm
  have href1_faceA : ∀ r hr, (refs1 r hr).faceA = cellFace1 r := fun r hr => by
    dsimp only [refs1, cellFace1]
    rw [CellRefinement.cast_faceA, L107NodeMapIso.mapCellRefinement_faceA, CellRefinement.splitSide_faceA, hiso₁_in]
  have href1_faceB : ∀ r hr, (refs1 r hr).faceB = otn₁ (B.refs (orig1 r)).faceB := fun r hr => by
    dsimp only [refs1]
    rw [CellRefinement.cast_faceB, L107NodeMapIso.mapCellRefinement_faceB, CellRefinement.splitSide_faceB, hiso₁_in]
  have href1_chord : ∀ r hr a (_ha : a ∈ B.cells[orig1 r].ports) b (_hb : b ∈ B.cells[orig1 r].ports) (_hab : a ≠ b),
      (refs1 r hr).chord a b = otn₁ ((B.refs (orig1 r)).chord a b) := fun r hr a ha b hb hab => by
    dsimp only [refs1]
    rw [CellRefinement.cast_chord, L107NodeMapIso.mapCellRefinement_chord,
        CellRefinement.splitSide_chord B.valid B.sphere (B.Γ_cyc iM) _ _ _ ha hb hab, hiso₁_in]
  have hM₁_sf_in : ∀ a b : Fin B.M.F, B.outM m a → B.outM m b →
      ((B.l107Peel1Map m hm1).SameFace (otn₁ a) (otn₁ b) ↔ B.M.SameFace a b) := fun a b ha hb => by
    rw [← hiso₁_in a (Or.inl ((hout a).mp ha)), ← hiso₁_in b (Or.inl ((hout b).mp hb))]
    constructor
    · intro h
      have hsf := (Map.splitSide_sameFace_inSide B.valid.1 B.sphere (B.Γ_cyc iM)
        (by rw [Map.splitOut_splitIn]; exact (hout a).mp ha)).mp (iso₁.toIso.sameFace_iff.mpr h)
      rwa [Map.splitOut_splitIn, Map.splitOut_splitIn] at hsf
    · intro h
      apply iso₁.toIso.sameFace_iff.mp
      refine (Map.splitSide_sameFace_inSide B.valid.1 B.sphere (B.Γ_cyc iM)
        (by rw [Map.splitOut_splitIn]; exact (hout a).mp ha)).mpr ?_
      rwa [Map.splitOut_splitIn, Map.splitOut_splitIn]
  have hM₁_ne_fm : ∀ a : Fin B.M.F, B.outM m a →
      ¬ (B.l107Peel1Map m hm1).SameFace (otn₁ a) (B.l107Peel1Bdry m hm1) := fun a ha h => by
    rw [← hiso₁_in a (Or.inl ((hout a).mp ha)), ← hiso₁_bdry] at h
    have hnot := (Map.splitSide_bdryFace_iff B.valid.1 B.sphere (B.Γ_cyc iM) _).mp
      (iso₁.toIso.sameFace_iff.mpr h).symm
    rw [Map.splitOut_splitIn] at hnot; exact hnot ((hout a).mp ha)
  refine ⟨{
    iso₁ := iso₁
    hiso₁_in := hiso₁_in
    hiso₁_bdry := hiso₁_bdry
    hM₁_valid := hM₁_valid
    hM₁_sphere := hM₁_sphere
    hM₁_lt := hM₁_lt
    hlab₁_otn := hlab₁_otn
    lift1 := lift1
    surfCells1 := surfCells1
    orig1 := orig1
    cellFace1 := cellFace1
    isRef1 := isRef1
    refs1 := refs1
    horig1_out := horig1_out
    horig1_inj := horig1_inj
    horig1_surj := horig1_surj
    hsurf1_get := hsurf1_get
    hcellFace1_eq := fun _ => rfl
    hisRef1_iff := fun r => decide_eq_true_iff
    href1_faceA := href1_faceA
    href1_faceB := href1_faceB
    href1_chord := href1_chord
    hcell1_ord := fun c hc => by
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hc
      have hg := hsurf1_get ⟨r, hr⟩; simp only [Fin.getElem_fin] at hg
      have hp : (surfCells1[r]'hr).ports = B.cells[orig1 ⟨r, hr⟩].ports := by rw [hg]; rfl
      rw [hp]; exact B.cell_ord _ (List.getElem_mem (orig1 ⟨r, hr⟩).2)
    hcell1_nd := fun c hc => by
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hc
      have hg := hsurf1_get ⟨r, hr⟩; simp only [Fin.getElem_fin] at hg
      have hnd := B.cell_nd _ (List.getElem_mem (orig1 ⟨r, hr⟩).2)
      rw [hg]; exact hnd
    hcell1_bdry := fun r hr => by
      rw [hsurf1_get r]
      have hnotB : ¬ B.outM m (B.refs (orig1 r)).faceB := decide_eq_false_iff_not.mp hr
      have hA_in : onChosenSide B.M.toMap (B.Γ iM) B.fOut (B.refs (orig1 r)).faceA := (hout _).mp (horig1_out r)
      have h2 : B.cells[orig1 r].ports.length = 2 := by
        by_contra hne2; exact hnotB ((B.refs (orig1 r)).faceB_eq_of_ne_two hne2 ▸ horig1_out r)
      have happ_s := NodeMap.splitSide_cell_appearsAround B.valid B.sphere (B.Γ_cyc iM) (B.refs (orig1 r))
        (B.cell_ord _ (List.getElem_mem (orig1 r).2)) (B.cell_nd _ (List.getElem_mem (orig1 r).2)).1 hA_in
      refine ⟨h2, ?_⟩
      change (B.l107Peel1Map m hm1).AppearsAround (otn₁ (B.refs (orig1 r)).faceA) B.cells[orig1 r].ports
      rw [← hiso₁_in _ (Or.inl hA_in)]
      exact iso₁.appearsAround_iff.mpr happ_s
    hcell1_faces := fun r₁ r₂ hne => by
      have hkne : orig1 r₁ ≠ orig1 r₂ := fun h => hne (horig1_inj h)
      have hd := B.cell_faces _ _ hkne
      refine ⟨fun h => hd.1 ((hM₁_sf_in _ _ (horig1_out r₁) (horig1_out r₂)).mp h),
        fun h₁ h => hd.2.2.1 ((hM₁_sf_in _ _ (decide_eq_true_eq.mp h₁) (horig1_out r₂)).mp (href1_faceB r₁ h₁ ▸ h)),
        fun h₂ h => hd.2.1 ((hM₁_sf_in _ _ (horig1_out r₁) (decide_eq_true_eq.mp h₂)).mp (href1_faceB r₂ h₂ ▸ h)),
        fun h₁ h₂ h => hd.2.2.2 ((hM₁_sf_in _ _ (decide_eq_true_eq.mp h₁) (decide_eq_true_eq.mp h₂)).mp
          (href1_faceB r₁ h₁ ▸ href1_faceB r₂ h₂ ▸ h))⟩
    hcell1_ne_fm := fun r =>
      ⟨hM₁_ne_fm _ (horig1_out r), fun hr => href1_faceB r hr ▸ hM₁_ne_fm _ (decide_eq_true_eq.mp hr)⟩
    hcell1_chords := fun r₁ r₂ h₁ h₂ hne a ha b hb hab a' ha' b' hb' hab' hse => by
      have hkne : orig1 r₁ ≠ orig1 r₂ := fun h => hne (horig1_inj h)
      have ha1 : a ∈ B.cells[orig1 r₁].ports := by rwa [hsurf1_get r₁] at ha
      have hb1 : b ∈ B.cells[orig1 r₁].ports := by rwa [hsurf1_get r₁] at hb
      have ha2 : a' ∈ B.cells[orig1 r₂].ports := by rwa [hsurf1_get r₂] at ha'
      have hb2 : b' ∈ B.cells[orig1 r₂].ports := by rwa [hsurf1_get r₂] at hb'
      rw [href1_chord r₁ h₁ a ha1 b hb1 hab, href1_chord r₂ h₂ a' ha2 b' hb2 hab'] at hse
      have hch1_in : onChosenSide B.M.toMap (B.Γ iM) B.fOut ((B.refs (orig1 r₁)).chord a b) :=
        (Map.onChosenSide_of_sameFace ((B.refs (orig1 r₁)).chord_sameFace_faceA a ha1 b hb1 hab)).mpr
          ((hout _).mp (horig1_out r₁))
      have hch2_in : onChosenSide B.M.toMap (B.Γ iM) B.fOut ((B.refs (orig1 r₂)).chord a' b') :=
        (Map.onChosenSide_of_sameFace ((B.refs (orig1 r₂)).chord_sameFace_faceA a' ha2 b' hb2 hab')).mpr
          ((hout _).mp (horig1_out r₂))
      rw [← hiso₁_in _ (Or.inl hch1_in), ← hiso₁_in _ (Or.inl hch2_in)] at hse
      have hseM := (Map.splitSide_sameEdge_iff B.valid.1 B.sphere (B.Γ_cyc iM) _ _).mp
        (iso₁.toIso.sameEdge_iff.mpr hse)
      rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hseM
      exact B.cell_chords _ _ hkne a ha1 b hb1 hab a' ha2 b' hb2 hab' hseM
    hcell1_edges := fun c hc e he => by
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hc
      have hg := hsurf1_get ⟨r, hr⟩; simp only [Fin.getElem_fin] at hg
      rw [hg] at he ⊢; exact B.cell_edges _ (List.getElem_mem (orig1 ⟨r, hr⟩).2) e he
    hcell1_edisj := fun r₁ r₂ hne e he1 he2 => by
      rw [hsurf1_get r₁] at he1; rw [hsurf1_get r₂] at he2
      exact B.cell_edisj _ _ (fun h => hne (horig1_inj h)) e he1 he2
    hcell1_np := fun c hc v hv hn => by
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hc
      have hg := hsurf1_get ⟨r, hr⟩; simp only [Fin.getElem_fin] at hg
      obtain ⟨w, hlw⟩ := (iso₁.isNode_iff v).mp hn
      rw [hg] at hv ⊢
      exact B.cell_np _ (List.getElem_mem (orig1 ⟨r, hr⟩).2) v hv
        ⟨B.M.toMap.splitOut B.valid.1 B.sphere (B.Γ iM) (B.Γ_cyc iM) B.fOut w, hlw⟩
    hcell1_sh := fun r₁ r₂ hne v hv1 hv2 => by
      rw [hsurf1_get r₁] at hv1; rw [hsurf1_get r₂] at hv2
      have hkne : orig1 r₁ ≠ orig1 r₂ := fun h => hne (horig1_inj h)
      have hnM := B.cell_sh _ _ hkne v hv1 hv2
      have hvp := B.cell_np _ (List.getElem_mem (orig1 r₁).2) v hv1 hnM
      obtain ⟨w, hwf, hlw⟩ := (B.refs (orig1 r₁)).port_in_faceA v hvp
      have hwin : B.outM m w :=
        (hout w).mpr ((Map.onChosenSide_of_sameFace hwf).mpr ((hout _).mp (horig1_out r₁)))
      exact ⟨otn₁ w, (hlab₁_otn w (Or.inl hwin)).trans hlw⟩
  }⟩

end

end BandSphere

end MinorDecomp

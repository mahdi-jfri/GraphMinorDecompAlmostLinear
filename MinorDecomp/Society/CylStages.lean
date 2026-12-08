module

public import MinorDecomp.Society.CylMainParts
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Non-rural stages A1, A2, B1, B2 for Lemma 8.1 (`Cylinder`)

This file implements and verifies the first four non-rural pipeline stages of **Lemma 8.1
(`Cylinder`)** (`lem:promised-cylinder`) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026), together with
the opaque separation-logic assertions and bundled output records (`CylA2Out`, `CylB1Out`) passed
between stages:

1. `cylMainMissA1`: `LinkedBag` at `k = 6 * u + 16`, `cylRelabelSoc` (`G → G_π`), and
   `cylFitsComputeM` (`M = compactOrderBound m_rm k`).
2. `cylMainMissA2`: `cylCompactOnRelab` (`G_π → J` with `Lift_2` arrays), `cylEmitPadSociety`
   (`pad = 0`), and `Disk(J, Ω')` (guaranteed to miss, producing a 4-linked bag `B` of `(J, Ω')`).
3. `cylMainMissB1`: `cylRelabelSoc` (`J → J_σ` on `B`), `cylTorsoBuild` (`J_σ → T` with `Lift_1`
   arrays), and `cylEmitPadSociety` (`minSz = G.size`).
4. `cylMainMissB2`: `FindRim(3 * u + 7, 3 * (2 * k - 2 + M), S_pad)` and `cylRunExtRend`
   (producing a depth-`(3 * u + 7)` cylindrical rendition `R_T` of `(T, Ω_T)`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

lemma cylM_block_merge {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

lemma cylM_block_range {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    Assn.block a (b - a) * Assn.block b (c - b) = Assn.block a (c - a) := by
  rw [cylM_block_merge (by wr_omega)]
  exact congrArg (Assn.block a) (by wr_omega)

lemma cylM_free_split (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

lemma cylM_free_drop {a m r : ℕ} :
    Assn.free a (m + r) ≤ Assn.free a r * Assn.gc := by
  rw [Nat.add_comm, cylM_free_split]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc

lemma cylM_pt_le_block (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  simpa using Assn.list_le_block (a := a) (l := [v]) rfl

lemma cylM_society_split (a : ℕ) (S : Society) :
    Assn.list a S.encode =
      Assn.list a S.graph.encode * (a + S.graph.encode.length ↦ S.sites.length) *
      Assn.list (a + S.graph.encode.length + 1) S.sites := by
  simp only [Society.encode, encList, Assn.list_append, Assn.list_cons, mul_assoc]

lemma cylM_sites_length_le {S : Society} (hS : S.IsValid) :
    S.sites.length ≤ S.graph.n := by
  have hsub : S.sites.toFinset ⊆ Finset.range S.graph.n := fun v hv =>
    Finset.mem_range.mpr (hS.2.2 v (List.mem_toFinset.mp hv))
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hS.2.1, Finset.card_range] at hc
  exact hc

private lemma cylM_getLastD_mem {l : List ℕ} (h : l ≠ []) (d : ℕ) : l.getLastD d ∈ l := by
  induction l generalizing d with
  | nil => exact (h rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      change (y :: ys).getLastD x ∈ x :: y :: ys
      exact List.mem_cons_of_mem x (ih (List.cons_ne_nil y ys) x)

private lemma cylM_headD_mem {l : List ℕ} (h : l ≠ []) : l.headD 0 ∈ l := by
  cases l with
  | nil => exact (h rfl).elim
  | cons _ _ => simp

lemma cylM_hasProperCross_sites_ge_4 {S : Society} (_hS : S.IsValid)
    (hcross : S.HasProperCross) : 4 ≤ S.sites.length := by
  rcases hcross with ⟨P₁, P₂, ⟨hP1, _⟩, ⟨hP2, _⟩, hdisj, hne1, hne2, hf1, hl1, hf2, hl2, _⟩
  have h1f : P₁.first ∈ P₁.verts := cylM_headD_mem hP1.1
  have h1l : P₁.last ∈ P₁.verts := cylM_getLastD_mem hP1.1 0
  have h2f : P₂.first ∈ P₂.verts := cylM_headD_mem hP2.1
  have h2l : P₂.last ∈ P₂.verts := cylM_getLastD_mem hP2.1 0
  have h12ff : P₁.first ≠ P₂.first := fun h => hdisj _ h1f (h ▸ h2f)
  have h12fl : P₁.first ≠ P₂.last := fun h => hdisj _ h1f (h ▸ h2l)
  have h12lf : P₁.last ≠ P₂.first := fun h => hdisj _ h1l (h ▸ h2f)
  have h12ll : P₁.last ≠ P₂.last := fun h => hdisj _ h1l (h ▸ h2l)
  have hsub : ({P₁.first, P₁.last, P₂.first, P₂.last} : Finset ℕ) ⊆ S.sites.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›
  have hcard : ({P₁.first, P₁.last, P₂.first, P₂.last} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton] <;> simp [hne1, hne2, h12ff, h12fl, h12lf, h12ll]
  have hle := Finset.card_le_card hsub
  have hto := List.toFinset_card_le S.sites
  wr_omega

lemma cylM_padLoops_zero (J : Graph) (Ω : List ℕ) : padLoops J Ω 0 = J := by
  cases J; simp [padLoops]

/-! ## Bundled output structures and opaque live-memory assertions -/

/-- Live memory allocated in `[hp0, hp3)` by `cylMainMissA1` (relabeled `(G_π, Ω')` + `(perm, inv)`). -/
def cylA1LiveAssn (hp0 hp1 hp3 : ℕ) (S : Society) (M_R : List ℕ) : Assn :=
  let n := S.graph.n
  let P := buildPermArr M_R n
  let Q := buildInvArr M_R n
  let π : ℕ → ℕ := fun x => P.getD x 0
  let spRel := cylRelabelSocSpace n S.graph.m S.sites.length
  Assn.block hp0 (hp1 - hp0) *
  Assn.list hp1 P *
  Assn.list (hp1 + n) Q *
  Assn.list (hp1 + n + n) (relabelGraph π S.graph).encode *
  Assn.list (hp1 + n + n + S.graph.encode.length) (encList (S.sites.map π)) *
  Assn.block (hp1 + spRel) (hp3 - (hp1 + spRel))

theorem cylA1Live_collapse {hp0 hp1 hp3 : ℕ} {S : Society} {M_R : List ℕ}
    (h1 : hp0 ≤ hp1)
    (h2 : hp1 + cylRelabelSocSpace S.graph.n S.graph.m S.sites.length ≤ hp3) :
    cylA1LiveAssn hp0 hp1 hp3 S M_R ≤ Assn.block hp0 (hp3 - hp0) := by
  unfold cylA1LiveAssn; dsimp only
  have hrel := cylRelabelSoc_collapse (dst := hp1) (G := S.graph) (Ω := S.sites) (M_R := M_R)
  calc _ = Assn.block hp0 (hp1 - hp0) *
            (Assn.list hp1 (buildPermArr M_R S.graph.n) *
             Assn.list (hp1 + S.graph.n) (buildInvArr M_R S.graph.n) *
             Assn.list (hp1 + S.graph.n + S.graph.n)
               (relabelGraph (fun x => (buildPermArr M_R S.graph.n).getD x 0) S.graph).encode *
             Assn.list (hp1 + S.graph.n + S.graph.n + S.graph.encode.length)
               (encList (S.sites.map fun x => (buildPermArr M_R S.graph.n).getD x 0))) *
            Assn.block (hp1 + cylRelabelSocSpace S.graph.n S.graph.m S.sites.length)
              (hp3 - (hp1 + cylRelabelSocSpace S.graph.n S.graph.m S.sites.length)) := by ac_rfl
    _ ≤ Assn.block hp0 (hp1 - hp0) *
            Assn.block hp1 (cylRelabelSocSpace S.graph.n S.graph.m S.sites.length) *
            Assn.block (hp1 + cylRelabelSocSpace S.graph.n S.graph.m S.sites.length)
              (hp3 - (hp1 + cylRelabelSocSpace S.graph.n S.graph.m S.sites.length)) :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hrel) le_rfl
    _ = Assn.block hp0 (hp3 - hp0) := by
          rw [cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega)]
          exact congrArg (Assn.block hp0) (by wr_omega)

/-- Opaque remainder of `cylA1LiveAssn` when `encList Ω1` is borrowed by Stage B1. -/
def cylA1LiveRest (hp0 hp1 hp3 : ℕ) (S : Society) (M_R : List ℕ) : Assn :=
  let n := S.graph.n
  let P := buildPermArr M_R n
  let Q := buildInvArr M_R n
  let π : ℕ → ℕ := fun x => P.getD x 0
  let spRel := cylRelabelSocSpace n S.graph.m S.sites.length
  Assn.block hp0 (hp1 - hp0) * Assn.list hp1 P * Assn.list (hp1 + n) Q *
  Assn.list (hp1 + n + n) (relabelGraph π S.graph).encode *
  Assn.block (hp1 + spRel) (hp3 - (hp1 + spRel))

theorem cylA1Live_extract_om1 (hp0 hp1 hp3 : ℕ) (S : Society) (M_R : List ℕ) :
    cylA1LiveAssn hp0 hp1 hp3 S M_R =
      cylA1LiveRest hp0 hp1 hp3 S M_R *
      Assn.list (hp1 + S.graph.n + S.graph.n + S.graph.encode.length)
        (encList (S.sites.map fun x => (buildPermArr M_R S.graph.n).getD x 0)) := by
  unfold cylA1LiveAssn cylA1LiveRest; dsimp only; ac_rfl

/-- Bundled pure output of Stage A2 (`cylMainMissA2`), avoiding 15-binder `⨆` blowup. -/
structure CylA2Out where
  hpComp : ℕ
  J : Graph
  numC : ℕ
  L : List ℕ
  N : ℕ → List ℕ
  H_rep : ℕ → Graph
  hBk : ℕ
  stPtr : ℕ
  ovjPtr : ℕ
  oejPtr : ℕ
  hpLoop0 : ℕ
  hpEnd : ℕ
  bPtr : ℕ
  B : Finset ℕ
  M_B : List ℕ

/-- Pure validity predicate on `CylA2Out` produced by Stage A2. -/
def CylA2Out.Valid (m_rm : ℕ → ℕ) (u : ℕ) (S : Society) (M_R : List ℕ) (hp v : ℕ) (o : CylA2Out) : Prop :=
  let k := cylK u
  let M := cylM m_rm u
  let π : ℕ → ℕ := fun x => (buildPermArr M_R S.graph.n).getD x 0
  let G1 := relabelGraph π S.graph
  let Ω1 := S.sites.map π
  let nR := buildPermCount M_R S.graph.n
  CylCompactProps m_rm k M nR G1 Ω1 o.J o.numC o.L o.N o.H_rep ∧
  o.J.n ≤ G1.n + G1.n * (M * M) ∧ o.J.m ≤ G1.m + G1.n * (M * M) ∧
  hp + 10 ≤ o.hBk ∧ o.hBk ≤ o.stPtr + 3 ∧ o.stPtr + 3 + o.J.encode.length ≤ o.ovjPtr ∧
  o.ovjPtr + (G1.n + G1.n * (M * M)) = o.oejPtr ∧
  o.oejPtr + (G1.m + G1.n * (M * M)) = o.hpLoop0 ∧ o.hpLoop0 ≤ o.hpEnd ∧
  o.hpComp = o.hpEnd + (1 + o.numC + start o.N o.numC) + G1.n + G1.m + o.J.m ∧
  o.hpComp ≤ o.bPtr ∧ o.bPtr + o.J.n ≤ v ∧
  o.M_B.length = o.J.n ∧ Wram.markSet o.M_B = (o.B : Set ℕ) ∧
  DiskBagGuarantees ⟨o.J, Ω1⟩ o.B ∧ (Society.mk o.J Ω1).HasProperCross

/-- Live memory allocated in `[hp3, hp4)` by `cylMainMissA2`. -/
def cylA2LiveAssn (hp3 hp4 g1Ptr om1Ptr : ℕ) (G1 : Graph) (nR M : ℕ) (o : CylA2Out) : Assn :=
  let C_R := Wram.inducedGraph G1 (cylPrefixMarks nR G1.n)
  let origE := Wram.inducedOrigE G1 (cylPrefixMarks nR G1.n)
  let capV := G1.n + G1.n * (M * M)
  let capE := G1.m + G1.n * (M * M)
  let pLen := 1 + o.numC + start o.N o.numC
  let ptrs : LiftPtrs := ⟨g1Ptr, o.stPtr + 3, om1Ptr, o.hpEnd, o.hpEnd + pLen, o.ovjPtr,
    o.hpEnd + pLen + G1.n, o.oejPtr, o.hpEnd + pLen + G1.n + G1.m, 0⟩
  Assn.list hp3 ptrs.toList *
  cylCompactScrAssn (hp3 + 10) o.hBk o.stPtr o.J.encode.length o.ovjPtr capV o.J.n
    o.oejPtr capE o.J.m o.hpLoop0 o.hpEnd *
  Assn.list (o.stPtr + 3) o.J.encode *
  cylLiftLiveAssn o.hpEnd pLen G1.n G1.m o.ovjPtr o.oejPtr
    (cylPortsList o.numC o.N) (cylOwnerVG o.L o.numC) (cylOwnerVJ C_R.n o.numC o.N o.H_rep)
    (cylOwnerEG G1 o.L o.numC) (cylOwnerEJ C_R.m o.numC o.H_rep) (cylBaseJtoG origE o.J.m) *
  Assn.block o.hpComp (o.bPtr - o.hpComp) *
  Assn.list o.bPtr o.M_B *
  Assn.block (o.bPtr + o.J.n) (hp4 - (o.bPtr + o.J.n))

/-- Opaque remainder of `cylA2LiveAssn` when `J.encode` and `M_B` are borrowed by Stage B1. -/
def cylA2LiveRest (hp3 hp4 g1Ptr om1Ptr : ℕ) (G1 : Graph) (nR M : ℕ) (o : CylA2Out) : Assn :=
  let C_R := Wram.inducedGraph G1 (cylPrefixMarks nR G1.n)
  let origE := Wram.inducedOrigE G1 (cylPrefixMarks nR G1.n)
  let capV := G1.n + G1.n * (M * M)
  let capE := G1.m + G1.n * (M * M)
  let pLen := 1 + o.numC + start o.N o.numC
  let ptrs : LiftPtrs := ⟨g1Ptr, o.stPtr + 3, om1Ptr, o.hpEnd, o.hpEnd + pLen, o.ovjPtr,
    o.hpEnd + pLen + G1.n, o.oejPtr, o.hpEnd + pLen + G1.n + G1.m, 0⟩
  Assn.list hp3 ptrs.toList *
  cylCompactScrAssn (hp3 + 10) o.hBk o.stPtr o.J.encode.length o.ovjPtr capV o.J.n
    o.oejPtr capE o.J.m o.hpLoop0 o.hpEnd *
  cylLiftLiveAssn o.hpEnd pLen G1.n G1.m o.ovjPtr o.oejPtr
    (cylPortsList o.numC o.N) (cylOwnerVG o.L o.numC) (cylOwnerVJ C_R.n o.numC o.N o.H_rep)
    (cylOwnerEG G1 o.L o.numC) (cylOwnerEJ C_R.m o.numC o.H_rep) (cylBaseJtoG origE o.J.m) *
  Assn.block o.hpComp (o.bPtr - o.hpComp) *
  Assn.block (o.bPtr + o.J.n) (hp4 - (o.bPtr + o.J.n))

theorem cylA2Live_extract_JM (hp3 hp4 g1Ptr om1Ptr : ℕ) (G1 : Graph) (nR M : ℕ) (o : CylA2Out) :
    cylA2LiveAssn hp3 hp4 g1Ptr om1Ptr G1 nR M o =
      cylA2LiveRest hp3 hp4 g1Ptr om1Ptr G1 nR M o *
      Assn.list (o.stPtr + 3) o.J.encode * Assn.list o.bPtr o.M_B := by
  unfold cylA2LiveAssn cylA2LiveRest; dsimp only; ac_rfl

/-- Bundled pure output of Stage B1 (`cylMainMissB1`), avoiding 11-binder `⨆` blowup. -/
structure CylB1Out where
  hpT : ℕ
  T : Graph
  numC : ℕ
  L : List ℕ
  N : ℕ → List ℕ
  hBk : ℕ

/-- Pure validity predicate on `CylB1Out` produced by Stage B1. -/
def CylB1Out.Valid (gSz : ℕ) (J : Graph) (Ω1 M_B : List ℕ) (hp v : ℕ) (o : CylB1Out) : Prop :=
  let σ : ℕ → ℕ := fun x => (buildPermArr M_B J.n).getD x 0
  let J2 := relabelGraph σ J
  let Ω2 := Ω1.map σ
  let nB := buildPermCount M_B J.n
  let pad := cylPadCount o.T gSz
  let hdr2Ptr := hp + cylRelabelSocSpace J.n J.m Ω1.length
  CylTorsoProps nB J2 Ω2 o.T o.numC o.L o.N ∧
  o.T.m ≤ J.m + 9 * J.n ∧
  hdr2Ptr + 10 ≤ o.hBk ∧
  o.hpT = o.hBk + 5 + ((J.m + 9 * J.n) + (J.m + 9 * J.n)) + nB + (J.m + 9 * J.n) +
    (1 + o.numC + start o.N o.numC) + J.n + J.m + o.T.m ∧
  v = o.hpT + (Society.mk (padLoops o.T Ω2 pad) Ω2).encode.length

/-- Live memory allocated in `[hp4, hpB1)` by `cylMainMissB1`. -/
def cylB1LiveAssn (hp4 : ℕ) (J : Graph) (Ω1 M_B : List ℕ) (nB pad : ℕ) (o : CylB1Out) : Assn :=
  let P2 := buildPermArr M_B J.n
  let Q2 := buildInvArr M_B J.n
  let σ : ℕ → ℕ := fun x => P2.getD x 0
  let J2 := relabelGraph σ J
  let Ω2 := Ω1.map σ
  let j2Ptr := hp4 + J.n + J.n
  let om2Ptr := j2Ptr + J.encode.length
  let hdr2Ptr := hp4 + cylRelabelSocSpace J.n J.m Ω1.length
  let C_B := Wram.inducedGraph J2 (cylPrefixMarks nB J2.n)
  let origE := Wram.inducedOrigE J2 (cylPrefixMarks nB J2.n)
  let capE := J2.m + 9 * J2.n
  let ovjPtr := o.hBk + 5 + (capE + capE)
  let oejPtr := ovjPtr + C_B.n
  let hpEnd := oejPtr + capE
  let pLen := 1 + o.numC + start o.N o.numC
  let ptrs2 : LiftPtrs := ⟨j2Ptr, o.hBk + 3, om2Ptr, hpEnd, hpEnd + pLen, ovjPtr,
    hpEnd + pLen + J2.n, oejPtr, hpEnd + pLen + J2.n + J2.m, 0⟩
  Assn.list hp4 P2 *
  Assn.list (hp4 + J.n) Q2 *
  Assn.list j2Ptr J2.encode *
  Assn.list om2Ptr (encList Ω2) *
  Assn.list hdr2Ptr ptrs2.toList *
  cylTorsoScrAssn (hdr2Ptr + 10) o.hBk o.hBk o.T.encode.length ovjPtr oejPtr capE o.T.m *
  Assn.list (o.hBk + 3) o.T.encode *
  cylLiftLiveAssn hpEnd pLen J2.n J2.m ovjPtr oejPtr
    (cylPortsList o.numC o.N) (cylOwnerVG o.L o.numC) (cylOwnerVJ C_B.n o.numC o.N (torsoRep o.N))
    (cylOwnerEG J2 o.L o.numC) (cylOwnerEJ C_B.m o.numC (torsoRep o.N)) (cylBaseJtoG origE o.T.m) *
  Assn.list o.hpT (Society.mk (padLoops o.T Ω2 pad) Ω2).encode

/-- Opaque remainder of `cylB1LiveAssn` when `T.encode`, `encList Ω2`, `hdr2Ptr`, `S_pad.encode`
are borrowed by Stage B2. -/
def cylB1LiveRest (hp4 : ℕ) (J : Graph) (Ω1 M_B : List ℕ) (nB : ℕ) (o : CylB1Out) : Assn :=
  let P2 := buildPermArr M_B J.n
  let Q2 := buildInvArr M_B J.n
  let σ : ℕ → ℕ := fun x => P2.getD x 0
  let J2 := relabelGraph σ J
  let j2Ptr := hp4 + J.n + J.n
  let hdr2Ptr := hp4 + cylRelabelSocSpace J.n J.m Ω1.length
  let C_B := Wram.inducedGraph J2 (cylPrefixMarks nB J2.n)
  let origE := Wram.inducedOrigE J2 (cylPrefixMarks nB J2.n)
  let capE := J2.m + 9 * J2.n
  let ovjPtr := o.hBk + 5 + (capE + capE)
  let oejPtr := ovjPtr + C_B.n
  let hpEnd := oejPtr + capE
  let pLen := 1 + o.numC + start o.N o.numC
  Assn.list hp4 P2 * Assn.list (hp4 + J.n) Q2 * Assn.list j2Ptr J2.encode *
  cylTorsoScrAssn (hdr2Ptr + 10) o.hBk o.hBk o.T.encode.length ovjPtr oejPtr capE o.T.m *
  cylLiftLiveAssn hpEnd pLen J2.n J2.m ovjPtr oejPtr
    (cylPortsList o.numC o.N) (cylOwnerVG o.L o.numC) (cylOwnerVJ C_B.n o.numC o.N (torsoRep o.N))
    (cylOwnerEG J2 o.L o.numC) (cylOwnerEJ C_B.m o.numC (torsoRep o.N)) (cylBaseJtoG origE o.T.m)

theorem cylB1Live_extract_B2 (hp4 : ℕ) (J : Graph) (Ω1 M_B : List ℕ) (nB pad : ℕ) (o : CylB1Out) :
    let P2 := buildPermArr M_B J.n
    let σ : ℕ → ℕ := fun x => P2.getD x 0
    let J2 := relabelGraph σ J
    let Ω2 := Ω1.map σ
    let j2Ptr := hp4 + J.n + J.n
    let om2Ptr := j2Ptr + J.encode.length
    let hdr2Ptr := hp4 + cylRelabelSocSpace J.n J.m Ω1.length
    let C_B := Wram.inducedGraph J2 (cylPrefixMarks nB J2.n)
    let capE := J2.m + 9 * J2.n
    let ovjPtr := o.hBk + 5 + (capE + capE)
    let oejPtr := ovjPtr + C_B.n
    let hpEnd := oejPtr + capE
    let pLen := 1 + o.numC + start o.N o.numC
    cylB1LiveAssn hp4 J Ω1 M_B nB pad o =
      cylB1LiveRest hp4 J Ω1 M_B nB o *
      Assn.list (o.hBk + 3) o.T.encode *
      Assn.list om2Ptr (encList Ω2) *
      Assn.list hdr2Ptr [j2Ptr, o.hBk + 3, om2Ptr, hpEnd, hpEnd + pLen, ovjPtr,
        hpEnd + pLen + J2.n, oejPtr, hpEnd + pLen + J2.n + J2.m, 0] *
      Assn.list o.hpT (Society.mk (padLoops o.T Ω2 pad) Ω2).encode := by
  unfold cylB1LiveAssn cylB1LiveRest LiftPtrs.toList; dsimp only; ac_rfl

/-! ## Section 1: `cylMainMissA1` — `LinkedBag` + `cylRelabelSoc(G)` + `cylFitsComputeM` -/

/-- Stage A1 of the MISS branch: find a `(6*u+16)`-linked bag `R` of `(G, Ω)`, relabel `(G, Ω)`
to `(G_π, Ω')` with `R ↦ range nR`, and compute `M = compactOrderBound m_rm (6*u+16)`. -/
wram_def cylMainMissA1 (lbP relSocP compMP : ℕ) (u, a, omLen, infoPtr, hp) {
  gN := mem[a]
  gM := mem[a + 1]
  omPtr := a + 2 + gM + gM + 1
  k := 6 * u + 16
  hp1 := lbP(k, a, omPtr, omLen, hp)
  mPtr := mem[hp]
  nR := relSocP(a, omPtr, omLen, mPtr, hp1)
  inv1Ptr := hp1 + gN
  g1Ptr := inv1Ptr + gN
  om1Ptr := g1Ptr + 2 + gM + gM
  hp2 := om1Ptr + 1 + omLen
  hp3 := compMP(k, hp2)
  mVal := mem[hp2]
  mem[infoPtr] := inv1Ptr
  mem[infoPtr + 3] := om1Ptr
  mem[infoPtr + 4] := mVal
  mem[infoPtr + 9] := nR
  return hp3
}

def cylMissA1Space (C_lean : ℕ → ℕ) (C'_lean : ℕ) (T_m : ℕ → ℕ) (u : ℕ) (S : Society) : ℕ :=
  linkedBagTimeConst C_lean C'_lean (cylK u) * (S.size + 1) +
  cylRelabelSocSpace S.graph.n S.graph.m S.sites.length +
  (1 + sumBoundCost T_m (cylK u))

def cylMissA1Cost (C_lean : ℕ → ℕ) (C'_lean : ℕ) (T_m : ℕ → ℕ) (u : ℕ) (S : Society) : ℕ :=
  linkedBagTimeConst C_lean C'_lean (cylK u) * (S.size + 1) +
  cylRelabelSocCost S.graph.n S.graph.m S.sites.length +
  sumBoundCost T_m (cylK u) + 80 * cylK u + 600

def cylMainMissA1Spec (w : ℕ) (C_lean : ℕ → ℕ) (C'_lean : ℕ) (m_rm T_m : ℕ → ℕ) :
    Spec (ℕ × Society × ℕ) where
  pre := fun (u, S, r) args => ⨆ (a : ℕ) (infoPtr : ℕ) (hp : ℕ) (i0 : ℕ) (i3 : ℕ) (i4 : ℕ) (i9 : ℕ),
    let sp := cylMissA1Space C_lean C'_lean T_m u S
    ⌜args = [u, a, S.sites.length, infoPtr, hp] ∧
      4 ≤ u ∧ S.IsValid ∧
      compactOrderBound m_rm (cylK u) < 2 ^ w ∧
      2 * cylK u < 2 ^ w ∧ 3 < 2 ^ w ∧
      a + S.encode.length < 2 ^ w ∧
      infoPtr + 10 < 2 ^ w ∧
      hp + sp + r < 2 ^ w⌝ *
    Assn.list a S.encode *
    (infoPtr ↦ i0) * (infoPtr + 3 ↦ i3) * (infoPtr + 4 ↦ i4) * (infoPtr + 9 ↦ i9) *
    Assn.free hp (sp + r) *
    $ (cylMissA1Cost C_lean C'_lean T_m u S : ℤ)
  post := fun (u, S, r) args v =>
    ⨆ (a : ℕ) (infoPtr : ℕ) (hp : ℕ) (hp1 : ℕ) (R : Finset ℕ) (M_R : List ℕ),
    let spRel := cylRelabelSocSpace S.graph.n S.graph.m S.sites.length
    let inv1Ptr := hp1 + S.graph.n
    let om1Ptr := inv1Ptr + S.graph.n + S.graph.encode.length
    ⌜args = [u, a, S.sites.length, infoPtr, hp] ∧
      hp ≤ hp1 ∧ hp1 + spRel ≤ v ∧
      v ≤ hp + cylMissA1Space C_lean C'_lean T_m u S ∧
      M_R.length = S.graph.n ∧ Wram.markSet M_R = (R : Set ℕ) ∧
      IsLinkedBag S.graph S.sites.toFinset R (cylK u)⌝ *
    Assn.list a S.encode *
    (infoPtr ↦ inv1Ptr) * (infoPtr + 3 ↦ om1Ptr) *
    (infoPtr + 4 ↦ cylM m_rm u) * (infoPtr + 9 ↦ buildPermCount M_R S.graph.n) *
    cylA1LiveAssn hp hp1 v S M_R *
    Assn.free v r

section
attribute [local irreducible] cylA1LiveAssn compactOrderBound sumBoundCost linkedBagTimeConst

private lemma cylA1_blk_lb {hp mPtr hp1 n : ℕ} {M : List ℕ}
    (h1 : hp + 2 ≤ mPtr) (h2 : mPtr + n ≤ hp1) (hMlen : M.length = n) :
    (hp ↦ mPtr) * (hp + 1 ↦ n) *
    Assn.block (hp + 2) (mPtr - (hp + 2)) * Assn.list mPtr M *
    Assn.block (mPtr + n) (hp1 - (mPtr + n)) ≤ Assn.block hp (hp1 - hp) := by
  calc _ ≤ Assn.block hp 1 * Assn.block (hp + 1) 1 *
            Assn.block (hp + 2) (mPtr - (hp + 2)) * Assn.block mPtr n *
            Assn.block (mPtr + n) (hp1 - (mPtr + n)) :=
          Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le
              (Assn.mul_le_mul_of_le
                (Assn.mul_le_mul_of_le (cylM_pt_le_block hp _) (cylM_pt_le_block (hp + 1) _))
                le_rfl)
              (Assn.list_le_block hMlen))
            le_rfl
    _ = Assn.block hp (hp1 - hp) := by
        rw [cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega),
          cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega)]
        exact congrArg (Assn.block hp) (by wr_omega)

theorem cylMainMissA1_meets {w C'_lean : ℕ} {C_lean m_rm T_m : ℕ → ℕ}
    {p : Program} {f lbP relSocP compMP : ℕ}
    (hp_proc : p.procs[f]? = some (cylMainMissA1 lbP relSocP compMP))
    (hlb : Meets w p lbP (linkedBagSpec w (linkedBagTimeConst C_lean C'_lean)))
    (hrel : Meets w p relSocP (cylRelabelSocSpec w))
    (hcompM : Meets w p compMP (cylFitsComputeMSpec w m_rm T_m)) :
    Meets w p f (cylMainMissA1Spec w C_lean C'_lean m_rm T_m) := by
  sep_enter ⟨u, S, r⟩ with hu hS hMlt h2kW hw3 haFit hinfoFit hhpFit
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylMainMissA1Spec w C_lean C'_lean m_rm T_m).post (u, S, r)
        [u, a, S.sites.length, infoPtr, hp] o.value) = postFn
  wr_set k := cylK u
  wr_set tLb := linkedBagTimeConst C_lean C'_lean k * (S.graph.size + 1)
  wr_set spRel := cylRelabelSocSpace S.graph.n S.graph.m S.sites.length
  wr_set spM := 1 + sumBoundCost T_m k
  have hGenc : S.graph.encode.length = 2 + 2 * S.graph.m := graph_encode_length S.graph
  have hSenc : S.encode.length = S.graph.encode.length + 1 + S.sites.length := by
    simp [Society.encode, encList]; wr_omega
  have hspRel_def : spRel = S.graph.n + S.graph.n + S.graph.encode.length + (1 + S.sites.length) := by
    unfold spRel cylRelabelSocSpace; rw [hGenc]
  have hsp1 : cylMissA1Space C_lean C'_lean T_m u S + r = tLb + (spRel + (spM + r)) := by
    unfold cylMissA1Space; dsimp only [tLb, spRel, spM, k]
    change linkedBagTimeConst C_lean C'_lean (cylK u) * (S.graph.size + 1) +
        cylRelabelSocSpace S.graph.n S.graph.m S.sites.length + (1 + sumBoundCost T_m (cylK u)) + r = _
    ring
  have hhpFit' : hp + tLb + spRel + spM + r < 2 ^ w := by
    have h1 : hp + (cylMissA1Space C_lean C'_lean T_m u S + r) < 2 ^ w := by wr_omega
    rw [hsp1] at h1; wr_omega
  have h6u_lt : 6 * u + 16 < 2 ^ w := by unfold k cylK at h2kW; wr_omega
  sep_apply cylM_society_split a S
  sep_apply Wram.list_encode_eq a S.graph
  sep_step; sep_step -- gN, gM
  subst hgN hgM
  sep_apply (Wram.list_encode_eq a S.graph).symm
  sep_step -- omPtr
  have homPtr_eq : omPtr = a + S.graph.encode.length + 1 := by wr_omega
  subst homPtr_eq
  sep_step -- k := 6 * u + 16
  have hk_eq : k_1 = k := by unfold k cylK; wr_omega
  subst hk_eq
  sep_apply (congrArg (Assn.free hp) hsp1)
  have hk1 : 1 ≤ k := by unfold k cylK; wr_omega
  have hGvalid : S.graph.IsValid := hS.1
  have hΩnd : S.sites.Nodup := hS.2.1
  have hΩlt : ∀ v ∈ S.sites, v < S.graph.n := hS.2.2
  sep_step from (k, S.graph, S.sites, spRel + (spM + r))
    with hmPtr_lo hmPtr_hi hhp1_hi hMlen hMset hLinked -- hp1 := lbP(...)
  sep_step -- mPtr := mem[hp]
  sep_apply cylM_free_split hp1 spRel (spM + r)
  sep_step from (S.graph, S.sites, M) -- nR := relSocP(...)
  have hnR_lt : nR < 2 ^ w := by
    have : nR ≤ S.graph.n := by rw [hnR]; exact (buildPerm_isVertPerm M S.graph.n).2.2.1
    wr_omega
  sep_apply cylA1_blk_lb hmPtr_lo hmPtr_hi hMlen
  sep_step; sep_step; sep_step; sep_step -- inv1Ptr, g1Ptr, om1Ptr, hp2
  have hhp2_eq : hp2 = hp1 + spRel := by wr_omega
  subst hhp2_eq
  have hinv1_lt : inv1Ptr < 2 ^ w := by wr_omega
  have hg1_lt : g1Ptr < 2 ^ w := by wr_omega
  have hom1_lt : om1Ptr < 2 ^ w := by wr_omega
  sep_step from (k, r) with hhp3_lo hhp3_hi -- hp3 := compMP(k, hp2)
  sep_step -- mVal := mem[hp2]
  have hblk_m : (hp1 + spRel ↦ compactOrderBound m_rm k) *
      Assn.block (hp1 + spRel + 1) (hp3 - (hp1 + spRel + 1)) ≤
      Assn.block (hp1 + spRel) (hp3 - (hp1 + spRel)) := by
    calc _ ≤ Assn.block (hp1 + spRel) 1 * Assn.block (hp1 + spRel + 1) (hp3 - (hp1 + spRel + 1)) :=
            Assn.mul_le_mul_of_le (cylM_pt_le_block _ _) le_rfl
      _ = Assn.block (hp1 + spRel) (hp3 - (hp1 + spRel)) := by
          rw [cylM_block_merge (by wr_omega)]; exact congrArg (Assn.block _) (by wr_omega)
  sep_apply hblk_m
  sep_apply (cylM_society_split a S).symm
  sep_apply (show Assn.block hp (hp1 - hp) *
      Assn.list hp1 (buildPermArr M S.graph.n) *
      Assn.list (hp1 + S.graph.n) (buildInvArr M S.graph.n) *
      Assn.list (hp1 + S.graph.n + S.graph.n)
        (relabelGraph (fun x => (buildPermArr M S.graph.n).getD x 0) S.graph).encode *
      Assn.list (hp1 + S.graph.n + S.graph.n + S.graph.encode.length)
        (encList (S.sites.map fun x => (buildPermArr M S.graph.n).getD x 0)) *
      Assn.block (hp1 + spRel) (hp3 - (hp1 + spRel)) = cylA1LiveAssn hp hp1 hp3 S M by
    unfold cylA1LiveAssn; rfl)
  sep_step; sep_step; sep_step; sep_step -- infoPtr[0, 3, 4, 9]
  sep_step -- return hp3
  subst hPost; dsimp only [cylMainMissA1Spec, cylM]
  sep_exists a, infoPtr, hp, hp1, R, M
  · have hcost_z : ((linkedBagTimeConst C_lean C'_lean k * (S.graph.size + 1) +
        cylRelabelSocCost S.graph.n S.graph.m S.sites.length +
        sumBoundCost T_m k + 80 * (6 * u + 16) + 600 : ℕ) : ℤ) ≤
        (cylMissA1Cost C_lean C'_lean T_m u S : ℤ) :=
      Int.ofNat_le.mpr (by unfold cylMissA1Cost; dsimp only [k]; rfl)
    have hcast_lb : ((linkedBagTimeConst C_lean C'_lean k * (S.graph.size + 1) : ℕ) : ℤ) =
        (linkedBagTimeConst C_lean C'_lean k : ℤ) * ((S.graph.size : ℤ) + 1) := by
      push_cast; rfl
    unfold cylRelabelSocCost at hcost_z ⊢
    push_cast at hcost_z ⊢
    wr_omega

end

/-! ## Section 2: `cylMainMissA2` — `cylCompactOnRelab` + `cylEmitPadSociety(0)` + `Disk(J, Ω')` -/

/-- Helper tail of Stage A2: emit `(J, Ω')` with zero loop padding, run `Disk(J, Ω')` (guaranteed
to miss on a non-rural society), read `bPtr`, and store `bPtr` in `infoPtr[5]`. -/
wram_def cylMainMissA2b (emitPadP diskP : ℕ) (jPtr, om1Ptr, infoPtr, hp2) {
  hp3 := emitPadP(jPtr, om1Ptr, 0, hp2)
  hp4 := diskP(hp2, hp3 - hp2, hp3)
  bPtr := mem[hp3 + 1]
  mem[infoPtr + 5] := bPtr
  return hp4
}

def cylMainMissA2bSpec (w C_disk : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (J, Ω1, r) args =>
    ⨆ (jPtr : ℕ) (om1Ptr : ℕ) (infoPtr : ℕ) (hp2 : ℕ) (i5 : ℕ),
    let S_J : Society := ⟨J, Ω1⟩
    let sp := S_J.encode.length + C_disk * (S_J.size + 1)
    ⌜args = [jPtr, om1Ptr, infoPtr, hp2] ∧
      S_J.IsValid ∧ 0 < Ω1.length ∧ S_J.HasProperCross ∧
      jPtr + J.encode.length < 2 ^ w ∧
      om1Ptr + (encList Ω1).length < 2 ^ w ∧
      infoPtr + 10 < 2 ^ w ∧
      J.size < 2 ^ w ∧ 1 < 2 ^ w ∧
      hp2 + sp + r < 2 ^ w⌝ *
    Assn.list jPtr J.encode *
    Assn.list om1Ptr (encList Ω1) *
    (infoPtr + 5 ↦ i5) *
    Assn.free hp2 (sp + r) *
    $ ((50 * J.m + 25 * Ω1.length + 220 + C_disk * (S_J.size + 1) + 200 : ℕ) : ℤ)
  post := fun (J, Ω1, r) args v =>
    ⨆ (jPtr : ℕ) (om1Ptr : ℕ) (infoPtr : ℕ) (hp2 : ℕ) (bPtr : ℕ) (B : Finset ℕ) (M_B : List ℕ),
    let S_J : Society := ⟨J, Ω1⟩
    ⌜args = [jPtr, om1Ptr, infoPtr, hp2] ∧
      hp2 ≤ bPtr ∧ bPtr + J.n ≤ v ∧
      v ≤ hp2 + S_J.encode.length + C_disk * (S_J.size + 1) ∧
      M_B.length = J.n ∧ Wram.markSet M_B = (B : Set ℕ) ∧
      DiskBagGuarantees S_J B⌝ *
    Assn.list jPtr J.encode *
    Assn.list om1Ptr (encList Ω1) *
    (infoPtr + 5 ↦ bPtr) *
    Assn.block hp2 (bPtr - hp2) *
    Assn.list bPtr M_B *
    Assn.block (bPtr + J.n) (v - (bPtr + J.n)) *
    Assn.free v r

/-- Stage A2 of the MISS branch: run augmented replacement `G_π → J`, then invoke
`cylMainMissA2b` to emit `(J, Ω')` and run `Disk(J, Ω')` (returning a 4-linked bag `B`). -/
wram_def cylMainMissA2 (compRelP a2bP : ℕ) (a, infoPtr, hp) {
  gN := mem[a]
  inv1Ptr := mem[infoPtr]
  g1Ptr := inv1Ptr + gN
  om1Ptr := mem[infoPtr + 3]
  mVal := mem[infoPtr + 4]
  nR := mem[infoPtr + 9]
  hdr1Ptr := hp
  hp1 := hp + 10
  m2 := mVal * mVal
  hp2 := compRelP(g1Ptr, om1Ptr, nR, m2, hdr1Ptr, hp1)
  jPtr := mem[hdr1Ptr + 1]
  hp4 := a2bP(jPtr, om1Ptr, infoPtr, hp2)
  mem[infoPtr + 1] := hdr1Ptr
  mem[infoPtr + 2] := jPtr
  return hp4
}

noncomputable def cylMissA2Space (C_disk : ℕ) (m_rm : ℕ → ℕ) (T_rm : ℕ × ℕ → ℕ → ℕ) (u N : ℕ) : ℕ :=
  let k := cylK u
  let M := cylM m_rm u
  10 + cylCompactOnRelabBudget m_rm T_rm k N + (2 * C_disk + 20) * (M * M + 1) * (N + 1)

noncomputable def cylMissA2Cost (C_disk : ℕ) (m_rm : ℕ → ℕ) (T_rm : ℕ × ℕ → ℕ → ℕ) (u N : ℕ) : ℕ :=
  let k := cylK u
  let M := cylM m_rm u
  cylCompactOnRelabBudget m_rm T_rm k N + (2 * C_disk + 300) * (M * M + 1) * (N + 1) + 600

def cylMainMissA2Spec (w C_disk : ℕ) (m_rm : ℕ → ℕ) (T_rm : ℕ × ℕ → ℕ → ℕ) :
    Spec (ℕ × Society × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (u, S, M_R, hp0, hp1, r) args =>
    ⨆ (a : ℕ) (infoPtr : ℕ) (hp : ℕ) (R : Finset ℕ) (i1 : ℕ) (i2 : ℕ) (i5 : ℕ),
    let sp := cylMissA2Space C_disk m_rm T_rm u S.size
    let spRel := cylRelabelSocSpace S.graph.n S.graph.m S.sites.length
    let inv1Ptr := hp1 + S.graph.n
    let om1Ptr := inv1Ptr + S.graph.n + S.graph.encode.length
    ⌜args = [a, infoPtr, hp] ∧
      4 ≤ u ∧ S.IsValid ∧ S.HasProperCross ∧
      M_R.length = S.graph.n ∧ Wram.markSet M_R = (R : Set ℕ) ∧
      IsLinkedBag S.graph S.sites.toFinset R (cylK u) ∧
      hp0 ≤ hp1 ∧ hp1 + spRel ≤ hp ∧
      a + S.encode.length < 2 ^ w ∧
      infoPtr + 10 < 2 ^ w ∧
      hp + sp + r < 2 ^ w⌝ *
    Assn.list a S.encode *
    (infoPtr ↦ inv1Ptr) * (infoPtr + 1 ↦ i1) * (infoPtr + 2 ↦ i2) *
    (infoPtr + 3 ↦ om1Ptr) * (infoPtr + 4 ↦ cylM m_rm u) * (infoPtr + 5 ↦ i5) *
    (infoPtr + 9 ↦ buildPermCount M_R S.graph.n) *
    cylA1LiveAssn hp0 hp1 hp S M_R *
    Assn.free hp (sp + r) *
    $ (cylMissA2Cost C_disk m_rm T_rm u S.size : ℤ)
  post := fun (u, S, M_R, hp0, hp1, r) args v =>
    ⨆ (a : ℕ) (infoPtr : ℕ) (hp : ℕ) (out : CylA2Out),
    let M := cylM m_rm u
    let π : ℕ → ℕ := fun x => (buildPermArr M_R S.graph.n).getD x 0
    let G1 := relabelGraph π S.graph
    let nR := buildPermCount M_R S.graph.n
    let inv1Ptr := hp1 + S.graph.n
    let g1Ptr := inv1Ptr + S.graph.n
    let om1Ptr := g1Ptr + S.graph.encode.length
    ⌜args = [a, infoPtr, hp] ∧
      out.Valid m_rm u S M_R hp v ∧
      v ≤ hp + cylMissA2Space C_disk m_rm T_rm u S.size⌝ *
    Assn.list a S.encode *
    (infoPtr ↦ inv1Ptr) * (infoPtr + 1 ↦ hp) * (infoPtr + 2 ↦ out.stPtr + 3) *
    (infoPtr + 3 ↦ om1Ptr) * (infoPtr + 4 ↦ M) * (infoPtr + 5 ↦ out.bPtr) *
    (infoPtr + 9 ↦ nR) *
    cylA1LiveAssn hp0 hp1 hp S M_R *
    cylA2LiveAssn hp v g1Ptr om1Ptr G1 nR M out *
    Assn.free v r

section
attribute [local irreducible] cylA1LiveAssn cylA2LiveAssn cylCompactScrAssn cylLiftLiveAssn
  compactOrderBound cylCompactOnRelabBudget cylRelabelSocSpace cylMissA2Space cylMissA2Cost

private lemma cylM_liftPtrs_toList_eq {a p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : ℕ} :
    Assn.list a (LiftPtrs.mk p0 p1 p2 p3 p4 p5 p6 p7 p8 p9).toList =
      Assn.list a [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9] := rfl

private lemma cylA2Live_pack (hp hp4 g1Ptr om1Ptr nR M : ℕ) (G1 : Graph)
    (hpComp : ℕ) (J : Graph) (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ) (H_rep : ℕ → Graph)
    (hBk stPtr ovjPtr oejPtr hpLoop0 hpEnd bPtr : ℕ) (B : Finset ℕ) (M_B : List ℕ) :
    Assn.list hp (LiftPtrs.mk g1Ptr (stPtr + 3) om1Ptr hpEnd
        (hpEnd + (1 + numC + start N numC)) ovjPtr
        (hpEnd + (1 + numC + start N numC) + G1.n) oejPtr
        (hpEnd + (1 + numC + start N numC) + G1.n + G1.m) 0).toList *
      cylCompactScrAssn (hp + 10) hBk stPtr J.encode.length ovjPtr
        (G1.n + G1.n * (M * M)) J.n oejPtr (G1.m + G1.n * (M * M)) J.m
        hpLoop0 hpEnd *
      Assn.list (stPtr + 3) J.encode *
      cylLiftLiveAssn hpEnd (1 + numC + start N numC) G1.n G1.m ovjPtr oejPtr
        (cylPortsList numC N) (cylOwnerVG L numC)
        (cylOwnerVJ (Wram.inducedGraph G1 (cylPrefixMarks nR G1.n)).n numC N H_rep)
        (cylOwnerEG G1 L numC)
        (cylOwnerEJ (Wram.inducedGraph G1 (cylPrefixMarks nR G1.n)).m numC H_rep)
        (cylBaseJtoG (Wram.inducedOrigE G1 (cylPrefixMarks nR G1.n)) J.m) *
      Assn.block hpComp (bPtr - hpComp) *
      Assn.list bPtr M_B *
      Assn.block (bPtr + J.n) (hp4 - (bPtr + J.n)) =
    cylA2LiveAssn hp hp4 g1Ptr om1Ptr G1 nR M
      ⟨hpComp, J, numC, L, N, H_rep, hBk, stPtr, ovjPtr, oejPtr, hpLoop0, hpEnd, bPtr, B, M_B⟩ := by
  unfold cylA2LiveAssn; rfl

private lemma cylA1Live_split (hp0 hp1 hp3 : ℕ) (S : Society) (M_R : List ℕ) :
    cylA1LiveAssn hp0 hp1 hp3 S M_R =
      Assn.block hp0 (hp1 - hp0) *
      Assn.list hp1 (buildPermArr M_R S.graph.n) *
      Assn.list (hp1 + S.graph.n) (buildInvArr M_R S.graph.n) *
      Assn.list (hp1 + S.graph.n + S.graph.n)
        (relabelGraph (fun x => (buildPermArr M_R S.graph.n).getD x 0) S.graph).encode *
      Assn.list (hp1 + S.graph.n + S.graph.n + S.graph.encode.length)
        (encList (S.sites.map fun x => (buildPermArr M_R S.graph.n).getD x 0)) *
      Assn.block (hp1 + cylRelabelSocSpace S.graph.n S.graph.m S.sites.length)
        (hp3 - (hp1 + cylRelabelSocSpace S.graph.n S.graph.m S.sites.length)) := by
  unfold cylA1LiveAssn; rfl

private lemma cylA2_disk_collapse {hp2 hp3 bPtr outPtr hp4 jN : ℕ} {S_J : Society} {M_B : List ℕ}
    (hhp3 : hp3 = hp2 + S_J.encode.length) (h1 : hp3 + 4 ≤ bPtr)
    (h2 : bPtr + M_B.length ≤ outPtr) (h3 : outPtr + (diskWords none).length ≤ hp4)
    (hMB : M_B.length = jN) :
    Assn.list hp2 S_J.encode *
    (hp3 ↦ diskFlag none) * (hp3 + 1 ↦ bPtr) * (hp3 + 2 ↦ outPtr) * (hp3 + 3 ↦ (diskWords none).length) *
    Assn.block (hp3 + 4) (bPtr - (hp3 + 4)) *
    Assn.block (bPtr + M_B.length) (outPtr - (bPtr + M_B.length)) *
    Assn.list outPtr (diskWords none) *
    Assn.block (outPtr + (diskWords none).length) (hp4 - (outPtr + (diskWords none).length)) ≤
    Assn.block hp2 (bPtr - hp2) * Assn.block (bPtr + jN) (hp4 - (bPtr + jN)) := by
  have hpre : Assn.list hp2 S_J.encode *
      (hp3 ↦ diskFlag none) * (hp3 + 1 ↦ bPtr) * (hp3 + 2 ↦ outPtr) * (hp3 + 3 ↦ (diskWords none).length) *
      Assn.block (hp3 + 4) (bPtr - (hp3 + 4)) ≤ Assn.block hp2 (bPtr - hp2) := by
    calc _ ≤ Assn.block hp2 S_J.encode.length *
              Assn.block hp3 1 * Assn.block (hp3 + 1) 1 * Assn.block (hp3 + 2) 1 * Assn.block (hp3 + 3) 1 *
              Assn.block (hp3 + 4) (bPtr - (hp3 + 4)) :=
            Assn.mul_le_mul_of_le
              (Assn.mul_le_mul_of_le
                (Assn.mul_le_mul_of_le
                  (Assn.mul_le_mul_of_le
                    (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (cylM_pt_le_block _ _))
                    (cylM_pt_le_block _ _))
                  (cylM_pt_le_block _ _))
                (cylM_pt_le_block _ _))
              le_rfl
      _ = Assn.block hp2 (bPtr - hp2) := by
          rw [cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega),
            cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega)]
          exact congrArg (Assn.block hp2) (by wr_omega)
  have hpost : Assn.block (bPtr + M_B.length) (outPtr - (bPtr + M_B.length)) *
      Assn.list outPtr (diskWords none) *
      Assn.block (outPtr + (diskWords none).length) (hp4 - (outPtr + (diskWords none).length)) ≤
      Assn.block (bPtr + jN) (hp4 - (bPtr + jN)) := by
    simp only [diskWords, Assn.list_nil, mul_one, List.length_nil, Nat.add_zero, hMB]
    exact le_of_eq (cylM_block_range (hMB ▸ h2) (by simpa [diskWords] using h3))
  calc _ = (Assn.list hp2 S_J.encode * (hp3 ↦ diskFlag none) * (hp3 + 1 ↦ bPtr) * (hp3 + 2 ↦ outPtr) *
              (hp3 + 3 ↦ (diskWords none).length) * Assn.block (hp3 + 4) (bPtr - (hp3 + 4))) *
            (Assn.block (bPtr + M_B.length) (outPtr - (bPtr + M_B.length)) *
              Assn.list outPtr (diskWords none) *
              Assn.block (outPtr + (diskWords none).length) (hp4 - (outPtr + (diskWords none).length))) := by ac_rfl
    _ ≤ _ := Assn.mul_le_mul_of_le hpre hpost

private lemma cylA2_tail_bounds {C_disk M : ℕ} {S : Society} {J : Graph} {Ω1 : List ℕ}
    (hM3 : 3 ≤ M) (hΩ_le : S.sites.length ≤ S.graph.n) (hΩ1len : Ω1.length = S.sites.length)
    (hJn : J.n ≤ S.graph.n + S.graph.n * M) (hJm : J.m ≤ S.graph.m + S.graph.n * (M * M)) :
    let Ttail := (2 * C_disk + 20) * (M * M + 1) * (S.size + 1)
    let S_J : Society := ⟨J, Ω1⟩
    J.size ≤ 2 * M * M * S.size ∧
    S_J.encode.length + C_disk * (S_J.size + 1) ≤ Ttail ∧
    J.size ≤ Ttail ∧
    50 * J.m + 25 * Ω1.length + 220 + C_disk * (S_J.size + 1) + 350 ≤
      (2 * C_disk + 300) * (M * M + 1) * (S.size + 1) + 600 := by
  intro Ttail S_J
  have hMM : 1 + M ≤ M * M := by have := Nat.mul_le_mul_right M hM3; wr_omega
  have h2MM : 2 * M * M = 2 * (M * M) := by ring
  have hJsz : J.size ≤ 2 * M * M * S.size := by
    have ha : S.graph.n * (1 + M + M * M) ≤ S.graph.n * (2 * M * M) :=
      Nat.mul_le_mul_left _ (by rw [h2MM]; wr_omega)
    have ha' : S.graph.n + S.graph.n * M + S.graph.n * (M * M) = S.graph.n * (1 + M + M * M) := by ring
    have hb : S.graph.m ≤ S.graph.m * (2 * M * M) := Nat.le_mul_of_pos_right _ (by rw [h2MM]; wr_omega)
    have hc : S.graph.n * (2 * M * M) + S.graph.m * (2 * M * M) = 2 * M * M * S.size := by
      change _ = 2 * M * M * (S.graph.n + S.graph.m); ring
    change J.n + J.m ≤ _; wr_omega
  have hMMN : M * M * S.size + 1 ≤ (M * M + 1) * (S.size + 1) := by
    have : (M * M + 1) * (S.size + 1) = M * M * S.size + M * M + S.size + 1 := by ring
    wr_omega
  have hN_le : S.size + 1 ≤ (M * M + 1) * (S.size + 1) := Nat.le_mul_of_pos_left _ (by wr_omega)
  have h2MMN : 2 * M * M * S.size = 2 * (M * M * S.size) := by ring
  have hJm_le : J.m ≤ 2 * (M * M * S.size) := by change J.n + J.m ≤ _ at hJsz; wr_omega
  have hSJ_enc : S_J.encode.length ≤ 10 * ((M * M + 1) * (S.size + 1)) := by
    simp only [S_J, Society.encode, List.length_append, graph_encode_length, encList, List.length_cons, hΩ1len]
    change S.graph.n + S.graph.m + 1 ≤ _ at hN_le; wr_omega
  have hDisk : C_disk * (S_J.size + 1) ≤ 2 * C_disk * (M * M + 1) * (S.size + 1) := by
    have h1 : S_J.size + 1 ≤ 2 * ((M * M + 1) * (S.size + 1)) := by
      change J.n + J.m + 1 ≤ _; change J.n + J.m ≤ _ at hJsz; wr_omega
    calc C_disk * (S_J.size + 1) ≤ C_disk * (2 * ((M * M + 1) * (S.size + 1))) := Nat.mul_le_mul_left _ h1
      _ = 2 * C_disk * (M * M + 1) * (S.size + 1) := by ring
  have hmul1 : Ttail = 2 * C_disk * (M * M + 1) * (S.size + 1) + 20 * ((M * M + 1) * (S.size + 1)) := by
    dsimp only [Ttail]; ring
  have hmul2 : (2 * C_disk + 300) * (M * M + 1) * (S.size + 1) =
      2 * C_disk * (M * M + 1) * (S.size + 1) + 300 * ((M * M + 1) * (S.size + 1)) := by ring
  have h1 : 1 ≤ (M * M + 1) * (S.size + 1) := Nat.mul_pos (by wr_omega) (Nat.succ_pos _)
  have hJsz_nm : J.n + J.m ≤ 2 * (M * M * S.size) := by change J.n + J.m ≤ _ at hJsz; wr_omega
  refine ⟨hJsz, by wr_omega, by change J.n + J.m ≤ _; wr_omega, ?_⟩
  change S.graph.n + S.graph.m + 1 ≤ _ at hN_le
  wr_omega

theorem cylMainMissA2b_meets {w C_disk : ℕ} {p : Program} {f emitPadP diskP : ℕ}
    (hp_proc : p.procs[f]? = some (cylMainMissA2b emitPadP diskP))
    (hemit : Meets w p emitPadP (cylEmitPadSocietySpec w))
    (hdisk : Meets w p diskP (diskSpec w C_disk)) :
    Meets w p f (cylMainMissA2bSpec w C_disk) := by
  sep_enter ⟨J, Ω1, r⟩ with hSJ hΩpos hJcross hjFit homFit hinfoFit hJsz_lt hw1 hhp2Fit
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylMainMissA2bSpec w C_disk).post (J, Ω1, r) [jPtr, om1Ptr, infoPtr, hp2] o.value) = postFn
  let S_J : Society := ⟨J, Ω1⟩
  have hJnoOrd : ¬ S_J.HasOrdinaryRendition := fun hord => (lemma_8_3_iff hSJ).mp hord hJcross
  have hpad0 : padLoops J Ω1 (cylPadCount J 0) = J := by
    unfold cylPadCount; simp only [Nat.zero_sub]; exact cylM_padLoops_zero J Ω1
  have hfree_eq : S_J.encode.length + C_disk * (S_J.size + 1) + r =
      (Society.mk (padLoops J Ω1 (cylPadCount J 0)) Ω1).encode.length + (C_disk * (S_J.size + 1) + r) := by
    rw [hpad0]; dsimp only [S_J]; wr_omega
  sep_apply (congrArg (Assn.free hp2) hfree_eq)
  have hhp2_pad_fit : hp2 + (Society.mk (padLoops J Ω1 (cylPadCount J 0)) Ω1).encode.length +
      (C_disk * (S_J.size + 1) + r) < 2 ^ w := by rw [hpad0]; dsimp only [S_J] at hhp2Fit ⊢; wr_omega
  sep_step from (J, Ω1, 0, C_disk * (S_J.size + 1) + r) -- hp3 := emitPadP(...)
  have hhp3_eq : hp3 = hp2 + S_J.encode.length := by rw [hpad0] at hhp3; exact hhp3
  have hSJ_fit : hp2 + S_J.encode.length < 2 ^ w := by wr_omega
  have hhp3_fit : hp3 + C_disk * (S_J.size + 1) + r < 2 ^ w := by wr_omega
  sep_apply (congrArg (Assn.list hp2) (show (Society.mk (padLoops J Ω1 (cylPadCount J 0)) Ω1).encode = S_J.encode by rw [hpad0]))
  sep_step from (S_J, r) with _hargs hbPtr_lo hbPtr_hi hout_hi hhp4_hi hMB_len hMB_set hBagB hResB -- hp4 := diskP(...)
  have hres_none : res = none := by
    cases res with | none => rfl | some R_bad => exact (hJnoOrd ⟨R_bad, hResB.1, hResB.2.1⟩).elim
  subst hres_none
  sep_step -- bPtr := mem[hp3 + 1]
  sep_apply cylA2_disk_collapse hhp3_eq hbPtr_lo hbPtr_hi hout_hi hMB_len
  have hMB_len' : M_B.length = J.n := hMB_len
  have hb1_le : hp2 ≤ bPtr := by wr_omega
  have hb2_le : bPtr + J.n ≤ hp4 := by simp [diskWords] at hout_hi; wr_omega
  have hhp4_le : hp4 ≤ hp2 + S_J.encode.length + C_disk * (S_J.size + 1) := by wr_omega
  sep_step; sep_step -- mem[infoPtr + 5] := bPtr; return hp4
  subst hPost; dsimp only [cylMainMissA2bSpec]
  sep_exists jPtr, om1Ptr, infoPtr, hp2, bPtr, B, M_B
  · have hpad0_c : cylPadCount J 0 = 0 := by unfold cylPadCount; wr_omega
    rw [hpad0_c]; dsimp only [S_J]; push_cast; wr_omega

theorem cylMainMissA2_meets {w C_disk : ℕ} {m_rm : ℕ → ℕ} {T_rm : ℕ × ℕ → ℕ → ℕ}
    {p : Program} {f compRelP a2bP : ℕ}
    (hp_proc : p.procs[f]? = some (cylMainMissA2 compRelP a2bP))
    (hcomp : Meets w p compRelP (cylCompactOnRelabSpec w m_rm T_rm))
    (ha2b : Meets w p a2bP (cylMainMissA2bSpec w C_disk)) :
    Meets w p f (cylMainMissA2Spec w C_disk m_rm T_rm) := by
  sep_enter ⟨u, S, M_R, hp0, hp1, r⟩ with hu hS hcross hMlen hMset hLinked hhp01 hhp1 haFit hinfoFit hhpFit
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylMainMissA2Spec w C_disk m_rm T_rm).post (u, S, M_R, hp0, hp1, r)
        [a, infoPtr, hp] o.value) = postFn
  wr_set k := cylK u
  wr_set M := compactOrderBound m_rm k
  wr_set P := buildPermArr M_R S.graph.n
  wr_set Q := buildInvArr M_R S.graph.n
  wr_set π : ℕ → ℕ := fun x => P.getD x 0
  wr_set nR := buildPermCount M_R S.graph.n
  wr_set G1 := relabelGraph π S.graph
  wr_set Ω1 := S.sites.map π
  obtain ⟨_, _, hnR_le, hπ, hM_iff, _, _⟩ := buildPerm_isVertPerm M_R S.graph.n
  have hR_iff : ∀ v < S.graph.n, v ∈ R ↔ π v < nR := fun v hv => by
    have h1 := Set.ext_iff.mp hMset v
    simp only [Wram.markSet, hMlen, Set.mem_ofPred_eq, Finset.mem_coe] at h1
    rw [← h1, and_iff_right hv]; exact hM_iff v hv
  have hSG1 : (Society.mk G1 Ω1).IsValid := relabelSociety_isValid hS hπ
  have hLinked1 : IsLinkedBag G1 Ω1.toFinset (Finset.range nR) k :=
    cyl_relabel_isLinkedBag hS.1 hπ hnR_le hR_iff hLinked
  have hcross1 : (Society.mk G1 Ω1).HasProperCross :=
    (relabelSociety_hasProperCross_iff hS hπ).mpr hcross
  have hΩ_le : S.sites.length ≤ S.graph.n := cylM_sites_length_le hS
  have hΩ4 : 4 ≤ S.sites.length := cylM_hasProperCross_sites_ge_4 hS hcross
  have hM3 : 3 ≤ M := three_le_compactOrderBound m_rm k
  have hk4 : 4 ≤ k := by unfold k cylK; wr_omega
  have hG1sz : G1.size = S.size := relabelGraph_size π S.graph
  have hG1enc : G1.encode.length = S.graph.encode.length := by
    rw [graph_encode_length, graph_encode_length, relabelGraph_m]
  have hΩ1len : Ω1.length = S.sites.length := List.length_map ..
  have hΩ1enc : (encList Ω1).length = 1 + S.sites.length := by simp [encList, hΩ1len]; wr_omega
  wr_set Tcmp := cylCompactOnRelabBudget m_rm T_rm k S.size
  wr_set Ttail := (2 * C_disk + 20) * (M * M + 1) * (S.size + 1)
  have hsp_split : cylMissA2Space C_disk m_rm T_rm u S.size + r = 10 + (Tcmp + (Ttail + r)) := by
    unfold cylMissA2Space cylM; dsimp only [Tcmp, Ttail, k, M]; ring
  have hhpFit' : hp + 10 + Tcmp + Ttail + r < 2 ^ w := by
    have h1 : hp + (cylMissA2Space C_disk m_rm T_rm u S.size + r) < 2 ^ w := by wr_omega
    rw [hsp_split] at h1; wr_omega
  have hM2_lt : M * M < 2 ^ w := by
    have h1 : M * M ≤ Ttail := by
      dsimp only [Ttail]
      have ha : M * M + 1 ≤ (2 * C_disk + 20) * (M * M + 1) := Nat.le_mul_of_pos_left _ (by wr_omega)
      have hb : (2 * C_disk + 20) * (M * M + 1) ≤ (2 * C_disk + 20) * (M * M + 1) * (S.size + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      wr_omega
    wr_omega
  have hM_lt : M < 2 ^ w := lt_of_le_of_lt (Nat.le_mul_self M) hM2_lt
  have hspRel_eq : cylRelabelSocSpace S.graph.n S.graph.m S.sites.length =
      S.graph.n + S.graph.n + S.graph.encode.length + (1 + S.sites.length) := by
    unfold cylRelabelSocSpace; rw [graph_encode_length]
  have hnR_lt : nR < 2 ^ w := by wr_omega
  have hg1Ptr_fit : hp1 + S.graph.n + S.graph.n + G1.encode.length < 2 ^ w := by wr_omega
  have hom1Ptr_fit : hp1 + S.graph.n + S.graph.n + S.graph.encode.length + (encList Ω1).length < 2 ^ w := by wr_omega
  have hhp10_fit : hp + 10 + cylCompactOnRelabBudget m_rm T_rm k G1.size + (Ttail + r) < 2 ^ w := by
    rw [hG1sz]; wr_omega
  sep_apply cylM_society_split a S
  sep_apply Wram.list_encode_eq a S.graph
  sep_step -- gN := mem[a]
  subst hgN
  sep_apply (Wram.list_encode_eq a S.graph).symm
  sep_apply (cylM_society_split a S).symm
  have hcylM2_lt : cylM m_rm u * cylM m_rm u < 2 ^ w := hM2_lt
  sep_step; sep_step; sep_step; sep_step; sep_step -- inv1Ptr, g1Ptr, om1Ptr, mVal, nR
  sep_step; sep_step; sep_step -- hdr1Ptr, hp1_1, m2
  have hm2_eq' : m2 = compactOrderBound m_rm k * compactOrderBound m_rm k := by assumption
  have hnR_le_G1 : nR ≤ G1.n := by rw [relabelGraph_n]; exact hnR_le
  sep_apply (congrArg (Assn.free hp) hsp_split)
  sep_apply cylM_free_split hp 10 (Tcmp + (Ttail + r))
  sep_apply (congrArg (fun x => Assn.free (hp + 10) (cylCompactOnRelabBudget m_rm T_rm k x + (Ttail + r))) hG1sz.symm)
  sep_apply cylA1Live_split hp0 hp1 hp S M_R
  sep_step from (k, G1, Ω1, nR, Ttail + r)
    with _hm2_eq hProps hJn_cap hJm_cap hhBk hst hovj hoej hlp0 hhpEnd hhp2_hi hhp2_eq -- hp2 := compRelP(...)
  rw [hG1sz] at hhp2_hi
  sep_apply cylM_liftPtrs_toList_eq
  sep_step -- jPtr := mem[hdr1Ptr + 1]
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hjPtr
  subst hjPtr
  sep_apply cylM_liftPtrs_toList_eq.symm
  obtain ⟨_, _, _, AG, AJ, _, htfJ, _, _⟩ := hProps.assemblies
  have hSJ : (Society.mk J Ω1).IsValid :=
    ⟨hProps.jValid, hSG1.2.1, fun v hv => AJ.toAssembly.ctx_lt v (hLinked1.1 (List.mem_toFinset.mpr hv))⟩
  have hJcross : (Society.mk J Ω1).HasProperCross :=
    cyl_hasProperCross_of_exchange hSG1 hSJ AG AJ htfJ hLinked1.1 hcross1
  have hJn_le : J.n ≤ S.graph.n + S.graph.n * M := by
    have h1 := hProps.jN_le; rw [relabelGraph_n] at h1; exact h1
  have hJm_le : J.m ≤ S.graph.m + S.graph.n * (M * M) := by
    have h2 := hProps.jM_le; rw [relabelGraph_n, relabelGraph_m] at h2; exact h2
  obtain ⟨_, hTtail_ge, hJsz_T, hcost_tail⟩ :=
    cylA2_tail_bounds (C_disk := C_disk) hM3 hΩ_le hΩ1len hJn_le hJm_le
  let S_J : Society := ⟨J, Ω1⟩
  have hfree_a2b : Ttail + r = (S_J.encode.length + C_disk * (S_J.size + 1)) +
      ((Ttail - (S_J.encode.length + C_disk * (S_J.size + 1))) + r) := by dsimp only [S_J]; wr_omega
  sep_apply (congrArg (Assn.free hp2) hfree_a2b)
  have hJsz_lt : J.size < 2 ^ w := by wr_omega
  have hst_fit : stPtr + 3 + J.encode.length < 2 ^ w := by wr_omega
  have hhp2_a2b_fit : hp2 + (S_J.encode.length + C_disk * (S_J.size + 1)) +
      ((Ttail - (S_J.encode.length + C_disk * (S_J.size + 1))) + r) < 2 ^ w := by wr_omega
  have hΩ1pos : 0 < Ω1.length := by wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step from (J, Ω1, (Ttail - (S_J.encode.length + C_disk * (S_J.size + 1))) + r)
    with hb1_le hb2_le hhp4_le hMB_len hMB_set hBagB -- hp4 := a2bP(...)
  sep_apply cylM_free_drop
  sep_apply (cylA1Live_split hp0 hp1 hp S M_R).symm
  let outA2 : CylA2Out := ⟨hp2, J, numC, L, N, H_rep, hBk, stPtr, ovjPtr, oejPtr, hpLoop0, hpEnd, bPtr, B, M_B⟩
  sep_apply cylA2Live_pack hp hp4 (hp1 + S.graph.n + S.graph.n)
    (hp1 + S.graph.n + S.graph.n + S.graph.encode.length) nR M G1
    hp2 J numC L N H_rep hBk stPtr ovjPtr oejPtr hpLoop0 hpEnd bPtr B M_B
  have hout_valid : outA2.Valid m_rm u S M_R hp hp4 := by
    dsimp only [CylA2Out.Valid, outA2]
    exact ⟨hProps, hJn_cap, hJm_cap, hhBk, hst, hovj, hoej, hlp0, hhpEnd, hhp2_eq,
     hb1_le, hb2_le, hMB_len, hMB_set, hBagB, hJcross⟩
  have hhp4_sp : hp4 ≤ hp + cylMissA2Space C_disk m_rm T_rm u S.size := by
    have h1 : hp4 ≤ hp + 10 + Tcmp + Ttail := by wr_omega
    unfold cylMissA2Space cylM; dsimp only; dsimp only [Tcmp, Ttail, k, M] at h1; wr_omega
  have hcost_z : ((Tcmp + (50 * J.m + 25 * Ω1.length + 220 + C_disk * (S_J.size + 1) + 350) : ℕ) : ℤ) ≤
      (cylMissA2Cost C_disk m_rm T_rm u S.size : ℤ) := by
    apply Int.ofNat_le.mpr
    have h1 : Tcmp + (50 * J.m + 25 * Ω1.length + 220 + C_disk * (S_J.size + 1) + 350) ≤
        Tcmp + ((2 * C_disk + 300) * (M * M + 1) * (S.size + 1) + 600) := Nat.add_le_add_left hcost_tail Tcmp
    have h2 : Tcmp + ((2 * C_disk + 300) * (M * M + 1) * (S.size + 1) + 600) =
        cylMissA2Cost C_disk m_rm T_rm u S.size := by
      unfold cylMissA2Cost cylM; dsimp only [Tcmp, k, M]; exact (Nat.add_assoc _ _ _).symm
    exact h2 ▸ h1
  have hhp_lt : hp < 2 ^ w := by wr_omega
  have hst_lt : stPtr + 3 < 2 ^ w := by wr_omega
  have hhp4_lt : hp4 < 2 ^ w := by wr_omega
  sep_step; sep_step -- infoPtr[1, 2]
  sep_step -- return hp4
  subst hPost; dsimp only [cylMainMissA2Spec, cylM]
  sep_exists a, infoPtr, hp, outA2
  · rw [hG1sz]
    dsimp only [S_J] at hcost_z ⊢
    push_cast at hcost_z ⊢
    wr_omega

end

/-! ## Section 3: `cylMainMissB1` — `cylRelabelSoc(J)` + `cylTorsoBuild` + `cylEmitPadSociety(G.size)` -/

/-- Stage B1 of the MISS branch: relabel `(J, Ω')` to `(J_σ, Ω_T)` moving `B` to `range nB`,
build the clique torso `T` and `Lift_1` arrays, and emit the loop-padded society `S_pad` with
`G.size ≤ S_pad.size`. -/
wram_def cylMainMissB1 (relSocP torsoP emitPadP : ℕ) (gSz, omLen, infoPtr, hp) {
  jPtr := mem[infoPtr + 2]
  om1Ptr := mem[infoPtr + 3]
  bPtr := mem[infoPtr + 5]
  jN := mem[jPtr]
  jM := mem[jPtr + 1]
  nB := relSocP(jPtr, om1Ptr + 1, omLen, bPtr, hp)
  inv2Ptr := hp + jN
  j2Ptr := inv2Ptr + jN
  om2Ptr := j2Ptr + 2 + jM + jM
  hdr2Ptr := om2Ptr + 1 + omLen
  hp1 := hdr2Ptr + 10
  hp2 := torsoP(j2Ptr, om2Ptr, nB, hdr2Ptr, hp1)
  tPtr := mem[hdr2Ptr + 1]
  hp3 := emitPadP(tPtr, om2Ptr, gSz, hp2)
  mem[infoPtr + 6] := inv2Ptr
  mem[infoPtr + 7] := hdr2Ptr
  mem[infoPtr + 9] := hp2
  return hp3
}

def cylMissB1Space (M N : ℕ) : ℕ :=
  200 * (M * M + 1) * (N + 1) + 100

def cylMissB1Cost (M N : ℕ) : ℕ :=
  10000 * (M * M + 1) * (N + 1) + 2500

def cylMainMissB1Spec (w : ℕ) : Spec (ℕ × Graph × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (gSz, J, Ω1, M_B, M, jPtr, om1Ptr, bPtr, r) args =>
    ⨆ (infoPtr : ℕ) (hp : ℕ) (B : Finset ℕ) (i6 : ℕ) (i7 : ℕ) (i9 : ℕ),
    ⌜args = [gSz, Ω1.length, infoPtr, hp] ∧
      3 ≤ M ∧ 4 ≤ Ω1.length ∧ Ω1.length ≤ gSz ∧
      (Society.mk J Ω1).IsValid ∧
      J.size ≤ 2 * M * M * gSz ∧
      M_B.length = J.n ∧ Wram.markSet M_B = (B : Set ℕ) ∧
      IsLinkedBag J Ω1.toFinset B 4 ∧
      jPtr + J.encode.length < 2 ^ w ∧
      om1Ptr + (encList Ω1).length < 2 ^ w ∧
      bPtr + J.n < 2 ^ w ∧
      infoPtr + 10 < 2 ^ w ∧
      hp + cylMissB1Space M gSz + r < 2 ^ w⌝ *
    Assn.list jPtr J.encode *
    Assn.list om1Ptr (encList Ω1) *
    Assn.list bPtr M_B *
    (infoPtr + 2 ↦ jPtr) * (infoPtr + 3 ↦ om1Ptr) * (infoPtr + 5 ↦ bPtr) *
    (infoPtr + 6 ↦ i6) * (infoPtr + 7 ↦ i7) * (infoPtr + 9 ↦ i9) *
    Assn.free hp (cylMissB1Space M gSz + r) *
    $ (cylMissB1Cost M gSz : ℤ)
  post := fun (gSz, J, Ω1, M_B, M, jPtr, om1Ptr, bPtr, r) args v =>
    ⨆ (infoPtr : ℕ) (hp : ℕ) (out : CylB1Out),
    let nB := buildPermCount M_B J.n
    let pad := cylPadCount out.T gSz
    let inv2Ptr := hp + J.n
    let hdr2Ptr := hp + cylRelabelSocSpace J.n J.m Ω1.length
    ⌜args = [gSz, Ω1.length, infoPtr, hp] ∧
      out.Valid gSz J Ω1 M_B hp v ∧
      v ≤ hp + cylMissB1Space M gSz⌝ *
    Assn.list jPtr J.encode *
    Assn.list om1Ptr (encList Ω1) *
    Assn.list bPtr M_B *
    (infoPtr + 2 ↦ jPtr) * (infoPtr + 3 ↦ om1Ptr) * (infoPtr + 5 ↦ bPtr) *
    (infoPtr + 6 ↦ inv2Ptr) * (infoPtr + 7 ↦ hdr2Ptr) * (infoPtr + 9 ↦ out.hpT) *
    cylB1LiveAssn hp J Ω1 M_B nB pad out *
    Assn.free v r

section
attribute [local irreducible] cylB1LiveAssn cylTorsoScrAssn cylLiftLiveAssn
  cylRelabelSocSpace cylTorsoBuildSpace cylMissB1Space cylMissB1Cost

private lemma cylB1Live_pack (hp : ℕ) (J : Graph) (Ω1 M_B : List ℕ) (nB pad : ℕ)
    (hpT : ℕ) (T : Graph) (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ) (hBk : ℕ) :
    let P2 := buildPermArr M_B J.n
    let Q2 := buildInvArr M_B J.n
    let σ : ℕ → ℕ := fun x => P2.getD x 0
    let J2 := relabelGraph σ J
    let Ω2 := Ω1.map σ
    let j2Ptr := hp + J.n + J.n
    let om2Ptr := j2Ptr + J.encode.length
    let hdr2Ptr := hp + cylRelabelSocSpace J.n J.m Ω1.length
    let C_B := Wram.inducedGraph J2 (cylPrefixMarks nB J2.n)
    let origE := Wram.inducedOrigE J2 (cylPrefixMarks nB J2.n)
    let capE := J2.m + 9 * J2.n
    let ovjPtr := hBk + 5 + (capE + capE)
    let oejPtr := ovjPtr + C_B.n
    let hpEnd := oejPtr + capE
    let pLen := 1 + numC + start N numC
    let ptrs2 : LiftPtrs := ⟨j2Ptr, hBk + 3, om2Ptr, hpEnd, hpEnd + pLen, ovjPtr,
      hpEnd + pLen + J2.n, oejPtr, hpEnd + pLen + J2.n + J2.m, 0⟩
    Assn.list hp P2 *
    Assn.list (hp + J.n) Q2 *
    Assn.list j2Ptr J2.encode *
    Assn.list om2Ptr (encList Ω2) *
    Assn.list hdr2Ptr ptrs2.toList *
    cylTorsoScrAssn (hdr2Ptr + 10) hBk hBk T.encode.length ovjPtr oejPtr capE T.m *
    Assn.list (hBk + 3) T.encode *
    cylLiftLiveAssn hpEnd pLen J2.n J2.m ovjPtr oejPtr
      (cylPortsList numC N) (cylOwnerVG L numC) (cylOwnerVJ C_B.n numC N (torsoRep N))
      (cylOwnerEG J2 L numC) (cylOwnerEJ C_B.m numC (torsoRep N)) (cylBaseJtoG origE T.m) *
    Assn.list hpT (Society.mk (padLoops T Ω2 pad) Ω2).encode =
    cylB1LiveAssn hp J Ω1 M_B nB pad ⟨hpT, T, numC, L, N, hBk⟩ := by
  unfold cylB1LiveAssn; rfl

theorem cylMainMissB1_meets {w : ℕ} {p : Program} {f relSocP torsoP emitPadP : ℕ}
    (hp_proc : p.procs[f]? = some (cylMainMissB1 relSocP torsoP emitPadP))
    (hrel : Meets w p relSocP (cylRelabelSocSpec w))
    (htorso : Meets w p torsoP (cylTorsoBuildSpec w))
    (hemit : Meets w p emitPadP (cylEmitPadSocietySpec w)) :
    Meets w p f (cylMainMissB1Spec w) := by
  sep_enter ⟨gSz, J, Ω1, M_B, M, jPtr, om1Ptr, bPtr, r⟩ with hM3 hΩ4 hΩ_gSz hSJ hJsz hMlen hMset hLinked hjFit homFit hbFit hinfoFit hhpFit
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylMainMissB1Spec w).post (gSz, J, Ω1, M_B, M, jPtr, om1Ptr, bPtr, r)
        [gSz, Ω1.length, infoPtr, hp] o.value) = postFn
  wr_set P2 := buildPermArr M_B J.n
  wr_set Q2 := buildInvArr M_B J.n
  wr_set σ : ℕ → ℕ := fun x => P2.getD x 0
  wr_set nB := buildPermCount M_B J.n
  wr_set J2 := relabelGraph σ J
  wr_set Ω2 := Ω1.map σ
  obtain ⟨_, _, hnB_le, hσ, hM_iff, _, _⟩ := buildPerm_isVertPerm M_B J.n
  have hB_iff : ∀ v < J.n, v ∈ B ↔ σ v < nB := fun v hv => by
    have h1 := Set.ext_iff.mp hMset v
    simp only [Wram.markSet, hMlen, Set.mem_ofPred_eq, Finset.mem_coe] at h1
    rw [← h1, and_iff_right hv]; exact hM_iff v hv
  have hSJ2 : (Society.mk J2 Ω2).IsValid := relabelSociety_isValid hSJ hσ
  have hLinked2 : IsLinkedBag J2 Ω2.toFinset (Finset.range nB) 4 :=
    cyl_relabel_isLinkedBag hSJ.1 hσ hnB_le hB_iff hLinked
  have hJ2n : J2.n = J.n := relabelGraph_n σ J
  have hJ2m : J2.m = J.m := relabelGraph_m σ J
  have hJ2sz : J2.size = J.size := relabelGraph_size σ J
  have hJenc : J.encode.length = 2 + 2 * J.m := graph_encode_length J
  have hJ2enc : J2.encode.length = J.encode.length := by rw [graph_encode_length, hJ2m, hJenc]
  have hΩ2len : Ω2.length = Ω1.length := List.length_map ..
  have hΩ2enc : (encList Ω2).length = 1 + Ω1.length := by simp [encList, hΩ2len]; wr_omega
  have hMMN : M * M * gSz ≤ (M * M + 1) * (gSz + 1) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
  have hN_le : gSz + 1 ≤ (M * M + 1) * (gSz + 1) := Nat.le_mul_of_pos_left _ (by wr_omega)
  have hJsz' : J.n + J.m ≤ 2 * (M * M * gSz) := by
    have : 2 * M * M * gSz = 2 * (M * M * gSz) := by ring
    change J.n + J.m ≤ _ at hJsz; wr_omega
  have hspRel_le : cylRelabelSocSpace J.n J.m Ω1.length ≤ 10 * ((M * M + 1) * (gSz + 1)) + 10 := by
    unfold cylRelabelSocSpace; wr_omega
  have hspTor_le : cylTorsoBuildSpace J.size ≤ 120 * ((M * M + 1) * (gSz + 1)) + 20 := by
    unfold cylTorsoBuildSpace; change 60 * (J.n + J.m) + 20 ≤ _; wr_omega
  wr_set spRel := cylRelabelSocSpace J.n J.m Ω1.length
  wr_set spTor := cylTorsoBuildSpace J.size
  wr_set spRem := cylMissB1Space M gSz - spRel - 10 - spTor
  have h200 : 200 * (M * M + 1) * (gSz + 1) = 200 * ((M * M + 1) * (gSz + 1)) := by ring
  have hsp_ge : spRel + 10 + spTor + 30 * ((M * M + 1) * (gSz + 1)) ≤ cylMissB1Space M gSz := by
    unfold cylMissB1Space; wr_omega
  have hspRel_def : spRel = J.n + J.n + J.encode.length + (1 + Ω1.length) := by
    unfold spRel cylRelabelSocSpace; rw [hJenc]
  have hhpFit' : hp + spRel + 10 + spTor + spRem + r < 2 ^ w := by
    dsimp only [spRem]; wr_omega
  have hhpTor_fit : hp + spRel + 10 + cylTorsoBuildSpace J2.size + (spRem + r) < 2 ^ w := by
    rw [hJ2sz]; wr_omega
  have hj2_fit : hp + J.n + J.n + J2.encode.length < 2 ^ w := by wr_omega
  have hom2_fit : hp + J.n + J.n + J.encode.length + (encList Ω2).length < 2 ^ w := by wr_omega
  have hom1_fit : om1Ptr + 1 + Ω1.length < 2 ^ w := by simp [encList] at homFit; wr_omega
  have hjN_lt : J.n < 2 ^ w := by wr_omega
  sep_step; sep_step; sep_step -- jPtr, om1Ptr, bPtr
  sep_apply Wram.list_encode_eq jPtr J
  sep_step; sep_step -- jN, jM
  sep_apply (Wram.list_encode_eq jPtr J).symm
  sep_apply (show Assn.list om1Ptr (encList Ω1) = (om1Ptr ↦ Ω1.length) * Assn.list (om1Ptr + 1) Ω1 by
    simp [encList, Assn.list_cons])
  sep_apply (congrArg (Assn.free hp) (show cylMissB1Space M gSz + r = spRel + (10 + (spTor + (spRem + r))) by
    dsimp only [spRem]; wr_omega))
  sep_apply cylM_free_split hp spRel (10 + (spTor + (spRem + r)))
  sep_apply cylM_free_split (hp + spRel) 10 (spTor + (spRem + r))
  sep_step from (J, Ω1, M_B) -- nB := relSocP(...)
  subst hnB_1
  sep_apply (show (om1Ptr ↦ Ω1.length) * Assn.list (om1Ptr + 1) Ω1 = Assn.list om1Ptr (encList Ω1) by
    simp [encList, Assn.list_cons])
  sep_step; sep_step; sep_step; sep_step; sep_step -- inv2Ptr, j2Ptr, om2Ptr, hdr2Ptr, hp1
  have hinv2_eq : inv2Ptr = hp + J.n := by wr_omega
  subst hinv2_eq
  have hj2_eq : j2Ptr = hp + J.n + J.n := by wr_omega
  subst hj2_eq
  have hom2_eq : om2Ptr = hp + J.n + J.n + J.encode.length := by wr_omega
  subst hom2_eq
  have hhdr2_eq : hdr2Ptr = hp + spRel := by wr_omega
  subst hhdr2_eq
  sep_apply (congrArg (fun x => Assn.free (hp + spRel + 10) (cylTorsoBuildSpace x + (spRem + r))) hJ2sz.symm)
  sep_step from (J2, Ω2, nB, spRem + r)
    with hTProps hTm_cap hhBk hovj_ge hoej_eq hhpEnd_eq hhp2_hi hhp2_eq -- hp2 := torsoP(...)
  rw [hJ2sz] at hhp2_hi
  sep_apply cylM_liftPtrs_toList_eq
  sep_step -- tPtr := mem[hdr2Ptr + 1]
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at htPtr
  subst htPtr
  sep_apply cylM_liftPtrs_toList_eq.symm
  have hST : (Society.mk T Ω2).IsValid := by
    refine ⟨hTProps.tValid, hSJ2.2.1, fun v hv => ?_⟩
    rw [hTProps.tN]; exact Finset.mem_range.mp (hLinked2.1 (List.mem_toFinset.mpr hv))
  wr_set pad := cylPadCount T gSz
  wr_set S_pad : Society := ⟨padLoops T Ω2 pad, Ω2⟩
  have hTm_le : T.m ≤ 8 * (M * M * gSz) := by have := hTProps.tM_le; rw [hJ2m, hJ2n] at this; wr_omega
  have hSp_enc_le : S_pad.encode.length ≤ 25 * ((M * M + 1) * (gSz + 1)) := by
    simp only [S_pad, Society.encode, List.length_append, graph_encode_length, padLoops_m, encList,
      List.length_cons]
    have hpad_le : pad ≤ gSz := by unfold pad cylPadCount; wr_omega
    have hΩ2len : Ω2.length = Ω1.length := List.length_map ..
    wr_omega
  have hrem_split : spRem + r = S_pad.encode.length + ((spRem - S_pad.encode.length) + r) := by
    dsimp only [spRem]; wr_omega
  sep_apply (congrArg (Assn.free hp2) hrem_split)
  have hTsz_lt : T.size < 2 ^ w := by
    have : T.n = nB := hTProps.tN
    have : T.n + T.m ≤ 10 * ((M * M + 1) * (gSz + 1)) := by wr_omega
    change T.n + T.m < 2 ^ w
    unfold cylMissB1Space at hhpFit; wr_omega
  have hhp2_pad_fit : hp2 + S_pad.encode.length + ((spRem - S_pad.encode.length) + r) < 2 ^ w := by wr_omega
  have htPtr_fit : hBk + 3 + T.encode.length < 2 ^ w := by wr_omega
  sep_step from (T, Ω2, gSz, (spRem - S_pad.encode.length) + r) -- hp3 := emitPadP(...)
  sep_apply cylM_free_drop
  let outB1 : CylB1Out := ⟨hp2, T, numC, L, N, hBk⟩
  sep_apply cylB1Live_pack hp J Ω1 M_B nB pad hp2 T numC L N hBk
  have hout_valid : outB1.Valid gSz J Ω1 M_B hp hp3 := by
    have hCBn : (Wram.inducedGraph J2 (cylPrefixMarks nB J2.n)).n = nB :=
      inducedGraph_cylPrefixMarks_n (hJ2n.symm ▸ hnB_le)
    rw [hCBn, hJ2n, hJ2m] at hhp2_eq
    exact ⟨hTProps, by rw [hJ2n, hJ2m] at hTm_cap; exact hTm_cap, hhBk, hhp2_eq, hhp3⟩
  have hhp3_sp : hp3 ≤ hp + cylMissB1Space M gSz := by
    have hSp_eq : (Society.mk (padLoops T Ω2 (cylPadCount T gSz)) Ω2).encode.length = S_pad.encode.length := rfl
    rw [hSp_eq] at hhp3
    have h1 : hp3 ≤ hp + spRel + 10 + spTor + S_pad.encode.length := by wr_omega
    have h2 : spRel + 10 + spTor + S_pad.encode.length ≤ cylMissB1Space M gSz := by wr_omega
    wr_omega
  sep_step; sep_step; sep_step -- infoPtr[6, 7, 9]
  sep_step -- return hp3
  subst hPost; dsimp only [cylMainMissB1Spec]
  sep_exists infoPtr, hp, outB1
  · unfold cylRelabelSocCost cylTorsoBuildCost
    have h10000 : 10000 * (M * M + 1) * (gSz + 1) = 10000 * ((M * M + 1) * (gSz + 1)) := by ring
    have hpad_le : pad ≤ gSz := by unfold pad cylPadCount; wr_omega
    have hΩ2len : Ω2.length = Ω1.length := List.length_map ..
    have hJ2sz_le : J2.size ≤ 2 * (M * M * gSz) := by rw [hJ2sz]; exact hJsz'
    have hcost_z : ((130 * J.n + 110 * J.m + 40 * Ω1.length + 300 +
        (4000 * J2.size + 1200) + (50 * T.m + 50 * pad + 25 * Ω1.length + 220) + 500 : ℕ) : ℤ) ≤
        (cylMissB1Cost M gSz : ℤ) :=
      Int.ofNat_le.mpr (by unfold cylMissB1Cost; wr_omega)
    rw [hΩ2len]
    push_cast at hcost_z ⊢
    wr_omega

end

/-! ## Section 4: `cylMainMissB2` — `FindRim` + `cylRunExtRend` -/

/-- Stage B2 of the MISS branch: run `FindRim` on `S_pad` and convert the returned boundary cycle
answer into a depth-`(3*u+7)` cylindrical rendition `R_T` of `(T, Ω_T)` via `cylRunExtRend`. -/
wram_def cylMainMissB2 (findRimP runExtP : ℕ) (u, omLen, infoPtr, hp) {
  mVal := mem[infoPtr + 4]
  hdr2Ptr := mem[infoPtr + 7]
  sPadPtr := mem[infoPtr + 9]
  tPtr := mem[hdr2Ptr + 1]
  om2Ptr := mem[hdr2Ptr + 2]
  k := 6 * u + 16
  d := 3 * u + 7
  b := 3 * (k + k - 2 + mVal)
  hp1 := findRimP(d, b, sPadPtr, hp - sPadPtr, hp)
  aPtr := mem[hp]
  hp2 := runExtP(tPtr, aPtr, om2Ptr + 1, omLen, hp1, infoPtr + 8)
  return hp2
}

def cylMissB2Space (R_rim M N : ℕ) : ℕ :=
  4000 * (R_rim + (M * M + 1) * (N + 1)) + 100

def cylMissB2Cost (R_rim M N : ℕ) : ℕ :=
  400000 * (R_rim + (M * M + 1) * (N + 1)) + 50000

def cylMainMissB2Spec (w : ℕ) (m_rm : ℕ → ℕ) (T_rim : ℕ × ℕ → ℕ → ℕ) :
    Spec (ℕ × Graph × Graph × Graph × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (u, G, J, T, Ω2, pad, R_rim, hdr2Ptr, sPadPtr, hdr0, tPtr, om2Ptr, hdrTail, r) args =>
    ⨆ (infoPtr : ℕ) (hp : ℕ) (i8 : ℕ),
    let M := cylM m_rm u
    let S_pad : Society := ⟨padLoops T Ω2 pad, Ω2⟩
    ⌜args = [u, Ω2.length, infoPtr, hp] ∧
      4 ≤ u ∧ (Society.mk T Ω2).IsValid ∧ 4 ≤ Ω2.length ∧ Ω2.length ≤ G.n ∧
      J.n ≤ G.n + G.n * M ∧ J.m ≤ G.m + G.n * (M * M) ∧
      T.n ≤ J.n ∧ T.m ≤ J.m + 3 * J.n ∧
      pad = cylPadCount T G.size ∧
      FourNeighbourOff T Ω2 ∧
      RimHypotheses (padLoops T Ω2 pad) Ω2 (cylD u) (cylB m_rm u) ∧
      T_rim (cylD u, cylB m_rm u) S_pad.size ≤ R_rim ∧
      hp = sPadPtr + S_pad.encode.length ∧
      tPtr + T.encode.length < 2 ^ w ∧
      om2Ptr + (encList Ω2).length < 2 ^ w ∧
      sPadPtr + S_pad.encode.length < 2 ^ w ∧
      hdr2Ptr + 10 < 2 ^ w ∧ infoPtr + 10 < 2 ^ w ∧
      cylB m_rm u < 2 ^ w ∧ 2 * cylK u < 2 ^ w ∧
      hp + cylMissB2Space R_rim M G.size + 10 + r < 2 ^ w⌝ *
    Assn.list tPtr T.encode *
    Assn.list om2Ptr (encList Ω2) *
    Assn.list hdr2Ptr (hdr0 :: tPtr :: om2Ptr :: hdrTail) *
    Assn.list sPadPtr S_pad.encode *
    (infoPtr + 4 ↦ M) * (infoPtr + 7 ↦ hdr2Ptr) * (infoPtr + 8 ↦ i8) * (infoPtr + 9 ↦ sPadPtr) *
    Assn.free hp (cylMissB2Space R_rim M G.size + r) *
    $ (cylMissB2Cost R_rim M G.size : ℤ)
  post := fun (u, G, _, T, Ω2, pad, R_rim, hdr2Ptr, sPadPtr, hdr0, tPtr, om2Ptr, hdrTail, r) args v =>
    ⨆ (infoPtr : ℕ) (hp : ℕ) (rtPtr : ℕ) (R_T : Rendition),
    let M := cylM m_rm u
    let S_pad : Society := ⟨padLoops T Ω2 pad, Ω2⟩
    ⌜args = [u, Ω2.length, infoPtr, hp] ∧
      hp ≤ rtPtr ∧ rtPtr + R_T.encode.length ≤ v ∧
      v ≤ hp + cylMissB2Space R_rim M G.size ∧
      R_T.encode.length ≤ 700 * (R_rim + (M * M + 1) * (G.size + 1)) ∧
      R_T.IsRendition ⟨T, Ω2⟩ ∧ R_T.IsCylindrical ∧ R_T.DepthAtMost ⟨T, Ω2⟩ (cylD u)⌝ *
    Assn.list tPtr T.encode *
    Assn.list om2Ptr (encList Ω2) *
    Assn.list hdr2Ptr (hdr0 :: tPtr :: om2Ptr :: hdrTail) *
    Assn.list sPadPtr S_pad.encode *
    (infoPtr + 4 ↦ M) * (infoPtr + 7 ↦ hdr2Ptr) * (infoPtr + 8 ↦ rtPtr) * (infoPtr + 9 ↦ sPadPtr) *
    Assn.block hp (rtPtr - hp) *
    Assn.list rtPtr R_T.encode *
    Assn.block (rtPtr + R_T.encode.length) (v - (rtPtr + R_T.encode.length)) *
    Assn.free v r

section
attribute [local irreducible] compactOrderBound cylExtScrSpace cylExtOutCap

theorem cylMainMissB2_meets {w : ℕ} {m_rm : ℕ → ℕ} {T_rim : ℕ × ℕ → ℕ → ℕ}
    {p : Program} {f findRimP runExtP : ℕ}
    (hp_proc : p.procs[f]? = some (cylMainMissB2 findRimP runExtP))
    (hrim : Meets w p findRimP (findRimSpec w T_rim))
    (hext : Meets w p runExtP (cylRunExtRendSpec w)) :
    Meets w p f (cylMainMissB2Spec w m_rm T_rim) := by
  sep_enter ⟨u, G, J, T, Ω2, pad, R_rim, hdr2Ptr, sPadPtr, hdr0, tPtr, om2Ptr, hdrTail, r⟩ with
    hu hST hΩ4 hΩ_Gn hJn hJm hTn hTm hpad h4n hRimH hTrim_le hhp_eq htFit homFit hspFit hhdrFit hinfoFit hbW h2kW hhpFit
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (cylMainMissB2Spec w m_rm T_rim).post
        (u, G, J, T, Ω2, pad, R_rim, hdr2Ptr, sPadPtr, hdr0, tPtr, om2Ptr, hdrTail, r)
        [u, Ω2.length, infoPtr, hp] o.value) = postFn
  wr_set M := cylM m_rm u
  wr_set S_pad : Society := ⟨padLoops T Ω2 pad, Ω2⟩
  wr_set U := R_rim + (M * M + 1) * (G.size + 1)
  have hM3 : 3 ≤ M := three_le_compactOrderBound m_rm (cylK u)
  have hU_ge : 1 ≤ U := by
    have : 1 ≤ (M * M + 1) * (G.size + 1) := Nat.mul_pos (by wr_omega) (Nat.succ_pos _)
    wr_omega
  have hRim_U : T_rim (cylD u, cylB m_rm u) S_pad.size ≤ U := by wr_omega
  have hspB2_ge : T_rim (cylD u, cylB m_rm u) S_pad.size + 3700 * U ≤ cylMissB2Space R_rim M G.size := by
    unfold cylMissB2Space; dsimp only [U]; wr_omega
  wr_set T_r := T_rim (cylD u, cylB m_rm u) S_pad.size
  wr_set spRem1 := cylMissB2Space R_rim M G.size - T_r
  have hhpFit' : hp + T_r + spRem1 + 10 + r < 2 ^ w := by dsimp only [spRem1, T_r]; wr_omega
  have hM_lt : M < 2 ^ w := by
    have : M ≤ cylB m_rm u := by unfold cylB; change cylM m_rm u ≤ 3 * (2 * cylK u - 2 + cylM m_rm u); wr_omega
    wr_omega
  have h6u_lt : 6 * u + 16 < 2 ^ w := by unfold cylK at h2kW; wr_omega
  have h3u_lt : 3 * u + 7 < 2 ^ w := by wr_omega
  have h2k_lt' : 2 * cylK u < 2 ^ w := h2kW
  have hb_expr' : 3 * (cylK u + cylK u - 2 + M) < 2 ^ w := by
    have : 3 * (cylK u + cylK u - 2 + M) = cylB m_rm u := by
      unfold cylB; change 3 * (cylK u + cylK u - 2 + cylM m_rm u) = 3 * (2 * cylK u - 2 + cylM m_rm u); wr_omega
    wr_omega
  have h2km_lt : cylK u + cylK u - 2 + M < 2 ^ w := by wr_omega
  have hom2_fit : om2Ptr + 1 + Ω2.length < 2 ^ w := by simp [encList] at homFit; wr_omega
  sep_step; sep_step; sep_step -- mVal, hdr2Ptr, sPadPtr
  sep_step; sep_step -- tPtr, om2Ptr
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at htPtr_1 hom2Ptr_1
  subst tPtr_1 om2Ptr_1
  sep_step; sep_step -- k, d
  have hk_def : k = cylK u := by unfold cylK; wr_omega
  have hd_def : d = cylD u := by unfold cylD; wr_omega
  subst hk_def hd_def
  have hb_expr : 3 * (cylK u + cylK u - 2 + M) = cylB m_rm u := by
    unfold cylB; change 3 * (cylK u + cylK u - 2 + cylM m_rm u) = 3 * (2 * cylK u - 2 + cylM m_rm u); wr_omega
  sep_step -- b
  have hb_def : b = cylB m_rm u := by rw [hb, hb_expr]
  subst hb_def
  sep_apply (congrArg (Assn.free hp) (show cylMissB2Space R_rim M G.size + r = T_r + (spRem1 + r) by
    dsimp only [spRem1, T_r]; wr_omega))
  have hhp_sub : hp - sPadPtr = S_pad.encode.length := by wr_omega
  sep_step from (cylD u, cylB m_rm u, S_pad, spRem1 + r)
    with hout_lo hout_hi hhp1_hi hA_valid -- hp1 := findRimP(...)
  sep_step -- aPtr := mem[hp]
  have hA_enc_le : A.encode.length ≤ R_rim := by wr_omega
  have hA_len : A.encode.length = 4 + A.rim.length + A.rimEdges.length +
      A.insideVerts.length + A.insideEdges.length := by
    simp [RimAnswer.encode, encList]; ring
  have hA_sum : A.rim.length + A.insideVerts.length + A.insideEdges.length ≤ R_rim := by wr_omega
  have hSizes := cyl_miss_graph_sizes (G := G) (J := J) (T := T) (Ω := Ω2) (M := M) (pad := pad)
    (cLen := A.rim.length) (wLen := A.insideVerts.length) (ehLen := A.insideEdges.length) (R_rim := R_rim)
    hM3 hΩ_Gn (by wr_omega) hJn hJm hTn hTm hpad hA_sum
  wr_set scrSp := cylExtScrSpace T.n T.m Ω2.length A.rim.length A.insideEdges.length
  wr_set outCap := cylExtOutCap T.n T.m Ω2.length A.rim.length A.insideVerts.length A.insideEdges.length
  have hscr_le : scrSp ≤ 3000 * U := hSizes.2.2.2.2.2.2.2.1
  have hout_le : outCap ≤ 700 * U := hSizes.2.2.2.2.2.2.2.2
  have hcapE_le : T.m + 2 * Ω2.length + 2 * A.rim.length ≤ 12 * U := hSizes.2.2.2.2.2.2.1
  have hspRem_ge : scrSp + outCap ≤ spRem1 := by dsimp only [spRem1, T_r]; wr_omega
  sep_apply (congrArg (Assn.free hp1) (show spRem1 + r = (scrSp + outCap) + ((spRem1 - (scrSp + outCap)) + r) by wr_omega))
  sep_apply (show Assn.list om2Ptr (encList Ω2) = (om2Ptr ↦ Ω2.length) * Assn.list (om2Ptr + 1) Ω2 by
    simp [encList, Assn.list_cons])
  sep_step from (T, Ω2, cylD u, pad, A, (spRem1 - (scrSp + outCap)) + r)
    with hRT_len hRT_rend hRT_cyl hRT_dep -- hp2 := runExtP(...)
  sep_apply (show (om2Ptr ↦ Ω2.length) * Assn.list (om2Ptr + 1) Ω2 = Assn.list om2Ptr (encList Ω2) by
    simp [encList, Assn.list_cons])
  have hblk_rim : (hp ↦ outPtr) * (hp + 1 ↦ A.encode.length) *
      Assn.block (hp + 2) (outPtr - (hp + 2)) * Assn.list outPtr A.encode *
      Assn.block (outPtr + A.encode.length) (hp1 - (outPtr + A.encode.length)) *
      Assn.block hp1 scrSp ≤ Assn.block hp (hp1 + scrSp - hp) := by
    calc _ ≤ Assn.block hp 1 * Assn.block (hp + 1) 1 *
              Assn.block (hp + 2) (outPtr - (hp + 2)) * Assn.block outPtr A.encode.length *
              Assn.block (outPtr + A.encode.length) (hp1 - (outPtr + A.encode.length)) *
              Assn.block hp1 scrSp :=
            Assn.mul_le_mul_of_le
              (Assn.mul_le_mul_of_le
                (Assn.mul_le_mul_of_le
                  (Assn.mul_le_mul_of_le
                    (Assn.mul_le_mul_of_le (cylM_pt_le_block _ _) (cylM_pt_le_block _ _))
                    le_rfl)
                  (Assn.list_le_block rfl))
                le_rfl)
              le_rfl
      _ = Assn.block hp (hp1 + scrSp - hp) := by
          rw [cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega),
            cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega), cylM_block_merge (by wr_omega)]
          exact congrArg (Assn.block hp) (by wr_omega)
  sep_apply hblk_rim
  sep_apply cylM_free_drop
  have hhp2_le : hp2 ≤ hp + cylMissB2Space R_rim (cylM m_rm u) G.size := by
    dsimp only [T_r, spRem1, scrSp, outCap, M] at *; wr_omega
  sep_step -- return hp2
  subst hPost
  sep_exists infoPtr, hp, (hp1 + scrSp), R
  · unfold cylMissB2Cost
    have hTsz_le : T.n + T.m ≤ 8 * (M * M * G.size) := by
      have : 8 * M * M * G.size = 8 * (M * M * G.size) := by ring
      have := hSizes.2.1; change T.n + T.m ≤ _ at this; wr_omega
    have hMMN : M * M * G.size ≤ U := by
      have : M * M * G.size ≤ (M * M + 1) * (G.size + 1) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
      wr_omega
    wr_omega

end

end

end MinorDecomp

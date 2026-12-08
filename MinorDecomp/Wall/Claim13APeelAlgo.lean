module

public import MinorDecomp.Wall.Claim13AHelpers
public import MinorDecomp.Wram.Incidence
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-Time Word-RAM Apex-Peeling Phase (Claim 13.A, `[RS95, (9.4), (9.6)]`)

This file implements and verifies the deterministic apex-peeling phase of **Claim 13.A**
(`claim:flat-wall`, Section 13):

1. `claim13ABuildOffInc`: zeroes reusable buffers `gOffBuf` (`2 + 2 * m` words) and `incBuf`
   (`n + 1 + 4 * m` words), builds `(offWallGraph G we mz).encode`, and constructs its CSR
   incidence arrays via `incBuild` in `O(G.n + G.m + 1)` time.
2. `claim13AScanNonDiv`: scans all `t = claim13AT p` candidate `(2h + 3) × (2h + 3)` subwalls of
   `W` using `markSubwallMasks`, `diffMask`, and `escapeBfs`, recording up to `k = theorem_9_3_boundK p`
   non-dividing subwalls into `inId` and `subId` via `paintMask` in `O_p(G.n + G.m + 1)` time.
3. `claim13APeelRound`: executes one apex-peeling round inside a single contiguous scratch block
   `Assn.block ws (peelWsSize G.n G.m k)`: rebuilds `G_off` + CSR, scans for non-dividing
   candidate subwalls, and if `k` are found runs `spiderFindApex` to peel one new apex vertex
   into `mz` and `zList`.
4. `claim13APeelLoop`: runs up to `apexMax = p.choose 2` peeling rounds in total time
   `O_p(G.n + G.m + 1)`. Whenever `G` has no `K_p`-minor (`2 ≤ p`), `claim13A_peel_termination`
   guarantees termination with `< p.choose 2` peeled vertices and `< theorem_9_3_boundK p`
   non-dividing candidate subwalls.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

local notation "V(" G ")" => _root_.Graph.vertexSet G
local notation "E(" G ")" => _root_.Graph.edgeSet G

namespace MinorDecomp.Wall

/-! ## 1. Block Split / Merge / Collapse Helpers -/

lemma block_add_eq (p a b : ℕ) :
    Assn.block p (a + b) = Assn.block p a * Assn.block (p + a) b := by
  apply le_antisymm
  · simp only [Assn.block]
    refine iSup_le fun L => Assn.pure_mul_le.mpr fun hL => ?_
    have h1 : (L.take a).length = a := by simp [hL]
    have h2 : (L.drop a).length = b := by simp [hL]
    have hsp : L = L.take a ++ L.drop a := (List.take_append_drop a L).symm
    calc Assn.list p L = Assn.list p (L.take a ++ L.drop a) := by rw [← hsp]
      _ = Assn.list p (L.take a) * Assn.list (p + a) (L.drop a) := by
          rw [Assn.list_append, h1]
      _ ≤ (⨆ l, ⌜l.length = a⌝ * Assn.list p l) *
          (⨆ l, ⌜l.length = b⌝ * Assn.list (p + a) l) :=
          Assn.mul_le_mul_of_le
            (Assn.le_iSup_of (L.take a) (Assn.le_pure_mul h1 le_rfl))
            (Assn.le_iSup_of (L.drop a) (Assn.le_pure_mul h2 le_rfl))
  · simp only [Assn.block]
    rw [Assn.iSup_mul]
    refine iSup_le fun l1 => ?_
    rw [Assn.mul_iSup]
    refine iSup_le fun l2 => ?_
    calc (⌜l1.length = a⌝ * Assn.list p l1) * (⌜l2.length = b⌝ * Assn.list (p + a) l2)
        = ⌜l1.length = a ∧ l2.length = b⌝ * (Assn.list p l1 * Assn.list (p + a) l2) := by
          rw [Assn.pure_and]; ac_rfl
      _ ≤ ⨆ l, ⌜l.length = a + b⌝ * Assn.list p l := by
          refine Assn.pure_mul_le.mpr fun ⟨h1, h2⟩ => ?_
          refine Assn.le_iSup_of (l1 ++ l2) (Assn.le_pure_mul (by simp [h1, h2]) ?_)
          rw [Assn.list_append, h1]

lemma block_merge_eq {p q a b : ℕ} (hq : q = p + a) :
    Assn.block p a * Assn.block q b = Assn.block p (a + b) := by
  subst hq; exact (block_add_eq p a b).symm

lemma collapse_offGraph_buf {p m : ℕ} {G_off : Graph} (hm : G_off.m ≤ m) :
    Assn.list p G_off.encode * Assn.block (p + 1 + 1 + (G_off.m + G_off.m)) (m + m - (G_off.m + G_off.m)) ≤
      Assn.block p (2 + (m + m)) := by
  have hlen : G_off.encode.length = 2 + (G_off.m + G_off.m) := by
    rw [encode_eq_cons]; simp [length_edgeCells, Graph.m]; wr_omega
  calc _ ≤ Assn.block p (2 + (G_off.m + G_off.m)) *
          Assn.block (p + 1 + 1 + (G_off.m + G_off.m)) (m + m - (G_off.m + G_off.m)) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block hlen) le_rfl
    _ = Assn.block p (2 + (m + m)) := by
        rw [block_merge_eq (by wr_omega)]; congr 1; wr_omega

lemma collapse_offInc_buf {p n m : ℕ} {G_off : Graph} (hG : G_off.IsValid)
    (hn : G_off.n = n) (hm : G_off.m ≤ m) :
    incAssn p (p + n + 1) (p + n + 1 + (G_off.m + G_off.m)) G_off *
      Assn.block (p + (n + 1 + (G_off.m + G_off.m) + (G_off.m + G_off.m)))
        (m + m + (m + m) - (G_off.m + G_off.m + (G_off.m + G_off.m))) ≤
      Assn.block p (n + 1 + (m + m) + (m + m)) := by
  rw [incAssn_eq_lists]
  have ho : (offsets G_off.n (incNbrList G_off)).length = n + 1 := by
    rw [length_offsets, hn]
  have hnb : (targets G_off.n (incNbrList G_off)).length = G_off.m + G_off.m := by
    rw [length_targets, start_incNbrList_eq hG]
  have heb : (targets G_off.n (incEidList G_off)).length = G_off.m + G_off.m := by
    rw [length_targets, start_incEidList_eq, start_incNbrList_eq hG]
  calc _ ≤ (Assn.block p (n + 1) * Assn.block (p + n + 1) (G_off.m + G_off.m) *
          Assn.block (p + n + 1 + (G_off.m + G_off.m)) (G_off.m + G_off.m)) *
          Assn.block (p + (n + 1 + (G_off.m + G_off.m) + (G_off.m + G_off.m)))
            (m + m + (m + m) - (G_off.m + G_off.m + (G_off.m + G_off.m))) :=
        Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le (Assn.list_le_block ho) (Assn.list_le_block hnb))
            (Assn.list_le_block heb))
          le_rfl
    _ = Assn.block p (n + 1 + (m + m) + (m + m)) := by
        rw [block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
        congr 1; wr_omega

/-! ## 2. `claim13ABuildOffInc`: Build `offWallGraph` and its CSR Incidence Arrays -/

/-- Zero reusable buffers `gOffBuf` (`2 + 2*m` words) and `incBuf` (`n + 1 + 4*m` words),
emit `(offWallGraph G we mz).encode` at `gOffBuf`, and build its CSR incidence arrays at `incBuf`. -/
wram_def claim13ABuildOffInc (zeroP buildOffP incBuildP : ℕ)
    (g, n, m, we, mz, gOffBuf, incBuf) {
  m2 := m + m
  gLen := 1 + 1 + m2
  incLen := n + 1 + m2 + m2
  tmp := zeroP(gOffBuf, gLen)
  tmp := zeroP(incBuf, incLen)
  mOff := buildOffP(g, we, mz, gOffBuf)
  endP := incBuildP(gOffBuf, incBuf)
  return mOff
}

def claim13ABuildOffIncCost (n m : ℕ) : ℕ :=
  120 * n + 600 * m + 600

def claim13ABuildOffIncSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ) where
  pre := fun (G, we, mz) args =>
    ⨆ (g : ℕ) (pWe : ℕ) (pMz : ℕ) (gOffBuf : ℕ) (incBuf : ℕ),
      ⌜args = [g, G.n, G.m, pWe, pMz, gOffBuf, incBuf] ∧
        G.IsValid ∧ we.length = G.m ∧ mz.length = G.n ∧
        g + 1 + 1 + (G.m + G.m) < 2 ^ w ∧
        pWe + G.m < 2 ^ w ∧ pMz + G.n < 2 ^ w ∧
        gOffBuf + 2 + (G.m + G.m) < 2 ^ w ∧
        incBuf + G.n + 1 + (G.m + G.m) + (G.m + G.m) < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list g G.encode * Assn.list pWe we * Assn.list pMz mz *
      Assn.block gOffBuf (2 + (G.m + G.m)) *
      Assn.block incBuf (G.n + 1 + (G.m + G.m) + (G.m + G.m))
  post := fun (G, we, mz) args mOff =>
    let G_off := offWallGraph G we mz
    ⨆ (g : ℕ) (pWe : ℕ) (pMz : ℕ) (gOffBuf : ℕ) (incBuf : ℕ),
      ⌜args = [g, G.n, G.m, pWe, pMz, gOffBuf, incBuf] ∧ mOff = G_off.m⌝ *
      Assn.list g G.encode * Assn.list pWe we * Assn.list pMz mz *
      Assn.list gOffBuf G_off.encode *
      Assn.block (gOffBuf + 1 + 1 + (G_off.m + G_off.m)) (G.m + G.m - (G_off.m + G_off.m)) *
      incAssn incBuf (incBuf + G.n + 1) (incBuf + G.n + 1 + (G_off.m + G_off.m)) G_off *
      Assn.block (incBuf + (G.n + 1 + (G_off.m + G_off.m) + (G_off.m + G_off.m)))
        (G.m + G.m + (G.m + G.m) - (G_off.m + G_off.m + (G_off.m + G_off.m)))

private lemma tank_le_block_gc (p len : ℕ) :
    Assn.tank p len ≤ Assn.block p len * Assn.gc := by
  unfold Assn.tank Assn.free
  exact Assn.mul_le_mul_of_le (Assn.list_le_block (by simp)) (Assn.credits_le_gc (by wr_omega))

private class PullListFree (a n : ℕ) (Hs : List Assn) (Hs' : outParam (List Assn)) : Prop where
  perm : Hs.Perm (Assn.list a (List.replicate n 0) :: Hs')

private instance (a n : ℕ) (Hs : List Assn) :
    PullListFree a n (Assn.list a (List.replicate n 0) :: Hs) Hs where
  perm := List.Perm.refl _

private theorem pull_free_to_tank {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {a n : ℕ} {Hs Hs' : List Assn} [hp : PullListFree a n Hs Hs']
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l (c - (n : ℤ)) (Assn.tank a n :: Hs') s Q) :
    SE w p names l c Hs s Q := by
  unfold SE at h ⊢
  have hprod : Hs.prod = Assn.list a (List.replicate n 0) * Hs'.prod := by
    rw [hp.perm.prod_eq, List.prod_cons]
  have heq : (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) =
      (fun ρ => ⌜ρ = argRegs l⌝ * $ (c - (n : ℤ)) * (Assn.tank a n :: Hs').prod) := by
    funext ρ
    rw [hprod, List.prod_cons, Assn.tank, Assn.free]
    have hcr : $ c = $ (c - (n : ℤ)) * $ (n : ℤ) := by
      rw [← Assn.credits_add]; congr 1; wr_omega
    rw [hcr]; ac_rfl
  rwa [heq]

theorem claim13ABuildOffInc_meets {w : ℕ} {prog : Program} {f zeroP buildOffP incBuildP : ℕ}
    (hproc : prog.procs[f]? = some (claim13ABuildOffInc zeroP buildOffP incBuildP))
    (hzero : Meets w prog zeroP ((zeroBlockSpec w).withCost fun len _ => 40 * len + 35))
    (hbuild : Meets w prog buildOffP ((buildOffWallGraphSpec w).withCost fun (G, _, _) _ =>
      120 * G.m + 80))
    (hinc : Meets w prog incBuildP ((incBuildSpec w).withCost fun (G, _) _ =>
      incBuildCost G.n G.m)) :
    Meets w prog f ((claim13ABuildOffIncSpec w).withCost fun (G, _, _) _ =>
      claim13ABuildOffIncCost G.n G.m) := by
  sep_enter ⟨G, we, mz⟩ with hG hwe hmz hgfit hwefit hmzfit hgofffit hincfit hw2
  wr_set G_off := offWallGraph G we mz
  have hGoff_val : G_off.IsValid := offWallGraph_isValid hG we mz
  have hGoff_n : G_off.n = G.n := rfl
  have hGoff_m : G_off.m ≤ G.m := offWallGraph_m_le G we mz
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step -- m2 := m + m
  sep_step -- gLen := 1 + 1 + m2
  sep_step -- incLen := n + 1 + m2 + m2
  sep_step from (2 + (G.m + G.m)) -- zeroP(gOffBuf, gLen)
  sep_step from (G.n + 1 + (G.m + G.m) + (G.m + G.m)) -- zeroP(incBuf, incLen)
  sep_step from (G, we, mz) with hmOff -- mOff := buildOffP(g, we, mz, gOffBuf)
  have hmOff_eq : mOff = G_off.m := hmOff
  subst hmOff_eq
  -- Pay `(G.n + 1 + 4 * G.m)` credits to upgrade `Assn.list incBuf (replicate ... 0)` to `Assn.tank`
  wr_set sInc := G.n + 1 + (G.m + G.m) + (G.m + G.m)
  apply pull_free_to_tank (a := incBuf) (n := sInc)
  have htank_eq : Assn.tank incBuf sInc =
      Assn.tank incBuf (G_off.n + 1 + (G_off.m + G_off.m) + (G_off.m + G_off.m) +
        (G.m + G.m + (G.m + G.m) - (G_off.m + G_off.m + (G_off.m + G_off.m)))) := by
    congr 1; dsimp only [sInc, hGoff_n]; wr_omega
  sep_apply htank_eq
  sep_step from (G_off, G.m + G.m + (G.m + G.m) - (G_off.m + G_off.m + (G_off.m + G_off.m))) -- incBuildP
  sep_apply tank_le_block_gc (incBuf + (G_off.n + 1 + (G_off.m + G_off.m) + (G_off.m + G_off.m)))
    (G.m + G.m + (G.m + G.m) - (G_off.m + G_off.m + (G_off.m + G_off.m)))
  have hinc_le : incBuildCost G_off.n G_off.m ≤ incBuildCost G.n G.m := by
    unfold incBuildCost; rw [hGoff_n]; wr_omega
  sep_run
  have hinc_le_z : (incBuildCost G_off.n G_off.m : ℤ) ≤ (incBuildCost G.n G.m : ℤ) := by
    exact_mod_cast hinc_le
  have htot : (claim13ABuildOffIncCost G.n G.m : ℤ) = 120 * G.n + 600 * G.m + 600 := by
    unfold claim13ABuildOffIncCost; push_cast; ring
  have hinc_eq : (incBuildCost G.n G.m : ℤ) = 181 * G.m + 30 * G.n + 140 := by
    unfold incBuildCost; push_cast; ring
  have hs_eq : (sInc : ℤ) = G.n + 1 + 4 * G.m := by
    dsimp only [sInc]; push_cast; ring
  wr_omega

/-! ## 3. `claim13AScanNonDiv`: Scan All `t` Candidate Subwalls for Non-Dividing Ones -/

/-- Pure helper: extending `SubwallLabels` when painting one more disjoint subwall `H_new`
with label `c + 1`. -/
lemma subwallLabels_extend' {n c : ℕ}
    {H_sel : Fin c → GM13.Wall ℕ ℕ} {H_new : GM13.Wall ℕ ℕ}
    {inId subId M_in M_sub : List ℕ}
    (hLab : SubwallLabels n c H_sel inId subId)
    (hIn_le : ∀ v < n, inId.getD v 0 ≤ c)
    (hSub_le : ∀ v < n, subId.getD v 0 ≤ c)
    (hMin_len : M_in.length = n) (hMsub_len : M_sub.length = n)
    (hMin_set : markSet M_in = H_new.insideVerts)
    (hMsub_set : markSet M_sub = V(H_new.graph))
    (hdisj : ∀ i : Fin c, Disjoint V((H_sel i).graph) V(H_new.graph)) :
    let H_ext : Fin (c + 1) → GM13.Wall ℕ ℕ := fun i =>
      if h : i.1 < c then H_sel ⟨i.1, h⟩ else H_new
    SubwallLabels n (c + 1) H_ext
      (paintMaskPrefix M_in inId (c + 1) n)
      (paintMaskPrefix M_sub subId (c + 1) n) ∧
    (∀ v < n, (paintMaskPrefix M_in inId (c + 1) n).getD v 0 ≤ c + 1) ∧
    (∀ v < n, (paintMaskPrefix M_sub subId (c + 1) n).getD v 0 ≤ c + 1) := by
  intro H_ext
  rcases hLab with ⟨hInLen, hSubLen, hInSpec, hSubSpec⟩
  refine ⟨⟨by rw [length_paintMaskPrefix, hInLen], by rw [length_paintMaskPrefix, hSubLen], ?_, ?_⟩, ?_, ?_⟩
  · intro v hv i
    rw [getD_paintMaskPrefix M_in inId (c + 1) n v (by wr_omega)]
    have hM_iff : M_in.getD v 0 ≠ 0 ↔ v ∈ H_new.insideVerts := by
      have := Set.ext_iff.mp hMin_set v
      simp only [markSet, Set.mem_ofPred_eq, hMin_len, hv, true_and] at this
      exact this
    dsimp only [H_ext]
    by_cases hc : v < n ∧ M_in.getD v 0 ≠ 0 <;> by_cases hi : i.1 < c
    · rw [ite_eq_left_iff.mpr (fun h => (h hc).elim)]; simp only [hi, ↓reduceDIte]
      have hv_new : v ∈ H_new.insideVerts := hM_iff.mp hc.2
      exact ⟨fun h => by wr_omega, fun hv_i =>
        (Set.disjoint_left.mp (hdisj ⟨i.1, hi⟩) hv_i.1 hv_new.1).elim⟩
    · rw [ite_eq_left_iff.mpr (fun h => (h hc).elim)]; simp only [hi, ↓reduceDIte]
      have := i.2
      exact ⟨fun _ => hM_iff.mp hc.2, fun _ => by wr_omega⟩
    · rw [ite_eq_right_iff.mpr (fun h => (hc h).elim)]; simp only [hi, ↓reduceDIte]
      exact hInSpec v hv ⟨i.1, hi⟩
    · rw [ite_eq_right_iff.mpr (fun h => (hc h).elim)]; simp only [hi, ↓reduceDIte]
      have hv_not_new : v ∉ H_new.insideVerts := fun h => hc ⟨hv, hM_iff.mpr h⟩
      have hle := hIn_le v hv
      have := i.2
      exact ⟨fun h => by wr_omega, fun hv_new => (hv_not_new hv_new).elim⟩
  · intro v hv i
    rw [getD_paintMaskPrefix M_sub subId (c + 1) n v (by wr_omega)]
    have hM_iff : M_sub.getD v 0 ≠ 0 ↔ v ∈ V(H_new.graph) := by
      have := Set.ext_iff.mp hMsub_set v
      simp only [markSet, Set.mem_ofPred_eq, hMsub_len, hv, true_and] at this
      exact this
    dsimp only [H_ext]
    by_cases hc : v < n ∧ M_sub.getD v 0 ≠ 0 <;> by_cases hi : i.1 < c
    · rw [ite_eq_left_iff.mpr (fun h => (h hc).elim)]; simp only [hi, ↓reduceDIte]
      exact ⟨fun h => by wr_omega, fun hv_i =>
        (Set.disjoint_left.mp (hdisj ⟨i.1, hi⟩) hv_i (hM_iff.mp hc.2)).elim⟩
    · rw [ite_eq_left_iff.mpr (fun h => (h hc).elim)]; simp only [hi, ↓reduceDIte]
      have := i.2
      exact ⟨fun _ => hM_iff.mp hc.2, fun _ => by wr_omega⟩
    · rw [ite_eq_right_iff.mpr (fun h => (hc h).elim)]; simp only [hi, ↓reduceDIte]
      exact hSubSpec v hv ⟨i.1, hi⟩
    · rw [ite_eq_right_iff.mpr (fun h => (hc h).elim)]; simp only [hi, ↓reduceDIte]
      have hv_not_new : v ∉ V(H_new.graph) := fun h => hc ⟨hv, hM_iff.mpr h⟩
      have hle := hSub_le v hv
      have := i.2
      exact ⟨fun h => by wr_omega, fun hv_new => (hv_not_new hv_new).elim⟩
  · intro v hv
    rw [getD_paintMaskPrefix M_in inId (c + 1) n v (by wr_omega)]
    split_ifs
    · exact le_rfl
    · have := hIn_le v hv; wr_omega
  · intro v hv
    rw [getD_paintMaskPrefix M_sub subId (c + 1) n v (by wr_omega)]
    split_ifs
    · exact le_rfl
    · have := hSub_le v hv; wr_omega

/-- Single iteration of candidate-subwall scanning: inspect candidate subwall `a` (`r0 = (a + 1) * step`),
run `escapeBfs`, and if non-dividing and `ndCnt < k` paint label `ndCnt + 1` into `inId` and `subId`.
Returns the updated count `ndCnt'`. -/
wram_def claim13AScanNonDivStep (zeroP markSubP diffP escBfsP paintP : ℕ)
    (n, q, hp, step, j0, k, oh, vh, ov, vv, oOff, bOff, mW,
     mSub, mPer, mIn, mTgt, work, pathBuf, inId, subId, a, ndCnt) {
  r0 := (a + 1) * step
  tmp := markSubP(n, q, hp, r0, j0, oh, vh, ov, vv, mSub, mPer, mIn)
  tmp := zeroP(mTgt, n)
  tmp := diffP(n, mW, mSub, mTgt)
  tmp := zeroP(work, n + n)
  tmp := zeroP(pathBuf, n)
  len := escBfsP(oOff, bOff, n, mIn, mTgt, mW, work, pathBuf)
  if len {
    if ndCnt < k {
      tmp := paintP(n, mIn, inId, ndCnt + 1)
      tmp := paintP(n, mSub, subId, ndCnt + 1)
      return ndCnt + 1
    } else {
      return ndCnt
    }
  } else {
    return ndCnt
  }
}

/-- Scan all `t` candidate `(2h + 3) × (2h + 3)` subwalls of `W` (`r0 = (a + 1) * step`), testing
each for an escape path in `G_off` and painting up to `k` non-dividing subwalls into `inId`/`subId`. -/
wram_def claim13AScanNonDiv (zeroP stepP : ℕ)
    (n, q, hp, t, step, j0, k, oh, vh, ov, vv, oOff, bOff, mW,
     mSub, mPer, mIn, mTgt, work, pathBuf, inId, subId) {
  tmp := zeroP(inId, n)
  tmp := zeroP(subId, n)
  ndCnt := 0
  for a in 0 .. t {
    ndCnt := stepP(n, q, hp, step, j0, k, oh, vh, ov, vv, oOff, bOff, mW,
      mSub, mPer, mIn, mTgt, work, pathBuf, inId, subId, a, ndCnt)
  }
  return ndCnt
}

def claim13AScanNonDivStepCost (n m : ℕ) : ℕ :=
  markSubwallMasksCost n m + (40 * n + 35) + (60 * n + 30) +
  (40 * (n + n) + 35) + (40 * n + 35) + escapeBfsCost n m +
  2 * (55 * n + 35) + 180

def claim13AScanNonDivCost (n m t : ℕ) : ℕ :=
  2 * (40 * n + 35) + t * (claim13AScanNonDivStepCost n m + 60) + 120

structure ScanNonDivArg where
  G : Graph
  hG : G.IsValid
  p : ℕ
  h : ℕ
  W : Wall G (claim13AHeight p h) (claim13AHeight p h)
  H_drawn : GM13.DrawnWall ℕ ℕ
  H_sub : Fin (claim13AT p) → GM13.Wall ℕ ℕ
  we : List ℕ
  mz : List ℕ
  Z : Set ℕ
  k : ℕ
  M_W : List ℕ
  M_sub : List ℕ
  M_per : List ℕ
  M_in : List ℕ
  M_tgt : List ℕ
  pathBuf : List ℕ
  inId : List ℕ
  subId : List ℕ

open Classical in
def claim13AScanNonDivSpec (w : ℕ) : Spec ScanNonDivArg where
  pre := fun a args =>
    let Q := claim13AHeight a.p a.h
    let G_off := offWallGraph a.G a.we a.mz
    ⨆ (oh : ℕ) (vh : ℕ) (ov : ℕ) (vv : ℕ) (oOff : ℕ) (bOff : ℕ) (mW : ℕ)
      (mSub : ℕ) (mPer : ℕ) (mIn : ℕ) (mTgt : ℕ) (work : ℕ) (pPath : ℕ)
      (pInId : ℕ) (pSubId : ℕ),
      ⌜args = [a.G.n, Q, 2 * a.h + 3, claim13AT a.p, claim13AStep a.p a.h, claim13AJ0 a.p a.h, a.k,
          oh, vh, ov, vv, oOff, bOff, mW, mSub, mPer, mIn, mTgt, work, pPath, pInId, pSubId] ∧
        a.H_drawn.graph ≤ a.G.toGMGraph a.hG ∧
        (∀ j < a.G.m, a.we.getD j 0 ≠ 0 ↔ j ∈ E(a.H_drawn.graph)) ∧
        (∀ v < a.G.n, a.mz.getD v 0 ≠ 0 ↔ v ∈ a.Z) ∧
        (∀ b : Fin (claim13AT a.p), GM13.IsProperSubwallOf (a.H_sub b) a.H_drawn.toWall) ∧
        Pairwise (fun b₁ b₂ : Fin (claim13AT a.p) => Disjoint V((a.H_sub b₁).graph) V((a.H_sub b₂).graph)) ∧
        (∀ b : Fin (claim13AT a.p),
          (candSubwall a.W b).verts = V((a.H_sub b).graph) ∧
          (candSubwall a.W b).perimeterVerts = V((a.H_sub b).perimeter) ∧
          (candSubwall a.W b).insideVerts = (a.H_sub b).insideVerts) ∧
        a.M_W.length = a.G.n ∧ markSet a.M_W = V(a.H_drawn.graph) ∧
        a.M_sub.length = a.G.n ∧ a.M_per.length = a.G.n ∧ a.M_in.length = a.G.n ∧
        a.M_tgt.length = a.G.n ∧ a.pathBuf.length = a.G.n ∧
        a.inId.length = a.G.n ∧ a.subId.length = a.G.n ∧
        claim13AT a.p < 2 ^ w ∧ a.k + 1 < 2 ^ w ∧ Q < 2 ^ w ∧
        oh + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
        vh + start (wallHorizVerts a.W) (Q * (2 * Q - 1)) < 2 ^ w ∧
        ov + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
        vv + start (wallVertVerts a.W) ((Q - 1) * (2 * Q)) < 2 ^ w ∧
        oOff + a.G.n + 1 < 2 ^ w ∧
        bOff + start (incNbrList G_off) a.G.n < 2 ^ w ∧
        mW + a.G.n < 2 ^ w ∧ mSub + a.G.n < 2 ^ w ∧ mPer + a.G.n < 2 ^ w ∧
        mIn + a.G.n < 2 ^ w ∧ mTgt + a.G.n < 2 ^ w ∧
        work + a.G.n + a.G.n < 2 ^ w ∧ pPath + a.G.n < 2 ^ w ∧
        pInId + a.G.n < 2 ^ w ∧ pSubId + a.G.n < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.adj oh vh (Q * (2 * Q - 1)) (wallHorizVerts a.W) *
      Assn.adj ov vv ((Q - 1) * (2 * Q)) (wallVertVerts a.W) *
      Assn.adj oOff bOff a.G.n (incNbrList G_off) *
      Assn.list mW a.M_W * Assn.list mSub a.M_sub * Assn.list mPer a.M_per *
      Assn.list mIn a.M_in * Assn.list mTgt a.M_tgt *
      Assn.block work (a.G.n + a.G.n) * Assn.list pPath a.pathBuf *
      Assn.list pInId a.inId * Assn.list pSubId a.subId
  post := fun a args ndCnt =>
    let Q := claim13AHeight a.p a.h
    let G_off := offWallGraph a.G a.we a.mz
    let G' := GM09.subgraphUnion (a.G.toGMGraph a.hG)
      ((a.G.toGMGraph a.hG).induce (V(a.G.toGMGraph a.hG) \ a.Z)) a.H_drawn.graph
    ⨆ (oh : ℕ) (vh : ℕ) (ov : ℕ) (vv : ℕ) (oOff : ℕ) (bOff : ℕ) (mW : ℕ)
      (mSub : ℕ) (mPer : ℕ) (mIn : ℕ) (mTgt : ℕ) (work : ℕ) (pPath : ℕ)
      (pInId : ℕ) (pSubId : ℕ)
      (M_sub' : List ℕ) (M_per' : List ℕ) (M_in' : List ℕ) (M_tgt' : List ℕ)
      (pathBuf' : List ℕ) (inId' : List ℕ) (subId' : List ℕ),
      ⌜args = [a.G.n, Q, 2 * a.h + 3, claim13AT a.p, claim13AStep a.p a.h, claim13AJ0 a.p a.h, a.k,
          oh, vh, ov, vv, oOff, bOff, mW, mSub, mPer, mIn, mTgt, work, pPath, pInId, pSubId] ∧
        ndCnt ≤ a.k ∧
        M_sub'.length = a.G.n ∧ M_per'.length = a.G.n ∧ M_in'.length = a.G.n ∧
        M_tgt'.length = a.G.n ∧ pathBuf'.length = a.G.n ∧
        inId'.length = a.G.n ∧ subId'.length = a.G.n ∧
        (∃ sel : Fin ndCnt → Fin (claim13AT a.p),
          StrictMono sel ∧
          (∀ i : Fin ndCnt, GM13.IsNonDividingSubwall G' a.H_drawn.toWall (a.H_sub (sel i))) ∧
          SubwallLabels a.G.n ndCnt (fun i => a.H_sub (sel i)) inId' subId') ∧
        (ndCnt < a.k →
          (Finset.univ.filter fun b : Fin (claim13AT a.p) =>
            GM13.IsNonDividingSubwall G' a.H_drawn.toWall (a.H_sub b)).card < a.k)⌝ *
      Assn.adj oh vh (Q * (2 * Q - 1)) (wallHorizVerts a.W) *
      Assn.adj ov vv ((Q - 1) * (2 * Q)) (wallVertVerts a.W) *
      Assn.adj oOff bOff a.G.n (incNbrList G_off) *
      Assn.list mW a.M_W * Assn.list mSub M_sub' * Assn.list mPer M_per' *
      Assn.list mIn M_in' * Assn.list mTgt M_tgt' *
      Assn.block work (a.G.n + a.G.n) * Assn.list pPath pathBuf' *
      Assn.list pInId inId' * Assn.list pSubId subId'

structure ScanPtrs where
  oh : ℕ
  vh : ℕ
  ov : ℕ
  vv : ℕ
  oOff : ℕ
  bOff : ℕ
  mW : ℕ
  mSub : ℕ
  mPer : ℕ
  mIn : ℕ
  mTgt : ℕ
  work : ℕ
  pPath : ℕ
  pInId : ℕ
  pSubId : ℕ

open Classical in
def claim13AScanNonDivStepSpec (w : ℕ) : Spec (ScanNonDivArg × ScanPtrs × ℕ × ℕ) where
  pre := fun (arg, pt, aIdx, ndCnt) args =>
    let Q := claim13AHeight arg.p arg.h
    let G_off := offWallGraph arg.G arg.we arg.mz
    let G' := GM09.subgraphUnion (arg.G.toGMGraph arg.hG)
      ((arg.G.toGMGraph arg.hG).induce (V(arg.G.toGMGraph arg.hG) \ arg.Z)) arg.H_drawn.graph
    ⌜args = [arg.G.n, Q, 2 * arg.h + 3, claim13AStep arg.p arg.h, claim13AJ0 arg.p arg.h, arg.k,
        pt.oh, pt.vh, pt.ov, pt.vv, pt.oOff, pt.bOff, pt.mW, pt.mSub, pt.mPer, pt.mIn, pt.mTgt,
        pt.work, pt.pPath, pt.pInId, pt.pSubId, aIdx, ndCnt] ∧
      aIdx < claim13AT arg.p ∧ ndCnt ≤ arg.k ∧
      arg.H_drawn.graph ≤ arg.G.toGMGraph arg.hG ∧
      (∀ j < arg.G.m, arg.we.getD j 0 ≠ 0 ↔ j ∈ E(arg.H_drawn.graph)) ∧
      (∀ v < arg.G.n, arg.mz.getD v 0 ≠ 0 ↔ v ∈ arg.Z) ∧
      (∀ b : Fin (claim13AT arg.p), GM13.IsProperSubwallOf (arg.H_sub b) arg.H_drawn.toWall) ∧
      Pairwise (fun b₁ b₂ : Fin (claim13AT arg.p) => Disjoint V((arg.H_sub b₁).graph) V((arg.H_sub b₂).graph)) ∧
      (∀ b : Fin (claim13AT arg.p),
        (candSubwall arg.W b).verts = V((arg.H_sub b).graph) ∧
        (candSubwall arg.W b).perimeterVerts = V((arg.H_sub b).perimeter) ∧
        (candSubwall arg.W b).insideVerts = (arg.H_sub b).insideVerts) ∧
      arg.M_W.length = arg.G.n ∧ markSet arg.M_W = V(arg.H_drawn.graph) ∧
      arg.M_sub.length = arg.G.n ∧ arg.M_per.length = arg.G.n ∧ arg.M_in.length = arg.G.n ∧
      arg.M_tgt.length = arg.G.n ∧ arg.pathBuf.length = arg.G.n ∧
      arg.inId.length = arg.G.n ∧ arg.subId.length = arg.G.n ∧
      (∀ v < arg.G.n, arg.inId.getD v 0 ≤ ndCnt) ∧
      (∀ v < arg.G.n, arg.subId.getD v 0 ≤ ndCnt) ∧
      (∃ sel : Fin ndCnt → Fin (claim13AT arg.p),
        (∀ i, (sel i).1 < aIdx) ∧
        StrictMono sel ∧
        (∀ i, GM13.IsNonDividingSubwall G' arg.H_drawn.toWall (arg.H_sub (sel i))) ∧
        SubwallLabels arg.G.n ndCnt (fun i => arg.H_sub (sel i)) arg.inId arg.subId ∧
        (ndCnt < arg.k → ∀ b : Fin (claim13AT arg.p), b.1 < aIdx →
          GM13.IsNonDividingSubwall G' arg.H_drawn.toWall (arg.H_sub b) → ∃ i, sel i = b)) ∧
      claim13AT arg.p < 2 ^ w ∧ arg.k + 1 < 2 ^ w ∧ Q < 2 ^ w ∧
      pt.oh + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
      pt.vh + start (wallHorizVerts arg.W) (Q * (2 * Q - 1)) < 2 ^ w ∧
      pt.ov + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
      pt.vv + start (wallVertVerts arg.W) ((Q - 1) * (2 * Q)) < 2 ^ w ∧
      pt.oOff + arg.G.n + 1 < 2 ^ w ∧
      pt.bOff + start (incNbrList G_off) arg.G.n < 2 ^ w ∧
      pt.mW + arg.G.n < 2 ^ w ∧ pt.mSub + arg.G.n < 2 ^ w ∧ pt.mPer + arg.G.n < 2 ^ w ∧
      pt.mIn + arg.G.n < 2 ^ w ∧ pt.mTgt + arg.G.n < 2 ^ w ∧
      pt.work + arg.G.n + arg.G.n < 2 ^ w ∧ pt.pPath + arg.G.n < 2 ^ w ∧
      pt.pInId + arg.G.n < 2 ^ w ∧ pt.pSubId + arg.G.n < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.adj pt.oh pt.vh (Q * (2 * Q - 1)) (wallHorizVerts arg.W) *
    Assn.adj pt.ov pt.vv ((Q - 1) * (2 * Q)) (wallVertVerts arg.W) *
    Assn.adj pt.oOff pt.bOff arg.G.n (incNbrList G_off) *
    Assn.list pt.mW arg.M_W * Assn.list pt.mSub arg.M_sub * Assn.list pt.mPer arg.M_per *
    Assn.list pt.mIn arg.M_in * Assn.list pt.mTgt arg.M_tgt *
    Assn.block pt.work (arg.G.n + arg.G.n) * Assn.list pt.pPath arg.pathBuf *
    Assn.list pt.pInId arg.inId * Assn.list pt.pSubId arg.subId
  post := fun (arg, pt, aIdx, ndCnt) args ndCnt' =>
    let Q := claim13AHeight arg.p arg.h
    let G_off := offWallGraph arg.G arg.we arg.mz
    let G' := GM09.subgraphUnion (arg.G.toGMGraph arg.hG)
      ((arg.G.toGMGraph arg.hG).induce (V(arg.G.toGMGraph arg.hG) \ arg.Z)) arg.H_drawn.graph
    ⨆ (M_sub' : List ℕ) (M_per' : List ℕ) (M_in' : List ℕ) (M_tgt' : List ℕ)
      (pathBuf' : List ℕ) (inId' : List ℕ) (subId' : List ℕ),
      ⌜args = [arg.G.n, Q, 2 * arg.h + 3, claim13AStep arg.p arg.h, claim13AJ0 arg.p arg.h, arg.k,
          pt.oh, pt.vh, pt.ov, pt.vv, pt.oOff, pt.bOff, pt.mW, pt.mSub, pt.mPer, pt.mIn, pt.mTgt,
          pt.work, pt.pPath, pt.pInId, pt.pSubId, aIdx, ndCnt] ∧
        ndCnt' ≤ arg.k ∧
        M_sub'.length = arg.G.n ∧ M_per'.length = arg.G.n ∧ M_in'.length = arg.G.n ∧
        M_tgt'.length = arg.G.n ∧ pathBuf'.length = arg.G.n ∧
        inId'.length = arg.G.n ∧ subId'.length = arg.G.n ∧
        (∀ v < arg.G.n, inId'.getD v 0 ≤ ndCnt') ∧
        (∀ v < arg.G.n, subId'.getD v 0 ≤ ndCnt') ∧
        ∃ sel : Fin ndCnt' → Fin (claim13AT arg.p),
          (∀ i, (sel i).1 < aIdx + 1) ∧
          StrictMono sel ∧
          (∀ i, GM13.IsNonDividingSubwall G' arg.H_drawn.toWall (arg.H_sub (sel i))) ∧
          SubwallLabels arg.G.n ndCnt' (fun i => arg.H_sub (sel i)) inId' subId' ∧
          (ndCnt' < arg.k → ∀ b : Fin (claim13AT arg.p), b.1 < aIdx + 1 →
            GM13.IsNonDividingSubwall G' arg.H_drawn.toWall (arg.H_sub b) → ∃ i, sel i = b)⌝ *
      Assn.adj pt.oh pt.vh (Q * (2 * Q - 1)) (wallHorizVerts arg.W) *
      Assn.adj pt.ov pt.vv ((Q - 1) * (2 * Q)) (wallVertVerts arg.W) *
      Assn.adj pt.oOff pt.bOff arg.G.n (incNbrList G_off) *
      Assn.list pt.mW arg.M_W * Assn.list pt.mSub M_sub' * Assn.list pt.mPer M_per' *
      Assn.list pt.mIn M_in' * Assn.list pt.mTgt M_tgt' *
      Assn.block pt.work (arg.G.n + arg.G.n) * Assn.list pt.pPath pathBuf' *
      Assn.list pt.pInId inId' * Assn.list pt.pSubId subId'

set_option maxHeartbeats 1600000 in
open Classical in
theorem claim13AScanNonDivStep_meets {w : ℕ} {prog : Program}
    {f zeroP markSubP diffP escBfsP paintP : ℕ}
    (hproc : prog.procs[f]? = some (claim13AScanNonDivStep zeroP markSubP diffP escBfsP paintP))
    (hzero : Meets w prog zeroP ((zeroBlockSpec w).withCost fun len _ => 40 * len + 35))
    (hmarkSub : Meets w prog markSubP ((markSubwallArgSpec w).withCost fun a _ =>
      markSubwallMasksCost a.G.n a.G.m))
    (hdiff : Meets w prog diffP ((diffMaskSpec w).withCost fun (n, _, _) _ => 60 * n + 30))
    (hesc : Meets w prog escBfsP ((escapeBfsSpec w).withCost fun (G_off, _, _, _) _ =>
      escapeBfsCost G_off.n G_off.m))
    (hpaint : Meets w prog paintP ((paintMaskSpec w).withCost fun (n, _, _, _) _ => 55 * n + 35)) :
    Meets w prog f ((claim13AScanNonDivStepSpec w).withCost fun (arg, _, _, _) _ =>
      claim13AScanNonDivStepCost arg.G.n arg.G.m) := by
  sep_enter ⟨arg, pt, aIdx, ndCnt⟩ with ha_lt hnd_le hHG hWE hZ hsub hdisj hmatch hWlen hWset
    hMSa hMPa hMIa hMTa hPBa hInIa hSubIa hInLe hSubLe hselEx
    ht_w hk_w hQ_w hoh hvh hov hvv hoOff hbOff hmW hmS hmP hmI hmT hwork hpb hpinId hpsubId hw2
  rcases arg with ⟨G, hG, p, h, W, H_drawn, H_sub, we, mz, Z, k,
    M_W, M_sub_a, M_per_a, M_in_a, M_tgt_a, pathBuf_a, inId_a, subId_a⟩
  rcases pt with ⟨oh, vh, ov, vv, oOff, bOff, mW, mSub, mPer, mIn, mTgt, work, pPath, pInId, pSubId⟩
  dsimp only at *
  rcases hselEx with ⟨sel, hsel_lt, hsel_mono, hsel_ndiv, hLab_a, hsel_cov⟩
  let Q := claim13AHeight p h
  let G_off := offWallGraph G we mz
  let G' := GM09.subgraphUnion (G.toGMGraph hG)
    ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ Z)) H_drawn.graph
  have hGoff_val : G_off.IsValid := offWallGraph_isValid hG we mz
  have hGoff_n : G_off.n = G.n := rfl
  have hGoff_m : G_off.m ≤ G.m := offWallGraph_m_le G we mz
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hQ3 : 3 ≤ Q := claim13AHeight_ge_three p h
  have hQ2 : 2 ≤ Q := by wr_omega
  obtain ⟨step_v, hstep_v⟩ : ∃ x : ℕ, x = claim13AStep p h := ⟨_, rfl⟩
  obtain ⟨j0_v, hj0_v⟩ : ∃ x : ℕ, x = claim13AJ0 p h := ⟨_, rfl⟩
  have hr0_def : (aIdx + 1) * step_v = claim13AR0 p h aIdx := by rw [hstep_v]; rfl
  have hr0_add : claim13AR0 p h aIdx + (2 * h + 3) ≤ Q := claim13AR0_add_le p h aIdx ha_lt
  have hj0_add : claim13AJ0 p h + 2 * (2 * h + 3) ≤ 2 * Q := claim13AJ0_add_le p h
  have hr0_w : (aIdx + 1) * step_v < 2 ^ w := by rw [hr0_def]; wr_omega
  dsimp only [Spec.withCost, claim13AScanNonDivStepSpec]
  rw [← hstep_v, ← hj0_v]
  sep_step -- r0 := (a + 1) * step
  have hr0_add' : (aIdx + 1) * step_v + (2 * h + 3) ≤ Q := by rw [hr0_def]; exact hr0_add
  have hj0_add' : j0_v + 2 * (2 * h + 3) ≤ 2 * Q := by rw [hj0_v]; exact hj0_add
  have hpar' : ((aIdx + 1) * step_v) % 2 = j0_v % 2 := by
    rw [hr0_def, hj0_v]; exact claim13AR0_j0_parity p h aIdx
  have hnc' : ∀ i j, i < 2 * h + 3 → j < 2 * (2 * h + 3) →
      isElemWallCorner (2 * h + 3) (2 * h + 3) i j = false →
      isElemWallCorner Q Q ((aIdx + 1) * step_v + i) (j0_v + j) = false := by
    rw [hr0_def, hj0_v]; exact candSubwall_nc ha_lt
  sep_step from (⟨G, Q, W, 2 * h + 3, (aIdx + 1) * step_v, j0_v, M_sub_a, M_per_a, M_in_a⟩ : MarkSubwallArg)
  obtain ⟨M_sub1, hMS1_def⟩ : ∃ L, L = subwallSubMask W (2 * h + 3) ((aIdx + 1) * step_v) j0_v := ⟨_, rfl⟩
  obtain ⟨M_per1, hMP1_def⟩ : ∃ L, L = subwallPerMask W (2 * h + 3) ((aIdx + 1) * step_v) j0_v := ⟨_, rfl⟩
  obtain ⟨M_in1, hMI1_def⟩ : ∃ L, L = subwallInMask W (2 * h + 3) ((aIdx + 1) * step_v) j0_v := ⟨_, rfl⟩
  rw [← hMS1_def, ← hMP1_def, ← hMI1_def]
  have hMS1_len : M_sub1.length = G.n := hMS1_def ▸ length_subwallSubMask W (2 * h + 3) ((aIdx + 1) * step_v) j0_v
  have hMP1_len : M_per1.length = G.n := hMP1_def ▸ length_subwallPerMask W (2 * h + 3) ((aIdx + 1) * step_v) j0_v
  have hMI1_len : M_in1.length = G.n := hMI1_def ▸ length_subwallInMask W (2 * h + 3) ((aIdx + 1) * step_v) j0_v
  have hMS1_set : markSet M_sub1 = V((H_sub ⟨aIdx, ha_lt⟩).graph) := by
    rw [← (hmatch ⟨aIdx, ha_lt⟩).1, hMS1_def, hr0_def, hj0_v]
    exact markSet_subwallSubMask W (by wr_omega) (claim13AR0_j0_parity p h aIdx) hr0_add hj0_add (candSubwall_nc ha_lt)
  have hMI1_set : markSet M_in1 = (H_sub ⟨aIdx, ha_lt⟩).insideVerts := by
    rw [← (hmatch ⟨aIdx, ha_lt⟩).2.2, hMI1_def, hr0_def, hj0_v]
    exact markSet_subwallInMask W (by wr_omega) (claim13AR0_j0_parity p h aIdx) hr0_add hj0_add (candSubwall_nc ha_lt)
  clear hstep_v hj0_v hr0_def hr0_add hj0_add hr0_add' hj0_add' hpar' hnc' hMS1_def hMP1_def hMI1_def
  sep_apply Assn.list_le_block hMTa
  sep_step from G.n -- zeroP(mTgt, n)
  sep_step from (G.n, M_W, M_sub1) -- diffP(n, mW, mSub, mTgt)
  obtain ⟨M_tgt1, hMT1_def⟩ : ∃ L, L = diffMaskPrefix G.n M_W M_sub1 G.n := ⟨_, rfl⟩
  rw [← hMT1_def]
  have hMT1_len : M_tgt1.length = G.n := hMT1_def ▸ length_diffMaskPrefix G.n M_W M_sub1 G.n
  have hMT1_set : markSet M_tgt1 = V(H_drawn.graph) \ V((H_sub ⟨aIdx, ha_lt⟩).graph) := by
    rw [hMT1_def, markSet_diffMaskPrefix G.n M_W M_sub1 hWlen hMS1_len, hWset, hMS1_set]
  clear hMT1_def
  have hdisj_src_tgt : Disjoint (markSet M_in1) (markSet M_tgt1) := by
    rw [hMI1_set, hMT1_set]
    exact Set.disjoint_left.mpr fun v hv1 hv2 => hv2.2 hv1.1
  have hnn_w : G.n + G.n < 2 ^ w := by wr_omega
  have hwork' : work + (G.n + G.n) < 2 ^ w := by wr_omega
  sep_step from (G.n + G.n) -- zeroP(work, n + n)
  sep_apply Assn.list_le_block hPBa
  sep_step from G.n -- zeroP(pathBuf, n)
  -- match G_off.n to G.n for escapeBfsP
  have hbOff_off : bOff + start (incNbrList G_off) G_off.n < 2 ^ w := hbOff
  sep_step from (G_off, M_in1, M_tgt1, M_W) with hlen_vs hvs_le hnone hsome -- len := escBfsP(...)
  obtain ⟨pathBuf1, hPB1_def⟩ : ∃ L, L = padList G_off.n vs := ⟨_, rfl⟩
  rw [← hPB1_def]
  have hpad_len : pathBuf1.length = G.n := by rw [hPB1_def, length_padList hvs_le, hGoff_n]
  clear hPB1_def
  have hcost_esc : escapeBfsCost G_off.n G_off.m ≤ escapeBfsCost G.n G.m := by
    unfold escapeBfsCost; rw [hGoff_n]; wr_omega
  have htot : (claim13AScanNonDivStepCost G.n G.m : ℤ) =
      (markSubwallMasksCost G.n G.m : ℤ) + (40 * G.n + 35 : ℕ) + (60 * G.n + 30 : ℕ) +
      (40 * (G.n + G.n) + 35 : ℕ) + (40 * G.n + 35 : ℕ) + (escapeBfsCost G.n G.m : ℕ) +
      2 * (55 * G.n + 35 : ℕ) + 180 := by
    unfold claim13AScanNonDivStepCost; push_cast; ring
  have hec : (escapeBfsCost G_off.n G_off.m : ℤ) ≤ (escapeBfsCost G.n G.m : ℤ) := by
    exact_mod_cast hcost_esc
  clear hzero hmarkSub hdiff hesc
  sep_step -- if len
  · -- Case `len ≠ 0`: `H_sub ⟨aIdx, ha_lt⟩` is non-dividing!
    have hndiv_a : GM13.IsNonDividingSubwall G' H_drawn.toWall (H_sub ⟨aIdx, ha_lt⟩) :=
      escapeBfs_nonDividing_of_some hG hHG (hsub ⟨aIdx, ha_lt⟩).1
        (hsub ⟨aIdx, ha_lt⟩).graph_le.vertexSet_mono hWE hZ
        (by rw [← hMI1_set, ← hMT1_set, ← hWset]; exact hsome hcond)
    sep_step -- if ndCnt < k
    · -- Subcase `ndCnt < k`: paint `ndCnt + 1` into `inId` and `subId`
      sep_step from (G.n, M_in1, inId_a, ndCnt + 1) -- paintP(n, mIn, inId, ndCnt + 1)
      sep_step from (G.n, M_sub1, subId_a, ndCnt + 1) -- paintP(n, mSub, subId, ndCnt + 1)
      clear hpaint
      obtain ⟨inId1, hIn1_def⟩ : ∃ L, L = paintMaskPrefix M_in1 inId_a (ndCnt + 1) G.n := ⟨_, rfl⟩
      obtain ⟨subId1, hSub1_def⟩ : ∃ L, L = paintMaskPrefix M_sub1 subId_a (ndCnt + 1) G.n := ⟨_, rfl⟩
      rw [← hIn1_def, ← hSub1_def]
      have hExt := subwallLabels_extend' hLab_a hInLe hSubLe hMI1_len hMS1_len hMI1_set hMS1_set
        (fun i => hdisj (fun h => Nat.ne_of_lt (hsel_lt i) (congrArg Fin.val h)))
      have hIn1Len : inId1.length = G.n := hIn1_def ▸ by rw [length_paintMaskPrefix, hInIa]
      have hSub1Len : subId1.length = G.n := hSub1_def ▸ by rw [length_paintMaskPrefix, hSubIa]
      have hIn1Le : ∀ v < G.n, inId1.getD v 0 ≤ ndCnt + 1 := hIn1_def ▸ hExt.2.1
      have hSub1Le : ∀ v < G.n, subId1.getD v 0 ≤ ndCnt + 1 := hSub1_def ▸ hExt.2.2
      have hSel1 : ∃ sel' : Fin (ndCnt + 1) → Fin (claim13AT p),
          (∀ i, (sel' i).1 < aIdx + 1) ∧
          StrictMono sel' ∧
          (∀ i, GM13.IsNonDividingSubwall G' H_drawn.toWall (H_sub (sel' i))) ∧
          SubwallLabels G.n (ndCnt + 1) (fun i => H_sub (sel' i)) inId1 subId1 ∧
          (ndCnt + 1 < k → ∀ b : Fin (claim13AT p), b.1 < aIdx + 1 →
            GM13.IsNonDividingSubwall G' H_drawn.toWall (H_sub b) → ∃ i, sel' i = b) := by
        let sel' : Fin (ndCnt + 1) → Fin (claim13AT p) := fun i =>
          if h : i.1 < ndCnt then sel ⟨i.1, h⟩ else ⟨aIdx, ha_lt⟩
        refine ⟨sel', ?_, ?_, ?_, ?_, ?_⟩
        · intro i
          dsimp only [sel']
          split_ifs with hi
          · have := hsel_lt ⟨i.1, hi⟩; wr_omega
          · exact Nat.lt_succ_self aIdx
        · intro i j hij
          have hij' : i.1 < j.1 := hij
          dsimp only [sel']
          split_ifs with hi hj
          · exact hsel_mono (show (⟨i.1, hi⟩ : Fin ndCnt) < ⟨j.1, hj⟩ from hij')
          · exact hsel_lt ⟨i.1, hi⟩
          · wr_omega
          · wr_omega
        · intro i
          dsimp only [sel']
          split_ifs with hi
          · exact hsel_ndiv ⟨i.1, hi⟩
          · exact hndiv_a
        · have hLab' : SubwallLabels G.n (ndCnt + 1)
              (fun i : Fin (ndCnt + 1) => if h : i.1 < ndCnt then H_sub (sel ⟨i.1, h⟩) else H_sub ⟨aIdx, ha_lt⟩)
              inId1 subId1 := hIn1_def ▸ hSub1_def ▸ hExt.1
          have heq : (fun i : Fin (ndCnt + 1) => H_sub (sel' i)) =
              (fun i : Fin (ndCnt + 1) => if h : i.1 < ndCnt then H_sub (sel ⟨i.1, h⟩) else H_sub ⟨aIdx, ha_lt⟩) := by
            funext i; dsimp only [sel']; split_ifs <;> rfl
          rwa [heq]
        · intro hlt b hb hndb
          rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | hbeq
          · obtain ⟨i, hi⟩ := hsel_cov (by wr_omega) b hb' hndb
            exact ⟨⟨i.1, by wr_omega⟩, by simp [sel', i.2, hi]⟩
          · have hbe : (⟨aIdx, ha_lt⟩ : Fin (claim13AT p)) = b := Fin.ext hbeq.symm
            exact ⟨⟨ndCnt, Nat.lt_succ_self _⟩, by simp [sel', hbe]⟩
      clear hIn1_def hSub1_def
      sep_run
    · -- Subcase `ndCnt = k`: already collected `k` non-dividing subwalls
      clear hpaint
      have hSelKeep : ∃ sel' : Fin ndCnt → Fin (claim13AT p),
          (∀ i, (sel' i).1 < aIdx + 1) ∧
          StrictMono sel' ∧
          (∀ i, GM13.IsNonDividingSubwall G' H_drawn.toWall (H_sub (sel' i))) ∧
          SubwallLabels G.n ndCnt (fun i => H_sub (sel' i)) inId_a subId_a ∧
          (ndCnt < k → ∀ b : Fin (claim13AT p), b.1 < aIdx + 1 →
            GM13.IsNonDividingSubwall G' H_drawn.toWall (H_sub b) → ∃ i, sel' i = b) :=
        ⟨sel, fun i => by have := hsel_lt i; wr_omega, hsel_mono, hsel_ndiv, hLab_a, fun hlt => by wr_omega⟩
      sep_run
  · -- Case `len = 0`: `H_sub ⟨aIdx, ha_lt⟩` is dividing!
    clear hpaint
    have hdiv_a : GM13.IsDividingSubwall G' H_drawn.toWall (H_sub ⟨aIdx, ha_lt⟩) :=
      escapeBfs_dividing_of_none hG hHG (hsub ⟨aIdx, ha_lt⟩).1
        (hsub ⟨aIdx, ha_lt⟩).graph_le.vertexSet_mono hWE hZ
        (fun ws => by rw [← hMI1_set, ← hMT1_set, ← hWset]; exact hnone hcond ws)
    have hnot_ndiv_a : ¬ GM13.IsNonDividingSubwall G' H_drawn.toWall (H_sub ⟨aIdx, ha_lt⟩) := by
      rintro ⟨_, P, x, y, hP, hx, hy⟩
      exact hdiv_a.2 P x y hP ⟨hx, hy⟩
    have hSelDiv : ∃ sel' : Fin ndCnt → Fin (claim13AT p),
        (∀ i, (sel' i).1 < aIdx + 1) ∧
        StrictMono sel' ∧
        (∀ i, GM13.IsNonDividingSubwall G' H_drawn.toWall (H_sub (sel' i))) ∧
        SubwallLabels G.n ndCnt (fun i => H_sub (sel' i)) inId_a subId_a ∧
        (ndCnt < k → ∀ b : Fin (claim13AT p), b.1 < aIdx + 1 →
          GM13.IsNonDividingSubwall G' H_drawn.toWall (H_sub b) → ∃ i, sel' i = b) := by
      refine ⟨sel, fun i => by have := hsel_lt i; wr_omega, hsel_mono, hsel_ndiv, hLab_a, ?_⟩
      intro hlt b hb hndb
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | hbeq
      · exact hsel_cov hlt b hb' hndb
      · have hbe : b = ⟨aIdx, ha_lt⟩ := Fin.ext hbeq
        exact (hnot_ndiv_a (hbe ▸ hndb)).elim
    sep_run

set_option maxHeartbeats 600000 in
open Classical in
theorem claim13AScanNonDiv_meets {w : ℕ} {prog : Program}
    {f zeroP stepP : ℕ}
    (hproc : prog.procs[f]? = some (claim13AScanNonDiv zeroP stepP))
    (hzero : Meets w prog zeroP ((zeroBlockSpec w).withCost fun len _ => 40 * len + 35))
    (hstep : Meets w prog stepP ((claim13AScanNonDivStepSpec w).withCost fun (arg, _, _, _) _ =>
      claim13AScanNonDivStepCost arg.G.n arg.G.m)) :
    Meets w prog f ((claim13AScanNonDivSpec w).withCost fun a _ =>
      claim13AScanNonDivCost a.G.n a.G.m (claim13AT a.p)) := by
  sep_enter a with hHG hWE hZ hsub hdisj hmatch hWlen hWset hSlen hPlen hIlen hTlen hPBlen hInIdLen hSubIdLen
    ht_w hk_w hQ_w hoh hvh hov hvv hoOff hbOff hmW hmS hmP hmI hmT hwork hpb hpinId hpsubId hw2
  rcases a with ⟨G, hG, p, h, W, H_drawn, H_sub, we, mz, Z, k,
    M_W, M_sub, M_per, M_in, M_tgt, pathBuf, inId, subId⟩
  dsimp only at *
  let Q := claim13AHeight p h
  let G_off := offWallGraph G we mz
  let G' := GM09.subgraphUnion (G.toGMGraph hG)
    ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ Z)) H_drawn.graph
  obtain ⟨t_v, ht_v⟩ : ∃ x : ℕ, x = claim13AT p := ⟨_, rfl⟩
  obtain ⟨stepC_v, hstepC_v⟩ : ∃ x : ℕ, x = claim13AScanNonDivStepCost G.n G.m := ⟨_, rfl⟩
  rw [← ht_v] at ht_w
  have hGoalEq : [G.n, claim13AHeight p h, 2 * h + 3, claim13AT p, claim13AStep p h, claim13AJ0 p h, k,
      oh, vh, ov, vv, oOff, bOff, mW, mSub, mPer, mIn, mTgt, work, pPath, pInId, pSubId] =
      [G.n, Q, 2 * h + 3, t_v, claim13AStep p h, claim13AJ0 p h, k,
      oh, vh, ov, vv, oOff, bOff, mW, mSub, mPer, mIn, mTgt, work, pPath, pInId, pSubId] := by
    rw [ht_v]
  rw [hGoalEq]
  sep_apply Assn.list_le_block hInIdLen
  sep_step from G.n -- zeroP(inId, n)
  sep_apply Assn.list_le_block hSubIdLen
  sep_step from G.n -- zeroP(subId, n)
  sep_step -- ndCnt := 0
  have hLab0 : SubwallLabels G.n 0 (fun i : Fin 0 => H_sub (Fin.elim0 i))
      (List.replicate G.n 0) (List.replicate G.n 0) :=
    ⟨by simp, by simp, fun _ _ i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩
  have hZeroLe : ∀ v < G.n, (List.replicate G.n 0).getD v 0 ≤ 0 := fun v hv => by
    rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
  sep_for (fun a (g : ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
    ⟨[G.n, Q, 2 * h + 3, t_v, claim13AStep p h, claim13AJ0 p h, k, oh, vh, ov, vv, oOff, bOff, mW,
        mSub, mPer, mIn, mTgt, work, pPath, pInId, pSubId,
        g.1, g.2.1, a],
      a ≤ t_v ∧ g.2.1 ≤ k ∧
        g.2.2.1.length = G.n ∧ g.2.2.2.1.length = G.n ∧
        g.2.2.2.2.1.length = G.n ∧ g.2.2.2.2.2.1.length = G.n ∧
        g.2.2.2.2.2.2.1.length = G.n ∧ g.2.2.2.2.2.2.2.1.length = G.n ∧
        g.2.2.2.2.2.2.2.2.length = G.n ∧
        (∀ v < G.n, g.2.2.2.2.2.2.2.1.getD v 0 ≤ g.2.1) ∧
        (∀ v < G.n, g.2.2.2.2.2.2.2.2.getD v 0 ≤ g.2.1) ∧
        ∃ sel : Fin g.2.1 → Fin (claim13AT p),
          (∀ i, (sel i).1 < a) ∧
          StrictMono sel ∧
          (∀ i, GM13.IsNonDividingSubwall G' H_drawn.toWall (H_sub (sel i))) ∧
          SubwallLabels G.n g.2.1 (fun i => H_sub (sel i))
            g.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2 ∧
          (g.2.1 < k → ∀ b : Fin (claim13AT p), b.1 < a →
            GM13.IsNonDividingSubwall G' H_drawn.toWall (H_sub b) → ∃ i, sel i = b),
      (((t_v - a) * (stepC_v + 48) + 30 : ℕ) : ℤ),
      [Assn.adj oh vh (Q * (2 * Q - 1)) (wallHorizVerts W),
        Assn.adj ov vv ((Q - 1) * (2 * Q)) (wallVertVerts W),
        Assn.adj oOff bOff G.n (incNbrList G_off),
        Assn.list mW M_W,
        Assn.list mSub g.2.2.1, Assn.list mPer g.2.2.2.1,
        Assn.list mIn g.2.2.2.2.1, Assn.list mTgt g.2.2.2.2.2.1,
        Assn.block work (G.n + G.n), Assn.list pPath g.2.2.2.2.2.2.1,
        Assn.list pInId g.2.2.2.2.2.2.2.1, Assn.list pSubId g.2.2.2.2.2.2.2.2]⟩)
    with ⟨tmp_a, ndCnt_a, M_sub_a, M_per_a, M_in_a, M_tgt_a, pathBuf_a, inId_a, subId_a⟩
  · have hnd_le : ndCnt_a ≤ k := hinv_1
    have hMSa : M_sub_a.length = G.n := hinv_2
    have hMPa : M_per_a.length = G.n := hinv_3
    have hMIa : M_in_a.length = G.n := hinv_4
    have hMTa : M_tgt_a.length = G.n := hinv_5
    have hPBa : pathBuf_a.length = G.n := hinv_6
    have hInIa : inId_a.length = G.n := hinv_7
    have hSubIa : subId_a.length = G.n := hinv_8
    have hInLe : ∀ v < G.n, inId_a.getD v 0 ≤ ndCnt_a := hinv_9
    have hSubLe : ∀ v < G.n, subId_a.getD v 0 ≤ ndCnt_a := hinv_10
    have ha_lt : a < claim13AT p := by rw [← ht_v]; wr_omega
    have h1 : (t_v - a) * (stepC_v + 48) = (t_v - (a + 1)) * (stepC_v + 48) + (stepC_v + 48) := by
      rw [show t_v - a = t_v - (a + 1) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
    sep_step from ((⟨G, hG, p, h, W, H_drawn, H_sub, we, mz, Z, k,
      M_W, M_sub_a, M_per_a, M_in_a, M_tgt_a, pathBuf_a, inId_a, subId_a⟩ : ScanNonDivArg),
      (⟨oh, vh, ov, vv, oOff, bOff, mW, mSub, mPer, mIn, mTgt, work, pPath, pInId, pSubId⟩ : ScanPtrs),
      a, ndCnt_a)
  · -- Loop exit (`a = t_v`)
    rcases hinv_11 with ⟨sel, _, hsel_mono, hsel_ndiv, hLab_fin, hsel_cov⟩
    have hlt_card : ndCnt_a < k →
        (Finset.univ.filter fun b : Fin (claim13AT p) =>
          GM13.IsNonDividingSubwall G' H_drawn.toWall (H_sub b)).card < k := by
      intro hlt
      have hsub_img : (Finset.univ.filter fun b : Fin (claim13AT p) =>
            GM13.IsNonDividingSubwall G' H_drawn.toWall (H_sub b)) ⊆ Finset.univ.image sel := by
        intro b hb
        have hndb := (Finset.mem_filter.mp hb).2
        obtain ⟨i, hi⟩ := hsel_cov hlt b b.2 hndb
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
      have hc1 := Finset.card_le_card hsub_img
      have hc2 := Finset.card_image_le (f := sel) (s := Finset.univ)
      simp only [Finset.card_univ, Fintype.card_fin] at hc2
      wr_omega
    rw [← hGoalEq]
    sep_run
    exact ⟨sel, hsel_mono, hsel_ndiv, hLab_fin⟩
  · -- Initial budget & invariant
    have hmul : t_v * (stepC_v + 48) + t_v * 9 ≤ t_v * (stepC_v + 60) := by
      have : t_v * (stepC_v + 48) + t_v * 9 = t_v * (stepC_v + 57) := by ring
      rw [this]; exact Nat.mul_le_mul_left t_v (by wr_omega)
    rw [← ht_v]; unfold claim13AScanNonDivCost; rw [← hstepC_v]; simp only [Nat.sub_zero]; wr_omega
  · exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, hLab0, fun _ _ hb _ => by wr_omega⟩

/-! ## 4. `claim13APeelRound`: Single Apex-Peeling Round in One Contiguous Workspace -/

/-- Total words in the spider-forest scratch region (`mTgt, pathBuf, work, mF .. rayBuf`). -/
def spiderWsSize (n k : ℕ) : ℕ :=
  5 * n + (n + n) + 4 + 2 + 4 * k + 2 * (k * (k + 2)) + (5 * k + 4) + (5 * k + 4) * n

/-- Total words in the spider-only tail (`mF .. rayBuf`) following `mTgt, pathBuf, work`. -/
def spiderTailSize (n k : ℕ) : ℕ :=
  3 * n + 4 + 2 + 4 * k + 2 * (k * (k + 2)) + (5 * k + 4) + (5 * k + 4) * n

/-- Total words in the reusable scratch workspace `ws` for apex peeling. -/
def peelWsSize (n m k : ℕ) : ℕ :=
  (2 + (m + m)) + (n + 1 + (m + m) + (m + m)) +
  (10 * n + (n + n) + 4 + 2 + 4 * k + 2 * (k * (k + 2)) + (5 * k + 4) + (5 * k + 4) * n)

/-- Run `spiderFindApex` on `k` non-dividing candidate subwalls; if a star center `v` is found
(`mem[hitBuf + 0] ≠ 0`), record `v` in `mz[v] := 1` and `zList[zCnt] := v` and return `0`,
else return `1`. -/
wram_def claim13APeelApexCall (findApexP : ℕ)
    (oOff, bOff, n, k, cap, l, inId, subId, mW, mF, mSrc, mTgt, mBlk,
     work, pathBuf, hitBuf, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf,
     mz, zList, zCnt) {
  v := findApexP(oOff, bOff, n, k, cap, l, inId, subId, mW, mF, mSrc, mTgt, mBlk,
    work, pathBuf, hitBuf, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf)
  if mem[hitBuf + 0] {
    mem[mz + v] := 1
    mem[zList + zCnt] := v
    return 0
  } else {
    return 1
  }
}

/-- Carve the 16 spider-forest scratch buffers out of one contiguous block `wsSpider` of size
`spiderWsSize n k` and invoke `claim13APeelApexCall`. -/
wram_def claim13APeelApexBranch (apexCallP : ℕ)
    (oOff, bOff, n, k, l, inId, subId, mW, wsSpider, mz, zList, zCnt) {
  mTgt := wsSpider
  pathBuf := mTgt + n
  work := pathBuf + n
  mF := work + n + n
  mSrc := mF + n
  mBlk := mSrc + n
  hitBuf := mBlk + n
  fMeta := hitBuf + 4
  sKind := fMeta + 2
  sCenter := sKind + k
  sDeg := sCenter + k
  cap := k + 2
  kCap := k * cap
  sSlot := sDeg + k
  leafCnt := sSlot + kCap
  leafTbl := leafCnt + k
  maxSlots := 5 * k + 4
  rayLen := leafTbl + kCap
  rayBuf := rayLen + maxSlots
  res := apexCallP(oOff, bOff, n, k, cap, l, inId, subId, mW, mF, mSrc, mTgt, mBlk,
    work, pathBuf, hitBuf, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf,
    mz, zList, zCnt)
  return res
}

/-- Execute one apex-peeling round using the contiguous scratch block `ws`:
rebuild `G_off` + CSR, scan all `t` candidate subwalls for non-dividing ones, and if `k` are
found run `claim13APeelApexBranch` to peel one new apex into `mz` and `zList`. Returns `1` iff
peeling stops (`ndCnt < k` or no star center was found), and `0` iff a new apex was added. -/
wram_def claim13APeelRound (buildOffIncP scanNonDivP apexBranchP : ℕ)
    (g, n, m, q, hp, t, step, j0, k, l,
     oh, vh, ov, vv, we, mz, zList, zCnt, mW, ws) {
  m2 := m + m
  gOffBuf := ws
  incBuf := gOffBuf + 2 + m2
  oOff := incBuf
  bOff := incBuf + n + 1
  mSub := bOff + m2 + m2
  mPer := mSub + n
  mIn := mPer + n
  inId := mIn + n
  subId := inId + n
  mTgt := subId + n
  pathBuf := mTgt + n
  work := pathBuf + n
  mOff := buildOffIncP(g, n, m, we, mz, gOffBuf, incBuf)
  ndCnt := scanNonDivP(n, q, hp, t, step, j0, k, oh, vh, ov, vv, oOff, bOff, mW,
    mSub, mPer, mIn, mTgt, work, pathBuf, inId, subId)
  if ndCnt < k {
    return 1
  } else {
    res := apexBranchP(oOff, bOff, n, k, l, inId, subId, mW, mTgt, mz, zList, zCnt)
    return res
  }
}

def claim13APeelRoundCost (n m t k : ℕ) : ℕ :=
  claim13ABuildOffIncCost n m + claim13AScanNonDivCost n m t +
  spiderFindApexCost n m k (k + 2) + 460

structure PeelRoundArg where
  G : Graph
  hG : G.IsValid
  p : ℕ
  h : ℕ
  W : Wall G (claim13AHeight p h) (claim13AHeight p h)
  H_drawn : GM13.DrawnWall ℕ ℕ
  H_sub : Fin (claim13AT p) → GM13.Wall ℕ ℕ
  we : List ℕ
  mz : List ℕ
  Z : Set ℕ
  zList : List ℕ
  zCnt : ℕ
  M_W : List ℕ

open Classical in
def claim13APeelRoundSpec (w : ℕ) : Spec PeelRoundArg where
  pre := fun a args =>
    let Q := claim13AHeight a.p a.h
    let k := GM13.theorem_9_3_boundK a.p
    let l := GM13.theorem_7_7_boundL a.p
    ⨆ (g : ℕ) (oh : ℕ) (vh : ℕ) (ov : ℕ) (vv : ℕ)
      (pWe : ℕ) (pMz : ℕ) (pZList : ℕ) (mW : ℕ) (ws : ℕ),
      ⌜args = [g, a.G.n, a.G.m, Q, 2 * a.h + 3, claim13AT a.p, claim13AStep a.p a.h, claim13AJ0 a.p a.h,
          k, l, oh, vh, ov, vv, pWe, pMz, pZList, a.zCnt, mW, ws] ∧
        2 ≤ a.p ∧
        a.H_drawn.IsFigure1 ∧ a.H_drawn.graph ≤ a.G.toGMGraph a.hG ∧
        a.we.length = a.G.m ∧ (∀ j < a.G.m, a.we.getD j 0 ≠ 0 ↔ j ∈ E(a.H_drawn.graph)) ∧
        a.mz.length = a.G.n ∧ (∀ v < a.G.n, a.mz.getD v 0 ≠ 0 ↔ v ∈ a.Z) ∧
        a.zCnt < a.zList.length ∧
        (∀ b : Fin (claim13AT a.p), GM13.IsProperSubwallOf (a.H_sub b) a.H_drawn.toWall) ∧
        (∀ b₁ b₂ : Fin (claim13AT a.p), b₁ ≠ b₂ →
          claim13AR a.p ≤ GM13.wallSubgraphDist a.H_drawn (a.H_sub b₁).graph (a.H_sub b₂).graph) ∧
        (∀ b : Fin (claim13AT a.p),
          (candSubwall a.W b).verts = V((a.H_sub b).graph) ∧
          (candSubwall a.W b).perimeterVerts = V((a.H_sub b).perimeter) ∧
          (candSubwall a.W b).insideVerts = (a.H_sub b).insideVerts) ∧
        a.M_W.length = a.G.n ∧ markSet a.M_W = V(a.H_drawn.graph) ∧
        g + 1 + 1 + (a.G.m + a.G.m) < 2 ^ w ∧
        claim13AT a.p < 2 ^ w ∧ Q < 2 ^ w ∧ l < 2 ^ w ∧
        oh + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
        vh + start (wallHorizVerts a.W) (Q * (2 * Q - 1)) < 2 ^ w ∧
        ov + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
        vv + start (wallVertVerts a.W) ((Q - 1) * (2 * Q)) < 2 ^ w ∧
        pWe + a.G.m < 2 ^ w ∧ pMz + a.G.n < 2 ^ w ∧
        pZList + a.zList.length < 2 ^ w ∧ mW + a.G.n < 2 ^ w ∧
        ws + peelWsSize a.G.n a.G.m k < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list g a.G.encode *
      Assn.adj oh vh (Q * (2 * Q - 1)) (wallHorizVerts a.W) *
      Assn.adj ov vv ((Q - 1) * (2 * Q)) (wallVertVerts a.W) *
      Assn.list pWe a.we * Assn.list pMz a.mz * Assn.list pZList a.zList *
      Assn.list mW a.M_W * Assn.block ws (peelWsSize a.G.n a.G.m k)
  post := fun a args res =>
    let Q := claim13AHeight a.p a.h
    let k := GM13.theorem_9_3_boundK a.p
    let l := GM13.theorem_7_7_boundL a.p
    let mStar := GM13.theorem_7_7_boundM a.p
    let G' := GM09.subgraphUnion (a.G.toGMGraph a.hG)
      ((a.G.toGMGraph a.hG).induce (V(a.G.toGMGraph a.hG) \ a.Z)) a.H_drawn.graph
    ⨆ (g : ℕ) (oh : ℕ) (vh : ℕ) (ov : ℕ) (vv : ℕ)
      (pWe : ℕ) (pMz : ℕ) (pZList : ℕ) (mW : ℕ) (ws : ℕ)
      (mz' : List ℕ) (zList' : List ℕ),
      ⌜args = [g, a.G.n, a.G.m, Q, 2 * a.h + 3, claim13AT a.p, claim13AStep a.p a.h, claim13AJ0 a.p a.h,
          k, l, oh, vh, ov, vv, pWe, pMz, pZList, a.zCnt, mW, ws] ∧
        (res = 0 ∨ res = 1) ∧
        (res = 1 → mz' = a.mz ∧ zList' = a.zList ∧
          (¬ (Wall.completeGraph a.p).HasMinor a.G →
            (Finset.univ.filter fun b : Fin (claim13AT a.p) =>
              GM13.IsNonDividingSubwall G' a.H_drawn.toWall (a.H_sub b)).card < k)) ∧
        (res = 0 → ∃ v < a.G.n, v ∉ a.Z ∧
          mz' = a.mz.set v 1 ∧ zList' = a.zList.set a.zCnt v ∧
          ∃ S, GM13.IsLMStarOver (a.G.toGMGraph a.hG) a.H_drawn l mStar S v)⌝ *
      Assn.list g a.G.encode *
      Assn.adj oh vh (Q * (2 * Q - 1)) (wallHorizVerts a.W) *
      Assn.adj ov vv ((Q - 1) * (2 * Q)) (wallVertVerts a.W) *
      Assn.list pWe a.we * Assn.list pMz mz' * Assn.list pZList zList' *
      Assn.list mW a.M_W * Assn.block ws (peelWsSize a.G.n a.G.m k)

/-- Unpacked workspace assertion for `claim13APeelRound`, keeping the spider-only tail
(`mF .. rayBuf`) as one contiguous `Assn.block`. -/
private def peelWsUnpacked (ws n m k : ℕ)
    (M_sub M_per M_in inId subId M_tgt pathBuf : List ℕ) : Assn :=
  let gOffBuf := ws
  let incBuf := gOffBuf + 2 + (m + m)
  let mSub := incBuf + n + 1 + (m + m) + (m + m)
  let mPer := mSub + n
  let mIn := mPer + n
  let pInId := mIn + n
  let pSubId := pInId + n
  let mTgt := pSubId + n
  let pPath := mTgt + n
  let pWork := pPath + n
  let pTail := pWork + n + n
  Assn.block gOffBuf (2 + (m + m)) *
  Assn.block incBuf (n + 1 + (m + m) + (m + m)) *
  Assn.list mSub M_sub * Assn.list mPer M_per * Assn.list mIn M_in *
  Assn.list pInId inId * Assn.list pSubId subId *
  Assn.list mTgt M_tgt * Assn.list pPath pathBuf *
  Assn.block pWork (n + n) * Assn.block pTail (spiderTailSize n k)

private lemma peelWs_pack {ws n m k : ℕ}
    {M_sub M_per M_in inId subId M_tgt pathBuf : List ℕ}
    (h1 : M_sub.length = n) (h2 : M_per.length = n) (h3 : M_in.length = n)
    (h4 : inId.length = n) (h5 : subId.length = n)
    (h6 : M_tgt.length = n) (h7 : pathBuf.length = n) :
    Assn.block ws (2 + (m + m)) *
    Assn.block (ws + 2 + (m + m)) (n + 1 + (m + m) + (m + m)) *
    Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m)) M_sub *
    Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n) M_per *
    Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n) M_in *
    Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n) inId *
    Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n) subId *
    Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n) M_tgt *
    Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n + n) pathBuf *
    Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n + n + n) (n + n) *
    Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n + n + n + n + n) (spiderTailSize n k) ≤
      Assn.block ws (peelWsSize n m k) := by
  have hle :
      Assn.block ws (2 + (m + m)) *
      Assn.block (ws + 2 + (m + m)) (n + 1 + (m + m) + (m + m)) *
      Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m)) M_sub *
      Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n) M_per *
      Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n) M_in *
      Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n) inId *
      Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n) subId *
      Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n) M_tgt *
      Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n + n) pathBuf *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n + n + n) (n + n) *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n + n + n + n + n) (spiderTailSize n k) ≤
      Assn.block ws (2 + (m + m)) *
      Assn.block (ws + 2 + (m + m)) (n + 1 + (m + m) + (m + m)) *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m)) n *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n) n *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n) n *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n) n *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n) n *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n) n *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n + n) n *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n + n + n) (n + n) *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n + n + n + n + n) (spiderTailSize n k) := by
    repeat' apply Assn.mul_le_mul_of_le
    · exact le_rfl
    · exact le_rfl
    · exact Assn.list_le_block h1
    · exact Assn.list_le_block h2
    · exact Assn.list_le_block h3
    · exact Assn.list_le_block h4
    · exact Assn.list_le_block h5
    · exact Assn.list_le_block h6
    · exact Assn.list_le_block h7
    · exact le_rfl
    · exact le_rfl
  refine hle.trans (le_of_eq ?_)
  repeat (rw [block_merge_eq (by wr_omega)])
  exact congrArg (Assn.block ws) (by unfold peelWsSize spiderTailSize; wr_omega)

private lemma mul_block_le {A B : Assn} {p len : ℕ}
    (h : ∀ L : List ℕ, L.length = len → A * Assn.list p L ≤ B) :
    A * Assn.block p len ≤ B := by
  simp only [Assn.block, Assn.mul_iSup]
  refine iSup_le fun L => ?_
  have heq : A * (⌜L.length = len⌝ * Assn.list p L) = ⌜L.length = len⌝ * (A * Assn.list p L) := by ac_rfl
  rw [heq]; exact Assn.pure_mul_le.mpr (h L)

private lemma mul_block_right_le {A C B : Assn} {p len : ℕ}
    (h : ∀ L : List ℕ, L.length = len → A * Assn.list p L * C ≤ B) :
    A * Assn.block p len * C ≤ B := by
  simp only [Assn.block, Assn.mul_iSup, Assn.iSup_mul]
  refine iSup_le fun L => ?_
  have heq : A * (⌜L.length = len⌝ * Assn.list p L) * C = ⌜L.length = len⌝ * (A * Assn.list p L * C) := by ac_rfl
  rw [heq]; exact Assn.pure_mul_le.mpr (h L)

private lemma peelWs_unpack (ws n m k : ℕ) :
    Assn.block ws (peelWsSize n m k) ≤
      ⨆ (M_sub : List ℕ) (M_per : List ℕ) (M_in : List ℕ) (inId : List ℕ) (subId : List ℕ)
        (M_tgt : List ℕ) (pathBuf : List ℕ),
        ⌜M_sub.length = n ∧ M_per.length = n ∧ M_in.length = n ∧
          inId.length = n ∧ subId.length = n ∧ M_tgt.length = n ∧ pathBuf.length = n⌝ *
        peelWsUnpacked ws n m k M_sub M_per M_in inId subId M_tgt pathBuf := by
  have hsplit : Assn.block ws (peelWsSize n m k) =
      Assn.block ws (2 + (m + m)) *
      Assn.block (ws + 2 + (m + m)) (n + 1 + (m + m) + (m + m)) *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m)) n *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n) n *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n) n *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n) n *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n) n *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n) n *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n + n) n *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n + n + n) (n + n) *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n + n + n + n + n) (spiderTailSize n k) := by
    symm
    repeat (rw [block_merge_eq (by wr_omega)])
    exact congrArg (Assn.block ws) (by unfold peelWsSize spiderTailSize; wr_omega)
  rw [hsplit]
  -- Skip `pTail` and `pWork` blocks
  rw [mul_assoc]
  refine mul_block_right_le fun L7 h7 => ?_; rw [mul_assoc]
  refine mul_block_right_le fun L6 h6 => ?_; rw [mul_assoc]
  refine mul_block_right_le fun L5 h5 => ?_; rw [mul_assoc]
  refine mul_block_right_le fun L4 h4 => ?_; rw [mul_assoc]
  refine mul_block_right_le fun L3 h3 => ?_; rw [mul_assoc]
  refine mul_block_right_le fun L2 h2 => ?_; rw [mul_assoc]
  refine mul_block_right_le fun L1 h1 => ?_
  refine Assn.le_iSup_of L1 (Assn.le_iSup_of L2 (Assn.le_iSup_of L3 (Assn.le_iSup_of L4
    (Assn.le_iSup_of L5 (Assn.le_iSup_of L6 (Assn.le_iSup_of L7 ?_))))))
  refine Assn.le_pure_mul ⟨h1, h2, h3, h4, h5, h6, h7⟩ ?_
  unfold peelWsUnpacked; dsimp only; simp only [mul_assoc]; exact le_rfl

private lemma peelWs_merge_spider {wsSpider n k : ℕ} {M_tgt pathBuf : List ℕ}
    (h1 : M_tgt.length = n) (h2 : pathBuf.length = n) :
    Assn.list wsSpider M_tgt * Assn.list (wsSpider + n) pathBuf *
    Assn.block (wsSpider + n + n) (n + n) *
    Assn.block (wsSpider + n + n + n + n) (spiderTailSize n k) ≤
      Assn.block wsSpider (spiderWsSize n k) := by
  have hle : Assn.list wsSpider M_tgt * Assn.list (wsSpider + n) pathBuf *
      Assn.block (wsSpider + n + n) (n + n) *
      Assn.block (wsSpider + n + n + n + n) (spiderTailSize n k) ≤
      Assn.block wsSpider n * Assn.block (wsSpider + n) n *
      Assn.block (wsSpider + n + n) (n + n) *
      Assn.block (wsSpider + n + n + n + n) (spiderTailSize n k) :=
    Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.list_le_block h1) (Assn.list_le_block h2)) le_rfl) le_rfl
  refine hle.trans (le_of_eq ?_)
  repeat (rw [block_merge_eq (by wr_omega)])
  exact congrArg (Assn.block wsSpider) (by unfold spiderWsSize spiderTailSize; wr_omega)

private lemma peelWs_pack_from_spider {ws n m k : ℕ}
    {M_sub M_per M_in inId subId : List ℕ}
    (h1 : M_sub.length = n) (h2 : M_per.length = n) (h3 : M_in.length = n)
    (h4 : inId.length = n) (h5 : subId.length = n) :
    Assn.block ws (2 + (m + m)) *
    Assn.block (ws + 2 + (m + m)) (n + 1 + (m + m) + (m + m)) *
    Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m)) M_sub *
    Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n) M_per *
    Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n) M_in *
    Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n) inId *
    Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n) subId *
    Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n) (spiderWsSize n k) ≤
      Assn.block ws (peelWsSize n m k) := by
  have hle : Assn.block ws (2 + (m + m)) *
      Assn.block (ws + 2 + (m + m)) (n + 1 + (m + m) + (m + m)) *
      Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m)) M_sub *
      Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n) M_per *
      Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n) M_in *
      Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n) inId *
      Assn.list (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n) subId *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n) (spiderWsSize n k) ≤
      Assn.block ws (2 + (m + m)) *
      Assn.block (ws + 2 + (m + m)) (n + 1 + (m + m) + (m + m)) *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m)) n *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n) n *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n) n *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n) n *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n) n *
      Assn.block (ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n) (spiderWsSize n k) := by
    repeat' apply Assn.mul_le_mul_of_le
    · exact le_rfl
    · exact le_rfl
    · exact Assn.list_le_block h1
    · exact Assn.list_le_block h2
    · exact Assn.list_le_block h3
    · exact Assn.list_le_block h4
    · exact Assn.list_le_block h5
    · exact le_rfl
  refine hle.trans (le_of_eq ?_)
  repeat (rw [block_merge_eq (by wr_omega)])
  exact congrArg (Assn.block ws) (by unfold peelWsSize spiderWsSize; wr_omega)

open Classical in
private def claim13APeelRoundUnpackedSpec (w : ℕ) : Spec PeelRoundArg where
  pre := fun a args =>
    let Q := claim13AHeight a.p a.h
    let k := GM13.theorem_9_3_boundK a.p
    let l := GM13.theorem_7_7_boundL a.p
    ⨆ (g : ℕ) (oh : ℕ) (vh : ℕ) (ov : ℕ) (vv : ℕ)
      (pWe : ℕ) (pMz : ℕ) (pZList : ℕ) (mW : ℕ) (ws : ℕ)
      (M_sub : List ℕ) (M_per : List ℕ) (M_in : List ℕ) (inId : List ℕ) (subId : List ℕ)
      (M_tgt : List ℕ) (pathBuf : List ℕ),
      ⌜args = [g, a.G.n, a.G.m, Q, 2 * a.h + 3, claim13AT a.p, claim13AStep a.p a.h, claim13AJ0 a.p a.h,
          k, l, oh, vh, ov, vv, pWe, pMz, pZList, a.zCnt, mW, ws] ∧
        2 ≤ a.p ∧
        a.H_drawn.IsFigure1 ∧ a.H_drawn.graph ≤ a.G.toGMGraph a.hG ∧
        a.we.length = a.G.m ∧ (∀ j < a.G.m, a.we.getD j 0 ≠ 0 ↔ j ∈ E(a.H_drawn.graph)) ∧
        a.mz.length = a.G.n ∧ (∀ v < a.G.n, a.mz.getD v 0 ≠ 0 ↔ v ∈ a.Z) ∧
        a.zCnt < a.zList.length ∧
        (∀ b : Fin (claim13AT a.p), GM13.IsProperSubwallOf (a.H_sub b) a.H_drawn.toWall) ∧
        (∀ b₁ b₂ : Fin (claim13AT a.p), b₁ ≠ b₂ →
          claim13AR a.p ≤ GM13.wallSubgraphDist a.H_drawn (a.H_sub b₁).graph (a.H_sub b₂).graph) ∧
        (∀ b : Fin (claim13AT a.p),
          (candSubwall a.W b).verts = V((a.H_sub b).graph) ∧
          (candSubwall a.W b).perimeterVerts = V((a.H_sub b).perimeter) ∧
          (candSubwall a.W b).insideVerts = (a.H_sub b).insideVerts) ∧
        a.M_W.length = a.G.n ∧ markSet a.M_W = V(a.H_drawn.graph) ∧
        g + 1 + 1 + (a.G.m + a.G.m) < 2 ^ w ∧
        claim13AT a.p < 2 ^ w ∧ Q < 2 ^ w ∧ l < 2 ^ w ∧
        oh + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
        vh + start (wallHorizVerts a.W) (Q * (2 * Q - 1)) < 2 ^ w ∧
        ov + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
        vv + start (wallVertVerts a.W) ((Q - 1) * (2 * Q)) < 2 ^ w ∧
        pWe + a.G.m < 2 ^ w ∧ pMz + a.G.n < 2 ^ w ∧
        pZList + a.zList.length < 2 ^ w ∧ mW + a.G.n < 2 ^ w ∧
        ws + peelWsSize a.G.n a.G.m k < 2 ^ w ∧ 4 < 2 ^ w ∧
        M_sub.length = a.G.n ∧ M_per.length = a.G.n ∧ M_in.length = a.G.n ∧
        inId.length = a.G.n ∧ subId.length = a.G.n ∧
        M_tgt.length = a.G.n ∧ pathBuf.length = a.G.n⌝ *
      Assn.list g a.G.encode *
      Assn.adj oh vh (Q * (2 * Q - 1)) (wallHorizVerts a.W) *
      Assn.adj ov vv ((Q - 1) * (2 * Q)) (wallVertVerts a.W) *
      Assn.list pWe a.we * Assn.list pMz a.mz * Assn.list pZList a.zList *
      Assn.list mW a.M_W *
      peelWsUnpacked ws a.G.n a.G.m k M_sub M_per M_in inId subId M_tgt pathBuf
  post := (claim13APeelRoundSpec w).post

/-- Wrapper around `spiderFindApexSpec` keeping `k_v` and `l_v` syntactically opaque in registers
and array lengths so `sep_step` and the kernel never unfold `GM13.theorem_9_2_boundK` during
`claim13APeelRound_meets_unpacked`. -/
private def spiderFindApexOpaqueSpec (w : ℕ) : Spec (SpiderApexArg × ℕ × ℕ) where
  pre := fun (a, k_v, l_v) args =>
    let G_off := offWallGraph a.G a.we a.mz
    let G' := GM09.subgraphUnion (a.G.toGMGraph a.hG)
      ((a.G.toGMGraph a.hG).induce (V(a.G.toGMGraph a.hG) \ a.Z)) a.H_drawn.graph
    ⨆ (o : ℕ) (b : ℕ) (pIn : ℕ) (pSub : ℕ) (pW : ℕ) (pF : ℕ)
      (pSrc : ℕ) (pTgt : ℕ) (pBlk : ℕ) (pWork : ℕ) (pPath : ℕ) (pHit : ℕ)
      (pMeta : ℕ) (pKind : ℕ) (pCen : ℕ) (pDeg : ℕ) (pSlot : ℕ)
      (pLCnt : ℕ) (pLTbl : ℕ) (pRLen : ℕ) (pRBuf : ℕ),
      ⌜args = [o, b, a.G.n, k_v, a.cap, l_v, pIn, pSub, pW, pF, pSrc, pTgt, pBlk, pWork, pPath, pHit,
          pMeta, pKind, pCen, pDeg, pSlot, pLCnt, pLTbl, pRLen, pRBuf] ∧
        k_v = GM13.theorem_9_2_boundK a.l a.mStar a.p ∧ l_v = a.l ∧
        a.H_drawn.IsFigure1 ∧ a.H_drawn.graph ≤ a.G.toGMGraph a.hG ∧
        (∀ j < a.G.m, a.we.getD j 0 ≠ 0 ↔ j ∈ E(a.H_drawn.graph)) ∧
        (∀ v < a.G.n, a.mz.getD v 0 ≠ 0 ↔ v ∈ a.Z) ∧
        3 ≤ a.l ∧ l_v < 2 ^ w ∧
        a.cap = k_v + 2 ∧ 5 * k_v + 4 ≤ a.maxSlots ∧
        (∀ i : Fin (GM13.theorem_9_2_boundK a.l a.mStar a.p), (a.H_sub i).IsSubwallOf a.H_drawn.toWall) ∧
        (∀ i₁ i₂ : Fin (GM13.theorem_9_2_boundK a.l a.mStar a.p), i₁ ≠ i₂ →
          GM13.theorem_9_2_boundR a.l a.mStar a.p ≤
            GM13.wallSubgraphDist a.H_drawn (a.H_sub i₁).graph (a.H_sub i₂).graph) ∧
        (∀ i : Fin (GM13.theorem_9_2_boundK a.l a.mStar a.p),
          GM13.IsNonDividingSubwall G' a.H_drawn.toWall (a.H_sub i)) ∧
        SubwallLabels a.G.n (GM13.theorem_9_2_boundK a.l a.mStar a.p) a.H_sub a.inId a.subId ∧
        a.M_W.length = a.G.n ∧ markSet a.M_W = V(a.H_drawn.graph) ∧
        a.M_F.length = a.G.n ∧ a.M_src.length = a.G.n ∧ a.M_tgt.length = a.G.n ∧
        a.M_blk.length = a.G.n ∧ a.pathBuf.length = a.G.n ∧ a.H.length = 4 ∧
        a.fMeta.length = 2 ∧ a.sKind.length = k_v ∧ a.sCenter.length = k_v ∧ a.sDeg.length = k_v ∧
        a.sSlot.length = k_v * a.cap ∧ a.leafCnt.length = k_v ∧ a.leafTbl.length = k_v * a.cap ∧
        a.rayLen.length = a.maxSlots ∧ a.rayBuf.length = a.maxSlots * a.G.n ∧
        SpiderStepPtrsFit w a.G.n (start (incNbrList G_off) a.G.n) k_v a.cap a.maxSlots
          o b pIn pSub pW pF pSrc pTgt pBlk pWork pPath pHit
          pMeta pKind pCen pDeg pSlot pLCnt pLTbl pRLen pRBuf⌝ *
      Assn.adj o b a.G.n (incNbrList G_off) *
      Assn.list pIn a.inId * Assn.list pSub a.subId *
      Assn.list pW a.M_W * Assn.list pF a.M_F *
      Assn.list pSrc a.M_src * Assn.list pTgt a.M_tgt * Assn.list pBlk a.M_blk *
      Assn.block pWork (a.G.n + a.G.n) * Assn.list pPath a.pathBuf * Assn.list pHit a.H *
      Assn.list pMeta a.fMeta * Assn.list pKind a.sKind * Assn.list pCen a.sCenter *
      Assn.list pDeg a.sDeg * Assn.list pSlot a.sSlot * Assn.list pLCnt a.leafCnt *
      Assn.list pLTbl a.leafTbl * Assn.list pRLen a.rayLen * Assn.list pRBuf a.rayBuf
  post := fun (a, k_v, l_v) args v =>
    let G_off := offWallGraph a.G a.we a.mz
    ⨆ (o : ℕ) (b : ℕ) (pIn : ℕ) (pSub : ℕ) (pW : ℕ) (pF : ℕ)
      (pSrc : ℕ) (pTgt : ℕ) (pBlk : ℕ) (pWork : ℕ) (pPath : ℕ) (pHit : ℕ)
      (pMeta : ℕ) (pKind : ℕ) (pCen : ℕ) (pDeg : ℕ) (pSlot : ℕ)
      (pLCnt : ℕ) (pLTbl : ℕ) (pRLen : ℕ) (pRBuf : ℕ)
      (M_F' : List ℕ) (M_src' : List ℕ) (M_tgt' : List ℕ) (M_blk' : List ℕ)
      (pathBuf' : List ℕ) (H' : List ℕ)
      (fMeta' : List ℕ) (sKind' : List ℕ) (sCenter' : List ℕ) (sDeg' : List ℕ) (sSlot' : List ℕ)
      (leafCnt' : List ℕ) (leafTbl' : List ℕ) (rayLen' : List ℕ) (rayBuf' : List ℕ),
      ⌜args = [o, b, a.G.n, k_v, a.cap, l_v, pIn, pSub, pW, pF, pSrc, pTgt, pBlk, pWork, pPath, pHit,
          pMeta, pKind, pCen, pDeg, pSlot, pLCnt, pLTbl, pRLen, pRBuf] ∧
        M_F'.length = a.G.n ∧ M_src'.length = a.G.n ∧ M_tgt'.length = a.G.n ∧
        M_blk'.length = a.G.n ∧ pathBuf'.length = a.G.n ∧ H'.length = 4 ∧
        fMeta'.length = 2 ∧ sKind'.length = k_v ∧ sCenter'.length = k_v ∧ sDeg'.length = k_v ∧
        sSlot'.length = k_v * a.cap ∧ leafCnt'.length = k_v ∧ leafTbl'.length = k_v * a.cap ∧
        rayLen'.length = a.maxSlots ∧ rayBuf'.length = a.maxSlots * a.G.n ∧
        (H'.getD 0 0 = 0 ∨ H'.getD 0 0 = 1) ∧
        (H'.getD 0 0 = 1 →
          v < a.G.n ∧ v ∉ a.Z ∧ ∃ S, GM13.IsLMStarOver (a.G.toGMGraph a.hG) a.H_drawn a.l a.mStar S v) ∧
        (¬ GM13.HasGraphModel (GM16.completeGraph a.p) (a.G.toGMGraph a.hG) →
          H'.getD 0 0 = 1 ∧ v < a.G.n ∧ v ∉ a.Z ∧
            ∃ S, GM13.IsLMStarOver (a.G.toGMGraph a.hG) a.H_drawn a.l a.mStar S v)⌝ *
      Assn.adj o b a.G.n (incNbrList G_off) *
      Assn.list pIn a.inId * Assn.list pSub a.subId *
      Assn.list pW a.M_W * Assn.list pF M_F' *
      Assn.list pSrc M_src' * Assn.list pTgt M_tgt' * Assn.list pBlk M_blk' *
      Assn.block pWork (a.G.n + a.G.n) * Assn.list pPath pathBuf' * Assn.list pHit H' *
      Assn.list pMeta fMeta' * Assn.list pKind sKind' * Assn.list pCen sCenter' *
      Assn.list pDeg sDeg' * Assn.list pSlot sSlot' * Assn.list pLCnt leafCnt' *
      Assn.list pLTbl leafTbl' * Assn.list pRLen rayLen' * Assn.list pRBuf rayBuf'

private lemma tri_of_pre_le_bot {w : ℕ} {prog : Program} {P : Regs → Assn} {s : Stmt}
    {Q : Outcome → Regs → Assn} (hbot : ∀ ρ, P ρ ≤ ⊥) : Tri w prog P s Q := by
  intro st _ h _ c hpre _ _ _ _
  exact False.elim (hbot st.regs h c hpre)

private theorem spiderFindApex_meets_opaque {w : ℕ} {prog : Program} {findApexP : ℕ}
    (hapex : Meets w prog findApexP ((spiderFindApexSpec w).withCost fun a _ =>
      spiderFindApexCost a.G.n (offWallGraph a.G a.we a.mz).m
        (GM13.theorem_9_2_boundK a.l a.mStar a.p) a.cap)) :
    Meets w prog findApexP ((spiderFindApexOpaqueSpec w).withCost fun (a, k_v, _) _ =>
      spiderFindApexCost a.G.n (offWallGraph a.G a.we a.mz).m k_v a.cap) := by
  obtain ⟨body, hproc, ht⟩ := hapex
  refine ⟨body, hproc, fun ⟨a, k_v, l_v⟩ args => ?_⟩
  by_cases hkl : k_v = GM13.theorem_9_2_boundK a.l a.mStar a.p ∧ l_v = a.l
  · rcases hkl with ⟨rfl, rfl⟩
    refine (ht a args).conseq (fun ρ => ?_) (fun o _ => le_trans ?_ (by
      calc _ = _ * 1 := (mul_one _).symm
        _ ≤ _ * Assn.gc := Assn.mul_le_mul_of_le le_rfl Assn.one_le_gc))
    · refine le_trans ?_ (by
        calc _ = _ * 1 := (mul_one _).symm
          _ ≤ _ * Assn.gc := Assn.mul_le_mul_of_le le_rfl Assn.one_le_gc)
      dsimp only [Spec.withCost, spiderFindApexOpaqueSpec, spiderFindApexSpec]
      simp only [Assn.mul_iSup, Assn.iSup_mul]
      refine iSup_le fun x1 => iSup_le fun x2 => iSup_le fun x3 => iSup_le fun x4 =>
        iSup_le fun x5 => iSup_le fun x6 => iSup_le fun x7 => iSup_le fun x8 =>
        iSup_le fun x9 => iSup_le fun x10 => iSup_le fun x11 => iSup_le fun x12 =>
        iSup_le fun x13 => iSup_le fun x14 => iSup_le fun x15 => iSup_le fun x16 =>
        iSup_le fun x17 => iSup_le fun x18 => iSup_le fun x19 => iSup_le fun x20 =>
        iSup_le fun x21 => ?_
      refine Assn.le_iSup_of x1 (Assn.le_iSup_of x2 (Assn.le_iSup_of x3 (Assn.le_iSup_of x4
        (Assn.le_iSup_of x5 (Assn.le_iSup_of x6 (Assn.le_iSup_of x7 (Assn.le_iSup_of x8
        (Assn.le_iSup_of x9 (Assn.le_iSup_of x10 (Assn.le_iSup_of x11 (Assn.le_iSup_of x12
        (Assn.le_iSup_of x13 (Assn.le_iSup_of x14 (Assn.le_iSup_of x15 (Assn.le_iSup_of x16
        (Assn.le_iSup_of x17 (Assn.le_iSup_of x18 (Assn.le_iSup_of x19 (Assn.le_iSup_of x20
        (Assn.le_iSup_of x21 ?_))))))))))))))))))))
      have hpull : ∀ (P : Prop) (A B : Assn), A * (⌜P⌝ * B) = ⌜P⌝ * (A * B) :=
        fun _ _ _ => by ac_rfl
      simp only [mul_assoc]
      rw [hpull]
      refine Assn.pure_mul_le.mpr fun ⟨h1, _, _, hrest⟩ => ?_
      rw [hpull]
      exact Assn.le_pure_mul ⟨h1, hrest⟩ le_rfl
    · exact le_rfl
  · -- Contradictory precondition: `⌜... ∧ k_v = ... ∧ l_v = ...⌝` is `⊥`
    refine tri_of_pre_le_bot fun ρ => ?_
    dsimp only [Spec.withCost, spiderFindApexOpaqueSpec]
    simp only [Assn.mul_iSup, Assn.iSup_mul]
    refine iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
      iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
      iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
      iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
      iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
      iSup_le fun _ => ?_
    have hpull : ∀ (P : Prop) (A B : Assn), A * (⌜P⌝ * B) = ⌜P⌝ * (A * B) :=
      fun _ _ _ => by ac_rfl
    simp only [mul_assoc]
    rw [hpull]
    exact Assn.pure_mul_le.mpr fun ⟨_, h1, h2, _⟩ => (hkl ⟨h1, h2⟩).elim

open Classical in
private def claim13AScanNonDivOpaqueSpec (w : ℕ) : Spec (ScanNonDivArg × ScanPtrs × ℕ × ℕ × ℕ) where
  pre := fun (a, pt, t_v, step_v, j0_v) args =>
    let Q := claim13AHeight a.p a.h
    let G_off := offWallGraph a.G a.we a.mz
    ⌜args = [a.G.n, Q, 2 * a.h + 3, t_v, step_v, j0_v, a.k,
        pt.oh, pt.vh, pt.ov, pt.vv, pt.oOff, pt.bOff, pt.mW, pt.mSub, pt.mPer, pt.mIn, pt.mTgt,
        pt.work, pt.pPath, pt.pInId, pt.pSubId] ∧
      t_v = claim13AT a.p ∧ step_v = claim13AStep a.p a.h ∧ j0_v = claim13AJ0 a.p a.h ∧
      a.H_drawn.graph ≤ a.G.toGMGraph a.hG ∧
      (∀ j < a.G.m, a.we.getD j 0 ≠ 0 ↔ j ∈ E(a.H_drawn.graph)) ∧
      (∀ v < a.G.n, a.mz.getD v 0 ≠ 0 ↔ v ∈ a.Z) ∧
      (∀ b : Fin (claim13AT a.p), GM13.IsProperSubwallOf (a.H_sub b) a.H_drawn.toWall) ∧
      Pairwise (fun b₁ b₂ : Fin (claim13AT a.p) => Disjoint V((a.H_sub b₁).graph) V((a.H_sub b₂).graph)) ∧
      (∀ b : Fin (claim13AT a.p),
        (candSubwall a.W b).verts = V((a.H_sub b).graph) ∧
        (candSubwall a.W b).perimeterVerts = V((a.H_sub b).perimeter) ∧
        (candSubwall a.W b).insideVerts = (a.H_sub b).insideVerts) ∧
      a.M_W.length = a.G.n ∧ markSet a.M_W = V(a.H_drawn.graph) ∧
      a.M_sub.length = a.G.n ∧ a.M_per.length = a.G.n ∧ a.M_in.length = a.G.n ∧
      a.M_tgt.length = a.G.n ∧ a.pathBuf.length = a.G.n ∧
      a.inId.length = a.G.n ∧ a.subId.length = a.G.n ∧
      t_v < 2 ^ w ∧ a.k + 1 < 2 ^ w ∧ Q < 2 ^ w ∧
      pt.oh + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
      pt.vh + start (wallHorizVerts a.W) (Q * (2 * Q - 1)) < 2 ^ w ∧
      pt.ov + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
      pt.vv + start (wallVertVerts a.W) ((Q - 1) * (2 * Q)) < 2 ^ w ∧
      pt.oOff + a.G.n + 1 < 2 ^ w ∧
      pt.bOff + start (incNbrList G_off) a.G.n < 2 ^ w ∧
      pt.mW + a.G.n < 2 ^ w ∧ pt.mSub + a.G.n < 2 ^ w ∧ pt.mPer + a.G.n < 2 ^ w ∧
      pt.mIn + a.G.n < 2 ^ w ∧ pt.mTgt + a.G.n < 2 ^ w ∧
      pt.work + a.G.n + a.G.n < 2 ^ w ∧ pt.pPath + a.G.n < 2 ^ w ∧
      pt.pInId + a.G.n < 2 ^ w ∧ pt.pSubId + a.G.n < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.adj pt.oh pt.vh (Q * (2 * Q - 1)) (wallHorizVerts a.W) *
    Assn.adj pt.ov pt.vv ((Q - 1) * (2 * Q)) (wallVertVerts a.W) *
    Assn.adj pt.oOff pt.bOff a.G.n (incNbrList G_off) *
    Assn.list pt.mW a.M_W * Assn.list pt.mSub a.M_sub * Assn.list pt.mPer a.M_per *
    Assn.list pt.mIn a.M_in * Assn.list pt.mTgt a.M_tgt *
    Assn.block pt.work (a.G.n + a.G.n) * Assn.list pt.pPath a.pathBuf *
    Assn.list pt.pInId a.inId * Assn.list pt.pSubId a.subId
  post := fun (a, pt, t_v, step_v, j0_v) args ndCnt =>
    let Q := claim13AHeight a.p a.h
    let G_off := offWallGraph a.G a.we a.mz
    let G' := GM09.subgraphUnion (a.G.toGMGraph a.hG)
      ((a.G.toGMGraph a.hG).induce (V(a.G.toGMGraph a.hG) \ a.Z)) a.H_drawn.graph
    ⨆ (M_sub' : List ℕ) (M_per' : List ℕ) (M_in' : List ℕ) (M_tgt' : List ℕ)
      (pathBuf' : List ℕ) (inId' : List ℕ) (subId' : List ℕ),
      ⌜args = [a.G.n, Q, 2 * a.h + 3, t_v, step_v, j0_v, a.k,
          pt.oh, pt.vh, pt.ov, pt.vv, pt.oOff, pt.bOff, pt.mW, pt.mSub, pt.mPer, pt.mIn, pt.mTgt,
          pt.work, pt.pPath, pt.pInId, pt.pSubId] ∧
        ndCnt ≤ a.k ∧
        M_sub'.length = a.G.n ∧ M_per'.length = a.G.n ∧ M_in'.length = a.G.n ∧
        M_tgt'.length = a.G.n ∧ pathBuf'.length = a.G.n ∧
        inId'.length = a.G.n ∧ subId'.length = a.G.n ∧
        (∃ sel : Fin ndCnt → Fin (claim13AT a.p),
          StrictMono sel ∧
          (∀ i : Fin ndCnt, GM13.IsNonDividingSubwall G' a.H_drawn.toWall (a.H_sub (sel i))) ∧
          SubwallLabels a.G.n ndCnt (fun i => a.H_sub (sel i)) inId' subId') ∧
        (ndCnt < a.k →
          (Finset.univ.filter fun b : Fin (claim13AT a.p) =>
            GM13.IsNonDividingSubwall G' a.H_drawn.toWall (a.H_sub b)).card < a.k)⌝ *
      Assn.adj pt.oh pt.vh (Q * (2 * Q - 1)) (wallHorizVerts a.W) *
      Assn.adj pt.ov pt.vv ((Q - 1) * (2 * Q)) (wallVertVerts a.W) *
      Assn.adj pt.oOff pt.bOff a.G.n (incNbrList G_off) *
      Assn.list pt.mW a.M_W * Assn.list pt.mSub M_sub' * Assn.list pt.mPer M_per' *
      Assn.list pt.mIn M_in' * Assn.list pt.mTgt M_tgt' *
      Assn.block pt.work (a.G.n + a.G.n) * Assn.list pt.pPath pathBuf' *
      Assn.list pt.pInId inId' * Assn.list pt.pSubId subId'

open Classical in
private theorem claim13AScanNonDiv_meets_opaque {w : ℕ} {prog : Program} {scanNonDivP : ℕ}
    (hscan : Meets w prog scanNonDivP ((claim13AScanNonDivSpec w).withCost fun a _ =>
      claim13AScanNonDivCost a.G.n a.G.m (claim13AT a.p))) :
    Meets w prog scanNonDivP ((claim13AScanNonDivOpaqueSpec w).withCost fun (a, _, t_v, _, _) _ =>
      claim13AScanNonDivCost a.G.n a.G.m t_v) := by
  obtain ⟨body, hproc, ht⟩ := hscan
  refine ⟨body, hproc, fun ⟨a, pt, t_v, step_v, j0_v⟩ args => ?_⟩
  let args0 := [a.G.n, claim13AHeight a.p a.h, 2 * a.h + 3, t_v, step_v, j0_v, a.k,
      pt.oh, pt.vh, pt.ov, pt.vv, pt.oOff, pt.bOff, pt.mW, pt.mSub, pt.mPer, pt.mIn, pt.mTgt,
      pt.work, pt.pPath, pt.pInId, pt.pSubId]
  by_cases hcond : args = args0 ∧
      t_v = claim13AT a.p ∧ step_v = claim13AStep a.p a.h ∧ j0_v = claim13AJ0 a.p a.h
  · rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
    refine (ht a args0).conseq (fun ρ => ?_) (fun o _ => ?_)
    · refine le_trans ?_ (by
        calc _ = _ * 1 := (mul_one _).symm
          _ ≤ _ * Assn.gc := Assn.mul_le_mul_of_le le_rfl Assn.one_le_gc)
      dsimp only [Spec.withCost, claim13AScanNonDivOpaqueSpec, claim13AScanNonDivSpec]
      simp only [Assn.mul_iSup, Assn.iSup_mul]
      refine Assn.le_iSup_of pt.oh (Assn.le_iSup_of pt.vh (Assn.le_iSup_of pt.ov (Assn.le_iSup_of pt.vv
        (Assn.le_iSup_of pt.oOff (Assn.le_iSup_of pt.bOff (Assn.le_iSup_of pt.mW (Assn.le_iSup_of pt.mSub
        (Assn.le_iSup_of pt.mPer (Assn.le_iSup_of pt.mIn (Assn.le_iSup_of pt.mTgt (Assn.le_iSup_of pt.work
        (Assn.le_iSup_of pt.pPath (Assn.le_iSup_of pt.pInId (Assn.le_iSup_of pt.pSubId ?_))))))))))))))
      have hpull : ∀ (P : Prop) (A B : Assn), A * (⌜P⌝ * B) = ⌜P⌝ * (A * B) :=
        fun _ _ _ => by ac_rfl
      simp only [mul_assoc]
      rw [hpull]
      refine Assn.pure_mul_le.mpr fun ⟨h1, _, _, _, hrest⟩ => ?_
      rw [hpull]
      exact Assn.le_pure_mul ⟨h1, hrest⟩ le_rfl
    · refine le_trans ?_ (by
        calc _ = _ * 1 := (mul_one _).symm
          _ ≤ _ * Assn.gc := Assn.mul_le_mul_of_le le_rfl Assn.one_le_gc)
      dsimp only [Spec.withCost, claim13AScanNonDivOpaqueSpec, claim13AScanNonDivSpec]
      refine iSup_le fun x1 => iSup_le fun x2 => iSup_le fun x3 => iSup_le fun x4 =>
        iSup_le fun x5 => iSup_le fun x6 => iSup_le fun x7 => iSup_le fun x8 =>
        iSup_le fun x9 => iSup_le fun x10 => iSup_le fun x11 => iSup_le fun x12 =>
        iSup_le fun x13 => iSup_le fun x14 => iSup_le fun x15 =>
        iSup_le fun L1 => iSup_le fun L2 => iSup_le fun L3 => iSup_le fun L4 =>
        iSup_le fun L5 => iSup_le fun L6 => iSup_le fun L7 => ?_
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨hargs, hrest⟩ => ?_
      simp only [args0, List.cons.injEq, true_and, and_true] at hargs
      rcases hargs with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine Assn.le_iSup_of L1 (Assn.le_iSup_of L2 (Assn.le_iSup_of L3 (Assn.le_iSup_of L4
        (Assn.le_iSup_of L5 (Assn.le_iSup_of L6 (Assn.le_iSup_of L7 ?_))))))
      exact Assn.le_pure_mul ⟨rfl, hrest⟩ le_rfl
  · refine tri_of_pre_le_bot fun ρ => ?_
    dsimp only [Spec.withCost, claim13AScanNonDivOpaqueSpec]
    have hpull : ∀ (P : Prop) (A B : Assn), A * (⌜P⌝ * B) = ⌜P⌝ * (A * B) :=
      fun _ _ _ => by ac_rfl
    simp only [mul_assoc]
    rw [hpull]
    exact Assn.pure_mul_le.mpr fun ⟨h0, h1, h2, h3, _⟩ => (hcond ⟨h0, h1, h2, h3⟩).elim

structure ApexBranchPtrs where
  o : ℕ
  b : ℕ
  pIn : ℕ
  pSub : ℕ
  pW : ℕ
  pF : ℕ
  pSrc : ℕ
  pTgt : ℕ
  pBlk : ℕ
  pWork : ℕ
  pPath : ℕ
  pHit : ℕ
  pMeta : ℕ
  pKind : ℕ
  pCen : ℕ
  pDeg : ℕ
  pSlot : ℕ
  pLCnt : ℕ
  pLTbl : ℕ
  pRLen : ℕ
  pRBuf : ℕ
  pMz : ℕ
  pZList : ℕ

structure ApexSmallPtrs where
  o : ℕ
  b : ℕ
  pIn : ℕ
  pSub : ℕ
  pW : ℕ
  wsSpider : ℕ
  pMz : ℕ
  pZList : ℕ

/-- The 16 spider-forest scratch buffer pointers carved sequentially from `wsSpider`. -/
def spiderWsPtrs (sp : ApexSmallPtrs) (n k : ℕ) : ApexBranchPtrs where
  o := sp.o
  b := sp.b
  pIn := sp.pIn
  pSub := sp.pSub
  pW := sp.pW
  pTgt := sp.wsSpider
  pPath := sp.wsSpider + n
  pWork := sp.wsSpider + n + n
  pF := sp.wsSpider + n + n + n + n
  pSrc := sp.wsSpider + n + n + n + n + n
  pBlk := sp.wsSpider + n + n + n + n + n + n
  pHit := sp.wsSpider + n + n + n + n + n + n + n
  pMeta := sp.wsSpider + n + n + n + n + n + n + n + 4
  pKind := sp.wsSpider + n + n + n + n + n + n + n + 4 + 2
  pCen := sp.wsSpider + n + n + n + n + n + n + n + 4 + 2 + k
  pDeg := sp.wsSpider + n + n + n + n + n + n + n + 4 + 2 + k + k
  pSlot := sp.wsSpider + n + n + n + n + n + n + n + 4 + 2 + k + k + k
  pLCnt := sp.wsSpider + n + n + n + n + n + n + n + 4 + 2 + k + k + k + k * (k + 2)
  pLTbl := sp.wsSpider + n + n + n + n + n + n + n + 4 + 2 + k + k + k + k * (k + 2) + k
  pRLen := sp.wsSpider + n + n + n + n + n + n + n + 4 + 2 + k + k + k + k * (k + 2) + k + k * (k + 2)
  pRBuf := sp.wsSpider + n + n + n + n + n + n + n + 4 + 2 + k + k + k + k * (k + 2) + k + k * (k + 2) + (5 * k + 4)
  pMz := sp.pMz
  pZList := sp.pZList

/-- Packed scratch-buffer assertion for the 16 spider-forest working arrays used by
`claim13APeelApexCall` (`mF .. rayBuf`). -/
def spiderScratchBlock (pt : ApexBranchPtrs) (n k cap maxSlots : ℕ) : Assn :=
  Assn.block pt.pF n * Assn.block pt.pSrc n * Assn.block pt.pTgt n * Assn.block pt.pBlk n *
  Assn.block pt.pPath n * Assn.block pt.pWork (n + n) * Assn.block pt.pHit 4 *
  Assn.block pt.pMeta 2 * Assn.block pt.pKind k * Assn.block pt.pCen k *
  Assn.block pt.pDeg k * Assn.block pt.pSlot (k * cap) * Assn.block pt.pLCnt k *
  Assn.block pt.pLTbl (k * cap) * Assn.block pt.pRLen maxSlots *
  Assn.block pt.pRBuf (maxSlots * n)

private lemma spiderScratch_pack {pt : ApexBranchPtrs} {n k cap maxSlots : ℕ}
    {M_F M_src M_tgt M_blk pathBuf H fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf : List ℕ}
    (h1 : M_F.length = n) (h2 : M_src.length = n) (h3 : M_tgt.length = n) (h4 : M_blk.length = n)
    (h5 : pathBuf.length = n) (h6 : H.length = 4) (h7 : fMeta.length = 2)
    (h8 : sKind.length = k) (h9 : sCenter.length = k) (h10 : sDeg.length = k)
    (h11 : sSlot.length = k * cap) (h12 : leafCnt.length = k) (h13 : leafTbl.length = k * cap)
    (h14 : rayLen.length = maxSlots) (h15 : rayBuf.length = maxSlots * n) :
    Assn.list pt.pF M_F * Assn.list pt.pSrc M_src * Assn.list pt.pTgt M_tgt * Assn.list pt.pBlk M_blk *
    Assn.block pt.pWork (n + n) * Assn.list pt.pPath pathBuf * Assn.list pt.pHit H *
    Assn.list pt.pMeta fMeta * Assn.list pt.pKind sKind * Assn.list pt.pCen sCenter *
    Assn.list pt.pDeg sDeg * Assn.list pt.pSlot sSlot * Assn.list pt.pLCnt leafCnt *
    Assn.list pt.pLTbl leafTbl * Assn.list pt.pRLen rayLen * Assn.list pt.pRBuf rayBuf ≤
      spiderScratchBlock pt n k cap maxSlots := by
  unfold spiderScratchBlock
  have hle : Assn.list pt.pF M_F * Assn.list pt.pSrc M_src * Assn.list pt.pTgt M_tgt *
      Assn.list pt.pBlk M_blk * Assn.block pt.pWork (n + n) * Assn.list pt.pPath pathBuf *
      Assn.list pt.pHit H * Assn.list pt.pMeta fMeta * Assn.list pt.pKind sKind *
      Assn.list pt.pCen sCenter * Assn.list pt.pDeg sDeg * Assn.list pt.pSlot sSlot *
      Assn.list pt.pLCnt leafCnt * Assn.list pt.pLTbl leafTbl * Assn.list pt.pRLen rayLen *
      Assn.list pt.pRBuf rayBuf ≤
      Assn.block pt.pF n * Assn.block pt.pSrc n * Assn.block pt.pTgt n * Assn.block pt.pBlk n *
      Assn.block pt.pWork (n + n) * Assn.block pt.pPath n * Assn.block pt.pHit 4 *
      Assn.block pt.pMeta 2 * Assn.block pt.pKind k * Assn.block pt.pCen k *
      Assn.block pt.pDeg k * Assn.block pt.pSlot (k * cap) * Assn.block pt.pLCnt k *
      Assn.block pt.pLTbl (k * cap) * Assn.block pt.pRLen maxSlots *
      Assn.block pt.pRBuf (maxSlots * n) := by
    repeat' apply Assn.mul_le_mul_of_le
    · exact Assn.list_le_block h1
    · exact Assn.list_le_block h2
    · exact Assn.list_le_block h3
    · exact Assn.list_le_block h4
    · exact le_rfl
    · exact Assn.list_le_block h5
    · exact Assn.list_le_block h6
    · exact Assn.list_le_block h7
    · exact Assn.list_le_block h8
    · exact Assn.list_le_block h9
    · exact Assn.list_le_block h10
    · exact Assn.list_le_block h11
    · exact Assn.list_le_block h12
    · exact Assn.list_le_block h13
    · exact Assn.list_le_block h14
    · exact Assn.list_le_block h15
  exact le_trans hle (le_of_eq (by ac_rfl))

private lemma spiderScratchBlock_eq_block (sp : ApexSmallPtrs) (n k : ℕ) :
    spiderScratchBlock (spiderWsPtrs sp n k) n k (k + 2) (5 * k + 4) =
      Assn.block sp.wsSpider (spiderWsSize n k) := by
  unfold spiderScratchBlock spiderWsPtrs; dsimp only
  have hreord :
      Assn.block (sp.wsSpider + n + n + n + n) n *
      Assn.block (sp.wsSpider + n + n + n + n + n) n *
      Assn.block sp.wsSpider n *
      Assn.block (sp.wsSpider + n + n + n + n + n + n) n *
      Assn.block (sp.wsSpider + n) n *
      Assn.block (sp.wsSpider + n + n) (n + n) *
      Assn.block (sp.wsSpider + n + n + n + n + n + n + n) 4 *
      Assn.block (sp.wsSpider + n + n + n + n + n + n + n + 4) 2 *
      Assn.block (sp.wsSpider + n + n + n + n + n + n + n + 4 + 2) k *
      Assn.block (sp.wsSpider + n + n + n + n + n + n + n + 4 + 2 + k) k *
      Assn.block (sp.wsSpider + n + n + n + n + n + n + n + 4 + 2 + k + k) k *
      Assn.block (sp.wsSpider + n + n + n + n + n + n + n + 4 + 2 + k + k + k) (k * (k + 2)) *
      Assn.block (sp.wsSpider + n + n + n + n + n + n + n + 4 + 2 + k + k + k + k * (k + 2)) k *
      Assn.block (sp.wsSpider + n + n + n + n + n + n + n + 4 + 2 + k + k + k + k * (k + 2) + k) (k * (k + 2)) *
      Assn.block (sp.wsSpider + n + n + n + n + n + n + n + 4 + 2 + k + k + k + k * (k + 2) + k + k * (k + 2)) (5 * k + 4) *
      Assn.block (sp.wsSpider + n + n + n + n + n + n + n + 4 + 2 + k + k + k + k * (k + 2) + k + k * (k + 2) + (5 * k + 4)) ((5 * k + 4) * n) =
      Assn.block sp.wsSpider n *
      Assn.block (sp.wsSpider + n) n *
      Assn.block (sp.wsSpider + n + n) (n + n) *
      Assn.block (sp.wsSpider + n + n + n + n) n *
      Assn.block (sp.wsSpider + n + n + n + n + n) n *
      Assn.block (sp.wsSpider + n + n + n + n + n + n) n *
      Assn.block (sp.wsSpider + n + n + n + n + n + n + n) 4 *
      Assn.block (sp.wsSpider + n + n + n + n + n + n + n + 4) 2 *
      Assn.block (sp.wsSpider + n + n + n + n + n + n + n + 4 + 2) k *
      Assn.block (sp.wsSpider + n + n + n + n + n + n + n + 4 + 2 + k) k *
      Assn.block (sp.wsSpider + n + n + n + n + n + n + n + 4 + 2 + k + k) k *
      Assn.block (sp.wsSpider + n + n + n + n + n + n + n + 4 + 2 + k + k + k) (k * (k + 2)) *
      Assn.block (sp.wsSpider + n + n + n + n + n + n + n + 4 + 2 + k + k + k + k * (k + 2)) k *
      Assn.block (sp.wsSpider + n + n + n + n + n + n + n + 4 + 2 + k + k + k + k * (k + 2) + k) (k * (k + 2)) *
      Assn.block (sp.wsSpider + n + n + n + n + n + n + n + 4 + 2 + k + k + k + k * (k + 2) + k + k * (k + 2)) (5 * k + 4) *
      Assn.block (sp.wsSpider + n + n + n + n + n + n + n + 4 + 2 + k + k + k + k * (k + 2) + k + k * (k + 2) + (5 * k + 4)) ((5 * k + 4) * n) := by
    ac_rfl
  rw [hreord]
  repeat (rw [block_merge_eq (by wr_omega)])
  exact congrArg (Assn.block sp.wsSpider) (by unfold spiderWsSize; wr_omega)

private lemma spiderWs_unpack (sp : ApexSmallPtrs) (n k : ℕ) :
    Assn.block sp.wsSpider (spiderWsSize n k) ≤
      ⨆ (M_F : List ℕ) (M_src : List ℕ) (M_tgt : List ℕ) (M_blk : List ℕ) (pathBuf : List ℕ)
        (H : List ℕ) (fMeta : List ℕ) (sKind : List ℕ) (sCenter : List ℕ) (sDeg : List ℕ)
        (sSlot : List ℕ) (leafCnt : List ℕ) (leafTbl : List ℕ) (rayLen : List ℕ) (rayBuf : List ℕ),
        let pt := spiderWsPtrs sp n k
        ⌜M_F.length = n ∧ M_src.length = n ∧ M_tgt.length = n ∧ M_blk.length = n ∧
          pathBuf.length = n ∧ H.length = 4 ∧ fMeta.length = 2 ∧
          sKind.length = k ∧ sCenter.length = k ∧ sDeg.length = k ∧
          sSlot.length = k * (k + 2) ∧ leafCnt.length = k ∧ leafTbl.length = k * (k + 2) ∧
          rayLen.length = 5 * k + 4 ∧ rayBuf.length = (5 * k + 4) * n⌝ *
        (Assn.list pt.pF M_F * Assn.list pt.pSrc M_src * Assn.list pt.pTgt M_tgt *
         Assn.list pt.pBlk M_blk * Assn.block pt.pWork (n + n) * Assn.list pt.pPath pathBuf *
         Assn.list pt.pHit H * Assn.list pt.pMeta fMeta * Assn.list pt.pKind sKind *
         Assn.list pt.pCen sCenter * Assn.list pt.pDeg sDeg * Assn.list pt.pSlot sSlot *
         Assn.list pt.pLCnt leafCnt * Assn.list pt.pLTbl leafTbl * Assn.list pt.pRLen rayLen *
         Assn.list pt.pRBuf rayBuf) := by
  rw [← spiderScratchBlock_eq_block sp n k]
  unfold spiderScratchBlock
  -- Unpack all 15 blocks (skipping `Assn.block pt.pWork (n + n)`)
  refine mul_block_le fun L15 h15 => ?_
  refine mul_block_right_le fun L14 h14 => ?_; rw [mul_assoc]
  refine mul_block_right_le fun L13 h13 => ?_; rw [mul_assoc]
  refine mul_block_right_le fun L12 h12 => ?_; rw [mul_assoc]
  refine mul_block_right_le fun L11 h11 => ?_; rw [mul_assoc]
  refine mul_block_right_le fun L10 h10 => ?_; rw [mul_assoc]
  refine mul_block_right_le fun L9 h9 => ?_; rw [mul_assoc]
  refine mul_block_right_le fun L8 h8 => ?_; rw [mul_assoc]
  refine mul_block_right_le fun L7 h7 => ?_; rw [mul_assoc]
  refine mul_block_right_le fun L6 h6 => ?_; rw [mul_assoc]
  -- Skip `Assn.block pt.pWork (n + n)`
  rw [mul_assoc]
  refine mul_block_right_le fun L5 h5 => ?_; rw [mul_assoc]
  refine mul_block_right_le fun L4 h4 => ?_; rw [mul_assoc]
  refine mul_block_right_le fun L3 h3 => ?_; rw [mul_assoc]
  refine mul_block_right_le fun L2 h2 => ?_; rw [mul_assoc]
  -- Unpack leftmost `Assn.block pt.pF n`
  have h1_unpack : ∀ (A : Assn),
      Assn.block (spiderWsPtrs sp n k).pF n * A =
      ⨆ L1 : List ℕ, ⌜L1.length = n⌝ * (Assn.list (spiderWsPtrs sp n k).pF L1 * A) := by
    intro A; simp only [Assn.block, Assn.iSup_mul, mul_assoc]
  rw [h1_unpack]
  refine iSup_le fun L1 => Assn.pure_mul_le.mpr fun h1 => ?_
  refine Assn.le_iSup_of L1 (Assn.le_iSup_of L2 (Assn.le_iSup_of L3 (Assn.le_iSup_of L4
    (Assn.le_iSup_of L5 (Assn.le_iSup_of L6 (Assn.le_iSup_of L7 (Assn.le_iSup_of L8
    (Assn.le_iSup_of L9 (Assn.le_iSup_of L10 (Assn.le_iSup_of L11 (Assn.le_iSup_of L12
    (Assn.le_iSup_of L13 (Assn.le_iSup_of L14 (Assn.le_iSup_of L15 ?_))))))))))))))
  refine Assn.le_pure_mul ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ ?_
  exact le_of_eq (by ac_rfl)

/-- Spec for `claim13APeelApexCall`, isolating `spiderFindApex` + conditional `mz`/`zList`
update with unpacked scratch buffers. -/
def claim13APeelApexCallSpec (w : ℕ) : Spec (SpiderApexArg × ApexBranchPtrs × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (a, pt, zList, zCnt, k_v, l_v) args =>
    let G_off := offWallGraph a.G a.we a.mz
    let G' := GM09.subgraphUnion (a.G.toGMGraph a.hG)
      ((a.G.toGMGraph a.hG).induce (V(a.G.toGMGraph a.hG) \ a.Z)) a.H_drawn.graph
    ⌜args = [pt.o, pt.b, a.G.n, k_v, a.cap, l_v, pt.pIn, pt.pSub, pt.pW, pt.pF, pt.pSrc, pt.pTgt,
        pt.pBlk, pt.pWork, pt.pPath, pt.pHit, pt.pMeta, pt.pKind, pt.pCen, pt.pDeg, pt.pSlot,
        pt.pLCnt, pt.pLTbl, pt.pRLen, pt.pRBuf, pt.pMz, pt.pZList, zCnt] ∧
      k_v = GM13.theorem_9_2_boundK a.l a.mStar a.p ∧ l_v = a.l ∧
      a.H_drawn.IsFigure1 ∧ a.H_drawn.graph ≤ a.G.toGMGraph a.hG ∧
      (∀ j < a.G.m, a.we.getD j 0 ≠ 0 ↔ j ∈ E(a.H_drawn.graph)) ∧
      a.mz.length = a.G.n ∧ (∀ v < a.G.n, a.mz.getD v 0 ≠ 0 ↔ v ∈ a.Z) ∧
      zCnt < zList.length ∧ pt.pMz + a.G.n < 2 ^ w ∧ pt.pZList + zList.length < 2 ^ w ∧
      4 < 2 ^ w ∧ 3 ≤ a.l ∧ l_v < 2 ^ w ∧
      a.cap = k_v + 2 ∧ 5 * k_v + 4 ≤ a.maxSlots ∧
      (∀ i : Fin (GM13.theorem_9_2_boundK a.l a.mStar a.p), (a.H_sub i).IsSubwallOf a.H_drawn.toWall) ∧
      (∀ i₁ i₂ : Fin (GM13.theorem_9_2_boundK a.l a.mStar a.p), i₁ ≠ i₂ →
        GM13.theorem_9_2_boundR a.l a.mStar a.p ≤
          GM13.wallSubgraphDist a.H_drawn (a.H_sub i₁).graph (a.H_sub i₂).graph) ∧
      (∀ i : Fin (GM13.theorem_9_2_boundK a.l a.mStar a.p),
        GM13.IsNonDividingSubwall G' a.H_drawn.toWall (a.H_sub i)) ∧
      SubwallLabels a.G.n (GM13.theorem_9_2_boundK a.l a.mStar a.p) a.H_sub a.inId a.subId ∧
      a.M_W.length = a.G.n ∧ markSet a.M_W = V(a.H_drawn.graph) ∧
      a.M_F.length = a.G.n ∧ a.M_src.length = a.G.n ∧ a.M_tgt.length = a.G.n ∧
      a.M_blk.length = a.G.n ∧ a.pathBuf.length = a.G.n ∧ a.H.length = 4 ∧
      a.fMeta.length = 2 ∧ a.sKind.length = k_v ∧ a.sCenter.length = k_v ∧ a.sDeg.length = k_v ∧
      a.sSlot.length = k_v * a.cap ∧ a.leafCnt.length = k_v ∧ a.leafTbl.length = k_v * a.cap ∧
      a.rayLen.length = a.maxSlots ∧ a.rayBuf.length = a.maxSlots * a.G.n ∧
      SpiderStepPtrsFit w a.G.n (start (incNbrList G_off) a.G.n) k_v a.cap a.maxSlots
        pt.o pt.b pt.pIn pt.pSub pt.pW pt.pF pt.pSrc pt.pTgt pt.pBlk pt.pWork pt.pPath pt.pHit
        pt.pMeta pt.pKind pt.pCen pt.pDeg pt.pSlot pt.pLCnt pt.pLTbl pt.pRLen pt.pRBuf⌝ *
    Assn.adj pt.o pt.b a.G.n (incNbrList G_off) *
    Assn.list pt.pIn a.inId * Assn.list pt.pSub a.subId *
    Assn.list pt.pW a.M_W * Assn.list pt.pF a.M_F *
    Assn.list pt.pSrc a.M_src * Assn.list pt.pTgt a.M_tgt * Assn.list pt.pBlk a.M_blk *
    Assn.block pt.pWork (a.G.n + a.G.n) * Assn.list pt.pPath a.pathBuf * Assn.list pt.pHit a.H *
    Assn.list pt.pMeta a.fMeta * Assn.list pt.pKind a.sKind * Assn.list pt.pCen a.sCenter *
    Assn.list pt.pDeg a.sDeg * Assn.list pt.pSlot a.sSlot * Assn.list pt.pLCnt a.leafCnt *
    Assn.list pt.pLTbl a.leafTbl * Assn.list pt.pRLen a.rayLen * Assn.list pt.pRBuf a.rayBuf *
    Assn.list pt.pMz a.mz * Assn.list pt.pZList zList
  post := fun (a, pt, zList, zCnt, k_v, l_v) args res =>
    let G_off := offWallGraph a.G a.we a.mz
    ⨆ (mz' : List ℕ) (zList' : List ℕ),
      ⌜args = [pt.o, pt.b, a.G.n, k_v, a.cap, l_v, pt.pIn, pt.pSub, pt.pW, pt.pF, pt.pSrc, pt.pTgt,
          pt.pBlk, pt.pWork, pt.pPath, pt.pHit, pt.pMeta, pt.pKind, pt.pCen, pt.pDeg, pt.pSlot,
          pt.pLCnt, pt.pLTbl, pt.pRLen, pt.pRBuf, pt.pMz, pt.pZList, zCnt] ∧
        (res = 0 ∨ res = 1) ∧
        (res = 1 → mz' = a.mz ∧ zList' = zList ∧
          GM13.HasGraphModel (GM16.completeGraph a.p) (a.G.toGMGraph a.hG)) ∧
        (res = 0 → ∃ v < a.G.n, v ∉ a.Z ∧
          mz' = a.mz.set v 1 ∧ zList' = zList.set zCnt v ∧
          ∃ S, GM13.IsLMStarOver (a.G.toGMGraph a.hG) a.H_drawn a.l a.mStar S v)⌝ *
      Assn.adj pt.o pt.b a.G.n (incNbrList G_off) *
      Assn.list pt.pIn a.inId * Assn.list pt.pSub a.subId *
      Assn.list pt.pW a.M_W *
      spiderScratchBlock pt a.G.n k_v a.cap a.maxSlots *
      Assn.list pt.pMz mz' * Assn.list pt.pZList zList'

set_option maxHeartbeats 600000 in
theorem claim13APeelApexCall_meets {w : ℕ} {prog : Program} {f findApexP : ℕ}
    (hproc : prog.procs[f]? = some (claim13APeelApexCall findApexP))
    (hapex : Meets w prog findApexP ((spiderFindApexSpec w).withCost fun a _ =>
      spiderFindApexCost a.G.n (offWallGraph a.G a.we a.mz).m
        (GM13.theorem_9_2_boundK a.l a.mStar a.p) a.cap)) :
    Meets w prog f ((claim13APeelApexCallSpec w).withCost fun (a, _, _, _, k_v, _) _ =>
      spiderFindApexCost a.G.n (offWallGraph a.G a.we a.mz).m k_v a.cap + 80) := by
  sep_enter ⟨a, pt, zList, zCnt, k_v, l_v⟩ with hk_eq hl_eq hfig hHG hWE hmzLen hZ hzCntLt hmzfit hzfit
    hw4 hl3 hl_w hcap hslots hsub hdist hndiv hLab hWlen hWset hMF hMSrc hMTgt hMBlk hPB hH
    hMeta hKind hCen hDeg hSlot hLC hLT hRL hRB hfit
  have hapexOp := spiderFindApex_meets_opaque hapex
  clear hapex
  sep_step from (a, k_v, l_v)
    with hMF1 hMSrc1 hMTgt1 hMBlk1 hPB1 hH1 hMeta1 hKind1 hCen1 hDeg1 hSlot1 hL131 hLT1 hRL1 hRB1
      hH01 hHhit hHcomp
  clear hapexOp hk_eq hl_eq
  have hgetH0 : H'[0]'(by wr_omega) = H'.getD 0 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  sep_step -- if mem[hitBuf + 0]
  · have hhit1 : H'.getD 0 0 = 1 := by wr_omega
    obtain ⟨hv_lt, hv_notZ, hstar_v⟩ := hHhit hhit1
    have hv_mz : v < a.mz.length := by wr_omega
    have hv_fit : pt.pMz + v < 2 ^ w := by wr_omega
    have hz_fit : pt.pZList + zCnt < 2 ^ w := by wr_omega
    sep_step -- mem[mz + v] := 1
    sep_step -- mem[zList + zCnt] := v
    sep_apply spiderScratch_pack hMF1 hMSrc1 hMTgt1 hMBlk1 hPB1 hH1 hMeta1 hKind1 hCen1 hDeg1
      hSlot1 hL131 hLT1 hRL1 hRB1
    have hres01 : (0 : ℕ) = 0 ∨ (0 : ℕ) = 1 := Or.inl rfl
    have hres1 : (0 : ℕ) = 1 → a.mz.set v 1 = a.mz ∧ zList.set zCnt v = zList ∧
        GM13.HasGraphModel (GM16.completeGraph a.p) (a.G.toGMGraph a.hG) :=
      fun h => by wr_omega
    have hres0 : (0 : ℕ) = 0 → ∃ v' < a.G.n, v' ∉ a.Z ∧
        a.mz.set v 1 = a.mz.set v' 1 ∧ zList.set zCnt v = zList.set zCnt v' ∧
        ∃ S, GM13.IsLMStarOver (a.G.toGMGraph a.hG) a.H_drawn a.l a.mStar S v' :=
      fun _ => ⟨v, hv_lt, hv_notZ, rfl, rfl, hstar_v⟩
    clear hsub hdist hndiv hLab hHhit hHcomp hfig hHG hWE hZ hfit hWset hH01
    sep_run
  · have hhit0 : H'.getD 0 0 = 0 := by wr_omega
    have hmod : GM13.HasGraphModel (GM16.completeGraph a.p) (a.G.toGMGraph a.hG) := by
      by_contra hnoMod
      have h1 := (hHcomp hnoMod).1
      wr_omega
    sep_apply spiderScratch_pack hMF1 hMSrc1 hMTgt1 hMBlk1 hPB1 hH1 hMeta1 hKind1 hCen1 hDeg1
      hSlot1 hL131 hLT1 hRL1 hRB1
    have hres01 : (1 : ℕ) = 0 ∨ (1 : ℕ) = 1 := Or.inr rfl
    have hres1 : (1 : ℕ) = 1 → a.mz = a.mz ∧ zList = zList ∧
        GM13.HasGraphModel (GM16.completeGraph a.p) (a.G.toGMGraph a.hG) :=
      fun _ => ⟨rfl, rfl, hmod⟩
    have hres0 : (1 : ℕ) = 0 → ∃ v < a.G.n, v ∉ a.Z ∧
        a.mz = a.mz.set v 1 ∧ zList = zList.set zCnt v ∧
        ∃ S, GM13.IsLMStarOver (a.G.toGMGraph a.hG) a.H_drawn a.l a.mStar S v :=
      fun h => by wr_omega
    clear hsub hdist hndiv hLab hHhit hHcomp hfig hHG hWE hZ hfit hWset hH01
    sep_run

structure ApexBranchArg where
  G : Graph
  hG : G.IsValid
  H_drawn : GM13.DrawnWall ℕ ℕ
  we : List ℕ
  mz : List ℕ
  Z : Set ℕ
  l : ℕ
  mStar : ℕ
  p : ℕ
  H_sub : Fin (GM13.theorem_9_2_boundK l mStar p) → GM13.Wall ℕ ℕ
  inId : List ℕ
  subId : List ℕ
  M_W : List ℕ
  zList : List ℕ
  zCnt : ℕ

private lemma spiderWs_spiderStepPtrsFit {w n e2 k_v : ℕ} {sp : ApexSmallPtrs}
    (ho : sp.o + n + 1 < 2 ^ w) (hb : sp.b + e2 < 2 ^ w)
    (hIn : sp.pIn + n < 2 ^ w) (hSub : sp.pSub + n < 2 ^ w) (hW : sp.pW + n < 2 ^ w)
    (hw4 : 4 < 2 ^ w) (hws : sp.wsSpider + spiderWsSize n k_v < 2 ^ w) :
    let pt := spiderWsPtrs sp n k_v
    SpiderStepPtrsFit w n e2 k_v (k_v + 2) (5 * k_v + 4)
      pt.o pt.b pt.pIn pt.pSub pt.pW pt.pF pt.pSrc pt.pTgt pt.pBlk pt.pWork pt.pPath pt.pHit
      pt.pMeta pt.pKind pt.pCen pt.pDeg pt.pSlot pt.pLCnt pt.pLTbl pt.pRLen pt.pRBuf := by
  dsimp only [spiderWsPtrs]
  unfold spiderWsSize at hws
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, ?_⟩
  exact ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

/-- Block-level spec for `claim13APeelApexCall` with all 16 scratch buffers packed into one
`Assn.block sp.wsSpider (spiderWsSize a.G.n k_v)`. -/
private def claim13APeelApexCallBlockSpec (w : ℕ) :
    Spec (ApexBranchArg × ApexSmallPtrs × ℕ × ℕ) where
  pre := fun (a, sp, k_v, l_v) args =>
    let G_off := offWallGraph a.G a.we a.mz
    let G' := GM09.subgraphUnion (a.G.toGMGraph a.hG)
      ((a.G.toGMGraph a.hG).induce (V(a.G.toGMGraph a.hG) \ a.Z)) a.H_drawn.graph
    let pt := spiderWsPtrs sp a.G.n k_v
    ⌜args = [pt.o, pt.b, a.G.n, k_v, k_v + 2, l_v, pt.pIn, pt.pSub, pt.pW, pt.pF, pt.pSrc, pt.pTgt,
        pt.pBlk, pt.pWork, pt.pPath, pt.pHit, pt.pMeta, pt.pKind, pt.pCen, pt.pDeg, pt.pSlot,
        pt.pLCnt, pt.pLTbl, pt.pRLen, pt.pRBuf, pt.pMz, pt.pZList, a.zCnt] ∧
      k_v = GM13.theorem_9_2_boundK a.l a.mStar a.p ∧ l_v = a.l ∧
      a.H_drawn.IsFigure1 ∧ a.H_drawn.graph ≤ a.G.toGMGraph a.hG ∧
      (∀ j < a.G.m, a.we.getD j 0 ≠ 0 ↔ j ∈ E(a.H_drawn.graph)) ∧
      a.mz.length = a.G.n ∧ (∀ v < a.G.n, a.mz.getD v 0 ≠ 0 ↔ v ∈ a.Z) ∧
      a.zCnt < a.zList.length ∧
      sp.o + a.G.n + 1 < 2 ^ w ∧ sp.b + start (incNbrList G_off) a.G.n < 2 ^ w ∧
      sp.pIn + a.G.n < 2 ^ w ∧ sp.pSub + a.G.n < 2 ^ w ∧ sp.pW + a.G.n < 2 ^ w ∧
      sp.pMz + a.G.n < 2 ^ w ∧ sp.pZList + a.zList.length < 2 ^ w ∧
      sp.wsSpider + spiderWsSize a.G.n k_v < 2 ^ w ∧
      4 < 2 ^ w ∧ 3 ≤ a.l ∧ l_v < 2 ^ w ∧
      (∀ i : Fin (GM13.theorem_9_2_boundK a.l a.mStar a.p), (a.H_sub i).IsSubwallOf a.H_drawn.toWall) ∧
      (∀ i₁ i₂ : Fin (GM13.theorem_9_2_boundK a.l a.mStar a.p), i₁ ≠ i₂ →
        GM13.theorem_9_2_boundR a.l a.mStar a.p ≤
          GM13.wallSubgraphDist a.H_drawn (a.H_sub i₁).graph (a.H_sub i₂).graph) ∧
      (∀ i : Fin (GM13.theorem_9_2_boundK a.l a.mStar a.p),
        GM13.IsNonDividingSubwall G' a.H_drawn.toWall (a.H_sub i)) ∧
      SubwallLabels a.G.n (GM13.theorem_9_2_boundK a.l a.mStar a.p) a.H_sub a.inId a.subId ∧
      a.M_W.length = a.G.n ∧ markSet a.M_W = V(a.H_drawn.graph)⌝ *
    Assn.adj sp.o sp.b a.G.n (incNbrList G_off) *
    Assn.list sp.pIn a.inId * Assn.list sp.pSub a.subId *
    Assn.list sp.pW a.M_W *
    Assn.block sp.wsSpider (spiderWsSize a.G.n k_v) *
    Assn.list sp.pMz a.mz * Assn.list sp.pZList a.zList
  post := fun (a, sp, k_v, l_v) args res =>
    let G_off := offWallGraph a.G a.we a.mz
    let pt := spiderWsPtrs sp a.G.n k_v
    ⨆ (mz' : List ℕ) (zList' : List ℕ),
      ⌜args = [pt.o, pt.b, a.G.n, k_v, k_v + 2, l_v, pt.pIn, pt.pSub, pt.pW, pt.pF, pt.pSrc, pt.pTgt,
          pt.pBlk, pt.pWork, pt.pPath, pt.pHit, pt.pMeta, pt.pKind, pt.pCen, pt.pDeg, pt.pSlot,
          pt.pLCnt, pt.pLTbl, pt.pRLen, pt.pRBuf, pt.pMz, pt.pZList, a.zCnt] ∧
        (res = 0 ∨ res = 1) ∧
        (res = 1 → mz' = a.mz ∧ zList' = a.zList ∧
          GM13.HasGraphModel (GM16.completeGraph a.p) (a.G.toGMGraph a.hG)) ∧
        (res = 0 → ∃ v < a.G.n, v ∉ a.Z ∧
          mz' = a.mz.set v 1 ∧ zList' = a.zList.set a.zCnt v ∧
          ∃ S, GM13.IsLMStarOver (a.G.toGMGraph a.hG) a.H_drawn a.l a.mStar S v)⌝ *
      Assn.adj sp.o sp.b a.G.n (incNbrList G_off) *
      Assn.list sp.pIn a.inId * Assn.list sp.pSub a.subId *
      Assn.list sp.pW a.M_W *
      Assn.block sp.wsSpider (spiderWsSize a.G.n k_v) *
      Assn.list sp.pMz mz' * Assn.list sp.pZList zList'

private theorem claim13APeelApexCall_meets_block {w : ℕ} {prog : Program} {apexCallP : ℕ}
    (hcall : Meets w prog apexCallP ((claim13APeelApexCallSpec w).withCost fun (a, _, _, _, k_v, _) _ =>
      spiderFindApexCost a.G.n (offWallGraph a.G a.we a.mz).m k_v a.cap + 80)) :
    Meets w prog apexCallP ((claim13APeelApexCallBlockSpec w).withCost fun (a, _, k_v, _) _ =>
      spiderFindApexCost a.G.n (offWallGraph a.G a.we a.mz).m k_v (k_v + 2) + 80) := by
  obtain ⟨body, hproc, ht⟩ := hcall
  refine ⟨body, hproc, fun ⟨a, sp, k_v, l_v⟩ args => ?_⟩
  let pt := spiderWsPtrs sp a.G.n k_v
  -- Pull `spiderWs_unpack` out via `Tri.exists_pre`
  have htri : Tri w prog
      (fun ρ =>
        ⨆ (M_F : List ℕ) (M_src : List ℕ) (M_tgt : List ℕ) (M_blk : List ℕ) (pathBuf : List ℕ)
          (H : List ℕ) (fMeta : List ℕ) (sKind : List ℕ) (sCenter : List ℕ) (sDeg : List ℕ)
          (sSlot : List ℕ) (leafCnt : List ℕ) (leafTbl : List ℕ) (rayLen : List ℕ) (rayBuf : List ℕ),
          let aFull : SpiderApexArg := ⟨a.G, a.hG, a.H_drawn, a.we, a.mz, a.Z, a.l, a.mStar, a.p,
            k_v + 2, 5 * k_v + 4, a.H_sub, a.inId, a.subId, a.M_W, M_F, M_src, M_tgt, M_blk,
            pathBuf, H, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf⟩
          ⌜ρ = argRegs args⌝ *
          ((claim13APeelApexCallSpec w).withCost fun (a', _, _, _, k', _) _ =>
            spiderFindApexCost a'.G.n (offWallGraph a'.G a'.we a'.mz).m k' a'.cap + 80).pre
            (aFull, pt, a.zList, a.zCnt, k_v, l_v) args)
      body
      (fun o _ =>
        ((claim13APeelApexCallBlockSpec w).withCost fun (a', _, k', _) _ =>
          spiderFindApexCost a'.G.n (offWallGraph a'.G a'.we a'.mz).m k' (k' + 2) + 80).post
          (a, sp, k_v, l_v) args o.value) := by
    refine Tri.exists_pre fun M_F => Tri.exists_pre fun M_src => Tri.exists_pre fun M_tgt =>
      Tri.exists_pre fun M_blk => Tri.exists_pre fun pathBuf => Tri.exists_pre fun H =>
      Tri.exists_pre fun fMeta => Tri.exists_pre fun sKind => Tri.exists_pre fun sCenter =>
      Tri.exists_pre fun sDeg => Tri.exists_pre fun sSlot => Tri.exists_pre fun leafCnt =>
      Tri.exists_pre fun leafTbl => Tri.exists_pre fun rayLen => Tri.exists_pre fun rayBuf => ?_
    let aFull : SpiderApexArg := ⟨a.G, a.hG, a.H_drawn, a.we, a.mz, a.Z, a.l, a.mStar, a.p,
      k_v + 2, 5 * k_v + 4, a.H_sub, a.inId, a.subId, a.M_W, M_F, M_src, M_tgt, M_blk,
      pathBuf, H, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf⟩
    refine (ht (aFull, pt, a.zList, a.zCnt, k_v, l_v) args).conseq
      (fun _ => le_trans le_rfl (by
        calc _ = _ * 1 := (mul_one _).symm
          _ ≤ _ * Assn.gc := Assn.mul_le_mul_of_le le_rfl Assn.one_le_gc))
      (fun o _ => ?_)
    refine le_trans ?_ (by
      calc _ = _ * 1 := (mul_one _).symm
        _ ≤ _ * Assn.gc := Assn.mul_le_mul_of_le le_rfl Assn.one_le_gc)
    dsimp only [Spec.withCost, claim13APeelApexCallSpec, claim13APeelApexCallBlockSpec, aFull]
    rw [spiderScratchBlock_eq_block sp a.G.n k_v]
    exact le_rfl
  refine htri.conseq (fun ρ => ?_) (fun _ _ => by
    calc _ = _ * 1 := (mul_one _).symm
      _ ≤ _ * Assn.gc := Assn.mul_le_mul_of_le le_rfl Assn.one_le_gc)
  refine le_trans ?_ (by
    calc _ = _ * 1 := (mul_one _).symm
      _ ≤ _ * Assn.gc := Assn.mul_le_mul_of_le le_rfl Assn.one_le_gc)
  dsimp only [Spec.withCost, claim13APeelApexCallBlockSpec, claim13APeelApexCallSpec]
  -- Move `Assn.block sp.wsSpider` to the right, unpack it, and assemble `aFull`
  have hreord : ∀ (P : Prop) (A1 A2 A3 A4 A5 A6 A7 A8 B : Assn),
      A8 * ((⌜P⌝ * A1 * A2 * A3 * A4 * B * A5 * A6) * A7) =
      (⌜P⌝ * A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8) * B :=
    fun _ _ _ _ _ _ _ _ _ _ => by ac_rfl
  rw [hreord]
  refine le_trans (Assn.mul_le_mul_of_le le_rfl (spiderWs_unpack sp a.G.n k_v)) ?_
  simp only [Assn.mul_iSup]
  refine iSup_le fun L1 => iSup_le fun L2 => iSup_le fun L3 => iSup_le fun L4 =>
    iSup_le fun L5 => iSup_le fun L6 => iSup_le fun L7 => iSup_le fun L8 =>
    iSup_le fun L9 => iSup_le fun L10 => iSup_le fun L11 => iSup_le fun L12 =>
    iSup_le fun L13 => iSup_le fun L14 => iSup_le fun L15 => ?_
  refine Assn.le_iSup_of L1 (Assn.le_iSup_of L2 (Assn.le_iSup_of L3 (Assn.le_iSup_of L4
    (Assn.le_iSup_of L5 (Assn.le_iSup_of L6 (Assn.le_iSup_of L7 (Assn.le_iSup_of L8
    (Assn.le_iSup_of L9 (Assn.le_iSup_of L10 (Assn.le_iSup_of L11 (Assn.le_iSup_of L12
    (Assn.le_iSup_of L13 (Assn.le_iSup_of L14 (Assn.le_iSup_of L15 ?_))))))))))))))
  have hmerge : ∀ (P Q : Prop) (A1 A2 A3 A4 A5 A6 A7 A8 B : Assn),
      (⌜P⌝ * A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8) * (⌜Q⌝ * B) =
        ⌜P ∧ Q⌝ * (A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * B) := by
    intro _ _ _ _ _ _ _ _ _ _ _; rw [Assn.pure_and]; ac_rfl
  rw [hmerge]
  refine Assn.pure_mul_le.mpr fun ⟨hP, hQ⟩ => ?_
  rcases hP with ⟨hargs, hk, hl, hfig, hHG, hWE, hmzLen, hZ, hzCntLt, ho, hb, hIn, hSub, hW,
    hmz, hzL, hws, hw4, hl3, hl_w, hsub, hdist, hndiv, hLab, hWlen, hWset⟩
  rcases hQ with ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩
  have hfit := spiderWs_spiderStepPtrsFit ho hb hIn hSub hW hw4 hws
  have hcond : args = [pt.o, pt.b, a.G.n, k_v, k_v + 2, l_v, pt.pIn, pt.pSub, pt.pW, pt.pF, pt.pSrc,
      pt.pTgt, pt.pBlk, pt.pWork, pt.pPath, pt.pHit, pt.pMeta, pt.pKind, pt.pCen, pt.pDeg, pt.pSlot,
      pt.pLCnt, pt.pLTbl, pt.pRLen, pt.pRBuf, pt.pMz, pt.pZList, a.zCnt] ∧
      k_v = GM13.theorem_9_2_boundK a.l a.mStar a.p ∧ l_v = a.l ∧
      a.H_drawn.IsFigure1 ∧ a.H_drawn.graph ≤ a.G.toGMGraph a.hG ∧
      (∀ j < a.G.m, a.we.getD j 0 ≠ 0 ↔ j ∈ E(a.H_drawn.graph)) ∧
      a.mz.length = a.G.n ∧ (∀ v < a.G.n, a.mz.getD v 0 ≠ 0 ↔ v ∈ a.Z) ∧
      a.zCnt < a.zList.length ∧ pt.pMz + a.G.n < 2 ^ w ∧ pt.pZList + a.zList.length < 2 ^ w ∧
      4 < 2 ^ w ∧ 3 ≤ a.l ∧ l_v < 2 ^ w ∧
      k_v + 2 = k_v + 2 ∧ 5 * k_v + 4 ≤ 5 * k_v + 4 ∧
      (∀ i : Fin (GM13.theorem_9_2_boundK a.l a.mStar a.p), (a.H_sub i).IsSubwallOf a.H_drawn.toWall) ∧
      (∀ i₁ i₂ : Fin (GM13.theorem_9_2_boundK a.l a.mStar a.p), i₁ ≠ i₂ →
        GM13.theorem_9_2_boundR a.l a.mStar a.p ≤
          GM13.wallSubgraphDist a.H_drawn (a.H_sub i₁).graph (a.H_sub i₂).graph) ∧
      (∀ i : Fin (GM13.theorem_9_2_boundK a.l a.mStar a.p),
        GM13.IsNonDividingSubwall
          (GM09.subgraphUnion (a.G.toGMGraph a.hG)
            ((a.G.toGMGraph a.hG).induce (V(a.G.toGMGraph a.hG) \ a.Z)) a.H_drawn.graph)
          a.H_drawn.toWall (a.H_sub i)) ∧
      SubwallLabels a.G.n (GM13.theorem_9_2_boundK a.l a.mStar a.p) a.H_sub a.inId a.subId ∧
      a.M_W.length = a.G.n ∧ markSet a.M_W = V(a.H_drawn.graph) ∧
      L1.length = a.G.n ∧ L2.length = a.G.n ∧ L3.length = a.G.n ∧ L4.length = a.G.n ∧
      L5.length = a.G.n ∧ L6.length = 4 ∧ L7.length = 2 ∧
      L8.length = k_v ∧ L9.length = k_v ∧ L10.length = k_v ∧
      L11.length = k_v * (k_v + 2) ∧ L12.length = k_v ∧ L13.length = k_v * (k_v + 2) ∧
      L14.length = 5 * k_v + 4 ∧ L15.length = (5 * k_v + 4) * a.G.n ∧
      SpiderStepPtrsFit w a.G.n (start (incNbrList (offWallGraph a.G a.we a.mz)) a.G.n)
        k_v (k_v + 2) (5 * k_v + 4)
        pt.o pt.b pt.pIn pt.pSub pt.pW pt.pF pt.pSrc pt.pTgt pt.pBlk pt.pWork pt.pPath pt.pHit
        pt.pMeta pt.pKind pt.pCen pt.pDeg pt.pSlot pt.pLCnt pt.pLTbl pt.pRLen pt.pRBuf :=
    ⟨hargs, hk, hl, hfig, hHG, hWE, hmzLen, hZ, hzCntLt, hmz, hzL, hw4, hl3, hl_w, rfl, le_rfl,
      hsub, hdist, hndiv, hLab, hWlen, hWset, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12,
      q13, q14, q15, hfit⟩
  dsimp only [pt, spiderWsPtrs] at hcond ⊢
  conv_rhs => simp only [mul_assoc]; rw [mul_left_comm (⌜ρ = argRegs args⌝)]
  exact Assn.le_pure_mul (by simpa using hcond) (le_of_eq (by ac_rfl))

/-- Spec for `claim13APeelApexBranch` (12 arguments, one contiguous `wsSpider` block). -/
def claim13APeelApexBranchSpec (w : ℕ) : Spec (ApexBranchArg × ApexSmallPtrs × ℕ × ℕ) where
  pre := fun (a, sp, k_v, l_v) args =>
    let G_off := offWallGraph a.G a.we a.mz
    let G' := GM09.subgraphUnion (a.G.toGMGraph a.hG)
      ((a.G.toGMGraph a.hG).induce (V(a.G.toGMGraph a.hG) \ a.Z)) a.H_drawn.graph
    ⌜args = [sp.o, sp.b, a.G.n, k_v, l_v, sp.pIn, sp.pSub, sp.pW, sp.wsSpider,
        sp.pMz, sp.pZList, a.zCnt] ∧
      k_v = GM13.theorem_9_2_boundK a.l a.mStar a.p ∧ l_v = a.l ∧
      a.H_drawn.IsFigure1 ∧ a.H_drawn.graph ≤ a.G.toGMGraph a.hG ∧
      (∀ j < a.G.m, a.we.getD j 0 ≠ 0 ↔ j ∈ E(a.H_drawn.graph)) ∧
      a.mz.length = a.G.n ∧ (∀ v < a.G.n, a.mz.getD v 0 ≠ 0 ↔ v ∈ a.Z) ∧
      a.zCnt < a.zList.length ∧
      sp.o + a.G.n + 1 < 2 ^ w ∧ sp.b + start (incNbrList G_off) a.G.n < 2 ^ w ∧
      sp.pIn + a.G.n < 2 ^ w ∧ sp.pSub + a.G.n < 2 ^ w ∧ sp.pW + a.G.n < 2 ^ w ∧
      sp.pMz + a.G.n < 2 ^ w ∧ sp.pZList + a.zList.length < 2 ^ w ∧
      sp.wsSpider + spiderWsSize a.G.n k_v < 2 ^ w ∧
      4 < 2 ^ w ∧ 3 ≤ a.l ∧ l_v < 2 ^ w ∧
      (∀ i : Fin (GM13.theorem_9_2_boundK a.l a.mStar a.p), (a.H_sub i).IsSubwallOf a.H_drawn.toWall) ∧
      (∀ i₁ i₂ : Fin (GM13.theorem_9_2_boundK a.l a.mStar a.p), i₁ ≠ i₂ →
        GM13.theorem_9_2_boundR a.l a.mStar a.p ≤
          GM13.wallSubgraphDist a.H_drawn (a.H_sub i₁).graph (a.H_sub i₂).graph) ∧
      (∀ i : Fin (GM13.theorem_9_2_boundK a.l a.mStar a.p),
        GM13.IsNonDividingSubwall G' a.H_drawn.toWall (a.H_sub i)) ∧
      SubwallLabels a.G.n (GM13.theorem_9_2_boundK a.l a.mStar a.p) a.H_sub a.inId a.subId ∧
      a.M_W.length = a.G.n ∧ markSet a.M_W = V(a.H_drawn.graph)⌝ *
    Assn.adj sp.o sp.b a.G.n (incNbrList G_off) *
    Assn.list sp.pIn a.inId * Assn.list sp.pSub a.subId *
    Assn.list sp.pW a.M_W *
    Assn.block sp.wsSpider (spiderWsSize a.G.n k_v) *
    Assn.list sp.pMz a.mz * Assn.list sp.pZList a.zList
  post := fun (a, sp, k_v, l_v) args res =>
    let G_off := offWallGraph a.G a.we a.mz
    ⨆ (mz' : List ℕ) (zList' : List ℕ),
      ⌜args = [sp.o, sp.b, a.G.n, k_v, l_v, sp.pIn, sp.pSub, sp.pW, sp.wsSpider,
          sp.pMz, sp.pZList, a.zCnt] ∧
        (res = 0 ∨ res = 1) ∧
        (res = 1 → mz' = a.mz ∧ zList' = a.zList ∧
          GM13.HasGraphModel (GM16.completeGraph a.p) (a.G.toGMGraph a.hG)) ∧
        (res = 0 → ∃ v < a.G.n, v ∉ a.Z ∧
          mz' = a.mz.set v 1 ∧ zList' = a.zList.set a.zCnt v ∧
          ∃ S, GM13.IsLMStarOver (a.G.toGMGraph a.hG) a.H_drawn a.l a.mStar S v)⌝ *
      Assn.adj sp.o sp.b a.G.n (incNbrList G_off) *
      Assn.list sp.pIn a.inId * Assn.list sp.pSub a.subId *
      Assn.list sp.pW a.M_W *
      Assn.block sp.wsSpider (spiderWsSize a.G.n k_v) *
      Assn.list sp.pMz mz' * Assn.list sp.pZList zList'

private lemma spiderWs_ptr_bounds {w ws n k_v : ℕ}
    (hw4 : 4 < 2 ^ w) (hws : ws + spiderWsSize n k_v < 2 ^ w) :
    ws + n < 2 ^ w ∧
    ws + n + n < 2 ^ w ∧
    ws + n + n + n < 2 ^ w ∧
    ws + n + n + n + n < 2 ^ w ∧
    ws + n + n + n + n + n < 2 ^ w ∧
    ws + n + n + n + n + n + n < 2 ^ w ∧
    ws + n + n + n + n + n + n + n < 2 ^ w ∧
    ws + n + n + n + n + n + n + n + 4 < 2 ^ w ∧
    ws + n + n + n + n + n + n + n + 4 + 2 < 2 ^ w ∧
    ws + n + n + n + n + n + n + n + 4 + 2 + k_v < 2 ^ w ∧
    ws + n + n + n + n + n + n + n + 4 + 2 + k_v + k_v < 2 ^ w ∧
    k_v + 2 < 2 ^ w ∧
    k_v * (k_v + 2) < 2 ^ w ∧
    ws + n + n + n + n + n + n + n + 4 + 2 + k_v + k_v + k_v < 2 ^ w ∧
    ws + n + n + n + n + n + n + n + 4 + 2 + k_v + k_v + k_v + k_v * (k_v + 2) < 2 ^ w ∧
    ws + n + n + n + n + n + n + n + 4 + 2 + k_v + k_v + k_v + k_v * (k_v + 2) + k_v < 2 ^ w ∧
    5 * k_v < 2 ^ w ∧
    5 * k_v + 4 < 2 ^ w ∧
    ws + n + n + n + n + n + n + n + 4 + 2 + k_v + k_v + k_v + k_v * (k_v + 2) + k_v + k_v * (k_v + 2) < 2 ^ w ∧
    ws + n + n + n + n + n + n + n + 4 + 2 + k_v + k_v + k_v + k_v * (k_v + 2) + k_v + k_v * (k_v + 2) + (5 * k_v + 4) < 2 ^ w := by
  unfold spiderWsSize at hws
  exact ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

private lemma se_hide_post {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, Q' = Q → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q := h Q rfl

set_option maxHeartbeats 600000 in
theorem claim13APeelApexBranch_meets {w : ℕ} {prog : Program} {f apexCallP : ℕ}
    (hproc : prog.procs[f]? = some (claim13APeelApexBranch apexCallP))
    (hcall : Meets w prog apexCallP ((claim13APeelApexCallSpec w).withCost fun (a, _, _, _, k_v, _) _ =>
      spiderFindApexCost a.G.n (offWallGraph a.G a.we a.mz).m k_v a.cap + 80)) :
    Meets w prog f ((claim13APeelApexBranchSpec w).withCost fun (a, _, k_v, _) _ =>
      spiderFindApexCost a.G.n (offWallGraph a.G a.we a.mz).m k_v (k_v + 2) + 220) := by
  sep_enter ⟨a, sp, k_v, l_v⟩ with hk_eq hl_eq hfig hHG hWE hmzLen hZ hzCntLt
    ho hb hIn hSub hW hmz hzL hws hw4 hl3 hl_w hsub hdist hndiv hLab hWlen hWset
  have hcallB := claim13APeelApexCall_meets_block hcall
  clear hcall
  apply se_hide_post
  intro Q_post hQ_post
  have hDefs : k_v = GM13.theorem_9_2_boundK a.l a.mStar a.p ∧ l_v = a.l ∧ True :=
    ⟨hk_eq, hl_eq, trivial⟩
  have hQ_hide : Q_post = _ ∧ True := ⟨hQ_post, trivial⟩
  clear hk_eq hl_eq hQ_post
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20⟩ :=
    spiderWs_ptr_bounds hw4 hws
  have h5_lt : 5 < 2 ^ w := by unfold spiderWsSize at hws; wr_omega
  have h2_lt : 2 < 2 ^ w := by wr_omega
  -- 19 pointer steps over a 7-atom heap (every bound hits `assumption`!)
  sep_step -- mTgt := wsSpider
  sep_step -- pathBuf := mTgt + n
  sep_step -- work := pathBuf + n
  sep_step -- mF := work + n + n
  sep_step -- mSrc := mF + n
  sep_step -- mBlk := mSrc + n
  sep_step -- hitBuf := mBlk + n
  sep_step -- fMeta := hitBuf + 4
  sep_step -- sKind := fMeta + 2
  sep_step -- sCenter := sKind + k
  sep_step -- sDeg := sCenter + k
  sep_step -- cap := k + 2
  sep_step -- kCap := k * cap
  sep_step -- sSlot := sDeg + k
  sep_step -- leafCnt := sSlot + kCap
  sep_step -- leafTbl := leafCnt + k
  sep_step -- maxSlots := 5 * k + 4
  sep_step -- rayLen := leafTbl + kCap
  sep_step -- rayBuf := rayLen + maxSlots
  subst hpathBuf hwork hmF hmSrc hmBlk hhitBuf hsKind hsDeg hkCap hleafCnt hmaxSlots hrayLen
  have hk_eq' : k_v = GM13.theorem_9_2_boundK a.l a.mStar a.p := hDefs.1
  have hl_eq' : l_v = a.l := hDefs.2.1
  dsimp only [claim13APeelApexCallBlockSpec, spiderWsPtrs] at hcallB
  sep_step from (a, sp, k_v, l_v) with hres01 hres1 hres0
  clear hcallB hDefs hk_eq' hl_eq' hsub hdist hndiv hLab hfig hHG hWE hZ hWset
  rw [hQ_hide.1]; clear hQ_hide
  sep_run

private lemma peelWs_linear_ptr_bounds {w ws n m k_v : ℕ}
    (hw4 : 4 < 2 ^ w)
    (hws_b : ws + peelWsSize n m k_v < 2 ^ w) :
    m + m < 2 ^ w ∧
    ws + 2 < 2 ^ w ∧
    ws + 2 + (m + m) < 2 ^ w ∧
    ws + 2 + (m + m) + n < 2 ^ w ∧
    ws + 2 + (m + m) + n + 1 < 2 ^ w ∧
    ws + 2 + (m + m) + n + 1 + (m + m) < 2 ^ w ∧
    ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) < 2 ^ w ∧
    ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n < 2 ^ w ∧
    ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n < 2 ^ w ∧
    ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n < 2 ^ w ∧
    ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n < 2 ^ w ∧
    ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n < 2 ^ w ∧
    ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n + n < 2 ^ w ∧
    ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n + n + n < 2 ^ w ∧
    ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n + n + n + n + n < 2 ^ w ∧
    ws + 2 + (m + m) + n + 1 + (m + m) + (m + m) + n + n + n + n + n + spiderWsSize n k_v < 2 ^ w ∧
    k_v + 1 < 2 ^ w := by
  unfold peelWsSize at hws_b
  unfold spiderWsSize
  exact ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

private lemma spiderFindApexCost_mono_m {n m₁ m₂ k : ℕ} (hm : m₁ ≤ m₂) :
    spiderFindApexCost n m₁ k (k + 2) ≤ spiderFindApexCost n m₂ k (k + 2) := by
  unfold spiderFindApexCost spiderProcessOneStepCost escapeBfsCost
  have h0 : 360 * n + 95 * (m₁ + m₁) + 260 ≤ 360 * n + 95 * (m₂ + m₂) + 260 := by wr_omega
  gcongr

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
open Classical in
private theorem claim13APeelRound_meets_unpacked {w : ℕ} {prog : Program}
    {f buildOffIncP scanNonDivP apexBranchP : ℕ}
    (hproc : prog.procs[f]? = some (claim13APeelRound buildOffIncP scanNonDivP apexBranchP))
    (hbuild : Meets w prog buildOffIncP ((claim13ABuildOffIncSpec w).withCost fun (G, _, _) _ =>
      claim13ABuildOffIncCost G.n G.m))
    (hscan : Meets w prog scanNonDivP ((claim13AScanNonDivSpec w).withCost fun a _ =>
      claim13AScanNonDivCost a.G.n a.G.m (claim13AT a.p)))
    (hapBranch : Meets w prog apexBranchP ((claim13APeelApexBranchSpec w).withCost fun (a, _, k_v, _) _ =>
      spiderFindApexCost a.G.n (offWallGraph a.G a.we a.mz).m k_v (k_v + 2) + 220)) :
    Meets w prog f ((claim13APeelRoundUnpackedSpec w).withCost fun a _ =>
      claim13APeelRoundCost a.G.n a.G.m (claim13AT a.p) (GM13.theorem_9_3_boundK a.p)) := by
  sep_enter a with hp2 hfig hHG hweLen hWE hmzLen hZ hzCntLt hsub hdist hmatch hWlen hWset
    hgfit ht_w hQ_w hl_w hoh hvh hov hvv hwefit hmzfit hzfit hmW hwsfit hw4
    hL1 hL2 hL3 hL4 hL5 hL6 hL7
  rcases a with ⟨G, hG, p, h, W, H_drawn, H_sub, we, mz, Z, zList, zCnt, M_W⟩
  dsimp only [peelWsUnpacked] at *
  let Q := claim13AHeight p h
  let k := GM13.theorem_9_3_boundK p
  let l := GM13.theorem_7_7_boundL p
  let mStar := GM13.theorem_7_7_boundM p
  let G_off := offWallGraph G we mz
  have hk_def : k = GM13.theorem_9_2_boundK l mStar p := rfl
  have hr_def : GM13.theorem_9_2_boundR l mStar p = GM13.theorem_9_3_boundR p := rfl
  have hr_le : GM13.theorem_9_2_boundR l mStar p ≤ claim13AR p := by
    rw [hr_def]; exact le_max_left _ _
  have hl3 : 3 ≤ l := (GM13.theorem_7_7_explicit.{0, 0} p hp2).1
  have hGoff_val : G_off.IsValid := offWallGraph_isValid hG we mz
  have hGoff_n : G_off.n = G.n := rfl
  have hGoff_m : G_off.m ≤ G.m := offWallGraph_m_le G we mz
  have hstart_off : start (incNbrList G_off) G.n = G_off.m + G_off.m := by
    rw [← hGoff_n]; exact start_incNbrList_eq hGoff_val
  have hdisj_H : Pairwise (fun b₁ b₂ : Fin (claim13AT p) => Disjoint V((H_sub b₁).graph) V((H_sub b₂).graph)) := by
    have hr_pos : 0 < claim13AR p := by unfold claim13AR; wr_omega
    exact fun b₁ b₂ hne => GM13.disjoint_of_pos_wallSubgraphDist (lt_of_lt_of_le hr_pos (hdist b₁ b₂ hne))
  -- Introduce opaque aliases BEFORE any `omega` / `sep_step` so GM13 bounds are never unfolded
  obtain ⟨k_v, hk_v⟩ : ∃ x : ℕ, x = GM13.theorem_9_3_boundK p := ⟨_, rfl⟩
  obtain ⟨l_v, hl_v⟩ : ∃ x : ℕ, x = GM13.theorem_7_7_boundL p := ⟨_, rfl⟩
  obtain ⟨mStar_v, hmStar_v⟩ : ∃ x : ℕ, x = GM13.theorem_7_7_boundM p := ⟨_, rfl⟩
  obtain ⟨t_v, ht_v⟩ : ∃ x : ℕ, x = claim13AT p := ⟨_, rfl⟩
  obtain ⟨step_v, hstep_v⟩ : ∃ x : ℕ, x = claim13AStep p h := ⟨_, rfl⟩
  obtain ⟨j0_v, hj0_v⟩ : ∃ x : ℕ, x = claim13AJ0 p h := ⟨_, rfl⟩
  have hscanOp := claim13AScanNonDiv_meets_opaque hscan
  clear hscan
  dsimp only [Spec.withCost, claim13APeelRoundUnpackedSpec, claim13APeelRoundSpec]
  rw [← hk_v] at hwsfit ⊢
  rw [← hl_v] at hl_w ⊢
  rw [← hmStar_v]
  rw [← hstep_v, ← hj0_v]
  rw [show [g, G.n, G.m, claim13AHeight p h, 2 * h + 3, claim13AT p, step_v, j0_v,
      k_v, l_v, oh, vh, ov, vv, pWe, pMz, pZList, zCnt, mW, ws] =
      [g, G.n, G.m, claim13AHeight p h, 2 * h + 3, t_v, step_v, j0_v,
      k_v, l_v, oh, vh, ov, vv, pWe, pMz, pZList, zCnt, mW, ws] by rw [ht_v]]
  rw [show claim13APeelRoundCost G.n G.m (claim13AT p) k_v =
      claim13APeelRoundCost G.n G.m t_v k_v by rw [ht_v]]
  rw [← ht_v] at ht_w
  -- Hide the large postcondition behind an opaque fvar `Q_post`
  apply se_hide_post
  intro Q_post hQ_post
  have hDefs : k_v = GM13.theorem_9_3_boundK p ∧ l_v = GM13.theorem_7_7_boundL p ∧
      mStar_v = GM13.theorem_7_7_boundM p ∧ t_v = claim13AT p ∧
      step_v = claim13AStep p h ∧ j0_v = claim13AJ0 p h ∧
      k_v = GM13.theorem_9_2_boundK l_v mStar_v p ∧
      GM13.theorem_9_2_boundR l_v mStar_v p ≤ claim13AR p ∧ 3 ≤ l_v ∧
      True := by
    refine ⟨hk_v, hl_v, hmStar_v, ht_v, hstep_v, hj0_v, ?_, ?_, ?_, trivial⟩
    · rw [hl_v, hmStar_v]; exact hk_v.trans hk_def
    · rw [hl_v, hmStar_v]; exact hr_le
    · rw [hl_v]; exact hl3
  have hQ_hide : Q_post = _ ∧ True := ⟨hQ_post, trivial⟩
  clear hQ_post hk_v hl_v hmStar_v ht_v hstep_v hj0_v hk_def hr_def hr_le hl3 k l mStar
  obtain ⟨hp1, hp2', hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp15,
    hws_sp, hk1_lt⟩ := peelWs_linear_ptr_bounds hw4 hwsfit
  have h2_lt : 2 < 2 ^ w := by wr_omega
  have h1_lt : 1 < 2 ^ w := by wr_omega
  -- 13 linear pointer calculations (subst immediately so every bound hits `assumption` in 1 step!)
  sep_step; subst hm2 -- m2 := m + m
  sep_step -- gOffBuf := ws
  sep_step; subst hincBuf -- incBuf := gOffBuf + 2 + m2
  sep_step; try subst hoOff -- oOff := incBuf
  sep_step; subst hbOff -- bOff := incBuf + n + 1
  sep_step; subst hmSub -- mSub := bOff + m2 + m2
  sep_step; subst hmPer -- mPer := mSub + n
  sep_step; subst hmIn -- mIn := mPer + n
  sep_step -- inId := mIn + n
  sep_step; subst inId_1 -- subId := inId + n
  sep_step; subst subId_1 -- mTgt := subId + n
  sep_step -- pathBuf := mTgt + n
  sep_step; subst pathBuf_1 -- work := pathBuf + n
  -- 1. Build `G_off` and its CSR incidence arrays
  sep_step from (G, we, mz) -- mOff := buildOffIncP(...)
  subst hmTgt hwork
  clear hbuild
  -- Split `incAssn` into `Assn.adj` + `Assn.list eb`
  sep_apply (incAssn_eq (ws + 2 + (G.m + G.m)) (ws + 2 + (G.m + G.m) + G.n + 1)
    (ws + 2 + (G.m + G.m) + G.n + 1 + (G_off.m + G_off.m)) G_off)
  -- 2. Scan candidate subwalls for non-dividing ones
  have ht_eq' : t_v = claim13AT p := hDefs.2.2.2.1
  have hstep_eq' : step_v = claim13AStep p h := hDefs.2.2.2.2.1
  have hj0_eq' : j0_v = claim13AJ0 p h := hDefs.2.2.2.2.2.1
  have hbOff_fit : ws + 2 + (G.m + G.m) + G.n + 1 + start (incNbrList G_off) G.n < 2 ^ w := by
    rw [hstart_off]; wr_omega
  let ptS : ScanPtrs :=
    ⟨oh, vh, ov, vv, ws + 2 + (G.m + G.m), ws + 2 + (G.m + G.m) + G.n + 1, mW,
     ws + 2 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m),
     ws + 2 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m) + G.n,
     ws + 2 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m) + G.n + G.n,
     ws + 2 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m) + G.n + G.n + G.n + G.n + G.n,
     ws + 2 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m) + G.n + G.n + G.n + G.n + G.n + G.n + G.n,
     ws + 2 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m) + G.n + G.n + G.n + G.n + G.n + G.n,
     ws + 2 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m) + G.n + G.n + G.n,
     ws + 2 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m) + G.n + G.n + G.n + G.n⟩
  sep_step from ((⟨G, hG, p, h, W, H_drawn, H_sub, we, mz, Z, k_v,
      M_W, M_sub, M_per, M_in, M_tgt, pathBuf, inId, subId⟩ : ScanNonDivArg), ptS, t_v, step_v, j0_v)
    with _ hnd_le hMS' hMP' hMI' hMT' hPB' hInI' hSubI' hselEx hltCard
  clear hscanOp ht_eq' hstep_eq' hj0_eq'
  sep_step -- if ndCnt < k
  · -- Case `ndCnt < k`: done! Collapse workspace back into `Assn.block ws (peelWsSize G.n G.m k)`
    clear hapBranch
    sep_apply (incAssn_eq (ws + 2 + (G.m + G.m)) (ws + 2 + (G.m + G.m) + G.n + 1)
      (ws + 2 + (G.m + G.m) + G.n + 1 + (G_off.m + G_off.m)) G_off).symm
    sep_apply collapse_offGraph_buf hGoff_m
    sep_apply collapse_offInc_buf hGoff_val hGoff_n hGoff_m
    sep_apply peelWs_pack hMS' hMP' hMI' hInI' hSubI' hMT' hPB'
    have hres01_nd : (1 : ℕ) = 0 ∨ (1 : ℕ) = 1 := Or.inr rfl
    have hres1_nd : (1 : ℕ) = 1 → mz = mz ∧ zList = zList ∧
        (¬ (Wall.completeGraph p).HasMinor G →
          (Finset.univ.filter fun b : Fin (claim13AT p) =>
            GM13.IsNonDividingSubwall
              (GM09.subgraphUnion (G.toGMGraph hG)
                ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ Z)) H_drawn.graph)
              H_drawn.toWall (H_sub b)).card < k_v) :=
      fun _ => ⟨rfl, rfl, fun _ => hltCard hcond⟩
    have hres0_nd : (1 : ℕ) = 0 → ∃ v < G.n, v ∉ Z ∧
        mz = mz.set v 1 ∧ zList = zList.set zCnt v ∧
        ∃ S, GM13.IsLMStarOver (G.toGMGraph hG) H_drawn l_v mStar_v S v :=
      fun h => by wr_omega
    have htot_nd : (claim13APeelRoundCost G.n G.m t_v k_v : ℤ) =
        (claim13ABuildOffIncCost G.n G.m : ℤ) + (claim13AScanNonDivCost G.n G.m t_v : ℤ) +
        (spiderFindApexCost G.n G.m k_v (k_v + 2) : ℤ) + 460 := by
      unfold claim13APeelRoundCost; push_cast; ring
    have hsp_nn : (0 : ℤ) ≤ (spiderFindApexCost G.n G.m k_v (k_v + 2) : ℤ) := Nat.cast_nonneg _
    clear hDefs hsub hdist hmatch hdisj_H hfig hHG hWE hZ hselEx hltCard hWset
    rw [hQ_hide.1]; clear hQ_hide
    sep_run
  · -- Case `ndCnt = k`: merge `mTgt, pathBuf, work, spiderTail` into `wsSpider` and call
    -- `claim13APeelApexBranch`!
    have hnd_eq : ndCnt = k_v := by wr_omega
    subst ndCnt
    rcases hselEx with ⟨sel, hsel_mono, hsel_ndiv, hLab'⟩
    have hsel_sub : ∀ i : Fin k_v, (H_sub (sel i)).IsSubwallOf H_drawn.toWall :=
      fun i => (hsub (sel i)).1
    have hsel_dist : ∀ i₁ i₂ : Fin k_v, i₁ ≠ i₂ →
        GM13.theorem_9_2_boundR l_v mStar_v p ≤
          GM13.wallSubgraphDist H_drawn (H_sub (sel i₁)).graph (H_sub (sel i₂)).graph :=
      fun i₁ i₂ hne => le_trans hDefs.2.2.2.2.2.2.2.1 (hdist (sel i₁) (sel i₂) (hsel_mono.injective.ne hne))
    have hcost_apex : spiderFindApexCost G.n G_off.m k_v (k_v + 2) ≤ spiderFindApexCost G.n G.m k_v (k_v + 2) :=
      spiderFindApexCost_mono_m hGoff_m
    have hk_eq92 : k_v = GM13.theorem_9_2_boundK l_v mStar_v p := hDefs.2.2.2.2.2.2.1
    have hl3_v : 3 ≤ l_v := hDefs.2.2.2.2.2.2.2.2.1
    let sel' : Fin (GM13.theorem_9_2_boundK l_v mStar_v p) → Fin (claim13AT p) :=
      fun i => sel ⟨i.1, hk_eq92.symm ▸ i.2⟩
    have hLab_eq : SubwallLabels G.n (GM13.theorem_9_2_boundK l_v mStar_v p)
        (fun i => H_sub (sel' i)) inId' subId' := by
      refine ⟨hLab'.1, hLab'.2.1, fun v hv i => hLab'.2.2.1 v hv ⟨i.1, hk_eq92.symm ▸ i.2⟩,
        fun v hv i => hLab'.2.2.2 v hv ⟨i.1, hk_eq92.symm ▸ i.2⟩⟩
    have hsel'_sub : ∀ i : Fin (GM13.theorem_9_2_boundK l_v mStar_v p),
        (H_sub (sel' i)).IsSubwallOf H_drawn.toWall :=
      fun i => hsel_sub ⟨i.1, hk_eq92.symm ▸ i.2⟩
    have hsel'_dist : ∀ i₁ i₂ : Fin (GM13.theorem_9_2_boundK l_v mStar_v p), i₁ ≠ i₂ →
        GM13.theorem_9_2_boundR l_v mStar_v p ≤
          GM13.wallSubgraphDist H_drawn (H_sub (sel' i₁)).graph (H_sub (sel' i₂)).graph :=
      fun i₁ i₂ hne => hsel_dist ⟨i₁.1, hk_eq92.symm ▸ i₁.2⟩ ⟨i₂.1, hk_eq92.symm ▸ i₂.2⟩
        (fun h => hne (Fin.ext (congrArg (Fin.val : Fin k_v → ℕ) h)))
    have hsel'_ndiv : ∀ i : Fin (GM13.theorem_9_2_boundK l_v mStar_v p),
        GM13.IsNonDividingSubwall
          (GM09.subgraphUnion (G.toGMGraph hG)
            ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ Z)) H_drawn.graph)
          H_drawn.toWall (H_sub (sel' i)) :=
      fun i => hsel_ndiv ⟨i.1, hk_eq92.symm ▸ i.2⟩
    sep_apply peelWs_merge_spider hMT' hPB'
    let spA : ApexSmallPtrs :=
      ⟨ws + 2 + (G.m + G.m), ws + 2 + (G.m + G.m) + G.n + 1,
       ws + 2 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m) + G.n + G.n + G.n,
       ws + 2 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m) + G.n + G.n + G.n + G.n,
       mW,
       ws + 2 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m) + G.n + G.n + G.n + G.n + G.n,
       pMz, pZList⟩
    sep_step from ((⟨G, hG, H_drawn, we, mz, Z, l_v, mStar_v, p,
        fun i => H_sub (sel' i), inId', subId', M_W, zList, zCnt⟩ : ApexBranchArg),
        spA, k_v, l_v)
      with hres01 hres1 hres0
    clear hapBranch
    dsimp only [ptS, spA]
    sep_apply (incAssn_eq (ws + 2 + (G.m + G.m)) (ws + 2 + (G.m + G.m) + G.n + 1)
      (ws + 2 + (G.m + G.m) + G.n + 1 + (G_off.m + G_off.m)) G_off).symm
    sep_apply collapse_offGraph_buf hGoff_m
    sep_apply collapse_offInc_buf hGoff_val hGoff_n hGoff_m
    sep_apply peelWs_pack_from_spider hMS' hMP' hMI' hInI' hSubI'
    have hres1' : res = 1 → mz' = mz ∧ zList' = zList ∧
        (¬ (Wall.completeGraph p).HasMinor G →
          (Finset.univ.filter fun b : Fin (claim13AT p) =>
            GM13.IsNonDividingSubwall
              (GM09.subgraphUnion (G.toGMGraph hG)
                ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ Z)) H_drawn.graph)
              H_drawn.toWall (H_sub b)).card < k_v) := fun hr => by
      obtain ⟨h1, h2, hmod⟩ := hres1 hr
      exact ⟨h1, h2, fun hnoKp => (hnoKp (hasMinor_completeGraph_of_gm13 hG hmod)).elim⟩
    have hap : (spiderFindApexCost G.n G_off.m k_v (k_v + 2) : ℤ) ≤
        (spiderFindApexCost G.n G.m k_v (k_v + 2) : ℤ) := by exact_mod_cast hcost_apex
    have htot : (claim13APeelRoundCost G.n G.m t_v k_v : ℤ) =
        (claim13ABuildOffIncCost G.n G.m : ℤ) + (claim13AScanNonDivCost G.n G.m t_v : ℤ) +
        (spiderFindApexCost G.n G.m k_v (k_v + 2) : ℤ) + 460 := by
      unfold claim13APeelRoundCost; push_cast; ring
    clear hDefs hsub hdist hmatch hdisj_H hfig hHG hWE hZ hltCard hWset
      hsel_sub hsel_dist hsel_ndiv hLab' hLab_eq hsel'_sub hsel'_dist hsel'_ndiv hres1 hcost_apex
    rw [hQ_hide.1]; clear hQ_hide
    sep_run
    push_cast
    wr_linarith only [hap, htot]

open Classical in
theorem claim13APeelRound_meets {w : ℕ} {prog : Program}
    {f buildOffIncP scanNonDivP apexBranchP : ℕ}
    (hproc : prog.procs[f]? = some (claim13APeelRound buildOffIncP scanNonDivP apexBranchP))
    (hbuild : Meets w prog buildOffIncP ((claim13ABuildOffIncSpec w).withCost fun (G, _, _) _ =>
      claim13ABuildOffIncCost G.n G.m))
    (hscan : Meets w prog scanNonDivP ((claim13AScanNonDivSpec w).withCost fun a _ =>
      claim13AScanNonDivCost a.G.n a.G.m (claim13AT a.p)))
    (hapBranch : Meets w prog apexBranchP ((claim13APeelApexBranchSpec w).withCost fun (a, _, k_v, _) _ =>
      spiderFindApexCost a.G.n (offWallGraph a.G a.we a.mz).m k_v (k_v + 2) + 220)) :
    Meets w prog f ((claim13APeelRoundSpec w).withCost fun a _ =>
      claim13APeelRoundCost a.G.n a.G.m (claim13AT a.p) (GM13.theorem_9_3_boundK a.p)) := by
  have hunp := claim13APeelRound_meets_unpacked hproc hbuild hscan hapBranch
  refine hunp.conseq (fun a args => ?_) (fun _ _ _ => by
    calc _ = _ * 1 := (mul_one _).symm
      _ ≤ _ * Assn.gc := Assn.mul_le_mul_of_le le_rfl Assn.one_le_gc)
  refine le_trans ?_ (by
    calc _ = _ * 1 := (mul_one _).symm
      _ ≤ _ * Assn.gc := Assn.mul_le_mul_of_le le_rfl Assn.one_le_gc)
  dsimp only [Spec.withCost, claim13APeelRoundSpec, claim13APeelRoundUnpackedSpec]
  simp only [Assn.iSup_mul]
  refine iSup_le fun g => iSup_le fun oh =>
    iSup_le fun vh => iSup_le fun ov =>
    iSup_le fun vv => iSup_le fun pWe =>
    iSup_le fun pMz => iSup_le fun pZList =>
    iSup_le fun mW => iSup_le fun ws => ?_
  calc _ ≤ (⌜args = _ ∧ _⌝ * Assn.list g a.G.encode *
            Assn.adj oh vh (claim13AHeight a.p a.h * (2 * claim13AHeight a.p a.h - 1)) (wallHorizVerts a.W) *
            Assn.adj ov vv ((claim13AHeight a.p a.h - 1) * (2 * claim13AHeight a.p a.h)) (wallVertVerts a.W) *
            Assn.list pWe a.we * Assn.list pMz a.mz * Assn.list pZList a.zList * Assn.list mW a.M_W) *
            (⨆ (M_sub : List ℕ) (M_per : List ℕ) (M_in : List ℕ) (inId : List ℕ) (subId : List ℕ)
                (M_tgt : List ℕ) (pathBuf : List ℕ),
              ⌜M_sub.length = a.G.n ∧ M_per.length = a.G.n ∧ M_in.length = a.G.n ∧
                inId.length = a.G.n ∧ subId.length = a.G.n ∧
                M_tgt.length = a.G.n ∧ pathBuf.length = a.G.n⌝ *
              peelWsUnpacked ws a.G.n a.G.m (GM13.theorem_9_3_boundK a.p)
                M_sub M_per M_in inId subId M_tgt pathBuf) *
            $ (claim13APeelRoundCost a.G.n a.G.m (claim13AT a.p) (GM13.theorem_9_3_boundK a.p) : ℤ) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (peelWs_unpack ws a.G.n a.G.m _)) le_rfl
    _ ≤ _ := by
        simp only [Assn.mul_iSup, Assn.iSup_mul]
        refine iSup_le fun L1 => iSup_le fun L2 =>
          iSup_le fun L3 => iSup_le fun L4 =>
          iSup_le fun L5 => iSup_le fun L6 => iSup_le fun L7 => ?_
        refine Assn.le_iSup_of g (Assn.le_iSup_of oh (Assn.le_iSup_of vh (Assn.le_iSup_of ov
          (Assn.le_iSup_of vv (Assn.le_iSup_of pWe (Assn.le_iSup_of pMz (Assn.le_iSup_of pZList
          (Assn.le_iSup_of mW (Assn.le_iSup_of ws (Assn.le_iSup_of L1 (Assn.le_iSup_of L2
          (Assn.le_iSup_of L3 (Assn.le_iSup_of L4 (Assn.le_iSup_of L5 (Assn.le_iSup_of L6
          (Assn.le_iSup_of L7 ?_))))))))))))))))
        have hmerge : ∀ (P Q : Prop) (A1 A2 A3 A4 A5 A6 A7 B C : Assn),
            (⌜P⌝ * A1 * A2 * A3 * A4 * A5 * A6 * A7) * (⌜Q⌝ * B) * C =
              ⌜P ∧ Q⌝ * (A1 * A2 * A3 * A4 * A5 * A6 * A7 * B * C) := by
          intro _ _ _ _ _ _ _ _ _ _ _; rw [Assn.pure_and]; ac_rfl
        rw [hmerge]
        refine Assn.pure_mul_le.mpr fun ⟨hP, hQ⟩ => ?_
        have hPQ : args = [g, a.G.n, a.G.m, claim13AHeight a.p a.h, 2 * a.h + 3, claim13AT a.p,
            claim13AStep a.p a.h, claim13AJ0 a.p a.h, GM13.theorem_9_3_boundK a.p,
            GM13.theorem_7_7_boundL a.p, oh, vh, ov, vv, pWe, pMz, pZList, a.zCnt, mW, ws] ∧
          2 ≤ a.p ∧ a.H_drawn.IsFigure1 ∧ a.H_drawn.graph ≤ a.G.toGMGraph a.hG ∧
          a.we.length = a.G.m ∧ (∀ j < a.G.m, a.we.getD j 0 ≠ 0 ↔ j ∈ E(a.H_drawn.graph)) ∧
          a.mz.length = a.G.n ∧ (∀ v < a.G.n, a.mz.getD v 0 ≠ 0 ↔ v ∈ a.Z) ∧
          a.zCnt < a.zList.length ∧
          (∀ b : Fin (claim13AT a.p), GM13.IsProperSubwallOf (a.H_sub b) a.H_drawn.toWall) ∧
          (∀ b₁ b₂ : Fin (claim13AT a.p), b₁ ≠ b₂ →
            claim13AR a.p ≤ GM13.wallSubgraphDist a.H_drawn (a.H_sub b₁).graph (a.H_sub b₂).graph) ∧
          (∀ b : Fin (claim13AT a.p),
            (candSubwall a.W b).verts = V((a.H_sub b).graph) ∧
            (candSubwall a.W b).perimeterVerts = V((a.H_sub b).perimeter) ∧
            (candSubwall a.W b).insideVerts = (a.H_sub b).insideVerts) ∧
          a.M_W.length = a.G.n ∧ markSet a.M_W = V(a.H_drawn.graph) ∧
          g + 1 + 1 + (a.G.m + a.G.m) < 2 ^ w ∧ claim13AT a.p < 2 ^ w ∧
          claim13AHeight a.p a.h < 2 ^ w ∧ GM13.theorem_7_7_boundL a.p < 2 ^ w ∧
          oh + claim13AHeight a.p a.h * (2 * claim13AHeight a.p a.h - 1) + 1 < 2 ^ w ∧
          vh + start (wallHorizVerts a.W) (claim13AHeight a.p a.h * (2 * claim13AHeight a.p a.h - 1)) < 2 ^ w ∧
          ov + (claim13AHeight a.p a.h - 1) * (2 * claim13AHeight a.p a.h) + 1 < 2 ^ w ∧
          vv + start (wallVertVerts a.W) ((claim13AHeight a.p a.h - 1) * (2 * claim13AHeight a.p a.h)) < 2 ^ w ∧
          pWe + a.G.m < 2 ^ w ∧ pMz + a.G.n < 2 ^ w ∧ pZList + a.zList.length < 2 ^ w ∧
          mW + a.G.n < 2 ^ w ∧ ws + peelWsSize a.G.n a.G.m (GM13.theorem_9_3_boundK a.p) < 2 ^ w ∧
          4 < 2 ^ w ∧
          L1.length = a.G.n ∧ L2.length = a.G.n ∧ L3.length = a.G.n ∧ L4.length = a.G.n ∧
          L5.length = a.G.n ∧ L6.length = a.G.n ∧ L7.length = a.G.n := by
          rcases hP with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18,
            p19, p20, p21, p22, p23, p24, p25, p26, p27, p28⟩
          exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18,
            p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, hQ⟩
        refine le_trans (Assn.le_pure_mul hPQ le_rfl) (le_of_eq ?_)
        simp only [mul_assoc]

/-! ## 5. `claim13APeelLoop`: Full Apex-Peeling Loop (`≤ p.choose 2` Rounds) -/

/-- Run up to `apexMax = p.choose 2` apex-peeling rounds, accumulating peeled vertices in `mz`
and `zList[0 .. zCnt - 1]`, and returning `zCnt`. -/
wram_def claim13APeelLoop (peelRoundP : ℕ)
    (g, n, m, q, hp, t, step, j0, k, l, apexMax,
     oh, vh, ov, vv, we, mz, zList, mW, ws) {
  done := 0
  zCnt := 0
  r := 0
  for round in 0 .. apexMax {
    if done {
    } else {
      r := peelRoundP(g, n, m, q, hp, t, step, j0, k, l,
        oh, vh, ov, vv, we, mz, zList, zCnt, mW, ws)
      if r {
        done := 1
        r := 0
      } else {
        zCnt := zCnt + 1
        r := 0
      }
    }
  }
  return zCnt
}

def claim13APeelLoopCost (n m p : ℕ) : ℕ :=
  p.choose 2 * (claim13APeelRoundCost n m (claim13AT p) (GM13.theorem_9_3_boundK p) + 80) + 120

structure PeelLoopArg where
  G : Graph
  hG : G.IsValid
  p : ℕ
  h : ℕ
  W : Wall G (claim13AHeight p h) (claim13AHeight p h)
  H_drawn : GM13.DrawnWall ℕ ℕ
  H_sub : Fin (claim13AT p) → GM13.Wall ℕ ℕ
  we : List ℕ
  zList : List ℕ
  M_W : List ℕ

open Classical in
def claim13APeelLoopSpec (w : ℕ) : Spec PeelLoopArg where
  pre := fun a args =>
    let Q := claim13AHeight a.p a.h
    let k := GM13.theorem_9_3_boundK a.p
    let l := GM13.theorem_7_7_boundL a.p
    let apexMax := a.p.choose 2
    ⨆ (g : ℕ) (oh : ℕ) (vh : ℕ) (ov : ℕ) (vv : ℕ)
      (pWe : ℕ) (pMz : ℕ) (pZList : ℕ) (mW : ℕ) (ws : ℕ),
      ⌜args = [g, a.G.n, a.G.m, Q, 2 * a.h + 3, claim13AT a.p, claim13AStep a.p a.h, claim13AJ0 a.p a.h,
          k, l, apexMax, oh, vh, ov, vv, pWe, pMz, pZList, mW, ws] ∧
        2 ≤ a.p ∧
        a.H_drawn.IsFigure1 ∧ a.H_drawn.graph ≤ a.G.toGMGraph a.hG ∧
        a.we.length = a.G.m ∧ (∀ j < a.G.m, a.we.getD j 0 ≠ 0 ↔ j ∈ E(a.H_drawn.graph)) ∧
        a.zList.length = apexMax ∧
        (∀ b : Fin (claim13AT a.p), GM13.IsProperSubwallOf (a.H_sub b) a.H_drawn.toWall) ∧
        (∀ b₁ b₂ : Fin (claim13AT a.p), b₁ ≠ b₂ →
          claim13AR a.p ≤ GM13.wallSubgraphDist a.H_drawn (a.H_sub b₁).graph (a.H_sub b₂).graph) ∧
        (∀ b : Fin (claim13AT a.p),
          (candSubwall a.W b).verts = V((a.H_sub b).graph) ∧
          (candSubwall a.W b).perimeterVerts = V((a.H_sub b).perimeter) ∧
          (candSubwall a.W b).insideVerts = (a.H_sub b).insideVerts) ∧
        a.M_W.length = a.G.n ∧ markSet a.M_W = V(a.H_drawn.graph) ∧
        g + 1 + 1 + (a.G.m + a.G.m) < 2 ^ w ∧
        claim13AT a.p < 2 ^ w ∧ Q < 2 ^ w ∧ l < 2 ^ w ∧
        oh + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
        vh + start (wallHorizVerts a.W) (Q * (2 * Q - 1)) < 2 ^ w ∧
        ov + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
        vv + start (wallVertVerts a.W) ((Q - 1) * (2 * Q)) < 2 ^ w ∧
        pWe + a.G.m < 2 ^ w ∧ pMz + a.G.n < 2 ^ w ∧
        pZList + apexMax < 2 ^ w ∧ mW + a.G.n < 2 ^ w ∧
        ws + peelWsSize a.G.n a.G.m k < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list g a.G.encode *
      Assn.adj oh vh (Q * (2 * Q - 1)) (wallHorizVerts a.W) *
      Assn.adj ov vv ((Q - 1) * (2 * Q)) (wallVertVerts a.W) *
      Assn.list pWe a.we * Assn.list pMz (List.replicate a.G.n 0) * Assn.list pZList a.zList *
      Assn.list mW a.M_W * Assn.block ws (peelWsSize a.G.n a.G.m k)
  post := fun a args zCnt =>
    let Q := claim13AHeight a.p a.h
    let k := GM13.theorem_9_3_boundK a.p
    let l := GM13.theorem_7_7_boundL a.p
    let apexMax := a.p.choose 2
    ⨆ (g : ℕ) (oh : ℕ) (vh : ℕ) (ov : ℕ) (vv : ℕ)
      (pWe : ℕ) (pMz : ℕ) (pZList : ℕ) (mW : ℕ) (ws : ℕ)
      (mz' : List ℕ) (zList' : List ℕ),
      ⌜args = [g, a.G.n, a.G.m, Q, 2 * a.h + 3, claim13AT a.p, claim13AStep a.p a.h, claim13AJ0 a.p a.h,
          k, l, apexMax, oh, vh, ov, vv, pWe, pMz, pZList, mW, ws] ∧
        zCnt ≤ apexMax ∧ mz'.length = a.G.n ∧ zList'.length = apexMax ∧
        ∃ Z : Finset ℕ,
          (∀ v ∈ Z, v < a.G.n) ∧
          Z.card = zCnt ∧
          (∀ v < a.G.n, mz'.getD v 0 ≠ 0 ↔ v ∈ Z) ∧
          markSet mz' = (Z : Set ℕ) ∧
          (∀ i : Fin zCnt, zList'.getD i.1 0 ∈ Z) ∧
          Function.Injective (fun i : Fin zCnt => zList'.getD i.1 0) ∧
          (¬ (Wall.completeGraph a.p).HasMinor a.G →
            Z.card < apexMax ∧
            (Finset.univ.filter fun b : Fin (claim13AT a.p) =>
              GM13.IsNonDividingSubwall
                (GM09.subgraphUnion (a.G.toGMGraph a.hG)
                  ((a.G.toGMGraph a.hG).induce (V(a.G.toGMGraph a.hG) \ (Z : Set ℕ)))
                  a.H_drawn.graph)
                a.H_drawn.toWall (a.H_sub b)).card < k)⌝ *
      Assn.list g a.G.encode *
      Assn.adj oh vh (Q * (2 * Q - 1)) (wallHorizVerts a.W) *
      Assn.adj ov vv ((Q - 1) * (2 * Q)) (wallVertVerts a.W) *
      Assn.list pWe a.we * Assn.list pMz mz' * Assn.list pZList zList' *
      Assn.list mW a.M_W * Assn.block ws (peelWsSize a.G.n a.G.m k)

set_option maxHeartbeats 800000 in
open Classical in
theorem claim13APeelLoop_meets {w : ℕ} {prog : Program} {f peelRoundP : ℕ}
    (hproc : prog.procs[f]? = some (claim13APeelLoop peelRoundP))
    (hround : Meets w prog peelRoundP ((claim13APeelRoundSpec w).withCost fun a _ =>
      claim13APeelRoundCost a.G.n a.G.m (claim13AT a.p) (GM13.theorem_9_3_boundK a.p))) :
    Meets w prog f ((claim13APeelLoopSpec w).withCost fun a _ =>
      claim13APeelLoopCost a.G.n a.G.m a.p) := by
  sep_enter a with hp2 hfig hHG hweLen hWE hzLen hsub hdist hmatch hWlen hWset
    hgfit ht_w hQ_w hl_w hoh hvh hov hvv hwefit hmzfit hzfit hmW hwsfit hw4
  rcases a with ⟨G, hG, p, h, W, H_drawn, H_sub, we, zList, M_W⟩
  dsimp only at *
  let Q := claim13AHeight p h
  let k := GM13.theorem_9_3_boundK p
  let l := GM13.theorem_7_7_boundL p
  let mStar := GM13.theorem_7_7_boundM p
  let apexMax := p.choose 2
  obtain ⟨roundC_v, hroundC_v⟩ : ∃ x : ℕ, x = claim13APeelRoundCost G.n G.m (claim13AT p) k := ⟨_, rfl⟩
  sep_step -- done := 0
  sep_step -- zCnt := 0
  sep_step -- r := 0
  sep_for (fun round (st : ℕ × ℕ × List ℕ × List ℕ) =>
    ⟨[g, G.n, G.m, Q, 2 * h + 3, claim13AT p, claim13AStep p h, claim13AJ0 p h,
        k, l, apexMax, oh, vh, ov, vv, pWe, pMz, pZList, mW, ws,
        st.1, st.2.1, 0, round],
      round ≤ apexMax ∧ (st.1 = 0 ∨ st.1 = 1) ∧ st.2.1 ≤ round ∧
        (st.1 = 0 → st.2.1 = round) ∧
        st.2.2.1.length = G.n ∧ st.2.2.2.length = apexMax ∧
        ∃ Z : Finset ℕ,
          (∀ v ∈ Z, v < G.n) ∧
          Z.card = st.2.1 ∧
          (∀ v < G.n, st.2.2.1.getD v 0 ≠ 0 ↔ v ∈ Z) ∧
          (∀ i : Fin st.2.1, st.2.2.2.getD i.1 0 ∈ Z) ∧
          Function.Injective (fun i : Fin st.2.1 => st.2.2.2.getD i.1 0) ∧
          (∀ i : Fin st.2.1, ∃ S, GM13.IsLMStarOver (G.toGMGraph hG) H_drawn l mStar S
            (st.2.2.2.getD i.1 0)) ∧
          (st.1 = 1 → ¬ (Wall.completeGraph p).HasMinor G →
            (Finset.univ.filter fun b : Fin (claim13AT p) =>
              GM13.IsNonDividingSubwall
                (GM09.subgraphUnion (G.toGMGraph hG)
                  ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ (Z : Set ℕ)))
                  H_drawn.graph)
                H_drawn.toWall (H_sub b)).card < k),
      (((apexMax - round) * (roundC_v + 65) + 30 : ℕ) : ℤ),
      [Assn.list g G.encode,
        Assn.adj oh vh (Q * (2 * Q - 1)) (wallHorizVerts W),
        Assn.adj ov vv ((Q - 1) * (2 * Q)) (wallVertVerts W),
        Assn.list pWe we, Assn.list pMz st.2.2.1, Assn.list pZList st.2.2.2,
        Assn.list mW M_W, Assn.block ws (peelWsSize G.n G.m k)]⟩)
    with ⟨done_r, zCnt_r, mz_r, zList_r⟩
  · have hdone01 : done_r = 0 ∨ done_r = 1 := hinv_1
    have hzCnt_le : zCnt_r ≤ round := hinv_2
    have hdone0 : done_r = 0 → zCnt_r = round := hinv_3
    have hmz_len : mz_r.length = G.n := hinv_4
    have hzL_len : zList_r.length = apexMax := hinv_5
    rcases hinv_6 with ⟨Z_r, hZ_lt, hZ_card, hZ_mz, hZ_mem, hZ_inj, hZ_star, hZ_done⟩
    have h1 : (apexMax - round) * (roundC_v + 65) =
        (apexMax - (round + 1)) * (roundC_v + 65) + (roundC_v + 65) := by
      rw [show apexMax - round = apexMax - (round + 1) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
    sep_step -- if done
    · -- Already done: skip round
      sep_step -- skip
      exact ⟨Z_r, hZ_lt, hZ_card, hZ_mz, hZ_mem, hZ_inj, hZ_star, hZ_done⟩
    · -- Not done (`done_r = 0`, so `zCnt_r = round < apexMax`): run one peeling round!
      have hzCnt_eq : zCnt_r = round := hdone0 hcond
      have hZ_set : ∀ v < G.n, mz_r.getD v 0 ≠ 0 ↔ v ∈ (Z_r : Set ℕ) := fun v hv => hZ_mz v hv
      sep_step from (⟨G, hG, p, h, W, H_drawn, H_sub, we, mz_r, (Z_r : Set ℕ), zList_r, zCnt_r, M_W⟩ : PeelRoundArg)
        with hr01 hr1 hr0
      sep_step -- if r
      · -- `r = 1`: peeling stopped!
        have hr_eq : r = 1 := by wr_omega
        obtain ⟨hmz_eq, hzL_eq, hnd_lt⟩ := hr1 hr_eq
        subst hmz_eq; subst hzL_eq
        sep_step -- done := 1
        sep_step -- r := 0
        · rw [← hroundC_v]; wr_omega
        · exact ⟨Z_r, hZ_lt, hZ_card, hZ_mz, hZ_mem, hZ_inj, hZ_star, fun _ => hnd_lt⟩
      · -- `r = 0`: peeled a new apex `v < G.n`, `v ∉ Z_r`!
        obtain ⟨v, hv_lt, hv_notZ, hmz_set, hzL_set, hstar_v⟩ := hr0 hcond_1
        subst hmz_set; subst hzL_set
        have hv_notZ' : v ∉ Z_r := hv_notZ
        sep_step -- zCnt := zCnt + 1
        sep_step -- r := 0
        · rw [← hroundC_v]; wr_omega
        · refine ⟨insert v Z_r, ?_, ?_, ?_, ?_, ?_, ?_, fun h => by wr_omega⟩
          · intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hv_lt
            · exact hZ_lt u hu'
          · rw [Finset.card_insert_of_notMem hv_notZ', hZ_card]
          · intro u hu
            by_cases huv : u = v
            · subst huv
              rw [getD_set_self (by wr_omega)]
              simp
            · rw [getD_set_ne huv, hZ_mz u hu, Finset.mem_insert]
              simp [huv]
          · intro i
            rcases Nat.lt_succ_iff_lt_or_eq.mp i.2 with hi | hi
            · rw [getD_set_ne (by wr_omega)]
              exact Finset.mem_insert_of_mem (hZ_mem ⟨i.1, hi⟩)
            · rw [hi, getD_set_self (by wr_omega)]
              exact Finset.mem_insert_self v Z_r
          · intro i j hij
            dsimp only at hij
            rcases Nat.lt_succ_iff_lt_or_eq.mp i.2 with hi | hi <;>
            rcases Nat.lt_succ_iff_lt_or_eq.mp j.2 with hj | hj
            · rw [getD_set_ne (by wr_omega), getD_set_ne (by wr_omega)] at hij
              have := hZ_inj (a₁ := ⟨i.1, hi⟩) (a₂ := ⟨j.1, hj⟩) hij
              exact Fin.ext (congrArg (Fin.val : Fin zCnt_r → ℕ) this)
            · rw [getD_set_ne (by wr_omega), hj, getD_set_self (by wr_omega)] at hij
              exact (hv_notZ' (hij ▸ hZ_mem ⟨i.1, hi⟩)).elim
            · rw [hi, getD_set_self (by wr_omega), getD_set_ne (by wr_omega)] at hij
              exact (hv_notZ' (hij.symm ▸ hZ_mem ⟨j.1, hj⟩)).elim
            · exact Fin.ext (by wr_omega)
          · intro i
            rcases Nat.lt_succ_iff_lt_or_eq.mp i.2 with hi | hi
            · rw [getD_set_ne (by wr_omega)]; exact hZ_star ⟨i.1, hi⟩
            · rw [hi, getD_set_self (by wr_omega)]; exact hstar_v
  · -- Loop exit (`round = apexMax = p.choose 2`)
    rcases hinv_6 with ⟨Z_fin, hZ_lt, hZ_card, hZ_mz, hZ_mem, hZ_inj, hZ_star, hZ_done⟩
    have hmark_eq : markSet mz_r = (Z_fin : Set ℕ) := by
      ext u
      simp only [markSet, Set.mem_ofPred_eq, hinv_4, Finset.mem_coe]
      constructor
      · rintro ⟨hu, hne⟩; exact (hZ_mz u hu).mp hne
      · intro hu; exact ⟨hZ_lt u hu, (hZ_mz u (hZ_lt u hu)).mpr hu⟩
    have hfin_noKp : ¬ (Wall.completeGraph p).HasMinor G →
        Z_fin.card < apexMax ∧
        (Finset.univ.filter fun b : Fin (claim13AT p) =>
          GM13.IsNonDividingSubwall
            (GM09.subgraphUnion (G.toGMGraph hG)
              ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ (Z_fin : Set ℕ)))
              H_drawn.graph)
            H_drawn.toWall (H_sub b)).card < k := by
      intro hnoKp
      have hz_lt : zCnt_r < apexMax := by
        by_contra hge
        have hzeq : zCnt_r = apexMax := by wr_omega
        subst hzeq
        exact claim13A_peel_termination hG hp2 hnoKp hfig hHG
          (fun i => zList_r.getD i.1 0) hZ_inj hZ_star
      have hdone1 : done_r = 1 := by
        rcases hinv_1 with h0 | h1
        · have := hinv_3 h0; wr_omega
        · exact h1
      exact ⟨by wr_omega, hZ_done hdone1 hnoKp⟩
    sep_run
    exact ⟨Z_fin, hZ_lt, hZ_card, hZ_mz, hmark_eq, hZ_mem, hZ_inj, hfin_noKp⟩
  · -- Initial budget & invariant
    have h1 : apexMax * (roundC_v + 65) + apexMax * 9 ≤
        apexMax * (roundC_v + 80) := by
      have : apexMax * (roundC_v + 65) + apexMax * 9 =
          apexMax * (roundC_v + 74) := by ring
      rw [this]; exact Nat.mul_le_mul_left apexMax (by wr_omega)
    unfold claim13APeelLoopCost; rw [← hroundC_v]; dsimp only [apexMax, k] at h1 ⊢
    simp only [Nat.sub_zero]; wr_omega
  · refine ⟨∅, fun _ h => by simp at h, rfl, ?_, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun h => by wr_omega⟩
    intro v hv
    rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
    simp

end MinorDecomp.Wall

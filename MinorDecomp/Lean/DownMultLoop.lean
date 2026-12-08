module

public import MinorDecomp.Lean.DownMultTurn
public import MinorDecomp.Lean.DownSicInv
import MinorDecomp.Wram.FastArithHook

/-!
# The loop of Lemma 9.4 over the nodes

The fix of Lemma 9.4 (`lem:algdownwlsemiconmult`) takes the nodes of the start `S₀` in a
top-down order `q` and runs the turn of each internal node (`muTurn`). A turn splits only its node
`t`, and only by hyperedges below the parent of `t`. So the other nodes of `S₀` keep their degrees,
torso sizes and torsos (`MuKeep`, `IsSplitState.bagOf_other`), and the new nodes have torsos of
multiplicity at most `2`. After the loop every internal node has multiplicity at most `3`, and with
the facts of Lemma 9.2 this is the input of Lemma 9.9 (`DwHyp`, by `MuGlob.dwHyp`).

The turn of `t` costs `muTn` on the degree and the torso size of `t` in `S₀`; the loop costs the sum
of these (`muSum (muF S₀ k K) q`). The room of the store and the tank words are summed the same
way (`muFU`, `muFT`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open SBDState

variable {G : HGraph ℕ ℕ}

/-! ## The sums over the nodes -/

/-- The sum of `f` over a list of nodes. -/
def muSum (f : ℕ → ℕ) (l : List ℕ) : ℕ := (l.map f).sum

lemma muSum_take_succ (f : ℕ → ℕ) {q : List ℕ} {i : ℕ} (hi : i < q.length) :
    muSum f (q.take (i + 1)) = muSum f (q.take i) + f (q.getD i 0) := by
  unfold muSum
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]
  simp only [Option.toList_some, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton]

lemma muSum_drop_succ (f : ℕ → ℕ) {q : List ℕ} {i : ℕ} (hi : i < q.length) :
    muSum f (q.drop i) = f (q.getD i 0) + muSum f (q.drop (i + 1)) := by
  unfold muSum
  rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem _ _ hi]
  simp only [List.map_cons, List.sum_cons]

lemma muSum_take_le (f : ℕ → ℕ) (q : List ℕ) (i : ℕ) : muSum f (q.take i) ≤ muSum f q := by
  unfold muSum
  have h := congrArg (fun l => (l.map f).sum) (List.take_append_drop i q)
  simp only [List.map_append, List.sum_append] at h
  wr_omega

/-- The steps of the turn of `x` in `S₀`, and `0` for a leaf. -/
def muF (S0 : SBDState) (k K x : ℕ) : ℕ :=
  if S0.nIsLeaf.getD x 0 = 0 then muTn k K (S0.nSize.getD x 0) (S0.nDeg.getD x 0) else 0

/-- The room of the store used by the turn of `x`, and `0` for a leaf. -/
def muFU (S0 : SBDState) (K x : ℕ) : ℕ :=
  if S0.nIsLeaf.getD x 0 = 0 then (S0.nDeg.getD x 0 - 3) * (3 * K + 4) else 0

/-- The tank words of the turn of `x`, and `0` for a leaf. -/
def muFT (S0 : SBDState) (k x : ℕ) : ℕ :=
  if S0.nIsLeaf.getD x 0 = 0 then muTk k (S0.nSize.getD x 0) (S0.nDeg.getD x 0) else 0

/-! ## The facts along the loop -/

/-- Fewer nodes done. -/
lemma MuGlob.mono_done {k N0 : ℕ} {D D' : ℕ → Prop} {S : SBDState} (hG : MuGlob G k N0 D S)
    (h : ∀ y, D' y → D y) : MuGlob G k N0 D' S :=
  { hG with mult := fun x hx hxa hxl hxd => hG.mult x hx hxa hxl (hxd.imp_left (h x)) }

/-- A leaf can be added to the nodes done. -/
lemma MuGlob.addLeaf {k N0 : ℕ} {Done : ℕ → Prop} {S : SBDState} (hG : MuGlob G k N0 Done S)
    {x : ℕ} (hx : S.nIsLeaf.getD x 0 ≠ 0) : MuGlob G k N0 (fun y => Done y ∨ y = x) S :=
  hG.addDone fun _ _ hl => absurd hl hx

/-- The node at place `i` of a list without repeats is not among the first `i`. -/
lemma getD_not_mem_take {q : List ℕ} (hnd : q.Nodup) {i : ℕ} (hi : i < q.length) :
    q.getD i 0 ∉ q.take i := by
  intro hm
  obtain ⟨m, hm, hmq, he⟩ := mem_take_iff.mp hm
  exact getD_ne_of_nodup hnd hmq hi (by wr_omega) he

/-- The facts of the start: those of Lemma 9.2. No node is done yet, and no node is new. -/
lemma muGlob_start {k : ℕ} {S0 : SBDState} (h : ScOut G k S0) :
    MuGlob G k S0.nodeNext (fun _ => False) S0 := by
  obtain ⟨hVA, hadh, hsic, hunbr, hroot⟩ := h
  refine ⟨hVA, hadh, hroot, hunbr, hsic, fun x hx hxa _ hxd => ?_⟩
  rcases hxd with hf | hN
  · exact hf.elim
  · exact absurd (hVA.1.active_lt x hx hxa) (by wr_omega)

/-- The input of the loop: the start `S₀` with its top-down order `q`, the room `M`, the scratch
areas of the splits, and the tank at `b` of `R` words with its pointer at `hp`. -/
structure MuLpIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  S0 : SBDState
  q : List ℕ
  M : ℕ
  sc : MuScr
  hp : ℕ
  b : ℕ
  R : ℕ

/-- The state of the loop before the turn `i`, with the store `S` and the tank at `b'` of `R'`
words. -/
structure MuLoopInv (w : ℕ) (x : MuLpIn) (i : ℕ) (S : SBDState) (b' R' : ℕ) : Prop where
  i_le : i ≤ x.q.length
  glob : MuGlob x.G x.k x.S0.nodeNext (fun y => y ∈ x.q.take i) S
  act : ∀ y < x.S0.nodeNext, S.nActive.getD y 0 = x.S0.nActive.getD y 0
  leaf : ∀ y < x.S0.nodeNext, S.nIsLeaf.getD y 0 = x.S0.nIsLeaf.getD y 0
  deg : ∀ y < x.S0.nodeNext, y ∉ x.q.take i → S.nDeg.getD y 0 = x.S0.nDeg.getD y 0
  size : ∀ y < x.S0.nodeNext, y ∉ x.q.take i → S.nSize.getD y 0 = x.S0.nSize.getD y 0
  next : x.S0.nodeNext ≤ S.nodeNext
  capN : S.capN = x.S0.capN
  res : DwRes x.L w x.S0 (muSum (muFU x.S0 x.sc.K) (x.q.take i)) S
  tank : x.R ≤ R' + muSum (muFT x.S0 x.k) (x.q.take i)
  tank_w : b' + R' < 2 ^ w

/-! ## The program -/

/-- **The loop of Lemma 9.4** over the nodes `q[0], …, q[n - 1]`: the turn of each internal node. -/
wram_def muLoop (turnP : ℕ)
    (sbdDescP, qP, n, kk, hpP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P) {
  leafP := mem[sbdDescP + 3]
  i := 0
  x := 0
  lf := 0
  z := 0
  while i < n {
    x := mem[qP + i]
    lf := mem[leafP + x]
    if lf == 0 {
      z := turnP(sbdDescP, x, kk, hpP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P)
    } else {
    }
    i := i + 1
  }
  return 0
}

/-- **The loop of Lemma 9.4.** From the output of Lemma 9.2, the loop reaches the input of
Lemma 9.9. -/
def muLpSpec (w : ℕ) : Spec MuLpIn where
  pre := fun x args => ⨆ (qP : ℕ),
    ⌜args = [x.L.descP, qP, x.q.length, 2 * x.k, x.hp, x.sc.cP, x.sc.vOutP, x.sc.bdOutP,
        x.sc.gBdOutP, x.sc.tcP, x.sc.moP, x.sc.ohP, x.sc.o2P, x.sc.om2P] ∧
      1 ≤ x.k ∧ ScOut x.G x.k x.S0 ∧ x.S0.IsTopOrder x.q ∧
      DwCaps w x.S0 x.M ∧ x.L.AddrsOk x.S0 w ∧ muSum (muFU x.S0 x.sc.K) x.q ≤ x.M ∧
      (∀ y ∈ x.q, x.S0.nIsLeaf.getD y 0 = 0 → x.S0.nSize.getD y 0 ≤ x.M) ∧ 4 * x.k ≤ x.sc.K ∧ MuScr.Ok w x.sc ∧
      muSum (muFT x.S0 x.k) x.q ≤ x.R ∧ x.b + x.R < 2 ^ w ∧ qP + x.q.length < 2 ^ w⌝ *
    sbdAssn x.L x.S0 * Assn.list qP x.q * x.sc.assn * (x.hp ↦ x.b) * Assn.tank x.b x.R
  post := fun x args _ => ⨆ (qP : ℕ) (S' : SBDState) (b' : ℕ) (R' : ℕ),
    ⌜args = [x.L.descP, qP, x.q.length, 2 * x.k, x.hp, x.sc.cP, x.sc.vOutP, x.sc.bdOutP,
        x.sc.gBdOutP, x.sc.tcP, x.sc.moP, x.sc.ohP, x.sc.o2P, x.sc.om2P] ∧
      DwHyp x.G x.k S' ∧ S'.capN = x.S0.capN ∧
      DwRes x.L w x.S0 (muSum (muFU x.S0 x.sc.K) x.q) S' ∧
      x.R ≤ R' + muSum (muFT x.S0 x.k) x.q ∧ b' + R' < 2 ^ w⌝ *
    sbdAssn x.L S' * Assn.list qP x.q * x.sc.assn * (x.hp ↦ b') * Assn.tank b' R'

set_option maxHeartbeats 4000000 in
theorem muLoop_meets {w : ℕ} {p : Program} {f turnP : ℕ}
    (hp : p.procs[f]? = some (muLoop turnP))
    (hturn : Meets w p turnP ((muTnSpec w).withCost fun x _ =>
      muTn x.k x.sc.K (x.S.nSize.getD x.t 0) (x.S.nDeg.getD x.t 0))) :
    Meets w p f ((muLpSpec w).withCost fun x _ =>
      muSum (muF x.S0 x.k x.sc.K) x.q + 40 * x.q.length + 40) := by
  sep_enter ⟨G, L, k, S0, q, M, sc, hpP, b, R⟩ with
    hk hSc htop hcap hAd hMU hMs hK hsc hRT hbR hqP
  have hG0 := muGlob_start hSc
  have hV0 : S0.Valid G := hSc.1.1
  have hD := hAd.descP
  have hinit : MuLoopInv w ⟨G, L, k, S0, q, M, sc, hpP, b, R⟩ 0 S0 b R :=
    { i_le := Nat.zero_le _
      glob := hG0.mono_done fun y hy => by simp at hy
      act := fun _ _ => rfl
      leaf := fun _ _ => rfl
      deg := fun _ _ _ => rfl
      size := fun _ _ _ => rfl
      next := le_rfl
      capN := rfl
      res := by
        show DwRes L w S0 (muSum (muFU S0 sc.K) (q.take 0)) S0
        rw [List.take_zero]; exact DwRes.init hAd
      tank := by
        show R ≤ R + muSum (muFT S0 k) (q.take 0)
        wr_omega
      tank_w := hbR }
  sep_apply (sbdAssn_unfold L S0)
  sep_apply (sbd_list_23_eq L)
  sep_step
  sep_apply (sbd_list_23_eq L).symm
  sep_apply (sbdAssn_unfold L S0).symm
  sep_step; sep_step; sep_step; sep_step
  -- Registers: [descP, qP, n, kk, hpP, cP, …, om2P, leafP, i, x, lf, z]
  sep_while (fun (a : ℕ × SBDState × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, qP, q.length, 2 * k, hpP, sc.cP, sc.vOutP, sc.bdOutP, sc.gBdOutP, sc.tcP,
        sc.moP, sc.ohP, sc.o2P, sc.om2P, L.nIsLeafP, a.1, a.2.2.2.2.1, a.2.2.2.2.2.1,
        a.2.2.2.2.2.2],
      MuLoopInv w ⟨G, L, k, S0, q, M, sc, hpP, b, R⟩ a.1 a.2.1 a.2.2.1 a.2.2.2.1,
      muSum (muF S0 k sc.K) (q.drop a.1) + 40 * (q.length - a.1) + 20,
      [sbdAssn L a.2.1, Assn.list qP q, sc.assn, hpP ↦ a.2.2.1, Assn.tank a.2.2.1 a.2.2.2.1]⟩ :
      SInv))
    (fun a => q.length - a.1)
    from (0, S0, b, R, 0, 0, 0)
    with ⟨i, S, b', R', x_r, lf_r, z_r⟩
  · obtain ⟨hil, hgl, hact, hleaf, hdeg, hsize, hnext, hcN, hres, htk, htw⟩ := hinv
    dsimp only at hil hgl hact hleaf hdeg hsize hnext hcN hres htk htw
    have hi : i < q.length := by wr_omega
    have hiq : i < q.length := hi
    have hxq := getD_mem hi
    obtain ⟨hxc, hxa0, hxN⟩ := htop.lt_nodeNext hV0 hxq
    have hV : S.Valid G := hgl.va.1
    have hAd' : L.AddrsOk S w := hres.addrs
    have hxc' : q.getD i 0 < S.capN := by rw [hcN]; exact hxc
    have hxa : S.nActive.getD (q.getD i 0) 0 = 1 := (hact _ hxN).trans hxa0
    have hxl : q.getD i 0 < S.nIsLeaf.length := by rw [hV.len_nIsLeaf]; exact hxc'
    have hqg : q[i]'hi = q.getD i 0 := (List.getD_eq_getElem _ _ hi).symm
    have hlg : S.nIsLeaf[q.getD i 0]'hxl = S.nIsLeaf.getD (q.getD i 0) 0 :=
      (List.getD_eq_getElem _ _ _).symm
    have hnot := getD_not_mem_take htop.nodup hi
    have hdx := hdeg _ hxN hnot
    have hsx := hsize _ hxN hnot
    have hlx := hleaf _ hxN
    have hFd := muSum_drop_succ (muF S0 k sc.K) hi
    have hUt := muSum_take_succ (muFU S0 sc.K) hi
    have hTt := muSum_take_succ (muFT S0 k) hi
    have hUle := muSum_take_le (muFU S0 sc.K) q (i + 1)
    have hTle := muSum_take_le (muFT S0 k) q (i + 1)
    sep_step; rw [hqg] at *
    sep_apply (sbdAssn_unfold L S)
    sep_apply (sbdNodeAssn_unfold L S)
    sep_step; rw [hlg] at *; subst lf
    sep_apply (sbdNodeAssn_unfold L S).symm
    sep_apply (sbdAssn_unfold L S).symm
    sep_step
    · -- An internal node: its turn.
      have hl0 : S.nIsLeaf.getD (q.getD i 0) 0 = 0 := by assumption
      have hl00 : S0.nIsLeaf.getD (q.getD i 0) 0 = 0 := by rw [← hlx]; exact hl0
      have hFx : muF S0 k sc.K (q.getD i 0) =
          muTn k sc.K (S.nSize.getD (q.getD i 0) 0) (S.nDeg.getD (q.getD i 0) 0) := by
        unfold muF; simp only [hl00, ↓reduceIte, hdx, hsx]
      have hUx : muFU S0 sc.K (q.getD i 0) =
          (S.nDeg.getD (q.getD i 0) 0 - 3) * (3 * sc.K + 4) := by
        unfold muFU; simp only [hl00, ↓reduceIte, hdx]
      have hTx : muFT S0 k (q.getD i 0) =
          muTk k (S.nSize.getD (q.getD i 0) 0) (S.nDeg.getD (q.getD i 0) 0) := by
        unfold muFT; simp only [hl00, ↓reduceIte, hdx, hsx]
      have hszM : S.nSize.getD (q.getD i 0) 0 ≤ M := by rw [hsx]; exact hMs _ hxq hl00
      have hNS : S0.nodeNext ≤ S.nodeNext := hnext
      sep_step from (⟨G, L, k, S0.nodeNext, fun y => y ∈ q.take i, S0, M,
        muSum (muFU S0 sc.K) (q.take i), S, q.getD i 0, sc, hpP, b', R'⟩ : MuTnIn)
      have hinv2 : MuLoopInv w ⟨G, L, k, S0, q, M, sc, hpP, b, R⟩ (i + 1) S' b'_1 R'_1 :=
        { i_le := by show i + 1 ≤ q.length; wr_omega
          glob := h.mono_done fun y hy => (mem_take_succ hi).mp hy
          act := fun y hy => (h_1.act y hy).trans (hact y hy)
          leaf := fun y hy => (h_1.leaf y hy).trans (hleaf y hy)
          deg := fun y hy hyn => by
            have hyn' : y ∉ q.take i := fun hm => hyn ((mem_take_succ hi).mpr (Or.inl hm))
            have hyx : y ≠ q.getD i 0 := fun hm => hyn ((mem_take_succ hi).mpr (Or.inr hm))
            exact (h_1.deg y hy hyx).trans (hdeg y hy hyn')
          size := fun y hy hyn => by
            have hyn' : y ∉ q.take i := fun hm => hyn ((mem_take_succ hi).mpr (Or.inl hm))
            have hyx : y ≠ q.getD i 0 := fun hm => hyn ((mem_take_succ hi).mpr (Or.inr hm))
            exact (h_1.size y hy hyx).trans (hsize y hy hyn')
          next := hnext.trans h_1.next
          capN := h_3
          res := by
            show DwRes L w S0 (muSum (muFU S0 sc.K) (q.take (i + 1))) S'
            rw [hUt, hUx]; exact h_2
          tank := by
            show R ≤ R'_1 + muSum (muFT S0 k) (q.take (i + 1))
            rw [hTt, hTx]; wr_omega
          tank_w := h_5 }
      sep_run
    · -- A leaf: nothing to do.
      have hl0 : S.nIsLeaf.getD (q.getD i 0) 0 ≠ 0 := by assumption
      have hl00 : S0.nIsLeaf.getD (q.getD i 0) 0 ≠ 0 := by rw [← hlx]; exact hl0
      have hFx : muF S0 k sc.K (q.getD i 0) = 0 := by unfold muF; simp only [hl00, ↓reduceIte]
      have hUx : muFU S0 sc.K (q.getD i 0) = 0 := by unfold muFU; simp only [hl00, ↓reduceIte]
      have hTx : muFT S0 k (q.getD i 0) = 0 := by unfold muFT; simp only [hl00, ↓reduceIte]
      have hinv2 : MuLoopInv w ⟨G, L, k, S0, q, M, sc, hpP, b, R⟩ (i + 1) S b' R' :=
        { i_le := by show i + 1 ≤ q.length; wr_omega
          glob := (hgl.addLeaf hl0).mono_done fun y hy => (mem_take_succ hi).mp hy
          act := hact
          leaf := hleaf
          deg := fun y hy hyn =>
            hdeg y hy fun hm => hyn ((mem_take_succ hi).mpr (Or.inl hm))
          size := fun y hy hyn =>
            hsize y hy fun hm => hyn ((mem_take_succ hi).mpr (Or.inl hm))
          next := hnext
          capN := hcN
          res := by
            show DwRes L w S0 (muSum (muFU S0 sc.K) (q.take (i + 1))) S
            rw [hUt, hUx, add_zero]; exact hres
          tank := by
            show R ≤ R' + muSum (muFT S0 k) (q.take (i + 1))
            rw [hTt, hTx, add_zero]; exact htk
          tank_w := htw }
      sep_run
  · obtain ⟨hil, hgl, hact, hleaf, hdeg, hsize, hnext, hcN, hres, htk, htw⟩ := hinv
    dsimp only at hil hgl hact hleaf hdeg hsize hnext hcN hres htk htw
    have hin : i = q.length := by wr_omega
    subst hin
    rw [List.take_length] at hgl hres htk
    have hH : DwHyp G k S := hgl.dwHyp hk fun y hy hya _ => by
      by_cases hyN : y < S0.nodeNext
      · left
        refine (htop.mem_iff y).mpr ⟨by rw [← hcN]; exact hy, ?_⟩
        rw [← hact y hyN]; exact hya
      · right; wr_omega
    sep_run
  all_goals (rw [List.drop_zero]; push_cast; wr_omega)

end MinorDecomp

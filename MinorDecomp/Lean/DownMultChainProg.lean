module

public import MinorDecomp.Lean.DownMultPair
public import MinorDecomp.Lean.DownMultKeep
import MinorDecomp.Wram.FastArithHook

/-!
# The chain of pair splits of one round of Lemma 9.4 as a program

One round of the fix of Lemma 9.4 (`lem:algdownwlsemiconmult`) at a node `t` goes once through the
list `A` of the hyperedges of `t` below its parent, with labels `cls` that are equal exactly for
equal vertex sets. An array `last` holds, for each label `c`, one more than the hyperedge `g_c`
of the class, or `0` while `c` is not seen. For `e = A[i]` with label `c`:

* if `last[c] = 0`, it sets `last[c] := e + 1`;
* otherwise, if `t` has degree more than `3`, it splits `t` by `{g_c, e}` (`muPair`) and sets
  `last[c]` to one more than the new hyperedge.

The invariant is `MuChainInv`: the facts `MuGlob` that every split keeps, the state `ChainExact` of
the chain while no split was skipped (`DownMultChain.lean`), the room used, and what the splits
keep. Each split lowers the degree of `t` by one, so the splits of all rounds at `t` are paid by
`deg(t) - 3` credits of `muCs K` each; the chain gives back the credits of the splits it did not
do.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open SBDState

/-- The chain of one round at `t`. -/
wram_def muChain (pairP : ℕ)
    (sbdDescP, t, aP, clsP, n, lastP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P) {
  nDegP := mem[sbdDescP + 5]
  i := 0
  c := 0
  e := 0
  l := 0
  d := 0
  g := 0
  r := 0
  while i < n {
    c := mem[clsP + i]
    e := mem[aP + i]
    l := mem[lastP + c]
    if l == 0 {
      mem[lastP + c] := e + 1
    } else {
      d := mem[nDegP + t]
      if 3 < d {
        g := l - 1
        r := pairP(sbdDescP, t, g, e, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P)
        mem[lastP + c] := r + 1
      } else {
      }
    }
    i := i + 1
  }
  return 0
}

/-- The credits of one split, with the step of the chain that calls it. -/
def muCs (K : ℕ) : ℕ := 1700 * K + 7800

/-- The credits of the splits that a node of degree `d` still allows: `(d - 3) · muCs K`. -/
def muCr (K d : ℕ) : ℕ := (d - 3) * muCs K

lemma muCr_succ {K d : ℕ} (hd : 3 ≤ d) : muCr K (d + 1) = muCr K d + muCs K := by
  unfold muCr
  rw [show d + 1 - 3 = (d - 3) + 1 by wr_omega, Nat.succ_mul]

/-- The input of `muChain`: the facts `MuGlob` with their parameters, the start `S₀` with the room
`M` and the room `U` used so far, the store `S` at the start of the round, the node `t`, the list
`A` of its hyperedges below its parent with the buffer `Ab` that holds it, the labels `cls` with
the vertex sets `X` of the classes, the array `Lb` of zeros for `last`, and the scratch areas. -/
structure MuChainIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  N0 : ℕ
  Done : ℕ → Prop
  S0 : SBDState
  M : ℕ
  U : ℕ
  S : SBDState
  t : ℕ
  A : List ℕ
  Ab : List ℕ
  cls : List ℕ
  X : ℕ → Finset ℕ
  Lb : List ℕ
  sc : MuScr

/-- The state of the chain after `i` steps, with the store `S'` and the array `Lb'`. -/
structure MuChainInv (w : ℕ) (x : MuChainIn) (i : ℕ) (S' : SBDState) (Lb' : List ℕ) : Prop where
  i_le : i ≤ x.A.length
  glob : MuGlob x.G x.k x.N0 x.Done S'
  chain : S'.nDeg.getD x.t 0 ≤ 3 ∨
    ChainExact S' x.t x.A x.cls x.X (fun c => Lb'.getD c 0) i
  seen : ∀ c, Lb'.getD c 0 = 0 ↔ ¬ MuSeen x.cls i c
  res : DwRes x.L w x.S0 (x.U + (x.S.nDeg.getD x.t 0 - S'.nDeg.getD x.t 0) * (3 * x.sc.K + 4)) S'
  capN : S'.capN = x.S0.capN
  deg : S'.nDeg.getD x.t 0 ≤ x.S.nDeg.getD x.t 0
  deg3 : 3 ≤ S'.nDeg.getD x.t 0
  size : S'.nSize.getD x.t 0 ≤ x.S.nSize.getD x.t 0
  keep : MuKeep x.N0 x.t x.S S'
  len : Lb'.length = x.Lb.length

/-- **The chain of one round.** At the end, the facts `MuGlob` still hold, and `t` has degree at
most `3` or the chain went through all of `A` (`ChainExact`). Each split costs `muCs K`, and the
credits of the splits that the degree of `t` still allows come back. -/
def muChainSpec (w : ℕ) : Spec MuChainIn where
  pre := fun x args => ⨆ (aP : ℕ) (clsP : ℕ) (lastP : ℕ),
    ⌜args = [x.L.descP, x.t, aP, clsP, x.A.length, lastP, x.sc.cP, x.sc.vOutP, x.sc.bdOutP,
        x.sc.gBdOutP, x.sc.tcP, x.sc.moP, x.sc.ohP, x.sc.o2P, x.sc.om2P] ∧
      MuGlob x.G x.k x.N0 x.Done x.S ∧ ¬ x.Done x.t ∧ x.t < x.N0 ∧ x.N0 ≤ x.S.nodeNext ∧
      x.t < x.S.capN ∧ x.S.nActive.getD x.t 0 = 1 ∧ x.S.nIsLeaf.getD x.t 0 = 0 ∧
      ChainStart x.S x.t x.A x.cls x.X ∧ x.A.length ≤ x.Ab.length ∧
      (∀ j < x.A.length, x.Ab.getD j 0 = x.A.getD j 0) ∧ x.A.length ≤ x.cls.length ∧
      (∀ j < x.A.length, x.cls.getD j 0 < x.Lb.length) ∧ (∀ c, x.Lb.getD c 0 = 0) ∧
      DwCaps w x.S0 x.M ∧ DwRes x.L w x.S0 x.U x.S ∧ x.S.capN = x.S0.capN ∧
      x.U + (x.S.nDeg.getD x.t 0 - 3) * (3 * x.sc.K + 4) ≤ x.M ∧ x.S.nSize.getD x.t 0 ≤ x.M ∧
      4 * x.k ≤ x.sc.K ∧ MuScr.Ok w x.sc ∧ aP + x.Ab.length < 2 ^ w ∧
      clsP + x.cls.length < 2 ^ w ∧ lastP + x.Lb.length < 2 ^ w⌝ *
    sbdAssn x.L x.S * Assn.list aP x.Ab * Assn.list clsP x.cls * Assn.list lastP x.Lb * x.sc.assn
  post := fun x args _ => ⨆ (aP : ℕ) (clsP : ℕ) (lastP : ℕ) (S' : SBDState) (Lb' : List ℕ),
    ⌜args = [x.L.descP, x.t, aP, clsP, x.A.length, lastP, x.sc.cP, x.sc.vOutP, x.sc.bdOutP,
        x.sc.gBdOutP, x.sc.tcP, x.sc.moP, x.sc.ohP, x.sc.o2P, x.sc.om2P] ∧
      MuChainInv w x x.A.length S' Lb'⌝ *
    sbdAssn x.L S' * Assn.list aP x.Ab * Assn.list clsP x.cls * Assn.list lastP Lb' * x.sc.assn *
    $ ((muCr x.sc.K (S'.nDeg.getD x.t 0) : ℕ) : ℤ)

lemma getD_set_self' {L : List ℕ} {c v : ℕ} (hc : c < L.length) : (L.set c v).getD c 0 = v := by
  simp [List.getD_eq_getElem?_getD, hc]

lemma getD_set_ne' {L : List ℕ} {c c' v : ℕ} (h : c ≠ c') :
    (L.set c v).getD c' 0 = L.getD c' 0 := by
  simp [List.getD_eq_getElem?_getD, h]

/-- The state at the start of the chain. -/
lemma muChainInv_init {w : ℕ} {x : MuChainIn} (hG : MuGlob x.G x.k x.N0 x.Done x.S)
    (hCS : ChainStart x.S x.t x.A x.cls x.X) (hLb : ∀ c, x.Lb.getD c 0 = 0)
    (hR : DwRes x.L w x.S0 x.U x.S) (hcN : x.S.capN = x.S0.capN) (h3 : 3 ≤ x.S.nDeg.getD x.t 0) :
    MuChainInv w x 0 x.S x.Lb where
  i_le := Nat.zero_le _
  glob := hG
  chain := by
    right
    have hf : (fun c => x.Lb.getD c 0) = fun _ => 0 := funext hLb
    rw [hf]
    exact hCS.init
  seen := fun c => ⟨fun _ ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero _), fun _ => hLb c⟩
  res := by rw [Nat.sub_self, zero_mul, add_zero]; exact hR
  capN := hcN
  deg := le_rfl
  deg3 := h3
  size := le_rfl
  keep := MuKeep.refl _ _ _
  len := rfl

/-- A step with a seen label and degree at most `3`: nothing changes but the place. -/
lemma MuChainInv.skip {w : ℕ} {x : MuChainIn} {i : ℕ} {S' : SBDState} {Lb' : List ℕ}
    (h : MuChainInv w x i S' Lb') (hi : i < x.A.length) (hl : Lb'.getD (x.cls.getD i 0) 0 ≠ 0)
    (hd : S'.nDeg.getD x.t 0 ≤ 3) : MuChainInv w x (i + 1) S' Lb' :=
  { h with
    i_le := hi
    chain := Or.inl hd
    seen := fun c => by
      rw [muSeen_succ]
      by_cases hc : x.cls.getD i 0 = c
      · subst hc
        exact ⟨fun h0 => absurd h0 hl, fun hn => absurd (Or.inr rfl) hn⟩
      · rw [h.seen c]
        exact ⟨fun hn hor => hor.elim hn hc, fun hn h1 => hn (Or.inl h1)⟩ }

/-- A step with a new label: `last[c] := e + 1`. -/
lemma MuChainInv.first {w : ℕ} {x : MuChainIn} {i : ℕ} {S' : SBDState} {Lb' : List ℕ}
    (hS : ChainStart x.S x.t x.A x.cls x.X) (h : MuChainInv w x i S' Lb') (hi : i < x.A.length)
    (hc : x.cls.getD i 0 < Lb'.length) (hl : Lb'.getD (x.cls.getD i 0) 0 = 0) :
    MuChainInv w x (i + 1) S' (Lb'.set (x.cls.getD i 0) (x.A.getD i 0 + 1)) :=
  { h with
    i_le := hi
    chain := by
      rcases h.chain with hd | hE
      · exact Or.inl hd
      · right
        rw [getD_set_fun hc]
        exact hE.first hS hi ((h.seen _).mp hl)
    seen := fun c => by
      rw [muSeen_succ]
      by_cases hcc : x.cls.getD i 0 = c
      · subst hcc
        rw [getD_set_self' hc]
        exact ⟨fun h0 => absurd h0 (by wr_omega), fun hn => absurd (Or.inr rfl) hn⟩
      · rw [getD_set_ne' hcc, h.seen c]
        exact ⟨fun hn hor => hor.elim hn hcc, fun hn h1 => hn (Or.inl h1)⟩
    len := by rw [List.length_set]; exact h.len }

/-- A step with a seen label and degree more than `3`: the split of `t` by `{g_c, A[i]}`, and
`last[c]` becomes one more than the new hyperedge. -/
lemma MuChainInv.split {w : ℕ} {x : MuChainIn} {i : ℕ} {S' S'' : SBDState} {Lb' mapOut : List ℕ}
    (hS : ChainStart x.S x.t x.A x.cls x.X) (hDt : ¬ x.Done x.t) (htN : x.t < x.N0)
    (hN : x.N0 ≤ x.S.nodeNext) (h : MuChainInv w x i S' Lb') (hi : i < x.A.length)
    (hc : x.cls.getD i 0 < Lb'.length) (hl : Lb'.getD (x.cls.getD i 0) 0 ≠ 0)
    (hd : 3 < S'.nDeg.getD x.t 0)
    (hSp : IsSplitState S' S'' x.t [Lb'.getD (x.cls.getD i 0) 0 - 1, x.A.getD i 0] mapOut)
    (hVA : S''.ValidAdh x.G)
    (hR : DwRes x.L w x.S0
      (x.U + (x.S.nDeg.getD x.t 0 - S'.nDeg.getD x.t 0) * (3 * x.sc.K + 4) + 3 * x.sc.K + 4) S'')
    (hcN : S''.capN = x.S0.capN) :
    MuChainInv w x (i + 1) S''
      (Lb'.set (x.cls.getD i 0) (S''.hTorsoE.getD (2 * S'.teNext) 0 + 1)) := by
  have hE : ChainExact S' x.t x.A x.cls x.X (fun c => Lb'.getD c 0) i :=
    h.chain.resolve_left (by wr_omega)
  have hseen : MuSeen x.cls i (x.cls.getD i 0) := not_not.mp (fun hn => hl ((h.seen _).mpr hn))
  obtain ⟨hgA, heA, hge, hgX, heX⟩ := hE.pair hi hseen
  have hN' : x.N0 ≤ S'.nodeNext := hN.trans h.keep.next
  have hdeg := hSp.nDeg_pair
  have hsz := hSp.nSize_pair_le h.glob.va.1 hgA heA hge
  refine
    { i_le := hi
      glob := h.glob.split hSp hVA hgA heA (hgX.trans heX.symm) hDt htN hN'
      chain := Or.inr ?_
      seen := fun c => ?_
      res := ?_
      capN := hcN
      deg := by have := h.deg; wr_omega
      deg3 := by wr_omega
      size := hsz.trans h.size
      keep := h.keep.trans (MuKeep.split hSp hN')
      len := by rw [List.length_set]; exact h.len }
  · rw [getD_set_fun hc]
    exact hE.split hS h.glob.va hi hseen hSp
  · rw [muSeen_succ]
    by_cases hcc : x.cls.getD i 0 = c
    · subst hcc
      rw [getD_set_self' hc]
      exact ⟨fun h0 => absurd h0 (by wr_omega), fun hn => absurd (Or.inr rfl) hn⟩
    · rw [getD_set_ne' hcc, h.seen c]
      exact ⟨fun hn hor => hor.elim hn hcc, fun hn h1 => hn (Or.inl h1)⟩
  · refine hR.mono (le_of_eq ?_)
    have h1 := h.deg
    have e1 : x.S.nDeg.getD x.t 0 - S''.nDeg.getD x.t 0 =
        (x.S.nDeg.getD x.t 0 - S'.nDeg.getD x.t 0) + 1 := by wr_omega
    rw [e1, Nat.succ_mul]
    ring

/-- A hyperedge of an internal node `t` below its parent is a number below the capacity of
hyperedges. -/
lemma childArena_lt_capE {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G) {t : ℕ}
    (htc : t < S.capN) (hta : S.nActive.getD t 0 = 1) (htl : S.nIsLeaf.getD t 0 = 0) {e : ℕ}
    (he : e ∈ S.childArena t) : e < S.hg.capE := by
  let tN : S.ActiveNode := ⟨t, htc, hta⟩
  have hm := hV.torsoEdge_mem tN (hV.two_le_degree' tN htl) (childArena_sub_torso he)
  exact lt_of_lt_of_le (hV.hg_valid.mem_edges_iff.mp hm).1 hV.hg_valid.edgeNext_le

/-- The room for one more split: `U + (d₀ - d) · (3K + 4) + 3K + 4 ≤ M` when `4 ≤ d ≤ d₀`. -/
lemma mu_room_succ {U M K d0 d : ℕ} (hU : U + (d0 - 3) * (3 * K + 4) ≤ M) (h4 : 4 ≤ d)
    (hd : d ≤ d0) : U + (d0 - d) * (3 * K + 4) + 3 * K + 4 ≤ M := by
  have h1 : (d0 - d + 1) * (3 * K + 4) ≤ (d0 - 3) * (3 * K + 4) :=
    Nat.mul_le_mul_right _ (by wr_omega)
  rw [Nat.succ_mul] at h1
  wr_omega

set_option maxHeartbeats 4000000 in
theorem muChain_meets {w : ℕ} {p : Program} {f pairP : ℕ}
    (hp : p.procs[f]? = some (muChain pairP))
    (hpair : Meets w p pairP ((muPairSpec w).withCost fun x _ => 1700 * x.sc.K + 7500)) :
    Meets w p f ((muChainSpec w).withCost fun x _ =>
      50 * x.A.length + muCr x.sc.K (x.S.nDeg.getD x.t 0) + 60) := by
  sep_enter ⟨G, L, k, N0, Done, S0, M, U, S, t, A, Ab, cls, X, Lb, sc⟩ with
    hG hDt htN hN htc hta htl hCS hAb hAbg hcl hclL hLb0 hcap hR hcN hU hsz hK hsc haP hclsP
    hlastP
  have hV := hG.va.1
  have hAd := hR.addrs
  have hD := hAd.descP
  have h3 := three_le_nDeg hV htc hta htl
  have hcs : muCs sc.K = 1700 * sc.K + 7800 := rfl
  -- The hyperedges of `A` and the new ones are numbers below the capacity of hyperedges.
  have hAw : ∀ j < A.length, A.getD j 0 + 1 < 2 ^ w := by
    intro j hj
    have hm : A.getD j 0 ∈ S.childArena t := (hCS.arena _).mpr (by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
    have := childArena_lt_capE hV htc hta htl hm
    have := hAd.hgEActiveP
    wr_omega
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  sep_step
  sep_apply (sbd_list_23_eq L).symm
  sep_apply (sbdAssn_unfold L S).symm
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- Registers: [descP, t, aP, clsP, n, lastP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P,
  -- om2P, nDegP, i, c, e, l, d, g, r]
  sep_while (fun (q : ℕ × SBDState × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, t, aP, clsP, A.length, lastP, sc.cP, sc.vOutP, sc.bdOutP, sc.gBdOutP, sc.tcP,
        sc.moP, sc.ohP, sc.o2P, sc.om2P, L.nDegP, q.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1,
        q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2],
      MuChainInv w ⟨G, L, k, N0, Done, S0, M, U, S, t, A, Ab, cls, X, Lb, sc⟩ q.1 q.2.1 q.2.2.1,
      50 * (A.length - q.1) + muCr sc.K (q.2.1.nDeg.getD t 0) + 20,
      [sbdAssn L q.2.1, Assn.list aP Ab, Assn.list clsP cls, Assn.list lastP q.2.2.1,
        sc.assn]⟩ : SInv))
    (fun q => A.length - q.1)
    from (0, S, Lb, 0, 0, 0, 0, 0, 0)
    with ⟨i, S', Lb', c_r, e_r, l_r, d_r, g_r, r_r⟩
  · have hI := hinv
    have hi : i < A.length := hcond
    have hV' : S'.Valid G := hI.glob.va.1
    have hAd' : L.AddrsOk S' w := hI.res.addrs
    have hLl : Lb'.length = Lb.length := hI.len
    have hcL : cls.getD i 0 < Lb'.length := by rw [hLl]; exact hclL i hi
    have hil : i < cls.length := by wr_omega
    have hiAb : i < Ab.length := by wr_omega
    have hcg : cls[i]'hil = cls.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    have hag : Ab[i]'hiAb = A.getD i 0 := by rw [← List.getD_eq_getElem _ 0]; exact hAbg i hi
    have hlg : Lb'[cls.getD i 0]'hcL = Lb'.getD (cls.getD i 0) 0 :=
      (List.getD_eq_getElem _ _ _).symm
    have hAi := hAw i hi
    have htc' : t < S'.capN := by rw [hI.capN, ← hcN]; exact htc
    have hta' : S'.nActive.getD t 0 = 1 := by rw [hI.keep.act t htN]; exact hta
    have htl' : S'.nIsLeaf.getD t 0 = 0 := by rw [hI.keep.leaf t htN]; exact htl
    have hdl : t < S'.nDeg.length := by rw [hV'.len_nDeg]; exact htc'
    have hdg : S'.nDeg[t]'hdl = S'.nDeg.getD t 0 := (List.getD_eq_getElem _ _ _).symm
    have hd3 : 3 ≤ S'.nDeg.getD t 0 := hI.deg3
    have hdd : S'.nDeg.getD t 0 ≤ S.nDeg.getD t 0 := hI.deg
    sep_step; rw [hcg] at *
    sep_step; rw [hag] at *
    sep_step; rw [hlg] at *; try subst l
    sep_step
    · -- A new label.
      have hl0 : Lb'.getD (cls.getD i 0) 0 = 0 := by assumption
      have hinv2 := hI.first hCS hi hcL hl0
      sep_run
    · -- A label seen before.
      have hl0 : Lb'.getD (cls.getD i 0) 0 ≠ 0 := by assumption
      sep_apply (sbdAssn_unfold L S')
      sep_apply (sbdNodeAssn_unfold L S')
      sep_step
      sep_step; rw [hdg] at *; try subst d
      sep_apply (sbdNodeAssn_unfold L S').symm
      sep_apply (sbdAssn_unfold L S').symm
      sep_step
      · -- Degree more than `3`: the split.
        have hd4 : 3 < S'.nDeg.getD t 0 := by assumption
        have hch : S'.nDeg.getD t 0 ≤ 3 ∨ ChainExact S' t A cls X (fun c => Lb'.getD c 0) i :=
          hI.chain
        have hE : ChainExact S' t A cls X (fun c => Lb'.getD c 0) i := hch.resolve_left (by wr_omega)
        have hseen : MuSeen cls i (cls.getD i 0) :=
          not_not.mp (fun hn => hl0 ((hI.seen _).mpr hn))
        obtain ⟨hgA, heA, hge, -, -⟩ := hE.pair hi hseen
        let tN : S'.ActiveNode := ⟨t, htc', hta'⟩
        have ht2 := hV'.two_le_degree' tN htl'
        have hadh : hV'.toSBD.adhSize ≤ 2 * k := hI.glob.adh hV'
        have hcg1 := inc_card_le_adhSize hI.glob.va tN ht2 (childArena_sub_torso hgA)
        have hce1 := inc_card_le_adhSize hI.glob.va tN ht2 (childArena_sub_torso heA)
        have hinc_le : (S'.hg.toHGraph.inc (Lb'.getD (cls.getD i 0) 0 - 1)).card +
            (S'.hg.toHGraph.inc (A.getD i 0)).card ≤ sc.K := by wr_omega
        have hroom := mu_room_succ hU (by wr_omega) hdd
        have hsz' := hI.size.trans hsz
        have hcr := muCr_succ (K := sc.K) (show 3 ≤ S'.nDeg.getD t 0 - 1 by wr_omega)
        rw [show S'.nDeg.getD t 0 - 1 + 1 = S'.nDeg.getD t 0 by wr_omega] at hcr
        sep_step
        sep_step; try subst g
        sep_step
        sep_step from (⟨G, L, S0, M,
          U + (S.nDeg.getD t 0 - S'.nDeg.getD t 0) * (3 * sc.K + 4), S', t,
          Lb'.getD (cls.getD i 0) 0 - 1, A.getD i 0, sc⟩ : MuPairIn)
        · have hinv2 := hI.split hCS hDt htN hN hi hcL hl0 hd4 h_1 h_2 h_3 h_4
          have hE2 := hE.split hCS hI.glob.va hi hseen h_1
          have hrA : S'_1.hTorsoE.getD (2 * S'.teNext) 0 ∈ S'_1.childArena t := by
            have := (hE2.arena (S'_1.hTorsoE.getD (2 * S'.teNext) 0)).mpr
              (Or.inl ⟨cls.getD i 0, muSeen_succ.mpr (Or.inr rfl), by
                rw [Function.update_self, Nat.add_sub_cancel]⟩)
            exact this
          have hrc := childArena_lt_capE h_2.1 (t := t) (by rw [h_4, ← hcN]; exact htc)
            (by rw [hinv2.keep.act t htN]; exact hta) (by rw [hinv2.keep.leaf t htN]; exact htl)
            hrA
          have hrw := h_3.addrs.hgEActiveP
          have hdeg1 := h_1.nDeg_pair
          rw [show S'.nDeg.getD t 0 - 1 = S'_1.nDeg.getD t 0 by wr_omega] at hcr
          subst hr
          sep_run
        all_goals first
          | exact hI.glob.va
          | exact childArena_sub_torso hgA
          | exact childArena_sub_torso heA
          | exact hI.res
          | exact hI.capN
      · -- Degree `3`: no split.
        have hd4 : S'.nDeg.getD t 0 ≤ 3 := by assumption
        have hinv2 := hI.skip hi hl0 hd4
        sep_run
  · have hI := hinv
    have hin : i = A.length := by have : i ≤ A.length := hI.i_le; wr_omega
    subst hin
    sep_run
  all_goals exact muChainInv_init hG hCS hLb0 hR hcN h3

end MinorDecomp

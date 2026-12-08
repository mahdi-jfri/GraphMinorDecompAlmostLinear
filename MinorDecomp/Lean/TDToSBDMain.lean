module

public import MinorDecomp.Lean.TDToSBDBuildMath
public import MinorDecomp.Lean.TDToSBDPrepAll
import MinorDecomp.Wram.FastArithHook

/-!
# The builder of Main Lemma 4.2, from the attachment nodes on

This file has the input `MainIn` of the second part of the builder of Main Lemma 4.2. Once every
hyperedge of `H(G)` has an attachment node of `T` (`AttList`), `thTdsMain` computes the
tables and the center (`tdsPrep`), builds the star (`tdsStore`) and splits it along the
branching nodes of `T` (`tdsLoop`). The result is a stored superbranch decomposition of `H(G)`
with adhesions, and it is `(2k, k)`-unbreakable with adhesion size at most `2k` when `T` is
(`loopInv_final`, that is, `td_to_sbd_unbreakable`).
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Input of `thTdsMain`. -/
structure MainIn where
  G : Graph
  X : LeafCtx
  kp : ℕ
  L : SBDLayout
  capN : ℕ
  capTE : ℕ
  capA : ℕ
  capV : ℕ
  capE : ℕ
  capI : ℕ
  capVG : ℕ
  attL : List ℕ
  one : List ℕ
  hs : List ℕ
  wb : List ℕ
  ar : List ℕ
  cb : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  gBdOut : List ℕ
  touched : List ℕ
  mapOut : List ℕ

/-- The room for all splits, for the input `x`. -/
@[expose] abbrev MainIn.room (x : MainIn) : ℕ := buildRoom x.X.N x.X.D.k (2 * x.kp)

/-- What `thTdsMain` needs to know about its input. -/
structure MainIn.Ok (w : ℕ) (x : MainIn) : Prop where
  hN : x.X.N = x.G.n + x.G.m
  hG : x.G.IsValid
  hGs : x.G.IsSimple
  hN3 : 3 ≤ x.X.N
  hD : x.X.D.IsTreeDecomposition x.G
  hunbr : x.X.D.IsUnbreakable x.G (2 * x.kp) x.kp
  hkp : 1 ≤ x.kp
  hadh : ∀ s t : Fin x.X.D.k, x.X.D.tree.Adj s t → (x.X.D.bag s ∩ x.X.D.bag t).card ≤ 2 * x.kp
  hattL : AttList x.X x.attL
  hatt : ∀ e < x.X.N, (HGraph.ofGraphNat x.G).inc e ⊆ x.X.D.bag (x.X.att e)
  hcap : BuildCaps x.X.N x.G.n x.X.D.k (2 * x.kp) x.capN x.capTE x.capA x.capV x.capE x.capI
    x.capVG
  hw : BuildWords w x.X.N x.X.D.k (2 * x.kp) x.capN x.capTE x.capA x.capV x.capE x.capI
  hsv : (emptySBDState x.capN x.capTE x.capA x.capV x.capE x.capI x.capVG).StructValid
  hAd : x.L.AddrsOk (emptySBDState x.capN x.capTE x.capA x.capV x.capE x.capI x.capVG) w
  hone : x.one.length = x.X.N
  hhs : x.hs.length = x.G.n
  hwb : x.wb.length = 2
  har : x.ar.length = x.X.N + x.X.D.k
  hcb : x.room ≤ x.cb.length
  hvO : x.room ≤ x.vOut.length
  hbO : x.room ≤ x.bdOut.length
  hgO : x.room ≤ x.gBdOut.length
  htO : 2 * x.room ≤ x.touched.length
  hmO : x.room ≤ x.mapOut.length

end MinorDecomp

module

public import MinorDecomp.Lean.SBDContractHelpers
import MinorDecomp.Wram.FastArithHook

/-!
# Stores with a shared `gMark` array

Lemma 11.4 builds one store for the torso of each internal node. The array `gMark` of a store is
indexed by the vertex slots of the big store, so it has `capVG` words. One such array per node
would make the work space of Main Lemma 4.5 quadratic in `‖G‖`. So the stores of all nodes use
one shared array: a store is laid out as by `mkSBDLayout`, but the word `gMarkP` of its descriptor
holds the address of the shared array (`mkSBDLayoutG`). The shared array is zero between two
uses, since every valid store has a zero `gMark` (`Valid.gMark_zero`).

This file gives the layout, the store without its `gMark` (`sbdAssnNoG`), and the two steps that
turn a fresh store of `sbdInit` with no `gMark` into a fresh store with the shared array.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The layout of `mkSBDLayout` at `h`, with the `gMark` array at `g`. -/
def mkSBDLayoutG (h capN capTE capA capV capE capI g : ℕ) : SBDLayout :=
  { mkSBDLayout h capN capTE capA capV capE capI 0 with gMarkP := g }

/-- The arrays of a store, without the descriptor and without `gMark`. -/
def sbdBodyNoG (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
  sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S *
  (hgAssn L.hgL S.hg * Assn.list L.vGlobP S.vGlob * Assn.list L.eToHP S.eToH)

/-- A store without its `gMark` array. -/
def sbdAssnNoG (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.descP L.descList * sbdBodyNoG L S

lemma sbdAssn_eq_noG (L : SBDLayout) (S : SBDState) :
    sbdAssn L S = sbdAssnNoG L S * Assn.list L.gMarkP S.gMark := by
  unfold sbdAssn sbdAssnNoG sbdBodyNoG sbdArenaAssn; ac_rfl

/-- A store whose `gMark` is `c` zero words is its part without `gMark` and those words. -/
lemma sbdAssn_eq_noG_zero {L : SBDLayout} {S : SBDState} {c : ℕ}
    (hz : S.gMark = List.replicate S.capVG 0) (hc : S.capVG = c) :
    sbdAssn L S = sbdAssnNoG L S * Assn.list L.gMarkP (List.replicate c 0) := by
  rw [sbdAssn_eq_noG, hz, hc]

/-- The descriptor of a store is its first 22 words and the word `gMarkP`. -/
lemma sbd_desc_split (L : SBDLayout) :
    Assn.list L.descP L.descList =
      Assn.list L.descP (L.descList.take 22) * (L.descP + 22 ↦ L.gMarkP) := by
  have h : L.descList = L.descList.take 22 ++ [L.gMarkP] := rfl
  conv_lhs => rw [h]
  rw [Assn.list_append]
  simp [Assn.list, SBDLayout.descList]

/-- A fresh store of `sbdInit` with no `gMark`, with the word `gMarkP` of its descriptor apart. -/
lemma sbd_alloc_open (h capN capTE capA capV capE capI : ℕ) :
    sbdAssn (mkSBDLayout h capN capTE capA capV capE capI 0)
        (emptySBDState capN capTE capA capV capE capI 0) =
      (h + 22 ↦ (mkSBDLayout h capN capTE capA capV capE capI 0).gMarkP) *
      (Assn.list h ((mkSBDLayout h capN capTE capA capV capE capI 0).descList.take 22) *
        sbdBodyNoG (mkSBDLayout h capN capTE capA capV capE capI 0)
          (emptySBDState capN capTE capA capV capE capI 0)) := by
  rw [sbdAssn_eq_noG, sbdAssnNoG, sbd_desc_split]
  simp only [emptySBDState, List.replicate_zero, Assn.list, mul_one]
  change Assn.list h _ * (h + 22 ↦ _) * _ = _
  ac_rfl

/-- Once the word `gMarkP` holds `g` and the `c` zero words at `g` are added, the fresh store of
`sbd_alloc_open` is a fresh store with `capVG = c` and its `gMark` at `g`. -/
lemma sbd_alloc_close (h capN capTE capA capV capE capI g c : ℕ) :
    (h + 22 ↦ g) *
      (Assn.list h ((mkSBDLayout h capN capTE capA capV capE capI 0).descList.take 22) *
        sbdBodyNoG (mkSBDLayout h capN capTE capA capV capE capI 0)
          (emptySBDState capN capTE capA capV capE capI 0)) *
      Assn.list g (List.replicate c 0) =
    sbdAssn (mkSBDLayoutG h capN capTE capA capV capE capI g)
      (emptySBDState capN capTE capA capV capE capI c) := by
  rw [sbdAssn_eq_noG, sbdAssnNoG, sbd_desc_split]
  change _ = Assn.list h ((mkSBDLayout h capN capTE capA capV capE capI 0).descList.take 22) *
      (h + 22 ↦ g) * sbdBodyNoG (mkSBDLayout h capN capTE capA capV capE capI 0)
        (emptySBDState capN capTE capA capV capE capI 0) * Assn.list g (List.replicate c 0)
  ac_rfl

/-- Every address of a fresh store with a shared `gMark` fits in a word when its own space and
the shared array fit. -/
theorem mkSBDLayoutG_addrsOk {h capN capTE capA capV capE capI g c w : ℕ}
    (hw : h + sbdSpace capN capTE capA capV capE capI 0 < 2 ^ w) (hg : g + c < 2 ^ w) :
    (mkSBDLayoutG h capN capTE capA capV capE capI g).AddrsOk
      (emptySBDState capN capTE capA capV capE capI c) w := by
  unfold sbdSpace hgSpace at hw
  constructor <;>
    simp only [mkSBDLayoutG, mkSBDLayout, mkHGLayout, emptySBDState, emptyHGState, hgSpace] <;>
    wr_omega

/-- A store whose layout puts `gMark` at `g`, with `capVG = c` and a zero `gMark`, is its part
without `gMark` and the `c` zero words at `g`. -/
lemma sbdAssn_eq_noG_shared {L : SBDLayout} {S : SBDState} {g c : ℕ} (hg : L.gMarkP = g)
    (hz : S.gMark = List.replicate S.capVG 0) (hc : S.capVG = c) :
    sbdAssn L S = sbdAssnNoG L S * Assn.list g (List.replicate c 0) := by
  rw [sbdAssn_eq_noG_zero hz hc, hg]

theorem sbdAssnNoG_noDebt (L : SBDLayout) (S : SBDState) : (sbdAssnNoG L S).NoDebt := by
  unfold sbdAssnNoG sbdBodyNoG sbdNodeAssn sbdEdgeAssn sbdAdhAssn hgAssn
  repeat' first | exact Assn.noDebt_list _ _ | apply Assn.NoDebt.mul

/-- The stores of a list, each without its `gMark` array. -/
def sbdListAssnNoG : List (SBDLayout × SBDState) → Assn
  | [] => 1
  | (L, S) :: rest => sbdAssnNoG L S * sbdListAssnNoG rest

lemma sbdListAssnNoG_append (xs ys : List (SBDLayout × SBDState)) :
    sbdListAssnNoG (xs ++ ys) = sbdListAssnNoG xs * sbdListAssnNoG ys := by
  induction xs with
  | nil => simp [sbdListAssnNoG]
  | cons a rest ih =>
    rcases a with ⟨L, S⟩
    simp only [List.cons_append, sbdListAssnNoG, ih, mul_assoc]

/-- The store at index `i` of the list, apart from the others. -/
lemma sbdListAssnNoG_split (xs : List (SBDLayout × SBDState)) {i : ℕ} (hi : i < xs.length) :
    sbdListAssnNoG xs =
      sbdAssnNoG (xs[i]'hi).1 (xs[i]'hi).2 *
      (sbdListAssnNoG (xs.take i) * sbdListAssnNoG (xs.drop (i + 1))) := by
  conv_lhs => rw [← List.take_append_drop i xs, List.drop_eq_getElem_cons hi]
  rw [sbdListAssnNoG_append, sbdListAssnNoG]
  ac_rfl

theorem sbdListAssnNoG_noDebt (xs : List (SBDLayout × SBDState)) :
    (sbdListAssnNoG xs).NoDebt := by
  induction xs with
  | nil => simpa [sbdListAssnNoG] using Assn.noDebt_one
  | cons a rest ih =>
    rcases a with ⟨L, S⟩
    exact Assn.NoDebt.mul (sbdAssnNoG_noDebt L S) ih

end MinorDecomp

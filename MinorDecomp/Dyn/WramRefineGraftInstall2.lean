module

public import MinorDecomp.Dyn.WramRefineGraftInstall1
public import MinorDecomp.Dyn.WramPrefixList
import MinorDecomp.Wram.FastArithHook

/-!
# Refinement Component Grafting — Phase 4b (BFS Order, Reverse, Heights, Edge Placement)

Word-RAM subroutines for the second half of Phase 4 of `refGraftComponents`:

1. `refGraftBfsOrder`: top-down BFS over the newly installed prefix `T★` starting at `rootG`,
   stopping at absent children (`cap`) or blockages (`inBlk[c] ≠ 0`), writing `topOrd[0..kNew)`
   and returning `kNew`, in `O(kNew + 1)` time.
2. `refGraftReverseArr`: reverses `src[0..k)` into `dst[0..k)` (turning `topOrd` into a valid
   bottom-up order `pOrderOut[0..kNew)`), in `O(k + 1)` time.
3. `refGraftUpdateHeights`: bottom-up sweep over `orderOut[0..kNew)` setting
   `height[u] := max(hl, hr) + 1` (with absent child height `0`), in `O(kNew + 1)` time.
4. `refGraftPlaceEdges`: loops over `nEdges` extracted edges `(edgeU[e], edgeV[e])`, invoking
   `tdPlaceEdge` to install each edge into its deepest top-endpoint node in `T★`, in
   `O(nEdges * (B + 1) + 1)` time.
-/

open WordRAM
open scoped WordRAM.Sep

namespace MinorDecomp.Dyn

@[expose] public section

/-! ### 1. `refGraftBfsOrder` -/

/-- One BFS dequeue step for `refGraftBfsOrder`: expands `topOrd[head]` into children `lc, rc`
that are `< cap` and have `inBlk[c] = 0`. State is `(tail, topOrd)`. -/
def refGraftBfsOrdStepModel (cap : ℕ) (leftL rightL inBlk : List ℕ)
    (head : ℕ) (st : ℕ × List ℕ) : ℕ × List ℕ :=
  let (tail, ord) := st
  let u := ord.getD head 0
  let lc := leftL.getD u cap
  let (tail1, ord1) :=
    if lc < cap ∧ inBlk.getD lc 0 = 0 then (tail + 1, ord.set tail lc) else (tail, ord)
  let rc := rightL.getD u cap
  if rc < cap ∧ inBlk.getD rc 0 = 0 then (tail1 + 1, ord1.set tail1 rc) else (tail1, ord1)

/-- Pure model of `refGraftBfsOrder` after `k` dequeue steps. -/
def refGraftBfsOrdModel (cap : ℕ) (leftL rightL inBlk : List ℕ) :
    ℕ → ℕ × List ℕ → ℕ × List ℕ
  | 0, st => st
  | k + 1, st =>
    refGraftBfsOrdStepModel cap leftL rightL inBlk k
      (refGraftBfsOrdModel cap leftL rightL inBlk k st)

lemma refGraftBfsOrdStepModel_length (cap : ℕ) (leftL rightL inBlk : List ℕ)
    (head : ℕ) (st : ℕ × List ℕ) :
    (refGraftBfsOrdStepModel cap leftL rightL inBlk head st).2.length = st.2.length := by
  dsimp only [refGraftBfsOrdStepModel]
  split_ifs <;> simp

lemma refGraftBfsOrdModel_length (cap : ℕ) (leftL rightL inBlk : List ℕ)
    (k : ℕ) (st : ℕ × List ℕ) :
    (refGraftBfsOrdModel cap leftL rightL inBlk k st).2.length = st.2.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (refGraftBfsOrdStepModel_length ..).trans ih

/-- Top-down BFS from `rootG` through non-blockage children (`c < cap ∧ inBlk[c] = 0`), writing
the BFS order into `pTopOrd[0..kNew)` and returning `kNew` in `O(kNew + 1)` time. -/
wram_def refGraftBfsOrder (rootG, cap, pLeft, pRight, pInBlk, pTopOrd) {
  mem[pTopOrd + 0] := rootG
  head := 0
  tail := 1
  while head < tail {
    u := mem[pTopOrd + head]
    head := head + 1
    lc := mem[pLeft + u]
    if lc < cap {
      fl := mem[pInBlk + lc]
      if fl == 0 {
        mem[pTopOrd + tail] := lc
        tail := tail + 1
      } else {
        tail := tail
      }
    } else {
      tail := tail
    }
    rc := mem[pRight + u]
    if rc < cap {
      fr := mem[pInBlk + rc]
      if fr == 0 {
        mem[pTopOrd + tail] := rc
        tail := tail + 1
      } else {
        tail := tail
      }
    } else {
      tail := tail
    }
  }
  return tail
}

structure RefGraftBfsOrderIn where
  kNew : ℕ
  rootG : ℕ
  cap : ℕ
  leftL : List ℕ
  rightL : List ℕ
  inBlk : List ℕ
  topOrd0 : List ℕ

/-- Validity predicate for `refGraftBfsOrder`: the pure BFS visits `kNew` nodes, keeps every
popped node `< cap` and every intermediate `tail ≤ kNew`, and terminates with `tail = kNew`. -/
irreducible_def RefGraftBfsOrderValid (d : RefGraftBfsOrderIn) : Prop :=
  let st0 := (1, d.topOrd0.set 0 d.rootG)
  0 < d.kNew ∧ d.rootG < d.cap ∧
  d.leftL.length = d.cap ∧ d.rightL.length = d.cap ∧ d.inBlk.length = d.cap ∧
  d.kNew ≤ d.topOrd0.length ∧
  (∀ k < d.kNew,
    let st := refGraftBfsOrdModel d.cap d.leftL d.rightL d.inBlk k st0
    let u := st.2.getD k 0
    let lc := d.leftL.getD u d.cap
    let rc := d.rightL.getD u d.cap
    k < st.1 ∧ st.1 ≤ d.kNew ∧ u < d.cap ∧
    (lc < d.cap ∧ d.inBlk.getD lc 0 = 0 → st.1 < d.kNew) ∧
    (rc < d.cap ∧ d.inBlk.getD rc 0 = 0 →
      (if lc < d.cap ∧ d.inBlk.getD lc 0 = 0 then st.1 + 1 else st.1) < d.kNew)) ∧
  (refGraftBfsOrdModel d.cap d.leftL d.rightL d.inBlk d.kNew st0).1 = d.kNew

def refGraftBfsOrderSpec (ws : ℕ) : Spec RefGraftBfsOrderIn where
  pre := fun d args =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pInBlk : ℕ) (pTopOrd : ℕ),
      ⌜args = [d.rootG, d.cap, pLeft, pRight, pInBlk, pTopOrd] ∧
        RefGraftBfsOrderValid d ∧
        d.cap + d.topOrd0.length + 32 < 2 ^ ws⌝ *
      Assn.list pLeft d.leftL * Assn.list pRight d.rightL *
      Assn.list pInBlk d.inBlk * Assn.list pTopOrd d.topOrd0
  post := fun d args o =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pInBlk : ℕ) (pTopOrd : ℕ),
      ⌜args = [d.rootG, d.cap, pLeft, pRight, pInBlk, pTopOrd] ∧ o = d.kNew⌝ *
      Assn.list pLeft d.leftL * Assn.list pRight d.rightL *
      Assn.list pInBlk d.inBlk *
      Assn.list pTopOrd
        (refGraftBfsOrdModel d.cap d.leftL d.rightL d.inBlk d.kNew
          (1, d.topOrd0.set 0 d.rootG)).2

private irreducible_def RefGraftBfsOrderInv (d : RefGraftBfsOrderIn)
    (head tail : ℕ) (ordCur : List ℕ) : Prop :=
  head ≤ d.kNew ∧
  (tail, ordCur) =
    refGraftBfsOrdModel d.cap d.leftL d.rightL d.inBlk head (1, d.topOrd0.set 0 d.rootG)

set_option maxHeartbeats 600000 in
theorem refGraftBfsOrder_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftBfsOrder) :
    Meets ws prog f ((refGraftBfsOrderSpec ws).withCost fun d _ => 110 * d.kNew + 40) := by
  sep_enter d with hval hws
  sep_words
  rw [RefGraftBfsOrderValid_def] at hval
  rcases hval with ⟨hkPos, hrootLt, hleftL, hrightL, hinBlkL, htopLen, hsteps, hfin⟩
  have hpL_end : 0 < d.leftL.length → pLeft + d.leftL.length ≤ 2 ^ ws :=
    fun h => hwords (List.ne_nil_of_length_pos h)
  have hpR_end : 0 < d.rightL.length → pRight + d.rightL.length ≤ 2 ^ ws :=
    fun h => hwords_2 (List.ne_nil_of_length_pos h)
  have hpB_end : 0 < d.inBlk.length → pInBlk + d.inBlk.length ≤ 2 ^ ws :=
    fun h => hwords_3 (List.ne_nil_of_length_pos h)
  have hpO_end : 0 < d.topOrd0.length → pTopOrd + d.topOrd0.length ≤ 2 ^ ws :=
    fun h => hwords_4 (List.ne_nil_of_length_pos h)
  have hcap_pos : 0 < d.cap := Nat.lt_of_le_of_lt (Nat.zero_le _) hrootLt
  have htop_pos : 0 < d.topOrd0.length := Nat.lt_of_lt_of_le hkPos htopLen
  have hpO_0 : pTopOrd + 0 < 2 ^ ws := by
    have := hpO_end htop_pos; wr_omega
  sep_step -- mem[pTopOrd + 0] := rootG
  sep_step -- head := 0
  sep_step -- tail := 1
  sep_while (fun st : ℕ × ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[d.rootG, d.cap, pLeft, pRight, pInBlk, pTopOrd,
        st.1, st.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
        st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2],
      RefGraftBfsOrderInv d st.1 st.2.1 st.2.2.1,
      110 * (d.kNew - st.1) + 14,
      [Assn.list pLeft d.leftL, Assn.list pRight d.rightL,
       Assn.list pInBlk d.inBlk, Assn.list pTopOrd st.2.2.1]⟩ : SInv))
    (fun st => d.kNew - st.1)
    from (0, 1, d.topOrd0.set 0 d.rootG, 0, 0, 0, 0, 0)
    with ⟨head, tail, ordCur, u0, lc0, fl0, rc0, fr0⟩
  · rw [RefGraftBfsOrderInv_def] at hinv
    rcases hinv with ⟨hhead_le, hst_eq⟩
    have hhead_lt : head < d.kNew := by
      by_contra hge
      have heq : head = d.kNew := by wr_omega
      subst head
      have ht_eq : tail = d.kNew := by
        have h1 : tail = (refGraftBfsOrdModel d.cap d.leftL d.rightL d.inBlk d.kNew
            (1, d.topOrd0.set 0 d.rootG)).1 := congrArg Prod.fst hst_eq
        exact h1.trans hfin
      wr_omega
    obtain ⟨_, htail_le, hu_cap, hlc_cap, hrc_cap⟩ := hsteps head hhead_lt
    have ht_ord_eq : tail = (refGraftBfsOrdModel d.cap d.leftL d.rightL d.inBlk head
        (1, d.topOrd0.set 0 d.rootG)).1 ∧
      ordCur = (refGraftBfsOrdModel d.cap d.leftL d.rightL d.inBlk head
        (1, d.topOrd0.set 0 d.rootG)).2 :=
      ⟨congrArg Prod.fst hst_eq, congrArg Prod.snd hst_eq⟩
    rw [← ht_ord_eq.1] at htail_le hlc_cap hrc_cap
    rw [← ht_ord_eq.2] at hu_cap hlc_cap hrc_cap
    have hord_len : ordCur.length = d.topOrd0.length := by
      rw [ht_ord_eq.2, refGraftBfsOrdModel_length, List.length_set]
    wr_set uVal := ordCur[head]'(by wr_omega)
    have hu_get : ordCur.getD head 0 = uVal := List.getD_eq_getElem _ _ (by wr_omega)
    rw [hu_get] at hu_cap hlc_cap hrc_cap
    wr_set lcVal := d.leftL[uVal]'(by wr_omega)
    have hlc_get : d.leftL.getD uVal d.cap = lcVal := List.getD_eq_getElem _ _ (by wr_omega)
    wr_set rcVal := d.rightL[uVal]'(by wr_omega)
    have hrc_get : d.rightL.getD uVal d.cap = rcVal := List.getD_eq_getElem _ _ (by wr_omega)
    rw [hlc_get] at hlc_cap hrc_cap
    rw [hrc_get] at hrc_cap
    have hpO_h : pTopOrd + head < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by wr_omega) pTopOrd) (hpO_end htop_pos)
    have hpL_u : pLeft + uVal < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hleftL.symm ▸ hu_cap) pLeft) (hpL_end (hleftL.symm ▸ hcap_pos))
    have hpR_u : pRight + uVal < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hrightL.symm ▸ hu_cap) pRight) (hpR_end (hrightL.symm ▸ hcap_pos))
    sep_step -- u := mem[pTopOrd + head]
    sep_step -- head := head + 1
    sep_step -- lc := mem[pLeft + u]
    have hlc1 : lc = lcVal := hlc; subst hlc1
    -- Step through left child and right child directly without rewriting `ordCur`
    sep_step -- seq_assoc before if lc < cap
    sep_step -- if lc < cap
    · have hlc_lt : lcVal < d.cap := by wr_omega
      wr_set flVal := d.inBlk[lcVal]'(by wr_omega)
      have hfl_get : d.inBlk.getD lcVal 0 = flVal := List.getD_eq_getElem _ _ (by wr_omega)
      have hpB_lc : pInBlk + lcVal < 2 ^ ws :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hinBlkL.symm ▸ hlc_lt) pInBlk) (hpB_end (hinBlkL.symm ▸ hcap_pos))
      sep_step -- fl := mem[pInBlk + lc]
      have hfl1 : fl = flVal := hfl; subst hfl1
      sep_step -- if fl == 0
      · have hfl0 : flVal = 0 := by wr_omega
        have hc1 : lcVal < d.cap ∧ d.inBlk.getD lcVal 0 = 0 := ⟨hlc_lt, hfl_get.trans hfl0⟩
        have htail_lt : tail < d.kNew := hlc_cap hc1
        have hpO_t : pTopOrd + tail < 2 ^ ws :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by wr_omega) pTopOrd) (hpO_end htop_pos)
        sep_step -- mem[pTopOrd + tail] := lc
        sep_step -- tail := tail + 1
        sep_step -- seq_assoc before rc
        sep_step -- rc := mem[pRight + u]
        have hrc1 : rc = rcVal := hrc; subst hrc1
        sep_step -- if rc < cap
        · have hrc_lt : rcVal < d.cap := by wr_omega
          wr_set frVal := d.inBlk[rcVal]'(by wr_omega)
          have hfr_get : d.inBlk.getD rcVal 0 = frVal := List.getD_eq_getElem _ _ (by wr_omega)
          have hpB_rc : pInBlk + rcVal < 2 ^ ws :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hinBlkL.symm ▸ hrc_lt) pInBlk) (hpB_end (hinBlkL.symm ▸ hcap_pos))
          sep_step -- fr := mem[pInBlk + rc]
          have hfr1 : fr = frVal := hfr; subst hfr1
          sep_step -- if fr == 0
          · have hfr0 : frVal = 0 := by wr_omega
            have hc2 : rcVal < d.cap ∧ d.inBlk.getD rcVal 0 = 0 := ⟨hrc_lt, hfr_get.trans hfr0⟩
            have htail1_lt : tail + 1 < d.kNew := by
              have h := hrc_cap hc2; simp only [hc1, and_self, ↓reduceIte] at h; exact h
            have hpO_t1 : pTopOrd + (tail + 1) < 2 ^ ws :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by wr_omega) pTopOrd) (hpO_end htop_pos)
            sep_step -- mem[pTopOrd + (tail + 1)] := rc
            have hinv' : RefGraftBfsOrderInv d (head + 1) (tail + 1 + 1) ((ordCur.set tail lcVal).set (tail + 1) rcVal) := by
              rw [RefGraftBfsOrderInv_def]
              refine ⟨by wr_omega, ?_⟩
              dsimp only [refGraftBfsOrdModel, refGraftBfsOrdStepModel]
              rw [← hst_eq, hu_get, hlc_get, hrc_get]
              simp only [hc1, hc2, and_self, ↓reduceIte]
            sep_step -- tail := tail + 1 + 1
          · have hnc2 : ¬ (rcVal < d.cap ∧ d.inBlk.getD rcVal 0 = 0) := by
              rw [hfr_get]; wr_omega
            have hinv' : RefGraftBfsOrderInv d (head + 1) (tail + 1) (ordCur.set tail lcVal) := by
              rw [RefGraftBfsOrderInv_def]
              refine ⟨by wr_omega, ?_⟩
              dsimp only [refGraftBfsOrdModel, refGraftBfsOrdStepModel]
              rw [← hst_eq, hu_get, hlc_get, hrc_get]
              simp only [hc1, hnc2, and_self, ↓reduceIte]
            sep_step -- tail := tail + 1
        · have hnc2 : ¬ (rcVal < d.cap ∧ d.inBlk.getD rcVal 0 = 0) := by wr_omega
          have hinv' : RefGraftBfsOrderInv d (head + 1) (tail + 1) (ordCur.set tail lcVal) := by
            rw [RefGraftBfsOrderInv_def]
            refine ⟨by wr_omega, ?_⟩
            dsimp only [refGraftBfsOrdModel, refGraftBfsOrdStepModel]
            rw [← hst_eq, hu_get, hlc_get, hrc_get]
            simp only [hc1, hnc2, and_self, ↓reduceIte]
          sep_step -- tail := tail + 1
      · have hnc1 : ¬ (lcVal < d.cap ∧ d.inBlk.getD lcVal 0 = 0) := by
          rw [hfl_get]; wr_omega
        sep_step -- tail := tail
        sep_step -- rc := mem[pRight + u]
        have hrc1 : rc = rcVal := hrc; subst hrc1
        sep_step -- if rc < cap
        · have hrc_lt : rcVal < d.cap := by wr_omega
          wr_set frVal := d.inBlk[rcVal]'(by wr_omega)
          have hfr_get : d.inBlk.getD rcVal 0 = frVal := List.getD_eq_getElem _ _ (by wr_omega)
          have hpB_rc : pInBlk + rcVal < 2 ^ ws :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hinBlkL.symm ▸ hrc_lt) pInBlk) (hpB_end (hinBlkL.symm ▸ hcap_pos))
          sep_step -- fr := mem[pInBlk + rc]
          have hfr1 : fr = frVal := hfr; subst hfr1
          sep_step -- if fr == 0
          · have hfr0 : frVal = 0 := by wr_omega
            have hc2 : rcVal < d.cap ∧ d.inBlk.getD rcVal 0 = 0 := ⟨hrc_lt, hfr_get.trans hfr0⟩
            have htail_lt : tail < d.kNew := by
              have h := hrc_cap hc2; simp only [hnc1, ↓reduceIte] at h; exact h
            have hpO_t1 : pTopOrd + tail < 2 ^ ws :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by wr_omega) pTopOrd) (hpO_end htop_pos)
            sep_step -- mem[pTopOrd + tail] := rc
            have hinv' : RefGraftBfsOrderInv d (head + 1) (tail + 1) (ordCur.set tail rcVal) := by
              rw [RefGraftBfsOrderInv_def]
              refine ⟨by wr_omega, ?_⟩
              dsimp only [refGraftBfsOrdModel, refGraftBfsOrdStepModel]
              rw [← hst_eq, hu_get, hlc_get, hrc_get]
              simp only [hnc1, hc2, and_self, ↓reduceIte]
            sep_step -- tail := tail + 1
          · have hnc2 : ¬ (rcVal < d.cap ∧ d.inBlk.getD rcVal 0 = 0) := by
              rw [hfr_get]; wr_omega
            have hinv' : RefGraftBfsOrderInv d (head + 1) tail ordCur := by
              rw [RefGraftBfsOrderInv_def]
              refine ⟨by wr_omega, ?_⟩
              dsimp only [refGraftBfsOrdModel, refGraftBfsOrdStepModel]
              rw [← hst_eq, hu_get, hlc_get, hrc_get]
              simp only [hnc1, hnc2, ↓reduceIte]
            sep_step -- tail := tail
        · have hnc2 : ¬ (rcVal < d.cap ∧ d.inBlk.getD rcVal 0 = 0) := by wr_omega
          have hinv' : RefGraftBfsOrderInv d (head + 1) tail ordCur := by
            rw [RefGraftBfsOrderInv_def]
            refine ⟨by wr_omega, ?_⟩
            dsimp only [refGraftBfsOrdModel, refGraftBfsOrdStepModel]
            rw [← hst_eq, hu_get, hlc_get, hrc_get]
            simp only [hnc1, hnc2, ↓reduceIte]
          sep_step -- tail := tail
    · have hnc1 : ¬ (lcVal < d.cap ∧ d.inBlk.getD lcVal 0 = 0) := by wr_omega
      sep_step -- tail := tail
      sep_step -- rc := mem[pRight + u]
      have hrc1 : rc = rcVal := hrc; subst hrc1
      sep_step -- if rc < cap
      · have hrc_lt : rcVal < d.cap := by wr_omega
        wr_set frVal := d.inBlk[rcVal]'(by wr_omega)
        have hfr_get : d.inBlk.getD rcVal 0 = frVal := List.getD_eq_getElem _ _ (by wr_omega)
        have hpB_rc : pInBlk + rcVal < 2 ^ ws :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hinBlkL.symm ▸ hrc_lt) pInBlk) (hpB_end (hinBlkL.symm ▸ hcap_pos))
        sep_step -- fr := mem[pInBlk + rc]
        have hfr1 : fr = frVal := hfr; subst hfr1
        sep_step -- if fr == 0
        · have hfr0 : frVal = 0 := by wr_omega
          have hc2 : rcVal < d.cap ∧ d.inBlk.getD rcVal 0 = 0 := ⟨hrc_lt, hfr_get.trans hfr0⟩
          have htail_lt : tail < d.kNew := by
            have h := hrc_cap hc2; simp only [hnc1, ↓reduceIte] at h; exact h
          have hpO_t1 : pTopOrd + tail < 2 ^ ws :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by wr_omega) pTopOrd) (hpO_end htop_pos)
          sep_step -- mem[pTopOrd + tail] := rc
          have hinv' : RefGraftBfsOrderInv d (head + 1) (tail + 1) (ordCur.set tail rcVal) := by
            rw [RefGraftBfsOrderInv_def]
            refine ⟨by wr_omega, ?_⟩
            dsimp only [refGraftBfsOrdModel, refGraftBfsOrdStepModel]
            rw [← hst_eq, hu_get, hlc_get, hrc_get]
            simp only [hnc1, hc2, and_self, ↓reduceIte]
          sep_step -- tail := tail + 1
        · have hnc2 : ¬ (rcVal < d.cap ∧ d.inBlk.getD rcVal 0 = 0) := by
            rw [hfr_get]; wr_omega
          have hinv' : RefGraftBfsOrderInv d (head + 1) tail ordCur := by
            rw [RefGraftBfsOrderInv_def]
            refine ⟨by wr_omega, ?_⟩
            dsimp only [refGraftBfsOrdModel, refGraftBfsOrdStepModel]
            rw [← hst_eq, hu_get, hlc_get, hrc_get]
            simp only [hnc1, hnc2, ↓reduceIte]
          sep_step -- tail := tail
      · have hnc2 : ¬ (rcVal < d.cap ∧ d.inBlk.getD rcVal 0 = 0) := by wr_omega
        have hinv' : RefGraftBfsOrderInv d (head + 1) tail ordCur := by
          rw [RefGraftBfsOrderInv_def]
          refine ⟨by wr_omega, ?_⟩
          dsimp only [refGraftBfsOrdModel, refGraftBfsOrdStepModel]
          rw [← hst_eq, hu_get, hlc_get, hrc_get]
          simp only [hnc1, hnc2, ↓reduceIte]
        sep_step -- tail := tail
  · rw [RefGraftBfsOrderInv_def] at hinv
    rcases hinv with ⟨hhead_le, hst_eq⟩
    have hhead_eq : head = d.kNew := by
      by_contra hne
      have hlt : head < d.kNew := by wr_omega
      obtain ⟨hl, _, _, _, _⟩ := hsteps head hlt
      have ht_eq : tail = (refGraftBfsOrdModel d.cap d.leftL d.rightL d.inBlk head
          (1, d.topOrd0.set 0 d.rootG)).1 := congrArg Prod.fst hst_eq
      wr_omega
    subst head
    have ht_eq : tail = d.kNew := (congrArg Prod.fst hst_eq).trans hfin
    have ho_eq : ordCur = (refGraftBfsOrdModel d.cap d.leftL d.rightL d.inBlk d.kNew
        (1, d.topOrd0.set 0 d.rootG)).2 := congrArg Prod.snd hst_eq
    subst ht_eq; subst ho_eq
    sep_step -- return tail
  · rw [RefGraftBfsOrderInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-! ### 2. `refGraftReverseArr` -/

/-- Pure model of `refGraftReverseArr` after `i` steps (`i ≤ k`). -/
def refGraftReverseModel (k : ℕ) (src : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, dst => dst
  | i + 1, dst => (refGraftReverseModel k src i dst).set i (src.getD (k - 1 - i) 0)

lemma refGraftReverseModel_length (k : ℕ) (src dst0 : List ℕ) (i : ℕ) :
    (refGraftReverseModel k src i dst0).length = dst0.length := by
  induction i with
  | zero => rfl
  | succ i ih => dsimp only [refGraftReverseModel]; rw [List.length_set, ih]

lemma refGraftReverseModel_eq {k : ℕ} {src dst0 : List ℕ}
    (hsrc : k ≤ src.length) (hdst : k ≤ dst0.length) :
    refGraftReverseModel k src k dst0 = (src.take k).reverse ++ dst0.drop k := by
  have hgen : ∀ i ≤ k,
      refGraftReverseModel k src i dst0 =
        ((src.drop (k - i)).take i).reverse ++ dst0.drop i := by
    intro i
    induction i with
    | zero => intro _; simp [refGraftReverseModel]
    | succ i ih =>
      intro hi
      have hprev := ih (by wr_omega)
      dsimp only [refGraftReverseModel]; rw [hprev]
      apply List.ext_getElem
      · simp only [List.length_set, List.length_append, List.length_reverse,
          List.length_take, List.length_drop]; wr_omega
      · intro j hj1 hj2
        rw [List.getElem_set]
        have hlen1 : ((src.drop (k - i)).take i).reverse.length = i := by
          rw [List.length_reverse, List.length_take, List.length_drop]; wr_omega
        have hlen2 : ((src.drop (k - (i + 1))).take (i + 1)).reverse.length = i + 1 := by
          rw [List.length_reverse, List.length_take, List.length_drop]; wr_omega
        by_cases hji : j = i
        · subst j; simp only [↓reduceIte]
          rw [List.getElem_append_left (by wr_omega), List.getElem_reverse,
            List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by wr_omega)]
          congr 1; simp only [List.length_take, List.length_drop]; wr_omega
        · simp only [Ne.symm hji, ↓reduceIte]
          by_cases hlt : j < i
          · rw [List.getElem_append_left (by wr_omega), List.getElem_append_left (by wr_omega),
              List.getElem_reverse, List.getElem_reverse,
              List.getElem_take, List.getElem_take, List.getElem_drop, List.getElem_drop]
            congr 1; simp only [List.length_take, List.length_drop]; wr_omega
          · rw [List.getElem_append_right (by wr_omega), List.getElem_append_right (by wr_omega),
              List.getElem_drop, List.getElem_drop]
            congr 1; wr_omega
  have h := hgen k le_rfl
  simpa only [Nat.sub_self, List.drop_zero] using h

/-- Copies `src[0..k)` in reverse order into `dst[0..k)` in `O(k + 1)` time. -/
wram_def refGraftReverseArr (k, pSrc, pDst) {
  i := 0
  while i < k {
    v := mem[pSrc + (k - 1 - i)]
    mem[pDst + i] := v
    i := i + 1
  }
  return 0
}

def refGraftReverseArrSpec (ws : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (k, src, dst0) args =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [k, pSrc, pDst] ∧
        k ≤ src.length ∧ k ≤ dst0.length ∧
        src.length + dst0.length + 32 < 2 ^ ws⌝ *
      Assn.list pSrc src * Assn.list pDst dst0
  post := fun (k, src, dst0) args o =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [k, pSrc, pDst] ∧ o = 0⌝ *
      Assn.list pSrc src * Assn.list pDst ((src.take k).reverse ++ dst0.drop k)

private irreducible_def RefGraftReverseInv (k : ℕ) (src dst0 : List ℕ)
    (i : ℕ) (dstCur : List ℕ) : Prop :=
  i ≤ k ∧ dstCur = refGraftReverseModel k src i dst0

set_option maxHeartbeats 400000 in
theorem refGraftReverseArr_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftReverseArr) :
    Meets ws prog f ((refGraftReverseArrSpec ws).withCost fun (k, _, _) _ => 50 * k + 30) := by
  sep_enter ⟨k, src, dst0⟩ with hsrcL hdstL hws
  sep_words
  have hpS_end : 0 < src.length → pSrc + src.length ≤ 2 ^ ws :=
    fun h => hwords (List.ne_nil_of_length_pos h)
  have hpD_end : 0 < dst0.length → pDst + dst0.length ≤ 2 ^ ws :=
    fun h => hwords_2 (List.ne_nil_of_length_pos h)
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ × ℕ =>
    (⟨[k, pSrc, pDst, st.1, st.2.2],
      RefGraftReverseInv k src dst0 st.1 st.2.1,
      50 * (k - st.1) + 12,
      [Assn.list pSrc src, Assn.list pDst st.2.1]⟩ : SInv))
    (fun st => k - st.1)
    from (0, dst0, 0)
    with ⟨i, dstCur, v0⟩
  · rw [RefGraftReverseInv_def] at hinv
    rcases hinv with ⟨hi_le, hdst_eq⟩
    have hi_lt : i < k := by wr_omega
    have hdst_len : dstCur.length = dst0.length := by
      rw [hdst_eq, refGraftReverseModel_length]
    have hidx_lt : k - 1 - i < src.length := by wr_omega
    have hpS_idx : pSrc + (k - 1 - i) < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidx_lt pSrc) (hpS_end (by wr_omega))
    have hpD_i : pDst + i < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by wr_omega) pDst) (hpD_end (by wr_omega))
    sep_step -- v := mem[pSrc + (k - 1 - i)]
    sep_step -- mem[pDst + i] := v
    have hinv' : RefGraftReverseInv k src dst0 (i + 1) (dstCur.set i v) := by
      rw [RefGraftReverseInv_def]; dsimp only [refGraftReverseModel]
      rw [← hdst_eq, hv, ← List.getD_eq_getElem src 0 hidx_lt]
      exact ⟨by wr_omega, rfl⟩
    sep_step -- i := i + 1
  · rw [RefGraftReverseInv_def] at hinv
    rcases hinv with ⟨hi_le, hdst_eq⟩
    have hi_eq : i = k := by wr_omega
    subst i; rw [refGraftReverseModel_eq hsrcL hdstL] at hdst_eq; subst hdst_eq
    sep_step -- return 0
  · rw [RefGraftReverseInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-! ### 3. `refGraftUpdateHeights` -/

/-- Pure model of `refGraftUpdateHeights` after `i` steps (`i ≤ kNew`). -/
def refGraftUpdateHeightsModel (cap : ℕ) (ordL leftL rightL : List ℕ) :
    ℕ → List ℕ → List ℕ
  | 0, hL => hL
  | i + 1, hL =>
    let hPrev := refGraftUpdateHeightsModel cap ordL leftL rightL i hL
    let u := ordL.getD i 0
    let lc := leftL.getD u cap
    let hl := if lc < cap then hPrev.getD lc 0 else 0
    let rc := rightL.getD u cap
    let hr := if rc < cap then hPrev.getD rc 0 else 0
    hPrev.set u (max hl hr + 1)

lemma refGraftUpdateHeightsModel_length (cap : ℕ) (ordL leftL rightL h0 : List ℕ) (i : ℕ) :
    (refGraftUpdateHeightsModel cap ordL leftL rightL i h0).length = h0.length := by
  induction i with
  | zero => rfl
  | succ i ih => dsimp only [refGraftUpdateHeightsModel]; rw [List.length_set, ih]

/-- Bottom-up height update over `orderOut[0..kNew)`: sets
`height[u] := max(hl, hr) + 1` (with absent child height `0`) in `O(kNew + 1)` time. -/
wram_def refGraftUpdateHeights (kNew, cap, pOrderOut, pLeft, pRight, pHeight) {
  i := 0
  while i < kNew {
    u := mem[pOrderOut + i]
    lc := mem[pLeft + u]
    hl := 0
    if lc < cap {
      hl := mem[pHeight + lc]
    } else {
      hl := 0
    }
    rc := mem[pRight + u]
    hr := 0
    if rc < cap {
      hr := mem[pHeight + rc]
    } else {
      hr := 0
    }
    mh := hl
    if mh < hr {
      mh := hr
    } else {
      mh := mh
    }
    mem[pHeight + u] := mh + 1
    i := i + 1
  }
  return 0
}

structure RefGraftUpdateHeightsIn where
  kNew : ℕ
  cap : ℕ
  ordL : List ℕ
  leftL : List ℕ
  rightL : List ℕ
  h0 : List ℕ

def refGraftUpdateHeightsSpec (ws : ℕ) : Spec RefGraftUpdateHeightsIn where
  pre := fun d args =>
    ⨆ (pOrderOut : ℕ) (pLeft : ℕ) (pRight : ℕ) (pHeight : ℕ),
      ⌜args = [d.kNew, d.cap, pOrderOut, pLeft, pRight, pHeight] ∧
        d.kNew ≤ d.ordL.length ∧ d.leftL.length = d.cap ∧
        d.rightL.length = d.cap ∧ d.h0.length = d.cap ∧
        (∀ i < d.kNew, d.ordL.getD i 0 < d.cap) ∧
        (∀ i < d.kNew,
          (refGraftUpdateHeightsModel d.cap d.ordL d.leftL d.rightL (i + 1) d.h0).getD
            (d.ordL.getD i 0) 0 < 2 ^ ws) ∧
        d.cap + d.ordL.length + 32 < 2 ^ ws⌝ *
      Assn.list pOrderOut d.ordL * Assn.list pLeft d.leftL *
      Assn.list pRight d.rightL * Assn.list pHeight d.h0
  post := fun d args o =>
    ⨆ (pOrderOut : ℕ) (pLeft : ℕ) (pRight : ℕ) (pHeight : ℕ),
      ⌜args = [d.kNew, d.cap, pOrderOut, pLeft, pRight, pHeight] ∧ o = 0⌝ *
      Assn.list pOrderOut d.ordL * Assn.list pLeft d.leftL *
      Assn.list pRight d.rightL *
      Assn.list pHeight (refGraftUpdateHeightsModel d.cap d.ordL d.leftL d.rightL d.kNew d.h0)

private irreducible_def RefGraftUpdateHeightsInv (ws : ℕ) (d : RefGraftUpdateHeightsIn)
    (i : ℕ) (hCur : List ℕ) : Prop :=
  i ≤ d.kNew ∧ hCur = refGraftUpdateHeightsModel d.cap d.ordL d.leftL d.rightL i d.h0 ∧
  ∀ x ∈ hCur, x < 2 ^ ws

set_option maxHeartbeats 600000 in
theorem refGraftUpdateHeights_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftUpdateHeights) :
    Meets ws prog f ((refGraftUpdateHeightsSpec ws).withCost fun d _ => 115 * d.kNew + 30) := by
  sep_enter d with hordL hleftL hrightL hhL hordLt hmaxWs hws
  sep_words
  have hpO_end : 0 < d.ordL.length → pOrderOut + d.ordL.length ≤ 2 ^ ws :=
    fun h => hwords (List.ne_nil_of_length_pos h)
  have hpL_end : 0 < d.leftL.length → pLeft + d.leftL.length ≤ 2 ^ ws :=
    fun h => hwords_2 (List.ne_nil_of_length_pos h)
  have hpR_end : 0 < d.rightL.length → pRight + d.rightL.length ≤ 2 ^ ws :=
    fun h => hwords_3 (List.ne_nil_of_length_pos h)
  have hpH_end : 0 < d.h0.length → pHeight + d.h0.length ≤ 2 ^ ws :=
    fun h => hwords_4 (List.ne_nil_of_length_pos h)
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[d.kNew, d.cap, pOrderOut, pLeft, pRight, pHeight,
        st.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
        st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2],
      RefGraftUpdateHeightsInv ws d st.1 st.2.1,
      115 * (d.kNew - st.1) + 12,
      [Assn.list pOrderOut d.ordL, Assn.list pLeft d.leftL,
       Assn.list pRight d.rightL, Assn.list pHeight st.2.1]⟩ : SInv))
    (fun st => d.kNew - st.1)
    from (0, d.h0, 0, 0, 0, 0, 0, 0)
    with ⟨i, hCur, u0, lc0, hl0, rc0, hr0, mh0⟩
  · rw [RefGraftUpdateHeightsInv_def] at hinv
    rcases hinv with ⟨hi_le, hh_eq, hh_ws⟩
    have hi_lt : i < d.kNew := by wr_omega
    have hh_len : hCur.length = d.cap := by
      rw [hh_eq, refGraftUpdateHeightsModel_length, hhL]
    wr_set uVal := d.ordL[i]'(by wr_omega)
    have hu_get : d.ordL.getD i 0 = uVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hu_lt : uVal < d.cap := by rw [← hu_get]; exact hordLt i hi_lt
    have hcap_pos : 0 < d.cap := Nat.lt_of_le_of_lt (Nat.zero_le _) hu_lt
    wr_set lcVal := d.leftL[uVal]'(by wr_omega)
    have hlc_get : d.leftL.getD uVal d.cap = lcVal := List.getD_eq_getElem _ _ (by wr_omega)
    wr_set rcVal := d.rightL[uVal]'(by wr_omega)
    have hrc_get : d.rightL.getD uVal d.cap = rcVal := List.getD_eq_getElem _ _ (by wr_omega)
    wr_set hlVal := if lcVal < d.cap then hCur.getD lcVal 0 else 0
    wr_set hrVal := if rcVal < d.cap then hCur.getD rcVal 0 else 0
    have hnext_ws : max hlVal hrVal + 1 < 2 ^ ws := by
      have h := hmaxWs i hi_lt
      dsimp only [refGraftUpdateHeightsModel] at h
      rw [← hh_eq, hu_get, hlc_get, hrc_get] at h
      have hset : (hCur.set uVal (max hlVal hrVal + 1)).getD uVal 0 = max hlVal hrVal + 1 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hh_len]; exact hu_lt),
            List.getElem_set_self]
      simpa only [hlVal, hrVal, hset] using h
    have hpO_i : pOrderOut + i < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by wr_omega) pOrderOut) (hpO_end (by wr_omega))
    have hpL_u : pLeft + uVal < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hleftL.symm ▸ hu_lt) pLeft) (hpL_end (hleftL.symm ▸ hcap_pos))
    have hpR_u : pRight + uVal < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hrightL.symm ▸ hu_lt) pRight) (hpR_end (hrightL.symm ▸ hcap_pos))
    have hpH_u : pHeight + uVal < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hhL.symm ▸ hu_lt) pHeight) (hpH_end (hhL.symm ▸ hcap_pos))
    sep_step -- u := mem[pOrderOut + i]
    have hu1 : u = uVal := hu; subst hu1
    sep_step -- lc := mem[pLeft + u]
    have hlc1 : lc = lcVal := hlc; subst hlc1
    have hset_ws : ∀ x ∈ hCur.set uVal (max hlVal hrVal + 1), x < 2 ^ ws := by
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
      rw [List.getElem_set]
      split_ifs
      · exact hnext_ws
      · exact hh_ws _ (List.getElem_mem _)
    sep_step -- hl := 0
    sep_step -- seq_assoc before if lc < cap
    sep_step -- if lc < cap
    · have hlc_lt : lcVal < d.cap := by wr_omega
      have hpH_lc : pHeight + lcVal < 2 ^ ws :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hhL.symm ▸ hlc_lt) pHeight) (hpH_end (hhL.symm ▸ hcap_pos))
      have hhl_ws : hCur[lcVal]'(by wr_omega) < 2 ^ ws := hh_ws _ (List.getElem_mem _)
      sep_step -- hl := mem[pHeight + lc]
      have hhl_eq : hCur[lcVal]'(by wr_omega) = hlVal := by
        dsimp only [hlVal]; simp only [hlc_lt, ↓reduceIte]
        exact (List.getD_eq_getElem hCur 0 (by wr_omega)).symm
      sep_step -- rc := mem[pRight + u]
      have hrc1 : rc = rcVal := hrc; subst hrc1
      sep_step -- hr := 0
      sep_step -- seq_assoc before if rc < cap
      sep_step -- if rc < cap
      · have hrc_lt : rcVal < d.cap := by wr_omega
        have hpH_rc : pHeight + rcVal < 2 ^ ws :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hhL.symm ▸ hrc_lt) pHeight) (hpH_end (hhL.symm ▸ hcap_pos))
        have hhr_ws : hCur[rcVal]'(by wr_omega) < 2 ^ ws := hh_ws _ (List.getElem_mem _)
        sep_step -- hr := mem[pHeight + rc]
        have hhr_eq : hCur[rcVal]'(by wr_omega) = hrVal := by
          dsimp only [hrVal]; simp only [hrc_lt, ↓reduceIte]
          exact (List.getD_eq_getElem hCur 0 (by wr_omega)).symm
        sep_step -- mh := hl
        sep_step -- if mh < hr (also steps the single-assign branch)
        · have hmax_eq : hCur[rcVal]'(by wr_omega) = max hlVal hrVal := by
            rw [hhl_eq, hhr_eq] at hcond_3
            rw [hhr_eq]; exact (Nat.max_eq_right (by wr_omega)).symm
          rw [hmax_eq]
          sep_step -- mem[pHeight + u] := mh + 1
          have hinv' : RefGraftUpdateHeightsInv ws d (i + 1) (hCur.set uVal (max hlVal hrVal + 1)) := by
            rw [RefGraftUpdateHeightsInv_def]; dsimp only [refGraftUpdateHeightsModel]
            rw [← hh_eq, hu_get, hlc_get, hrc_get]; exact ⟨by wr_omega, rfl, hset_ws⟩
          exact hinv'
        · sep_step -- mh := mh
          have hhr_eq' : hCur[rcVal]'(by wr_omega) = hrVal := by
            dsimp only [hrVal]; simp only [hrc_lt, ↓reduceIte]
            exact (List.getD_eq_getElem hCur 0 (by wr_omega)).symm
          have hmax_eq : hCur[lcVal]'(by wr_omega) = max hlVal hrVal := by
            rw [hhl_eq, hhr_eq'] at hcond_3
            rw [hhl_eq]; exact (Nat.max_eq_left (by wr_omega)).symm
          rw [hmax_eq]
          sep_step -- mem[pHeight + u] := mh + 1
          have hinv' : RefGraftUpdateHeightsInv ws d (i + 1) (hCur.set uVal (max hlVal hrVal + 1)) := by
            rw [RefGraftUpdateHeightsInv_def]; dsimp only [refGraftUpdateHeightsModel]
            rw [← hh_eq, hu_get, hlc_get, hrc_get]; exact ⟨by wr_omega, rfl, hset_ws⟩
          sep_step -- i := i + 1
      · have hhr0 : hrVal = 0 := by
          dsimp only [hrVal]; simp only [show ¬ rcVal < d.cap by wr_omega, ↓reduceIte]
        sep_step -- hr := 0
        sep_step -- mh := hl
        sep_step -- if mh < hr (true branch closed automatically since ¬ _ < 0)
        sep_step -- mh := mh
        have hmax_eq : hCur[lcVal]'(by wr_omega) = max hlVal hrVal := by
          rw [hhl_eq, hhr0]; exact (Nat.max_eq_left (Nat.zero_le _)).symm
        rw [hmax_eq]
        sep_step -- mem[pHeight + u] := mh + 1
        have hinv' : RefGraftUpdateHeightsInv ws d (i + 1) (hCur.set uVal (max hlVal hrVal + 1)) := by
          rw [RefGraftUpdateHeightsInv_def]; dsimp only [refGraftUpdateHeightsModel]
          rw [← hh_eq, hu_get, hlc_get, hrc_get]; exact ⟨by wr_omega, rfl, hset_ws⟩
        sep_step -- i := i + 1
    · have hhl0 : hlVal = 0 := by
        dsimp only [hlVal]; simp only [show ¬ lcVal < d.cap by wr_omega, ↓reduceIte]
      sep_step -- hl := 0
      sep_step -- rc := mem[pRight + u]
      have hrc1 : rc = rcVal := hrc; subst hrc1
      sep_step -- hr := 0
      sep_step -- seq_assoc before if rc < cap
      sep_step -- if rc < cap
      · have hrc_lt : rcVal < d.cap := by wr_omega
        have hpH_rc : pHeight + rcVal < 2 ^ ws :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hhL.symm ▸ hrc_lt) pHeight) (hpH_end (hhL.symm ▸ hcap_pos))
        have hhr_ws : hCur[rcVal]'(by wr_omega) < 2 ^ ws := hh_ws _ (List.getElem_mem _)
        sep_step -- hr := mem[pHeight + rc]
        have hhr_eq : hCur[rcVal]'(by wr_omega) = hrVal := by
          dsimp only [hrVal]; simp only [hrc_lt, ↓reduceIte]
          exact (List.getD_eq_getElem hCur 0 (by wr_omega)).symm
        sep_step -- mh := hl
        sep_step -- if mh < hr (also steps the single-assign branch)
        · have hmax_eq : hCur[rcVal]'(by wr_omega) = max hlVal hrVal := by
            rw [hhr_eq, hhl0]; exact (Nat.max_eq_right (Nat.zero_le _)).symm
          rw [hmax_eq]
          sep_step -- mem[pHeight + u] := mh + 1
          have hinv' : RefGraftUpdateHeightsInv ws d (i + 1) (hCur.set uVal (max hlVal hrVal + 1)) := by
            rw [RefGraftUpdateHeightsInv_def]; dsimp only [refGraftUpdateHeightsModel]
            rw [← hh_eq, hu_get, hlc_get, hrc_get]; exact ⟨by wr_omega, rfl, hset_ws⟩
          sep_step -- i := i + 1
        · sep_step -- mh := mh
          have hhr_zero : hrVal = 0 := by rw [hhr_eq] at hcond_3; wr_omega
          have hmax_eq : max hlVal hrVal = 0 := by rw [hhl0, hhr_zero]; rfl
          sep_step -- mem[pHeight + u] := mh + 1
          have hinv' : RefGraftUpdateHeightsInv ws d (i + 1) (hCur.set uVal (0 + 1)) := by
            rw [RefGraftUpdateHeightsInv_def]; dsimp only [refGraftUpdateHeightsModel]
            rw [← hh_eq, hu_get, hlc_get, hrc_get, hmax_eq]
            exact ⟨by wr_omega, rfl, by rwa [← hmax_eq]⟩
          sep_step -- i := i + 1
      · have hhr0 : hrVal = 0 := by
          dsimp only [hrVal]; simp only [show ¬ rcVal < d.cap by wr_omega, ↓reduceIte]
        have hmax_eq : max hlVal hrVal = 0 := by rw [hhl0, hhr0]; rfl
        sep_step -- hr := 0
        sep_step -- mh := hl
        sep_step -- if mh < hr (true branch closed automatically since ¬ 0 < 0)
        sep_step -- mh := mh
        sep_step -- mem[pHeight + u] := mh + 1
        have hinv' : RefGraftUpdateHeightsInv ws d (i + 1) (hCur.set uVal (0 + 1)) := by
          rw [RefGraftUpdateHeightsInv_def]; dsimp only [refGraftUpdateHeightsModel]
          rw [← hh_eq, hu_get, hlc_get, hrc_get, hmax_eq]
          exact ⟨by wr_omega, rfl, by rwa [← hmax_eq]⟩
        sep_step -- i := i + 1
  · rw [RefGraftUpdateHeightsInv_def] at hinv
    rcases hinv with ⟨hi_le, hh_eq, hh_ws⟩
    have hi_eq : i = d.kNew := by wr_omega
    subst i; subst hh_eq
    sep_step -- return 0
  · rw [RefGraftUpdateHeightsInv_def]; exact ⟨Nat.zero_le _, rfl, hwords_4_1⟩

/-! ### 4. `refGraftPlaceEdges` -/

/-- Node selected by `tdPlaceEdge` for `(u, v)`. -/
def refGraftEdgeTarget (topList depList : List ℕ) (u v : ℕ) : ℕ :=
  let tu := topList.getD u 0
  let tv := topList.getD v 0
  if depList.getD tv 0 ≤ depList.getD tu 0 then tu else tv

/-- Pure edge-set map after placing `edgeU[0..e), edgeV[0..e)`. -/
noncomputable def refGraftPlaceEdgesMap (topList depList edgeU edgeV : List ℕ)
    (edgeOf0 : ℕ → Finset (Sym2 ℕ)) : ℕ → ℕ → Finset (Sym2 ℕ)
  | 0 => edgeOf0
  | e + 1 =>
    let prev := refGraftPlaceEdgesMap topList depList edgeU edgeV edgeOf0 e
    let u := edgeU.getD e 0
    let v := edgeV.getD e 0
    let x := refGraftEdgeTarget topList depList u v
    Function.update prev x (insert s(u, v) (prev x))

/-- Pure flat-edge-array model after placing `edgeU[0..e), edgeV[0..e)`. -/
noncomputable def refGraftPlaceEdgesFlat (B : ℕ)
    (topList depList edgeU edgeV : List ℕ)
    (bagOf : ℕ → Finset ℕ) (edgeOf0 : ℕ → Finset (Sym2 ℕ))
    (edgesFlat0 : List ℕ) : ℕ → List ℕ
  | 0 => edgesFlat0
  | e + 1 =>
    let prevFlat := refGraftPlaceEdgesFlat B topList depList edgeU edgeV bagOf edgeOf0 edgesFlat0 e
    let prevMap := refGraftPlaceEdgesMap topList depList edgeU edgeV edgeOf0 e
    let u := edgeU.getD e 0
    let v := edgeV.getD e 0
    let x := refGraftEdgeTarget topList depList u v
    let H' : FinGraph := ⟨bagOf x, insert s(u, v) (prevMap x)⟩
    flatSetRow prevFlat (B * B) x (encodeClAdj B H')

lemma refGraftPlaceEdgesFlat_length {cap B nEdges : ℕ}
    {topList depList edgeU edgeV edgesFlat0 : List ℕ}
    {bagOf : ℕ → Finset ℕ} {edgeOf0 : ℕ → Finset (Sym2 ℕ)}
    (helen : edgesFlat0.length = cap * (B * B))
    (htgt : ∀ i < nEdges,
      refGraftEdgeTarget topList depList (edgeU.getD i 0) (edgeV.getD i 0) < cap) :
    ∀ e ≤ nEdges,
      (refGraftPlaceEdgesFlat B topList depList edgeU edgeV bagOf edgeOf0 edgesFlat0 e).length =
        cap * (B * B) := by
  intro e
  induction e with
  | zero => intro _; exact helen
  | succ e ih =>
    intro he
    dsimp only [refGraftPlaceEdgesFlat]
    exact flatSetRow_length (ih (by wr_omega)) (encodeClAdj_length B _) (htgt e (by wr_omega))

lemma refGraftPlaceEdges_canonical {topList depList edgeU edgeV : List ℕ}
    {bagOf : ℕ → Finset ℕ} {edgeOf0 : ℕ → Finset (Sym2 ℕ)} {nEdges : ℕ}
    (hcan0 : ∀ x, FinGraph.IsCanonical ⟨bagOf x, edgeOf0 x⟩)
    (heValid : ∀ i < nEdges,
      let u := edgeU.getD i 0
      let v := edgeV.getD i 0
      let x := refGraftEdgeTarget topList depList u v
      u ≠ v ∧ u ∈ bagOf x ∧ v ∈ bagOf x) :
    ∀ e ≤ nEdges, ∀ x,
      FinGraph.IsCanonical ⟨bagOf x, refGraftPlaceEdgesMap topList depList edgeU edgeV edgeOf0 e x⟩ := by
  intro e
  induction e with
  | zero => intro _ x; exact hcan0 x
  | succ e ih =>
    intro he x
    dsimp only [refGraftPlaceEdgesMap]
    wr_set u := edgeU.getD e 0
    wr_set v := edgeV.getD e 0
    wr_set t := refGraftEdgeTarget topList depList u v
    by_cases hxt : x = t
    · subst x
      rw [Function.update_self]
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · obtain ⟨hne, hu, hv⟩ := heValid e (by wr_omega)
        refine ⟨by rw [Sym2.mk_isDiag_iff]; exact hne, ?_⟩
        intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
      · exact ih (by wr_omega) t a ha'
    · rw [Function.update_of_ne hxt]
      exact ih (by wr_omega) x

lemma refGraftPlaceEdgesFlat_row {cap B nEdges : ℕ}
    {topList depList edgeU edgeV edgesFlat0 : List ℕ}
    {bagOf : ℕ → Finset ℕ} {edgeOf0 : ℕ → Finset (Sym2 ℕ)}
    (helen : edgesFlat0.length = cap * (B * B))
    (htgt : ∀ i < nEdges,
      refGraftEdgeTarget topList depList (edgeU.getD i 0) (edgeV.getD i 0) < cap)
    {x : ℕ} (hx : x < cap)
    (hrow0 : flatRow edgesFlat0 (B * B) x = encodeClAdj B ⟨bagOf x, edgeOf0 x⟩) :
    ∀ e ≤ nEdges,
      flatRow (refGraftPlaceEdgesFlat B topList depList edgeU edgeV bagOf edgeOf0 edgesFlat0 e)
        (B * B) x =
      encodeClAdj B ⟨bagOf x, refGraftPlaceEdgesMap topList depList edgeU edgeV edgeOf0 e x⟩ := by
  intro e
  induction e with
  | zero => intro _; exact hrow0
  | succ e ih =>
    intro he
    dsimp only [refGraftPlaceEdgesFlat, refGraftPlaceEdgesMap]
    wr_set u := edgeU.getD e 0
    wr_set v := edgeV.getD e 0
    wr_set t := refGraftEdgeTarget topList depList u v
    have hprevLen := refGraftPlaceEdgesFlat_length (bagOf := bagOf) (edgeOf0 := edgeOf0) helen htgt e (by wr_omega)
    have ht_lt : t < cap := htgt e (by wr_omega)
    by_cases hxt : x = t
    · subst x
      rw [Function.update_self]
      exact flatRow_flatSetRow_self hprevLen (encodeClAdj_length B _) ht_lt
    · rw [Function.update_of_ne hxt]
      rw [flatRow_flatSetRow_ne hprevLen (encodeClAdj_length B _) ht_lt hx hxt]
      exact ih (by wr_omega)

lemma refGraftPlaceEdgesFlat_row_untouched {cap B nEdges : ℕ}
    {topList depList edgeU edgeV edgesFlat0 : List ℕ}
    {bagOf : ℕ → Finset ℕ} {edgeOf0 : ℕ → Finset (Sym2 ℕ)}
    (helen : edgesFlat0.length = cap * (B * B))
    (htgt : ∀ i < nEdges,
      refGraftEdgeTarget topList depList (edgeU.getD i 0) (edgeV.getD i 0) < cap)
    {x : ℕ} (hx : x < cap) :
    ∀ e ≤ nEdges,
      (∀ i < e, refGraftEdgeTarget topList depList (edgeU.getD i 0) (edgeV.getD i 0) ≠ x) →
      flatRow (refGraftPlaceEdgesFlat B topList depList edgeU edgeV bagOf edgeOf0 edgesFlat0 e)
        (B * B) x = flatRow edgesFlat0 (B * B) x := by
  intro e
  induction e with
  | zero => intro _ _; rfl
  | succ e ih =>
    intro he hne
    dsimp only [refGraftPlaceEdgesFlat]
    have hprevLen := refGraftPlaceEdgesFlat_length (bagOf := bagOf) (edgeOf0 := edgeOf0) helen htgt e (by wr_omega)
    have ht_lt := htgt e (by wr_omega)
    have hxt : x ≠ refGraftEdgeTarget topList depList (edgeU.getD e 0) (edgeV.getD e 0) :=
      Ne.symm (hne e (Nat.lt_succ_self e))
    rw [flatRow_flatSetRow_ne hprevLen (encodeClAdj_length B _) ht_lt hx hxt]
    exact ih (by wr_omega) (fun i hi => hne i (Nat.lt_succ_of_lt hi))

/-- Places `nEdges` edges `(edgeU[e], edgeV[e])` into `pEdges` via `tdPlaceEdge` in
`O(nEdges * (B + 1) + 1)` time. -/
wram_def refGraftPlaceEdges (placeEdgeP : ℕ)
    (nEdges, B, pEdgeU, pEdgeV, pTop, pDep, pBagLen, pBag, pEdges) {
  e := 0
  while e < nEdges {
    u := mem[pEdgeU + e]
    v := mem[pEdgeV + e]
    _r := placeEdgeP(pTop, pDep, pBagLen, pBag, pEdges, B, u, v)
    e := e + 1
  }
  return 0
}

structure RefGraftPlaceEdgesIn where
  nEdges : ℕ
  cap : ℕ
  n : ℕ
  B : ℕ
  edgeU : List ℕ
  edgeV : List ℕ
  topList : List ℕ
  depList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat0 : List ℕ
  bagOf : ℕ → Finset ℕ
  edgeOf0 : ℕ → Finset (Sym2 ℕ)

/-- Validity predicate for `refGraftPlaceEdges`. -/
irreducible_def RefGraftPlaceEdgesValid (d : RefGraftPlaceEdgesIn) : Prop :=
  d.nEdges ≤ d.edgeU.length ∧ d.nEdges ≤ d.edgeV.length ∧
  d.topList.length = d.n ∧ d.depList.length = d.cap ∧ d.blList.length = d.cap ∧
  d.bagFlat.length = d.cap * d.B ∧ d.edgesFlat0.length = d.cap * (d.B * d.B) ∧
  (∀ x, FinGraph.IsCanonical ⟨d.bagOf x, d.edgeOf0 x⟩) ∧
  (∀ x < d.cap,
    (∃ i < d.nEdges, refGraftEdgeTarget d.topList d.depList (d.edgeU.getD i 0) (d.edgeV.getD i 0) = x) →
    (d.bagOf x).card ≤ d.B ∧
    d.blList.getD x 0 = (d.bagOf x).card ∧
    flatRow d.bagFlat d.B x = encodeBagRow d.B (d.bagOf x) ∧
    flatRow d.edgesFlat0 (d.B * d.B) x = encodeClAdj d.B ⟨d.bagOf x, d.edgeOf0 x⟩) ∧
  (∀ i < d.nEdges,
    let u := d.edgeU.getD i 0
    let v := d.edgeV.getD i 0
    let tu := d.topList.getD u 0
    let tv := d.topList.getD v 0
    let x := refGraftEdgeTarget d.topList d.depList u v
    u < d.n ∧ v < d.n ∧ u ≠ v ∧ tu < d.cap ∧ tv < d.cap ∧
    u ∈ d.bagOf x ∧ v ∈ d.bagOf x)

def refGraftPlaceEdgesSpec (ws : ℕ) : Spec RefGraftPlaceEdgesIn where
  pre := fun d args =>
    ⨆ (pEdgeU : ℕ) (pEdgeV : ℕ) (pTop : ℕ) (pDep : ℕ)
      (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ),
      ⌜args = [d.nEdges, d.B, pEdgeU, pEdgeV, pTop, pDep, pBagLen, pBag, pEdges] ∧
        RefGraftPlaceEdgesValid d ∧
        d.cap * (d.B * d.B) + d.n + d.nEdges + 32 < 2 ^ ws⌝ *
      Assn.list pEdgeU d.edgeU * Assn.list pEdgeV d.edgeV *
      Assn.list pTop d.topList * Assn.list pDep d.depList *
      Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat *
      Assn.list pEdges d.edgesFlat0
  post := fun d args o =>
    ⨆ (pEdgeU : ℕ) (pEdgeV : ℕ) (pTop : ℕ) (pDep : ℕ)
      (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ),
      ⌜args = [d.nEdges, d.B, pEdgeU, pEdgeV, pTop, pDep, pBagLen, pBag, pEdges] ∧ o = 0⌝ *
      Assn.list pEdgeU d.edgeU * Assn.list pEdgeV d.edgeV *
      Assn.list pTop d.topList * Assn.list pDep d.depList *
      Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat *
      Assn.list pEdges
        (refGraftPlaceEdgesFlat d.B d.topList d.depList d.edgeU d.edgeV
          d.bagOf d.edgeOf0 d.edgesFlat0 d.nEdges)

private irreducible_def RefGraftPlaceEdgesInv (d : RefGraftPlaceEdgesIn)
    (e : ℕ) (edgesCur : List ℕ) : Prop :=
  e ≤ d.nEdges ∧
  edgesCur = refGraftPlaceEdgesFlat d.B d.topList d.depList d.edgeU d.edgeV
    d.bagOf d.edgeOf0 d.edgesFlat0 e

set_option maxHeartbeats 600000 in
theorem refGraftPlaceEdges_meets {ws : ℕ} {prog : Program} {f placeEdgeP : ℕ}
    {Tplace : ℕ → ℕ}
    (hp : prog.procs[f]? = some (refGraftPlaceEdges placeEdgeP))
    (hplace : Meets ws prog placeEdgeP ((tdPlaceEdgeSpec ws).withCost fun d _ => Tplace d.B)) :
    Meets ws prog f ((refGraftPlaceEdgesSpec ws).withCost fun d _ =>
      d.nEdges * (Tplace d.B + 55) + 30) := by
  sep_enter d with hval hws
  sep_words
  rw [RefGraftPlaceEdgesValid_def] at hval
  rcases hval with ⟨heU, heV, htlen, hdlen, hbllen, hbaglen, hedgelen, hcan0, hrows0, hedges⟩
  have hpEU_end : 0 < d.edgeU.length → pEdgeU + d.edgeU.length ≤ 2 ^ ws :=
    fun h => hwords (List.ne_nil_of_length_pos h)
  have hpEV_end : 0 < d.edgeV.length → pEdgeV + d.edgeV.length ≤ 2 ^ ws :=
    fun h => hwords_2 (List.ne_nil_of_length_pos h)
  have htgt : ∀ i < d.nEdges,
      refGraftEdgeTarget d.topList d.depList (d.edgeU.getD i 0) (d.edgeV.getD i 0) < d.cap := by
    intro i hi
    obtain ⟨_, _, _, htu, htv, _, _⟩ := hedges i hi
    dsimp only [refGraftEdgeTarget]; split_ifs <;> assumption
  have heValid : ∀ i < d.nEdges,
      let u := d.edgeU.getD i 0
      let v := d.edgeV.getD i 0
      let x := refGraftEdgeTarget d.topList d.depList u v
      u ≠ v ∧ u ∈ d.bagOf x ∧ v ∈ d.bagOf x := by
    intro i hi
    obtain ⟨_, _, hne, _, _, hu, hv⟩ := hedges i hi
    exact ⟨hne, hu, hv⟩
  wr_set stepC := Tplace d.B + 55
  sep_step -- e := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ × ℕ =>
    (⟨[d.nEdges, d.B, pEdgeU, pEdgeV, pTop, pDep, pBagLen, pBag, pEdges,
        st.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
      RefGraftPlaceEdgesInv d st.1 st.2.1,
      (d.nEdges - st.1) * stepC + 12,
      [Assn.list pEdgeU d.edgeU, Assn.list pEdgeV d.edgeV,
       Assn.list pTop d.topList, Assn.list pDep d.depList,
       Assn.list pBagLen d.blList, Assn.list pBag d.bagFlat,
       Assn.list pEdges st.2.1]⟩ : SInv))
    (fun st => d.nEdges - st.1)
    from (0, d.edgesFlat0, 0, 0, 0)
    with ⟨e, edgesCur, u0, v0, r0⟩
  · rw [RefGraftPlaceEdgesInv_def] at hinv
    rcases hinv with ⟨he_le, hed_eq⟩
    have he_lt : e < d.nEdges := by wr_omega
    have hed_len : edgesCur.length = d.cap * (d.B * d.B) := by
      rw [hed_eq]
      exact refGraftPlaceEdgesFlat_length hedgelen htgt e (by wr_omega)
    wr_set uVal := d.edgeU[e]'(by wr_omega)
    wr_set vVal := d.edgeV[e]'(by wr_omega)
    have hu_get : d.edgeU.getD e 0 = uVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hv_get : d.edgeV.getD e 0 = vVal := List.getD_eq_getElem _ _ (by wr_omega)
    obtain ⟨hu_n, hv_n, huv, htu_cap, htv_cap, hu_bag, hv_bag⟩ := hedges e he_lt
    rw [hu_get] at hu_n huv htu_cap hu_bag hv_bag
    rw [hv_get] at hv_n huv htv_cap hu_bag hv_bag
    wr_set x := refGraftEdgeTarget d.topList d.depList uVal vVal
    have hx_cap : x < d.cap := by
      have h := htgt e he_lt; rwa [hu_get, hv_get] at h
    have hx_tgt : ∃ i < d.nEdges,
        refGraftEdgeTarget d.topList d.depList (d.edgeU.getD i 0) (d.edgeV.getD i 0) = x :=
      ⟨e, he_lt, by rw [hu_get, hv_get]⟩
    obtain ⟨hcard_B, hbl_x, hbag_x, hrow0_x⟩ := hrows0 x hx_cap hx_tgt
    wr_set curMap := refGraftPlaceEdgesMap d.topList d.depList d.edgeU d.edgeV d.edgeOf0 e
    have hHcan : FinGraph.IsCanonical ⟨d.bagOf x, curMap x⟩ :=
      refGraftPlaceEdges_canonical hcan0 heValid e (by wr_omega) x
    have hHrow : flatRow edgesCur (d.B * d.B) x = encodeClAdj d.B ⟨d.bagOf x, curMap x⟩ := by
      rw [hed_eq]
      exact refGraftPlaceEdgesFlat_row hedgelen htgt hx_cap hrow0_x e (by wr_omega)
    have hpEU_e : pEdgeU + e < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by wr_omega) pEdgeU) (hpEU_end (by wr_omega))
    have hpEV_e : pEdgeV + e < 2 ^ ws :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by wr_omega) pEdgeV) (hpEV_end (by wr_omega))
    have hws_sub : d.cap * (d.B * d.B) + d.n + 32 < 2 ^ ws := by wr_omega
    have hstep_split : ((d.nEdges : ℤ) - (e : ℤ)) * (stepC : ℤ) =
        ((d.nEdges : ℤ) - ((e + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by
      push_cast; ring
    sep_step -- u := mem[pEdgeU + e]
    have hu1 : u = uVal := hu; subst hu1
    sep_step -- v := mem[pEdgeV + e]
    have hv1 : v = vVal := hv; subst hv1
    have hbl_td : d.blList.getD
        (tdPlaceEdgeNode (TdPlaceEdgeIn.mk d.cap d.n d.B uVal vVal
          d.topList d.depList d.blList d.bagFlat edgesCur ⟨d.bagOf x, curMap x⟩)) 0 =
        (d.bagOf x).card := hbl_x
    sep_step from (TdPlaceEdgeIn.mk d.cap d.n d.B uVal vVal
      d.topList d.depList d.blList d.bagFlat edgesCur ⟨d.bagOf x, curMap x⟩)
    have hinv' : RefGraftPlaceEdgesInv d (e + 1)
        (flatSetRow edgesCur (d.B * d.B) x
          (encodeClAdj d.B ⟨d.bagOf x, insert s(uVal, vVal) (curMap x)⟩)) := by
      rw [RefGraftPlaceEdgesInv_def]
      refine ⟨by wr_omega, ?_⟩
      dsimp only [refGraftPlaceEdgesFlat]
      rw [← hed_eq, hu_get, hv_get]
    sep_step -- e := e + 1
  · rw [RefGraftPlaceEdgesInv_def] at hinv
    rcases hinv with ⟨he_le, hed_eq⟩
    have he_eq : e = d.nEdges := by wr_omega
    subst e; subst hed_eq
    sep_step -- return 0
  · rw [RefGraftPlaceEdgesInv_def]; exact ⟨Nat.zero_le _, rfl⟩

end

end MinorDecomp.Dyn

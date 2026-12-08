module

public import MinorDecomp.Lean.TDToSBDPrepC
import MinorDecomp.Wram.FastArithHook

/-!
# The children of each kept node, as linked lists

Before the splits of Main Lemma 4.2, the builder sorts the items (the hyperedges and the
branching nodes other than the top) into buckets, one for each node: an item goes into the bucket
of its parent, the deepest key node above it. Bucket `o` is a singly linked list of slots; the
item with place `x` in the arrays (`LeafCtx.enc`) has slot `x + 1`.

* `tdsBuckets` fills the buckets in `O(N + |V(T)|)` steps.
* `mem_allPush_iff`, with `validSLL_pushes`, says that bucket `o` lists exactly the slots of the
  child items of `o`.
* `tdsCopy` copies the arena edges of one bucket into a buffer, in time linear in its size.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

namespace LeafCtx

variable (X : LeafCtx)

/-- The pushes of the first `e` hyperedges: slot `e' + 1` into the bucket of the deepest key node
above the node of `e'`. -/
@[expose] noncomputable def leafPush (e : ℕ) : List (ℕ × ℕ) :=
  (List.range e).map fun e' => (e' + 1, X.nbVal (X.att e'))

/-- `b` is a branching node that is neither the top nor the root. -/
@[expose] def BrOk (b : ℕ) : Prop := b ≠ 0 ∧ ∃ h : b < X.D.k, X.IsBr ⟨b, h⟩ ∧ ¬ X.IsZ ⟨b, h⟩

open Classical in
/-- The pushes of the branching nodes below `b`: slot `N + b' + 1` into the bucket of the deepest
key node above the parent of `b'`. -/
@[expose] noncomputable def brPush (b : ℕ) : List (ℕ × ℕ) :=
  ((List.range b).filter fun b' => decide (X.BrOk b')).map fun b' =>
    (X.N + b' + 1, X.nbL.getD (X.par.getD b' 0) 0)

/-- All pushes of `tdsBuckets`, in order. -/
@[expose] noncomputable def allPush : List (ℕ × ℕ) := X.leafPush X.N ++ X.brPush X.D.k

private lemma leafPush_succ (e : ℕ) : X.leafPush (e + 1) = X.leafPush e ++ [(e + 1, X.nbVal (X.att e))] := by
  simp [leafPush, List.range_succ]

open Classical in
private lemma brPush_succ (b : ℕ) : X.brPush (b + 1) = X.brPush b ++
    (if X.BrOk b then [(X.N + b + 1, X.nbL.getD (X.par.getD b 0) 0)] else []) := by
  unfold brPush
  rw [List.range_succ, List.filter_append]
  by_cases h : X.BrOk b <;> simp [h]

private lemma brPush_one : X.brPush 1 = [] := by
  simp [brPush, BrOk]

/-- The bucket of `o` holds the slot `s` exactly when `s - 1` is the place of a child item of
`o`. -/
lemma mem_allPush_iff (o : Fin X.D.k) (s : ℕ) :
    (s, o.1) ∈ X.allPush ↔ ∃ i, X.IsParI i o ∧ s = X.enc i + 1 := by
  classical
  simp only [allPush, List.mem_append, leafPush, brPush, List.mem_map, List.mem_range,
    List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro (⟨e, he, rfl, ho⟩ | ⟨b, ⟨hb, hok⟩, rfl, ho⟩)
    · exact ⟨.inl e, ⟨he, nbVal_eq_iff.mp ho⟩, rfl⟩
    · obtain ⟨hb0, hbk, hbr, hbz⟩ := hok
      have hpv : X.nbL.getD (X.par.getD b 0) 0 = X.nbVal (X.hR.parFin ⟨b, hbk⟩) :=
        X.getD_nbL (X.hR.parFin ⟨b, hbk⟩)
      rw [hpv] at ho
      exact ⟨.inr ⟨b, hbk⟩, ⟨hbr, hbz, hb0, nbVal_eq_iff.mp ho⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    cases i with
    | inl e => exact Or.inl ⟨e, hi.1, rfl, nbVal_eq_iff.mpr hi.2⟩
    | inr b =>
      refine Or.inr ⟨b.1, ⟨b.2, hi.2.2.1, b.2, hi.1, hi.2.1⟩, rfl, ?_⟩
      have hpv : X.nbL.getD (X.par.getD b.1 0) 0 = X.nbVal (X.hR.parFin b) :=
        X.getD_nbL (X.hR.parFin b)
      rw [hpv]
      exact nbVal_eq_iff.mpr hi.2.2.2

private lemma allPush_fst_nodup : (X.allPush.map Prod.fst).Nodup := by
  classical
  simp only [allPush, leafPush, brPush, List.map_append, List.map_map]
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · exact (List.nodup_range).map (fun a b h => by simpa using h)
  · exact ((List.nodup_range).filter _).map (fun a b h => by simp at h; wr_omega)
  · intro a ha b hb hab
    simp only [List.mem_map, List.mem_range, Function.comp, List.mem_filter] at ha hb
    obtain ⟨e, he, rfl⟩ := ha
    obtain ⟨b', -, rfl⟩ := hb
    wr_omega

lemma allPush_bounds : ∀ so ∈ X.allPush, 1 ≤ so.1 ∧ so.1 < X.N + X.D.k + 1 := by
  classical
  intro so hso
  simp only [allPush, leafPush, brPush, List.mem_append, List.mem_map, List.mem_range,
    List.mem_filter] at hso
  rcases hso with ⟨e, he, rfl⟩ | ⟨b, ⟨hb, _⟩, rfl⟩ <;> simp <;> wr_omega

lemma allPush_buckets : ∀ so ∈ X.allPush, so.2 < X.D.k + 1 := by
  classical
  intro so hso
  simp only [allPush, leafPush, brPush, List.mem_append, List.mem_map, List.mem_range,
    List.mem_filter] at hso
  rcases hso with ⟨e, he, rfl⟩ | ⟨b, ⟨hb, _⟩, rfl⟩
  · have := X.nbVal_le (X.att e); simp; wr_omega
  · have hpv : X.nbL.getD (X.par.getD b 0) 0 = X.nbVal (X.hR.parFin ⟨b, hb⟩) :=
      X.getD_nbL (X.hR.parFin ⟨b, hb⟩)
    have := X.nbVal_le (X.hR.parFin ⟨b, hb⟩)
    simp only
    wr_omega

/-- The heads and links after all pushes. -/
@[expose] noncomputable def bk : List ℕ × List ℕ :=
  pushes (List.replicate (X.D.k + 1) 0) (List.replicate (X.N + X.D.k + 1) 0) X.allPush

lemma length_bk : X.bk.1.length = X.D.k + 1 ∧ X.bk.2.length = X.N + X.D.k + 1 := by
  have := length_pushes (List.replicate (X.D.k + 1) 0) (List.replicate (X.N + X.D.k + 1) 0)
    X.allPush
  simp only [List.length_replicate] at this
  exact this

/-- Each bucket is a valid linked list of its slots. -/
lemma validSLL_bk (o : ℕ) (ho : o < X.D.k + 1) :
    ValidSLL (X.bk.1.getD o 0) X.bk.2 (X.N + X.D.k + 1) (bucketSlots X.allPush o) :=
  validSLL_pushes (fun o' ho' => List.getD_replicate (x := 0) (y := 0) (h := by simpa using ho'))
    (by simp) X.allPush_fst_nodup X.allPush_bounds (fun so h => by
      simpa using X.allPush_buckets so h) o (by simpa using ho)

end LeafCtx

wram_def tdsBuckets (attP, nbP, brP, zP, parP, hdP, nxP, nn, k) {
  for e in 0 .. nn {
    o := mem[nbP + mem[attP + e]]
    mem[nxP + e + 1] := mem[hdP + o]
    mem[hdP + o] := e + 1
  }
  for b in 1 .. k {
    if 0 < mem[brP + b] {
      if mem[zP + b] == 0 {
        o := mem[nbP + mem[parP + b]]
        mem[nxP + nn + b + 1] := mem[hdP + o]
        mem[hdP + o] := nn + b + 1
      }
    }
  }
  return 0
}

/-- `tdsBuckets` makes no random choice. -/
theorem tdsBuckets_noRand : tdsBuckets.NoRand := by
  wram_no_rand

/-- `tdsBuckets` sorts the items into the buckets of their parents (`LeafCtx.bk`). -/
@[expose] def tdsBucketsSpec (w : ℕ) : Spec (LeafCtx × List ℕ) where
  pre := fun (X, attL) args => ⨆ (attP : ℕ) (nbP : ℕ) (brP : ℕ) (zP : ℕ) (parP : ℕ) (hdP : ℕ)
      (nxP : ℕ),
    ⌜args = [attP, nbP, brP, zP, parP, hdP, nxP, X.N, X.D.k] ∧ AttList X attL ∧
      X.N + X.D.k + 2 < 2 ^ w ∧ hdP + X.D.k + 1 < 2 ^ w ∧ nxP + X.N + X.D.k + 1 < 2 ^ w⌝ *
    Assn.list attP attL * Assn.list nbP X.nbL * Assn.list brP X.brL * Assn.list zP X.zL *
    Assn.list parP X.par * Assn.list hdP (List.replicate (X.D.k + 1) 0) *
    Assn.list nxP (List.replicate (X.N + X.D.k + 1) 0)
  post := fun (X, attL) args r => ⨆ (attP : ℕ) (nbP : ℕ) (brP : ℕ) (zP : ℕ) (parP : ℕ)
      (hdP : ℕ) (nxP : ℕ),
    ⌜args = [attP, nbP, brP, zP, parP, hdP, nxP, X.N, X.D.k] ∧ r = 0⌝ *
    Assn.list attP attL * Assn.list nbP X.nbL * Assn.list brP X.brL * Assn.list zP X.zL *
    Assn.list parP X.par * Assn.list hdP X.bk.1 * Assn.list nxP X.bk.2

open LeafCtx in
theorem tdsBuckets_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some tdsBuckets) :
    Meets w p f ((tdsBucketsSpec w).withCost fun x _ => 100 * (x.1.N + x.1.D.k) + 40) := by
  sep_enter ⟨X, attL⟩ with hatt hw hhd hnx
  obtain ⟨hal, hag⟩ := hatt
  have hk := RootedOrder.k_pos X.hT
  have hpl := X.hR.par_len
  have hnl : X.nbL.length = X.D.k := length_fnL _ _
  have hbl : X.brL.length = X.D.k := length_fnL _ _
  have hzl : X.zL.length = X.D.k := length_fnL _ _
  obtain ⟨hd0, hhd0⟩ : ∃ l, l = List.replicate (X.D.k + 1) 0 := ⟨_, rfl⟩
  obtain ⟨nx0, hnx0⟩ : ∃ l, l = List.replicate (X.N + X.D.k + 1) 0 := ⟨_, rfl⟩
  rw [← hhd0, ← hnx0]
  have hlen : ∀ items, (pushes hd0 nx0 items).1.length = X.D.k + 1 ∧
      (pushes hd0 nx0 items).2.length = X.N + X.D.k + 1 := fun items => by
    rw [hhd0, hnx0]
    have := length_pushes (List.replicate (X.D.k + 1) 0) (List.replicate (X.N + X.D.k + 1) 0) items
    simp only [List.length_replicate] at this
    exact this
  have h0 : hd0 = (pushes hd0 nx0 (X.leafPush 0)).1 := by simp [leafPush, pushes]
  have h0' : nx0 = (pushes hd0 nx0 (X.leafPush 0)).2 := by simp [leafPush, pushes]
  sep_apply (congrArg (Assn.list hdP) h0)
  sep_apply (congrArg (Assn.list nxP) h0')
  sep_for (fun e (o : ℕ) => ⟨[attP, nbP, brP, zP, parP, hdP, nxP, X.N, X.D.k, e, o, 0], e ≤ X.N,
    40 * (X.N - e) + 60 * X.D.k + 30,
    [Assn.list attP attL, Assn.list nbP X.nbL, Assn.list brP X.brL, Assn.list zP X.zL,
      Assn.list parP X.par, Assn.list hdP (pushes hd0 nx0 (X.leafPush e)).1,
      Assn.list nxP (pushes hd0 nx0 (X.leafPush e)).2]⟩) with o
  · obtain ⟨hP1, hP2⟩ := hlen (X.leafPush e)
    have hae : attL[e]'(by wr_omega) = (X.att e).1 := getElem_eq_of_getD _ (hag e hhi)
    have hno : X.nbL[attL[e]'(by wr_omega)]'(by rw [hae, hnl]; exact (X.att e).2) =
        X.nbVal (X.att e) := getElem_eq_of_getD _ (by rw [hae]; exact X.getD_nbL _)
    have hnk := X.nbVal_le (X.att e)
    have hq : pushes hd0 nx0 (X.leafPush (e + 1)) =
        ((pushes hd0 nx0 (X.leafPush e)).1.set (X.nbVal (X.att e)) (e + 1),
          (pushes hd0 nx0 (X.leafPush e)).2.set (e + 1)
            ((pushes hd0 nx0 (X.leafPush e)).1.getD (X.nbVal (X.att e)) 0)) := by
      rw [leafPush_succ, pushes_append]; rfl
    have hq1 : (pushes hd0 nx0 (X.leafPush e)).1.set
        (X.nbL[attL[e]'(by wr_omega)]'(by rw [hae, hnl]; exact (X.att e).2)) (e + 1) =
        (pushes hd0 nx0 (X.leafPush (e + 1))).1 := by rw [hq, hno]
    have hr : (pushes hd0 nx0 (X.leafPush e)).1[X.nbL[attL[e]'(by wr_omega)]'(by
          rw [hae, hnl]; exact (X.att e).2)]'(by rw [hno, hP1]; wr_omega) =
        (pushes hd0 nx0 (X.leafPush e)).1.getD (X.nbVal (X.att e)) 0 :=
      getElem_eq_of_getD _ (by rw [hno])
    have hq2 : (pushes hd0 nx0 (X.leafPush e)).2.set (e + 1)
        ((pushes hd0 nx0 (X.leafPush e)).1[X.nbL[attL[e]'(by wr_omega)]'(by
          rw [hae, hnl]; exact (X.att e).2)]'(by rw [hno, hP1]; wr_omega)) =
        (pushes hd0 nx0 (X.leafPush (e + 1))).2 := by
      rw [hr, hq]
    have hq3 : X.nbL[attL[e]'(by wr_omega)]'(by rw [hae, hnl]; exact (X.att e).2) ≤ X.D.k := by
      rw [hno]; exact hnk
    clear hq hr
    sep_run
  · have h1 : X.leafPush X.N = X.leafPush X.N ++ X.brPush 1 := by rw [brPush_one, List.append_nil]
    sep_apply (congrArg (fun l => Assn.list hdP (pushes hd0 nx0 l).1) h1)
    sep_apply (congrArg (fun l => Assn.list nxP (pushes hd0 nx0 l).2) h1)
    sep_for (fun b (o : ℕ) => ⟨[attP, nbP, brP, zP, parP, hdP, nxP, X.N, X.D.k, X.N, o, b],
      1 ≤ b ∧ b ≤ X.D.k, 50 * (X.D.k - b) + 5,
      [Assn.list attP attL, Assn.list nbP X.nbL, Assn.list brP X.brL, Assn.list zP X.zL,
        Assn.list parP X.par, Assn.list hdP (pushes hd0 nx0 (X.leafPush X.N ++ X.brPush b)).1,
        Assn.list nxP (pushes hd0 nx0 (X.leafPush X.N ++ X.brPush b)).2]⟩) with o
    · obtain ⟨hQ1, hQ2⟩ := hlen (X.leafPush X.N ++ X.brPush b)
      have hbb : X.brL[b]'(by wr_omega) = X.flagF X.IsBr ⟨b, hhi⟩ :=
        getElem_eq_of_getD _ (X.getD_brL ⟨b, hhi⟩)
      have hzb : X.zL[b]'(by wr_omega) = X.flagF X.IsZ ⟨b, hhi⟩ :=
        getElem_eq_of_getD _ (X.getD_zL ⟨b, hhi⟩)
      have hok : X.BrOk b ↔ X.IsBr ⟨b, hhi⟩ ∧ ¬ X.IsZ ⟨b, hhi⟩ :=
        ⟨fun ⟨_, _, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨by wr_omega, hhi, h1, h2⟩⟩
      have hsame : ¬ X.BrOk b → pushes hd0 nx0 (X.leafPush X.N ++ X.brPush b) =
          pushes hd0 nx0 (X.leafPush X.N ++ X.brPush (b + 1)) := fun h => by
        rw [brPush_succ, ite_eq_right_of_eq_false _ _ (eq_false h), List.append_nil]
      by_cases h1 : X.IsBr ⟨b, hhi⟩
      · have hc1 : 0 < X.brL[b]'(by wr_omega) := by rw [hbb]; exact X.flagF_pos.mpr h1
        by_cases h2 : X.IsZ ⟨b, hhi⟩
        · have hc2 : ¬ X.zL[b]'(by wr_omega) = 0 := by
            rw [hzb]; exact fun h => (X.flagF_eq_zero.mp h) h2
          have hs := hsame (fun h => (hok.mp h).2 h2)
          have hs1 := congrArg Prod.fst hs
          have hs2 := congrArg Prod.snd hs
          clear hsame hok hbb hzb hs
          sep_run
        · have hc2 : X.zL[b]'(by wr_omega) = 0 := by rw [hzb]; exact X.flagF_eq_zero.mpr h2
          have hpk : X.par.getD b 0 < X.D.k := X.hR.par_lt ⟨b, hhi⟩
          have hpb : X.par[b]'(by wr_omega) = X.par.getD b 0 := getElem_eq_of_getD _ rfl
          have hnb : X.nbL[X.par[b]'(by wr_omega)]'(by wr_omega) = X.nbL.getD (X.par.getD b 0) 0 :=
            getElem_eq_of_getD _ (by rw [hpb])
          have hnk : X.nbL.getD (X.par.getD b 0) 0 ≤ X.D.k := by
            have := X.nbVal_le (X.hR.parFin ⟨b, hhi⟩)
            rwa [← X.getD_nbL (X.hR.parFin ⟨b, hhi⟩)] at this
          have hq : pushes hd0 nx0 (X.leafPush X.N ++ X.brPush (b + 1)) =
              ((pushes hd0 nx0 (X.leafPush X.N ++ X.brPush b)).1.set
                  (X.nbL.getD (X.par.getD b 0) 0) (X.N + b + 1),
                (pushes hd0 nx0 (X.leafPush X.N ++ X.brPush b)).2.set (X.N + b + 1)
                  ((pushes hd0 nx0 (X.leafPush X.N ++ X.brPush b)).1.getD
                    (X.nbL.getD (X.par.getD b 0) 0) 0)) := by
            rw [brPush_succ, ite_eq_left_of_eq_true _ _ (eq_true (hok.mpr ⟨h1, h2⟩)), ← List.append_assoc,
              pushes_append]; rfl
          have hq1 : (pushes hd0 nx0 (X.leafPush X.N ++ X.brPush b)).1.set
              (X.nbL[X.par[b]'(by wr_omega)]'(by wr_omega)) (X.N + b + 1) =
              (pushes hd0 nx0 (X.leafPush X.N ++ X.brPush (b + 1))).1 := by rw [hq, hnb]
          have hr : (pushes hd0 nx0 (X.leafPush X.N ++ X.brPush b)).1[X.nbL[X.par[b]'(by
                wr_omega)]'(by wr_omega)]'(by rw [hnb, hQ1]; wr_omega) =
              (pushes hd0 nx0 (X.leafPush X.N ++ X.brPush b)).1.getD
                (X.nbL.getD (X.par.getD b 0) 0) 0 := getElem_eq_of_getD _ (by rw [hnb])
          have hq2 : (pushes hd0 nx0 (X.leafPush X.N ++ X.brPush b)).2.set (X.N + b + 1)
              ((pushes hd0 nx0 (X.leafPush X.N ++ X.brPush b)).1[X.nbL[X.par[b]'(by wr_omega)]'(by
                wr_omega)]'(by rw [hnb, hQ1]; wr_omega)) =
              (pushes hd0 nx0 (X.leafPush X.N ++ X.brPush (b + 1))).2 := by
            rw [hr, hq]
          have hq3 : X.nbL[X.par[b]'(by wr_omega)]'(by wr_omega) ≤ X.D.k := by rw [hnb]; exact hnk
          clear hq hr hsame hok hbb hzb
          sep_run
      · have hc1 : ¬ 0 < X.brL[b]'(by wr_omega) := by
          rw [hbb]; have := X.flagF_eq_zero.mpr h1; wr_omega
        have hs := hsame (fun h => h1 (hok.mp h).1)
        have hs1 := congrArg Prod.fst hs
        have hs2 := congrArg Prod.snd hs
        clear hsame hok hbb hzb hs
        sep_run
    · have hb1 : (pushes hd0 nx0 (X.leafPush X.N ++ X.brPush X.D.k)).1 = X.bk.1 := by
        rw [hhd0, hnx0]; rfl
      have hb2 : (pushes hd0 nx0 (X.leafPush X.N ++ X.brPush X.D.k)).2 = X.bk.2 := by
        rw [hhd0, hnx0]; rfl
      sep_run

/-! ## Copying one bucket -/

wram_def tdsCopy (hdP, nxP, arP, cP, b) {
  s := mem[hdP + b]
  len := 0
  while 0 < s {
    mem[cP + len] := mem[arP + s - 1]
    len := len + 1
    s := mem[nxP + s]
  }
  return len
}

/-- `tdsCopy` makes no random choice. -/
theorem tdsCopy_noRand : tdsCopy.NoRand := by
  wram_no_rand

/-- Input of `tdsCopy`: the heads, the links, the arena edge of each place, the buffer, the slots
of bucket `b`, and the bound on the slots. -/
structure CopyIn where
  hd : List ℕ
  nx : List ℕ
  ar : List ℕ
  buf : List ℕ
  slots : List ℕ
  b : ℕ
  cap : ℕ

/-- The arena edges of the slots: slot `s` stands for place `s - 1`. -/
@[expose] def copyVals (ar slots : List ℕ) : List ℕ := slots.map fun s => ar.getD (s - 1) 0

/-- `tdsCopy` copies into the buffer the arena edges of the slots of bucket `b`, in list order,
and returns their number. -/
@[expose] def tdsCopySpec (w : ℕ) : Spec CopyIn where
  pre := fun x args => ⨆ (hdP : ℕ) (nxP : ℕ) (arP : ℕ) (cP : ℕ),
    ⌜args = [hdP, nxP, arP, cP, x.b] ∧ ValidSLL (x.hd.getD x.b 0) x.nx x.cap x.slots ∧
      x.b < x.hd.length ∧ x.cap ≤ x.nx.length ∧ (∀ s ∈ x.slots, s ≤ x.ar.length) ∧
      x.slots.length ≤ x.buf.length ∧ x.buf.length < 2 ^ w ∧ arP + x.ar.length < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list hdP x.hd * Assn.list nxP x.nx * Assn.list arP x.ar * Assn.list cP x.buf
  post := fun x args r => ⨆ (hdP : ℕ) (nxP : ℕ) (arP : ℕ) (cP : ℕ),
    ⌜args = [hdP, nxP, arP, cP, x.b] ∧ r = x.slots.length⌝ *
    Assn.list hdP x.hd * Assn.list nxP x.nx * Assn.list arP x.ar *
    Assn.list cP (copyVals x.ar x.slots ++ x.buf.drop x.slots.length)

private lemma set_copyVals {ar done buf : List ℕ} {s : ℕ} (h : done.length < buf.length) :
    (copyVals ar done ++ buf.drop done.length).set done.length (ar.getD (s - 1) 0) =
      copyVals ar (done ++ [s]) ++ buf.drop (done.length + 1) := by
  have hl : (copyVals ar done).length = done.length := by simp [copyVals]
  rw [← hl, List.set_append_right _ _ (le_refl _), Nat.sub_self, hl]
  obtain ⟨y, ys, hy⟩ : ∃ y ys, buf.drop done.length = y :: ys := by
    cases h' : buf.drop done.length with
    | nil => simp at h'; wr_omega
    | cons y ys => exact ⟨y, ys, rfl⟩
  have hys : buf.drop (done.length + 1) = ys := by
    rw [← List.drop_drop, hy]; rfl
  rw [hy, hys]
  simp [copyVals]

theorem tdsCopy_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some tdsCopy) :
    Meets w p f ((tdsCopySpec w).withCost fun x _ => 40 * x.slots.length + 30) := by
  sep_enter x with hsll hb hcap har hbuf hw hwa hw1
  sep_step
  sep_step
  have hsll' : ValidSLL (x.slots.headD 0) x.nx x.cap x.slots := hsll.head_eq ▸ hsll
  have hh : x.hd[x.b]'hb = x.slots.headD 0 := by
    rw [← List.getD_eq_getElem _ 0]; exact hsll.head_eq
  sep_while (fun (q : List ℕ × List ℕ) =>
      (⟨[hdP, nxP, arP, cP, x.b, q.2.headD 0, q.1.length],
        x.slots = q.1 ++ q.2 ∧ ValidSLL (q.2.headD 0) x.nx x.cap q.2,
        30 * q.2.length + 10,
        [Assn.list hdP x.hd, Assn.list nxP x.nx, Assn.list arP x.ar,
          Assn.list cP (copyVals x.ar q.1 ++ x.buf.drop q.1.length)]⟩ : SInv))
    (fun q => q.2.length) from ([], x.slots) with ⟨done, rem⟩
  · cases rem with
    | nil => simp at hcond
    | cons s rest =>
      dsimp only [List.headD] at *
      obtain ⟨hsplit, hsl⟩ := And.intro hinv hinv_1
      have hs_b := hsl.bounds s List.mem_cons_self
      have hs_in : s ∈ x.slots := by rw [hsplit]; simp
      have hs_ar := har s hs_in
      have hlen0 : x.slots.length = done.length + rest.length + 1 := by
        rw [hsplit]; simp; wr_omega
      have hnx : s < x.nx.length := by wr_omega
      have htail : ValidSLL (x.nx.getD s 0) x.nx x.cap rest := hsl.tail
      have htail' : ValidSLL (rest.headD 0) x.nx x.cap rest := htail.head_eq ▸ htail
      have har_g : x.ar[s - 1]'(by wr_omega) = x.ar.getD (s - 1) 0 := getElem_eq_of_getD _ rfl
      have hnx_g : x.nx[s]'hnx = rest.headD 0 := by
        rw [← List.getD_eq_getElem _ 0]; exact htail.head_eq
      have hset := set_copyVals (ar := x.ar) (done := done) (buf := x.buf) (s := s) (by wr_omega)
      have hcl : (copyVals x.ar done ++ x.buf.drop done.length).length = x.buf.length := by
        simp [copyVals]; wr_omega
      have hset' : (copyVals x.ar done ++ x.buf.drop done.length).set done.length
          (x.ar[s - 1]'(by wr_omega)) = copyVals x.ar (done ++ [s]) ++ x.buf.drop (done ++ [s]).length := by
        rw [har_g, List.length_append, List.length_singleton]; exact hset
      clear hset
      sep_step
      sep_step
      sep_step
      sep_exists (done ++ [s], rest)
  · obtain ⟨hsplit, hsl⟩ := And.intro hinv hinv_1
    have hnil : rem = [] := by
      cases rem with
      | nil => rfl
      | cons s _ =>
        have h1 := (hsl.bounds s List.mem_cons_self).1
        simp at hcond; wr_omega
    subst hnil
    have hdone : done = x.slots := by simpa using hsplit.symm
    subst hdone
    sep_run

end MinorDecomp

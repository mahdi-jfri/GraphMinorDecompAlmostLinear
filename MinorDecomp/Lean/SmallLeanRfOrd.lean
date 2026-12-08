module

public import MinorDecomp.Lean.SmallLeanRfPar
import MinorDecomp.Wram.FastArithHook

/-!
# The kept nodes and their order, as programs (Lemma 15.13)

The refinement of Korhonen's Lemma 15.13 keeps the nodes of the
pre-refinement whose bags do not lie in `S`, and the node `r`. The result lists them by depth
(`RfData.ord`), so that every node comes after its parent.

* `rfKeptAll` writes the marks of the kept nodes (`RfData.keptL`).
* `rfOrdLayer` appends the kept nodes of one depth, and `rfOrd` runs it for all depths. They write
  `ord` at `od` and the position of each kept node in `ord` at `ps` (`RfData.posL`).
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- A list of length `N` with `l` first and zeros after it. -/
def rfPad (l : List ℕ) (N : ℕ) : List ℕ := l ++ List.replicate (N - l.length) 0

@[simp] lemma length_rfPad {l : List ℕ} {N : ℕ} (h : l.length ≤ N) : (rfPad l N).length = N := by
  simp [rfPad]; wr_omega

/-- Writing the next entry of a padded list. -/
lemma rfPad_set {l : List ℕ} {N : ℕ} (h : l.length < N) (a : ℕ) :
    (rfPad l N).set l.length a = rfPad (l ++ [a]) N := by
  unfold rfPad
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self,
    show N - l.length = (N - (l ++ [a]).length) + 1 by simp; wr_omega, List.replicate_succ]
  simp

/-- The positions in `l` of the nodes below `N`, and `0` for the nodes not in `l`. -/
def rfPos (l : List ℕ) (N : ℕ) : List ℕ :=
  (List.range N).map fun v => if v ∈ l then l.idxOf v else 0

@[simp] lemma length_rfPos (l : List ℕ) (N : ℕ) : (rfPos l N).length = N := by simp [rfPos]

lemma rfPos_nil (N : ℕ) : rfPos [] N = List.replicate N 0 := by
  simp [rfPos, List.map_const']

/-- Writing the position of a new last entry. -/
lemma rfPos_set {l : List ℕ} {N i : ℕ} (hi : i ∉ l) :
    (rfPos l N).set i l.length = rfPos (l ++ [i]) N := by
  apply List.ext_getElem (by simp)
  intro v h1 h2
  simp only [List.getElem_set, rfPos, List.getElem_map, List.getElem_range, List.mem_append,
    List.mem_singleton]
  by_cases hv : i = v
  · subst hv
    simp [hi, List.idxOf_append_of_notMem hi]
  · simp only [hv, ↓reduceIte, Ne.symm hv, or_false]
    split_ifs with h
    · rw [List.idxOf_append_of_mem h]
    · rfl

namespace RfData

variable (x : RfData)

open Classical in
/-- The kept nodes of depth `d'` for all `d' < d`, then the kept nodes `j < i` of depth `d`. -/
noncomputable def ordPre (d i : ℕ) : List ℕ :=
  (List.range d).flatMap (fun d' =>
    (List.range (x.D.k + x.D.k + 1)).filter fun j => x.Kept j ∧ x.depth j = d') ++
  (List.range i).filter fun j => x.Kept j ∧ x.depth j = d

lemma ordPre_full : x.ordPre (x.D.k + 1) 0 = x.ord := by
  simp [ordPre, ord]

lemma ordPre_next (d : ℕ) : x.ordPre d (x.D.k + x.D.k + 1) = x.ordPre (d + 1) 0 := by
  simp [ordPre, List.range_succ, List.flatMap_append]

open Classical in
lemma ordPre_succ (d i : ℕ) : x.ordPre d (i + 1) =
    x.ordPre d i ++ if x.Kept i ∧ x.depth i = d then [i] else [] := by
  simp only [ordPre, List.range_succ, List.filter_append, List.append_assoc]
  congr 2
  simp only [List.filter_cons, List.filter_nil]
  split_ifs <;> simp_all

lemma mem_ordPre {d i j : ℕ} : j ∈ x.ordPre d i ↔ x.Kept j ∧
    ((x.depth j < d ∧ j < x.D.k + x.D.k + 1) ∨ (x.depth j = d ∧ j < i)) := by
  simp only [ordPre, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro (⟨d', hd', hj, hk, rfl⟩ | ⟨hj, hk, rfl⟩)
    · exact ⟨hk, Or.inl ⟨hd', hj⟩⟩
    · exact ⟨hk, Or.inr ⟨rfl, hj⟩⟩
  · rintro ⟨hk, ⟨hd, hj⟩ | ⟨hd, hj⟩⟩
    · exact Or.inl ⟨_, hd, hj, hk, rfl⟩
    · exact Or.inr ⟨hj, hk, hd⟩

lemma not_mem_ordPre {d i : ℕ} (hd : x.depth i = d) : i ∉ x.ordPre d i := by
  rw [mem_ordPre]; wr_omega

lemma ordPre_nodup (d i : ℕ) : (x.ordPre d i).Nodup := by
  classical
  induction d generalizing i with
  | zero =>
    induction i with
    | zero => simp [ordPre]
    | succ i ih =>
      rw [ordPre_succ]
      split_ifs with h
      · exact List.nodup_append.mpr ⟨ih, List.nodup_singleton _, fun a ha b hb => by
          rw [List.mem_singleton] at hb; subst hb
          rintro rfl; exact x.not_mem_ordPre h.2 ha⟩
      · simpa using ih
  | succ d ihd =>
    induction i with
    | zero => rw [← ordPre_next]; exact ihd _
    | succ i ih =>
      rw [ordPre_succ]
      split_ifs with h
      · exact List.nodup_append.mpr ⟨ih, List.nodup_singleton _, fun a ha b hb => by
          rw [List.mem_singleton] at hb; subst hb
          rintro rfl; exact x.not_mem_ordPre h.2 ha⟩
      · simpa using ih

/-- The kept nodes are nodes of the pre-refinement: beyond `2K` every bag is `S`. -/
lemma kept_lt {j : ℕ} (h : x.Kept j) : j < x.D.k + x.D.k + 1 := by
  by_contra hj
  rcases h with h | h
  · wr_omega
  · apply h
    have e : x.bag' j = x.S := by
      unfold bag'; simp only [show ¬ j < x.D.k by wr_omega, show ¬ j < x.D.k + x.D.k by wr_omega,
        ↓reduceDIte]
    rw [e]

lemma length_ordPre_le (d i : ℕ) : (x.ordPre d i).length ≤ x.D.k + x.D.k + 1 := by
  classical
  have h1 := List.toFinset_card_of_nodup (x.ordPre_nodup d i)
  have h2 : (x.ordPre d i).toFinset ⊆ Finset.range (x.D.k + x.D.k + 1) := by
    intro j hj
    rw [List.mem_toFinset, mem_ordPre] at hj
    exact Finset.mem_range.mpr (x.kept_lt hj.1)
  have := Finset.card_le_card h2
  simp only [Finset.card_range] at this
  wr_omega

end RfData

/-! ## The marks of the kept nodes -/

/-- `rfKeptAll` writes the marks of the kept nodes at `kp`. -/
wram_def rfKeptAll (kq : ℕ) (bm, dm, n, K, t1, t2, m1, m2, kp) {
  for i in 0 .. K + K + 1 {
    r := kq(bm, dm, n, K, t1, t2, m1, m2, i)
    mem[kp + i] := r
    r := 0
  }
  return 0
}

/-- The spec of `rfKeptAll` on `x`. -/
def rfKeptAllSpec (w : ℕ) : Spec RfData where
  pre := fun x args => ⨆ (bm : ℕ) (dm : ℕ) (m1 : ℕ) (m2 : ℕ) (kp : ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.t₁, x.t₂, m1, m2, kp] ∧ RfWords w x.G.n x.D.k ∧
      x.G.IsSeparation x.C₁ x.C₂⌝ *
      Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.list m1 (wsMarks x.G.n x.C₁) *
      Assn.list m2 (wsMarks x.G.n x.C₂) * Assn.list kp (List.replicate (x.D.k + x.D.k + 1) 0)
  post := fun x args _ => ⨆ (bm : ℕ) (dm : ℕ) (m1 : ℕ) (m2 : ℕ) (kp : ℕ),
    ⌜args = [bm, dm, x.G.n, x.D.k, x.t₁, x.t₂, m1, m2, kp]⌝ *
      Assn.list bm (x.D.slBM x.G.n) * Assn.list dm x.D.slDM * Assn.list m1 (wsMarks x.G.n x.C₁) *
      Assn.list m2 (wsMarks x.G.n x.C₂) * Assn.list kp x.keptL

/-- The marks of the nodes before `i`, then zeros. -/
noncomputable def RfData.keptPre (x : RfData) (i : ℕ) : List ℕ :=
  rfPad ((List.range i).map fun j => if x.Kept j then 1 else 0) (x.D.k + x.D.k + 1)

theorem rfKeptAll_meets {w : ℕ} {p : Program} {f kq : ℕ} (hp : p.procs[f]? = some (rfKeptAll kq))
    (hkq : Meets w p kq ((rfKeepSpec w).withCost fun x _ => x.1.G.n * (60 * x.1.D.k + 200) + 40)) :
    Meets w p f ((rfKeptAllSpec w).withCost fun x _ =>
      (x.D.k + x.D.k + 1) * (x.G.n * (60 * x.D.k + 200) + 80) + 30) := by
  classical
  sep_enter x with hwd hsep
  have hfit := hwd.2
  obtain ⟨W, hW⟩ : ∃ W, x.G.n * (60 * x.D.k + 200) = W := ⟨_, rfl⟩
  rw [hW]
  sep_apply (show Assn.list kp (List.replicate (x.D.k + x.D.k + 1) 0) =
    Assn.list kp (x.keptPre 0) by simp [RfData.keptPre, rfPad])
  sep_for fun i => ⟨[bm, dm, x.G.n, x.D.k, x.t₁, x.t₂, m1, m2, kp, i, 0],
    i ≤ x.D.k + x.D.k + 1, (W + 60) * (x.D.k + x.D.k + 1 - i) + 10,
    [Assn.list bm (x.D.slBM x.G.n), Assn.list dm x.D.slDM, Assn.list m1 (wsMarks x.G.n x.C₁),
      Assn.list m2 (wsMarks x.G.n x.C₂), Assn.list kp (x.keptPre i)]⟩
  · have h1 : (W + 60) * (x.D.k + x.D.k + 1 - i) = (W + 60) * (x.D.k + x.D.k + 1 - (i + 1)) +
        (W + 60) := by
      rw [show x.D.k + x.D.k + 1 - i = x.D.k + x.D.k + 1 - (i + 1) + 1 by wr_omega, Nat.mul_add,
        Nat.mul_one]
    have hl : i < (x.keptPre i).length := by
      unfold RfData.keptPre; rw [length_rfPad (by simp; wr_omega)]; exact hhi
    have e : (x.keptPre i).set i (if x.Kept i then 1 else 0) = x.keptPre (i + 1) := by
      unfold RfData.keptPre
      have := rfPad_set (l := (List.range i).map fun j => if x.Kept j then 1 else 0)
        (N := x.D.k + x.D.k + 1) (by simp; wr_omega) (if x.Kept i then 1 else 0)
      simp only [List.length_map, List.length_range] at this
      rw [this, List.range_succ, List.map_append, List.map_singleton]
    sep_step from ((x, i) : RfData × ℕ)
    subst hr
    sep_step
    rw [e]
    sep_run
    rw [hW]
    push_cast
    ring_nf
    wr_omega
  · have e : x.keptPre (x.D.k + x.D.k + 1) = x.keptL := by
      simp [RfData.keptPre, rfPad, RfData.keptL]
    rw [e]
    sep_run

/-! ## The order of the kept nodes -/

/-- `rfOrdLayer` appends the kept nodes of depth `d` to the list at `od`, and writes their
positions at `ps`. It returns the new length. -/
wram_def rfOrdLayer (dp : ℕ) (dm, K, t1, t2, kp, od, ps, d, len) {
  for i in 0 .. K + K + 1 {
    if mem[kp + i] == 1 {
      e := dp(dm, K, t1, t2, i)
      if e == d {
        mem[od + len] := i
        mem[ps + i] := len
        len := len + 1
      }
    }
    e := 0
  }
  return len
}

/-- The spec of `rfOrdLayer` on `(x, d)`. -/
def rfOrdLayerSpec (w : ℕ) : Spec (RfData × ℕ) where
  pre := fun (x, d) args => ⨆ (dm : ℕ) (kp : ℕ) (od : ℕ) (ps : ℕ),
    ⌜args = [dm, x.D.k, x.t₁, x.t₂, kp, od, ps, d, (x.ordPre d 0).length] ∧
      RfWords w x.G.n x.D.k ∧ d ≤ x.D.k⌝ *
      Assn.list dm x.D.slDM * Assn.list kp x.keptL *
      Assn.list od (rfPad (x.ordPre d 0) (x.D.k + x.D.k + 1)) *
      Assn.list ps (rfPos (x.ordPre d 0) (x.D.k + x.D.k + 1))
  post := fun (x, d) args r => ⨆ (dm : ℕ) (kp : ℕ) (od : ℕ) (ps : ℕ),
    ⌜args = [dm, x.D.k, x.t₁, x.t₂, kp, od, ps, d, (x.ordPre d 0).length] ∧
      r = (x.ordPre (d + 1) 0).length⌝ *
      Assn.list dm x.D.slDM * Assn.list kp x.keptL *
      Assn.list od (rfPad (x.ordPre (d + 1) 0) (x.D.k + x.D.k + 1)) *
      Assn.list ps (rfPos (x.ordPre (d + 1) 0) (x.D.k + x.D.k + 1))

theorem rfOrdLayer_meets {w : ℕ} {p : Program} {f dp : ℕ}
    (hp : p.procs[f]? = some (rfOrdLayer dp))
    (hdp : Meets w p dp ((rfDepthSpec w).withCost fun _ _ => 40)) :
    Meets w p f ((rfOrdLayerSpec w).withCost fun x _ => 120 * (x.1.D.k + x.1.D.k + 1) + 30) := by
  classical
  sep_enter ⟨x, d⟩ with hwd hd
  have hfit := hwd.2
  sep_for fun i => ⟨[dm, x.D.k, x.t₁, x.t₂, kp, od, ps, d, (x.ordPre d i).length, i, 0],
    i ≤ x.D.k + x.D.k + 1, 100 * (x.D.k + x.D.k + 1 - i) + 10,
    [Assn.list dm x.D.slDM, Assn.list kp x.keptL,
      Assn.list od (rfPad (x.ordPre d i) (x.D.k + x.D.k + 1)),
      Assn.list ps (rfPos (x.ordPre d i) (x.D.k + x.D.k + 1))]⟩
  · have hl : i < x.keptL.length := by rw [RfData.length_keptL]; exact hhi
    have ek := x.getElem_keptL hl
    have hs := x.ordPre_succ d i
    have hle := x.length_ordPre_le d (i + 1)
    have hle' := x.length_ordPre_le d i
    sep_step
    · rw [ek, ite_one_eq_one] at hcond
      sep_step
      sep_step from ((x, i) : RfData × ℕ)
      sep_step
      · have hin : i ∉ x.ordPre d i := x.not_mem_ordPre hcond_1
        simp only [hcond, hcond_1, and_self, ↓reduceIte] at hs
        have hlen : (x.ordPre d i).length < x.D.k + x.D.k + 1 := by
          rw [hs, List.length_append, List.length_singleton] at hle; wr_omega
        have hlod : (x.ordPre d i).length < (rfPad (x.ordPre d i) (x.D.k + x.D.k + 1)).length := by
          rw [length_rfPad hle']; exact hlen
        have hlps : i < (rfPos (x.ordPre d i) (x.D.k + x.D.k + 1)).length := by
          rw [length_rfPos]; exact hhi
        have hod := rfPad_set hlen i
        have hps := rfPos_set (N := x.D.k + x.D.k + 1) hin
        rw [← hs] at hod hps
        have hl2 : (x.ordPre d (i + 1)).length = (x.ordPre d i).length + 1 := by
          rw [hs, List.length_append, List.length_singleton]
        sep_step
        sep_step
        sep_step
        rw [hod]
        sep_step
        rw [hps]
        sep_run
      · simp only [show ¬ (x.Kept i ∧ x.depth i = d) from fun h => hcond_1 h.2, ↓reduceIte,
          List.append_nil] at hs
        rw [hs]
        sep_step
        sep_run
    · rw [ek, Ne, ite_one_eq_one] at hcond
      simp only [show ¬ (x.Kept i ∧ x.depth i = d) from fun h => hcond h.1, ↓reduceIte,
        List.append_nil] at hs
      rw [hs]
      sep_step
      sep_run
  · rw [x.ordPre_next]
    sep_run

/-- `rfOrd` writes the kept nodes in the order `ord` at `od`, and their positions at `ps`. It
returns `|ord|`. -/
wram_def rfOrd (ly : ℕ) (dm, K, t1, t2, kp, od, ps) {
  len := 0
  for d in 0 .. K + 1 {
    len := ly(dm, K, t1, t2, kp, od, ps, d, len)
    z := 0
  }
  return len
}

/-- The spec of `rfOrd` on `x`. -/
def rfOrdSpec (w : ℕ) : Spec RfData where
  pre := fun x args => ⨆ (dm : ℕ) (kp : ℕ) (od : ℕ) (ps : ℕ),
    ⌜args = [dm, x.D.k, x.t₁, x.t₂, kp, od, ps] ∧ RfWords w x.G.n x.D.k⌝ *
      Assn.list dm x.D.slDM * Assn.list kp x.keptL *
      Assn.list od (List.replicate (x.D.k + x.D.k + 1) 0) *
      Assn.list ps (List.replicate (x.D.k + x.D.k + 1) 0)
  post := fun x args r => ⨆ (dm : ℕ) (kp : ℕ) (od : ℕ) (ps : ℕ),
    ⌜args = [dm, x.D.k, x.t₁, x.t₂, kp, od, ps] ∧ r = x.ord.length⌝ *
      Assn.list dm x.D.slDM * Assn.list kp x.keptL *
      Assn.list od (rfPad x.ord (x.D.k + x.D.k + 1)) *
      Assn.list ps (rfPos x.ord (x.D.k + x.D.k + 1))

theorem rfOrd_meets {w : ℕ} {p : Program} {f ly : ℕ} (hp : p.procs[f]? = some (rfOrd ly))
    (hly : Meets w p ly ((rfOrdLayerSpec w).withCost fun x _ =>
      120 * (x.1.D.k + x.1.D.k + 1) + 30)) :
    Meets w p f ((rfOrdSpec w).withCost fun x _ =>
      (x.D.k + 1) * (120 * (x.D.k + x.D.k + 1) + 70) + 30) := by
  sep_enter x with hwd
  have hfit := hwd.2
  obtain ⟨W, hW⟩ : ∃ W, 120 * (x.D.k + x.D.k + 1) = W := ⟨_, rfl⟩
  rw [hW]
  have h0 : x.ordPre 0 0 = [] := by simp [RfData.ordPre]
  sep_apply (show Assn.list od (List.replicate (x.D.k + x.D.k + 1) 0) =
    Assn.list od (rfPad (x.ordPre 0 0) (x.D.k + x.D.k + 1)) by simp [h0, rfPad])
  sep_apply (show Assn.list ps (List.replicate (x.D.k + x.D.k + 1) 0) =
    Assn.list ps (rfPos (x.ordPre 0 0) (x.D.k + x.D.k + 1)) by rw [h0, rfPos_nil])
  sep_step
  sep_for fun d => ⟨[dm, x.D.k, x.t₁, x.t₂, kp, od, ps, (x.ordPre d 0).length, d, 0],
    d ≤ x.D.k + 1, (W + 50) * (x.D.k + 1 - d) + 10,
    [Assn.list dm x.D.slDM, Assn.list kp x.keptL,
      Assn.list od (rfPad (x.ordPre d 0) (x.D.k + x.D.k + 1)),
      Assn.list ps (rfPos (x.ordPre d 0) (x.D.k + x.D.k + 1))]⟩
  · have hle := x.length_ordPre_le (d + 1) 0
    sep_step from ((x, d) : RfData × ℕ)
    subst hlen
    sep_step
  · rw [x.ordPre_full]
    sep_run

end MinorDecomp

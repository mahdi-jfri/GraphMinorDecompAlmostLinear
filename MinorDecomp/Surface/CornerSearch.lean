module

public import MinorDecomp.Surface.PasteOne
import MinorDecomp.Wram.FastArithHook

/-!
# Finding the terminals around a face

To draw the boundary cycle (Lemma 10.1, of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)), the program must find
corners of a face at which the terminals `ω` appear in order. A terminal may appear at several
corners, so the first corner of `ω[0]` may be a bad start. The program reads the labels around the
face twice in a row, and keeps, for each `k`, the latest start of a run that has seen
`ω[0], …, ω[k]` in order (`surfScan`). When it sees `ω[|ω| - 1]` less than one turn after the latest
start of a run of all of `ω`, it has found the corners (`SurfFound`). The run is kept as a chain of
links back to the previous corner (`surfChain`).

* `surfScanInv`: what the scan knows after `t` steps.
* `surfFound_of_match`: a run of all of `ω` within one turn is found.
* `isRimCorners_of_surfFound`: what is found names corners for the boundary cycle.
* `surfFound_of_appearsAround`: when `ω` appears around the face, one of the two directions
  around it finds the corners within two turns.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Runs of keys -/

/-- `P` is a run of the keys `1, 2, …, P.length` in the sequence `κ`: increasing positions with
`κ P[i] = i + 1`. -/
def SurfMatch (κ : ℕ → ℕ) (P : List ℕ) : Prop :=
  P.Pairwise (· < ·) ∧ ∀ i (h : i < P.length), κ P[i] = i + 1

/-- The state of the scan. `best k` is `t₀ + 1` for the latest start `t₀` of a run of the keys
`1, …, k + 1` seen so far, or `0` when there is none. `ends k` is the last position of that run,
and `par p` is the position before `p` in the run that ends at `p`. -/
structure SurfScan where
  /-- The latest start of a run of each length, plus one. -/
  best : ℕ → ℕ
  /-- The last position of that run. -/
  ends : ℕ → ℕ
  /-- The previous position in the run that ends at a position. -/
  par : ℕ → ℕ

/-- One step of the scan, at position `t` with key `κ t`. -/
def surfScanStep (κ : ℕ → ℕ) (S : SurfScan) (t : ℕ) : SurfScan :=
  if κ t = 0 then S
  else if κ t = 1 then ⟨Function.update S.best 0 (t + 1), Function.update S.ends 0 t, S.par⟩
  else if S.best (κ t - 2) = 0 then S
  else ⟨Function.update S.best (κ t - 1) (S.best (κ t - 2)),
    Function.update S.ends (κ t - 1) t, Function.update S.par t (S.ends (κ t - 2))⟩

/-- The state of the scan after the positions below `t`. -/
def surfScan (κ : ℕ → ℕ) : ℕ → SurfScan
  | 0 => ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩
  | t + 1 => surfScanStep κ (surfScan κ t) t

/-- The `k + 1` positions of the run that ends at `e`, read back through `par`. -/
def surfChain (par : ℕ → ℕ) (e : ℕ) : ℕ → List ℕ
  | 0 => [e]
  | k + 1 => surfChain par (par e) k ++ [e]

/-- The scan finds a run of all `m` keys at position `t`: the key of `t` is `m`, and the latest
start of a run of all keys that ends at `t` is less than `L` positions before `t`. -/
def SurfFound (κ : ℕ → ℕ) (m L t : ℕ) : Prop :=
  κ t = m ∧ (surfScan κ (t + 1)).best (m - 1) ≠ 0 ∧
    t + 1 < (surfScan κ (t + 1)).best (m - 1) + L

theorem surfChain_length (par : ℕ → ℕ) (e k : ℕ) : (surfChain par e k).length = k + 1 := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih => simp [surfChain, ih]

theorem mem_surfChain (par : ℕ → ℕ) (e k : ℕ) : e ∈ surfChain par e k := by
  cases k <;> simp [surfChain]

theorem surfChain_getElem_last (par : ℕ → ℕ) (e k : ℕ) :
    (surfChain par e k)[k]'(by rw [surfChain_length]; omega) = e := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [surfChain]
    rw [List.getElem_append_right (by rw [surfChain_length])]
    simp [surfChain_length]

/-- The chain reads `par` only at its positions after the first. -/
theorem surfChain_congr {par par' : ℕ → ℕ} {t : ℕ} (h : ∀ q < t, par' q = par q) :
    ∀ k e, e < t → (surfChain par e k).Pairwise (· < ·) → surfChain par' e k = surfChain par e k
  | 0, _, _, _ => rfl
  | k + 1, e, he, hP => by
    simp only [surfChain] at hP ⊢
    rw [List.pairwise_append] at hP
    have hpe : par e < e := hP.2.2 _ (mem_surfChain par (par e) k) e (by simp)
    rw [h e he, surfChain_congr h k (par e) (by omega) hP.1]

/-- A run of `k + 2` keys without its last position is a run of `k + 1` keys. -/
theorem SurfMatch.dropLast {κ : ℕ → ℕ} {P : List ℕ} (hP : SurfMatch κ P) :
    SurfMatch κ P.dropLast := by
  refine ⟨hP.1.sublist (List.dropLast_sublist P), fun i hi => ?_⟩
  rw [List.getElem_dropLast]
  exact hP.2 i _

/-! ## What the scan knows -/

/-- What the scan knows after the positions below `t`, for runs of `k + 1` keys: when `best k` is
`0` there is no such run before `t`; otherwise the chain from `ends k` is such a run, it starts at
`best k - 1`, it ends before `t`, and every such run before `t` starts no later. -/
def SurfScanInv (κ : ℕ → ℕ) (S : SurfScan) (t : ℕ) : Prop :=
  ∀ k, (S.best k = 0 → ∀ P, SurfMatch κ P → ∀ h : P.length = k + 1, ¬ P[k] < t) ∧
    (S.best k ≠ 0 →
      SurfMatch κ (surfChain S.par (S.ends k) k) ∧
      (surfChain S.par (S.ends k) k)[0]'(by rw [surfChain_length]; omega) = S.best k - 1 ∧
      S.ends k < t ∧
      ∀ P, SurfMatch κ P → ∀ h : P.length = k + 1, P[k] < t → P[0] ≤ S.best k - 1)

/-- A run whose last position is `t` has key `k + 1` at `t`, so it is a run of `κ t` keys. -/
private theorem last_lt_of_ne {κ : ℕ → ℕ} {P : List ℕ} (hP : SurfMatch κ P) {k t : ℕ}
    (h : P.length = k + 1) (hlt : P[k] < t + 1) (hk : κ t ≠ k + 1) : P[k] < t := by
  rcases Nat.lt_or_ge P[k] t with h1 | h1
  · exact h1
  · have heq : P[k] = t := by omega
    exact absurd (heq ▸ hP.2 k (by omega)) hk

/-- A run of `k + 2` keys without its last position is a run of `k + 1` keys, with the same start
and an earlier end. -/
private theorem dropLast_run {κ : ℕ → ℕ} {P : List ℕ} (hP : SurfMatch κ P) {k : ℕ}
    (h : P.length = k + 2) :
    ∃ h' : P.dropLast.length = k + 1, SurfMatch κ P.dropLast ∧
      P.dropLast[k] < P[k + 1] ∧ P.dropLast[0] = P[0] := by
  have h' : P.dropLast.length = k + 1 := by simp [h]
  refine ⟨h', hP.dropLast, ?_, ?_⟩
  · rw [List.getElem_dropLast]
    exact List.pairwise_iff_getElem.mp hP.1 k (k + 1) (by omega) (by omega) (by omega)
  · rw [List.getElem_dropLast]

/-- Every position of an increasing list is at most its last one. -/
private theorem le_last_of_pairwise {Q : List ℕ} (hQ : Q.Pairwise (· < ·)) {k : ℕ}
    (h : Q.length = k + 1) : ∀ x ∈ Q, x ≤ Q[k] := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rcases Nat.lt_or_ge i k with hik | hik
  · exact le_of_lt (List.pairwise_iff_getElem.mp hQ i k hi (by omega) hik)
  · have : i = k := by omega
    subst this; exact le_rfl

/-- A run of `j + 1` keys that ends before `t`, followed by `t` with key `j + 2`, is a run of
`j + 2` keys. -/
private theorem SurfMatch.snoc {κ : ℕ → ℕ} {Q : List ℕ} (hQ : SurfMatch κ Q) {j t : ℕ}
    (h : Q.length = j + 1) (hlt : Q[j] < t) (ht : κ t = j + 2) : SurfMatch κ (Q ++ [t]) := by
  refine ⟨List.pairwise_append.mpr ⟨hQ.1, by simp, fun x hx y hy => ?_⟩, fun i hi => ?_⟩
  · simp only [List.mem_singleton] at hy
    subst hy
    exact lt_of_le_of_lt (le_last_of_pairwise hQ.1 h x hx) hlt
  · simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_ge i Q.length with hiQ | hiQ
    · rw [List.getElem_append_left hiQ]; exact hQ.2 i hiQ
    · rw [List.getElem_append_right hiQ]
      have : i = j + 1 := by omega
      subst this
      simp [h, ht]

theorem surfScanInv_zero (κ : ℕ → ℕ) : SurfScanInv κ (surfScan κ 0) 0 := by
  intro k
  exact ⟨fun _ P _ h hlt => Nat.not_lt_zero _ hlt, fun h => absurd rfl h⟩

/-- A key that is not `k + 1` keeps what the scan knows about runs of `k + 1` keys. -/
private theorem surfScanInv_keep {κ : ℕ → ℕ} {S S' : SurfScan} {t k : ℕ}
    (hI : SurfScanInv κ S t) (hk : κ t ≠ k + 1) (hb : S'.best k = S.best k)
    (he : S'.ends k = S.ends k) (hpar : ∀ q < t, S'.par q = S.par q) :
    (S'.best k = 0 → ∀ P, SurfMatch κ P → ∀ h : P.length = k + 1, ¬ P[k] < t + 1) ∧
    (S'.best k ≠ 0 →
      SurfMatch κ (surfChain S'.par (S'.ends k) k) ∧
      (surfChain S'.par (S'.ends k) k)[0]'(by rw [surfChain_length]; omega) = S'.best k - 1 ∧
      S'.ends k < t + 1 ∧
      ∀ P, SurfMatch κ P → ∀ h : P.length = k + 1, P[k] < t + 1 → P[0] ≤ S'.best k - 1) := by
  obtain ⟨hA, hB⟩ := hI k
  rw [hb, he]
  refine ⟨fun h0 P hP h hlt => hA h0 P hP h (last_lt_of_ne hP h hlt hk), fun h0 => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hB h0
  have hch : surfChain S'.par (S.ends k) k = surfChain S.par (S.ends k) k :=
    surfChain_congr hpar k _ h3 h1.1
  simp only [hch]
  exact ⟨h1, h2, by omega, fun P hP h hlt => h4 P hP h (last_lt_of_ne hP h hlt hk)⟩

theorem surfScanInv_succ (κ : ℕ → ℕ) {t : ℕ} (hI : SurfScanInv κ (surfScan κ t) t) :
    SurfScanInv κ (surfScan κ (t + 1)) (t + 1) := by
  set S := surfScan κ t with hS
  show SurfScanInv κ (surfScanStep κ S t) (t + 1)
  unfold surfScanStep
  by_cases h0 : κ t = 0
  · rw [ite_eq_left h0]
    intro k
    exact surfScanInv_keep hI (by omega) rfl rfl (fun _ _ => rfl)
  rw [ite_eq_right h0]
  by_cases h1 : κ t = 1
  · rw [ite_eq_left h1]
    intro k
    by_cases hk : k = 0
    · subst hk
      refine ⟨fun hb => by simp at hb, fun _ => ?_⟩
      simp only [Function.update_self]
      refine ⟨⟨by simp [surfChain], fun i hi => ?_⟩, by simp [surfChain], by omega,
        fun P hP h hlt => by omega⟩
      have hi0 : i = 0 := by simpa [surfChain] using hi
      subst hi0
      simpa [surfChain] using h1
    · exact surfScanInv_keep hI (by omega) (Function.update_of_ne hk _ _)
        (Function.update_of_ne hk _ _) (fun _ _ => rfl)
  rw [ite_eq_right h1]
  obtain ⟨j, hj⟩ : ∃ j, κ t = j + 2 := ⟨κ t - 2, by omega⟩
  rw [hj, show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega]
  by_cases hb2 : S.best j = 0
  · rw [ite_eq_left hb2]
    intro k
    by_cases hk : k = j + 1
    · subst hk
      have hA := (hI j).1 hb2
      refine ⟨fun _ P hP h hlt => ?_, fun hb => ?_⟩
      · obtain ⟨h', hPd, hlast, _⟩ := dropLast_run hP h
        exact hA _ hPd h' (by omega)
      · obtain ⟨h1', h2', h3', _⟩ := (hI (j + 1)).2 hb
        refine ⟨h1', h2', by omega, fun P hP h hlt => ?_⟩
        obtain ⟨h', hPd, hlast, _⟩ := dropLast_run hP h
        exact (hA _ hPd h' (by omega)).elim
    · exact surfScanInv_keep hI (by omega) rfl rfl (fun _ _ => rfl)
  rw [ite_eq_right hb2]
  have hpar : ∀ q < t, Function.update S.par t (S.ends j) q = S.par q := fun q hq =>
    Function.update_of_ne (by omega) _ _
  intro k
  by_cases hk : k = j + 1
  · subst hk
    obtain ⟨h1', h2', h3', h4'⟩ := (hI j).2 hb2
    simp only [Function.update_self]
    refine ⟨fun hb => absurd hb hb2, fun _ => ?_⟩
    have hch : surfChain (Function.update S.par t (S.ends j)) t (j + 1) =
        surfChain S.par (S.ends j) j ++ [t] := by
      simp only [surfChain, Function.update_self]
      rw [surfChain_congr hpar j _ h3' h1'.1]
    have hlenQ := surfChain_length S.par (S.ends j) j
    have hlastQ := surfChain_getElem_last S.par (S.ends j) j
    simp only [hch]
    refine ⟨SurfMatch.snoc h1' hlenQ (by rw [hlastQ]; exact h3') (by omega), ?_, by omega,
      fun P hP h hlt => ?_⟩
    · rw [List.getElem_append_left (by rw [hlenQ]; omega)]
      exact h2'
    · obtain ⟨h', hPd, hlast, hfirst⟩ := dropLast_run hP h
      rw [← hfirst]
      exact h4' _ hPd h' (by omega)
  · exact surfScanInv_keep hI (by omega) (Function.update_of_ne hk _ _)
      (Function.update_of_ne hk _ _) hpar

theorem surfScanInv_all (κ : ℕ → ℕ) (t : ℕ) : SurfScanInv κ (surfScan κ t) t := by
  induction t with
  | zero => exact surfScanInv_zero κ
  | succ t ih => exact surfScanInv_succ κ ih

/-! ## A run within one turn is found -/

/-- **Completeness of the scan.** A run of all `m` keys whose last position is less than `L`
after its first is found at its last position. -/
theorem surfFound_of_match {κ : ℕ → ℕ} {m L : ℕ} (hm : 0 < m) {P : List ℕ} (hP : SurfMatch κ P)
    (h : P.length = m) (hL : P[m - 1] < P[0] + L) : SurfFound κ m L P[m - 1] := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hL ⊢
  have hκ : κ P[n] = n + 1 := hP.2 n (by omega)
  refine ⟨hκ, ?_⟩
  show (surfScanStep κ (surfScan κ P[n]) P[n]).best n ≠ 0 ∧
    P[n] + 1 < (surfScanStep κ (surfScan κ P[n]) P[n]).best n + L
  unfold surfScanStep
  rw [ite_eq_right (by omega)]
  rcases n with _ | j
  · rw [ite_eq_left (show κ P[0] = 1 from hκ)]
    simp only [Function.update_self]
    omega
  rw [ite_eq_right (show ¬ κ P[j + 1] = 1 by omega), hκ, show j + 1 + 1 - 2 = j by omega,
    show j + 1 + 1 - 1 = j + 1 by omega]
  have hI := surfScanInv_all κ P[j + 1]
  obtain ⟨h', hPd, hlast, hfirst⟩ := dropLast_run hP (k := j) (by omega)
  have hbj : (surfScan κ P[j + 1]).best j ≠ 0 := fun h0 => (hI j).1 h0 _ hPd h' hlast
  rw [ite_eq_right hbj]
  simp only [Function.update_self]
  have hmax := ((hI j).2 hbj).2.2.2 _ hPd h' hlast
  rw [hfirst] at hmax
  exact ⟨hbj, by omega⟩

/-- **Soundness of the scan.** When the scan finds a run of all `m` keys at `t`, the chain from
`ends (m - 1)` is such a run, and it lies within `L` positions. -/
theorem surfFound_chain {κ : ℕ → ℕ} {m L t : ℕ} (hf : SurfFound κ m L t) :
    SurfMatch κ (surfChain (surfScan κ (t + 1)).par ((surfScan κ (t + 1)).ends (m - 1)) (m - 1)) ∧
      (surfChain (surfScan κ (t + 1)).par ((surfScan κ (t + 1)).ends (m - 1)) (m - 1))[m - 1]'
          (by rw [surfChain_length]; omega) <
        (surfChain (surfScan κ (t + 1)).par ((surfScan κ (t + 1)).ends (m - 1)) (m - 1))[0]'
          (by rw [surfChain_length]; omega) + L := by
  obtain ⟨_, hb, hwin⟩ := hf
  obtain ⟨h1, h2, h3, _⟩ := (surfScanInv_all κ (t + 1) (m - 1)).2 hb
  refine ⟨h1, ?_⟩
  rw [surfChain_getElem_last, h2]
  omega

/-! ## Keys of the labels around a face -/

/-- The key of a label word `c` (`labCode`): `j + 1` when `c - 1 = ω[j]`, and `0` when `c = 0` or
`c - 1` is not in `ω`. -/
def surfDictKey (ω : List ℕ) (c : ℕ) : ℕ :=
  if c = 0 then 0 else if c - 1 ∈ ω then ω.idxOf (c - 1) + 1 else 0

/-- The keys of the labels around the face of `x`, in the direction of `x`. -/
noncomputable def surfKey (M : NodeMap) (x : Fin M.F) (ω : List ℕ) (t : ℕ) : ℕ :=
  surfDictKey ω (labCode (M.lab (M.faceStep^[t] x)))

theorem surfDictKey_labCode {ω : List ℕ} (hnd : ω.Nodup) {o : Option ℕ} {j : ℕ}
    (hj : j < ω.length) : surfDictKey ω (labCode o) = j + 1 ↔ o = some ω[j] := by
  cases o with
  | none => simp [surfDictKey, labCode]
  | some v =>
    simp only [surfDictKey, labCode, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Option.some.injEq]
    constructor
    · intro h
      by_cases hv : v ∈ ω
      · rw [ite_eq_left hv] at h
        have hidx : ω.idxOf v = j := by omega
        subst hidx
        exact (List.getElem_idxOf _).symm
      · rw [ite_eq_right hv] at h; omega
    · rintro rfl
      rw [ite_eq_left (List.getElem_mem hj), List.Nodup.idxOf_getElem hnd j hj]

/-- What the scan finds names corners for the boundary cycle (`NodeMap.IsRimCorners`): the corners
`(τ₁τ₀)^p x` at the positions `p` of the chain. -/
theorem isRimCorners_of_surfFound {M : NodeMap} (hM : M.IsClosed) {x₀ x : Fin M.F}
    (hx : M.SameFace x₀ x) {ω : List ℕ} (hnd : ω.Nodup) (hm : 0 < ω.length) {t : ℕ}
    (hf : SurfFound (surfKey M x ω) ω.length (M.faceLength x) t) :
    M.IsRimCorners x₀ ω ((surfChain (surfScan (surfKey M x ω) (t + 1)).par
      ((surfScan (surfKey M x ω) (t + 1)).ends (ω.length - 1)) (ω.length - 1)).map
        fun p => (M.faceStep^[p] x).1) := by
  obtain ⟨hP, hwin⟩ := surfFound_chain hf
  set P := surfChain (surfScan (surfKey M x ω) (t + 1)).par
    ((surfScan (surfKey M x ω) (t + 1)).ends (ω.length - 1)) (ω.length - 1) with hPdef
  have hlen : P.length = ω.length := by rw [hPdef, surfChain_length]; omega
  have hle : ∀ i (hi : i < P.length), P[0] ≤ P[i] := fun i hi => by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; exact le_rfl
    · exact le_of_lt (List.pairwise_iff_getElem.mp hP.1 0 i (by omega) hi h0)
  have hleL : ∀ i (hi : i < P.length), P[i] ≤ P[ω.length - 1] := fun i hi =>
    le_last_of_pairwise hP.1 (by omega) _ (List.getElem_mem hi)
  have hwin' : P[ω.length - 1]'(by omega) < P[0]'(by omega) + M.faceLength x := hwin
  let f₂ := M.faceStep^[P[0]'(by omega)] x
  have hfl : M.faceLength f₂ = M.faceLength x :=
    hM.faceLength_eq_of_sameFace (M.sameFace_faceStep_iterate x _)
  have hiter : ∀ i (hi : i < P.length), M.faceStep^[P[i] - P[0]] f₂ = M.faceStep^[P[i]] x :=
    fun i hi => by
      simp only [f₂]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (hle i hi)]
  refine ⟨f₂, fun j => P[j.1]'(by omega) - P[0]'(by omega),
    hx.trans (M.sameFace_faceStep_iterate x _), fun _ => by simp, fun i j hij => ?_,
    fun j => ?_, fun j => ?_, ?_⟩
  · have := List.pairwise_iff_getElem.mp hP.1 i.1 j.1 (by omega) (by omega) hij
    have := hle i.1 (by omega)
    dsimp only; omega
  · show P[j.1]'(by omega) - P[0]'(by omega) < M.faceLength f₂
    rw [hfl]
    have := hleL j.1 (by omega)
    have := hle j.1 (by omega)
    omega
  · dsimp only
    rw [hiter j.1 (by omega)]
    exact (surfDictKey_labCode hnd j.2).mp (hP.2 j.1 (by omega))
  · apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_ofFn]
      rw [hiter i (by simpa using h1)]

/-- **The terminals are found** when they appear around the face of `x₀`: in one of the two
directions around the face, from `x₀` or from `τ₀ x₀`, the scan finds them within two turns. -/
theorem surfFound_of_appearsAround {M : NodeMap} (hM : M.IsClosed) {x₀ : Fin M.F} {ω : List ℕ}
    (hnd : ω.Nodup) (hm : 0 < ω.length) (happ : M.AppearsAround x₀ ω) :
    ∃ x, (x = x₀ ∨ x = M.t0 x₀) ∧
      ∃ t < 2 * M.faceLength x, SurfFound (surfKey M x ω) ω.length (M.faceLength x) t := by
  obtain ⟨r, hsf, pos, hpos, hlt, hlab⟩ := happ
  have hcase : ∃ x, (x = x₀ ∨ x = M.t0 x₀) ∧ M.SameFaceOrbit x r := by
    rcases hM.sameFace_iff_orbits.mp hsf with h | h
    · exact ⟨x₀, Or.inl rfl, h⟩
    · exact ⟨M.t0 x₀, Or.inr rfl, h⟩
  obtain ⟨x, hx, hxr⟩ := hcase
  obtain ⟨u, hu, rfl⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit hxr
  have hfl : M.faceLength (M.faceStep^[u] x) = M.faceLength x :=
    hM.faceLength_eq_of_sameFace (M.sameFace_faceStep_iterate x u)
  let P := List.ofFn fun i : Fin ω.length => u + pos i
  have hlen : P.length = ω.length := by simp [P]
  have hPm : SurfMatch (surfKey M x ω) P := by
    refine ⟨List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_, fun i hi => ?_⟩
    · simp only [P, List.getElem_ofFn]
      have := hpos (show (⟨i, by simpa [P] using hi⟩ : Fin ω.length) < ⟨j, by simpa [P] using hj⟩
        from hij)
      omega
    · simp only [P, List.getElem_ofFn]
      have hi' : i < ω.length := by simpa [P] using hi
      unfold surfKey
      rw [Nat.add_comm u, Function.iterate_add_apply]
      exact (surfDictKey_labCode hnd hi').mpr (hlab ⟨i, hi'⟩)
  refine ⟨x, hx, P[ω.length - 1]'(by omega), ?_, surfFound_of_match hm hPm hlen ?_⟩
  · simp only [P, List.getElem_ofFn]
    have := hlt ⟨ω.length - 1, by omega⟩
    rw [hfl] at this
    omega
  · simp only [P, List.getElem_ofFn]
    have := hlt ⟨ω.length - 1, by omega⟩
    rw [hfl] at this
    omega

end MinorDecomp

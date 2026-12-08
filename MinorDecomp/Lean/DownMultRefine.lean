module

public import MinorDecomp.Lean.DownMultNum
import MinorDecomp.Wram.FastArithHook

/-!
# Classes by partition refinement (Lemma 9.4)

Lemma 9.4 (`lem:algdownwlsemiconmult`) sorts the hyperedges `A[0], …, A[n - 1]` into classes by
their vertex sets. After the numbering of `DownMultNum.lean`, the bucket `G u` of the number `u`
lists the indices of the hyperedges that contain the vertex numbered `u`. Two hyperedges have the
same vertex set exactly when they lie in the same buckets. So the classes come from refining the
partition with one class by each bucket in turn.

* `muBkt` refines by one bucket `b`. Each class `c` with members in `b` gets one new label for
  its members in `b`; its other members keep the label `c`. The stamp `st[c] = u + 1` says that
  `c` got its new label `ch[c]` in the bucket `u`. This takes `O(|b|)` steps.
* `muRefine` refines by the buckets `0, …, m - 1` of an adjacency array, in `O(m + ∑ |G u|)`
  steps. At the end, `cls[i] = cls[j]` exactly when `A[i]` and `A[j]` are in the same buckets.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## One bucket -/

/-- Refine the labels `cls` by the bucket `tg[lo], …, tg[hi - 1]`, with the stamp `u1`. Return
the next free label. -/
wram_def muBkt (clsP, stP, chP, tgP, lo, hi, u1, cnt) {
  r := lo
  while r < hi {
    i := mem[tgP + r]
    c := mem[clsP + i]
    s := mem[stP + c]
    if s == u1 {
      d := mem[chP + c]
      mem[clsP + i] := d
    } else {
      mem[stP + c] := u1
      mem[chP + c] := cnt
      mem[clsP + i] := cnt
      cnt := cnt + 1
    }
    r := r + 1
  }
  return cnt
}

/-- The input of `muBkt`: the labels, the stamps, the new labels, the target array, the
bucket, its start in the target array, the number of the bucket, and the next free label. -/
structure BktIn where
  cls : List ℕ
  st : List ℕ
  ch : List ℕ
  tg : List ℕ
  b : List ℕ
  lo : ℕ
  u : ℕ
  cnt : ℕ

/-- The facts that `muBkt` needs. -/
structure BktOk (w : ℕ) (x : BktIn) : Prop where
  hi_le : x.lo + x.b.length ≤ x.tg.length
  tg_eq : ∀ r < x.b.length, x.tg.getD (x.lo + r) 0 = x.b.getD r 0
  nd : x.b.Nodup
  b_lt : ∀ i ∈ x.b, i < x.cls.length
  cls_lt : ∀ i < x.cls.length, x.cls.getD i 0 < x.cnt
  cap : x.cnt + x.b.length ≤ x.st.length
  len_ch : x.ch.length = x.st.length
  st_le : ∀ c < x.st.length, x.st.getD c 0 ≤ x.u
  w_u : x.u + 1 < 2 ^ w
  w_cap : x.st.length < 2 ^ w

def muBktSpec (w : ℕ) : Spec BktIn where
  pre := fun x args => ⨆ (clsP : ℕ) (stP : ℕ) (chP : ℕ) (tgP : ℕ),
    ⌜args = [clsP, stP, chP, tgP, x.lo, x.lo + x.b.length, x.u + 1, x.cnt] ∧ BktOk w x ∧
      clsP + x.cls.length < 2 ^ w ∧ stP + x.st.length < 2 ^ w ∧ chP + x.ch.length < 2 ^ w ∧
      tgP + x.tg.length < 2 ^ w⌝ *
    Assn.list clsP x.cls * Assn.list stP x.st * Assn.list chP x.ch * Assn.list tgP x.tg
  post := fun x args r => ⨆ (clsP : ℕ) (stP : ℕ) (chP : ℕ) (tgP : ℕ) (cls' : List ℕ)
      (st' : List ℕ) (ch' : List ℕ),
    ⌜args = [clsP, stP, chP, tgP, x.lo, x.lo + x.b.length, x.u + 1, x.cnt] ∧
      cls'.length = x.cls.length ∧ st'.length = x.st.length ∧ ch'.length = x.st.length ∧
      x.cnt ≤ r ∧ r ≤ x.cnt + x.b.length ∧ (∀ i < x.cls.length, cls'.getD i 0 < r) ∧
      (∀ c < x.st.length, st'.getD c 0 ≤ x.u + 1) ∧
      (∀ i < x.cls.length, ∀ j < x.cls.length, cls'.getD i 0 = cls'.getD j 0 ↔
        (x.cls.getD i 0 = x.cls.getD j 0 ∧ (i ∈ x.b ↔ j ∈ x.b)))⌝ *
    Assn.list clsP cls' * Assn.list stP st' * Assn.list chP ch' * Assn.list tgP x.tg

/-- The invariant of the loop of `muBkt` after the first `k` members of the bucket. -/
structure BktInv (x : BktIn) (k : ℕ) (cls st ch : List ℕ) (cnt : ℕ) : Prop where
  k_le : k ≤ x.b.length
  len_cls : cls.length = x.cls.length
  len_st : st.length = x.st.length
  len_ch : ch.length = x.st.length
  cnt_ge : x.cnt ≤ cnt
  cnt_le : cnt ≤ x.cnt + k
  done : ∀ i < x.cls.length, i ∈ x.b.take k →
    st.getD (x.cls.getD i 0) 0 = x.u + 1 ∧ cls.getD i 0 = ch.getD (x.cls.getD i 0) 0
  rest : ∀ i < x.cls.length, i ∉ x.b.take k → cls.getD i 0 = x.cls.getD i 0
  stamped : ∀ c < x.st.length, st.getD c 0 = x.u + 1 →
    c < x.cnt ∧ x.cnt ≤ ch.getD c 0 ∧ ch.getD c 0 < cnt
  inj : ∀ c < x.st.length, ∀ c' < x.st.length, st.getD c 0 = x.u + 1 → st.getD c' 0 = x.u + 1 →
    ch.getD c 0 = ch.getD c' 0 → c = c'
  st_le : ∀ c < x.st.length, st.getD c 0 ≤ x.u + 1

lemma BktInv.init {w : ℕ} {x : BktIn} (h : BktOk w x) : BktInv x 0 x.cls x.st x.ch x.cnt := by
  refine ⟨Nat.zero_le _, rfl, rfl, h.len_ch, le_rfl, by wr_omega, fun i _ hi => by simp at hi,
    fun i _ _ => rfl, fun c hc hs => ?_, fun c hc c' _ hs _ _ => ?_, fun c hc => ?_⟩
  · have := h.st_le c hc; wr_omega
  · have := h.st_le c hc; wr_omega
  · have := h.st_le c hc; wr_omega

/-- The labels after the whole bucket. -/
lemma BktInv.final {w : ℕ} {x : BktIn} (h : BktOk w x) {cls st ch : List ℕ} {cnt : ℕ}
    (hI : BktInv x x.b.length cls st ch cnt) :
    (∀ i < x.cls.length, cls.getD i 0 < cnt) ∧
    (∀ i < x.cls.length, ∀ j < x.cls.length, cls.getD i 0 = cls.getD j 0 ↔
      (x.cls.getD i 0 = x.cls.getD j 0 ∧ (i ∈ x.b ↔ j ∈ x.b))) := by
  have hdone : ∀ i < x.cls.length, i ∈ x.b →
      st.getD (x.cls.getD i 0) 0 = x.u + 1 ∧ cls.getD i 0 = ch.getD (x.cls.getD i 0) 0 :=
    fun i hi hib => hI.done i hi (by rw [List.take_length]; exact hib)
  have hrest : ∀ i < x.cls.length, i ∉ x.b → cls.getD i 0 = x.cls.getD i 0 :=
    fun i hi hib => hI.rest i hi (by rw [List.take_length]; exact hib)
  have hcap := h.cap
  -- A member of the bucket has a label from this bucket, at least `x.cnt`.
  have hin : ∀ i < x.cls.length, i ∈ x.b →
      x.cnt ≤ cls.getD i 0 ∧ cls.getD i 0 < cnt ∧ cls.getD i 0 = ch.getD (x.cls.getD i 0) 0 ∧
        st.getD (x.cls.getD i 0) 0 = x.u + 1 := by
    intro i hi hib
    obtain ⟨hs, hc⟩ := hdone i hi hib
    have hlt := h.cls_lt i hi
    obtain ⟨-, h2, h3⟩ := hI.stamped _ (by wr_omega) hs
    exact ⟨hc ▸ h2, hc ▸ h3, hc, hs⟩
  have hout : ∀ i < x.cls.length, i ∉ x.b → cls.getD i 0 = x.cls.getD i 0 ∧ cls.getD i 0 < x.cnt :=
    fun i hi hib => ⟨hrest i hi hib, by rw [hrest i hi hib]; exact h.cls_lt i hi⟩
  refine ⟨fun i hi => ?_, fun i hi j hj => ?_⟩
  · by_cases hib : i ∈ x.b
    · exact (hin i hi hib).2.1
    · have := (hout i hi hib).2; have := hI.cnt_ge; wr_omega
  · by_cases hib : i ∈ x.b <;> by_cases hjb : j ∈ x.b
    · obtain ⟨-, -, hci, hsi⟩ := hin i hi hib
      obtain ⟨-, -, hcj, hsj⟩ := hin j hj hjb
      have hli := h.cls_lt i hi
      have hlj := h.cls_lt j hj
      rw [hci, hcj]
      constructor
      · intro heq
        exact ⟨hI.inj _ (by wr_omega) _ (by wr_omega) hsi hsj heq, iff_of_true hib hjb⟩
      · rintro ⟨heq, -⟩; rw [heq]
    · have h1 := (hin i hi hib).1
      have h2 := (hout j hj hjb).2
      exact ⟨fun heq => (by wr_omega), fun hh => absurd (hh.2.mp hib) hjb⟩
    · have h1 := (hout i hi hib).2
      have h2 := (hin j hj hjb).1
      exact ⟨fun heq => (by wr_omega), fun hh => absurd (hh.2.mpr hjb) hib⟩
    · rw [(hout i hi hib).1, (hout j hj hjb).1]
      exact ⟨fun heq => ⟨heq, iff_of_false hib hjb⟩, fun h => h.1⟩

lemma take_succ_mem_iff {b : List ℕ} {k : ℕ} (hk : k < b.length) (j : ℕ) :
    j ∈ b.take (k + 1) ↔ j ∈ b.take k ∨ j = b[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append,
    List.mem_singleton]

lemma not_mem_take_of_nodup {b : List ℕ} (hnd : b.Nodup) {k : ℕ} (hk : k < b.length) :
    b[k] ∉ b.take k := by
  intro hm
  have h := List.nodup_iff_injective_get.mp hnd
  obtain ⟨j, hj, hjk⟩ := List.getElem_of_mem hm
  simp only [List.length_take, lt_min_iff] at hj
  have hjk' : b[j] = b[k] := by rw [← hjk, List.getElem_take]
  have := h (a₁ := ⟨j, hj.2⟩) (a₂ := ⟨k, hk⟩) hjk'
  simp at this; wr_omega

theorem muBkt_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some muBkt) :
    Meets w p f ((muBktSpec w).withCost fun x _ => 60 * x.b.length + 30) := by
  sep_enter x with hok hclsP hstP hchP htgP
  have hlch := hok.len_ch
  sep_step
  -- Registers: [clsP, stP, chP, tgP, lo, hi, u1, cnt, r, i, c, s, d]
  sep_while (fun (q : ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[clsP, stP, chP, tgP, x.lo, x.lo + x.b.length, x.u + 1, q.2.2.2.2.1, x.lo + q.1,
        q.2.2.2.2.2.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2],
      BktInv x q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1,
      60 * (x.b.length - q.1) + 15,
      [Assn.list clsP q.2.1, Assn.list stP q.2.2.1, Assn.list chP q.2.2.2.1,
        Assn.list tgP x.tg]⟩ : SInv))
    (fun q => x.b.length - q.1)
    from (0, x.cls, x.st, x.ch, x.cnt, 0, 0, 0, 0)
    with ⟨k, cls, st, ch, cnt, i_r, c_r, s_r, d_r⟩
  · have hI := hinv
    have hk : k < x.b.length := by wr_omega
    have htg := hok.tg_eq k hk
    have hi0 := hok.b_lt _ (List.getElem_mem hk)
    wr_set i₀ := x.b[k] with hi₀
    have htgi : x.tg[x.lo + k]'(by have := hok.hi_le; wr_omega) = i₀ := by
      rw [← List.getD_eq_getElem _ 0, htg, List.getD_eq_getElem _ _ hk]
    have hnew : i₀ ∉ x.b.take k := not_mem_take_of_nodup hok.nd hk
    have hc0 : cls.getD i₀ 0 = x.cls.getD i₀ 0 := hI.rest i₀ hi0 hnew
    have hclt := hok.cls_lt i₀ hi0
    have hcap := hok.cap
    have hlc := hI.len_cls; have hls := hI.len_st; have hlh := hI.len_ch
    have hcg := hI.cnt_ge; have hcl := hI.cnt_le
    have hlk : x.lo + k < x.tg.length := by have := hok.hi_le; wr_omega
    have hcls_g : cls[i₀]'(by wr_omega) = x.cls.getD i₀ 0 := by
      rw [← List.getD_eq_getElem _ 0, hc0]
    wr_set c₀ := x.cls.getD i₀ 0 with hc₀
    have hst_g : st[c₀]'(by wr_omega) = st.getD c₀ 0 := (List.getD_eq_getElem _ _ _).symm
    have hch_g : ch[c₀]'(by wr_omega) = ch.getD c₀ 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step
    first | (rw [htgi] at hi; subst hi) | rw [htgi]
    sep_step
    first | (rw [hcls_g] at hc; subst hc) | rw [hcls_g]
    sep_step
    first | (rw [hst_g] at hs; subst hs) | rw [hst_g]
    sep_step
    · -- The class `c₀` has its new label already.
      have hinv2 : BktInv x (k + 1) (cls.set i₀ (ch.getD c₀ 0)) st ch cnt := by
        refine ⟨by wr_omega, by simp [hlc], hls, hlh, hcg, by wr_omega, fun j hj hjm => ?_,
          fun j hj hjm => ?_, hI.stamped, hI.inj, hI.st_le⟩
        · rcases (take_succ_mem_iff hk j).mp hjm with hjm | hjm
          · have hne : j ≠ i₀ := fun he => hnew (he ▸ hjm)
            rw [hg_getD_set_ne (Ne.symm hne)]
            exact hI.done j hj hjm
          · subst hjm
            rw [hg_getD_set_self (by wr_omega)]
            exact ⟨hcond_1, rfl⟩
        · have hne : j ≠ i₀ := fun he => hjm ((take_succ_mem_iff hk j).mpr (Or.inr he))
          rw [hg_getD_set_ne (Ne.symm hne)]
          exact hI.rest j hj fun h => hjm ((take_succ_mem_iff hk j).mpr (Or.inl h))
      sep_run
      try sep_exists (k + 1, cls.set i₀ (ch.getD c₀ 0), st, ch, cnt, i₀, c₀, st.getD c₀ 0,
        ch.getD c₀ 0)
      all_goals first
        | exact hinv2
        | (simp only [hch_g]; exact hinv2)
        | (simp only [hch_g])
        | wr_omega
        | (push_cast; wr_omega)
    · -- The class `c₀` gets the new label `cnt`.
      have hsne : st.getD c₀ 0 ≠ x.u + 1 := hcond_1
      have hinv2 : BktInv x (k + 1) (cls.set i₀ cnt) (st.set c₀ (x.u + 1)) (ch.set c₀ cnt)
          (cnt + 1) := by
        refine ⟨by wr_omega, by simp [hlc], by simp [hls], by simp [hlh], by wr_omega, by wr_omega,
          fun j hj hjm => ?_, fun j hj hjm => ?_, fun c hc hs => ?_, fun c hc c' hc' hs hs' heq => ?_,
          fun c hc => ?_⟩
        · rcases (take_succ_mem_iff hk j).mp hjm with hjm | hjm
          · have hne : j ≠ i₀ := fun he => hnew (he ▸ hjm)
            obtain ⟨h1, h2⟩ := hI.done j hj hjm
            have hcne : x.cls.getD j 0 ≠ c₀ := fun he => hsne (he ▸ h1)
            rw [hg_getD_set_ne (Ne.symm hne), hg_getD_set_ne (Ne.symm hcne),
              hg_getD_set_ne (Ne.symm hcne)]
            exact ⟨h1, h2⟩
          · subst hjm
            rw [hg_getD_set_self (by wr_omega), hg_getD_set_self (by wr_omega),
              hg_getD_set_self (by wr_omega)]
            exact ⟨rfl, rfl⟩
        · have hne : j ≠ i₀ := fun he => hjm ((take_succ_mem_iff hk j).mpr (Or.inr he))
          rw [hg_getD_set_ne (Ne.symm hne)]
          exact hI.rest j hj fun h => hjm ((take_succ_mem_iff hk j).mpr (Or.inl h))
        · by_cases hcc : c = c₀
          · subst hcc
            rw [hg_getD_set_self (by wr_omega)]
            exact ⟨hclt, hcg, by wr_omega⟩
          · rw [hg_getD_set_ne (Ne.symm hcc)] at hs ⊢
            obtain ⟨h1, h2, h3⟩ := hI.stamped c hc hs
            exact ⟨h1, h2, by wr_omega⟩
        · by_cases hcc : c = c₀ <;> by_cases hcc' : c' = c₀
          · rw [hcc, hcc']
          · rw [hcc] at heq
            rw [hg_getD_set_ne (Ne.symm hcc')] at hs' heq
            rw [hg_getD_set_self (by wr_omega)] at heq
            have := (hI.stamped c' hc' hs').2.2; wr_omega
          · rw [hcc'] at heq
            rw [hg_getD_set_ne (Ne.symm hcc)] at hs heq
            rw [hg_getD_set_self (by wr_omega)] at heq
            have := (hI.stamped c hc hs).2.2; wr_omega
          · rw [hg_getD_set_ne (Ne.symm hcc)] at hs heq
            rw [hg_getD_set_ne (Ne.symm hcc')] at hs' heq
            exact hI.inj c hc c' hc' hs hs' heq
        · by_cases hcc : c = c₀
          · subst hcc; rw [hg_getD_set_self (by wr_omega)]
          · rw [hg_getD_set_ne (Ne.symm hcc)]; exact hI.st_le c hc
      sep_run
      try sep_exists (k + 1, cls.set i₀ cnt, st.set c₀ (x.u + 1), ch.set c₀ cnt, cnt + 1, i₀, c₀,
        st.getD c₀ 0, d_r)
      all_goals first
        | exact hinv2
        | wr_omega
        | (push_cast; wr_omega)
  · have hk : k = x.b.length := by have := hinv.k_le; wr_omega
    subst hk
    have hfin := hinv.final hok
    have hI := hinv
    sep_run
    all_goals first
      | exact hfin.1
      | exact hfin.2
      | exact hI.len_cls
      | exact hI.len_st
      | exact hI.len_ch
      | exact hI.cnt_ge
      | exact hI.cnt_le
      | exact hI.st_le
  all_goals first
    | exact BktInv.init hok
    | (push_cast; wr_omega)
    | skip

/-! ## All buckets -/

/-- Refine the labels `cls` by the buckets `0, …, m - 1` of the adjacency arrays at `offP` and
`tgP`. Return the next free label. -/
wram_def muRefine (bktP : ℕ) (clsP, stP, chP, offP, tgP, m) {
  cnt := 1
  u := 0
  while u < m {
    lo := mem[offP + u]
    hi := mem[offP + u + 1]
    cnt := bktP(clsP, stP, chP, tgP, lo, hi, u + 1, cnt)
    u := u + 1
  }
  return cnt
}

def muRefineSpec (w : ℕ) : Spec (ℕ × ℕ × (ℕ → List ℕ) × ℕ × List ℕ) where
  pre := fun (n, m, G, cap, ch) args => ⨆ (clsP : ℕ) (stP : ℕ) (chP : ℕ) (offP : ℕ) (tgP : ℕ),
    ⌜args = [clsP, stP, chP, offP, tgP, m] ∧
      (∀ u < m, (G u).Nodup ∧ ∀ i ∈ G u, i < n) ∧ 1 + start G m ≤ cap ∧ ch.length = cap ∧
      cap < 2 ^ w ∧ m + 1 < 2 ^ w ∧
      clsP + n < 2 ^ w ∧ stP + cap < 2 ^ w ∧ chP + cap < 2 ^ w ∧ offP + m + 1 < 2 ^ w ∧
      tgP + start G m < 2 ^ w⌝ *
    Assn.list clsP (List.replicate n 0) * Assn.list stP (List.replicate cap 0) *
    Assn.list chP ch * Assn.list offP (offsets m G) * Assn.list tgP (targets m G)
  post := fun (n, m, G, cap, _ch) args r => ⨆ (clsP : ℕ) (stP : ℕ) (chP : ℕ) (offP : ℕ) (tgP : ℕ)
      (cls : List ℕ) (st : List ℕ) (ch' : List ℕ),
    ⌜args = [clsP, stP, chP, offP, tgP, m] ∧ cls.length = n ∧ st.length = cap ∧
      ch'.length = cap ∧ 1 ≤ r ∧ r ≤ 1 + start G m ∧ (∀ i < n, cls.getD i 0 < r) ∧
      (∀ i < n, ∀ j < n, cls.getD i 0 = cls.getD j 0 ↔ ∀ u < m, (i ∈ G u ↔ j ∈ G u))⌝ *
    Assn.list clsP cls * Assn.list stP st * Assn.list chP ch' * Assn.list offP (offsets m G) *
    Assn.list tgP (targets m G)

/-- The invariant of the loop of `muRefine` after the buckets below `u`. -/
structure RefInv (n m : ℕ) (G : ℕ → List ℕ) (cap : ℕ) (u : ℕ) (cls st ch : List ℕ) (cnt : ℕ) :
    Prop where
  u_le : u ≤ m
  len_cls : cls.length = n
  len_st : st.length = cap
  len_ch : ch.length = cap
  cnt_pos : 1 ≤ cnt
  cnt_le : cnt ≤ 1 + start G u
  cls_lt : ∀ i < n, cls.getD i 0 < cnt
  st_le : ∀ c < cap, st.getD c 0 ≤ u
  iff : ∀ i < n, ∀ j < n, cls.getD i 0 = cls.getD j 0 ↔ ∀ u' < u, (i ∈ G u' ↔ j ∈ G u')

theorem muRefine_meets {w : ℕ} {p : Program} {f bktP : ℕ} (hp : p.procs[f]? = some (muRefine bktP))
    (hbkt : Meets w p bktP ((muBktSpec w).withCost fun x _ => 60 * x.b.length + 30)) :
    Meets w p f ((muRefineSpec w).withCost fun x _ =>
      60 * start x.2.2.1 x.2.1 + 100 * x.2.1 + 30) := by
  sep_enter ⟨n, m, G, cap, ch₀⟩ with hG hcap hch hcapW hmW hclsP hstP hchP hoffP htgP
  have hlo := length_offsets m G
  have hlt := length_targets m G
  sep_step; sep_step
  -- Registers: [clsP, stP, chP, offP, tgP, m, cnt, u, lo, hi]
  sep_while (fun (q : ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
    (⟨[clsP, stP, chP, offP, tgP, m, q.2.2.2.2.1, q.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2],
      RefInv n m G cap q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1,
      60 * (start G m - start G q.1) + 100 * (m - q.1) + 15,
      [Assn.list clsP q.2.1, Assn.list stP q.2.2.1, Assn.list chP q.2.2.2.1,
        Assn.list offP (offsets m G), Assn.list tgP (targets m G)]⟩ : SInv))
    (fun q => m - q.1)
    from (0, List.replicate n 0, List.replicate cap 0, ch₀, 1, 0, 0)
    with ⟨u, cls, st, ch, cnt, lo_r, hi_r⟩
  · have hI := hinv
    have hu : u < m := hcond
    have hs0 := offsets_getD G (show u ≤ m by wr_omega)
    have hs1 := offsets_getD G (show u + 1 ≤ m by wr_omega)
    have hg0 : (offsets m G)[u]'(by wr_omega) = start G u := by
      rw [← List.getD_eq_getElem _ 0]; exact hs0
    have hg1 : (offsets m G)[u + 1]'(by wr_omega) = start G (u + 1) := by
      rw [← List.getD_eq_getElem _ 0]; exact hs1
    have hss := start_succ G u
    have hmono := start_mono G (show u + 1 ≤ m by wr_omega)
    have hcl := hI.cnt_le
    have hlc := hI.len_cls; have hls := hI.len_st; have hlh := hI.len_ch
    have hok : BktOk w ⟨cls, st, ch, targets m G, G u, start G u, u, cnt⟩ := by
      refine ⟨by simp; wr_omega, fun r hr => targets_getD hu hr, (hG u hu).1,
        fun i hi => by rw [hI.len_cls]; exact (hG u hu).2 i hi, fun i hi => hI.cls_lt i (by
          rw [hI.len_cls] at hi; exact hi), by dsimp only; rw [hI.len_st]; wr_omega,
        by rw [hI.len_ch, hI.len_st], fun c hc => hI.st_le c (by rw [hI.len_st] at hc; exact hc),
        by dsimp only; wr_omega, by dsimp only; rw [hI.len_st]; exact hcapW⟩
    sep_step
    first | (rw [hg0] at hlo_1; subst hlo_1) | rw [hg0]
    sep_step
    first | (rw [hg1] at hhi; subst hhi) | rw [hg1]
    sep_step from (⟨cls, st, ch, targets m G, G u, start G u, u, cnt⟩ : BktIn) with
      ha hl1 hl2 hl3 hr1 hr2 hcl' hst' hiff'
    have hinv2 : RefInv n m G cap (u + 1) cls' st' ch' cnt_1 := by
      have := hI.len_cls; have := hI.len_st; have := hI.len_ch; have := hI.cnt_pos
      refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
        fun i hi => hcl' i (by wr_omega), fun c hc => hst' c (by wr_omega), fun i hi j hj => ?_⟩
      rw [hiff' i (by wr_omega) j (by wr_omega), hI.iff i hi j hj]
      constructor
      · rintro ⟨h1, h2⟩ u' hu'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu' with hu' | rfl
        · exact h1 u' hu'
        · exact h2
      · intro h
        exact ⟨fun u' hu' => h u' (by wr_omega), h u (by wr_omega)⟩
    sep_run
    all_goals first
      | exact hinv2
      | wr_omega
      | (push_cast; wr_omega)
  · have hI := hinv
    have hum : u = m := by have := hI.u_le; wr_omega
    subst hum
    sep_run
    all_goals first
      | exact hI.len_cls
      | exact hI.len_st
      | exact hI.len_ch
      | exact hI.cnt_pos
      | exact hI.cnt_le
      | exact hI.cls_lt
      | exact hI.iff
  all_goals first
    | exact ⟨Nat.zero_le _, by simp, by simp, hch, le_rfl, by simp [start], fun i hi => by simp,
        fun c hc => by simp, fun i hi j hj => by simp⟩
    | (push_cast; wr_omega)
    | skip

end MinorDecomp

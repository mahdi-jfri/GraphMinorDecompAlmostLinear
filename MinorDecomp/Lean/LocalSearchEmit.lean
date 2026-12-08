module

public import MinorDecomp.Lean.HGraphOps
import MinorDecomp.Wram.FastArithHook

/-!
# Writing the edges of the primal graph of a hyperedge (for Korhonen, Lemma 7.1)

Korhonen's proof of Lemma 7.1 (`lem:algffwlpre`) builds the graph `G*`
on `V(A)` with an edge `uv` whenever some `e ∈ A` has `u, v ∈ V(e)`, in time
`O(|A| · rank(G)²)`. This file writes the edges coming from one hyperedge `e`: one edge for each
pair of distinct vertices of `e`, both written as their numbers in `V(A)`.

* `clqPairs f l` lists the pairs `(f a, f b)` for `a` before `b` in `l`. Its edges join exactly
  the pairs `f a, f b` of distinct elements of `l` (`exists_joins_clqPairs_iff`).
* `lsEmitRow` writes the pairs `(iu, f s)` for the slots `s` that follow a slot in the list of
  `e`, in `O(len + 1)` steps.
* `lsEmitClique` writes `clqPairs f (eSlots e)`, where `f s` is the number of the vertex of slot
  `s`, read as `vMark[v] - 1`. It takes `O((|V(e)| + 1)²)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## The pairs of a list -/

/-- The pairs `(f a, f b)` for `a` before `b` in the list. -/
def clqPairs (f : ℕ → ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: xs => xs.map (fun y => (f x, f y)) ++ clqPairs f xs

lemma length_clqPairs_le (f : ℕ → ℕ) (l : List ℕ) :
    (clqPairs f l).length ≤ l.length * l.length := by
  induction l with
  | nil => simp [clqPairs]
  | cons x xs ih =>
    simp only [clqPairs, List.length_append, List.length_map, List.length_cons]
    wr_nlinarith

lemma mem_clqPairs_lt {f : ℕ → ℕ} {l : List ℕ} {n : ℕ} (hf : ∀ x ∈ l, f x < n)
    {p : ℕ × ℕ} (hp : p ∈ clqPairs f l) : p.1 < n ∧ p.2 < n := by
  induction l with
  | nil => simp [clqPairs] at hp
  | cons x xs ih =>
    simp only [clqPairs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨y, hy, rfl⟩ | hp
    · exact ⟨hf x (List.mem_cons_self), hf y (List.mem_cons_of_mem x hy)⟩
    · exact ih (fun z hz => hf z (List.mem_cons_of_mem x hz)) hp

/-- An edge of `clqPairs f l` joins `u` and `v` exactly when `u, v` are `f a, f b` for distinct
elements `a, b` of `l`. -/
lemma exists_joins_clqPairs_iff {f : ℕ → ℕ} {l : List ℕ} (hnd : l.Nodup) {u v : ℕ} :
    (∃ p ∈ clqPairs f l, Joins p u v) ↔
      ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ ((f a = u ∧ f b = v) ∨ (f a = v ∧ f b = u)) := by
  induction l with
  | nil => simp [clqPairs]
  | cons x xs ih =>
    have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
    have ih := ih (List.nodup_cons.mp hnd).2
    constructor
    · rintro ⟨p, hp, hj⟩
      simp only [clqPairs, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨y, hy, rfl⟩ | hp
      · exact ⟨x, List.mem_cons_self, y, List.mem_cons_of_mem x hy,
          fun h => hx (h ▸ hy), hj⟩
      · obtain ⟨a, ha, b, hb, hab, h⟩ := ih.mp ⟨p, hp, hj⟩
        exact ⟨a, List.mem_cons_of_mem x ha, b, List.mem_cons_of_mem x hb, hab, h⟩
    · rintro ⟨a, ha, b, hb, hab, h⟩
      rcases List.mem_cons.mp ha with rfl | ha'
      · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
        exact ⟨(f a, f b), by
          simp only [clqPairs]; exact List.mem_append_left _ (List.mem_map.mpr ⟨b, hb', rfl⟩), h⟩
      · rcases List.mem_cons.mp hb with rfl | hb'
        · refine ⟨(f b, f a), by
            simp only [clqPairs]; exact List.mem_append_left _ (List.mem_map.mpr ⟨a, ha', rfl⟩), ?_⟩
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩
        · obtain ⟨p, hp, hj⟩ := ih.mpr ⟨a, ha', b, hb', hab, h⟩
          exact ⟨p, by simp only [clqPairs, List.mem_append]; exact Or.inr hp, hj⟩

/-! ## One row of pairs -/

/-- Write the pairs `(iu, vMark[v] - 1)` for the vertices `v` of the slots from `c` to the end of
the list of a hyperedge, at `esPtr` from pair `mCur` on. Returns the new pair count. -/
wram_def lsEmitRow (descP, iu, c, esPtr, mCur) {
  vMarkP := mem[descP + 3]
  incVP := mem[descP + 8]
  eiNextP := mem[descP + 12]
  while 0 < c {
    v := mem[incVP + c]
    mem[esPtr + mCur + mCur] := iu
    mem[esPtr + mCur + mCur + 1] := mem[vMarkP + v] - 1
    mCur := mCur + 1
    c := mem[eiNextP + c]
  }
  return mCur
}

/-- The number of the vertex of slot `s`, read as `vMark[v] - 1`. -/
def lsSlotIdx (incV vMark : List ℕ) (s : ℕ) : ℕ := vMark.getD (incV.getD s 0) 0 - 1

def lsEmitRowSpec (w : ℕ) :
    Spec (HGLayout × HGState × List ℕ × List ℕ × ℕ × List (ℕ × ℕ) × List ℕ) where
  pre := fun (L, S, vMark, rem, iu, prevEs, buf) args =>
    ⨆ (esPtr : ℕ),
      ⌜args = [L.descP, iu, rem.headD 0, esPtr, prevEs.length] ∧ S.Valid ∧
        ValidSLL (rem.headD 0) S.eiNext S.incNext rem ∧
        (∀ s ∈ rem, S.incV.getD s 0 < S.capV) ∧ vMark.length = S.capV ∧
        buf.take (prevEs.length + prevEs.length) = hgFlatPairs prevEs ∧
        2 * (prevEs.length + rem.length) ≤ buf.length ∧
        iu < 2 ^ w ∧
        L.descP + 13 < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
        L.incVP + S.capI < 2 ^ w ∧ L.eiNextP + S.capI < 2 ^ w ∧ esPtr + buf.length < 2 ^ w⌝ *
      hgAssn L { S with vMark := vMark } * Assn.list esPtr buf
  post := fun (L, S, vMark, rem, iu, prevEs, buf) args mNew =>
    ⨆ (esPtr : ℕ) (buf' : List ℕ),
      let newEs := prevEs ++ rem.map (fun s => (iu, lsSlotIdx S.incV vMark s))
      ⌜args = [L.descP, iu, rem.headD 0, esPtr, prevEs.length] ∧
        mNew = newEs.length ∧ buf'.length = buf.length ∧
        buf'.take (mNew + mNew) = hgFlatPairs newEs⌝ *
      hgAssn L { S with vMark := vMark } * Assn.list esPtr buf'

private structure EmitRowInv (S : HGState) (vMark : List ℕ) (iu : ℕ) (prevEs : List (ℕ × ℕ))
    (rem0 : List ℕ) (bufLen : ℕ) (done rem : List ℕ) (b : List ℕ) : Prop where
  split : rem0 = done ++ rem
  sll : ValidSLL (rem.headD 0) S.eiNext S.incNext rem
  lenB : b.length = bufLen
  pref : b.take ((prevEs ++ done.map fun s => (iu, lsSlotIdx S.incV vMark s)).length +
      (prevEs ++ done.map fun s => (iu, lsSlotIdx S.incV vMark s)).length) =
    hgFlatPairs (prevEs ++ done.map fun s => (iu, lsSlotIdx S.incV vMark s))

lemma hgFlatPairs_concat (ps : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    hgFlatPairs (ps ++ [p]) = hgFlatPairs ps ++ [p.1, p.2] := by
  simp [hgFlatPairs, List.flatMap_append]

lemma length_hgFlatPairs (ps : List (ℕ × ℕ)) :
    (hgFlatPairs ps).length = ps.length + ps.length := by
  induction ps with
  | nil => simp [hgFlatPairs]
  | cons p rest ih => simp [hgFlatPairs, List.flatMap_cons] at ih ⊢; wr_omega

/-- Writing two words at places `2m` and `2m + 1` of a buffer whose first `2m` words are the flat
pairs `ps` (with `ps.length = m`) gives the flat pairs `ps ++ [(a, c)]`. -/
lemma take_set_set_flat {b : List ℕ} {ps : List (ℕ × ℕ)} {a c : ℕ}
    (hpref : b.take (ps.length + ps.length) = hgFlatPairs ps)
    (hlen : ps.length + ps.length + 1 < b.length) :
    ((b.set (ps.length + ps.length) a).set (ps.length + ps.length + 1) c).take
        ((ps ++ [(a, c)]).length + (ps ++ [(a, c)]).length) =
      hgFlatPairs (ps ++ [(a, c)]) := by
  rw [hgFlatPairs_concat]
  simp only [List.length_append, List.length_singleton]
  rw [show ps.length + 1 + (ps.length + 1) = (ps.length + ps.length) + 1 + 1 by wr_omega,
    List.take_add_one, List.take_add_one]
  wr_set b' := (b.set (ps.length + ps.length) a).set (ps.length + ps.length + 1) c
  have h1 : b'.take (ps.length + ps.length) = b.take (ps.length + ps.length) := by
    simp only [b']
    rw [List.take_set_of_le (by wr_omega), List.take_set_of_le (le_refl _)]
  have h2 : b'[ps.length + ps.length]? = some a := by
    simp only [b']
    rw [List.getElem?_set_ne (by wr_omega), List.getElem?_set_self (by wr_omega)]
  have h3 : b'[ps.length + ps.length + 1]? = some c := by
    simp only [b']
    rw [List.getElem?_set_self (by simp; wr_omega)]
  rw [h1, hpref, h2, h3]
  simp

theorem lsEmitRow_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some lsEmitRow) :
    Meets w p f ((lsEmitRowSpec w).withCost fun x _ => 60 * x.2.2.2.1.length + 40) := by
  sep_enter ⟨L, S, vMark, rem0, iu, prevEs, buf⟩ with hV hsll0 hvlt0 hlenM hpref hcapB hiuW
    hdesc hvM hiV heiN hesP
  have hlen_iV := hV.len_incV
  have hlen_eiN := hV.len_eiNext
  sep_apply (hgOps_assn_unfold L { S with vMark := vMark })
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP)
  sep_step; sep_step; sep_step
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  sep_apply (hgOps_assn_unfold L { S with vMark := vMark }).symm
  -- Registers: [descP, iu, c, esPtr, mCur, vMarkP, incVP, eiNextP, v]
  sep_while (fun (q : List ℕ × List ℕ × List ℕ × ℕ) =>
    let curEs := prevEs ++ q.1.map fun s => (iu, lsSlotIdx S.incV vMark s)
    (⟨[L.descP, iu, q.2.1.headD 0, esPtr, curEs.length, L.vMarkP, L.incVP, L.eiNextP, q.2.2.2],
      EmitRowInv S vMark iu prevEs rem0 buf.length q.1 q.2.1 q.2.2.1,
      60 * q.2.1.length + 20,
      [hgAssn L { S with vMark := vMark }, Assn.list esPtr q.2.2.1]⟩ : SInv))
    (fun q => q.2.1.length)
    from ([], rem0, buf, 0)
    with ⟨done, rem, b, v_r⟩
  · cases rem with
    | nil => simp at hcond
    | cons s rest =>
      dsimp only [List.headD] at *
      have hs_in0 : s ∈ rem0 := by rw [hinv.split]; simp
      have hs_b := hinv.sll.bounds s List.mem_cons_self
      have hs_lt : s < S.capI := lt_of_lt_of_le hs_b.2 hV.incNext_le
      have hv_lt : S.incV.getD s 0 < S.capV := hvlt0 s hs_in0
      have hlt_iV : s < S.incV.length := by wr_omega
      have hlt_vM : S.incV.getD s 0 < vMark.length := by wr_omega
      have hlt_eiN : s < S.eiNext.length := by wr_omega
      have hiV_g : S.incV[s]'hlt_iV = S.incV.getD s 0 := (List.getD_eq_getElem _ _ _).symm
      have hvM_g : vMark[S.incV.getD s 0]'hlt_vM = vMark.getD (S.incV.getD s 0) 0 :=
        (List.getD_eq_getElem _ _ _).symm
      have heiN_g : S.eiNext[s]'hlt_eiN = S.eiNext.getD s 0 := (List.getD_eq_getElem _ _ _).symm
      have htail : ValidSLL (S.eiNext.getD s 0) S.eiNext S.incNext rest := hinv.sll.tail
      wr_set curEs := prevEs ++ done.map fun s => (iu, lsSlotIdx S.incV vMark s)
      have hlen_curEs : curEs.length = prevEs.length + done.length := by
        simp [curEs]
      have hlen0 : rem0.length = done.length + rest.length + 1 := by
        rw [hinv.split]; simp; wr_omega
      have hlb := hinv.lenB
      sep_apply (hgOps_assn_unfold L { S with vMark := vMark })
      sep_step; rw [hiV_g] at hv; subst hv
      sep_step; sep_step; sep_step; sep_step
      wr_set b' := (b.set (curEs.length + curEs.length) iu).set
        (curEs.length + curEs.length + 1) (vMark.getD (S.incV.getD s 0) 0 - 1)
      have hstep_ep : prevEs ++ (done ++ [s]).map (fun s => (iu, lsSlotIdx S.incV vMark s)) =
          curEs ++ [(iu, vMark.getD (S.incV.getD s 0) 0 - 1)] := by
        simp [curEs, lsSlotIdx]
      sep_exists (done ++ [s], rest, b', S.incV.getD s 0)
      · simp only [b', hvM_g]
      · rw [hgOps_assn_unfold L { S with vMark := vMark }]
        sep_entail
      · rw [heiN_g, htail.head_eq]; cases rest <;> rfl
      · refine ⟨by rw [hinv.split]; simp, htail.head_eq ▸ htail, by simp [b', hlb], ?_⟩
        rw [hstep_ep]
        exact take_set_set_flat hinv.pref (by wr_omega)
  · have hnil : rem = [] := by
      cases rem with
      | nil => rfl
      | cons s _ =>
        have h1 := (hinv.sll.bounds s List.mem_cons_self).1
        simp at hcond; wr_omega
    subst hnil
    have hdone : done = rem0 := by simpa using hinv.split.symm
    subst hdone
    sep_run
    · exact hinv.lenB
    · exact hinv.pref
  exact ⟨by simp, hsll0, rfl, by simpa using hpref⟩

/-! ## All pairs of one hyperedge -/

/-- Write `clqPairs (lsSlotIdx incV vMark) (eSlots e)` at `esPtr` from pair `mCur` on. Returns the
new pair count. -/
wram_def lsEmitClique (rowP : ℕ) (descP, e, esPtr, mCur) {
  vMarkP := mem[descP + 3]
  eIncHeadP := mem[descP + 6]
  incVP := mem[descP + 8]
  eiNextP := mem[descP + 12]
  c := mem[eIncHeadP + e]
  while 0 < c {
    u := mem[incVP + c]
    iu := mem[vMarkP + u] - 1
    c2 := mem[eiNextP + c]
    mCur := rowP(descP, iu, c2, esPtr, mCur)
    c := c2
  }
  return mCur
}

/-- The square of a number, kept as one term for `omega`. -/
def lsSq (n : ℕ) : ℕ := n * n

lemma lsSq_succ (n : ℕ) : lsSq (n + 1) = lsSq n + 2 * n + 1 := by
  unfold lsSq; ring

def lsEmitCliqueSpec (w : ℕ) :
    Spec (HGLayout × HGState × List ℕ × ℕ × List (ℕ × ℕ) × List ℕ) where
  pre := fun (L, S, vMark, e, prevEs, buf) args =>
    ⨆ (esPtr : ℕ),
      ⌜args = [L.descP, e, esPtr, prevEs.length] ∧ S.Valid ∧
        e ∈ S.toHGraph.edges ∧ vMark.length = S.capV ∧
        buf.take (prevEs.length + prevEs.length) = hgFlatPairs prevEs ∧
        2 * (prevEs.length + lsSq (S.toHGraph.inc e).card) ≤ buf.length ∧
        (∀ v < S.capV, vMark.getD v 0 < 2 ^ w) ∧
        L.descP + 13 < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
        L.eIncHeadP + S.capE < 2 ^ w ∧ L.incVP + S.capI < 2 ^ w ∧
        L.eiNextP + S.capI < 2 ^ w ∧ esPtr + buf.length < 2 ^ w⌝ *
      hgAssn L { S with vMark := vMark } * Assn.list esPtr buf
  post := fun (L, S, vMark, e, prevEs, buf) args mNew =>
    ⨆ (esPtr : ℕ) (buf' : List ℕ),
      let newEs := prevEs ++ clqPairs (lsSlotIdx S.incV vMark) (S.eSlots e)
      ⌜args = [L.descP, e, esPtr, prevEs.length] ∧
        mNew = newEs.length ∧ buf'.length = buf.length ∧
        buf'.take (mNew + mNew) = hgFlatPairs newEs⌝ *
      hgAssn L { S with vMark := vMark } * Assn.list esPtr buf'

/-- The cost of `lsEmitClique` for a hyperedge with `d` vertices. -/
def lsEmitCliqueCost (d : ℕ) : ℕ := 60 * lsSq d + 140 * d + 70

/-- The pairs `(f a, f b)` with `a` in `done` and `b` after `a` in `done ++ rem`. -/
def clqRows (f : ℕ → ℕ) : List ℕ → List ℕ → List (ℕ × ℕ)
  | [], _ => []
  | x :: xs, rem => (xs ++ rem).map (fun y => (f x, f y)) ++ clqRows f xs rem

lemma clqPairs_append (f : ℕ → ℕ) (done rem : List ℕ) :
    clqPairs f (done ++ rem) = clqRows f done rem ++ clqPairs f rem := by
  induction done with
  | nil => simp [clqRows]
  | cons x xs ih => simp [clqPairs, clqRows, ih]

lemma clqRows_concat (f : ℕ → ℕ) (done rest : List ℕ) (s : ℕ) :
    clqRows f (done ++ [s]) rest = clqRows f done (s :: rest) ++ rest.map (fun y => (f s, f y)) := by
  induction done with
  | nil => simp [clqRows]
  | cons x xs ih => simp [clqRows, ih]

lemma clqRows_nil_right (f : ℕ → ℕ) (l : List ℕ) : clqRows f l [] = clqPairs f l := by
  have h := (clqPairs_append f l []).symm
  simpa [clqPairs] using h

lemma length_clqRows_le (f : ℕ → ℕ) (done rem : List ℕ) :
    (clqRows f done rem).length ≤ lsSq (done ++ rem).length := by
  have h := congrArg List.length (clqPairs_append f done rem)
  rw [List.length_append] at h
  have := length_clqPairs_le f (done ++ rem)
  unfold lsSq; wr_omega

private structure EmitCliqueInv (S : HGState) (vMark : List ℕ) (e : ℕ) (prevEs : List (ℕ × ℕ))
    (bufLen : ℕ) (done rem : List ℕ) (b : List ℕ) : Prop where
  split : S.eSlots e = done ++ rem
  sll : ValidSLL (rem.headD 0) S.eiNext S.incNext rem
  lenB : b.length = bufLen
  pref : b.take ((prevEs ++ clqRows (lsSlotIdx S.incV vMark) done rem).length +
      (prevEs ++ clqRows (lsSlotIdx S.incV vMark) done rem).length) =
    hgFlatPairs (prevEs ++ clqRows (lsSlotIdx S.incV vMark) done rem)

theorem lsEmitClique_meets {w : ℕ} {p : Program} {f rowP : ℕ}
    (hp : p.procs[f]? = some (lsEmitClique rowP))
    (hrow : Meets w p rowP ((lsEmitRowSpec w).withCost fun x _ => 60 * x.2.2.2.1.length + 40)) :
    Meets w p f ((lsEmitCliqueSpec w).withCost fun x _ =>
      lsEmitCliqueCost (x.2.1.toHGraph.inc x.2.2.2.1).card) := by
  sep_enter ⟨L, S, vMark, e, prevEs, buf⟩ with hV he hlenM hpref hcapB hvMW hdesc hvM heH hiV
    heiN hesP
  have ⟨he_lt, ha⟩ := hV.mem_edges_iff.mp he
  have he_cap : e < S.capE := lt_of_lt_of_le he_lt hV.edgeNext_le
  have ⟨hsll0, hlen0, _, hprops0⟩ := (hV.eSLL e he_cap).1 ha
  have hcard0 : (S.eSlots e).length = (S.toHGraph.inc e).card := by
    rw [hlen0, hV.eSize_eq_card_inc he]
  have hlen_eH := hV.len_eIncHead
  have hlen_iV := hV.len_incV
  have hlen_eiN := hV.len_eiNext
  have heH_g : S.eIncHead[e]'(by wr_omega) = S.eIncHead.getD e 0 :=
    (List.getD_eq_getElem _ _ _).symm
  sep_apply (hgOps_assn_unfold L { S with vMark := vMark })
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP)
  sep_step; sep_step; sep_step; sep_step; sep_step
  rw [heH_g] at hc; subst hc
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  sep_apply (hgOps_assn_unfold L { S with vMark := vMark }).symm
  wr_set g := lsSlotIdx S.incV vMark
  -- Registers: [descP, e, esPtr, mCur, vMarkP, eIncHeadP, incVP, eiNextP, c, u, iu, c2]
  sep_while (fun (q : List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
    let curEs := prevEs ++ clqRows g q.1 q.2.1
    (⟨[L.descP, e, esPtr, curEs.length, L.vMarkP, L.eIncHeadP, L.incVP, L.eiNextP,
       q.2.1.headD 0, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2],
      EmitCliqueInv S vMark e prevEs buf.length q.1 q.2.1 q.2.2.1,
      60 * lsSq q.2.1.length + 140 * q.2.1.length + 30,
      [hgAssn L { S with vMark := vMark }, Assn.list esPtr q.2.2.1]⟩ : SInv))
    (fun q => q.2.1.length)
    from ([], S.eSlots e, buf, 0, 0, 0)
    with ⟨done, rem, b, u_r, iu_r, c2_r⟩
  · cases rem with
    | nil => simp at hcond
    | cons s rest =>
      dsimp only [List.headD] at *
      have hs_in0 : s ∈ S.eSlots e := by rw [hinv.split]; simp
      have hs_b := hsll0.bounds s hs_in0
      have hs_lt : s < S.capI := lt_of_lt_of_le hs_b.2 hV.incNext_le
      have hv_lt : S.incV.getD s 0 < S.capV := (hprops0 s hs_in0).2
      have hlt_iV : s < S.incV.length := by wr_omega
      have hlt_vM : S.incV.getD s 0 < vMark.length := by wr_omega
      have hlt_eiN : s < S.eiNext.length := by wr_omega
      have hiV_g : S.incV[s]'hlt_iV = S.incV.getD s 0 := (List.getD_eq_getElem _ _ _).symm
      have hvM_g : vMark[S.incV.getD s 0]'hlt_vM = vMark.getD (S.incV.getD s 0) 0 :=
        (List.getD_eq_getElem _ _ _).symm
      have heiN_g : S.eiNext[s]'hlt_eiN = S.eiNext.getD s 0 := (List.getD_eq_getElem _ _ _).symm
      have htail : ValidSLL (S.eiNext.getD s 0) S.eiNext S.incNext rest := hinv.sll.tail
      have hvmw : vMark.getD (S.incV.getD s 0) 0 < 2 ^ w := hvMW _ hv_lt
      -- the slot index fits in a word
      have hgsW : g s < 2 ^ w := by dsimp only [g, lsSlotIdx]; wr_omega
      have hrest_lt : ∀ x ∈ rest, S.incV.getD x 0 < S.capV := fun x hx =>
        (hprops0 x (by rw [hinv.split]; simp [hx])).2
      have hlen_split : (S.eSlots e).length = done.length + rest.length + 1 := by
        rw [hinv.split]; simp; wr_omega
      have hrows_le := length_clqRows_le g (done ++ [s]) rest
      have hrows_eq := clqRows_concat g done rest s
      have hrows_len := congrArg List.length hrows_eq
      simp only [List.length_append, List.length_map] at hrows_len
      have hdr : (done ++ [s] ++ rest).length = (S.eSlots e).length := by
        rw [hinv.split]; simp
      rw [hdr] at hrows_le
      have hlb := hinv.lenB
      have hsq := lsSq_succ rest.length
      sep_apply (hgOps_assn_unfold L { S with vMark := vMark })
      sep_step; rw [hiV_g] at hu; subst hu
      sep_step; rw [hvM_g] at hiu; subst hiu
      sep_step; rw [heiN_g] at hc2; subst hc2
      rw [htail.head_eq]
      sep_apply (hgOps_assn_unfold L { S with vMark := vMark }).symm
      have hcapR : (prevEs ++ clqRows g done (s :: rest)).length + rest.length ≤
          prevEs.length + lsSq (S.toHGraph.inc e).card := by
        rw [← hcard0]; simp only [List.length_append]; wr_omega
      sep_step from (L, S, vMark, rest, g s, prevEs ++ clqRows g done (s :: rest), b) with hm hbl hbp
      all_goals try (exact htail.head_eq ▸ htail)
      all_goals try (exact hinv.pref)
      · sep_step
        sep_exists (done ++ [s], rest, buf', S.incV.getD s 0, g s, rest.headD 0)
        refine ⟨by rw [hinv.split]; simp, htail.head_eq ▸ htail, by rw [hbl, hlb], ?_⟩
        rw [hrows_eq, ← List.append_assoc]
        exact hbp
  · have hnil : rem = [] := by
      cases rem with
      | nil => rfl
      | cons s _ =>
        have h1 := (hinv.sll.bounds s List.mem_cons_self).1
        simp at hcond; wr_omega
    subst hnil
    have hdone : done = S.eSlots e := by simpa using hinv.split.symm
    subst hdone
    have hp2 := hinv.pref
    rw [clqRows_nil_right] at hp2
    have hlb := hinv.lenB
    rw [clqRows_nil_right]
    sep_run
  all_goals first
    | (simp [clqRows]; done)
    | rw [hsll0.head_eq]
    | exact ⟨rfl, hsll0.head_eq ▸ hsll0, rfl, by simpa [clqRows] using hpref⟩
    | (simp only [lsEmitCliqueCost, ← hcard0]; wr_omega)

end MinorDecomp

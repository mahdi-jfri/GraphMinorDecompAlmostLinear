module

public import MinorDecomp.Lean.LocalChipSecond
import MinorDecomp.Wram.FastArithHook

/-!
# The bookkeeping of the recursion of Korhonen's Lemma 7.3

The recursive program `lcRec` makes, on `I` and `X`, the calls on `I` and `X ∪ {v}` and on
`I ∪ inc(v)` and `X`. This file has the facts that the proof of
`lcRec` uses, so that the proof itself only follows the program:
* `lcRec_credit` and `lcRecCost_child₂`: the credits of a call pay for its own steps and for
  the two calls below it. The bound of the second call is `lcChild₂Bound`, which does not
  depend on `inc(v)`;
* `lcLeafCost_le_rec`: a call that does not branch has enough credits;
* `lcRec_room`: the second call has room for its output;
* `lcRecSpec`: the specification of `lcRec`, with the measure `lcMeasure` of the recursion;
* `lcEnc_out`: the words of the two outputs follow each other.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

/-- The bound on the cost of the second call below the call on `I` and `X`. -/
@[expose] def lcChild₂Bound (G : HGraph ℕ ℕ) (I X : List ℕ) (s kB r p T : ℕ) : ℕ :=
  220 * (2 * (T * (r + 1)) + 1) +
    chipTreeMaxNodes (s - lcInner G I) (kB + 1 - X.length) * lcNodeCost s kB r p T

lemma lcRecCost_child₂ {G : HGraph ℕ ℕ} {I I' X : List ℕ} {s kB r p T : ℕ}
    (hr : ∀ e ∈ I', (G.inc e).card ≤ r) (hl : I'.length ≤ 2 * T)
    (hlt : lcInner G I < lcInner G I') :
    lcRecCost G I' X s kB r p T ≤ lcChild₂Bound G I X s kB r p T := by
  have h1 := edgeSetWork_le_of_rank hr
  have h2 : I'.length * (r + 1) ≤ 2 * (T * (r + 1)) := by
    calc I'.length * (r + 1) ≤ (2 * T) * (r + 1) := Nat.mul_le_mul_right _ hl
      _ = 2 * (T * (r + 1)) := by ring
  have h3 : lcBound G s kB I' X ≤ chipTreeMaxNodes (s - lcInner G I) (kB + 1 - X.length) :=
    chipTreeMaxNodes_mono (by wr_omega) le_rfl
  have h4 := Nat.mul_le_mul_right (lcNodeCost s kB r p T) h3
  unfold lcRecCost lcChild₂Bound
  wr_omega

/-- **The credits of a call that branches.** -/
lemma lcRec_credit {G : HGraph ℕ ℕ} {I X : List ℕ} {v s kB r p T : ℕ}
    (hr : ∀ e ∈ I, (G.inc e).card ≤ r) (hIT : I.length ≤ T) (hk : X.length ≤ kB)
    (hs : lcInner G I ≤ s) :
    lcLeafCost G I s kB r p T + lcRecCost G I (X ++ [v]) s kB r p T + lcSecondCost T s r p +
      lcChild₂Bound G I X s kB r p T + 800 ≤ lcRecCost G I X s kB r p T := by
  obtain ⟨a, ha⟩ : ∃ a, s - lcInner G I = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, kB - X.length = b := ⟨_, rfl⟩
  have hB : lcBound G s kB I X = chipTreeMaxNodes (a + 1) (b + 1) := by
    unfold lcBound; congr 1 <;> wr_omega
  have hB1 : lcBound G s kB I (X ++ [v]) = chipTreeMaxNodes (a + 1) b := by
    simp only [lcBound, List.length_append, List.length_singleton]; congr 1 <;> wr_omega
  have hC : chipTreeMaxNodes (s - lcInner G I) (kB + 1 - X.length) =
      chipTreeMaxNodes a (b + 1) := by
    rw [ha, show kB + 1 - X.length = b + 1 by wr_omega]
  have hstep := chipTreeMaxNodes_step a b
  have h1 := edgeSetWork_le_of_rank hr
  have h2 : I.length * (r + 1) ≤ T * (r + 1) := Nat.mul_le_mul_right _ hIT
  obtain ⟨n, hn⟩ : ∃ n, n = lcNodeCost s kB r p T := ⟨_, rfl⟩
  have hm : chipTreeMaxNodes (a + 1) (b + 1) * n =
      n + chipTreeMaxNodes a (b + 1) * n + chipTreeMaxNodes (a + 1) b * n := by
    rw [← hstep]; ring
  unfold lcRecCost lcChild₂Bound lcLeafCost lcSecondCost lcPickCost
  rw [← hn, hB, hB1, hC, hm]
  unfold lcNodeCost at hn
  wr_omega

/-- A call that does not branch has enough credits. -/
lemma lcLeafCost_le_rec (G : HGraph ℕ ℕ) (I X : List ℕ) (s kB r p T : ℕ) :
    lcLeafCost G I s kB r p T + 800 ≤ lcRecCost G I X s kB r p T := by
  have hB : 0 < lcBound G s kB I X := one_le_chipTreeMaxNodes _ _
  have h : lcNodeCost s kB r p T ≤ lcBound G s kB I X * lcNodeCost s kB r p T :=
    Nat.le_mul_of_pos_left _ hB
  have hn : lcViolBound T s r p + lcPickCost s kB T + 1000 ≤ lcNodeCost s kB r p T := by
    unfold lcNodeCost lcPickCost; wr_omega
  unfold lcRecCost lcLeafCost
  wr_omega

/-- The second call has room for its output. -/
lemma lcRec_room {G : HGraph ℕ ℕ} {I X orest : List ℕ} {v s kB T : ℕ} {n : ℕ}
    (hout : lcBound G s kB I X * (T + 1) ≤ orest.length)
    (hn : n ≤ lcBound G s kB I (X ++ [v]) * (T + 1)) (hk : X.length ≤ kB)
    (hs : lcInner G I ≤ s) :
    chipTreeMaxNodes (s - lcInner G I) (kB + 1 - X.length) * (T + 1) ≤ (orest.drop n).length := by
  obtain ⟨a, ha⟩ : ∃ a, s - lcInner G I = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, kB - X.length = b := ⟨_, rfl⟩
  have hB : lcBound G s kB I X = chipTreeMaxNodes (a + 1) (b + 1) := by
    unfold lcBound; congr 1 <;> wr_omega
  have hB1 : lcBound G s kB I (X ++ [v]) = chipTreeMaxNodes (a + 1) b := by
    simp only [lcBound, List.length_append, List.length_singleton]; congr 1 <;> wr_omega
  have hC : chipTreeMaxNodes (s - lcInner G I) (kB + 1 - X.length) =
      chipTreeMaxNodes a (b + 1) := by
    rw [ha, show kB + 1 - X.length = b + 1 by wr_omega]
  have hstep := chipTreeMaxNodes_step a b
  have hm : chipTreeMaxNodes (a + 1) (b + 1) * (T + 1) =
      (T + 1) + chipTreeMaxNodes a (b + 1) * (T + 1) + chipTreeMaxNodes (a + 1) b * (T + 1) := by
    rw [← hstep]; ring
  rw [hB, hm] at hout
  rw [hB1] at hn
  rw [List.length_drop, hC]
  wr_omega

lemma lcEnc_out (W orest : List ℕ) (As₁ As₂ : List (List ℕ)) :
    W ++ lcEnc As₁ ++ lcEnc As₂ ++ (orest.drop (lcEnc As₁).length).drop (lcEnc As₂).length =
      W ++ lcEnc (As₁ ++ As₂) ++ orest.drop (lcEnc (As₁ ++ As₂)).length := by
  simp [lcEnc_append, List.drop_drop]

lemma length_lcEnc_of_ok {G : HGraph ℕ ℕ} {s kB T : ℕ} {I X : List ℕ} {As : List (List ℕ)}
    (h : LcOutOk G s kB T I X As) : (lcEnc As).length ≤ lcBound G s kB I X * (T + 1) :=
  (length_lcEnc_le fun A hA => (h.sound A hA).2.1).trans (Nat.mul_le_mul_right _ h.count)

/-! ## The specification of the recursion -/

/-- The input of `lcRec`. -/
structure LcRecIn where
  L : HGLayout
  S : HGState
  I : List ℕ
  irest : List ℕ
  X : List ℕ
  xrest : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  cb : List ℕ
  mb : List ℕ
  qb : List ℕ
  W : List ℕ
  orest : List ℕ
  s : ℕ
  kB : ℕ
  r : ℕ
  p : ℕ
  T : ℕ

/-- The facts that `lcRec` needs. -/
structure LcRecIn.Ok (w : ℕ) (x : LcRecIn) : Prop where
  hV : x.S.Valid
  hI : x.I.Nodup
  hIE : ∀ e ∈ x.I, e ∈ x.S.toHGraph.edges
  hX : x.X.Nodup
  hrk : x.S.toHGraph.rank ≤ x.r
  hT : x.p * (x.s + 1) ^ x.r ≤ x.T
  hn : 2 * x.T + 1 ≤ x.I.length + x.irest.length
  hxn : x.kB + 1 ≤ x.X.length + x.xrest.length
  hvO : x.r * (x.I.length + x.irest.length) ≤ x.vOut.length
  hbO : x.r * (x.I.length + x.irest.length) ≤ x.bdOut.length
  hcb : x.T + 1 ≤ x.cb.length
  hmb : x.mb.length = x.p + 1
  hqb : x.qb.length = x.T + 1
  hout : lcBound x.S.toHGraph x.s x.kB x.I x.X * (x.T + 1) ≤ x.orest.length
  hwI : x.I.length + x.irest.length + 2 < 2 ^ w
  hwk : x.kB + 2 < 2 ^ w
  hws : x.s + 2 < 2 ^ w
  hwT : x.T + 2 < 2 ^ w
  hwO : x.W.length + x.orest.length + 2 < 2 ^ w
  hA : LcAddrs w x.L x.S

/-- The measure of the recursion: each call below the call on `I` and `X` adds a vertex to `X`
or an inner vertex to `I`. -/
@[expose] def lcMeasure (x : LcRecIn) : ℕ :=
  (x.s + 1 - lcInner x.S.toHGraph x.I) + (x.kB + 1 - x.X.length)

/-- The two ways `lcRec` ends: with the output `As`, or with a violator. -/
@[expose] def LcRecOut (G : HGraph ℕ ℕ) (s kB T p : ℕ) (I X W orest : List ℕ) (c : ℕ)
    (mb' out' : List ℕ) (pos' : ℕ) : Prop :=
  (c = 0 ∧ ∃ As, LcOutOk G s kB T I X As ∧
      out' = W ++ lcEnc As ++ orest.drop (lcEnc As).length ∧ pos' = W.length + (lcEnc As).length) ∨
    (c = 1 ∧ mb'.Nodup ∧ G.IsMultViolator p mb'.toFinset)

/-- **The recursion of Lemma 7.3.** The arrays of `I` and `X` keep their prefixes `I` and `X`. -/
@[expose] def lcRecSpec (w : ℕ) : Spec LcRecIn where
  pre := fun x args => ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ)
      (cntP : ℕ) (mP : ℕ) (qP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ) (a0 : ℕ) (a1 : ℕ),
    ⌜args = [x.L.descP, iP, x.I.length, xP, x.X.length, vOutP, bdOutP, hdrP, cP, cntP, mP, qP,
        emP, outP, posP, x.s, x.kB, x.r, x.p, x.T] ∧ x.Ok w ∧
      iP + (x.I.length + x.irest.length) < 2 ^ w ∧ xP + (x.X.length + x.xrest.length) < 2 ^ w ∧
      vOutP + x.vOut.length < 2 ^ w ∧ bdOutP + x.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧
      cntP + (x.s + 1 + 1) < 2 ^ w ∧ qP + (x.T + 1) < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list emP (List.replicate x.S.capE 0) *
    Assn.list iP (x.I ++ x.irest) * Assn.list xP (x.X ++ x.xrest) *
    Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list cP x.cb * Assn.list cntP (List.replicate (x.s + 1 + 1) 0) * Assn.list mP x.mb *
    Assn.list qP x.qb * Assn.list outP (x.W ++ x.orest) * (posP ↦ x.W.length)
  post := fun x args c => ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ)
      (cntP : ℕ) (mP : ℕ) (qP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ) (a0 : ℕ) (a1 : ℕ)
      (irest' : List ℕ) (xrest' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ) (cb' : List ℕ)
      (mb' : List ℕ) (qb' : List ℕ) (out' : List ℕ) (pos' : ℕ),
    ⌜args = [x.L.descP, iP, x.I.length, xP, x.X.length, vOutP, bdOutP, hdrP, cP, cntP, mP, qP,
        emP, outP, posP, x.s, x.kB, x.r, x.p, x.T] ∧
      irest'.length = x.irest.length ∧ xrest'.length = x.xrest.length ∧
      vOut'.length = x.vOut.length ∧ bdOut'.length = x.bdOut.length ∧
      cb'.length = x.cb.length ∧ mb'.length = x.mb.length ∧ qb'.length = x.qb.length ∧
      out'.length = (x.W ++ x.orest).length ∧
      LcRecOut x.S.toHGraph x.s x.kB x.T x.p x.I x.X x.W x.orest c mb' out' pos'⌝ *
    hgAssn x.L x.S * Assn.list emP (List.replicate x.S.capE 0) *
    Assn.list iP (x.I ++ irest') * Assn.list xP (x.X ++ xrest') *
    Assn.list vOutP vOut' * Assn.list bdOutP bdOut' * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list cP cb' * Assn.list cntP (List.replicate (x.s + 1 + 1) 0) * Assn.list mP mb' *
    Assn.list qP qb' * Assn.list outP out' * (posP ↦ pos')

/-- **The recursion of Lemma 7.3, with the place of a violator.** For a closed set `R` of
hyperedges that contains `I`, a violator that `lcRec` finds lies in `R`. For `R` the set of all
hyperedges this is `lcRecSpec` (`lcRecSpecOn_univ`). -/
@[expose] def lcRecSpecOn (w : ℕ) (R : Set ℕ) : Spec LcRecIn where
  pre := fun x args => ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ)
      (cntP : ℕ) (mP : ℕ) (qP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ) (a0 : ℕ) (a1 : ℕ),
    ⌜args = [x.L.descP, iP, x.I.length, xP, x.X.length, vOutP, bdOutP, hdrP, cP, cntP, mP, qP,
        emP, outP, posP, x.s, x.kB, x.r, x.p, x.T] ∧ x.Ok w ∧
      (∀ e ∈ x.I, e ∈ R) ∧ x.S.toHGraph.IsClosedSet R ∧
      iP + (x.I.length + x.irest.length) < 2 ^ w ∧ xP + (x.X.length + x.xrest.length) < 2 ^ w ∧
      vOutP + x.vOut.length < 2 ^ w ∧ bdOutP + x.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧
      cntP + (x.s + 1 + 1) < 2 ^ w ∧ qP + (x.T + 1) < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list emP (List.replicate x.S.capE 0) *
    Assn.list iP (x.I ++ x.irest) * Assn.list xP (x.X ++ x.xrest) *
    Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list cP x.cb * Assn.list cntP (List.replicate (x.s + 1 + 1) 0) * Assn.list mP x.mb *
    Assn.list qP x.qb * Assn.list outP (x.W ++ x.orest) * (posP ↦ x.W.length)
  post := fun x args c => ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ)
      (cntP : ℕ) (mP : ℕ) (qP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ) (a0 : ℕ) (a1 : ℕ)
      (irest' : List ℕ) (xrest' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ) (cb' : List ℕ)
      (mb' : List ℕ) (qb' : List ℕ) (out' : List ℕ) (pos' : ℕ),
    ⌜args = [x.L.descP, iP, x.I.length, xP, x.X.length, vOutP, bdOutP, hdrP, cP, cntP, mP, qP,
        emP, outP, posP, x.s, x.kB, x.r, x.p, x.T] ∧
      irest'.length = x.irest.length ∧ xrest'.length = x.xrest.length ∧
      vOut'.length = x.vOut.length ∧ bdOut'.length = x.bdOut.length ∧
      cb'.length = x.cb.length ∧ mb'.length = x.mb.length ∧ qb'.length = x.qb.length ∧
      out'.length = (x.W ++ x.orest).length ∧
      LcRecOut x.S.toHGraph x.s x.kB x.T x.p x.I x.X x.W x.orest c mb' out' pos' ∧
      (c = 1 → ∀ e ∈ mb', e ∈ R)⌝ *
    hgAssn x.L x.S * Assn.list emP (List.replicate x.S.capE 0) *
    Assn.list iP (x.I ++ irest') * Assn.list xP (x.X ++ xrest') *
    Assn.list vOutP vOut' * Assn.list bdOutP bdOut' * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list cP cb' * Assn.list cntP (List.replicate (x.s + 1 + 1) 0) * Assn.list mP mb' *
    Assn.list qP qb' * Assn.list outP out' * (posP ↦ pos')

lemma lcRecSpecOn_univ (w : ℕ) : lcRecSpecOn w Set.univ = lcRecSpec w := by
  simp only [lcRecSpecOn, lcRecSpec, Set.mem_univ, implies_true, true_and, and_true,
    HGraph.isClosedSet_univ]

/-- `lcRec` meets `lcRecSpecOn w R` on the calls of measure below `N`. -/
abbrev LcRecBelowOn (w : ℕ) (R : Set ℕ) (p : Program) (f N : ℕ) : Prop :=
  Meets w p f (((lcRecSpecOn w R).withCost fun x _ =>
    lcRecCost x.S.toHGraph x.I x.X x.s x.kB x.r x.p x.T).below (fun x _ => lcMeasure x) N)

end MinorDecomp

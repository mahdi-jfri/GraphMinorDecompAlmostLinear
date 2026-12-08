module

public import MinorDecomp.Lean.LocalChipTail
import MinorDecomp.Wram.FastArithHook

/-!
# The recursion of Korhonen's Lemma 7.3

The program `lcRec` is the recursion of the proof of Lemma 7.3. On
the lists `I` and `X`, it lists every set `A` with `LcCond` for `I` and `X`, that is, every
set `A ⊇ I` of hyperedges with `|V(A)| ≤ s`, `X ⊆ bd(A)` and `λ(A) ≤ kB` such that each
internal component of `A` meets `I`. Or it finds a multiplicity-`p`-violator. Each output set `A` is
written as `|A|` followed by the hyperedges of `A` (`lcEnc`).

The program first runs `lcLeaf`. When this gives a vertex `v ∈ bd(I) \ X`, it calls itself on
`I` and `X ∪ {v}`, and then runs `lcTail`, which calls it on `I ∪ inc(v)` and `X`. The first
call adds a vertex to `X`, and the second adds an inner vertex to `I` (`card_inner_lt`). So the
measure `lcMeasure` goes down, and the number of calls is at most `lcBound`. The cost is
`lcRecCost`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

wram_def lcRec (leafP tailP self : ℕ)
    (descP, iP, iLen, xP, xLen, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, outP, posP, s, kB,
      r, p, T) {
  c := leafP(descP, iP, iLen, xP, xLen, vOutP, bdOutP, hdrP, cP, cntP, mP, outP, posP, s, kB, r,
    p, T)
  if c < 2 { return c }
  i := c - 2
  v := mem[bdOutP + i]
  mem[xP + xLen] := v
  x1 := xLen + 1
  c1 := self(descP, iP, iLen, xP, x1, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, outP, posP, s,
    kB, r, p, T)
  if c1 == 1 { return 1 }
  c3 := tailP(descP, v, iP, iLen, xP, xLen, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, outP,
    posP, s, kB, r, p, T)
  return c3
}

set_option maxHeartbeats 3000000 in
theorem lcRec_meetsOn {w : ℕ} {p : Program} {f g leafP secondP : ℕ} (R : Set ℕ)
    (hp : p.procs[f]? = some (lcRec leafP g f))
    (hpt : p.procs[g]? = some (lcTail secondP f))
    (hleaf : Meets w p leafP ((lcLeafSpecOn w R).withCost fun x _ =>
      lcLeafCost x.S.toHGraph x.I x.s x.kB x.r x.p x.T))
    (hsecond : Meets w p secondP ((lcSecondSpecOn w R).withCost fun x _ =>
      lcSecondCost x.T x.s x.r x.p)) :
    Meets w p f ((lcRecSpecOn w R).withCost fun x _ =>
      lcRecCost x.S.toHGraph x.I x.X x.s x.kB x.r x.p x.T) := by
  refine meets_of_below (fun x _ => lcMeasure x) hp fun N hN => ?_
  have htail := lcTail_meetsOn (N := N) R hpt hsecond hN
  sep_enter ⟨L, S, I, irest, X, xrest, vOut, bdOut, cb, mb, qb, W, orest, s, kB, r, p, T⟩
    with hmeas hOk hIR hRc hiP hxP hvOutP hbdOutP hhdrP hcntP hqP
  unfold lcMeasure at hmeas
  obtain ⟨hV, hI, hIE, hX, hrk, hT, hn, hxn, hvO, hbO, hcb, hmb, hqb, hout, hwI, hwk, hws, hwT,
    hwO, hA⟩ := hOk
  simp only at *
  have hlOk : (LcLeafIn.mk L S I irest X xrest vOut bdOut cb mb W orest s kB r p T).Ok w :=
    ⟨hV, hI, hIE, hX, hrk, hT, by dsimp only; wr_omega, hvO, hbO, hcb, hmb, hout,
      by dsimp only; wr_omega, hws, hwT, hwO, hA⟩
  sep_step from (LcLeafIn.mk L S I irest X xrest vOut bdOut cb mb W orest s kB r p T)
  have hlo : LcLeafOut (LcLeafIn.mk L S I irest X xrest vOut bdOut cb mb W orest s kB r p T)
    c bdOut' mb' out' pos' := by assumption
  have hlR : c = 1 → ∀ e ∈ mb', e ∈ R := by assumption
  simp only [LcLeafOut] at hlo
  have hvO' : vOut'.length = vOut.length := by assumption
  have hbO' : bdOut'.length = bdOut.length := by assumption
  have hcb' : cb'.length = cb.length := by assumption
  have hmb' : mb'.length = mb.length := by assumption
  have hlc := lcLeafCost_le_rec S.toHGraph I X s kB r p T
  sep_step
  · -- the call does not branch
    sep_run
    · rcases hlo with ⟨hc, As, hAs, ho, hpo⟩ | ⟨hc, hM, hMv⟩ | ⟨hc, -⟩
      · exact Or.inl ⟨hc, As, hAs, ho, hpo⟩
      · exact Or.inr ⟨hc, hM, hMv⟩
      · wr_omega
  · rcases hlo with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc2, hvbd, hvX, hcl, hVs, hIT, hXk, ho, hpo⟩
    · wr_omega
    · wr_omega
    subst ho hpo
    sep_step
    sep_step
    sep_step
    have hvb : v ∈ S.toHGraph.bd I.toFinset := by
      rw [hv, ← List.getD_eq_getElem _ 0 hcl]; exact hvbd
    have hvX' : v ∉ X := by rw [hv, ← List.getD_eq_getElem _ 0 hcl]; exact hvX
    clear hv hvbd hvX
    obtain ⟨a, t, hxr⟩ : ∃ a t, xrest = a :: t := List.exists_cons_of_length_pos (by wr_omega)
    subst hxr
    simp only [List.length_cons] at hxn hxP
    sep_step
    sep_apply (show Assn.list xP ((X ++ a :: t).set X.length v) = Assn.list xP ((X ++ [v]) ++ t) by
      simp)
    sep_step
    obtain rfl : x1 = (X ++ [v]).length := by simp; wr_omega
    have hX1 : (X ++ [v]).Nodup := List.nodup_append.mpr ⟨hX, List.nodup_singleton v,
      fun a ha b hb hab => by simp at hb; subst hb hab; exact hvX' ha⟩
    have hB1 : lcBound S.toHGraph s kB I (X ++ [v]) ≤ lcBound S.toHGraph s kB I X :=
      chipTreeMaxNodes_mono le_rfl (by simp; wr_omega)
    have hc1Ok : (LcRecIn.mk L S I irest (X ++ [v]) t vOut' bdOut' cb' mb' qb W orest s kB r p
        T).Ok w := ⟨hV, hI, hIE, hX1, hrk, hT, hn, by dsimp only; simp; wr_omega, by dsimp only; wr_omega,
      by dsimp only; wr_omega, by dsimp only; wr_omega, by dsimp only; wr_omega, hqb,
      (Nat.mul_le_mul_right _ hB1).trans hout, hwI, hwk, hws, hwT, hwO, hA⟩
    sep_step from (LcRecIn.mk L S I irest (X ++ [v]) t vOut' bdOut' cb' mb' qb W orest s kB r p T)
    rotate_left
    · unfold lcMeasure; dsimp only; simp only [List.length_append, List.length_singleton]; wr_omega
    have hrankI : ∀ e ∈ I, (S.toHGraph.inc e).card ≤ r := fun e he =>
      card_inc_le_of_rank hrk (hIE e he)
    have hinS : lcInner S.toHGraph I ≤ s := le_trans (lcInner_le _ _) hVs
    have hcred := lcRec_credit (v := v) (p := p) hrankI hIT hXk hinS
    have h14 : LcRecOut S.toHGraph s kB T p I (X ++ [v]) W orest c1 mb'_1 out' pos' := by
      assumption
    have h14R : c1 = 1 → ∀ e ∈ mb'_1, e ∈ R := by assumption
    sep_apply (show Assn.list xP (X ++ [v] ++ xrest') = Assn.list xP (X ++ v :: xrest') by simp)
    sep_step
    · have h14R' : 1 = 1 → ∀ e ∈ mb'_1, e ∈ R := fun _ => h14R hcond_1
      sep_run
      rcases h14 with ⟨hc, -⟩ | ⟨-, hM, hMv⟩
      · wr_omega
      · exact Or.inr ⟨rfl, hM, hMv⟩
    · sep_step
      rcases h14 with ⟨-, As₁, hAs₁, ho₁, hpo₁⟩ | ⟨hc, -⟩
      swap
      · wr_omega
      subst ho₁ hpo₁
      have hIs : I.toFinset ⊆ S.toHGraph.edges := fun e he => hIE e (List.mem_toFinset.mp he)
      have hA₁ := length_lcEnc_of_ok hAs₁
      have hA₁' : (lcEnc As₁).length ≤ orest.length :=
        hA₁.trans ((Nat.mul_le_mul_right _ hB1).trans hout)
      have hir : irest'.length = irest.length := by assumption
      have htOk : (LcTailIn.mk L S v I irest' X (v :: xrest') vOut'_1 bdOut'_1 cb'_1 mb'_1 qb'
          (W ++ lcEnc As₁) (orest.drop (lcEnc As₁).length) s kB r p T).Ok w := by
        refine ⟨hV, hI, hIE, hX, hrk, hT, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          lcRec_room hout hA₁ hXk hinS, ?_, hwk, hws, hwT, ?_, hA, hvb, hVs, hIT, hXk⟩ <;>
          dsimp only <;>
          (try simp only [List.length_cons, List.length_append, List.length_drop]) <;>
          (try rw [hir]) <;> wr_omega
      sep_apply (show (posP ↦ W.length + (lcEnc As₁).length) =
        (posP ↦ (W ++ lcEnc As₁).length) by simp)
      sep_step from (LcTailIn.mk L S v I irest' X (v :: xrest') vOut'_1 bdOut'_1 cb'_1 mb'_1 qb'
          (W ++ lcEnc As₁) (orest.drop (lcEnc As₁).length) s kB r p T)
      have h23 : LcTailOut S.toHGraph s kB T p I X v (W ++ lcEnc As₁)
          (orest.drop (lcEnc As₁).length) c3 mb'_2 out' pos' := by assumption
      have h23R : c3 = 1 → ∀ e ∈ mb'_2, e ∈ R := by assumption
      sep_run
      rcases h23 with ⟨hc, As₂, hs₂, hc₂, hn₂, ho, hpo⟩ | ⟨hc, hM, hMv⟩
      · refine Or.inl ⟨hc, As₁ ++ As₂, LcOutOk.branch hVs hXk hvb hvX' hAs₁ hs₂ hc₂ hn₂, ?_, ?_⟩
        · rw [ho, lcEnc_out]
        · rw [hpo]; simp [lcEnc_append]; wr_omega
      · exact Or.inr ⟨hc, hM, hMv⟩


theorem lcRec_meets {w : ℕ} {p : Program} {f g leafP secondP : ℕ}
    (hp : p.procs[f]? = some (lcRec leafP g f))
    (hpt : p.procs[g]? = some (lcTail secondP f))
    (hleaf : Meets w p leafP ((lcLeafSpec w).withCost fun x _ =>
      lcLeafCost x.S.toHGraph x.I x.s x.kB x.r x.p x.T))
    (hsecond : Meets w p secondP ((lcSecondSpec w).withCost fun x _ =>
      lcSecondCost x.T x.s x.r x.p)) :
    Meets w p f ((lcRecSpec w).withCost fun x _ =>
      lcRecCost x.S.toHGraph x.I x.X x.s x.kB x.r x.p x.T) := by
  rw [← lcRecSpecOn_univ]
  rw [← lcLeafSpecOn_univ] at hleaf
  rw [← lcSecondSpecOn_univ] at hsecond
  exact lcRec_meetsOn _ hp hpt hleaf hsecond

end MinorDecomp

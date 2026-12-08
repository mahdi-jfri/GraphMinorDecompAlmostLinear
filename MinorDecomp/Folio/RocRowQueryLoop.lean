module

public import MinorDecomp.Folio.RocRowQueryOne
import MinorDecomp.Wram.FastArithHook

/-!
# Full canonical-row query loop (`RocRowQueryLoop`)

Implements and verifies `rocQueryLoop`, which iterates `rocQueryOneRow` across every entry in
`rocQueryTable a d'` and establishes `IsRocQueryOutput` at exit.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Irreducible loop wrappers and pure invariant-step lemmas -/

/-- Irreducible wrappers keeping `dedupCanonSpecs`, `rocQueryTable`, and row bounds opaque to
`assumption` / `sep_frame` inside `sep_for`. -/
@[irreducible] private def rocLoopSpecs (a d' : ℕ) : List (RowSpec a d') :=
  dedupCanonSpecs a d'

@[irreducible] private def rocLoopTableBody (a d' : ℕ) : List ℕ :=
  (dedupCanonSpecs a d').flatMap (rocQueryEntry a d')

@[irreducible] private def rocLoopPrefixList (a d' i : ℕ) : List ℕ :=
  ((dedupCanonSpecs a d').take i).flatMap (rocQueryEntry a d')

@[irreducible] private def rocLoopSuffixList (a d' i : ℕ) : List ℕ :=
  ((dedupCanonSpecs a d').drop (i + 1)).flatMap (rocQueryEntry a d')

@[irreducible] private def rocLoopPrefixLen (a d' i : ℕ) : ℕ :=
  ((dedupCanonSpecs a d').take i).flatMap (rocQueryEntry a d') |>.length

@[irreducible] private def rocLoopRemSp (C_bq : ℕ × List ℕ → ℕ) (b a d' n' m' dSz i : ℕ) : ℕ :=
  ((dedupCanonSpecs a d').drop i |>.map (rocQueryRowSpace C_bq b a d' n' m' dSz)).sum

@[irreducible] private def rocLoopRemTm (C_bq : ℕ × List ℕ → ℕ) (b a d' n' m' dSz i : ℕ) : ℕ :=
  ((dedupCanonSpecs a d').drop i |>.map fun s => rocQueryRowTime C_bq b a d' n' m' dSz s + 60).sum

@[irreducible] private def rocLoopRemOC (a d' n' i : ℕ) : ℕ :=
  ((dedupCanonSpecs a d').drop i |>.map (rocQueryRowOutCap a d' n')).sum

private lemma rocLoopSpecs_eq (a d' : ℕ) : rocLoopSpecs a d' = dedupCanonSpecs a d' := by
  unfold rocLoopSpecs; rfl

private lemma rocLoopPrefixLen_zero (a d' : ℕ) : rocLoopPrefixLen a d' 0 = 0 := by
  unfold rocLoopPrefixLen; simp

private lemma rocLoopTable_split (qtPtr a d' : ℕ) :
    Assn.list qtPtr (rocQueryTable a d') =
      (qtPtr ↦ (rocLoopSpecs a d').length) * Assn.list (qtPtr + 1) (rocLoopTableBody a d') := by
  unfold rocQueryTable rocLoopSpecs rocLoopTableBody
  rw [Assn.list_cons]

private lemma rocLoopTable_len (a d' : ℕ) :
    (rocQueryTable a d').length = 1 + (rocLoopTableBody a d').length := by
  unfold rocQueryTable rocLoopTableBody; simp; wr_omega

private lemma rocLoopTableBody_split {a d' i : ℕ} (qtPtr : ℕ)
    (hi : i < (rocLoopSpecs a d').length) :
    let spec := (rocLoopSpecs a d')[i]'hi
    Assn.list (qtPtr + 1) (rocLoopTableBody a d') =
      Assn.list (qtPtr + 1) (rocLoopPrefixList a d' i) *
      Assn.list (qtPtr + 1 + rocLoopPrefixLen a d' i) (rocQueryEntry a d' spec) *
      Assn.list (qtPtr + 1 + rocLoopPrefixLen a d' i + (rocQueryEntry a d' spec).length)
        (rocLoopSuffixList a d' i) := by
  have hi' : i < (dedupCanonSpecs a d').length := by rwa [← rocLoopSpecs_eq]
  have hsp := flatMap_rocQueryEntry_split (a := a) (d' := d') hi'
  dsimp only
  unfold rocLoopTableBody rocLoopPrefixList rocLoopSuffixList rocLoopPrefixLen
  have hspec : (rocLoopSpecs a d')[i]'hi = (dedupCanonSpecs a d')[i]'hi' := by
    simp [rocLoopSpecs]
  rw [hspec]
  conv_lhs => rw [hsp]
  rw [Assn.list_append, Assn.list_append, List.length_append]
  simp only [Nat.add_assoc]

private lemma rocLoopPrefixLen_step {a d' i : ℕ} (hi : i < (rocLoopSpecs a d').length) :
    rocLoopPrefixLen a d' i + (rocQueryEntry a d' ((rocLoopSpecs a d')[i]'hi)).length =
      rocLoopPrefixLen a d' (i + 1) := by
  have hi' : i < (dedupCanonSpecs a d').length := by rwa [← rocLoopSpecs_eq]
  unfold rocLoopPrefixLen
  have hspec : (rocLoopSpecs a d')[i]'hi = (dedupCanonSpecs a d')[i]'hi' := by simp [rocLoopSpecs]
  rw [hspec, List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some,
    List.flatMap_append, List.flatMap_singleton, List.length_append]

private lemma rocLoopPrefixLen_le {a d' i : ℕ} (hi : i < (rocLoopSpecs a d').length) :
    1 + rocLoopPrefixLen a d' i + (rocQueryEntry a d' ((rocLoopSpecs a d')[i]'hi)).length ≤
      1 + (rocLoopTableBody a d').length := by
  have hi' : i < (dedupCanonSpecs a d').length := by rwa [← rocLoopSpecs_eq]
  have hsp := flatMap_rocQueryEntry_split (a := a) (d' := d') hi'
  have hspec : (rocLoopSpecs a d')[i]'hi = (dedupCanonSpecs a d')[i]'hi' := by simp [rocLoopSpecs]
  rw [hspec]
  unfold rocLoopTableBody rocLoopPrefixLen
  have hlen : ((dedupCanonSpecs a d').flatMap (rocQueryEntry a d')).length =
      (((dedupCanonSpecs a d').take i).flatMap (rocQueryEntry a d')).length +
      (rocQueryEntry a d' ((dedupCanonSpecs a d')[i]'hi')).length +
      (((dedupCanonSpecs a d').drop (i + 1)).flatMap (rocQueryEntry a d')).length := by
    rw [hsp, List.length_append, List.length_append]
  wr_omega

private lemma rocLoopRemSp_zero (C_bq : ℕ × List ℕ → ℕ) (b a d' n' m' dSz : ℕ) :
    rocLoopRemSp C_bq b a d' n' m' dSz 0 =
      ((dedupCanonSpecs a d').map (rocQueryRowSpace C_bq b a d' n' m' dSz)).sum := by
  unfold rocLoopRemSp; simp

private lemma rocLoopRemSp_step (C_bq : ℕ × List ℕ → ℕ) (b a d' n' m' dSz i : ℕ)
    (hi : i < (rocLoopSpecs a d').length) :
    rocLoopRemSp C_bq b a d' n' m' dSz i =
      rocQueryRowSpace C_bq b a d' n' m' dSz ((rocLoopSpecs a d')[i]'hi) +
      rocLoopRemSp C_bq b a d' n' m' dSz (i + 1) := by
  have hi' : i < (dedupCanonSpecs a d').length := by rwa [← rocLoopSpecs_eq]
  have hspec : (rocLoopSpecs a d')[i]'hi = (dedupCanonSpecs a d')[i]'hi' := by simp [rocLoopSpecs]
  rw [hspec]; unfold rocLoopRemSp
  rw [List.drop_eq_getElem_cons hi', List.map_cons, List.sum_cons]

private lemma rocLoopRemSp_end (C_bq : ℕ × List ℕ → ℕ) (b a d' n' m' dSz : ℕ) :
    rocLoopRemSp C_bq b a d' n' m' dSz (rocLoopSpecs a d').length = 0 := by
  unfold rocLoopRemSp rocLoopSpecs; rw [List.drop_of_length_le le_rfl]; simp

private lemma rocLoopRemTm_step (C_bq : ℕ × List ℕ → ℕ) (b a d' n' m' dSz i : ℕ)
    (hi : i < (rocLoopSpecs a d').length) :
    rocLoopRemTm C_bq b a d' n' m' dSz i =
      rocQueryRowTime C_bq b a d' n' m' dSz ((rocLoopSpecs a d')[i]'hi) + 60 +
      rocLoopRemTm C_bq b a d' n' m' dSz (i + 1) := by
  have hi' : i < (dedupCanonSpecs a d').length := by rwa [← rocLoopSpecs_eq]
  have hspec : (rocLoopSpecs a d')[i]'hi = (dedupCanonSpecs a d')[i]'hi' := by simp [rocLoopSpecs]
  rw [hspec]; unfold rocLoopRemTm
  rw [List.drop_eq_getElem_cons hi', List.map_cons, List.sum_cons]

private lemma rocLoopRemOC_zero (a d' n' : ℕ) :
    rocLoopRemOC a d' n' 0 = ((dedupCanonSpecs a d').map (rocQueryRowOutCap a d' n')).sum := by
  unfold rocLoopRemOC; simp

private lemma rocLoopRemOC_step (a d' n' i : ℕ) (hi : i < (rocLoopSpecs a d').length) :
    rocLoopRemOC a d' n' i =
      rocQueryRowOutCap a d' n' ((rocLoopSpecs a d')[i]'hi) + rocLoopRemOC a d' n' (i + 1) := by
  have hi' : i < (dedupCanonSpecs a d').length := by rwa [← rocLoopSpecs_eq]
  have hspec : (rocLoopSpecs a d')[i]'hi = (dedupCanonSpecs a d')[i]'hi' := by simp [rocLoopSpecs]
  rw [hspec]; unfold rocLoopRemOC
  rw [List.drop_eq_getElem_cons hi', List.map_cons, List.sum_cons]

private lemma rocLoopRemOC_end (a d' n' : ℕ) :
    rocLoopRemOC a d' n' (rocLoopSpecs a d').length = 0 := by
  unfold rocLoopRemOC rocLoopSpecs; rw [List.drop_of_length_le le_rfl]; simp

private lemma rocLoop_entry_credits (C_bq : ℕ × List ℕ → ℕ) (b a d' n' m' dSz : ℕ) :
    (((dedupCanonSpecs a d').map fun s => rocQueryRowTime C_bq b a d' n' m' dSz s + 75).sum + 80 : ℤ) -
      20 - (((rocLoopSpecs a d').length - 0) * 9 + 8 : ℕ) -
      (rocLoopRemTm C_bq b a d' n' m' dSz 0 + 45 : ℤ) ≥ 0 := by
  unfold rocLoopRemTm rocLoopSpecs
  rw [List.drop_zero]
  have hsum_add : ∀ (k : ℕ) (ls : List (RowSpec a d')),
      ((ls.map fun s => rocQueryRowTime C_bq b a d' n' m' dSz s + k).sum : ℤ) =
      (ls.map (Nat.cast ∘ rocQueryRowTime C_bq b a d' n' m' dSz)).sum +
        (ls.length : ℤ) * (k : ℤ) := by
    intro k ls; induction ls with
    | nil => simp
    | cons s rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply,
        Nat.cast_add, Nat.cast_one] at ih ⊢
      rw [ih]; ring
  have h1 := hsum_add 60 (dedupCanonSpecs a d')
  have h2 := hsum_add 75 (dedupCanonSpecs a d')
  push_cast at h1 h2 ⊢
  wr_omega

/-- Bundled pure invariant of `rocQueryLoop` at iteration `i`. -/
private def RocLoopInv (mode : ℕ) (c : RocQueryCtx) (hSnd : c.S.Nodup) (hSlen : c.S.length = c.a)
    (i : ℕ) (hits : List (RowSpec c.a c.d' × RowWitness)) : Prop :=
  (hits.map Prod.fst).Sublist ((dedupCanonSpecs c.a c.d').take i) ∧
  (∀ p ∈ hits,
    (p.1.rocToConcreteRow.toRow c.S hSnd (by rw [hSlen]; exact p.1.rocToConcreteRow_isValid)).HasModelOn c.J c.U ∧
    (mode ≠ 0 → p.2.IsValid c.J c.S p.1.rocToConcreteRow)) ∧
  (∀ s ∈ (dedupCanonSpecs c.a c.d').take i,
    (s.rocToConcreteRow.toRow c.S hSnd (by rw [hSlen]; exact s.rocToConcreteRow_isValid)).HasModelOn c.J c.U →
      s ∈ hits.map Prod.fst)

private lemma rocLoopInv_len_le {mode : ℕ} {c : RocQueryCtx} {hSnd : c.S.Nodup} {hSlen : c.S.length = c.a}
    {i : ℕ} {hits : List (RowSpec c.a c.d' × RowWitness)}
    (hinv : RocLoopInv mode c hSnd hSlen i hits) : hits.length ≤ i := by
  have := hinv.1.length_le
  simp only [List.length_map, List.length_take] at this
  wr_omega

private lemma rocLoopInv_hit {mode : ℕ} {c : RocQueryCtx} {hSnd : c.S.Nodup} {hSlen : c.S.length = c.a}
    {i : ℕ} {hits : List (RowSpec c.a c.d' × RowWitness)}
    (hi : i < (rocLoopSpecs c.a c.d').length)
    (hinv : RocLoopInv mode c hSnd hSlen i hits)
    {W : RowWitness}
    (hmod : (((rocLoopSpecs c.a c.d')[i]'hi).rocToConcreteRow.toRow c.S hSnd
      (by rw [hSlen]; exact ((rocLoopSpecs c.a c.d')[i]'hi).rocToConcreteRow_isValid)).HasModelOn c.J c.U)
    (hW : mode ≠ 0 → W.IsValid c.J c.S ((rocLoopSpecs c.a c.d')[i]'hi).rocToConcreteRow) :
    RocLoopInv mode c hSnd hSlen (i + 1) (hits ++ [((rocLoopSpecs c.a c.d')[i]'hi, W)]) := by
  have hi' : i < (dedupCanonSpecs c.a c.d').length := by rwa [← rocLoopSpecs_eq]
  have hspec : (rocLoopSpecs c.a c.d')[i]'hi = (dedupCanonSpecs c.a c.d')[i]'hi' := by simp [rocLoopSpecs]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_append, List.map_singleton, List.take_add_one, List.getElem?_eq_getElem hi',
      Option.toList_some, hspec]
    exact hinv.1.append (List.Sublist.refl _)
  · intro p hp
    rw [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact hinv.2.1 p hp
    · exact ⟨hmod, hW⟩
  · intro s hs hms
    rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some,
      List.mem_append, List.mem_singleton] at hs
    rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton, hspec]
    rcases hs with hs | rfl
    · exact Or.inl (hinv.2.2 s hs hms)
    · exact Or.inr rfl

private lemma rocLoopInv_miss {mode : ℕ} {c : RocQueryCtx} {hSnd : c.S.Nodup} {hSlen : c.S.length = c.a}
    {i : ℕ} {hits : List (RowSpec c.a c.d' × RowWitness)}
    (hi : i < (rocLoopSpecs c.a c.d').length)
    (hinv : RocLoopInv mode c hSnd hSlen i hits)
    (hnomod : ¬ (((rocLoopSpecs c.a c.d')[i]'hi).rocToConcreteRow.toRow c.S hSnd
      (by rw [hSlen]; exact ((rocLoopSpecs c.a c.d')[i]'hi).rocToConcreteRow_isValid)).HasModelOn c.J c.U) :
    RocLoopInv mode c hSnd hSlen (i + 1) hits := by
  have hi' : i < (dedupCanonSpecs c.a c.d').length := by rwa [← rocLoopSpecs_eq]
  have hspec : (rocLoopSpecs c.a c.d')[i]'hi = (dedupCanonSpecs c.a c.d')[i]'hi' := by simp [rocLoopSpecs]
  refine ⟨?_, hinv.2.1, ?_⟩
  · rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some]
    exact hinv.1.trans (List.sublist_append_left _ _)
  · intro s hs hms
    rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some,
      List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact hinv.2.2 s hs hms
    · exact absurd hms (hspec ▸ hnomod)

/-! ## Section 2: Full row-query loop (`rocQueryLoop`) and soundness -/

/-- Loop over every canonical row in `rocQueryTable a d'` at `qtPtr`, calling `oneRowP` for each,
writing the final hit count at `outBuf`, storing `[outLen, endHp]` at `resPtr[0..1]`, and
returning `endHp`. -/
wram_def rocQueryLoop (oneRowP : ℕ) (mode, ctx, qtPtr, outBuf, hp0, resPtr) {
  numRows := mem[qtPtr]
  pos := qtPtr + 1
  outCur := outBuf + 1
  curHp := hp0
  hits := 0
  for i in 0 .. numRows {
    ign := oneRowP(mode, ctx, pos, outCur, curHp, resPtr)
    pos := mem[resPtr]
    outCur := mem[resPtr + 1]
    curHp := mem[resPtr + 2]
    hit := mem[resPtr + 3]
    if hit {
      hits := hits + 1
    }
    skip
  }
  mem[outBuf] := hits
  mem[resPtr] := outCur - outBuf
  mem[resPtr + 1] := curHp
  return curHp
}

/-- Specification of `rocQueryLoop`. -/
def rocQueryLoopSpec (w : ℕ) (C_bq : ℕ × List ℕ → ℕ) :
    Spec (ℕ × RocQueryCtx × ℕ × ℕ) where
  pre := fun (mode, c, outCap, remHp) args =>
    ⨆ (ctx : ℕ) (qtPtr : ℕ) (outBuf : ℕ) (hp0 : ℕ) (resPtr : ℕ) (res0 : List ℕ),
    let G' := inducedSubgraph c.J c.U
    let D' := renumberInducedTD c.U c.D
    let specs := dedupCanonSpecs c.a c.d'
    let totSp := (specs.map (rocQueryRowSpace C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D'))).sum
    let totTm := (specs.map fun s => rocQueryRowTime C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D') s + 75).sum + 80
    ⌜args = [mode, ctx, qtPtr, outBuf, hp0, resPtr] ∧
      rocQueryCtxValid w c ∧
      folioOn c.J c.U c.S.toFinset c.d' = folio c.J c.S.toFinset c.d' ∧
      res0.length = 4 ∧
      1 + (specs.map (rocQueryRowOutCap c.a c.d' G'.n)).sum ≤ outCap ∧
      qtPtr + (rocQueryTable c.a c.d').length < 2 ^ w ∧
      outBuf + outCap < 2 ^ w ∧
      hp0 + totSp + remHp < 2 ^ w ∧
      resPtr + 4 < 2 ^ w ∧
      G'.n < 2 ^ w ∧ (c.a + c.d') + 1 < 2 ^ w ∧ specs.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    rocQueryCtxAssn c ctx *
    Assn.list qtPtr (rocQueryTable c.a c.d') *
    Assn.free outBuf outCap *
    Assn.free hp0 (totSp + remHp) *
    Assn.list resPtr res0 *
    $ (totTm : ℤ)
  post := fun (mode, c, outCap, remHp) args endHp =>
    ⨆ (ctx : ℕ) (qtPtr : ℕ) (outBuf : ℕ) (hp0 : ℕ) (resPtr : ℕ)
      (out : List ℕ) (r2 : ℕ) (r3 : ℕ),
    let G' := inducedSubgraph c.J c.U
    let D' := renumberInducedTD c.U c.D
    let specs := dedupCanonSpecs c.a c.d'
    let totSp := (specs.map (rocQueryRowSpace C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D'))).sum
    ⌜args = [mode, ctx, qtPtr, outBuf, hp0, resPtr] ∧
      hp0 ≤ endHp ∧ endHp ≤ hp0 + totSp ∧
      out.length ≤ outCap ∧
      IsRocQueryOutput mode c.J c.S c.d' out⌝ *
    rocQueryCtxAssn c ctx *
    Assn.list qtPtr (rocQueryTable c.a c.d') *
    Assn.list outBuf out *
    Assn.free (outBuf + out.length) (outCap - out.length) *
    Assn.block hp0 (endHp - hp0) *
    Assn.free endHp remHp *
    Assn.list resPtr [out.length, endHp, r2, r3]

theorem rocQueryLoop_meets {w : ℕ} {p : Program} {f oneRowP : ℕ} {C_bq : ℕ × List ℕ → ℕ}
    (hp : p.procs[f]? = some (rocQueryLoop oneRowP))
    (hone : Meets w p oneRowP (rocQueryOneRowSpec w C_bq)) :
    Meets w p f (rocQueryLoopSpec w C_bq) := by
  sep_enter ⟨mode, c, outCap, remHp⟩
    with hctx hfol hresLen houtCap hqtW houtW hhpW hresW hn'W hadW hspLenW hw1
  wr_set G' := inducedSubgraph c.J c.U
  wr_set D' := renumberInducedTD c.U c.D
  have hSnd : c.S.Nodup := hctx.2.2.1
  have hSlen : c.S.length = c.a := hctx.2.2.2.2.1
  have hspLenW' : (rocLoopSpecs c.a c.d').length < 2 ^ w := by rwa [rocLoopSpecs_eq]
  have houtCap' : 1 + rocLoopRemOC c.a c.d' G'.n 0 ≤ outCap := by
    rwa [rocLoopRemOC_zero]
  have hhpW' : hp0 + rocLoopRemSp C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D') 0 + remHp < 2 ^ w := by
    rwa [rocLoopRemSp_zero]
  have hqtW' : qtPtr + (1 + (rocLoopTableBody c.a c.d').length) < 2 ^ w := by
    rwa [← rocLoopTable_len]
  have hqt_pos : 1 ≤ 1 + (rocLoopTableBody c.a c.d').length := by wr_omega
  have hout0 : Assn.free outBuf outCap =
      (outBuf ↦ 0) * Assn.free (outBuf + 1) (outCap - 1) := by
    conv_lhs => rw [show outCap = (outCap - 1) + 1 by wr_omega, Assn.free_succ]
  sep_apply (rocLoopTable_split qtPtr c.a c.d')
  sep_apply hout0
  clear hqtW houtCap hhpW hspLenW
  sep_step -- numRows := mem[qtPtr]
  subst hnumRows
  sep_step -- pos := qtPtr + 1
  sep_step -- outCur := outBuf + 1
  sep_step -- curHp := hp0
  sep_step -- hits := 0
  have hinit_out : Assn.free (outBuf + 1) (outCap - 1) =
      Assn.list (outBuf + 1) (rocHitBytes mode (([] : List (RowSpec c.a c.d' × RowWitness)).map fun p => (p.1.rocToConcreteRow, p.2))) *
      Assn.free (outBuf + 1 + (rocHitBytes mode (([] : List (RowSpec c.a c.d' × RowWitness)).map fun p => (p.1.rocToConcreteRow, p.2))).length)
        (outCap - (1 + (rocHitBytes mode (([] : List (RowSpec c.a c.d' × RowWitness)).map fun p => (p.1.rocToConcreteRow, p.2))).length)) := by
    simp [rocHitBytes_nil]
  have hinit_blk : Assn.free hp0
      (((dedupCanonSpecs c.a c.d').map (rocQueryRowSpace C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D'))).sum + remHp) =
      Assn.block hp0 (hp0 - hp0) * Assn.free hp0 (rocLoopRemSp C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D') 0 + remHp) := by
    rw [rocLoopRemSp_zero]; simp
  sep_apply hinit_out
  sep_apply hinit_blk
  sep_for (fun i (st : List (RowSpec c.a c.d' × RowWitness) × ℕ × List ℕ × ℕ × ℕ) =>
    let hits := st.1
    let curHp := st.2.1
    let resCur := st.2.2.1
    let hitBytes := rocHitBytes mode (hits.map fun p => (p.1.rocToConcreteRow, p.2))
    let posI := qtPtr + 1 + rocLoopPrefixLen c.a c.d' i
    ⟨[mode, ctx, qtPtr, outBuf, hp0, resPtr, (rocLoopSpecs c.a c.d').length, posI,
      outBuf + 1 + hitBytes.length, curHp, hits.length, i, st.2.2.2.1, st.2.2.2.2],
     i ≤ (rocLoopSpecs c.a c.d').length ∧
       hp0 ≤ curHp ∧ curHp + rocLoopRemSp C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D') i ≤
         hp0 + rocLoopRemSp C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D') 0 ∧
       1 + hitBytes.length + rocLoopRemOC c.a c.d' G'.n i ≤ outCap ∧
       resCur.length = 4 ∧
       RocLoopInv mode c hSnd hSlen i hits,
     rocLoopRemTm C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D') i + 45,
     [rocQueryCtxAssn c ctx,
      qtPtr ↦ (rocLoopSpecs c.a c.d').length,
      Assn.list (qtPtr + 1) (rocLoopTableBody c.a c.d'),
      outBuf ↦ 0,
      Assn.list (outBuf + 1) hitBytes,
      Assn.free (outBuf + 1 + hitBytes.length) (outCap - (1 + hitBytes.length)),
      Assn.block hp0 (curHp - hp0),
      Assn.free curHp (rocLoopRemSp C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D') i + remHp),
      Assn.list resPtr resCur]⟩)
    with ⟨hits, curHp, resCur, ignR, hitR⟩
  · wr_set spec := (rocLoopSpecs c.a c.d')[i]'hhi
    wr_set hitBytes := rocHitBytes mode (hits.map fun p => (p.1.rocToConcreteRow, p.2))
    have hqt_step := rocLoopTableBody_split qtPtr hhi
    have hpLen_le : 1 + rocLoopPrefixLen c.a c.d' i + (rocQueryEntry c.a c.d' spec).length ≤
        1 + (rocLoopTableBody c.a c.d').length := rocLoopPrefixLen_le hhi
    have hpos_i1 : qtPtr + 1 + rocLoopPrefixLen c.a c.d' i + (rocQueryEntry c.a c.d' spec).length =
        qtPtr + 1 + rocLoopPrefixLen c.a c.d' (i + 1) := by
      rw [Nat.add_assoc (qtPtr + 1), rocLoopPrefixLen_step hhi]
    have hremSp_step : rocLoopRemSp C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D') i =
        rocQueryRowSpace C_bq c.b c.a c.d' (inducedSubgraph c.J c.U).n (inducedSubgraph c.J c.U).m
          (Mso.decompSize (renumberInducedTD c.U c.D)) spec +
        rocLoopRemSp C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D') (i + 1) :=
      rocLoopRemSp_step C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D') i hhi
    have hremTm_step : rocLoopRemTm C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D') i =
        rocQueryRowTime C_bq c.b c.a c.d' (inducedSubgraph c.J c.U).n (inducedSubgraph c.J c.U).m
          (Mso.decompSize (renumberInducedTD c.U c.D)) spec + 60 +
        rocLoopRemTm C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D') (i + 1) :=
      rocLoopRemTm_step C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D') i hhi
    have hremOC_step : rocLoopRemOC c.a c.d' G'.n i =
        rocQueryRowOutCap c.a c.d' (inducedSubgraph c.J c.U).n spec + rocLoopRemOC c.a c.d' G'.n (i + 1) :=
      rocLoopRemOC_step c.a c.d' G'.n i hhi
    have hrN_w : spec.rN + 1 < 2 ^ w := by have := spec.rN_le; wr_omega
    have hhits_lt : hits.length ≤ i := rocLoopInv_len_le hinv_5
    have hoc_le : rocQueryRowOutCap c.a c.d' (inducedSubgraph c.J c.U).n spec ≤ outCap - (1 + hitBytes.length) := by wr_omega
    have hsp_w : curHp + rocQueryRowSpace C_bq c.b c.a c.d' (inducedSubgraph c.J c.U).n
        (inducedSubgraph c.J c.U).m (Mso.decompSize (renumberInducedTD c.U c.D)) spec +
        (rocLoopRemSp C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D') (i + 1) + remHp) < 2 ^ w := by wr_omega
    sep_apply hqt_step
    rw [hremSp_step, show rocQueryRowSpace C_bq c.b c.a c.d' (inducedSubgraph c.J c.U).n
        (inducedSubgraph c.J c.U).m (Mso.decompSize (renumberInducedTD c.U c.D)) spec +
        rocLoopRemSp C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D') (i + 1) + remHp =
        rocQueryRowSpace C_bq c.b c.a c.d' (inducedSubgraph c.J c.U).n
          (inducedSubgraph c.J c.U).m (Mso.decompSize (renumberInducedTD c.U c.D)) spec +
        (rocLoopRemSp C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D') (i + 1) + remHp) by wr_omega]
    sep_step from (⟨mode, c, spec, outCap - (1 + hitBytes.length),
        rocLoopRemSp C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D') (i + 1) + remHp,
        ctx, qtPtr + 1 + rocLoopPrefixLen c.a c.d' i, outBuf + 1 + hitBytes.length, curHp, resPtr⟩ : RocQueryOneRowInput)
      with hcur_lo hcur_hi hem_len hres_row -- oneRowP
    obtain ⟨hmiss_post, hhit_post⟩ := hres_row
    -- Fold `qt` back and make row space/time/outcap opaque `ℕ`s so `sep_step` never unfolds `rowModelFormula`!
    sep_apply hqt_step.symm
    have hblk_grow : Assn.block hp0 (curHp - hp0) * Assn.block curHp (curHp1 - curHp) =
        Assn.block hp0 (curHp1 - hp0) :=
      block_chain (show curHp = hp0 + (curHp - hp0) by wr_omega) (by wr_omega)
    sep_apply hblk_grow
    rw [hpos_i1]
    wr_set rSp := rocQueryRowSpace C_bq c.b c.a c.d' (inducedSubgraph c.J c.U).n
      (inducedSubgraph c.J c.U).m (Mso.decompSize (renumberInducedTD c.U c.D)) spec
    wr_set rTm := rocQueryRowTime C_bq c.b c.a c.d' (inducedSubgraph c.J c.U).n
      (inducedSubgraph c.J c.U).m (Mso.decompSize (renumberInducedTD c.U c.D)) spec
    wr_set rOC := rocQueryRowOutCap c.a c.d' (inducedSubgraph c.J c.U).n spec
    clear_value rSp rTm rOC
    clear hqt_step hsp_w hpLen_le hoc_le hrN_w
    sep_step -- pos := mem[resPtr]
    try simp only [List.getElem_cons_zero] at hpos; try subst pos
    sep_step -- outCur := mem[resPtr + 1]
    try simp only [List.getElem_cons_zero, List.getElem_cons_succ] at houtCur; try subst outCur
    sep_step -- curHp := mem[resPtr + 2]
    try simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hcurHp_1; try subst curHp_1
    sep_step -- hit := mem[resPtr + 3]
    try simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hhit_1; try subst hit_1
    -- Branch on `if hit`
    sep_step
    · -- Hit (`hit ≠ 0`)
      obtain ⟨W, _, hemit_eq, hmod_on, hW_val⟩ := hhit_post (by wr_omega)
      sep_step -- hits := hits + 1
      have hbytes_upd : Assn.list (outBuf + 1) hitBytes *
          Assn.list (outBuf + 1 + hitBytes.length) emitted =
          Assn.list (outBuf + 1) (rocHitBytes mode ((hits ++ [(spec, W)]).map fun p => (p.1.rocToConcreteRow, p.2))) := by
        rw [← Assn.list_append, List.map_append, List.map_singleton, rocHitBytes_append_one, ← hemit_eq]
      have hlen_upd : (rocHitBytes mode ((hits ++ [(spec, W)]).map fun p => (p.1.rocToConcreteRow, p.2))).length =
          hitBytes.length + emitted.length := by
        rw [List.map_append, List.map_singleton, rocHitBytes_append_one, ← hemit_eq, List.length_append]
      have hinv_next := rocLoopInv_hit hhi hinv_5 (hmod_on hSnd hSlen) hW_val
      sep_apply hbytes_upd
      sep_step -- skip
    · -- Miss (`hit = 0`)
      obtain ⟨hemit_nil, hnomod⟩ := hmiss_post (by wr_omega)
      subst hemit_nil
      have hinv_next := rocLoopInv_miss hhi hinv_5 (hnomod hSnd hSlen)
      sep_apply (show Assn.list (outBuf + 1) hitBytes * Assn.list (outBuf + 1 + hitBytes.length) [] =
          Assn.list (outBuf + 1) hitBytes by simp)
      sep_apply (show Assn.free (outBuf + 1 + hitBytes.length + [].length)
          (outCap - (1 + hitBytes.length) - [].length) =
          Assn.free (outBuf + 1 + hitBytes.length) (outCap - (1 + hitBytes.length)) by simp)
      simp only [List.length_nil, Nat.add_zero]
      sep_step -- nop
      sep_step -- skip
      all_goals (dsimp only [G', D', hitBytes] at *; wr_omega)
  · -- After loop (`i = (rocLoopSpecs c.a c.d').length`)
    wr_set hitBytes := rocHitBytes mode (hits.map fun p => (p.1.rocToConcreteRow, p.2))
    have hremSp_end := rocLoopRemSp_end C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D')
    have hremOC_end := rocLoopRemOC_end c.a c.d' G'.n
    have hcur_end : curHp ≤ hp0 +
        ((dedupCanonSpecs c.a c.d').map (rocQueryRowSpace C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D'))).sum := by
      rw [← rocLoopRemSp_zero]; wr_omega
    rw [hremSp_end, Nat.zero_add]
    sep_step -- mem[outBuf] := hits
    sep_step -- mem[resPtr] := outCur - outBuf
    sep_step -- mem[resPtr + 1] := curHp
    have hout_re : (outBuf ↦ hits.length) * Assn.list (outBuf + 1) hitBytes =
        Assn.list outBuf (hits.length :: hitBytes) := by
      rw [Assn.list_cons]
    have hres_upd : (resCur.set 0 (outBuf + 1 + hitBytes.length - outBuf)).set 1 curHp =
        [(hits.length :: hitBytes).length, curHp, resCur.getD 2 0, resCur.getD 3 0] := by
      rcases resCur with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | _⟩⟩⟩⟩ <;> simp at hinv_4
      simp; wr_omega
    sep_apply hout_re
    sep_apply (rocLoopTable_split qtPtr c.a c.d').symm
    sep_apply (congrArg (Assn.list resPtr) hres_upd)
    sep_step -- return curHp
    refine isRocQueryOutput_of_loop hctx.1 hctx.2.1 hSnd hctx.2.2.2.1 hSlen hfol hits ?_ hinv_5.2.1 ?_
    · have h1 := hinv_5.1; rw [rocLoopSpecs_eq] at h1; simpa using h1
    · intro s hs hmod; exact hinv_5.2.2 s (by rw [rocLoopSpecs_eq]; simpa using hs) hmod
  · exact rocLoop_entry_credits C_bq c.b c.a c.d' G'.n G'.m (Mso.decompSize D')
  · simp [rocLoopPrefixLen_zero]
  · simp [rocHitBytes_nil]
  · simpa [rocHitBytes_nil] using houtCap'

end MinorDecomp

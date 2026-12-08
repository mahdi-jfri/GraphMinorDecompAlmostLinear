module

public import MinorDecomp.Drivers.GrowRelabel
public import WordRAM.Sep.Layout
public import WordRAM.Sep.CostSpec
public import MinorDecomp.Drivers.GrowVertexWords
public import MinorDecomp.Statement.Graph
import WordRAM.Std.ListFacts
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

def growFlagLabelWord (labels : List ℕ) (x : ℕ) : ℕ :=
  if x = 0 then 0 else labels.getD (x - 1) 0 + 1

/-- Restore the encoded vertex labels of the base map in place. -/
wram_def restoreGrowFlagLabels (table, flags, len) {
  for i in 0 .. len {
    x := mem[flags + i]
    if x {
      orig := mem[table + (x - 1)]
      mem[flags + i] := orig + 1
    }
    x := 0
    orig := 0
  }
  return 0
}

/-- Only the flag-label words are changed. The lookup table is read-only. -/
def restoreGrowFlagLabelsSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (labels, flags) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, flags.length] ∧ 1 < 2 ^ w ∧
       a + labels.length < 2 ^ w ∧ b + flags.length < 2 ^ w ∧
       (∀ x ∈ flags, x ≤ labels.length) ∧ (∀ v ∈ labels, v + 1 < 2 ^ w)⌝ *
    Assn.list a labels * Assn.list b flags
  post := fun (labels, flags) args result => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, flags.length] ∧ result = 0⌝ *
    Assn.list a labels * Assn.list b (flags.map (growFlagLabelWord labels))

/-- The flag-label pass takes linear time in the number of flags. -/
theorem restoreGrowFlagLabels_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some restoreGrowFlagLabels) :
    Meets w p f ((restoreGrowFlagLabelsSpec w).withCost fun x _ => 65 * x.2.length + 30) := by
  sep_enter ⟨labels, flags⟩ with hw ha hb hidx hfit
  let out := flags.map (growFlagLabelWord labels)
  have hlen : out.length = flags.length := by simp [out]
  sep_for fun i =>
    ⟨[a, b, flags.length, i, 0, 0], i ≤ flags.length,
      50 * (flags.length - i) + 10,
      [Assn.list a labels, Assn.list b (out.take i ++ flags.drop i)]⟩
  · have hsplit : (out.take i).length = i := by simp [List.length_take, hlen, hinv]
    have hsz : (out.take i ++ flags.drop i).length = flags.length := by
      simp only [List.length_append, List.length_drop, hsplit]
      wr_omega
    have hread : (out.take i ++ flags.drop i)[i]'(by wr_omega) = flags[i] := by
      simp only [List.getElem_append_right (by wr_omega : (out.take i).length ≤ i),
        hsplit, Nat.sub_self, List.getElem_drop, Nat.add_zero]
    have hi : i < out.length := by wr_omega
    sep_step
    rw [hread] at hx
    sep_step
    · have hxPos : 0 < flags[i] := by wr_omega
      have hxLe := hidx _ (List.getElem_mem hhi)
      have hl : flags[i] - 1 < labels.length := by wr_omega
      have hlfit := hfit _ (List.getElem_mem hl)
      have hval : out[i] = labels[flags[i] - 1] + 1 := by
        change (flags.map (growFlagLabelWord labels))[i] = _
        rw [List.getElem_map, growFlagLabelWord, ite_eq_right (Nat.ne_of_gt hxPos),
          List.getD_eq_getElem _ _ hl]
      sep_run
      exact WordRAM.Std.set_take_append_drop hi hlen.le (by simpa [horig, hx] using hval)
    · have hz : flags[i] = 0 := by wr_omega
      have heq : out.take (i + 1) ++ flags.drop (i + 1) = out.take i ++ flags.drop i := by
        rw [List.take_succ_eq_append_getElem hi, List.drop_eq_getElem_cons hhi]
        have hval : out[i] = flags[i] := by simp [out, growFlagLabelWord, hz]
        rw [hval, List.append_assoc]
        rfl
      sep_run
  · have he : out.take flags.length = out := List.take_of_length_le hlen.le
    rw [he, List.drop_length, List.append_nil]
    sep_run

/-- Locate and restore the flag labels within the full base-map encoding. -/
wram_def restoreGrowBase (labelsP : ℕ) (table, base) {
  n := mem[base]
  flagPtr := base + 1 + n + n + n
  tmp := labelsP(table, flagPtr, n)
  return 0
}

def restoreGrowBaseSpec (w : ℕ) : Spec (List ℕ × BaseMap) where
  pre := fun (labels, M) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b] ∧ 1 < 2 ^ w ∧ a + labels.length < 2 ^ w ∧
      b + M.encode.length < 2 ^ w ∧
      (∀ x v, M.lab x = some v → v < labels.length) ∧
      (∀ v ∈ labels, v + 1 < 2 ^ w)⌝ *
    Assn.list a labels * Assn.list b M.encode
  post := fun (labels, M) args result => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b] ∧ result = 0⌝ *
    Assn.list a labels * Assn.list b (M.relabel (fun v => labels.getD v 0)).encode

private theorem base_words_eq (M : BaseMap) :
    M.encode = (M.toMap.encode ++ List.ofFn (fun x => labCode (M.lab x))) ++
      List.ofFn (fun x => (M.real x).toNat) := rfl

/-- The flag-label pass preserves the rest of the encoded base map, including its surface. -/
theorem restoreGrowBase_meets {w : ℕ} {p : Program} {f labelsP : ℕ}
    (hp : p.procs[f]? = some (restoreGrowBase labelsP))
    (hl : p.procs[labelsP]? = some restoreGrowFlagLabels) :
    Meets w p f ((restoreGrowBaseSpec w).withCost fun x _ => 65 * x.2.F + 90) := by
  have hcall := restoreGrowFlagLabels_meets (w := w) hl
  sep_enter ⟨labels, M⟩ with hw ha hb hlabels hvals
  let words := List.ofFn fun x => labCode (M.lab x)
  let bits := List.ofFn fun x => (M.real x).toNat
  have he : M.encode = (M.toMap.encode ++ words) ++ bits := base_words_eq M
  have hwords : words.length = M.F := List.length_ofFn
  have hm : M.toMap.encode.length = 1 + M.F + M.F + M.F := by
    simp only [Map.encode, List.length_cons, List.length_append, List.length_ofFn]
    wr_omega
  have hidx : ∀ x ∈ words, x ≤ labels.length := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    cases hi : M.lab i with
    | none => simp [hi, labCode]
    | some v =>
      have hv := hlabels i v hi
      simp only [hi, labCode]
      wr_omega
  have hsz : b + M.toMap.encode.length + words.length < 2 ^ w := by
    rw [he, List.length_append, List.length_append] at hb
    wr_omega
  rw [he]
  sep_apply Assn.list_append b (M.toMap.encode ++ words) bits
  sep_apply Assn.list_append b M.toMap.encode words
  have hnonempty : 0 < M.toMap.encode.length := by wr_omega
  have hfirst : M.toMap.encode[0]'hnonempty = M.F := rfl
  sep_step
  have hn' : n = M.F := hn.trans hfirst
  rw [hn']
  sep_step
  have hp' : flagPtr = b + M.toMap.encode.length := by wr_omega
  rw [hp', ← hwords]
  sep_step from (labels, words)
  have hmapped : words.map (growFlagLabelWord labels) =
      List.ofFn (fun x => labCode ((M.lab x).map fun v => labels.getD v 0)) := by
    rw [List.map_ofFn]
    congr 1
    funext i
    cases hi : M.lab i with
    | none => simp [Function.comp_def, hi, labCode, growFlagLabelWord]
    | some v => simp [Function.comp_def, hi, labCode, growFlagLabelWord]
  have hs : (M.relabel (fun v => labels.getD v 0)).encode =
      (M.toMap.encode ++ words.map (growFlagLabelWord labels)) ++ bits := by
    rw [base_words_eq, hmapped]
    rfl
  sep_apply (Assn.list_append b M.toMap.encode (words.map (growFlagLabelWord labels))).symm
  have hoff : (M.toMap.encode ++ words).length =
      (M.toMap.encode ++ words.map (growFlagLabelWord labels)).length := by simp
  rw [hoff]
  sep_apply (Assn.list_append b (M.toMap.encode ++ words.map (growFlagLabelWord labels)) bits).symm
  rw [← hs]
  sep_run

/-- Relabel the bag records following the bag count. -/
wram_def restoreGrowBagBody (recordP self : ℕ) (table, a, num) {
  if num {
    next := recordP(table, a, 1)
    finish := self(table, next, num - 1)
    return finish
  } else {
    return a
  }
}

def restoreGrowBagBodySpec (w : ℕ) : Spec (List ℕ × List (List ℕ)) where
  pre := fun (labels, bags) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, bags.length] ∧ 1 < 2 ^ w ∧ a + labels.length < 2 ^ w ∧
      b + (bags.flatMap encList).length < 2 ^ w ∧
      (∀ xs ∈ bags, ∀ x ∈ xs, x < labels.length)⌝ *
    Assn.list a labels * Assn.list b (bags.flatMap encList)
  post := fun (labels, bags) args finish => ⨆ (a : ℕ) (b : ℕ),
    let relabeled := bags.map (List.map fun x => labels.getD x 0)
    ⌜args = [a, b, bags.length] ∧ finish = b + (bags.flatMap encList).length⌝ *
    Assn.list a labels * Assn.list b (relabeled.flatMap encList)

/-- The cursor pass is linear in the word length of the bag block. -/
theorem restoreGrowBagBody_meets {w : ℕ} {p : Program} {f recordP : ℕ}
    (hp : p.procs[f]? = some (restoreGrowBagBody recordP f))
    (hr : Meets w p recordP ((restoreGrowRecordsSpec w).withCost
      fun x _ => 45 * x.2.1.length + 65)) :
    Meets w p f ((restoreGrowBagBodySpec w).withCost
      fun x _ => 110 * (x.2.flatMap encList).length + 20) := by
  refine meets_of_below (fun x _ => x.2.length) hp fun N hN => ?_
  sep_enter ⟨labels, bags⟩ with hmeasure hw ha hb hverts
  cases bags with
  | nil =>
    simp only [List.length_nil, List.flatMap_nil] at *
    sep_run
  | cons xs rest =>
    have heb : (xs :: rest).flatMap encList = encList xs ++ rest.flatMap encList := rfl
    have hlen : (encList xs).length = xs.length + 1 := rfl
    have hfit : b + 1 + xs.length < 2 ^ w := by
      rw [heb, List.length_append, hlen] at hb
      wr_omega
    have hrest : b + 1 + xs.length + (rest.flatMap encList).length < 2 ^ w := by
      rw [heb, List.length_append, hlen] at hb
      wr_omega
    have hxs := hverts xs (List.mem_cons_self)
    have hVr : ∀ ys ∈ rest, ∀ y ∈ ys, y < labels.length :=
      fun ys hys => hverts ys (List.mem_cons_of_mem xs hys)
    have hmr : rest.length < N := by simpa using hmeasure
    have hne : (xs :: rest).length ≠ 0 := by simp
    rw [heb]
    sep_apply Assn.list_append b (encList xs) (rest.flatMap encList)
    have hoff : b + (encList xs).length = b + 1 + xs.length := by rw [hlen]; wr_omega
    rw [hoff]
    sep_step
    sep_step from (labels, xs, xs.length, 1)
    rw [hnext]
    sep_step from (labels, rest)
    have hf : finish < 2 ^ w := by wr_omega
    let g := fun x => labels.getD x 0
    have hl : b + ((encList (xs.map g)).length) = b + 1 + xs.length := by
      simp [encList, Nat.add_comm, Nat.add_left_comm]
    have hmerge :
        Assn.list b (((xs :: rest).map (List.map g)).flatMap encList) =
          Assn.list b (xs.length :: xs.map g) *
            Assn.list (b + 1 + xs.length) ((rest.map (List.map g)).flatMap encList) := by
      change Assn.list b (encList (xs.map g) ++ (rest.map (List.map g)).flatMap encList) = _
      rw [Assn.list_append, hl]
      simp only [encList, List.length_map]
    sep_apply hmerge.symm
    have hfinal : finish = b + ((xs :: rest).flatMap encList).length := by
      rw [heb, List.length_append, hlen]
      wr_omega
    sep_run

/-- Read the bag count, then restore the labels in each bag. -/
wram_def restoreGrowBags (bodyP : ℕ) (table, a) {
  num := mem[a]
  finish := bodyP(table, a + 1, num)
  return finish
}

def restoreGrowBagsSpec (w : ℕ) : Spec (List ℕ × List (List ℕ)) where
  pre := fun (labels, bags) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b] ∧ 1 < 2 ^ w ∧ a + labels.length < 2 ^ w ∧
      b + (encLists bags).length < 2 ^ w ∧
      (∀ xs ∈ bags, ∀ x ∈ xs, x < labels.length)⌝ *
    Assn.list a labels * Assn.list b (encLists bags)
  post := fun (labels, bags) args finish => ⨆ (a : ℕ) (b : ℕ),
    let relabeled := bags.map (List.map fun x => labels.getD x 0)
    ⌜args = [a, b] ∧ finish = b + (encLists bags).length⌝ *
    Assn.list a labels * Assn.list b (encLists relabeled)

/-- Relabeling the complete bag encoding takes linear time. -/
theorem restoreGrowBags_meets {w : ℕ} {p : Program} {f bodyP : ℕ}
    (hp : p.procs[f]? = some (restoreGrowBags bodyP))
    (hbody : Meets w p bodyP ((restoreGrowBagBodySpec w).withCost
      fun x _ => 110 * (x.2.flatMap encList).length + 20)) :
    Meets w p f ((restoreGrowBagsSpec w).withCost
      fun x _ => 110 * (encLists x.2).length + 25) := by
  sep_enter ⟨labels, bags⟩ with hw ha hb hverts
  have henc : (encLists bags).length = 1 + (bags.flatMap encList).length := by
    simp [encLists, Nat.add_comm]
  have hf : b + 1 + (bags.flatMap encList).length < 2 ^ w := by wr_omega
  sep_apply (Assn.list_cons b bags.length (bags.flatMap encList))
  sep_step
  sep_step from (labels, bags)
  have hret : finish = b + (encLists bags).length := by wr_omega
  have hretFit : finish < 2 ^ w := by wr_omega
  let next := bags.map (List.map fun x => labels.getD x 0)
  have hmerge : Assn.list b (encLists next) =
      (b ↦ bags.length) * Assn.list (b + 1) (next.flatMap encList) := by
    rw [encLists, Assn.list_cons]
    simp [next]
  sep_apply hmerge.symm
  sep_run

/-- Restore the society vertex, vertex and edge lists at the start of a vortex. -/
wram_def restoreGrowVortexFront (recordsP : ℕ) (table, a) {
  p1 := recordsP(table, a, 1)
  p2 := recordsP(table, p1, 1)
  p3 := recordsP(table, p2, 2)
  return p3
}

def growVortexFront (W : Vortex) : List ℕ :=
  encList W.sites ++ encList W.verts ++ encPairs W.edges

def restoreGrowVortexFrontSpec (w : ℕ) : Spec (List ℕ × Vortex) where
  pre := fun (labels, W) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b] ∧ 2 < 2 ^ w ∧ a + labels.length < 2 ^ w ∧
      b + (growVortexFront W).length < 2 ^ w ∧
      (∀ v ∈ W.sites, v < labels.length) ∧ (∀ v ∈ W.verts, v < labels.length) ∧
      (∀ e ∈ W.edges, e.1 < labels.length ∧ e.2 < labels.length)⌝ *
    Assn.list a labels * Assn.list b (growVortexFront W)
  post := fun (labels, W) args finish => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b] ∧ finish = b + (growVortexFront W).length⌝ *
    Assn.list a labels *
    Assn.list b (growVortexFront (W.relabel fun v => labels.getD v 0))

private theorem edge_word_count (es : List (ℕ × ℕ)) :
    (es.flatMap fun e => [e.1, e.2]).length = es.length * 2 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    wr_omega

private theorem map_edge_words (es : List (ℕ × ℕ)) (f : ℕ → ℕ) :
    (es.flatMap fun e => [e.1, e.2]).map f =
      (es.map fun e => (f e.1, f e.2)).flatMap fun e => [e.1, e.2] := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [ih]

/-- The three counted records are restored in linear time. -/
theorem restoreGrowVortexFront_meets {w : ℕ} {p : Program} {f recordsP : ℕ}
    (hp : p.procs[f]? = some (restoreGrowVortexFront recordsP))
    (hr : Meets w p recordsP ((restoreGrowRecordsSpec w).withCost
      fun x _ => 45 * x.2.1.length + 65)) :
    Meets w p f ((restoreGrowVortexFrontSpec w).withCost
      fun x _ => 45 * (growVortexFront x.2).length + 220) := by
  sep_enter ⟨labels, W⟩ with hw ha hfit hs hv he
  let S := encList W.sites
  let V := encList W.verts
  let E := encPairs W.edges
  let edgeWords := W.edges.flatMap fun e => [e.1, e.2]
  have hwhole : growVortexFront W = (S ++ V) ++ E := rfl
  have hS : S.length = W.sites.length + 1 := rfl
  have hV : V.length = W.verts.length + 1 := rfl
  have hE : E.length = edgeWords.length + 1 := rfl
  have hcnt : edgeWords.length = W.edges.length * 2 := edge_word_count W.edges
  have htotal : (growVortexFront W).length = S.length + V.length + E.length := by
    rw [hwhole, List.length_append, List.length_append]
  have heIdx : ∀ v ∈ edgeWords, v < labels.length := by
    intro v hv
    obtain ⟨e, hm, hl⟩ := List.mem_flatMap.mp hv
    have he' := he e hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    exact hl.elim (fun h => h ▸ he'.1) (fun h => h ▸ he'.2)
  have hw1 : 1 < 2 ^ w := by wr_omega
  rw [hwhole]
  sep_apply Assn.list_append b (S ++ V) E
  sep_apply Assn.list_append b S V
  simp only [List.length_append]
  sep_step from (labels, W.sites, W.sites.length, 1)
  have hp1' : p1 = b + S.length := by wr_omega
  rw [hp1']
  sep_step from (labels, W.verts, W.verts.length, 1)
  have hp2' : p2 = b + (S.length + V.length) := by wr_omega
  rw [hp2']
  sep_step from (labels, edgeWords, W.edges.length, 2)
  have hfinal : p3 = b + (growVortexFront W).length := by wr_omega
  have hfinalFit : p3 < 2 ^ w := by wr_omega
  let g := fun v => labels.getD v 0
  let S' := encList (W.sites.map g)
  let V' := encList (W.verts.map g)
  let E' := encPairs (W.edges.map fun e => (g e.1, g e.2))
  have hS' : S'.length = S.length := by simp [S', S, encList]
  have hV' : V'.length = V.length := by simp [V', V, encList]
  have hrestoredEdges : W.edges.length :: edgeWords.map g = E' := by
    rw [show edgeWords.map g = _ from map_edge_words W.edges g]
    simp [E', encPairs]
  rw [hrestoredEdges]
  have hmerge : Assn.list b (growVortexFront (W.relabel g)) =
      Assn.list b (W.sites.length :: W.sites.map g) *
        Assn.list (b + S.length) (W.verts.length :: W.verts.map g) *
        Assn.list (b + (S.length + V.length)) E' := by
    change Assn.list b ((S' ++ V') ++ E') = _
    rw [Assn.list_append, Assn.list_append]
    simp only [List.length_append, hS', hV']
    simp [S', V', encList]
  sep_apply hmerge.symm
  sep_run

/-- Restore one vortex and return the address after its face flag. -/
wram_def restoreGrowVortex (frontP bagsP : ℕ) (table, a) {
  p3 := frontP(table, a)
  p4 := bagsP(table, p3)
  return p4 + 1
}

def restoreGrowVortexSpec (w : ℕ) : Spec (List ℕ × Vortex) where
  pre := fun (labels, W) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b] ∧ 2 < 2 ^ w ∧ a + labels.length < 2 ^ w ∧ b + W.encode.length < 2 ^ w ∧
      (∀ v ∈ W.sites, v < labels.length) ∧ (∀ v ∈ W.verts, v < labels.length) ∧
      (∀ e ∈ W.edges, e.1 < labels.length ∧ e.2 < labels.length) ∧
      (∀ bag ∈ W.bags, ∀ v ∈ bag, v < labels.length)⌝ *
    Assn.list a labels * Assn.list b W.encode
  post := fun (labels, W) args finish => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b] ∧ finish = b + W.encode.length⌝ *
    Assn.list a labels * Assn.list b (W.relabel fun v => labels.getD v 0).encode

/-- Relabeling an encoded vortex takes linear time in its word length. -/
theorem restoreGrowVortex_meets {w : ℕ} {p : Program} {f frontP bagsP : ℕ}
    (hp : p.procs[f]? = some (restoreGrowVortex frontP bagsP))
    (hr : Meets w p frontP ((restoreGrowVortexFrontSpec w).withCost
      fun x _ => 45 * (growVortexFront x.2).length + 220))
    (hb : Meets w p bagsP ((restoreGrowBagsSpec w).withCost
      fun x _ => 110 * (encLists x.2).length + 25)) :
    Meets w p f ((restoreGrowVortexSpec w).withCost
      fun x _ => 110 * x.2.encode.length + 270) := by
  sep_enter ⟨labels, W⟩ with hw ha hfit hs hv he hbList
  let F := growVortexFront W
  let B := encLists W.bags
  have hwhole : W.encode = (F ++ B) ++ [W.face] := rfl
  have hlen : W.encode.length = F.length + B.length + 1 := by simp [hwhole, Nat.add_assoc]
  have hFfit : b + F.length < 2 ^ w := by wr_omega
  have hBfit : b + F.length + B.length < 2 ^ w := by wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  rw [hwhole]
  sep_apply Assn.list_append b (F ++ B) [W.face]
  sep_apply Assn.list_append b F B
  simp only [List.length_append]
  sep_step from (labels, W)
  rw [hp3]
  sep_step from (labels, W.bags)
  change p4 = b + F.length + B.length at hp4
  have hfinal : p4 + 1 = b + W.encode.length := by wr_omega
  have hretFit : p4 + 1 < 2 ^ w := by wr_omega
  let g := fun v => labels.getD v 0
  have hF' : (growVortexFront (W.relabel g)).length = F.length := by
    simp only [growVortexFront, F, Vortex.relabel, encList, encPairs, List.length_append,
      List.length_cons, List.length_map, edge_word_count]
  have hmerge : Assn.list b (W.relabel g).encode =
      Assn.list b (growVortexFront (W.relabel g)) *
        Assn.list (b + F.length) (encLists (W.bags.map (List.map g))) *
        Assn.list (b + (F.length + B.length)) [W.face] := by
    change Assn.list b ((growVortexFront (W.relabel g) ++
      encLists (W.bags.map (List.map g))) ++ [W.face]) = _
    rw [Assn.list_append, Assn.list_append]
    simp only [List.length_append, hF', encLists_relabel_length, B]
  sep_apply hmerge.symm
  sep_run
  change (0 : ℤ) ≤ ((110 * (F.length + B.length + 1) + 270 : ℕ) : ℤ) -
    ((45 * F.length + 220 : ℕ) : ℤ) - 4 - ((110 * B.length + 25 : ℕ) : ℤ) - 8
  wr_omega

def Vortex.labelsFit (W : Vortex) (n : ℕ) : Prop :=
  (∀ v ∈ W.sites, v < n) ∧ (∀ v ∈ W.verts, v < n) ∧
  (∀ e ∈ W.edges, e.1 < n ∧ e.2 < n) ∧ (∀ bag ∈ W.bags, ∀ v ∈ bag, v < n)

wram_def restoreGrowVortexList (vortexP self : ℕ) (table, a, num) {
  if num {
    next := vortexP(table, a)
    finish := self(table, next, num - 1)
    return finish
  } else {
    return a
  }
}

def restoreGrowVortexListSpec (w : ℕ) : Spec (List ℕ × List Vortex) where
  pre := fun (labels, vs) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, vs.length] ∧ 2 < 2 ^ w ∧ a + labels.length < 2 ^ w ∧
      b + (vs.flatMap Vortex.encode).length < 2 ^ w ∧
      (∀ W ∈ vs, W.labelsFit labels.length)⌝ *
    Assn.list a labels * Assn.list b (vs.flatMap Vortex.encode)
  post := fun (labels, vs) args finish => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, vs.length] ∧ finish = b + (vs.flatMap Vortex.encode).length⌝ *
    Assn.list a labels *
      Assn.list b ((vs.map fun W => W.relabel fun v => labels.getD v 0).flatMap Vortex.encode)

private theorem vortex_encode_nonempty (W : Vortex) : 0 < W.encode.length := by
  simp only [Vortex.encode, List.length_append, List.length_cons, List.length_nil]
  wr_omega

/-- Restore each vortex in the block, using linear credits in the number of words. -/
theorem restoreGrowVortexList_meets {w : ℕ} {p : Program} {f vortexP : ℕ}
    (hp : p.procs[f]? = some (restoreGrowVortexList vortexP f))
    (hv : Meets w p vortexP ((restoreGrowVortexSpec w).withCost
      fun x _ => 110 * x.2.encode.length + 270)) :
    Meets w p f ((restoreGrowVortexListSpec w).withCost
      fun x _ => 410 * (x.2.flatMap Vortex.encode).length + 20) := by
  refine meets_of_below (fun x _ => x.2.length) hp fun N hN => ?_
  sep_enter ⟨labels, vs⟩ with hmeasure hw ha hb hverts
  cases vs with
  | nil =>
    simp only [List.length_nil, List.flatMap_nil] at *
    sep_run
  | cons W rest =>
    have hblock : (W :: rest).flatMap Vortex.encode = W.encode ++ rest.flatMap Vortex.encode := rfl
    have hlen := vortex_encode_nonempty W
    rw [hblock, List.length_append] at hb
    have hfit : b + W.encode.length < 2 ^ w := by wr_omega
    have hrest : b + W.encode.length + (rest.flatMap Vortex.encode).length < 2 ^ w := by wr_omega
    obtain ⟨hs, hv', he, hbag⟩ := hverts W List.mem_cons_self
    have hVr : ∀ U ∈ rest, U.labelsFit labels.length :=
      fun U hU => hverts U (List.mem_cons_of_mem W hU)
    have hmr : rest.length < N := by simpa using hmeasure
    have hne : (W :: rest).length ≠ 0 := by simp
    rw [hblock]
    sep_apply Assn.list_append b W.encode (rest.flatMap Vortex.encode)
    sep_step
    sep_step from (labels, W)
    rw [hnext]
    sep_step from (labels, rest)
    have hf : finish < 2 ^ w := by wr_omega
    let g := fun v => labels.getD v 0
    have hmerge :
        Assn.list b (((W :: rest).map fun U => U.relabel g).flatMap Vortex.encode) =
          Assn.list b (W.relabel g).encode *
            Assn.list (b + W.encode.length)
              ((rest.map fun U => U.relabel g).flatMap Vortex.encode) := by
      change Assn.list b ((W.relabel g).encode ++
        (rest.map fun U => U.relabel g).flatMap Vortex.encode) = _
      rw [Assn.list_append, vortex_relabel_length]
    sep_apply hmerge.symm
    have hfinal : finish = b + ((W :: rest).flatMap Vortex.encode).length := by
      rw [hblock, List.length_append]
      wr_omega
    sep_run

wram_def restoreGrowDrawing (recordP baseP listP : ℕ) (table, a) {
  base := recordP(table, a, 1)
  flags := mem[base]
  tmp := baseP(table, base)
  countPtr := base + 1 + flags + flags + flags + flags + flags
  num := mem[countPtr]
  finish := listP(table, countPtr + 1, num)
  return finish
}

def restoreGrowDrawingSpec (w : ℕ) : Spec (List ℕ × AlmostEmbedding) where
  pre := fun (labels, E) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b] ∧ 2 < 2 ^ w ∧ a + labels.length < 2 ^ w ∧
      b + E.encode.length < 2 ^ w ∧
      (∀ v ∈ E.apex, v < labels.length) ∧
      (∀ x v, E.map.lab x = some v → v < labels.length) ∧
      (∀ v ∈ labels, v + 1 < 2 ^ w) ∧
      (∀ W ∈ E.vortices, W.labelsFit labels.length)⌝ *
    Assn.list a labels * Assn.list b E.encode
  post := fun (labels, E) args finish => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b] ∧ finish = b + E.encode.length⌝ *
    Assn.list a labels * Assn.list b (E.relabel fun v => labels.getD v 0).encode

/-- Every vertex word to be relabeled belongs to the drawing's vertex set. -/
theorem AlmostEmbedding.IsAlmostEmbedding.labelsFit {E : AlmostEmbedding}
    {J : SimpleGraph ℕ} {V : Finset ℕ} {n : ℕ} (h : E.IsAlmostEmbedding J V)
    (hf : ∀ v ∈ V, v < n) :
    (∀ v ∈ E.apex, v < n) ∧
      (∀ x v, E.map.lab x = some v → v < n) ∧
      (∀ W ∈ E.vortices, W.labelsFit n) := by
  obtain ⟨_, ha, hn, _, hv, _, _, _, hs, hp, _, _⟩ := h
  refine ⟨fun v hm => hf v (ha v hm), fun x v hx => hf v (hn v ⟨x, hx⟩).1, ?_⟩
  intro W hW
  have hvert v (hm : v ∈ W.verts) : v < n := hf v ((hv W hW).1 v hm).1
  refine ⟨fun v hm => hvert v (((hs W hW).2 v).mp hm).2, hvert, ?_, ?_⟩
  · intro e he
    obtain ⟨h₁, h₂, _⟩ := (hv W hW).2 e he
    exact ⟨hvert e.1 h₁, hvert e.2 h₂⟩
  · intro b hb v hm
    exact hvert v ((hp W hW).2.2.1 b hb v hm)

private theorem base_length (M : BaseMap) : M.encode.length = 1 + 5 * M.F := by
  simp only [BaseMap.encode, NodeMap.encode, Map.encode,
    List.length_cons, List.length_append, List.length_ofFn]
  wr_omega

/-- Restore an entire encoded drawing in place with linear credits. -/
theorem restoreGrowDrawing_meets {w : ℕ} {p : Program} {f recordP baseP listP : ℕ}
    (hp : p.procs[f]? = some (restoreGrowDrawing recordP baseP listP))
    (hr : Meets w p recordP ((restoreGrowRecordsSpec w).withCost
      fun x _ => 45 * x.2.1.length + 65))
    (hm : Meets w p baseP ((restoreGrowBaseSpec w).withCost fun x _ => 65 * x.2.F + 90))
    (hv : Meets w p listP ((restoreGrowVortexListSpec w).withCost
      fun x _ => 410 * (x.2.flatMap Vortex.encode).length + 20)) :
    Meets w p f ((restoreGrowDrawingSpec w).withCost
      fun x _ => 410 * x.2.encode.length + 250) := by
  sep_enter ⟨labels, E⟩ with hw ha hfit hA hM hvals hV
  let A := encList E.apex
  let M := E.map.encode
  let V := E.vortices.flatMap Vortex.encode
  have hwhole : E.encode = (A ++ M) ++ E.vortices.length :: V := rfl
  have hAlen : A.length = E.apex.length + 1 := rfl
  have hMlen : M.length = 1 + 5 * E.map.F := base_length E.map
  have hlen : E.encode.length = A.length + M.length + 1 + V.length := by
    rw [hwhole, List.length_append, List.length_append, List.length_cons]
    wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hAfit : b + 1 + E.apex.length < 2 ^ w := by wr_omega
  have hMfit : b + A.length + M.length < 2 ^ w := by wr_omega
  have hVfit : b + (A.length + M.length) + 1 + V.length < 2 ^ w := by wr_omega
  rw [hwhole]
  sep_apply Assn.list_append b (A ++ M) (E.vortices.length :: V)
  sep_apply Assn.list_append b A M
  simp only [List.length_append]
  sep_apply Assn.list_cons (b + (A.length + M.length)) E.vortices.length V
  sep_step from (labels, E.apex, E.apex.length, 1)
  have hbase' : base = b + A.length := by wr_omega
  rw [hbase']
  have hpos : 0 < M.length := by wr_omega
  have hfirst : M[0]'hpos = E.map.F := rfl
  sep_step
  rw [hfirst]
  sep_step from (labels, E.map)
  sep_step
  have hcursor : countPtr = b + (A.length + M.length) := by wr_omega
  rw [hcursor]
  sep_step
  sep_step from (labels, E.vortices)
  change finish = b + (A.length + M.length) + 1 + V.length at hfinish
  have hfinal : finish = b + E.encode.length := by wr_omega
  have hfinalFit : finish < 2 ^ w := by wr_omega
  let g := fun v => labels.getD v 0
  have hmerge : Assn.list b (E.relabel g).encode =
      Assn.list b (E.apex.length :: E.apex.map g) *
        Assn.list (b + A.length) (E.map.relabel g).encode *
        ((b + (A.length + M.length)) ↦ E.vortices.length) *
        Assn.list (b + (A.length + M.length) + 1)
          ((E.vortices.map fun W => W.relabel g).flatMap Vortex.encode) := by
    change Assn.list b ((encList (E.apex.map g) ++ (E.map.relabel g).encode) ++
      (E.vortices.map fun W => W.relabel g).length ::
        (E.vortices.map fun W => W.relabel g).flatMap Vortex.encode) = _
    rw [Assn.list_append, Assn.list_append, Assn.list_cons]
    simp only [List.length_append, encList, List.length_cons, List.length_map,
      base_length, BaseMap.relabel, A, hMlen, mul_comm]
    ac_rfl
  sep_apply hmerge.symm
  sep_run
  change (0 : ℤ) ≤ ((410 * (A.length + M.length + (V.length + 1)) + 250 : ℕ) : ℤ) -
    ((45 * E.apex.length + 65 : ℕ) : ℤ) - 9 - ((65 * E.map.F + 90 : ℕ) : ℤ) - 23 -
    ((410 * V.length + 20 : ℕ) : ℤ) - 9
  wr_omega

end MinorDecomp

module

public import MinorDecomp.Drivers.GrowRelabel
public import WordRAM.Sep.Layout
public import WordRAM.Sep.CostSpec
import WordRAM.Std.ListFacts
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Restoring the labels on base-map flags

In the drawing encoding, zero marks an unlabeled flag. A positive word
is one above the vertex index. Relabeling leaves zero in place and looks
up each positive label in the child-to-parent table.
-/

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

end MinorDecomp

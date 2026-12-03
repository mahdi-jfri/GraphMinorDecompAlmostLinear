module

public import MinorDecomp.Drivers.GrowVertexWords
public import MinorDecomp.Statement.Graph
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Restoring the labels in a list of bags

Each bag has a length word followed by its vertex list. Following the
cursor from one bag to the next also finds the end of the block.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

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

end MinorDecomp

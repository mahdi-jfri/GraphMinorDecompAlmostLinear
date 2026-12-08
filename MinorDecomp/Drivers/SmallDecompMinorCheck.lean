module

public import MinorDecomp.Drivers.SmallDecompExistence
import WordRAM.Sep.Tactic
import WordRAM.Std.Array
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Polynomial-space Word-RAM checker for deduplicated H-minor models

This file implements and verifies a deterministic Word-RAM checker `checkTaggedMinor` that decides
`IsDedupTaggedMinor H G ws` (i.e., `ws = 0 :: M.encode` where `M.IsModel H G` and every branch of
`M` is duplicate-free) using `2 * G.n` words of reusable `Assn.block` scratch memory:
1. `scanBranchVerts` / `parseMinorBranches`: parses `0 :: encLists branches`, checks every branch
   is nonempty, duplicate-free, contained in `{0, …, G.n - 1}`, and pairwise disjoint, while
   populating the vertex-to-branch ownership array `owner[0..G.n-1]`.
2. `relaxBranchOnce` / `checkBranchReach` / `checkMinorConnectivity`: checks that every branch set
   induces a connected subgraph of `G` via `blen` edge-relaxation rounds on `reach[0..G.n-1]`.
3. `checkMinorEdges`: parses `encList edges` consuming the remainder of `ws` exactly and checks
   that each edge of `H` is joined by the specified edge of `G` via two `owner` lookups.
4. `checkTaggedMinor`: combines the passes, preserving `H.encode`, `G.encode`, `ws`, and the
   `2 * G.n`-word `Assn.block` scratch buffer.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Pure ownership and reachability predicates -/

/-- Functional update assigning owner `x` to every vertex in `b`. -/
def assignOwner (owner : List ℕ) (x : ℕ) : List ℕ → List ℕ
  | [] => owner
  | v :: vs => assignOwner (owner.set v x) x vs

theorem assignOwner_length (owner : List ℕ) (x : ℕ) (b : List ℕ) :
    (assignOwner owner x b).length = owner.length := by
  induction b generalizing owner with
  | nil => rfl
  | cons v vs ih => simp [assignOwner, ih]

theorem assignOwner_append (owner : List ℕ) (x : ℕ) (b₁ b₂ : List ℕ) :
    assignOwner owner x (b₁ ++ b₂) = assignOwner (assignOwner owner x b₁) x b₂ := by
  induction b₁ generalizing owner with
  | nil => rfl
  | cons v vs ih => simp [assignOwner, ih]

theorem assignOwner_getD (owner : List ℕ) (x d : ℕ) (b : List ℕ)
    {v : ℕ} (hv : v < owner.length) :
    (assignOwner owner x b).getD v d = if v ∈ b then x else owner.getD v d := by
  induction b generalizing owner with
  | nil => simp [assignOwner]
  | cons u vs ih =>
    simp only [assignOwner]
    rw [ih (owner.set u x) (by simpa using hv)]
    by_cases hvs : v ∈ vs
    · simp [hvs]
    · simp only [hvs, ↓reduceIte, List.mem_cons, or_false]
      by_cases hvu : v = u
      · subst hvu
        rw [List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_set_self]
        simp
      · rw [List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_set_ne (Ne.symm hvu),
          ← List.getD_eq_getElem owner d hv]
        simp only [hvu, ↓reduceIte]

/-- Predicate that vertices of `b` are distinct, below `gn`, and currently unassigned (`hn`). -/
def BranchAssignOk (hn gn : ℕ) (owner b : List ℕ) : Prop :=
  b.Nodup ∧ ∀ v ∈ b, v < gn ∧ owner.getD v hn = hn

/-- `owner` records exact membership in `branches` (indices `< branches.length ≤ hn`),
with `hn` marking unassigned vertices. -/
def OwnerMatches (hn gn : ℕ) (branches : List (List ℕ)) (owner : List ℕ) : Prop :=
  owner.length = gn ∧
  (∀ b ∈ branches, b.Nodup ∧ 0 < b.length ∧ ∀ v ∈ b, v < gn) ∧
  (∀ x < branches.length, ∀ y < branches.length, x ≠ y →
    ∀ v ∈ branches.getD x [], v ∉ branches.getD y []) ∧
  ∀ v < gn,
    (∀ x < branches.length, owner.getD v hn = x ↔ v ∈ branches.getD x []) ∧
    (owner.getD v hn = hn ↔ ∀ x < branches.length, v ∉ branches.getD x [])

theorem ownerMatches_nil (hn gn : ℕ) :
    OwnerMatches hn gn [] (List.replicate gn hn) := by
  refine ⟨by simp, by simp, by simp, fun v hv => ⟨by simp, ?_⟩⟩
  rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_replicate]
  simp

theorem ownerMatches_snoc {hn gn : ℕ} {branches : List (List ℕ)} {owner b : List ℕ}
    (hm : OwnerMatches hn gn branches owner)
    (hx : branches.length < hn)
    (hb_pos : 0 < b.length)
    (hb_ok : BranchAssignOk hn gn owner b) :
    OwnerMatches hn gn (branches ++ [b]) (assignOwner owner branches.length b) := by
  obtain ⟨hlen, hbr, hdisj, hget⟩ := hm
  refine ⟨by rw [assignOwner_length, hlen], ?_, ?_, ?_⟩
  · intro b' hb'
    rcases List.mem_append.mp hb' with hb' | hb'
    · exact hbr b' hb'
    · rw [List.mem_singleton.mp hb']
      exact ⟨hb_ok.1, hb_pos, fun v hv => (hb_ok.2 v hv).1⟩
  · intro i hi j hj hij v hvi hvj
    simp only [List.length_append, List.length_singleton] at hi hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl <;>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
    · rw [List.getD_append _ _ _ _ hi'] at hvi
      rw [List.getD_append _ _ _ _ hj'] at hvj
      exact hdisj i hi' j hj' hij v hvi hvj
    · rw [List.getD_append _ _ _ _ hi'] at hvi
      rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero] at hvj
      have hv_lt : v < gn := (hb_ok.2 v hvj).1
      have hown_hn : owner.getD v hn = hn := (hb_ok.2 v hvj).2
      exact ((hget v hv_lt).2.mp hown_hn i hi') hvi
    · rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero] at hvi
      rw [List.getD_append _ _ _ _ hj'] at hvj
      have hv_lt : v < gn := (hb_ok.2 v hvi).1
      have hown_hn : owner.getD v hn = hn := (hb_ok.2 v hvi).2
      exact ((hget v hv_lt).2.mp hown_hn j hj') hvj
    · exact hij rfl
  · intro v hv
    have hv_len : v < owner.length := hlen ▸ hv
    rw [assignOwner_getD owner branches.length hn b hv_len]
    constructor
    · intro k hk
      simp only [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk' | rfl
      · rw [List.getD_append _ _ _ _ hk']
        by_cases hvb : v ∈ b
        · simp only [hvb, ↓reduceIte]
          have hne : branches.length ≠ k := Nat.ne_of_gt hk'
          have hnot : v ∉ branches.getD k [] := (hget v hv).2.mp (hb_ok.2 v hvb).2 k hk'
          exact ⟨fun h => (hne h).elim, fun h => (hnot h).elim⟩
        · simp only [hvb, ↓reduceIte]
          exact (hget v hv).1 k hk'
      · rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
        by_cases hvb : v ∈ b
        · simp [hvb]
        · simp only [hvb, ↓reduceIte, iff_false]
          intro heq
          by_cases hown : owner.getD v hn = hn
          · wr_omega
          · rcases Nat.lt_or_ge (owner.getD v hn) branches.length with hlt | hge
            · wr_omega
            · -- Cannot happen: `owner[v]` is either `< branches.length` or `hn`.
              have : ∃ k < branches.length, v ∈ branches.getD k [] := by
                by_contra hnone
                push Not at hnone
                exact hown ((hget v hv).2.mpr hnone)
              obtain ⟨k, hk, hvk⟩ := this
              have := ((hget v hv).1 k hk).mpr hvk
              wr_omega
    · by_cases hvb : v ∈ b
      · simp only [hvb, ↓reduceIte]
        refine ⟨fun h => by wr_omega, fun hall => ?_⟩
        have hlast := hall branches.length (by simp)
        rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero] at hlast
        exact (hlast hvb).elim
      · simp only [hvb, ↓reduceIte]
        rw [(hget v hv).2]
        constructor
        · intro hall k hk
          simp only [List.length_append, List.length_singleton] at hk
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk' | rfl
          · rw [List.getD_append _ _ _ _ hk']; exact hall k hk'
          · rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]; exact hvb
        · intro hall k hk
          have hk' : k < (branches ++ [b]).length := by simp; wr_omega
          have := hall k hk'
          rwa [List.getD_append _ _ _ _ hk] at this

/-! ## Procedure 1: `scanBranchVerts` -/

/-- Verify that `cand[pos .. pos + blen - 1]` are distinct vertices `< gn` currently marked `hn`
in `owner`, assigning them to branch `x`. Returns `1` on success, `0` on failure. -/
wram_def scanBranchVerts (cand, pos, blen, x, hn, gn, owner) {
  for i in 0 .. blen {
    v := mem[cand + pos + i]
    if v < gn {
      cur := mem[owner + v]
      if cur == hn {
        mem[owner + v] := x
      } else {
        return 0
      }
    } else {
      return 0
    }
  }
  return 1
}

def scanBranchVertsSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (ws, pos, blen, x, hn, gn, owner) args => ⨆ (cand : ℕ) (ownPtr : ℕ),
    ⌜args = [cand, pos, blen, x, hn, gn, ownPtr] ∧
      pos + blen ≤ ws.length ∧ owner.length = gn ∧ x < hn ∧ hn < 2 ^ w ∧
      cand + ws.length < 2 ^ w ∧ ownPtr + gn < 2 ^ w⌝ *
    Assn.list cand ws * Assn.list ownPtr owner * $ (40 * blen + 40 : ℤ)
  post := fun (ws, pos, blen, x, hn, gn, owner) args r => ⨆ (cand : ℕ) (ownPtr : ℕ),
    let b := (ws.drop pos).take blen
    ⌜args = [cand, pos, blen, x, hn, gn, ownPtr] ∧ (r = 0 ∨ r = 1) ∧
      (r = 1 ↔ BranchAssignOk hn gn owner b)⌝ *
    Assn.list cand ws *
    (if r = 1 then Assn.list ownPtr (assignOwner owner x b) else Assn.block ownPtr gn)

private theorem drop_take_succ {ws : List ℕ} {pos i : ℕ} (h : pos + i < ws.length) :
    (ws.drop pos).take (i + 1) = (ws.drop pos).take i ++ [ws[pos + i]'h] := by
  have hi : i < (ws.drop pos).length := by simp; wr_omega
  rw [List.take_succ_eq_append_getElem hi]
  simp [List.getElem_drop]

private theorem branchAssignOk_snoc {hn gn x : ℕ} {owner b : List ℕ} {v : ℕ}
    (hlen : owner.length = gn) (hx : x < hn)
    (hok : BranchAssignOk hn gn owner b) :
    BranchAssignOk hn gn owner (b ++ [v]) ↔
      v < gn ∧ (assignOwner owner x b).getD v hn = hn := by
  constructor
  · rintro ⟨hnd, hall⟩
    have hv := hall v (by simp)
    have hnot : v ∉ b := by
      rw [List.nodup_append] at hnd
      exact fun hmem => hnd.2.2 v hmem v (List.mem_singleton_self v) rfl
    refine ⟨hv.1, ?_⟩
    rw [assignOwner_getD owner x hn b (hlen ▸ hv.1), ite_eq_right (fun h => absurd h hnot)]
    exact hv.2
  · rintro ⟨hvlt, hcur⟩
    rw [assignOwner_getD owner x hn b (hlen ▸ hvlt)] at hcur
    have hnot : v ∉ b := by
      intro hmem
      simp only [hmem, ↓reduceIte] at hcur
      wr_omega
    simp only [hnot, ↓reduceIte] at hcur
    refine ⟨List.nodup_append.mpr ⟨hok.1, List.nodup_singleton v, fun u hu w hw => ?_⟩, ?_⟩
    · rw [List.mem_singleton.mp hw]; rintro rfl; exact hnot hu
    · intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact hok.2 u hu
      · rw [List.mem_singleton.mp hu]; exact ⟨hvlt, hcur⟩

theorem scanBranchVerts_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some scanBranchVerts) :
    Meets w p f (scanBranchVertsSpec w) := by
  sep_enter ⟨ws, pos, blen, x, hn, gn, owner⟩ with hlen hown hx hhn hcand hownPtr
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_for (fun i (r : ℕ × ℕ) =>
    ⟨[cand, pos, blen, x, hn, gn, ownPtr, i, r.1, r.2],
      i ≤ blen ∧ BranchAssignOk hn gn owner ((ws.drop pos).take i),
      30 * (blen - i) + 20,
      [Assn.list cand ws, Assn.list ownPtr (assignOwner owner x ((ws.drop pos).take i))]⟩)
    with ⟨oldV, oldCur⟩
  · have hpi : pos + i < ws.length := by wr_omega
    have hpi_fit : cand + pos + i < 2 ^ w := by wr_omega
    have hpi_eq : cand + pos + i - cand = pos + i := by wr_omega
    sep_step
    subst hv
    sep_step
    · have hv_lt : ws[pos + i]'hpi < gn := hcond
      have hcur_len : (assignOwner owner x ((ws.drop pos).take i)).length = gn := by
        rw [assignOwner_length, hown]
      have hov_fit : ownPtr + ws[pos + i]'hpi < 2 ^ w := by wr_omega
      have hov_eq : ownPtr + ws[pos + i]'hpi - ownPtr = ws[pos + i]'hpi := by wr_omega
      sep_step
      subst hcur
      sep_step
      · have hstep : BranchAssignOk hn gn owner ((ws.drop pos).take (i + 1)) := by
          rw [drop_take_succ hpi, branchAssignOk_snoc hown hx hinv_1]
          refine ⟨hv_lt, ?_⟩
          rw [List.getD_eq_getElem _ _ (by wr_omega)]
          exact hcond_1
        have hown_next : (assignOwner owner x ((ws.drop pos).take i)).set (ws[pos + i]'hpi) x =
            assignOwner owner x ((ws.drop pos).take (i + 1)) := by
          rw [drop_take_succ hpi, assignOwner_append]
          rfl
        sep_run
      · have hnot : ¬ BranchAssignOk hn gn owner ((ws.drop pos).take blen) := by
          intro hfull
          have hsub : BranchAssignOk hn gn owner ((ws.drop pos).take (i + 1)) := by
            have htk : (ws.drop pos).take (i + 1) =
                ((ws.drop pos).take blen).take (i + 1) := by
              rw [List.take_take, Nat.min_eq_left (by wr_omega)]
            rw [htk]
            exact ⟨hfull.1.sublist (List.take_sublist _ _),
              fun u hu => hfull.2 u (List.mem_of_mem_take hu)⟩
          rw [drop_take_succ hpi, branchAssignOk_snoc hown hx hinv_1] at hsub
          have heq := hsub.2
          rw [List.getD_eq_getElem _ _ (by wr_omega)] at heq
          exact hcond_1 heq
        have hlen_cur : (assignOwner owner x ((ws.drop pos).take i)).length = gn := by
          rw [assignOwner_length, hown]
        sep_apply Assn.list_le_block (a := ownPtr) hlen_cur
        sep_run
        · simp only [show (0 : ℕ) ≠ 1 by wr_omega, ↓reduceIte]
          exact (mul_comm _ _).le.trans (Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_credits (by wr_omega)).le_gc)
    · have hnot : ¬ BranchAssignOk hn gn owner ((ws.drop pos).take blen) := by
        intro hfull
        have hmem : ws[pos + i]'hpi ∈ (ws.drop pos).take blen := by
          have hi : i < ((ws.drop pos).take blen).length := by simp; wr_omega
          have hget : ((ws.drop pos).take blen)[i]'hi = ws[pos + i]'hpi := by
            simp [List.getElem_take, List.getElem_drop]
          exact hget ▸ List.getElem_mem hi
        have := (hfull.2 _ hmem).1
        wr_omega
      have hlen_cur : (assignOwner owner x ((ws.drop pos).take i)).length = gn := by
        rw [assignOwner_length, hown]
      sep_apply Assn.list_le_block (a := ownPtr) hlen_cur
      sep_run
      · simp only [show (0 : ℕ) ≠ 1 by wr_omega, ↓reduceIte]
        exact (mul_comm _ _).le.trans (Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_credits (by wr_omega)).le_gc)
  · sep_run
    simp only [↓reduceIte]
    exact (mul_comm _ _).le.trans (Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_credits (by wr_omega)).le_gc)

/-! ## Procedure 2: `parseMinorBranches` -/

/-- Parse `0 :: encLists branches` from the prefix of `ws`, checking `branches.length = hn`,
all branches nonempty, duplicate-free, `< gn`, and pairwise disjoint, and populating `owner`.
Returns the end position `pos ≥ 2` on success, or `0` on failure. -/
wram_def parseMinorBranches (scanV : ℕ) (cand, len, hn, gn, owner) {
  if len < 2 { return 0 }
  tag := mem[cand]
  if tag == 0 {
    k := mem[cand + 1]
    if k == hn {
      pos := 2
      for x in 0 .. hn {
        if pos < len {
          blen := mem[cand + pos]
          if blen == 0 { return 0 }
          rem := len - pos
          if blen < rem {
            ok := scanV(cand, pos + 1, blen, x, hn, gn, owner)
            if ok == 0 { return 0 }
            pos := pos + 1 + blen
          } else {
            return 0
          }
        } else {
          return 0
        }
      }
      return pos
    } else {
      return 0
    }
  } else {
    return 0
  }
}

/-- `ws` starts with `0 :: encLists branches` of length `pos ≤ ws.length`, with valid ownership. -/
def MinorBranchesParsed (ws : List ℕ) (pos hn gn : ℕ) (branches : List (List ℕ))
    (owner : List ℕ) : Prop :=
  2 ≤ pos ∧ pos ≤ ws.length ∧ branches.length = hn ∧
  ws.take pos = 0 :: encLists branches ∧
  OwnerMatches hn gn branches owner

/-- Exact uniqueness of prefix `encLists` decomposition. -/
theorem encLists_prefix_unique {b₁ b₂ : List (List ℕ)} {t₁ t₂ : List ℕ}
    (h : encLists b₁ ++ t₁ = encLists b₂ ++ t₂) : b₁ = b₂ ∧ t₁ = t₂ := by
  simp only [encLists, List.cons_append] at h
  injection h with hlen hrest
  have haux : ∀ (l₁ l₂ : List (List ℕ)) (s₁ s₂ : List ℕ), l₁.length = l₂.length →
      l₁.flatMap encList ++ s₁ = l₂.flatMap encList ++ s₂ → l₁ = l₂ ∧ s₁ = s₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ s₁ s₂ hl he
      cases l₂ with
      | nil => exact ⟨rfl, he⟩
      | cons _ _ => simp at hl
    | cons a as ih =>
      intro l₂ s₁ s₂ hl he
      cases l₂ with
      | nil => simp at hl
      | cons b bs =>
        simp only [List.flatMap_cons, encList, List.cons_append, List.append_assoc] at he
        injection he with hal hrest2
        have hab := List.append_inj hrest2 hal
        have ⟨has, hs⟩ := ih bs s₁ s₂ (by simp at hl; wr_omega) hab.2
        exact ⟨congrArg₂ List.cons hab.1 has, hs⟩
  exact haux b₁ b₂ t₁ t₂ hlen hrest

/-- Every valid deduplicated minor model induces a prefix parsed by `MinorBranchesParsed`. -/
theorem exists_minorBranchesParsed_of_dedup {H G : Graph} {M : MinorModel}
    (hM : IsDedupMinorModel H G M) :
    ∃ pos owner, MinorBranchesParsed (0 :: M.encode) pos H.n G.n M.branch owner ∧
      (0 :: M.encode).drop pos = encList M.edge := by
  obtain ⟨⟨hblen, helen, hlt, hconn, hdisj, _⟩, hnd⟩ := hM
  let pos := 1 + (encLists M.branch).length
  have htake : (0 :: M.encode).take pos = 0 :: encLists M.branch := by
    change ((0 :: encLists M.branch) ++ encList M.edge).take pos = 0 :: encLists M.branch
    exact List.take_left' (by simp [pos]; wr_omega)
  have hdrop : (0 :: M.encode).drop pos = encList M.edge := by
    change ((0 :: encLists M.branch) ++ encList M.edge).drop pos = encList M.edge
    exact List.drop_left' (by simp [pos]; wr_omega)
  have hpos_ge : 2 ≤ pos := by simp [pos, encLists]; wr_omega
  have hpos_le : pos ≤ (0 :: M.encode).length := by
    simp [pos, MinorModel.encode]; wr_omega
  -- Construct `owner` by folding `assignOwner` over `M.branch`.
  have hown_ex : ∀ (k : ℕ) (hk : k ≤ M.branch.length),
      ∃ owner, OwnerMatches H.n G.n (M.branch.take k) owner := by
    intro k
    induction k with
    | zero => intro _; exact ⟨List.replicate G.n H.n, ownerMatches_nil H.n G.n⟩
    | succ k ih =>
      intro hk
      obtain ⟨owner, hm⟩ := ih (Nat.le_of_succ_le hk)
      have hklt : k < M.branch.length := hk
      have htake_k : M.branch.take (k + 1) = M.branch.take k ++ [M.branch[k]'hklt] :=
        List.take_succ_eq_append_getElem hklt
      rw [htake_k]
      have hlen_k : (M.branch.take k).length = k := by simp; wr_omega
      have hb_pos : 0 < (M.branch[k]'hklt).length := by
        obtain ⟨⟨v, hv⟩⟩ := (hconn k (hblen ▸ hklt)).nonempty
        simp only [MinorModel.branchSet, Set.mem_ofPred_eq, List.getD_eq_getElem _ _ hklt] at hv
        exact List.length_pos_of_mem hv
      have hb_ok : BranchAssignOk H.n G.n owner (M.branch[k]'hklt) := by
        refine ⟨hnd _ (List.getElem_mem hklt), fun v hv => ?_⟩
        have hvs : v ∈ M.branchSet k := by
          simp only [MinorModel.branchSet, Set.mem_ofPred_eq, List.getD_eq_getElem _ _ hklt]
          exact hv
        have hvlt : v < G.n := hlt k (hblen ▸ hklt) v hvs
        refine ⟨hvlt, (hm.2.2.2 v hvlt).2.mpr fun j hj => ?_⟩
        rw [hlen_k] at hj
        have hjlt : j < M.branch.length := lt_trans hj hklt
        rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_take]
        intro hvj
        have hvjs : v ∈ M.branchSet j := by
          simp only [MinorModel.branchSet, Set.mem_ofPred_eq, List.getD_eq_getElem _ _ hjlt]
          exact hvj
        exact Set.disjoint_left.mp (hdisj j (hblen ▸ hjlt) k (hblen ▸ hklt) (Nat.ne_of_lt hj)) hvjs hvs
      exact ⟨_, ownerMatches_snoc hm (by wr_omega) hb_pos hb_ok⟩
  obtain ⟨owner, hm⟩ := hown_ex M.branch.length le_rfl
  rw [List.take_length] at hm
  exact ⟨pos, owner, ⟨hpos_ge, hpos_le, hblen, htake, hm⟩, hdrop⟩

/-- Step cost of `parseMinorBranches`. -/
def parseMinorBranchesCost (hn len : ℕ) : ℕ :=
  80 * (hn + len) + 180

def parseMinorBranchesSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (ws, hn, gn) args => ⨆ (cand : ℕ) (ownPtr : ℕ),
    ⌜args = [cand, ws.length, hn, gn, ownPtr] ∧
      2 < 2 ^ w ∧ hn < 2 ^ w ∧ cand + ws.length < 2 ^ w ∧ ownPtr + gn < 2 ^ w⌝ *
    Assn.list cand ws * Assn.list ownPtr (List.replicate gn hn) *
    $ (parseMinorBranchesCost hn ws.length : ℤ)
  post := fun (ws, hn, gn) args r => ⨆ (cand : ℕ) (ownPtr : ℕ),
    ⌜args = [cand, ws.length, hn, gn, ownPtr] ∧
      (r = 0 → ¬ ∃ pos branches owner, MinorBranchesParsed ws pos hn gn branches owner)⌝ *
    Assn.list cand ws *
    if r = 0 then
      Assn.block ownPtr gn
    else
      ⨆ (branches : List (List ℕ)) (owner : List ℕ),
        ⌜MinorBranchesParsed ws r hn gn branches owner⌝ *
        Assn.list ownPtr owner

private theorem encLists_snoc (bs : List (List ℕ)) (b : List ℕ) :
    (bs ++ [b]).flatMap encList = bs.flatMap encList ++ (b.length :: b) := by
  simp [encList]

private theorem parse_fail_of_prefix_mismatch {ws : List ℕ} {hn gn x pos : ℕ}
    {bs : List (List ℕ)} {owner : List ℕ}
    (hx : x < hn) (hbs_len : bs.length = x)
    (htake : ws.take pos = 0 :: hn :: bs.flatMap encList)
    (_hpos_le : pos ≤ ws.length)
    (hown : OwnerMatches hn gn bs owner)
    (hfail : pos ≥ ws.length ∨
      (∃ hp : pos < ws.length, ws[pos]'hp = 0 ∨
        ws.length ≤ pos + ws[pos]'hp ∨
        ¬ BranchAssignOk hn gn owner ((ws.drop (pos + 1)).take (ws[pos]'hp)))) :
    ¬ ∃ pos' branches owner', MinorBranchesParsed ws pos' hn gn branches owner' := by
  rintro ⟨pos', branches, owner', hge', hle', hblen', htake', hown'⟩
  have hfull : ws = 0 :: hn :: branches.flatMap encList ++ ws.drop pos' := by
    have := List.take_append_drop pos' ws
    rw [htake', encLists, hblen'] at this
    exact this.symm
  have hpre : ws = 0 :: hn :: bs.flatMap encList ++ ws.drop pos := by
    have := List.take_append_drop pos ws
    rw [htake] at this
    exact this.symm
  have hsplit_br : branches = branches.take x ++ branches.drop x := (List.take_append_drop x branches).symm
  have htake_eq : bs = branches.take x ∧ ws.drop pos = (branches.drop x).flatMap encList ++ ws.drop pos' := by
    have heq := hpre.symm.trans hfull
    simp only [List.cons_append] at heq
    injection heq with _ heq1
    injection heq1 with _ heq2
    rw [hsplit_br, List.flatMap_append, List.append_assoc] at heq2
    have haux : ∀ (l₁ l₂ : List (List ℕ)) (s₁ s₂ : List ℕ), l₁.length = l₂.length →
        l₁.flatMap encList ++ s₁ = l₂.flatMap encList ++ s₂ → l₁ = l₂ ∧ s₁ = s₂ := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ s₁ s₂ hl he
        cases l₂ with
        | nil => exact ⟨rfl, he⟩
        | cons _ _ => simp at hl
      | cons a as ih =>
        intro l₂ s₁ s₂ hl he
        cases l₂ with
        | nil => simp at hl
        | cons b bs' =>
          simp only [List.flatMap_cons, encList, List.cons_append, List.append_assoc] at he
          injection he with hal hr
          have hab := List.append_inj hr hal
          have ⟨has, hs⟩ := ih bs' s₁ s₂ (by simp at hl; wr_omega) hab.2
          exact ⟨congrArg₂ List.cons hab.1 has, hs⟩
    exact haux bs (branches.take x) _ _ (by simp [hbs_len, hblen']; wr_omega) heq2
  have hxlt : x < branches.length := hblen' ▸ hx
  have hdrop_cons : branches.drop x = branches[x]'hxlt :: branches.drop (x + 1) :=
    List.drop_eq_getElem_cons hxlt
  have hdrop_ws := htake_eq.2
  simp only [hdrop_cons, List.flatMap_cons, encList, List.cons_append, List.append_assoc] at hdrop_ws
  have hpos_lt : pos < ws.length := by
    have hlen_d : 0 < (ws.drop pos).length := by rw [hdrop_ws]; simp
    simp at hlen_d; wr_omega
  rcases hfail with hge | ⟨hp, hzero | htoolong | hbad⟩
  · wr_omega
  · have hhd : ws[pos]'hp = (branches[x]'hxlt).length := by
      have h0 : (ws.drop pos)[0]'(by simp; wr_omega) = ws[pos]'hp := by simp
      rw [← h0]; simp [hdrop_ws]
    have hpos_b := (hown'.2.1 _ (List.getElem_mem hxlt)).2.1
    wr_omega
  · have hhd : ws[pos]'hp = (branches[x]'hxlt).length := by
      have h0 : (ws.drop pos)[0]'(by simp; wr_omega) = ws[pos]'hp := by simp
      rw [← h0]; simp [hdrop_ws]
    have hlen_d : (ws.drop pos).length ≥ 1 + (branches[x]'hxlt).length := by
      rw [hdrop_ws]; simp; wr_omega
    simp at hlen_d; wr_omega
  · have hhd : ws[pos]'hp = (branches[x]'hxlt).length := by
      have h0 : (ws.drop pos)[0]'(by simp; wr_omega) = ws[pos]'hp := by simp
      rw [← h0]; simp [hdrop_ws]
    have hseg : (ws.drop (pos + 1)).take (ws[pos]'hp) = branches[x]'hxlt := by
      have hd1 : ws.drop (pos + 1) = (ws.drop pos).tail := by
        rw [List.drop_eq_getElem_cons hpos_lt]; simp
      rw [hd1, hdrop_ws, List.tail_cons, hhd, List.take_left]
    rw [hseg] at hbad
    apply hbad
    have hb_prop := hown'.2.1 _ (List.getElem_mem hxlt)
    refine ⟨hb_prop.1, fun v hv => ⟨hb_prop.2.2 v hv, ?_⟩⟩
    refine (hown.2.2.2 v (hb_prop.2.2 v hv)).2.mpr fun j hj => ?_
    rw [htake_eq.1]
    have hjlt : j < x := by simpa [hbs_len] using hj
    have hjbr : j < branches.length := lt_trans hjlt hxlt
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_take]
    intro hvj
    have hvi : v ∈ branches.getD j [] := by rw [List.getD_eq_getElem _ _ hjbr]; exact hvj
    have hvx : v ∈ branches.getD x [] := by rw [List.getD_eq_getElem _ _ hxlt]; exact hv
    exact hown'.2.2.1 j hjbr x hxlt (Nat.ne_of_lt hjlt) v hvi hvx

theorem parseMinorBranches_meets {w : ℕ} {p : Program} {f scanV : ℕ}
    (hp : p.procs[f]? = some (parseMinorBranches scanV))
    (hscan : Meets w p scanV (scanBranchVertsSpec w)) :
    Meets w p f (parseMinorBranchesSpec w) := by
  sep_enter ⟨ws, hn, gn⟩ with hw1 hhn hcand hownPtr
  unfold parseMinorBranchesCost
  sep_step
  · -- `ws.length < 2`
    have hno : ¬ ∃ pos branches owner, MinorBranchesParsed ws pos hn gn branches owner := by
      rintro ⟨pos, _, _, hge, hle, _⟩; wr_omega
    sep_apply Assn.list_le_block (a := ownPtr) (List.length_replicate (n := gn) (a := hn))
    sep_run
    simp only [↓reduceIte]
    exact (mul_comm _ _).le.trans (Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_credits (by wr_omega)).le_gc)
  · -- `2 ≤ ws.length`
    have h0lt : 0 < ws.length := by wr_omega
    have h1lt : 1 < ws.length := by wr_omega
    sep_step -- `skip` after `if len < 2`
    sep_step -- `tag := mem[cand]`
    sep_step -- `if tag == 0`
    · -- `ws[0] = 0`
      sep_step -- `k := mem[cand + 1]`
      sep_step -- `if k == hn`
      · -- `ws[1] = hn`
        sep_step -- `pos := 2`
        sep_for (fun x (st : ℕ × List ℕ × ℕ × ℕ × ℕ) =>
          let pos := st.1
          let own := st.2.1
          ⟨[cand, ws.length, hn, gn, ownPtr, ws[0]'h0lt, ws[1]'h1lt, pos, x,
              st.2.2.1, st.2.2.2.1, st.2.2.2.2],
            x ≤ hn ∧ 2 ≤ pos ∧ pos ≤ ws.length ∧
              ∃ bs : List (List ℕ), bs.length = x ∧
                ws.take pos = 0 :: hn :: bs.flatMap encList ∧
                OwnerMatches hn gn bs own,
            60 * (hn - x) + 60 * (ws.length - pos) + 30,
            [Assn.list cand ws, Assn.list ownPtr own]⟩)
          with ⟨pos, own, oldBlen, oldRem, oldOk⟩
        · -- Loop body: `x < hn`.
          obtain ⟨bs, hbs_len, htake_pos, hown_bs⟩ := hinv_3
          sep_step
          · -- `pos < ws.length`
            have hpl : pos < ws.length := hcond_3
            sep_step
            sep_step
            · -- `blen = 0`: fail.
              have hno := parse_fail_of_prefix_mismatch hhi hbs_len htake_pos hinv_2 hown_bs
                (Or.inr ⟨hpl, Or.inl hcond_4⟩)
              sep_apply Assn.list_le_block (a := ownPtr) hown_bs.1
              sep_run
              simp only [↓reduceIte]
              exact (mul_comm _ _).le.trans (Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_credits (by wr_omega)).le_gc)
            · -- `blen ≠ 0`
              have hbl_pos : 0 < ws[pos]'hpl := Nat.pos_of_ne_zero hcond_4
              sep_step -- `skip`
              sep_step -- `rem := len - pos`
              sep_step -- `if blen < rem`
              · -- `blen < ws.length - pos`: call `scanV`
                have hfit_b : pos + 1 + ws[pos]'hpl ≤ ws.length := by wr_omega
                have hown_len : own.length = gn := hown_bs.1
                sep_step from (ws, pos + 1, ws[pos]'hpl, x, hn, gn, own)
                sep_step -- `if ok == 0`
                · -- `ok = 0`: fail.
                  have hbad : ¬ BranchAssignOk hn gn own ((ws.drop (pos + 1)).take (ws[pos]'hpl)) := by
                    intro hgood
                    have hiff : ok = 1 ↔ BranchAssignOk hn gn own ((ws.drop (pos + 1)).take (ws[pos]'hpl)) := by
                      assumption
                    have := hiff.mpr hgood
                    wr_omega
                  have hno := parse_fail_of_prefix_mismatch hhi hbs_len htake_pos hinv_2 hown_bs
                    (Or.inr ⟨hpl, Or.inr (Or.inr hbad)⟩)
                  simp only [show ok ≠ 1 by wr_omega, ↓reduceIte] at *
                  sep_run
                  · simp only [↓reduceIte]
                    exact (mul_comm _ _).le.trans (Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_credits (by wr_omega)).le_gc)
                  · exact fun _ => hno
                · -- `ok = 1`: advance `pos` and `bs`.
                  have hok_bit : ok = 0 ∨ ok = 1 := by assumption
                  have hok1 : ok = 1 := by rcases hok_bit with h | h <;> wr_omega
                  have hiff : ok = 1 ↔ BranchAssignOk hn gn own ((ws.drop (pos + 1)).take (ws[pos]'hpl)) := by
                    assumption
                  have hgood : BranchAssignOk hn gn own ((ws.drop (pos + 1)).take (ws[pos]'hpl)) :=
                    hiff.mp hok1
                  simp only [hok1, ↓reduceIte] at *
                  let b := (ws.drop (pos + 1)).take (ws[pos]'hpl)
                  have hb_len : b.length = ws[pos]'hpl := by simp [b]; wr_omega
                  have htake_next : ws.take (pos + 1 + ws[pos]'hpl) =
                      0 :: hn :: (bs ++ [b]).flatMap encList := by
                    have h1 : ws.take (pos + 1 + ws[pos]'hpl) =
                        ws.take pos ++ (ws[pos]'hpl :: b) := by
                      have hsplit : ws.take (pos + 1 + ws[pos]'hpl) =
                          ws.take (pos + 1) ++ (ws.drop (pos + 1)).take (ws[pos]'hpl) := by
                        rw [List.take_add]
                      rw [hsplit, List.take_succ_eq_append_getElem hpl, List.append_assoc]
                      rfl
                    rw [h1, htake_pos, encLists_snoc, hb_len]
                    simp [List.cons_append]
                  have hown_next : OwnerMatches hn gn (bs ++ [b]) (assignOwner own x b) := by
                    rw [← hbs_len]
                    exact ownerMatches_snoc hown_bs (by wr_omega) (by wr_omega) hgood
                  sep_run
                  exact ⟨bs ++ [b], by simp [hbs_len], htake_next, hown_next⟩
              · -- `ws.length - pos ≤ blen`: fail.
                have hno := parse_fail_of_prefix_mismatch hhi hbs_len htake_pos hinv_2 hown_bs
                  (Or.inr ⟨hpl, Or.inr (Or.inl (by wr_omega))⟩)
                sep_apply Assn.list_le_block (a := ownPtr) hown_bs.1
                sep_run
                simp only [↓reduceIte]
                exact (mul_comm _ _).le.trans (Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_credits (by wr_omega)).le_gc)
          · -- `ws.length ≤ pos`: fail.
            have hno := parse_fail_of_prefix_mismatch hhi hbs_len htake_pos hinv_2 hown_bs
              (Or.inl (by wr_omega))
            sep_apply Assn.list_le_block (a := ownPtr) hown_bs.1
            sep_run
            simp only [↓reduceIte]
            exact (mul_comm _ _).le.trans (Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_credits (by wr_omega)).le_gc)
        · -- Exit loop: `x = hn`, return `pos ≥ 2`.
          obtain ⟨bs, hbs_len, htake_pos, hown_bs⟩ := hinv_3
          have hpos_ne : pos ≠ 0 := by wr_omega
          have hparsed : MinorBranchesParsed ws pos hn gn bs own := by
            refine ⟨hinv_1, hinv_2, hbs_len, ?_, hown_bs⟩
            rw [htake_pos, encLists, hbs_len]
          sep_run
          simp only [hpos_ne, ↓reduceIte]
          exact le_trans (mul_comm _ _).le (Assn.mul_le_mul_of_le
            (Assn.le_iSup_of bs (Assn.le_iSup_of own (by simp [hparsed])))
            (Assn.noDebt_credits (by wr_omega)).le_gc)
        · -- Entry of `for` loop.
          refine ⟨[], rfl, ?_, ownerMatches_nil hn gn⟩
          rw [List.take_succ_eq_append_getElem h1lt, List.take_succ_eq_append_getElem h0lt]
          simp [hcond_1, hcond_2]
      · -- `ws[1] ≠ hn`
        have hno : ¬ ∃ pos branches owner, MinorBranchesParsed ws pos hn gn branches owner := by
          rintro ⟨pos, branches, _, hge, hle, hblen, htake, _⟩
          have h1 := congrArg (fun l => l.getD 1 0) htake
          rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_take, encLists, hblen] at h1
          simp only [List.getD_cons_succ, List.getD_cons_zero] at h1
          exact hcond_2 h1
        sep_apply Assn.list_le_block (a := ownPtr) (List.length_replicate (n := gn) (a := hn))
        sep_run
        simp only [↓reduceIte]
        exact (mul_comm _ _).le.trans (Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_credits (by wr_omega)).le_gc)
    · -- `ws[0] ≠ 0`
      have hno : ¬ ∃ pos branches owner, MinorBranchesParsed ws pos hn gn branches owner := by
        rintro ⟨pos, branches, _, hge, hle, _, htake, _⟩
        have h0 := congrArg (fun l => l.getD 0 0) htake
        rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_take] at h0
        simp only [List.getD_cons_zero] at h0
        exact hcond_1 h0
      sep_apply Assn.list_le_block (a := ownPtr) (List.length_replicate (n := gn) (a := hn))
      sep_run
      simp only [↓reduceIte]
      exact (mul_comm _ _).le.trans (Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_credits (by wr_omega)).le_gc)

/-! ## Procedure 3: `relaxBranchOnce`, `checkBranchReach`, `checkMinorConnectivity` -/

/-- One edge-relaxation sweep over all edges of `G` restricted to vertices owned by `x`. -/
wram_def relaxBranchOnce (gPtr, gm, owner, reach, x) {
  for j in 0 .. gm {
    u := mem[gPtr + 2 + j + j]
    v := mem[gPtr + 2 + j + j + 1]
    ou := mem[owner + u]
    ov := mem[owner + v]
    if ou == x {
      if ov == x {
        ru := mem[reach + u]
        if ru == 1 {
          mem[reach + v] := 1
        }
        rv := mem[reach + v]
        if rv == 1 {
          mem[reach + u] := 1
        }
      }
    }
  }
  return 0
}

/-- Soundness invariant on `reach`: every marked vertex `< G.n` lies in `S` and is reachable from
`s` inside `G[S]`. -/
def ReachSound (G : Graph) (S : Set ℕ) (s : ℕ) (hs : s ∈ S) (reach : List ℕ) : Prop :=
  reach.length = G.n ∧
  ∀ v < G.n, reach.getD v 0 = 1 →
    ∃ hv : v ∈ S, (G.adj.induce S).Reachable ⟨s, hs⟩ ⟨v, hv⟩

/-- One-step expansion along the first `k` edges of `G`. -/
def ReachExpandedPrefix (G : Graph) (S : Set ℕ) (reach₀ reach : List ℕ) (k : ℕ) : Prop :=
  (∀ v < G.n, reach₀.getD v 0 = 1 → reach.getD v 0 = 1) ∧
  ∀ j < k, ∀ hj : j < G.m,
    let e := G.edge ⟨j, hj⟩
    e.1 ∈ S → e.2 ∈ S →
      (reach₀.getD e.1 0 = 1 → reach.getD e.2 0 = 1) ∧
      (reach₀.getD e.2 0 = 1 → reach.getD e.1 0 = 1)

def relaxBranchOnceSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × ℕ × ℕ × Set ℕ) where
  pre := fun (G, owner, reach₀, x, s, S) args => ⨆ (gPtr : ℕ) (ownPtr : ℕ) (rPtr : ℕ),
    ⌜args = [gPtr, G.m, ownPtr, rPtr, x] ∧
      G.IsSimple ∧ owner.length = G.n ∧ reach₀.length = G.n ∧
      (∀ v < G.n, owner.getD v (x + 1) = x ↔ v ∈ S) ∧
      (∃ hs : s ∈ S, ReachSound G S s hs reach₀) ∧
      1 < 2 ^ w ∧ gPtr + G.encode.length < 2 ^ w ∧
      ownPtr + G.n < 2 ^ w ∧ rPtr + G.n < 2 ^ w⌝ *
    Assn.list gPtr G.encode * Assn.list ownPtr owner * Assn.list rPtr reach₀ *
    $ (110 * G.m + 50 : ℤ)
  post := fun (G, owner, reach₀, x, s, S) args r => ⨆ (gPtr : ℕ) (ownPtr : ℕ) (rPtr : ℕ)
      (reach : List ℕ),
    ⌜args = [gPtr, G.m, ownPtr, rPtr, x] ∧ r = 0 ∧
      (∃ hs : s ∈ S, ReachSound G S s hs reach) ∧
      ReachExpandedPrefix G S reach₀ reach G.m⌝ *
    Assn.list gPtr G.encode * Assn.list ownPtr owner * Assn.list rPtr reach

private theorem reachSound_set_of_adj {G : Graph} {S : Set ℕ} {s : ℕ} {hs : s ∈ S}
    {reach : List ℕ} (hS : ReachSound G S s hs reach)
    {u v : ℕ} (hu_lt : u < G.n) (hv_lt : v < G.n) (hvS : v ∈ S)
    (hru : reach.getD u 0 = 1) (hadj : G.adj.Adj u v) :
    ReachSound G S s hs (reach.set v 1) := by
  refine ⟨by simp [hS.1], fun y hy hget => ?_⟩
  by_cases hyv : y = v
  · subst hyv
    obtain ⟨huS, hru_r⟩ := hS.2 u hu_lt hru
    exact ⟨hvS, hru_r.trans (SimpleGraph.Adj.reachable (show (G.adj.induce S).Adj ⟨u, huS⟩ ⟨y, hvS⟩ from hadj))⟩
  · rw [List.getD_eq_getElem _ _ (by simp [hS.1]; wr_omega), List.getElem_set_ne (Ne.symm hyv),
      ← List.getD_eq_getElem _ _ (by rw [hS.1]; exact hy)] at hget
    exact hS.2 y hy hget

private theorem reach_set_mono {n : ℕ} {reach : List ℕ} (hlen : reach.length = n)
    {v y : ℕ} (hy : y < n) (h : reach.getD y 0 = 1) :
    (reach.set v 1).getD y 0 = 1 := by
  by_cases hyv : y = v
  · subst hyv
    rw [List.getD_eq_getElem _ _ (by simp [hlen]; exact hy), List.getElem_set_self]
  · rw [List.getD_eq_getElem _ _ (by simp [hlen]; exact hy), List.getElem_set_ne (Ne.symm hyv),
      ← List.getD_eq_getElem _ _ (by rw [hlen]; exact hy)]
    exact h

private theorem edgeCells_getElem_even (E : List (ℕ × ℕ)) {j : ℕ} (hj : j < E.length) :
    (edgeCells E)[2 * j]'(by rw [length_edgeCells]; wr_omega) = (E[j]'hj).1 := by
  induction E generalizing j with
  | nil => simp at hj
  | cons e es ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have hj' : j < es.length := by simpa using hj
      have hcons : edgeCells (e :: es) = e.1 :: e.2 :: edgeCells es := rfl
      simp only [hcons, show 2 * (j + 1) = (2 * j) + 2 by wr_omega, List.getElem_cons_succ]
      exact ih hj'

private theorem edgeCells_getElem_odd (E : List (ℕ × ℕ)) {j : ℕ} (hj : j < E.length) :
    (edgeCells E)[2 * j + 1]'(by rw [length_edgeCells]; wr_omega) = (E[j]'hj).2 := by
  induction E generalizing j with
  | nil => simp at hj
  | cons e es ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have hj' : j < es.length := by simpa using hj
      have hcons : edgeCells (e :: es) = e.1 :: e.2 :: edgeCells es := rfl
      simp only [hcons, show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by wr_omega, List.getElem_cons_succ]
      exact ih hj'

theorem relaxBranchOnce_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some relaxBranchOnce) :
    Meets w p f (relaxBranchOnceSpec w) := by
  sep_enter ⟨G, owner, reach₀, x, s, S⟩ with hG hown hreach0 hSown hsSound hw1 hgPtr hownPtr hrPtr
  obtain ⟨hs, hsound0⟩ := hsSound
  have hGenc : G.encode.length = 2 + G.m + G.m := by rw [graph_encode_length]; wr_omega
  sep_for (fun j (st : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let rcur := st.1
    ⟨[gPtr, G.m, ownPtr, rPtr, x, j, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1,
        st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      j ≤ G.m ∧ ReachSound G S s hs rcur ∧ ReachExpandedPrefix G S reach₀ rcur j,
      95 * (G.m - j) + 20,
      [Assn.list gPtr G.encode, Assn.list ownPtr owner, Assn.list rPtr rcur]⟩)
    with ⟨rcur, oldU, oldV, oldOu, oldOv, oldRu, oldRv⟩
  · have hjlt : j < G.m := hhi
    have hu_idx : 2 + j + j < G.encode.length := by wr_omega
    have hv_idx : 2 + j + j + 1 < G.encode.length := by wr_omega
    have hu_eq : G.encode[2 + j + j]'hu_idx = (G.edge ⟨j, hjlt⟩).1 := by
      have h1 : G.encode = G.n :: G.m :: edgeCells G.edges := rfl
      have h2 := edgeCells_getElem_even G.edges hjlt
      simp only [h1, List.getElem_cons_succ, show 2 + j + j = 2 * j + 2 by wr_omega]
      simpa [Graph.edge] using h2
    have hv_eq : G.encode[2 + j + j + 1]'hv_idx = (G.edge ⟨j, hjlt⟩).2 := by
      have h1 : G.encode = G.n :: G.m :: edgeCells G.edges := rfl
      have h2 := edgeCells_getElem_odd G.edges hjlt
      simp only [h1, List.getElem_cons_succ, show 2 + j + j + 1 = (2 * j + 1) + 2 by wr_omega]
      simpa [Graph.edge] using h2
    let e := G.edge ⟨j, hjlt⟩
    have he_mem : e ∈ G.edges := List.getElem_mem hjlt
    have he_val : e.1 < G.n ∧ e.2 < G.n := hG.1 e he_mem
    have he_ne : e.1 ≠ e.2 := hG.2.1 e he_mem
    have hadj_uv : G.adj.Adj e.1 e.2 := ⟨he_ne, e, he_mem, Or.inl ⟨rfl, rfl⟩⟩
    have hadj_vu : G.adj.Adj e.2 e.1 := hadj_uv.symm
    have hgu_fit : gPtr + 2 + j + j < 2 ^ w := by wr_omega
    have hgv_fit : gPtr + 2 + j + j + 1 < 2 ^ w := by wr_omega
    have hgu_sub : gPtr + 2 + j + j - gPtr = 2 + j + j := by wr_omega
    have hgv_sub : gPtr + 2 + j + j + 1 - gPtr = 2 + j + j + 1 := by wr_omega
    have hu_eq' : G.encode[j + j + 2]'(by wr_omega) = (G.edge ⟨j, hjlt⟩).1 := by
      have h1 : G.encode = G.n :: G.m :: edgeCells G.edges := rfl
      have h2 := edgeCells_getElem_even G.edges hjlt
      simp only [h1, List.getElem_cons_succ, show j + j = 2 * j by wr_omega]
      simpa [Graph.edge] using h2
    have hv_eq' : G.encode[j + j + 3]'(by wr_omega) = (G.edge ⟨j, hjlt⟩).2 := by
      have h1 : G.encode = G.n :: G.m :: edgeCells G.edges := rfl
      have h2 := edgeCells_getElem_odd G.edges hjlt
      simp only [h1, List.getElem_cons_succ, show j + j + 1 = 2 * j + 1 by wr_omega]
      simpa [Graph.edge] using h2
    sep_step
    rw [hu_eq'] at hu; subst hu
    sep_step
    rw [hv_eq'] at hv; subst hv
    have hou_fit : ownPtr + e.1 < 2 ^ w := by wr_omega
    have hov_fit : ownPtr + e.2 < 2 ^ w := by wr_omega
    have he1_own : e.1 < owner.length := by wr_omega
    have he2_own : e.2 < owner.length := by wr_omega
    sep_step; subst hou
    sep_step; subst hov
    have hcur_len : rcur.length = G.n := hinv_1.1
    have hru_fit : rPtr + e.1 < 2 ^ w := by wr_omega
    have hrv_fit : rPtr + e.2 < 2 ^ w := by wr_omega
    have he1_rcur : e.1 < rcur.length := by wr_omega
    have he2_rcur : e.2 < rcur.length := by wr_omega
    sep_step
    · -- `owner[e.1] = x`
      have he1S : e.1 ∈ S := (hSown e.1 he_val.1).mp (by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hcond)
      sep_step
      · -- `owner[e.2] = x`
        have he2S : e.2 ∈ S := (hSown e.2 he_val.2).mp (by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hcond_1)
        sep_step; subst hru
        sep_step
        · -- `rcur[e.1] = 1` → set `rcur[e.2] := 1`
          have hs1 : ReachSound G S s hs (rcur.set e.2 1) :=
            reachSound_set_of_adj hinv_1 he_val.1 he_val.2 he2S
              (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hcond_2) hadj_uv
          have hrc1_len : (rcur.set e.2 1).length = G.n := by simp [hcur_len]
          have he1_rc1 : e.1 < (rcur.set e.2 1).length := by wr_omega
          have he2_rc1 : e.2 < (rcur.set e.2 1).length := by wr_omega
          sep_step
          sep_step; subst hrv
          sep_step
          · -- `(rcur.set e.2 1)[e.2] = 1` → set `e.1 := 1`
            let rnext := (rcur.set e.2 1).set e.1 1
            have hs2 : ReachSound G S s hs rnext :=
              reachSound_set_of_adj hs1 he_val.2 he_val.1 he1S
                (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hcond_3) hadj_vu
            have hexp : ReachExpandedPrefix G S reach₀ rnext (j + 1) := by
              refine ⟨fun v hv hr0 => reach_set_mono hrc1_len hv
                (reach_set_mono hcur_len hv (hinv_2.1 v hv hr0)), fun k hk hklt h1 h2 => ?_⟩
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk' | rfl
              · have hp := hinv_2.2 k hk' hklt h1 h2
                have hv_k := hG.1 _ (List.getElem_mem hklt)
                exact ⟨fun h => reach_set_mono hrc1_len hv_k.2 (reach_set_mono hcur_len hv_k.2 (hp.1 h)),
                  fun h => reach_set_mono hrc1_len hv_k.1 (reach_set_mono hcur_len hv_k.1 (hp.2 h))⟩
              · refine ⟨fun _ => reach_set_mono hrc1_len he_val.2 ?_, fun _ => ?_⟩
                · rw [List.getD_eq_getElem _ _ (by rw [hrc1_len]; exact he_val.2), List.getElem_set_self]
                · rw [List.getD_eq_getElem _ _ (by simp [rnext, hrc1_len]; exact he_val.1),
                    List.getElem_set_self]
            sep_run
          · -- `(rcur.set e.2 1)[e.2] ≠ 1` (impossible, since we just set it to 1!)
            have : (rcur.set e.2 1)[e.2]'(by wr_omega) = 1 := by simp
            exact (hcond_3 this).elim
        · -- `rcur[e.1] ≠ 1`
          have hne_u : reach₀.getD e.1 0 ≠ 1 := fun h =>
            hcond_2 (by have := hinv_2.1 e.1 he_val.1 h; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this)
          sep_step
          sep_step; subst hrv
          sep_step
          · -- `rcur[e.2] = 1` → set `e.1 := 1`
            let rnext := rcur.set e.1 1
            have hs1 : ReachSound G S s hs rnext :=
              reachSound_set_of_adj hinv_1 he_val.2 he_val.1 he1S
                (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hcond_3) hadj_vu
            have hexp : ReachExpandedPrefix G S reach₀ rnext (j + 1) := by
              refine ⟨fun v hv hr0 => reach_set_mono hcur_len hv (hinv_2.1 v hv hr0),
                fun k hk hklt h1 h2 => ?_⟩
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk' | rfl
              · have hp := hinv_2.2 k hk' hklt h1 h2
                have hv_k := hG.1 _ (List.getElem_mem hklt)
                exact ⟨fun h => reach_set_mono hcur_len hv_k.2 (hp.1 h),
                  fun h => reach_set_mono hcur_len hv_k.1 (hp.2 h)⟩
              · refine ⟨fun h => (hne_u h).elim, fun _ => ?_⟩
                rw [List.getD_eq_getElem _ _ (by simp [rnext, hcur_len]; exact he_val.1),
                  List.getElem_set_self]
            sep_run
          · -- `rcur[e.2] ≠ 1`
            have hne_v : reach₀.getD e.2 0 ≠ 1 := fun h =>
              hcond_3 (by have := hinv_2.1 e.2 he_val.2 h; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this)
            have hexp : ReachExpandedPrefix G S reach₀ rcur (j + 1) := by
              refine ⟨hinv_2.1, fun k hk hklt h1 h2 => ?_⟩
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk' | rfl
              · exact hinv_2.2 k hk' hklt h1 h2
              · exact ⟨fun h => (hne_u h).elim, fun h => (hne_v h).elim⟩
            sep_run
      · -- `owner[e.2] ≠ x`
        have he2nS : e.2 ∉ S := fun h =>
          hcond_1 (by have := (hSown e.2 he_val.2).mpr h; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this)
        have hexp : ReachExpandedPrefix G S reach₀ rcur (j + 1) := by
          refine ⟨hinv_2.1, fun k hk hklt h1 h2 => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk' | rfl
          · exact hinv_2.2 k hk' hklt h1 h2
          · exact (he2nS h2).elim
        sep_run
    · -- `owner[e.1] ≠ x`
      have he1nS : e.1 ∉ S := fun h =>
        hcond (by have := (hSown e.1 he_val.1).mpr h; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this)
      have hexp : ReachExpandedPrefix G S reach₀ rcur (j + 1) := by
        refine ⟨hinv_2.1, fun k hk hklt h1 h2 => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk' | rfl
        · exact hinv_2.2 k hk' hklt h1 h2
        · exact (he1nS h1).elim
      sep_run
  · sep_run
    exact ⟨hs, hinv_1⟩

/-- Repeat `relaxBranchOnce` `blen` times to compute exact reachability in `G[S]`. -/
wram_def checkBranchReach (relax : ℕ) (gPtr, gm, owner, reach, x, blen) {
  for step in 0 .. blen {
    tmp := relax(gPtr, gm, owner, reach, x)
  }
  return 0
}

private theorem reach_of_walk_length {G : Graph} {S : Set ℕ} {s : ℕ} {hs : s ∈ S}
    {reach : List ℕ} {k : ℕ}
    (hS_lt : ∀ v ∈ S, v < G.n)
    (hwalk : ∀ v (hv : v ∈ S) (p : (G.adj.induce S).Walk ⟨s, hs⟩ ⟨v, hv⟩),
      p.length ≤ k → reach.getD v 0 = 1)
    {reach' : List ℕ} (hexp : ReachExpandedPrefix G S reach reach' G.m) :
    ∀ v (hv : v ∈ S) (p : (G.adj.induce S).Walk ⟨s, hs⟩ ⟨v, hv⟩),
      p.length ≤ k + 1 → reach'.getD v 0 = 1 := by
  intro v hv p hplen
  have hrevlen : p.reverse.length ≤ k + 1 := by simpa using hplen
  cases hrev : p.reverse with
  | nil =>
    exact hexp.1 s (hS_lt s hs) (hwalk s hs .nil (Nat.zero_le k))
  | @cons _ u _ hadj q =>
    have hqlen : q.reverse.length ≤ k := by
      rw [hrev, SimpleGraph.Walk.length_cons] at hrevlen
      simpa using (by wr_omega : q.length ≤ k)
    have hru : reach.getD u.1 0 = 1 := hwalk u.1 u.2 q.reverse hqlen
    obtain ⟨_, e, he, hjoins⟩ := hadj.symm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have hex := hexp.2 j hj hj
    have huS : u.1 ∈ S := u.2
    change (G.edges[j]'hj).1 ∈ S → (G.edges[j]'hj).2 ∈ S →
      (reach.getD (G.edges[j]'hj).1 0 = 1 → reach'.getD (G.edges[j]'hj).2 0 = 1) ∧
      (reach.getD (G.edges[j]'hj).2 0 = 1 → reach'.getD (G.edges[j]'hj).1 0 = 1) at hex
    rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hex
      exact (hex huS hv).1 hru
    · rw [h1, h2] at hex
      exact (hex hv huS).2 hru

private theorem exists_short_walk_of_reachable {G : Graph} {b : List ℕ} {s v : ℕ}
    (hnd : b.Nodup) (hs : s ∈ ({u | u ∈ b} : Set ℕ)) (hv : v ∈ ({u | u ∈ b} : Set ℕ))
    (hr : (G.adj.induce {u | u ∈ b}).Reachable ⟨s, hs⟩ ⟨v, hv⟩) :
    ∃ p : (G.adj.induce {u | u ∈ b}).Walk ⟨s, hs⟩ ⟨v, hv⟩, p.length ≤ b.length := by
  obtain ⟨w⟩ := hr
  let p := w.toPath
  refine ⟨p.1, ?_⟩
  have hsup_nd : (p.1.support.map Subtype.val).Nodup :=
    p.2.support_nodup.map (fun _ _ h => Subtype.ext h)
  have hsub : (p.1.support.map Subtype.val).toFinset ⊆ b.toFinset := by
    intro y hy
    obtain ⟨⟨z, hz⟩, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact List.mem_toFinset.mpr hz
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hsup_nd, List.toFinset_card_of_nodup hnd,
    List.length_map, SimpleGraph.Walk.length_support] at hc
  wr_omega

def checkBranchReachSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (G, owner, reach₀, x, s, b) args => ⨆ (gPtr : ℕ) (ownPtr : ℕ) (rPtr : ℕ),
    let S : Set ℕ := {v | v ∈ b}
    ⌜args = [gPtr, G.m, ownPtr, rPtr, x, b.length] ∧
      G.IsSimple ∧ b.Nodup ∧ owner.length = G.n ∧ reach₀.length = G.n ∧
      (∀ v ∈ b, v < G.n) ∧
      (∀ v < G.n, owner.getD v (x + 1) = x ↔ v ∈ S) ∧
      (∃ hs : s ∈ S, reach₀.getD s 0 = 1 ∧ ReachSound G S s hs reach₀) ∧
      1 < 2 ^ w ∧ gPtr + G.encode.length < 2 ^ w ∧
      ownPtr + G.n < 2 ^ w ∧ rPtr + G.n < 2 ^ w⌝ *
    Assn.list gPtr G.encode * Assn.list ownPtr owner * Assn.list rPtr reach₀ *
    $ ((110 * G.m + 100) * b.length + 40 : ℤ)
  post := fun (G, owner, _, x, s, b) args r => ⨆ (gPtr : ℕ) (ownPtr : ℕ) (rPtr : ℕ)
      (reach : List ℕ),
    let S : Set ℕ := {v | v ∈ b}
    ⌜args = [gPtr, G.m, ownPtr, rPtr, x, b.length] ∧ r = 0 ∧ reach.length = G.n ∧
      ∃ hs : s ∈ S, ∀ v (hv : v ∈ S),
        reach.getD v 0 = 1 ↔ (G.adj.induce S).Reachable ⟨s, hs⟩ ⟨v, hv⟩⌝ *
    Assn.list gPtr G.encode * Assn.list ownPtr owner * Assn.list rPtr reach

theorem checkBranchReach_meets {w : ℕ} {p : Program} {f relax : ℕ}
    (hp : p.procs[f]? = some (checkBranchReach relax))
    (hrel : Meets w p relax (relaxBranchOnceSpec w)) :
    Meets w p f (checkBranchReachSpec w) := by
  sep_enter ⟨G, owner, reach₀, x, s, b⟩ with hG hnd hown hreach0 hblt hSown hsInit hw1 hgPtr hownPtr hrPtr
  obtain ⟨hs, hrs0, hsound0⟩ := hsInit
  let S : Set ℕ := {v | v ∈ b}
  sep_for (fun step (st : List ℕ × ℕ) =>
    let rcur := st.1
    ⟨[gPtr, G.m, ownPtr, rPtr, x, b.length, step, st.2],
      step ≤ b.length ∧ ReachSound G S s hs rcur ∧
        ∀ v (hv : v ∈ S) (p : (G.adj.induce S).Walk ⟨s, hs⟩ ⟨v, hv⟩),
          p.length ≤ step → rcur.getD v 0 = 1,
      (110 * G.m + 85) * (b.length - step) + 15,
      [Assn.list gPtr G.encode, Assn.list ownPtr owner, Assn.list rPtr rcur]⟩)
    with ⟨rcur, oldTmp⟩
  · have hrcur_len : rcur.length = G.n := hinv_1.1
    have hrcur_ex : ∃ hs : s ∈ S, ReachSound G S s hs rcur := ⟨hs, hinv_1⟩
    sep_step from (G, owner, rcur, x, s, S)
    · obtain ⟨_, hsound1⟩ := h_1; exact hsound1
    · exact reach_of_walk_length (hs := hs) (fun v hv => hblt v hv) hinv_2 h_2
  · have hfin : ∃ hs : s ∈ S, ∀ v (hv : v ∈ S),
        rcur.getD v 0 = 1 ↔ (G.adj.induce S).Reachable ⟨s, hs⟩ ⟨v, hv⟩ :=
      ⟨hs, fun v hv => ⟨fun hr => (hinv_1.2 v (hblt v hv) hr).2, fun hr => by
        obtain ⟨wp, hwplen⟩ := exists_short_walk_of_reachable hnd hs hv hr
        exact hinv_2 v hv wp hwplen⟩⟩
    have hlen_fin : rcur.length = G.n := hinv_1.1
    sep_run
  · intro v hv p hp0
    cases p with
    | nil => exact hrs0
    | cons _ _ => simp at hp0

/-- Check that every branch `0 .. hn - 1` encoded in `ws` induces a connected subgraph of `G`. -/
wram_def checkMinorConnectivity (fill checkReach : ℕ) (cand, hn, gPtr, gn, gm, owner, reach) {
  pos := 2
  for x in 0 .. hn {
    blen := mem[cand + pos]
    s := mem[cand + pos + 1]
    tmp := fill(reach, gn, 0)
    mem[reach + s] := 1
    tmp := checkReach(gPtr, gm, owner, reach, x, blen)
    for i in 0 .. blen {
      v := mem[cand + pos + 1 + i]
      rv := mem[reach + v]
      if rv == 1 {
        skip
      } else {
        return 0
      }
    }
    pos := pos + 1 + blen
  }
  return 1
}

def checkMinorConnectivityCost (hn gn gm : ℕ) : ℕ :=
  (hn + 1) * (14 * gn + 180) + (110 * gm + 220) * gn + 200

def checkMinorConnectivitySpec (w : ℕ) :
    Spec (Graph × List ℕ × ℕ × ℕ × List (List ℕ) × List ℕ) where
  pre := fun (G, ws, posEnd, hn, branches, owner) args =>
    ⨆ (cand : ℕ) (gPtr : ℕ) (ownPtr : ℕ) (rPtr : ℕ),
    ⌜args = [cand, hn, gPtr, G.n, G.m, ownPtr, rPtr] ∧
      G.IsSimple ∧ MinorBranchesParsed ws posEnd hn G.n branches owner ∧
      2 < 2 ^ w ∧ hn < 2 ^ w ∧ cand + ws.length < 2 ^ w ∧
      gPtr + G.encode.length < 2 ^ w ∧ ownPtr + G.n < 2 ^ w ∧ rPtr + G.n < 2 ^ w⌝ *
    Assn.list cand ws * Assn.list gPtr G.encode * Assn.list ownPtr owner * Assn.block rPtr G.n *
    $ (checkMinorConnectivityCost hn G.n G.m : ℤ)
  post := fun (G, ws, _, hn, branches, owner) args r =>
    ⨆ (cand : ℕ) (gPtr : ℕ) (ownPtr : ℕ) (rPtr : ℕ),
    ⌜args = [cand, hn, gPtr, G.n, G.m, ownPtr, rPtr] ∧ (r = 0 ∨ r = 1) ∧
      (r = 1 ↔ ∀ x < hn, G.IsConnectedSet {v | v ∈ branches.getD x []})⌝ *
    Assn.list cand ws * Assn.list gPtr G.encode * Assn.list ownPtr owner * Assn.block rPtr G.n

private theorem branches_sum_len_le {hn gn : ℕ} {branches : List (List ℕ)} {owner : List ℕ}
    (hm : OwnerMatches hn gn branches owner) :
    (branches.map List.length).sum ≤ gn := by
  have hflat_nd : branches.flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun b hb => (hm.2.1 b hb).1, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.disjoint_iff_ne]
    intro u hu v hv huv; subst huv
    exact hm.2.2.1 i hi j hj (Nat.ne_of_lt hij) u
      (by rw [List.getD_eq_getElem _ _ hi]; exact hu)
      (by rw [List.getD_eq_getElem _ _ hj]; exact hv)
  have hsub : branches.flatten.toFinset ⊆ Finset.range gn := by
    intro v hv
    obtain ⟨b, hb, hvb⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hv)
    exact Finset.mem_range.mpr ((hm.2.1 b hb).2.2 v hvb)
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hflat_nd, Finset.card_range, List.length_flatten] at hc
  exact hc

private theorem parsed_branch_slice {ws : List ℕ} {posEnd hn gn x : ℕ}
    {branches : List (List ℕ)} {owner : List ℕ}
    (hp : MinorBranchesParsed ws posEnd hn gn branches owner) (hx : x < hn) :
    let pos := 2 + ((branches.take x).flatMap encList).length
    let b := branches[x]'(hp.2.2.1 ▸ hx)
    pos + 1 + b.length ≤ posEnd ∧
    (∃ h1 : pos < ws.length, ws[pos]'h1 = b.length) ∧
    ∀ i (hi : i < b.length), ∃ h2 : pos + 1 + i < ws.length, ws[pos + 1 + i]'h2 = b[i]'hi := by
  obtain ⟨_, hle, hblen, htake, _⟩ := hp
  have hxlt : x < branches.length := hblen ▸ hx
  have hsplit : branches = branches.take x ++ branches[x]'hxlt :: branches.drop (x + 1) := by
    conv_lhs => rw [← List.take_append_drop x branches, List.drop_eq_getElem_cons hxlt]
  let pre := (branches.take x).flatMap encList
  have hws : ws.take posEnd = (0 :: hn :: pre) ++
      ((branches[x]'hxlt).length :: branches[x]'hxlt ++ (branches.drop (x + 1)).flatMap encList) := by
    rw [htake, encLists, hblen]
    conv_lhs => rw [hsplit]
    rw [List.flatMap_append, List.flatMap_cons]
    simp only [encList, pre, List.cons_append]
  have hpos_le : 2 + pre.length + 1 + (branches[x]'hxlt).length ≤ posEnd := by
    have hl := congrArg List.length hws
    simp only [List.length_take, Nat.min_eq_left hle, List.length_append, List.length_cons] at hl
    wr_omega
  refine ⟨hpos_le, ⟨by dsimp only [pre] at hpos_le; wr_omega, ?_⟩, fun i hi => ⟨by dsimp only [pre] at hpos_le; wr_omega, ?_⟩⟩
  · have h1 : (ws.take posEnd)[2 + pre.length]'(by simp only [List.length_take, Nat.min_eq_left hle]; wr_omega) =
        ws[2 + pre.length]'(by wr_omega) := List.getElem_take
    rw [← h1]
    simp only [hws]
    rw [List.getElem_append_right (by simp only [List.length_cons]; wr_omega)]
    simp only [List.length_cons, show 2 + pre.length - (pre.length + 1 + 1) = 0 by wr_omega,
      List.cons_append, List.getElem_cons_zero]
  · have h1 : (ws.take posEnd)[2 + pre.length + 1 + i]'(by simp only [List.length_take, Nat.min_eq_left hle]; wr_omega) =
        ws[2 + pre.length + 1 + i]'(by wr_omega) := List.getElem_take
    rw [← h1]
    simp only [hws]
    rw [List.getElem_append_right (by simp only [List.length_cons]; wr_omega)]
    simp only [List.length_cons, show 2 + pre.length + 1 + i - (pre.length + 1 + 1) = i + 1 by wr_omega,
      List.cons_append, List.getElem_cons_succ]
    rw [List.getElem_append_left hi]

private theorem connected_iff_all_reachable {G : Graph} {b : List ℕ} {s : ℕ}
    (hs : s ∈ ({v | v ∈ b} : Set ℕ)) :
    G.IsConnectedSet {v | v ∈ b} ↔
      ∀ v (hv : v ∈ ({v | v ∈ b} : Set ℕ)),
        (G.adj.induce {v | v ∈ b}).Reachable ⟨s, hs⟩ ⟨v, hv⟩ := by
  constructor
  · intro hconn v hv; exact hconn.preconnected ⟨s, hs⟩ ⟨v, hv⟩
  · intro hall
    have : Nonempty ({v | v ∈ b} : Set ℕ) := ⟨⟨s, hs⟩⟩
    refine ⟨fun u w => (hall u.1 u.2).symm.trans (hall w.1 w.2)⟩

theorem checkMinorConnectivity_meets {w : ℕ} {p : Program} {f fill checkReach : ℕ}
    (hp : p.procs[f]? = some (checkMinorConnectivity fill checkReach))
    (hfill : p.procs[fill]? = some WordRAM.Std.fill)
    (hreach : Meets w p checkReach (checkBranchReachSpec w)) :
    Meets w p f (checkMinorConnectivitySpec w) := by
  have hfillSpec := WordRAM.Std.fill_meets (w := w) hfill
  sep_enter ⟨G, ws, posEnd, hn, branches, owner⟩ with hG hparsed hw1 hhn hcand hgPtr hownPtr hrPtr
  unfold checkMinorConnectivityCost
  have hsum_all := branches_sum_len_le hparsed.2.2.2.2
  sep_step
  sep_for (fun x (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let pos := st.1
    let remLen := ((branches.drop x).map List.length).sum
    ⟨[cand, hn, gPtr, G.n, G.m, ownPtr, rPtr, pos, x, st.2.1, st.2.2.1, st.2.2.2.1,
        st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      x ≤ hn ∧ pos = 2 + ((branches.take x).flatMap encList).length ∧
        ∀ y < x, G.IsConnectedSet {v | v ∈ branches.getD y []},
      (hn - x) * (14 * G.n + 150) + (110 * G.m + 200) * remLen + 30,
      [Assn.list cand ws, Assn.list gPtr G.encode, Assn.list ownPtr owner, Assn.block rPtr G.n]⟩)
    with ⟨pos, oldBlen, oldS, oldTmp, oldI, oldV, oldRv⟩
  · -- Loop body: `x < hn`.
    have hxlt : x < branches.length := hparsed.2.2.1 ▸ hhi
    let b := branches[x]'hxlt
    have hslice := parsed_branch_slice hparsed hhi
    obtain ⟨hpos_le, ⟨hpos_lt, hblen_val⟩, hget_b⟩ := hslice
    have hblen_val' : ws[pos]'(by wr_omega) = b.length := by convert hblen_val using 2
    have hget_b' : ∀ i (hi : i < b.length), ∃ h2 : pos + 1 + i < ws.length, ws[pos + 1 + i]'h2 = b[i]'hi := by
      intro i hi
      obtain ⟨h2, heq⟩ := hget_b i hi
      exact ⟨by wr_omega, by convert heq using 2; wr_omega⟩
    have hb_prop := hparsed.2.2.2.2.2.1 b (List.getElem_mem hxlt)
    have hb_pos : 0 < b.length := hb_prop.2.1
    have hs_get := hget_b' 0 hb_pos
    obtain ⟨hs_lt, hs_eq⟩ := hs_get
    let s := b[0]'hb_pos
    have hs_mem : s ∈ ({v | v ∈ b} : Set ℕ) := List.getElem_mem hb_pos
    have hs_lt_gn : s < G.n := hb_prop.2.2 s hs_mem
    have hpos_fit : cand + pos < 2 ^ w := by wr_omega
    have hs_fit : cand + pos + 1 < 2 ^ w := by wr_omega
    sep_step
    rw [hblen_val'] at *
    sep_step
    have hs_val : ws[pos + 1]'(by wr_omega) = s := by convert hs_eq using 2
    rw [hs_val] at hs_1; subst hs_1
    -- Unpack `Assn.block rPtr G.n` for `fill`.
    sep_apply (show Assn.block rPtr G.n = ⨆ ys : List ℕ, ⌜ys.length = G.n⌝ * Assn.list rPtr ys from rfl)
    sep_step from (ys, 0)
    rw [h]
    have hrs_fit : rPtr + s < 2 ^ w := by wr_omega
    sep_step
    -- Call `checkReach` with `reach₀ = (List.replicate G.n 0).set s 1`.
    let reach₀ := (List.replicate G.n 0).set s 1
    have hSown : ∀ v < G.n, owner.getD v (x + 1) = x ↔ v ∈ ({u | u ∈ b} : Set ℕ) := by
      intro v hv
      have hown_v := (hparsed.2.2.2.2.2.2.2 v hv).1 x hxlt
      rw [List.getD_eq_getElem _ _ hxlt] at hown_v
      have hlen_o : owner.length = G.n := hparsed.2.2.2.2.1
      rw [List.getD_eq_getElem _ _ (by wr_omega)] at hown_v ⊢
      exact hown_v
    have hsound0 : ReachSound G {u | u ∈ b} s hs_mem reach₀ := by
      refine ⟨by simp [reach₀], fun v hv hrv => ?_⟩
      by_cases hvs : v = s
      · subst hvs; exact ⟨hs_mem, SimpleGraph.Reachable.refl _⟩
      · rw [List.getD_eq_getElem _ _ (by simp [reach₀]; wr_omega),
          List.getElem_set_ne (Ne.symm hvs), List.getElem_replicate] at hrv
        wr_omega
    have hrs0 : reach₀.getD s 0 = 1 := by
      rw [List.getD_eq_getElem _ _ (by simp [reach₀]; wr_omega)]
      simp [reach₀]
    have hinit_ex : ∃ hs : s ∈ ({u | u ∈ b} : Set ℕ),
        reach₀.getD s 0 = 1 ∧ ReachSound G {u | u ∈ b} s hs reach₀ := ⟨hs_mem, hrs0, hsound0⟩
    have hown_len : owner.length = G.n := hparsed.2.2.2.2.1
    have hr0_len : reach₀.length = G.n := by simp [reach₀]
    have hb_nd : b.Nodup := hb_prop.1
    have hb_lt : ∀ v ∈ b, v < G.n := hb_prop.2.2
    sep_step from (G, owner, reach₀, x, s, b)
    have hreach_len : reach.length = G.n := by assumption
    have hreach_ex : ∃ hs : s ∈ ({u | u ∈ b} : Set ℕ), ∀ v (hv : v ∈ ({u | u ∈ b} : Set ℕ)),
        reach.getD v 0 = 1 ↔ (G.adj.induce {u | u ∈ b}).Reachable ⟨s, hs⟩ ⟨v, hv⟩ := by assumption
    obtain ⟨hs', hreach_iff'⟩ := hreach_ex
    have hrem_split : ((branches.drop x).map List.length).sum =
        b.length + ((branches.drop (x + 1)).map List.length).sum := by
      rw [List.drop_eq_getElem_cons hxlt, List.map_cons, List.sum_cons]
    -- Inner loop checking every vertex of `b` has `reach[v] = 1`.
    let outerNextCred : ℤ :=
      (hn - (x + 1) : ℕ) * (14 * G.n + 150) +
      (110 * G.m + 200) * (((branches.drop (x + 1)).map List.length).sum : ℕ) + 30
    have houterNext_nn : (0 : ℤ) ≤ outerNextCred := by
      dsimp only [outerNextCred]; positivity
    sep_for (fun i (r : ℕ × ℕ) =>
      ⟨[cand, hn, gPtr, G.n, G.m, ownPtr, rPtr, pos, x, b.length, s, 0, i, r.1, r.2],
        i ≤ b.length ∧ ∀ k (hk : k < b.length), k < i → reach.getD (b[k]'hk) 0 = 1,
        30 * (b.length - i) + 25 + outerNextCred,
        [Assn.list cand ws, Assn.list gPtr G.encode, Assn.list ownPtr owner, Assn.list rPtr reach]⟩)
      with ⟨oldV2, oldRv2⟩
    · have hi_b : i < b.length := hhi_1
      obtain ⟨hvi_lt, hvi_eq⟩ := hget_b' i hi_b
      have hvi_fit : cand + pos + 1 + i < 2 ^ w := by wr_omega
      have hvi_eq' : ws[pos + i + 1]'(by wr_omega) = b[i]'hi_b := by convert hvi_eq using 2; wr_omega
      sep_step
      rw [hvi_eq'] at hv; subst hv
      have hbi_lt : b[i]'hi_b < G.n := hb_prop.2.2 _ (List.getElem_mem hi_b)
      have hri_fit : rPtr + b[i]'hi_b < 2 ^ w := by wr_omega
      sep_step
      subst hrv
      sep_step
      · -- `reach[b[i]] = 1`: advance `i`.
        have hstep_i : ∀ k (hk : k < b.length), k < i + 1 → reach.getD (b[k]'hk) 0 = 1 := by
          intro k hk hki
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hki) with hk' | rfl
          · have hprev : ∀ k (hk : k < b.length), k < i → reach.getD (b[k]'hk) 0 = 1 := by assumption
            exact hprev k hk hk'
          · rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hcond
        sep_run
      · -- `reach[b[i]] ≠ 1`: branch `x` is NOT connected!
        have hnot_conn : ¬ ∀ y < hn, G.IsConnectedSet {v | v ∈ branches.getD y []} := by
          intro hall
          have hcx := hall x hhi
          rw [List.getD_eq_getElem _ _ hxlt] at hcx
          have hr_bi := ((connected_iff_all_reachable hs').mp hcx) (b[i]'hi_b) (List.getElem_mem hi_b)
          have h1 := (hreach_iff' (b[i]'hi_b) (List.getElem_mem hi_b)).mpr hr_bi
          rw [List.getD_eq_getElem _ _ (by wr_omega)] at h1
          exact hcond h1
        sep_apply Assn.list_le_block (a := rPtr) hreach_len
        sep_run
        exact ⟨fun h => by wr_omega, fun hall => (hnot_conn hall).elim⟩
    · -- All `i < b.length` passed!
      have hall_i : ∀ k (hk : k < b.length), k < b.length → reach.getD (b[k]'hk) 0 = 1 := by assumption
      have hconn_x : G.IsConnectedSet {v | v ∈ b} := by
        rw [connected_iff_all_reachable hs']
        intro v hv
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
        exact (hreach_iff' _ hv).mp (hall_i k hk hk)
      have hpos_next : pos + 1 + b.length = 2 + ((branches.take (x + 1)).flatMap encList).length := by
        rw [hinv_1, List.take_succ_eq_append_getElem hxlt, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, encList, List.length_append, List.length_cons]
        dsimp only [b]; wr_omega
      have hpos_next_fit : pos + 1 + b.length < 2 ^ w := by
        have hle' := hparsed.2.1
        dsimp only [b] at hpos_le ⊢
        wr_omega
      have hall_x1 : ∀ y < x + 1, G.IsConnectedSet {v | v ∈ branches.getD y []} := by
        intro y hy
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy) with hy' | rfl
        · exact hinv_2 y hy'
        · rw [List.getD_eq_getElem _ _ hxlt]; exact hconn_x
      sep_apply Assn.list_le_block (a := rPtr) hreach_len
      sep_run
      dsimp only [outerNextCred]
      have hsub2 : ((hn - (x + 1) : ℕ) : ℤ) = (hn : ℤ) - (x + 1 : ℕ) := by wr_omega
      rw [hsub2]
      wr_linarith
    · dsimp only [outerNextCred]
      rw [hrem_split, Nat.cast_add]
      have hsub0 : (b.length - 0 : ℕ) = b.length := Nat.sub_zero _
      have hsub2 : ((hn - (x + 1) : ℕ) : ℤ) = (hn : ℤ) - x - 1 := by wr_omega
      have hgn_nn : (0 : ℤ) ≤ G.n := Nat.cast_nonneg _
      have hgm_nn : (0 : ℤ) ≤ G.m := Nat.cast_nonneg _
      have hbl_nn : (0 : ℤ) ≤ b.length := Nat.cast_nonneg _
      have hrem_nn : (0 : ℤ) ≤ (((branches.drop (x + 1)).map List.length).sum : ℕ) := Nat.cast_nonneg _
      rw [hsub0, hsub2]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring_nf
      wr_linarith only [hgn_nn, hgm_nn, hbl_nn, hrem_nn]
  · sep_run
    · have hnn : (0 : ℤ) ≤ (((branches.drop hn).map List.length).sum : ℕ) := Nat.cast_nonneg _
      have hgm_nn : (0 : ℤ) ≤ G.m := Nat.cast_nonneg _
      have hprod : (0 : ℤ) ≤ (110 * (G.m : ℤ) + 200) * (((branches.drop hn).map List.length).sum : ℕ) :=
        mul_nonneg (by wr_linarith) hnn
      wr_linarith only [hprod]
    · exact iff_of_true rfl hinv_2
  · simp only [List.drop_zero]
    have hsumZ : (((branches.map List.length).sum : ℕ) : ℤ) ≤ (G.n : ℤ) := Int.ofNat_le.mpr hsum_all
    have hsub0 : (hn - 0 : ℕ) = hn := Nat.sub_zero hn
    rw [hsub0]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, sub_zero]
    have hgn_nn : (0 : ℤ) ≤ G.n := Nat.cast_nonneg _
    have hgm_nn : (0 : ℤ) ≤ G.m := Nat.cast_nonneg _
    have hhn_nn : (0 : ℤ) ≤ hn := Nat.cast_nonneg _
    have h1 : (110 * (G.m : ℤ) + 200) * (((branches.map List.length).sum : ℕ) : ℤ) ≤
        (110 * (G.m : ℤ) + 220) * (G.n : ℤ) := by
      have ha : (110 * (G.m : ℤ) + 200) * (((branches.map List.length).sum : ℕ) : ℤ) ≤
          (110 * (G.m : ℤ) + 200) * (G.n : ℤ) := mul_le_mul_of_nonneg_left hsumZ (by wr_linarith)
      wr_linarith only [ha, hgn_nn]
    have h2 : (hn : ℤ) * (14 * (G.n : ℤ) + 150) + (hn : ℤ) * 9 ≤
        ((hn : ℤ) + 1) * (14 * (G.n : ℤ) + 180) := by
      have : (0 : ℤ) ≤ (hn : ℤ) * 21 + 14 * (G.n : ℤ) + 180 := by wr_linarith
      wr_nlinarith only [this, hhn_nn, hgn_nn]
    wr_linarith only [h1, h2]

/-! ## Procedure 4: `pairMatches` and `checkMinorEdges` -/

/-- Return `1` iff the unordered pair `{ou, ov}` equals `{hx, hy}`. -/
wram_def pairMatches (ou, ov, hx, hy) {
  if ou == hx {
    if ov == hy { return 1 } else {
      if ou == hy {
        if ov == hx { return 1 } else { return 0 }
      } else { return 0 }
    }
  } else {
    if ou == hy {
      if ov == hx { return 1 } else { return 0 }
    } else { return 0 }
  }
}

def pairMatchesSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (ou, ov, hx, hy) args =>
    ⌜args = [ou, ov, hx, hy] ∧ 1 < 2 ^ w⌝ * $ (30 : ℤ)
  post := fun (ou, ov, hx, hy) args r =>
    ⌜args = [ou, ov, hx, hy] ∧ (r = 0 ∨ r = 1) ∧
      (r = 1 ↔ (ou = hx ∧ ov = hy) ∨ (ou = hy ∧ ov = hx))⌝

theorem pairMatches_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some pairMatches) :
    Meets w p f (pairMatchesSpec w) := by
  sep_enter ⟨ou, ov, hx, hy⟩ with hw1
  sep_run

/-- Verify that `ws.drop pos = encList edges` with `edges.length = hm` and that each edge of `H`
is joined by the corresponding edge of `G` using the `owner` array. -/
wram_def checkMinorEdges (pMatch : ℕ) (cand, pos, len, hPtr, hm, gPtr, gm, owner) {
  if pos < len {
    k := mem[cand + pos]
    if k == hm {
      rem := len - pos
      if rem == hm + 1 {
        for j in 0 .. hm {
          ge := mem[cand + pos + 1 + j]
          if ge < gm {
            hx := mem[hPtr + 2 + j + j]
            hy := mem[hPtr + 2 + j + j + 1]
            gu := mem[gPtr + 2 + ge + ge]
            gv := mem[gPtr + 2 + ge + ge + 1]
            ou := mem[owner + gu]
            ov := mem[owner + gv]
            ok := pMatch(ou, ov, hx, hy)
            if ok == 0 { return 0 }
          } else {
            return 0
          }
        }
        return 1
      } else {
        return 0
      }
    } else {
      return 0
    }
  } else {
    return 0
  }
}

def MinorEdgesMatch (H G : Graph) (ws : List ℕ) (pos : ℕ) (branches : List (List ℕ)) : Prop :=
  ∃ edge : List ℕ, edge.length = H.m ∧ ws.drop pos = encList edge ∧
    ∀ j : Fin H.m, ∃ h : edge.getD j 0 < G.m,
      ∃ a ∈ branches.getD (H.edge j).1 [], ∃ b ∈ branches.getD (H.edge j).2 [],
        Joins (G.edge ⟨edge.getD j 0, h⟩) a b

def checkMinorEdgesSpec (w : ℕ) :
    Spec (Graph × Graph × List ℕ × ℕ × List (List ℕ) × List ℕ) where
  pre := fun (H, G, ws, pos, branches, owner) args =>
    ⨆ (cand : ℕ) (hPtr : ℕ) (gPtr : ℕ) (ownPtr : ℕ),
    ⌜args = [cand, pos, ws.length, hPtr, H.m, gPtr, G.m, ownPtr] ∧
      H.IsSimple ∧ G.IsSimple ∧ pos ≤ ws.length ∧
      branches.length = H.n ∧ OwnerMatches H.n G.n branches owner ∧
      2 < 2 ^ w ∧ cand + ws.length < 2 ^ w ∧ hPtr + H.encode.length < 2 ^ w ∧
      gPtr + G.encode.length < 2 ^ w ∧ ownPtr + G.n < 2 ^ w⌝ *
    Assn.list cand ws * Assn.list hPtr H.encode * Assn.list gPtr G.encode * Assn.list ownPtr owner *
    $ (150 * H.m + 80 : ℤ)
  post := fun (H, G, ws, pos, branches, owner) args r =>
    ⨆ (cand : ℕ) (hPtr : ℕ) (gPtr : ℕ) (ownPtr : ℕ),
    ⌜args = [cand, pos, ws.length, hPtr, H.m, gPtr, G.m, ownPtr] ∧ (r = 0 ∨ r = 1) ∧
      (r = 1 ↔ MinorEdgesMatch H G ws pos branches)⌝ *
    Assn.list cand ws * Assn.list hPtr H.encode * Assn.list gPtr G.encode * Assn.list ownPtr owner

theorem checkMinorEdges_meets {w : ℕ} {p : Program} {f pMatch : ℕ}
    (hp : p.procs[f]? = some (checkMinorEdges pMatch))
    (hmatch_fn : Meets w p pMatch (pairMatchesSpec w)) :
    Meets w p f (checkMinorEdgesSpec w) := by
  sep_enter ⟨H, G, ws, pos, branches, owner⟩ with hH hG hpos_le hblen hown hw1 hcand hhPtr hgPtr hownPtr
  have hHenc : H.encode.length = 2 + H.m + H.m := by rw [graph_encode_length]; wr_omega
  have hGenc : G.encode.length = 2 + G.m + G.m := by rw [graph_encode_length]; wr_omega
  sep_step
  · -- `pos < ws.length`
    have hpos_lt : pos < ws.length := hcond
    sep_step
    sep_step
    · -- `ws[pos] = H.m`
      sep_step
      sep_step
      · -- `ws.length - pos = H.m + 1`
        let edges := ws.drop (pos + 1)
        have hed_len : edges.length = H.m := by simp [edges]; wr_omega
        have hdrop_eq : ws.drop pos = encList edges := by
          rw [List.drop_eq_getElem_cons hpos_lt, encList, hed_len, hcond_1]
        sep_for (fun j (r : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
          ⟨[cand, pos, ws.length, hPtr, H.m, gPtr, G.m, ownPtr,
              ws[pos]'hpos_lt, ws.length - pos, j, r.1, r.2.1, r.2.2.1, r.2.2.2.1,
              r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2],
            j ≤ H.m ∧ ∀ i (hi : i < j), ∀ (hiH : i < H.m),
              ∃ h : edges.getD i 0 < G.m,
                ∃ a ∈ branches.getD (H.edge ⟨i, hiH⟩).1 [],
                ∃ b ∈ branches.getD (H.edge ⟨i, hiH⟩).2 [],
                  Joins (G.edge ⟨edges.getD i 0, h⟩) a b,
            130 * (H.m - j) + 20,
            [Assn.list cand ws, Assn.list hPtr H.encode, Assn.list gPtr G.encode, Assn.list ownPtr owner]⟩)
          with ⟨oldGe, oldHx, oldHy, oldGu, oldGv, oldOu, oldOv, oldOk⟩
        · have hjlt : j < H.m := hhi
          have hge_idx : pos + j + 1 < ws.length := by wr_omega
          have hge_fit : cand + pos + 1 + j < 2 ^ w := by wr_omega
          sep_step
          subst hge
          sep_step
          · -- `ge < G.m`
            let ge := ws[pos + j + 1]'hge_idx
            have hge_lt : ge < G.m := hcond_3
            have hge_eq : edges.getD j 0 = ge := by
              rw [List.getD_eq_getElem _ _ (by wr_omega)]
              simp only [edges, ge, List.getElem_drop]
              congr 1; wr_omega
            have hx_eq : H.encode[j + j + 2]'(by wr_omega) = (H.edge ⟨j, hjlt⟩).1 := by
              have h1 : H.encode = H.n :: H.m :: edgeCells H.edges := rfl
              have h2 := edgeCells_getElem_even H.edges hjlt
              simp only [h1, List.getElem_cons_succ, show j + j = 2 * j by wr_omega]
              simpa [Graph.edge] using h2
            have hy_eq : H.encode[j + j + 3]'(by wr_omega) = (H.edge ⟨j, hjlt⟩).2 := by
              have h1 : H.encode = H.n :: H.m :: edgeCells H.edges := rfl
              have h2 := edgeCells_getElem_odd H.edges hjlt
              simp only [h1, List.getElem_cons_succ, show j + j + 1 = 2 * j + 1 by wr_omega]
              simpa [Graph.edge] using h2
            have hu_eq : G.encode[ge + ge + 2]'(by wr_omega) = (G.edge ⟨ge, hge_lt⟩).1 := by
              have h1 : G.encode = G.n :: G.m :: edgeCells G.edges := rfl
              have h2 := edgeCells_getElem_even G.edges hge_lt
              simp only [h1, List.getElem_cons_succ, show ge + ge = 2 * ge by wr_omega]
              simpa [Graph.edge] using h2
            have hv_eq : G.encode[ge + ge + 3]'(by wr_omega) = (G.edge ⟨ge, hge_lt⟩).2 := by
              have h1 : G.encode = G.n :: G.m :: edgeCells G.edges := rfl
              have h2 := edgeCells_getElem_odd G.edges hge_lt
              simp only [h1, List.getElem_cons_succ, show ge + ge + 1 = 2 * ge + 1 by wr_omega]
              simpa [Graph.edge] using h2
            have hHe := hH.1 _ (List.getElem_mem hjlt)
            have hGe := hG.1 _ (List.getElem_mem hge_lt)
            have hown_len : owner.length = G.n := hown.1
            let hxV := (H.edge ⟨j, hjlt⟩).1
            let hyV := (H.edge ⟨j, hjlt⟩).2
            let guV := (G.edge ⟨ge, hge_lt⟩).1
            let gvV := (G.edge ⟨ge, hge_lt⟩).2
            have hgu_lt : guV < G.n := hGe.1
            have hgv_lt : gvV < G.n := hGe.2
            have hhx_fit : hPtr + 2 + j + j < 2 ^ w := by wr_omega
            have hhy_fit : hPtr + 2 + j + j + 1 < 2 ^ w := by wr_omega
            have hgu_fit : gPtr + 2 + ge + ge < 2 ^ w := by wr_omega
            have hgv_fit : gPtr + 2 + ge + ge + 1 < 2 ^ w := by wr_omega
            have hou_fit : ownPtr + guV < 2 ^ w := by wr_omega
            have hov_fit : ownPtr + gvV < 2 ^ w := by wr_omega
            have hgu_own : guV < owner.length := by wr_omega
            have hgv_own : gvV < owner.length := by wr_omega
            sep_step; rw [hx_eq] at hhx; subst hhx
            sep_step; rw [hy_eq] at hhy; subst hhy
            sep_step; rw [hu_eq] at hgu; subst hgu
            sep_step; rw [hv_eq] at hgv; subst hgv
            sep_step; subst hou
            sep_step; subst hov
            have hjoin_iff :
                ((owner[guV]'(by wr_omega) = hxV ∧ owner[gvV]'(by wr_omega) = hyV) ∨
                 (owner[guV]'(by wr_omega) = hyV ∧ owner[gvV]'(by wr_omega) = hxV)) ↔
                ∃ a ∈ branches.getD hxV [], ∃ b ∈ branches.getD hyV [],
                  Joins (G.edge ⟨ge, hge_lt⟩) a b := by
              have hgu_m : ∀ k < H.n, owner[guV]'(by wr_omega) = k ↔ guV ∈ branches.getD k [] := by
                intro k hk
                have := (hown.2.2.2 guV hGe.1).1 k (hblen ▸ hk)
                rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
              have hgv_m : ∀ k < H.n, owner[gvV]'(by wr_omega) = k ↔ gvV ∈ branches.getD k [] := by
                intro k hk
                have := (hown.2.2.2 gvV hGe.2).1 k (hblen ▸ hk)
                rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
              constructor
              · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact ⟨guV, (hgu_m hxV hHe.1).mp h1, gvV, (hgv_m hyV hHe.2).mp h2, Or.inl ⟨rfl, rfl⟩⟩
                · exact ⟨gvV, (hgv_m hxV hHe.1).mp h2, guV, (hgu_m hyV hHe.2).mp h1, Or.inr ⟨rfl, rfl⟩⟩
              · rintro ⟨a, ha, b, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                · exact Or.inl ⟨(hgu_m hxV hHe.1).mpr ha, (hgv_m hyV hHe.2).mpr hb⟩
                · exact Or.inr ⟨(hgu_m hyV hHe.2).mpr hb, (hgv_m hxV hHe.1).mpr ha⟩
            sep_step from (owner[guV]'(by wr_omega), owner[gvV]'(by wr_omega), hxV, hyV)
            have hpm_r : ok = 0 ∨ ok = 1 := by assumption
            have hpm_iff : ok = 1 ↔
                (owner[guV]'(by wr_omega) = hxV ∧ owner[gvV]'(by wr_omega) = hyV) ∨
                (owner[guV]'(by wr_omega) = hyV ∧ owner[gvV]'(by wr_omega) = hxV) := by assumption
            sep_step
            · -- `ok = 0`: edge `j` does not join the branches of `H.edge j`.
              have hno : ¬ MinorEdgesMatch H G ws pos branches := by
                rintro ⟨edge', _, hdeq, hmatch⟩
                rw [hdrop_eq, encList, encList] at hdeq
                injection hdeq with _ heq
                subst heq
                obtain ⟨hge', a, ha, b, hb, hjn⟩ := hmatch ⟨j, hjlt⟩
                have hjn' : ∃ a ∈ branches.getD hxV [], ∃ b ∈ branches.getD hyV [],
                    Joins (G.edge ⟨ge, hge_lt⟩) a b := by
                  refine ⟨a, ha, b, hb, ?_⟩
                  simpa only [hge_eq] using hjn
                have hok1 := hpm_iff.mpr (hjoin_iff.mpr hjn')
                wr_omega
              sep_run
            · -- `ok ≠ 0`, so `ok = 1`.
              have hok1 : ok = 1 := by rcases hpm_r with h | h <;> wr_omega
              have hjn_j : ∃ a ∈ branches.getD hxV [], ∃ b ∈ branches.getD hyV [],
                  Joins (G.edge ⟨ge, hge_lt⟩) a b := hjoin_iff.mp (hpm_iff.mp hok1)
              have hstep_j : ∀ i (hi : i < j + 1), ∀ (hiH : i < H.m),
                  ∃ h : edges.getD i 0 < G.m,
                    ∃ a ∈ branches.getD (H.edge ⟨i, hiH⟩).1 [],
                    ∃ b ∈ branches.getD (H.edge ⟨i, hiH⟩).2 [],
                      Joins (G.edge ⟨edges.getD i 0, h⟩) a b := by
                intro i hi hiH
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
                · exact hinv_1 i hilt hiH
                · refine ⟨by rw [hge_eq]; exact hge_lt, ?_⟩
                  simpa only [hge_eq] using hjn_j
              sep_run
          · -- `G.m ≤ ge`: fail!
            have hno : ¬ MinorEdgesMatch H G ws pos branches := by
              rintro ⟨edge', _, hdeq, hmatch⟩
              rw [hdrop_eq, encList, encList] at hdeq
              injection hdeq with _ heq
              subst heq
              obtain ⟨hge_ok, _⟩ := hmatch ⟨j, hjlt⟩
              rw [List.getD_eq_getElem _ _ (by wr_omega)] at hge_ok
              simp only [edges, List.getElem_drop] at hge_ok
              have hge_eq' : ws[pos + 1 + j]'(by wr_omega) = ws[pos + j + 1]'hge_idx := by
                congr 1; wr_omega
              wr_omega
            sep_run
        · have hmatch_all : MinorEdgesMatch H G ws pos branches :=
            ⟨edges, hed_len, hdrop_eq, fun j => hinv_1 j.1 j.2 j.2⟩
          sep_run
      · have hno : ¬ MinorEdgesMatch H G ws pos branches := by
          rintro ⟨edge', helen', hdeq, _⟩
          have hl := congrArg List.length hdeq
          simp [encList, helen'] at hl
          wr_omega
        sep_run
    · have hno : ¬ MinorEdgesMatch H G ws pos branches := by
        rintro ⟨edge', helen', hdeq, _⟩
        have h0 := congrArg (fun l => l.getD 0 0) hdeq
        rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_drop, encList, helen'] at h0
        simp only [Nat.add_zero, List.getD_cons_zero] at h0
        exact hcond_1 h0
      sep_run
  · have hno : ¬ MinorEdgesMatch H G ws pos branches := by
      rintro ⟨edge', _, hdeq, _⟩
      have hl := congrArg List.length hdeq
      simp [encList] at hl; wr_omega
    sep_run

/-! ## Procedure 5: `checkTaggedMinor` -/

/-- Check whether `ws` at `cand[0..len-1]` satisfies `IsDedupTaggedMinor H G ws` using
`2 * G.n` words of scratch memory at `scratch`. -/
wram_def checkTaggedMinor (fill parseBr checkConn checkEd : ℕ) (cand, len, hPtr, gPtr, scratch) {
  hn := mem[hPtr]
  hm := mem[hPtr + 1]
  gn := mem[gPtr]
  gm := mem[gPtr + 1]
  ownPtr := scratch
  rPtr := scratch + gn
  tmp := fill(ownPtr, gn, hn)
  pos := parseBr(cand, len, hn, gn, ownPtr)
  if pos == 0 {
    return 0
  }
  okC := checkConn(cand, hn, gPtr, gn, gm, ownPtr, rPtr)
  if okC == 0 {
    return 0
  }
  okE := checkEd(cand, pos, len, hPtr, hm, gPtr, gm, ownPtr)
  return okE
}

/-- Step cost of `checkTaggedMinor`. -/
def checkTaggedMinorCost (hn hm gn gm len : ℕ) : ℕ :=
  (14 * gn + 20) + parseMinorBranchesCost hn len + checkMinorConnectivityCost hn gn gm +
    (150 * hm + 80) + 120

def checkTaggedMinorSpec (w : ℕ) : Spec (Graph × Graph × List ℕ) where
  pre := fun (H, G, ws) args =>
    ⨆ (cand : ℕ) (hPtr : ℕ) (gPtr : ℕ) (scratch : ℕ),
    ⌜args = [cand, ws.length, hPtr, gPtr, scratch] ∧
      H.IsSimple ∧ G.IsSimple ∧
      2 < 2 ^ w ∧ H.n < 2 ^ w ∧ cand + ws.length < 2 ^ w ∧
      hPtr + H.encode.length < 2 ^ w ∧ gPtr + G.encode.length < 2 ^ w ∧
      scratch + 2 * G.n < 2 ^ w⌝ *
    Assn.list cand ws * Assn.list hPtr H.encode * Assn.list gPtr G.encode *
    Assn.block scratch (2 * G.n) *
    $ (checkTaggedMinorCost H.n H.m G.n G.m ws.length : ℤ)
  post := fun (H, G, ws) args r =>
    ⨆ (cand : ℕ) (hPtr : ℕ) (gPtr : ℕ) (scratch : ℕ),
    ⌜args = [cand, ws.length, hPtr, gPtr, scratch] ∧ (r = 0 ∨ r = 1) ∧
      (r = 1 ↔ IsDedupTaggedMinor H G ws)⌝ *
    Assn.list cand ws * Assn.list hPtr H.encode * Assn.list gPtr G.encode *
    Assn.block scratch (2 * G.n)

private theorem minorBranchesParsed_unique {ws : List ℕ} {pos₁ pos₂ hn gn : ℕ}
    {b₁ b₂ : List (List ℕ)} {o₁ o₂ : List ℕ}
    (h₁ : MinorBranchesParsed ws pos₁ hn gn b₁ o₁)
    (h₂ : MinorBranchesParsed ws pos₂ hn gn b₂ o₂) :
    pos₁ = pos₂ ∧ b₁ = b₂ := by
  have heq : 0 :: encLists b₁ ++ ws.drop pos₁ = 0 :: encLists b₂ ++ ws.drop pos₂ := by
    have t1 := List.take_append_drop pos₁ ws
    have t2 := List.take_append_drop pos₂ ws
    rw [h₁.2.2.2.1] at t1
    rw [h₂.2.2.2.1] at t2
    exact t1.trans t2.symm
  simp only [List.cons_append] at heq
  injection heq with _ heq'
  have ⟨hb, _⟩ := encLists_prefix_unique heq'
  subst hb
  have hl1 := congrArg List.length h₁.2.2.2.1
  have hl2 := congrArg List.length h₂.2.2.2.1
  simp only [List.length_take, Nat.min_eq_left h₁.2.1, Nat.min_eq_left h₂.2.1] at hl1 hl2
  exact ⟨hl1.trans hl2.symm, rfl⟩

private theorem isDedupTaggedMinor_of_checks {H G : Graph} {ws : List ℕ} {pos : ℕ}
    {branches : List (List ℕ)} {owner : List ℕ}
    (hparse : MinorBranchesParsed ws pos H.n G.n branches owner)
    (hconn : ∀ x < H.n, G.IsConnectedSet {v | v ∈ branches.getD x []})
    (hedges : MinorEdgesMatch H G ws pos branches) :
    IsDedupTaggedMinor H G ws := by
  obtain ⟨edge, helen, hdrop, hmatch⟩ := hedges
  obtain ⟨_, _, hblen, htake, hown⟩ := hparse
  let M : MinorModel := ⟨branches, edge⟩
  refine ⟨M, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨hblen, helen, ?_, hconn, ?_, hmatch⟩
    · intro x hx v hv
      have hx' : x < branches.length := hblen ▸ hx
      rw [MinorModel.branchSet, Set.mem_ofPred_eq, List.getD_eq_getElem _ _ hx'] at hv
      exact (hown.2.1 _ (List.getElem_mem hx')).2.2 v hv
    · intro x hx y hy hne
      rw [Set.disjoint_left]
      intro v hvx hvy
      exact hown.2.2.1 x (hblen ▸ hx) y (hblen ▸ hy) hne v hvx hvy
  · intro b hb
    exact (hown.2.1 b hb).1
  · have hws := (List.take_append_drop pos ws).symm
    rw [htake, hdrop] at hws
    simpa [M, MinorModel.encode] using hws

theorem checkTaggedMinor_meets {w : ℕ} {p : Program} {f fill parseBr checkConn checkEd : ℕ}
    (hp : p.procs[f]? = some (checkTaggedMinor fill parseBr checkConn checkEd))
    (hfill : p.procs[fill]? = some WordRAM.Std.fill)
    (hparse : Meets w p parseBr (parseMinorBranchesSpec w))
    (hconn : Meets w p checkConn (checkMinorConnectivitySpec w))
    (hed : Meets w p checkEd (checkMinorEdgesSpec w)) :
    Meets w p f (checkTaggedMinorSpec w) := by
  have hfillSpec := WordRAM.Std.fill_meets (w := w) hfill
  sep_enter ⟨H, G, ws⟩ with hH hG hw2 hHn hcand hhPtr hgPtr hscr
  unfold checkTaggedMinorCost
  have hHenc : 2 ≤ H.encode.length := by rw [graph_encode_length]; wr_omega
  have hGenc : 2 ≤ G.encode.length := by rw [graph_encode_length]; wr_omega
  have hH0 : H.encode[0]'(by wr_omega) = H.n := rfl
  have hH1 : H.encode[1]'(by wr_omega) = H.m := rfl
  have hG0 : G.encode[0]'(by wr_omega) = G.n := rfl
  have hG1 : G.encode[1]'(by wr_omega) = G.m := rfl
  sep_step
  rw [hH0] at hhn; subst hhn
  sep_step
  rw [hH1] at hhm; subst hhm
  sep_step
  rw [hG0] at hgn; subst hgn
  sep_step
  rw [hG1] at hgm; subst hgm
  sep_step
  sep_step
  have hblk_split : Assn.block scratch (2 * G.n) =
      Assn.block scratch G.n * Assn.block (scratch + G.n) G.n := by
    rw [show 2 * G.n = G.n + G.n by wr_omega, Assn.block_add]
  sep_apply hblk_split
  sep_apply (show Assn.block scratch G.n = ⨆ ys : List ℕ, ⌜ys.length = G.n⌝ * Assn.list scratch ys from rfl)
  sep_step from (ys, H.n)
  rw [h]
  sep_step from (ws, H.n, G.n)
  sep_step
  · -- `pos = 0`: no valid branch prefix.
    simp only [hcond, ↓reduceIte] at *
    have hno : ¬ IsDedupTaggedMinor H G ws := by
      rintro ⟨M, hM, rfl⟩
      obtain ⟨pos', owner', hmp, _⟩ := exists_minorBranchesParsed_of_dedup hM
      exact h_1 trivial ⟨pos', M.branch, owner', hmp⟩
    sep_apply hblk_split.symm
    sep_run
  · -- `pos ≠ 0`
    simp only [hcond, ↓reduceIte] at *
    sep_step -- `skip` after `if pos == 0`
    have hmp : MinorBranchesParsed ws pos H.n G.n branches owner := by assumption
    have hown_len : owner.length = G.n := hmp.2.2.2.2.1
    sep_step from (G, ws, pos, H.n, branches, owner)
    have hokC_r : okC = 0 ∨ okC = 1 := by assumption
    have hokC_iff : okC = 1 ↔ ∀ x < H.n, G.IsConnectedSet {v | v ∈ branches.getD x []} := by assumption
    sep_step
    · -- `okC = 0`: connectivity failed.
      have hno : ¬ IsDedupTaggedMinor H G ws := by
        rintro ⟨M, hM, rfl⟩
        obtain ⟨pos', owner', hmp', _⟩ := exists_minorBranchesParsed_of_dedup hM
        have ⟨_, hbeq⟩ := minorBranchesParsed_unique hmp hmp'
        have hokC1 : okC = 1 := hokC_iff.mpr fun x hx => by
          rw [hbeq]
          exact hM.1.2.2.2.1 x hx
        wr_omega
      sep_apply Assn.list_le_block (a := scratch) hown_len
      sep_apply hblk_split.symm
      sep_run
    · -- `okC = 1`: all branches are connected.
      have hokC1 : okC = 1 := by rcases hokC_r with h | h <;> wr_omega
      have hconn_ok : ∀ x < H.n, G.IsConnectedSet {v | v ∈ branches.getD x []} := hokC_iff.mp hokC1
      sep_step -- `skip` after `if okC == 0`
      have hpos_le : pos ≤ ws.length := hmp.2.1
      have hblen : branches.length = H.n := hmp.2.2.1
      have hownM : OwnerMatches H.n G.n branches owner := hmp.2.2.2.2
      sep_step from (H, G, ws, pos, branches, owner)
      have hokE_r : okE = 0 ∨ okE = 1 := by assumption
      have hokE_iff : okE = 1 ↔ MinorEdgesMatch H G ws pos branches := by assumption
      have hfinal_iff : okE = 1 ↔ IsDedupTaggedMinor H G ws := ⟨fun h1 =>
        isDedupTaggedMinor_of_checks hmp hconn_ok (hokE_iff.mp h1),
        fun ⟨M, hM, hws⟩ => by
          obtain ⟨pos', owner', hmp', hdrop'⟩ := exists_minorBranchesParsed_of_dedup hM
          rw [← hws] at hmp' hdrop'
          have ⟨hpeq, hbeq⟩ := minorBranchesParsed_unique hmp hmp'
          exact hokE_iff.mpr ⟨M.edge, hM.1.2.1, hpeq ▸ hdrop', by
            rw [hbeq]
            exact hM.1.2.2.2.2.2⟩⟩
      sep_apply Assn.list_le_block (a := scratch) hown_len
      sep_apply hblk_split.symm
      sep_run

/-! ## Bundled module for `checkTaggedMinor` -/

/-- Module containing `checkTaggedMinor` and its helper procedures. Assumes `arrayMod` (`"fill"`)
is linked alongside it. -/
def smallMinorCheckMod : Module String where
  procs := [
    ("sm:scanBranch", fun _ => scanBranchVerts),
    ("sm:parseBranches", fun idx => parseMinorBranches (idx "sm:scanBranch")),
    ("sm:relaxBranch", fun _ => relaxBranchOnce),
    ("sm:checkReach", fun idx => checkBranchReach (idx "sm:relaxBranch")),
    ("sm:checkConn", fun idx => checkMinorConnectivity (idx "fill") (idx "sm:checkReach")),
    ("sm:pairMatch", fun _ => pairMatches),
    ("sm:checkEdges", fun idx => checkMinorEdges (idx "sm:pairMatch")),
    ("sm:checkMinor", fun idx => checkTaggedMinor
      (idx "fill") (idx "sm:parseBranches") (idx "sm:checkConn") (idx "sm:checkEdges"))
  ]

theorem smallMinorCheckMod_noRand : smallMinorCheckMod.NoRand := by
  intro ⟨n, b⟩ hb idx
  simp only [smallMinorCheckMod, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with h | h | h | h | h | h | h | h <;>
    injection h with _ hb' <;> subst hb' <;>
    simp [Stmt.NoRand, forRange, forUp, scanBranchVerts, parseMinorBranches, relaxBranchOnce,
      checkBranchReach, checkMinorConnectivity, pairMatches, checkMinorEdges, checkTaggedMinor]

theorem smallMinorCheckMod_placed_meets {w : ℕ} {P : Program} {idx : String → ℕ}
    (hpl : smallMinorCheckMod.Placed P idx)
    (harr : arrayMod.Placed P idx) :
    Meets w P (idx "sm:checkMinor") (checkTaggedMinorSpec w) := by
  have hfill : P.procs[idx "fill"]? = some WordRAM.Std.fill :=
    arrayMod_get harr (by first | mem_step | simp [arrayMod])
  have hscan : Meets w P (idx "sm:scanBranch") (scanBranchVertsSpec w) :=
    scanBranchVerts_meets (hpl "sm:scanBranch" (fun _ => scanBranchVerts)
      (by first | mem_step | simp [smallMinorCheckMod]))
  have hparse : Meets w P (idx "sm:parseBranches") (parseMinorBranchesSpec w) :=
    parseMinorBranches_meets (hpl "sm:parseBranches" (fun i => parseMinorBranches (i "sm:scanBranch"))
      (by first | mem_step | simp [smallMinorCheckMod])) hscan
  have hrelax : Meets w P (idx "sm:relaxBranch") (relaxBranchOnceSpec w) :=
    relaxBranchOnce_meets (hpl "sm:relaxBranch" (fun _ => relaxBranchOnce)
      (by first | mem_step | simp [smallMinorCheckMod]))
  have hreach : Meets w P (idx "sm:checkReach") (checkBranchReachSpec w) :=
    checkBranchReach_meets (hpl "sm:checkReach" (fun i => checkBranchReach (i "sm:relaxBranch"))
      (by first | mem_step | simp [smallMinorCheckMod])) hrelax
  have hconn : Meets w P (idx "sm:checkConn") (checkMinorConnectivitySpec w) :=
    checkMinorConnectivity_meets (hpl "sm:checkConn"
      (fun i => checkMinorConnectivity (i "fill") (i "sm:checkReach"))
      (by first | mem_step | simp [smallMinorCheckMod])) hfill hreach
  have hpm : Meets w P (idx "sm:pairMatch") (pairMatchesSpec w) :=
    pairMatches_meets (hpl "sm:pairMatch" (fun _ => pairMatches)
      (by first | mem_step | simp [smallMinorCheckMod]))
  have hed : Meets w P (idx "sm:checkEdges") (checkMinorEdgesSpec w) :=
    checkMinorEdges_meets (hpl "sm:checkEdges" (fun i => checkMinorEdges (i "sm:pairMatch"))
      (by first | mem_step | simp [smallMinorCheckMod])) hpm
  exact checkTaggedMinor_meets (hpl "sm:checkMinor"
    (fun i => checkTaggedMinor (i "fill") (i "sm:parseBranches") (i "sm:checkConn") (i "sm:checkEdges"))
    (by first | mem_step | simp [smallMinorCheckMod])) hfill hparse hconn hed

end MinorDecomp

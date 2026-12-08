module

public import MinorDecomp.Folio.RowIsoAlgo
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM branch connectivity checker (`branchConnProg`)

Contains the pure `Bool → ℕ` bridge lemmas (`boolsToWords`, `reachStep_prefix_eq`,
`assignIsRowModel_iff_lbl_mat`) and the verified `O(hN³)` procedure `branchConnProg`
deciding `branchConnectedBool H cls u`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure `Bool → ℕ` bridge for `branchConnectedBool` and `assignIsRowModel` -/

/-- Convert a `List Bool` into a `0`/`1` `List ℕ`. -/
def boolsToWords (bs : List Bool) : List ℕ :=
  bs.map fun b => if b then 1 else 0

theorem boolsToWords_length (bs : List Bool) : (boolsToWords bs).length = bs.length := by
  simp [boolsToWords]

theorem boolsToWords_getElem (bs : List Bool) {i : ℕ} (hi : i < bs.length) :
    (boolsToWords bs)[i]'(by rw [boolsToWords_length]; exact hi) = if bs[i]'hi then 1 else 0 := by
  simp [boolsToWords]

theorem boolsToWords_init_eq (n v0 : ℕ) (hv0 : v0 < n) :
    boolsToWords ((List.range n).map fun v => v == v0) = (List.replicate n 0).set v0 1 := by
  apply List.ext_getElem (by simp [boolsToWords])
  intro i hi _
  have hilt : i < n := by simpa [boolsToWords] using hi
  by_cases hiv : i = v0
  · subst hiv
    rw [List.getElem_set_self (by simp [hv0])]
    simp [boolsToWords]
  · rw [List.getElem_set_ne (by wr_omega), List.getElem_replicate]
    simp [boolsToWords, hiv]

theorem reachStep_prefix_eq (H : Graph) (cls : List ℕ) (u : ℕ) (vis : List Bool)
    (hvis : vis.length = H.n) (hcls : cls.length = H.n)
    {y : ℕ} (hy : y < H.n) :
    (reachStep H cls u vis)[y]'(by simp [reachStep, hy]) = true ↔
      vis[y]'(by wr_omega) = true ∨
      (cls[y]'(by wr_omega) = u ∧ ∃ x, ∃ hx : x < H.n, vis[x]'(by wr_omega) = true ∧
        (flatAdjMat H)[x * H.n + y]'(by rw [flatAdjMat_length]; wr_nlinarith) = 1) := by
  simp only [reachStep, List.getElem_map, List.getElem_range, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, List.any_eq_true, List.mem_range]
  rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
  constructor
  · rintro (hv | ⟨hcu, x, hx, hvx, hadj⟩)
    · exact Or.inl hv
    · refine Or.inr ⟨hcu, x, hx, ?_, ?_⟩
      · rwa [List.getD_eq_getElem _ _ (by wr_omega)] at hvx
      · rw [flatAdjMat_getElem H hx hy, hadj]; simp
  · rintro (hv | ⟨hcu, x, hx, hvx, hmat⟩)
    · exact Or.inl hv
    · refine Or.inr ⟨hcu, x, hx, ?_, ?_⟩
      · rwa [List.getD_eq_getElem _ _ (by wr_omega)]
      · rw [flatAdjMat_getElem H hx hy] at hmat
        cases ha : folioAdjBool H x y <;> simp_all

private lemma labelOfName_getElem_eq_none_iff {a : ℕ} {R : ConcreteRow} (hR : R.IsValid a)
    {i : ℕ} (hi : i < a) :
    (labelOfName a R)[i]'(by simp [labelOfName, hi]) = R.graph.n ↔
      ∀ u < R.graph.n, i ∉ R.labels.getD u [] := by
  constructor
  · intro heq u hu hmem
    have hlt := (labelOfName_getElem_eq_iff hR hi hu).mpr hmem
    wr_omega
  · intro hnone
    have hle := labelOfName_getElem_le (a := a) (R := R) hi
    by_contra hne
    have hlt : (labelOfName a R)[i]'(by simp [labelOfName, hi]) < R.graph.n := by wr_omega
    exact hnone _ hlt ((labelOfName_getElem_eq_iff hR hi hlt).mp rfl)

theorem assignIsRowModel_iff_lbl_mat {H : Graph} {a : ℕ} {R : ConcreteRow} (hR : R.IsValid a)
    (haH : a ≤ H.n) {cls : List ℕ} (hcls : cls.length = H.n) :
    assignIsRowModel H a R cls = true ↔
      (∀ i (hi : i < a),
        let ci := cls[i]'(by wr_omega)
        let li := (labelOfName a R)[i]'(by simp [labelOfName, hi])
        (ci < R.graph.n ∧ li = ci) ∨ (R.graph.n ≤ ci ∧ li = R.graph.n)) ∧
      (∀ u < R.graph.n, branchConnectedBool H cls u = true) ∧
      (∀ j (hj : j < R.graph.m),
        let e := R.graph.edges[j]'hj
        ∃ x, ∃ hx : x < H.n, cls[x]'(by wr_omega) = e.1 ∧
          ∃ y, ∃ hy : y < H.n, cls[y]'(by wr_omega) = e.2 ∧
            (flatAdjMat H)[x * H.n + y]'(by rw [flatAdjMat_length]; wr_nlinarith) = 1) := by
  unfold assignIsRowModel
  simp only [hcls, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hlbl, hconn⟩, hedges⟩
    refine ⟨fun i hi => ?_, hconn, fun j hj => ?_⟩
    · have hi' := hlbl i hi
      rw [List.getD_eq_getElem _ _ (by wr_omega)] at hi'
      by_cases hlt : cls[i]'(by wr_omega) < R.graph.n
      · simp only [hlt, ↓reduceIte] at hi'
        left
        exact ⟨hlt, (labelOfName_getElem_eq_iff hR hi hlt).mpr (List.contains_iff_mem.mp hi')⟩
      · simp only [hlt, ↓reduceIte, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hi'
        right
        refine ⟨by wr_omega, ?_⟩
        exact (labelOfName_getElem_eq_none_iff hR hi).mpr fun u hu hmem => by
          have h1 := hi' u hu
          have h2 : (R.labels.getD u []).contains i = true := List.contains_iff_mem.mpr hmem
          rw [h2] at h1; exact Bool.noConfusion h1
    · obtain ⟨x, hx, hcx, y, hy, hcy, hadj⟩ := hedges (R.graph.edges[j]'hj) (List.getElem_mem hj)
      rw [List.getD_eq_getElem _ _ (by wr_omega)] at hcx hcy
      refine ⟨x, hx, hcx, y, hy, hcy, ?_⟩
      rw [flatAdjMat_getElem H hx hy, hadj]; simp
  · rintro ⟨hlbl, hconn, hedges⟩
    refine ⟨⟨fun i hi => ?_, hconn⟩, fun e he => ?_⟩
    · rw [List.getD_eq_getElem _ _ (by wr_omega)]
      rcases hlbl i hi with ⟨hlt, hle⟩ | ⟨hge, hnone⟩
      · simp only [hlt, ↓reduceIte]
        exact List.contains_iff_mem.mpr ((labelOfName_getElem_eq_iff hR hi hlt).mp hle)
      · simp only [show ¬ cls[i]'(by wr_omega) < R.graph.n by wr_omega, ↓reduceIte,
          List.all_eq_true, List.mem_range, Bool.not_eq_true']
        intro u hu
        have hnot := (labelOfName_getElem_eq_none_iff hR hi).mp hnone u hu
        cases hc : (R.labels.getD u []).contains i
        · rfl
        · exact absurd (List.contains_iff_mem.mp hc) hnot
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      obtain ⟨x, hx, hcx, y, hy, hcy, hmat⟩ := hedges j hj
      refine ⟨x, hx, by rwa [List.getD_eq_getElem _ _ (by wr_omega)],
        y, hy, by rwa [List.getD_eq_getElem _ _ (by wr_omega)], ?_⟩
      rw [flatAdjMat_getElem H hx hy] at hmat
      cases ha : folioAdjBool H x y <;> simp_all

/-! ## Section 2: `reachStepProg` and `branchConnProg` — deciding `branchConnectedBool H cls u` -/

/-- One BFS-relaxation pass computing `vis1 := reachStep H cls u vis0` in `O(hN²)` steps. -/
wram_def reachStepProg (hN, hMat, cls, u, vis0, vis1) {
  y := 0
  while y < hN {
    vy := mem[vis0 + y]
    if vy == 1 {
      mem[vis1 + y] := 1
    } else {
      cy := mem[cls + y]
      if cy == u {
        found := 0
        w := 0
        while w < hN {
          vw := mem[vis0 + w]
          if vw == 1 {
            adj := mem[hMat + w * hN + y]
            if adj == 1 {
              found := 1
            } else {
              skip
            }
          } else {
            skip
          }
          w := w + 1
        }
        mem[vis1 + y] := found
      } else {
        mem[vis1 + y] := 0
      }
    }
    y := y + 1
  }
  return 0
}

def reachStepSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ × List Bool) where
  pre := fun (H, cls, u, curB) args => ⨆ (hMat : ℕ) (clsPtr : ℕ) (vis0 : ℕ) (vis1 : ℕ),
    ⌜args = [H.n, hMat, clsPtr, u, vis0, vis1] ∧
      cls.length = H.n ∧ curB.length = H.n ∧
      hMat + H.n * H.n < 2 ^ w ∧
      clsPtr + H.n < 2 ^ w ∧
      vis0 + H.n < 2 ^ w ∧ vis1 + H.n < 2 ^ w ∧
      H.n + 2 < 2 ^ w ∧ u + 2 < 2 ^ w⌝ *
    Assn.list hMat (flatAdjMat H) *
    Assn.list clsPtr cls *
    Assn.list vis0 (boolsToWords curB) *
    Assn.block vis1 H.n
  post := fun (H, cls, u, curB) args _ => ⨆ (hMat : ℕ) (clsPtr : ℕ) (vis0 : ℕ) (vis1 : ℕ),
    ⌜args = [H.n, hMat, clsPtr, u, vis0, vis1]⌝ *
    Assn.list hMat (flatAdjMat H) *
    Assn.list clsPtr cls *
    Assn.list vis0 (boolsToWords curB) *
    Assn.list vis1 (boolsToWords (reachStep H cls u curB))

def reachStepCost (hN : ℕ) : ℕ :=
  56 * hN * hN + 60 * hN + 40

private lemma gridIdx_lt {n i j : ℕ} (hi : i < n) (hj : j < n) : i * n + j < n * n := by
  calc i * n + j < i * n + n := Nat.add_lt_add_left hj _
    _ = (i + 1) * n := by ring
    _ ≤ n * n := Nat.mul_le_mul_right n hi

private theorem se_of_seq_ex {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s t : Stmt} {α : Type} {l' : α → List ℕ} {P : α → Prop}
    {c' : α → ℤ} {Hs' : α → List Assn} {Q : Outcome → Regs → Assn}
    (h₁ : SE w p names l (c - 1) Hs s
      (fun o ρ => ⨆ x : α, ⌜o = .normal ∧ P x ∧ ρ = argRegs (l' x)⌝ * $ (c' x) * (Hs' x).prod))
    (h₂ : ∀ x, P x → SE w p names (l' x) (c' x) (Hs' x) t Q) :
    SE w p names l c Hs (.seq s t) Q := by
  refine (Tri.seq_normal (R := fun ρ => ⨆ x : α, ⌜P x⌝ * (⌜ρ = argRegs (l' x)⌝ * $ (c' x) * (Hs' x).prod))
    (h₁.mono_post fun o ρ => ?_)
    (Tri.exists_pre fun x => Tri.pure_pre fun hP => h₂ x hP)).mono_pre fun ρ => ?_
  · refine Assn.iSup_le_iff'.mpr fun x => ?_
    rw [Assn.pure_and, Assn.pure_and, mul_assoc, mul_assoc, mul_assoc]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.le_iSup_of x (le_of_eq (by ac_rfl)))
  · rw [Assn.pre_pay _ _ c 1]

private def reachInnerRO (clsPtr vis1 : ℕ) (cls v1L : List ℕ) : Assn :=
  Assn.list clsPtr cls * Assn.list vis1 v1L

private lemma reachInnerRO_eq (clsPtr vis1 : ℕ) (cls v1L : List ℕ) :
    reachInnerRO clsPtr vis1 cls v1L = Assn.list clsPtr cls * Assn.list vis1 v1L := rfl

private lemma boolsToWords_eq_one_iff {bs : List Bool} {i : ℕ} (hi : i < bs.length) :
    (boolsToWords bs)[i]'(by rw [boolsToWords_length]; exact hi) = 1 ↔ bs[i]'hi = true := by
  rw [boolsToWords_getElem bs hi]; cases bs[i]'hi <;> simp

private lemma reachStep_set_inv {nxtB : List Bool} {v1L : List ℕ} {hN y val : ℕ}
    (hnxt : nxtB.length = hN) (hv1 : v1L.length = hN) (hy : y < hN)
    (hprev : ∀ k (hk : k < hN), k < y →
      v1L.getD k 0 = (boolsToWords nxtB)[k]'(by rw [boolsToWords_length, hnxt]; exact hk))
    (hval : val = (boolsToWords nxtB)[y]'(by rw [boolsToWords_length, hnxt]; exact hy)) :
    ∀ k (hk : k < hN), k < y + 1 →
      (v1L.set y val).getD k 0 = (boolsToWords nxtB)[k]'(by rw [boolsToWords_length, hnxt]; exact hk) := by
  intro k hk hky_lt
  by_cases hky : k = y
  · subst hky
    rw [List.getD_eq_getElem _ _ (by simp [hv1]; exact hy),
      List.getElem_set_self (by simp [hv1]; exact hy), hval]
  · rw [List.getD_eq_getElem _ _ (by simp [hv1]; exact hk),
      List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ 0 (by rw [hv1]; exact hk)]
    exact hprev k hk (by omega)

theorem reachStep_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some reachStepProg) :
    Meets w prog f ((reachStepSpec w).withCost fun x _ => reachStepCost x.1.n) := by
  sep_enter ⟨H, cls, u, curB⟩ with hcls hcur_len hmatW hclsW hvis0W hvis1W hNW huW
  refine se_unpack_block (pre := [Assn.list hMat (flatAdjMat H), Assn.list clsPtr cls,
    Assn.list vis0 (boolsToWords curB)]) (post := []) fun v1Buf hv1Buf => ?_
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hmat_len : (flatAdjMat H).length = H.n * H.n := flatAdjMat_length H
  wr_set nxtB := reachStep H cls u curB
  have hnxt_len : nxtB.length = H.n := by simp [nxtB, reachStep]
  have hcur_w_len : (boolsToWords curB).length = H.n := by rw [boolsToWords_length, hcur_len]
  sep_step -- y := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) =>
      let y := st.1; let vy2 := st.2.1; let cy2 := st.2.2.1; let f2 := st.2.2.2.1
      let w2 := st.2.2.2.2.1; let vw2 := st.2.2.2.2.2.1; let adj2 := st.2.2.2.2.2.2.1
      let v1L := st.2.2.2.2.2.2.2
      ⟨[H.n, hMat, clsPtr, u, vis0, vis1, y, vy2, cy2, f2, w2, vw2, adj2],
       y ≤ H.n ∧ v1L.length = H.n ∧
         (∀ k (hk : k < H.n), k < y →
           v1L.getD k 0 = (boolsToWords nxtB)[k]'(by rw [boolsToWords_length, hnxt_len]; exact hk)),
       (H.n - y) * (56 * H.n + 60) + 25,
       [Assn.list hMat (flatAdjMat H), Assn.list clsPtr cls,
        Assn.list vis0 (boolsToWords curB), Assn.list vis1 v1L]⟩)
    (fun st => H.n - st.1)
    from (0, 0, 0, 0, 0, 0, 0, v1Buf)
    with ⟨y, vy2, cy2, f2, w2, vw2, adj2, v1L⟩
  · have hy_lt : y < H.n := by wr_omega
    have hstep_iff := reachStep_prefix_eq H cls u curB hcur_len hcls hy_lt
    sep_step -- vy := mem[vis0 + y]
    -- Join all 3 branches of `if vy == 1 { ... } else { ... }` BEFORE `y := y + 1`!
    wr_set nyVal := (boolsToWords nxtB)[y]'(by rw [boolsToWords_length, hnxt_len]; exact hy_lt)
    refine se_of_seq_ex
      (α := ℕ × ℕ × ℕ × ℕ × ℕ)
      (l' := fun x => [H.n, hMat, clsPtr, u, vis0, vis1, y,
        (boolsToWords curB)[y]'(by wr_omega), x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2])
      (P := fun _ => True)
      (c' := fun _ => (H.n - (y + 1)) * (56 * H.n + 60) + 33)
      (Hs' := fun _ => [Assn.list hMat (flatAdjMat H), Assn.list clsPtr cls,
        Assn.list vis0 (boolsToWords curB), Assn.list vis1 (v1L.set y nyVal)])
      ?_ ?_
    · sep_step -- if vy == 1
      · have hcy_t : curB[y]'(by wr_omega) = true :=
          (boolsToWords_eq_one_iff (bs := curB) (by wr_omega)).mp (by wr_omega)
        have hny_eq : (1 : ℕ) = nyVal := by
          dsimp only [nyVal]; rw [boolsToWords_getElem nxtB (by wr_omega), hstep_iff.mpr (Or.inl hcy_t)]; rfl
        rw [hny_eq]
        sep_step -- mem[vis1 + y] := 1
      · have hcy_f : curB[y]'(by wr_omega) = false := by
          by_contra h
          exact absurd ((boolsToWords_eq_one_iff (bs := curB) (i := y) (by wr_omega)).mpr
            (by cases hc : curB[y]'(by wr_omega) <;> simp_all)) (by wr_omega)
        sep_step -- cy := mem[cls + y]
        sep_step -- if cy == u
        · sep_step -- found := 0
          sep_step -- w := 0
          -- Pack clsPtr * vis1 (2 atoms -> 1) across the entire inner while loop!
          sep_apply (reachInnerRO_eq clsPtr vis1 cls v1L).symm
          sep_while
            (fun (st3 : ℕ × ℕ × ℕ × ℕ) =>
              let w := st3.1; let f3 := st3.2.1; let vw3 := st3.2.2.1; let adj3 := st3.2.2.2
              ⟨[H.n, hMat, clsPtr, u, vis0, vis1, y,
                (boolsToWords curB)[y]'(by wr_omega), cls[y]'(by wr_omega), f3, w, vw3, adj3],
               w ≤ H.n ∧ (f3 = 0 ∨ f3 = 1) ∧
                 (f3 = 1 ↔ ∃ z, ∃ hz : z < H.n, z < w ∧ curB[z]'(by wr_omega) = true ∧
                   (flatAdjMat H)[z * H.n + y]'(by rw [hmat_len]; exact gridIdx_lt hz hy_lt) = 1),
               54 * (H.n - w) + 9 + (H.n - (y + 1)) * (56 * H.n + 60) + 33,
               [Assn.list hMat (flatAdjMat H), Assn.list vis0 (boolsToWords curB),
                reachInnerRO clsPtr vis1 cls v1L]⟩)
            (fun st3 => H.n - st3.1)
            from (0, 0, vw2, adj2)
            with ⟨w, f3, vw3, adj3⟩
          · have hw_lt : w < H.n := by wr_omega
            have hidx_wy : w * H.n + y < H.n * H.n := gridIdx_lt hw_lt hy_lt
            sep_step -- vw := mem[vis0 + w]
            -- Join all 3 branches of inner `if vw == 1 { ... } else { skip }` BEFORE `w := w + 1`!
            refine se_of_seq_ex
              (α := ℕ × ℕ)
              (l' := fun p => [H.n, hMat, clsPtr, u, vis0, vis1, y,
                (boolsToWords curB)[y]'(by wr_omega), cls[y]'(by wr_omega), p.1, w,
                (boolsToWords curB)[w]'(by wr_omega), p.2])
              (P := fun p => (p.1 = 0 ∨ p.1 = 1) ∧
                (p.1 = 1 ↔ ∃ z, ∃ hz : z < H.n, z < w + 1 ∧ curB[z]'(by wr_omega) = true ∧
                  (flatAdjMat H)[z * H.n + y]'(by rw [hmat_len]; exact gridIdx_lt hz hy_lt) = 1))
              (c' := fun _ => 54 * (H.n - (w + 1)) + 17 + (H.n - (y + 1)) * (56 * H.n + 60) + 33)
              (Hs' := fun _ => [Assn.list hMat (flatAdjMat H), Assn.list vis0 (boolsToWords curB),
                reachInnerRO clsPtr vis1 cls v1L])
              ?_ ?_
            · sep_step -- if vw == 1
              · have hcw_t : curB[w]'(by wr_omega) = true :=
                  (boolsToWords_eq_one_iff (bs := curB) (by wr_omega)).mp (by wr_omega)
                sep_step -- adj := mem[hMat + w*hN + y]
                sep_step -- if adj == 1
                · sep_step -- found := 1
                  exact ⟨fun _ => ⟨w, hw_lt, by wr_omega, hcw_t, by wr_omega⟩, fun _ => rfl⟩
                · sep_step -- skip
                  rw [‹f3 = 1 ↔ _›]
                  exact ⟨fun ⟨z, hz, hzw, h1, h2⟩ => ⟨z, hz, by wr_omega, h1, h2⟩,
                    fun ⟨z, hz, hzw, h1, h2⟩ => by
                      by_cases heq : z = w
                      · subst heq; wr_omega
                      · exact ⟨z, hz, by wr_omega, h1, h2⟩⟩
              · have hcw_f : curB[w]'(by wr_omega) = false := by
                  by_contra h
                  exact absurd ((boolsToWords_eq_one_iff (bs := curB) (i := w) (by wr_omega)).mpr
                    (by cases hc : curB[w]'(by wr_omega) <;> simp_all)) (by wr_omega)
                sep_step -- skip
                rw [‹f3 = 1 ↔ _›]
                exact ⟨fun ⟨z, hz, hzw, h1, h2⟩ => ⟨z, hz, by wr_omega, h1, h2⟩,
                  fun ⟨z, hz, hzw, h1, h2⟩ => by
                    by_cases heq : z = w
                    · subst heq; rw [hcw_f] at h1; exact Bool.noConfusion h1
                    · exact ⟨z, hz, by wr_omega, h1, h2⟩⟩
            · intro ⟨f3', adj3'⟩ ⟨hf3_bin, hf3_iff⟩
              sep_step -- w := w + 1 (runs ONCE with 3 atoms instead of 3×4!)
          · -- Inner loop exit: `w = H.n`
            sep_apply (reachInnerRO_eq clsPtr vis1 cls v1L)
            have hweq : w = H.n := by wr_omega
            subst hweq
            have hf3_iff : f3 = 1 ↔ ∃ z, ∃ hz : z < H.n, z < H.n ∧ curB[z]'(by wr_omega) = true ∧
                (flatAdjMat H)[z * H.n + y]'(by rw [hmat_len]; exact gridIdx_lt hz hy_lt) = 1 := ‹f3 = 1 ↔ _›
            have hf_eq : f3 = nyVal := by
              dsimp only [nyVal]; rw [boolsToWords_getElem nxtB (by wr_omega)]
              cases hny : nxtB[y]'(by wr_omega)
              · rcases ‹f3 = 0 ∨ f3 = 1› with hf3 | hf3
                · exact hf3
                · obtain ⟨z, hz, _, h1, h2⟩ := hf3_iff.mp hf3
                  have ht := hstep_iff.mpr (Or.inr ⟨by wr_omega, z, hz, h1, h2⟩)
                  rw [hny] at ht; exact Bool.noConfusion ht
              · rcases ‹f3 = 0 ∨ f3 = 1› with hf3 | hf3
                · rcases hstep_iff.mp hny with h1 | ⟨_, z, hz, h1, h2⟩
                  · rw [hcy_f] at h1; exact Bool.noConfusion h1
                  · have := hf3_iff.mpr ⟨z, hz, hz, h1, h2⟩; wr_omega
                · exact hf3
            rw [hf_eq]
            sep_step -- mem[vis1 + y] := found
        · have hny_f : nxtB[y]'(by wr_omega) = false := by
            rw [Bool.eq_false_iff]; intro ht
            rcases hstep_iff.mp ht with h1 | ⟨hcu, _⟩
            · rw [hcy_f] at h1; exact Bool.noConfusion h1
            · wr_omega
          have hny_eq : (0 : ℕ) = nyVal := by
            dsimp only [nyVal]; rw [boolsToWords_getElem nxtB (by wr_omega), hny_f]; rfl
          rw [hny_eq]
          sep_step -- mem[vis1 + y] := 0
    · intro ⟨cy', f', w', vw', adj'⟩ _
      sep_step -- y := y + 1 (runs ONCE instead of 3 times!)
      exact reachStep_set_inv hnxt_len hinv_1 hy_lt hinv_2 rfl
  · have hyeq : y = H.n := by wr_omega
    subst hyeq
    have hv1_eq : v1L = boolsToWords nxtB := by
      apply List.ext_getElem (by rw [hinv_1, boolsToWords_length, hnxt_len])
      intro k hk _
      have hk' : k < H.n := by wr_omega
      rw [← List.getD_eq_getElem _ 0 hk]
      exact hinv_2 k hk' hk'
    subst hv1_eq
    sep_step -- return 0
  · unfold reachStepCost; push_cast
    have h0 : ((H.n : ℤ) - 0) * (56 * H.n + 60) = 56 * (↑H.n * ↑H.n) + 60 * ↑H.n := by ring
    have h1 : (56 * (H.n : ℤ) * H.n + 60 * H.n + 40) = 56 * (↑H.n * ↑H.n) + 60 * ↑H.n + 40 := by ring
    rw [h0, h1]; wr_omega

/-- Word-RAM procedure deciding `branchConnectedBool H cls u` in `O(hN³)` steps. -/
wram_def branchConnProg (fillP copyP reachStepP : ℕ) (hN, hMat, cls, u, vis0, vis1) {
  v0 := hN
  v := 0
  while v < hN {
    cv := mem[cls + v]
    if cv == u {
      if v0 == hN {
        v0 := v
      } else {
        skip
      }
    } else {
      skip
    }
    v := v + 1
  }
  if v0 == hN {
    return 0
  } else {
    x := fillP(vis0, hN, 0)
    mem[vis0 + v0] := 1
    step := 0
    while step < hN {
      x := reachStepP(hN, hMat, cls, u, vis0, vis1)
      x := copyP(vis1, vis0, hN)
      step := step + 1
    }
    v := 0
    while v < hN {
      cv := mem[cls + v]
      if cv == u {
        vv := mem[vis0 + v]
        if vv == 0 {
          return 0
        } else {
          skip
        }
      } else {
        skip
      }
      v := v + 1
    }
    return 1
  }
}

def branchConnSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (H, cls, u) args => ⨆ (hMat : ℕ) (clsPtr : ℕ) (vis0 : ℕ) (vis1 : ℕ),
    ⌜args = [H.n, hMat, clsPtr, u, vis0, vis1] ∧
      cls.length = H.n ∧
      hMat + H.n * H.n < 2 ^ w ∧
      clsPtr + H.n < 2 ^ w ∧
      vis0 + H.n < 2 ^ w ∧ vis1 + H.n < 2 ^ w ∧
      H.n + 2 < 2 ^ w ∧ u + 2 < 2 ^ w⌝ *
    Assn.list hMat (flatAdjMat H) *
    Assn.list clsPtr cls *
    Assn.block vis0 H.n *
    Assn.block vis1 H.n
  post := fun (H, cls, u) args res => ⨆ (hMat : ℕ) (clsPtr : ℕ) (vis0 : ℕ) (vis1 : ℕ),
    ⌜args = [H.n, hMat, clsPtr, u, vis0, vis1] ∧
      res = (if branchConnectedBool H cls u then 1 else 0)⌝ *
    Assn.list hMat (flatAdjMat H) *
    Assn.list clsPtr cls *
    Assn.block vis0 H.n *
    Assn.block vis1 H.n

def branchConnCost (hN : ℕ) : ℕ :=
  65 * hN * hN * hN + 100 * hN * hN + 130 * hN + 300

private lemma reachIter_length_pub (H : Graph) (cls : List ℕ) (u steps : ℕ)
    (vis : List Bool) (hvis : vis.length = H.n) :
    (reachIter H cls u steps vis).length = H.n := by
  induction steps generalizing vis with
  | zero => exact hvis
  | succ s ih => exact ih _ (by simp [reachStep])

private lemma reachIter_succ_eq (H : Graph) (cls : List ℕ) (u steps : ℕ) (vis : List Bool) :
    reachIter H cls u (steps + 1) vis = reachStep H cls u (reachIter H cls u steps vis) := by
  induction steps generalizing vis with
  | zero => rfl
  | succ s ih => exact ih (reachStep H cls u vis)

set_option maxHeartbeats 800000 in
theorem branchConn_meets {w : ℕ} {prog : Program} {f fillP copyP reachStepP : ℕ}
    (hp : prog.procs[f]? = some (branchConnProg fillP copyP reachStepP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 18 * x.1.length + 12))
    (hstep : Meets w prog reachStepP ((reachStepSpec w).withCost fun x _ => reachStepCost x.1.n)) :
    Meets w prog f ((branchConnSpec w).withCost fun x _ => branchConnCost x.1.n) := by
  sep_enter ⟨H, cls, u⟩ with hcls hmatW hclsW hvis0W hvis1W hNW huW
  refine se_unpack_block (pre := [Assn.list hMat (flatAdjMat H), Assn.list clsPtr cls])
    (post := [Assn.block vis1 H.n]) fun v0Buf hv0Buf => ?_
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hmat_len : (flatAdjMat H).length = H.n * H.n := flatAdjMat_length H
  sep_step -- v0 := hN
  sep_step -- v := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ) =>
      let v := st.1; let v0 := st.2.1; let cv_ := st.2.2
      ⟨[H.n, hMat, clsPtr, u, vis0, vis1, v0, v, cv_, 0, 0, 0],
       v ≤ H.n ∧
         ((List.range v).find? (fun k => cls.getD k (u + 1) == u) = none ∧ v0 = H.n ∨
          (List.range v).find? (fun k => cls.getD k (u + 1) == u) = some v0 ∧ v0 < v),
       35 * (H.n - v) + (60 * H.n * H.n * H.n + 95 * H.n * H.n + 85 * H.n + 250),
       [Assn.list hMat (flatAdjMat H), Assn.list clsPtr cls,
        Assn.list vis0 v0Buf, Assn.block vis1 H.n]⟩)
    (fun st => H.n - st.1)
    from (0, H.n, 0)
    with ⟨v, v0, cv_⟩
  · have hv_lt : v < H.n := by wr_omega
    have hrange_succ : (List.range (v + 1)).find? (fun k => cls.getD k (u + 1) == u) =
        ((List.range v).find? (fun k => cls.getD k (u + 1) == u)).or
          (if cls[v]'(by wr_omega) == u then some v else none) := by
      rw [List.range_succ, List.find?_append, List.find?_cons, List.find?_nil,
        List.getD_eq_getElem _ _ (by wr_omega)]
      cases cls[v]'(by wr_omega) == u <;> rfl
    sep_step -- cv := mem[cls + v]
    sep_step -- if cv == u
    · sep_step -- if v0 == hN
      · sep_step -- v0 := v
        sep_step -- v := v + 1
        · right; refine ⟨?_, by wr_omega⟩
          rw [hrange_succ]
          rcases hinv_1 with ⟨hnone, _⟩ | ⟨_, hlt⟩
          · rw [hnone]; simp [show cls[v]'(by wr_omega) = u by wr_omega]
          · wr_omega
      · sep_step -- skip
        sep_step -- v := v + 1
        · rcases hinv_1 with ⟨_, heq⟩ | ⟨hsome, hlt⟩
          · wr_omega
          · right; refine ⟨?_, by wr_omega⟩; rw [hrange_succ, hsome]; rfl
    · sep_step -- skip
      sep_step -- v := v + 1
      · rw [hrange_succ]
        have hne : (cls[v]'(by wr_omega) == u) = false := beq_false_of_ne (by wr_omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.or_none]
        rcases hinv_1 with ⟨hnone, heq⟩ | ⟨hsome, hlt⟩
        · exact Or.inl ⟨hnone, heq⟩
        · exact Or.inr ⟨hsome, by wr_omega⟩
  · have hveq : v = H.n := by wr_omega
    subst hveq
    sep_step -- if v0 == hN
    · have hnone : (List.range H.n).find? (fun k => cls.getD k (u + 1) == u) = none := by
        rcases hinv_1 with ⟨hn, _⟩ | ⟨_, hlt⟩
        · exact hn
        · wr_omega
      have hbc : branchConnectedBool H cls u = false := by
        unfold branchConnectedBool; rw [hnone]
      sep_apply (Assn.list_le_block hv0Buf)
      sep_step -- return 0
    · have hsome : (List.range H.n).find? (fun k => cls.getD k (u + 1) == u) = some v0 ∧ v0 < H.n := by
        rcases hinv_1 with ⟨_, heq⟩ | h
        · wr_omega
        · exact h
      wr_set initB : List Bool := (List.range H.n).map fun k => k == v0
      have hinit_len : initB.length = H.n := by simp [initB]
      sep_step from (v0Buf, 0) -- fillP(vis0, hN, 0)
      sep_step -- mem[vis0 + v0] := 1
      sep_apply (show Assn.list vis0 ((List.replicate v0Buf.length 0).set v0 1) =
          Assn.list vis0 (boolsToWords initB) by
        rw [hv0Buf, ← boolsToWords_init_eq H.n v0 hsome.2])
      sep_step -- step := 0
      sep_while
        (fun (st : ℕ × ℕ) =>
          let step := st.1; let x_ := st.2
          ⟨[H.n, hMat, clsPtr, u, vis0, vis1, v0, H.n, cv_, x_, step, 0],
           step ≤ H.n,
           (H.n - step) * (58 * H.n * H.n + 85 * H.n + 80) + (45 * H.n + 40),
           [Assn.list hMat (flatAdjMat H), Assn.list clsPtr cls,
            Assn.list vis0 (boolsToWords (reachIter H cls u step initB)),
            Assn.block vis1 H.n]⟩)
        (fun st => H.n - st.1)
        from (0, 0)
        with ⟨step, x_⟩
      · have hstep_lt : step < H.n := by wr_omega
        wr_set curB := reachIter H cls u step initB
        wr_set nxtB := reachStep H cls u curB
        have hcur_len : curB.length = H.n := reachIter_length_pub H cls u step initB hinit_len
        have hnxt_len : nxtB.length = H.n := by simp [nxtB, reachStep]
        have hcur_w_len : (boolsToWords curB).length = H.n := by rw [boolsToWords_length, hcur_len]
        have hnxt_w_len : (boolsToWords nxtB).length = H.n := by rw [boolsToWords_length, hnxt_len]
        sep_step from (H, cls, u, curB) -- reachStepP
        sep_step from (boolsToWords nxtB, boolsToWords curB) -- copyP(vis1, vis0, hN)
        sep_apply (Assn.list_le_block hnxt_w_len)
        sep_apply (show Assn.list vis0 (boolsToWords nxtB) =
            Assn.list vis0 (boolsToWords (reachIter H cls u (step + 1) initB)) by
          dsimp only [nxtB, curB]; rw [← reachIter_succ_eq])
        sep_step -- step := step + 1
        · unfold reachStepCost; push_cast
          have hsub : ((H.n : ℤ) - ↑step) * (58 * H.n * H.n + 85 * H.n + 80) =
              ((H.n : ℤ) - (↑step + 1)) * (58 * H.n * H.n + 85 * H.n + 80) +
              (58 * (↑H.n * ↑H.n) + 85 * ↑H.n + 80) := by ring
          have h1 : (56 * (H.n : ℤ) * H.n + 60 * H.n + 40) = 56 * (↑H.n * ↑H.n) + 60 * ↑H.n + 40 := by ring
          have hnn : (0 : ℤ) ≤ ↑H.n * ↑H.n := by positivity
          rw [hsub, h1]; wr_omega
      · have hstepeq : step = H.n := by wr_omega
        subst hstepeq
        wr_set finB := reachIter H cls u H.n initB
        have hfin_len : finB.length = H.n := reachIter_length_pub H cls u H.n initB hinit_len
        have hfin_w_len : (boolsToWords finB).length = H.n := by rw [boolsToWords_length, hfin_len]
        have hbc_eq : branchConnectedBool H cls u =
            (List.range H.n).all fun k => (cls.getD k (u + 1) != u) || finB.getD k false := by
          unfold branchConnectedBool; rw [hsome.1]
        sep_step -- v := 0
        sep_while
          (fun (st4 : ℕ × ℕ × ℕ) =>
            let v := st4.1; let cv4 := st4.2.1; let vv4 := st4.2.2
            ⟨[H.n, hMat, clsPtr, u, vis0, vis1, v0, v, cv4, x_, H.n, vv4],
             v ≤ H.n ∧ (∀ k (hk : k < H.n), k < v → cls[k]'(by wr_omega) = u → finB[k]'(by wr_omega) = true),
             40 * (H.n - v) + 25,
             [Assn.list hMat (flatAdjMat H), Assn.list clsPtr cls,
              Assn.list vis0 (boolsToWords finB), Assn.block vis1 H.n]⟩)
          (fun st4 => H.n - st4.1)
          from (0, cv_, 0)
          with ⟨v, cv4, vv4⟩
        · have hv_lt : v < H.n := by wr_omega
          sep_step -- cv := mem[cls + v]
          sep_step -- if cv == u
          · sep_step -- reassociate seq
            sep_step -- vv := mem[vis0 + v]
            sep_step -- if vv == 0
            · have hfin_f : finB[v]'(by wr_omega) = false := by
                have h0 : (boolsToWords finB)[v]'(by wr_omega) = 0 := by wr_omega
                rw [boolsToWords_getElem finB (by wr_omega)] at h0
                cases hf : finB[v]'(by wr_omega)
                · rfl
                · rw [hf] at h0; simp at h0
              have hbc_f : branchConnectedBool H cls u = false := by
                rw [hbc_eq, Bool.eq_false_iff]; intro ht
                have h1 := List.all_eq_true.mp ht v (List.mem_range.mpr hv_lt)
                simp only [Bool.or_eq_true, bne_iff_ne] at h1
                rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at h1
                rcases h1 with hne | hft
                · exact hne (by wr_omega)
                · rw [hfin_f] at hft; exact Bool.noConfusion hft
              sep_apply (Assn.list_le_block hfin_w_len)
              sep_step -- return 0
              · simp [hbc_f]
            · have hfin_t : finB[v]'(by wr_omega) = true := by
                have h1 : (boolsToWords finB)[v]'(by wr_omega) ≠ 0 := by wr_omega
                rw [boolsToWords_getElem finB (by wr_omega)] at h1
                cases hf : finB[v]'(by wr_omega)
                · rw [hf] at h1; simp at h1
                · rfl
              sep_step -- skip
              sep_step -- v := v + 1
              · intro k hk hkv_lt hck
                by_cases hkv : k = v
                · subst hkv; exact hfin_t
                · exact ‹∀ k (hk : k < H.n), k < v → cls[k]'(by wr_omega) = u → finB[k]'(by wr_omega) = true› k hk (by wr_omega) hck
          · sep_step -- skip
            sep_step -- v := v + 1
            · intro k hk hkv_lt hck
              by_cases hkv : k = v
              · subst hkv; wr_omega
              · exact ‹∀ k (hk : k < H.n), k < v → cls[k]'(by wr_omega) = u → finB[k]'(by wr_omega) = true› k hk (by wr_omega) hck
        · have hveq : v = H.n := by wr_omega
          subst hveq
          have hbc_t : branchConnectedBool H cls u = true := by
            rw [hbc_eq, List.all_eq_true]
            intro k hk
            have hk_lt : k < H.n := List.mem_range.mp hk
            simp only [Bool.or_eq_true, bne_iff_ne]
            rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
            by_cases hck : cls[k]'(by wr_omega) = u
            · exact Or.inr (‹∀ k (hk : k < H.n), k < H.n → cls[k]'(by wr_omega) = u → finB[k]'(by wr_omega) = true› k hk_lt hk_lt hck)
            · exact Or.inl hck
          sep_apply (Assn.list_le_block hfin_w_len)
          sep_step -- return 1
          · simp [hbc_t]
      · push_cast
        have h1 : (60 * (H.n : ℤ) * H.n * H.n + 95 * H.n * H.n + 85 * H.n + 250) =
            60 * (↑H.n * ↑H.n * ↑H.n) + 95 * (↑H.n * ↑H.n) + 85 * ↑H.n + 250 := by ring
        have h2 : ((H.n : ℤ) - 0) * (58 * H.n * H.n + 85 * H.n + 80) =
            58 * (↑H.n * ↑H.n * ↑H.n) + 85 * (↑H.n * ↑H.n) + 80 * ↑H.n := by ring
        have hnn3 : (0 : ℤ) ≤ ↑H.n * ↑H.n * ↑H.n := by positivity
        have hnn2 : (0 : ℤ) ≤ ↑H.n * ↑H.n := by positivity
        have hlin : (60 : ℤ) * ↑H.n ≤ 10 * (↑H.n * ↑H.n) + 90 := by
          have hsq0 : (0 : ℤ) ≤ ((H.n : ℤ) - 3) * ((H.n : ℤ) - 3) := mul_self_nonneg _
          have hsq : ((H.n : ℤ) - 3) * ((H.n : ℤ) - 3) = (↑H.n * ↑H.n) - 6 * ↑H.n + 9 := by ring
          wr_omega
        rw [hv0Buf, h1, h2]; wr_omega
  · unfold branchConnCost; push_cast
    have h1 : (65 * (H.n : ℤ) * H.n * H.n + 100 * H.n * H.n + 130 * H.n + 300) =
        65 * (↑H.n * ↑H.n * ↑H.n) + 100 * (↑H.n * ↑H.n) + 130 * ↑H.n + 300 := by ring
    have h2 : (35 * ((H.n : ℤ) - 0) + (60 * H.n * H.n * H.n + 95 * H.n * H.n + 85 * H.n + 250)) =
        60 * (↑H.n * ↑H.n * ↑H.n) + 95 * (↑H.n * ↑H.n) + 120 * ↑H.n + 250 := by ring
    have hnn3 : (0 : ℤ) ≤ ↑H.n * ↑H.n * ↑H.n := by positivity
    have hnn2 : (0 : ℤ) ≤ ↑H.n * ↑H.n := by positivity
    rw [h1, h2]; wr_omega

end MinorDecomp

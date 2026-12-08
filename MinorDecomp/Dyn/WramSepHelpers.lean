module

public import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Shared Separation-Logic Proof Helpers for `MinorDecomp.Dyn`

Centralizes tiny `SE` frame-hiding and `Assn.block` splitting/rejoining lemmas used across
`MinorDecomp/Dyn/Wram*.lean`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep

lemma dyn_se_hide_Q {ws : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Qpost : Outcome → Regs → Assn, Qpost = Q → SE ws p names l c Hs s Qpost) :
    SE ws p names l c Hs s Q :=
  h Q rfl

lemma dyn_se_hide_Hs {ws : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ F : Assn, F = Hs.prod → SE ws p names l c [F] s Q) :
    SE ws p names l c Hs s Q :=
  (h Hs.prod rfl).tri.mono_pre fun _ => by simp only [List.prod_cons, List.prod_nil, mul_one]; exact le_rfl

lemma dyn_se_unhide_Hs {ws : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {F : Assn} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hF : F = Hs.prod) (h : SE ws p names l c Hs s Q) :
    SE ws p names l c [F] s Q :=
  h.tri.mono_pre fun _ => by simp only [List.prod_cons, List.prod_nil, mul_one, hF]; exact le_rfl

lemma dyn_se_focus1 {ws : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {A : Assn} {rest : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ F : Assn, F = rest.prod → SE ws p names l c [A, F] s Q) :
    SE ws p names l c (A :: rest) s Q :=
  (h rest.prod rfl).tri.mono_pre fun _ => by simp only [List.prod_cons, List.prod_nil, mul_one]; exact le_rfl

lemma dyn_se_unfocus1 {ws : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {A F : Assn} {rest : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hF : F = rest.prod) (h : SE ws p names l c (A :: rest) s Q) :
    SE ws p names l c [A, F] s Q :=
  h.tri.mono_pre fun _ => by simp only [List.prod_cons, List.prod_nil, mul_one, hF]; exact le_rfl

lemma dyn_block_split_prefix (p total need : ℕ) (h : need ≤ total) :
    Assn.block p total = Assn.block p need * Assn.block (p + need) (total - need) := by
  have h1 : total = need + (total - need) := by wr_omega
  conv_lhs => rw [h1, Assn.block_add]

lemma dyn_block_split2 (p total n1 n2 : ℕ) (h : n1 + n2 ≤ total) :
    Assn.block p total =
      Assn.block p n1 * Assn.block (p + n1) n2 * Assn.block (p + n1 + n2) (total - (n1 + n2)) := by
  have h1 : total = n1 + (n2 + (total - (n1 + n2))) := by wr_omega
  conv_lhs => rw [h1, Assn.block_add, Assn.block_add]
  rw [Nat.add_assoc, mul_assoc]

lemma dyn_list_block_rejoin (p capOut : ℕ) (xs : List ℕ) (hle : xs.length ≤ capOut) :
    Assn.list p xs * Assn.block (p + xs.length) (capOut - xs.length) ≤ Assn.block p capOut := by
  have h1 : Assn.list p xs ≤ Assn.block p xs.length := Assn.list_le_block rfl
  have h2 := Assn.mul_le_mul_of_le h1 (le_refl (Assn.block (p + xs.length) (capOut - xs.length)))
  rw [← Assn.block_add, show xs.length + (capOut - xs.length) = capOut by wr_omega] at h2
  exact h2

end MinorDecomp.Dyn

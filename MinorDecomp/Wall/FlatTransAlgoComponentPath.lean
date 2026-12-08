module

public import MinorDecomp.Wram.ComponentsOff
import MinorDecomp.Wram.FastArithHook

/-!
# Paths through a component boundary

In the forest-extension step of GSW Lemma 7.1, two terminals in one
component boundary can be joined through that component. This file extracts
that fact from the existing `compOff` specification. The joining walk avoids
all removed vertices except its two endpoints.
-/

namespace MinorDecomp.Wall

public section

/-- Two vertices in a component boundary are connected after restoring just
those two vertices to the graph outside the removed set. -/
theorem flatComponentBoundary_reachable {G : Graph} {X : Set ℕ}
    {count : ℕ} {labels : List ℕ} {neighbors : ℕ → List ℕ}
    (hout : Wram.IsCompOff G X count labels neighbors)
    {c a b : ℕ} (hc : c < count) (ha : a ∈ neighbors c) (hb : b ∈ neighbors c) :
    ∃ (ha' : a < G.n ∧ (a ∉ X ∨ a = a ∨ a = b))
      (hb' : b < G.n ∧ (b ∉ X ∨ b = a ∨ b = b)),
      (G.adj.induce {v : ℕ | v < G.n ∧ (v ∉ X ∨ v = a ∨ v = b)}).Reachable
        ⟨a, ha'⟩ ⟨b, hb'⟩ := by
  have hboundary := hout.2.2.2.2.2.2.2 c hc
  obtain ⟨han, _, u, hun, huX, huc, hua⟩ := (hboundary.2 a).mp ha
  obtain ⟨hbn, _, v, hvn, hvX, hvc, hvb⟩ := (hboundary.2 b).mp hb
  let S : Set ℕ := {z | z < G.n ∧ z ∉ X}
  let T : Set ℕ := {z | z < G.n ∧ (z ∉ X ∨ z = a ∨ z = b)}
  have hsub : S ⊆ T := fun _ hz => ⟨hz.1, Or.inl hz.2⟩
  have huv := (hout.2.2.2.2.1 u hun huX v hvn hvX).mp (huc.trans hvc.symm)
  have huv' := huv.map (G.adj.induceHomOfLE hsub).toHom
  have ha' : a ∈ T := ⟨han, Or.inr (Or.inl rfl)⟩
  have hb' : b ∈ T := ⟨hbn, Or.inr (Or.inr rfl)⟩
  have hau : (G.adj.induce T).Adj ⟨a, ha'⟩ ⟨u, hsub ⟨hun, huX⟩⟩ := hua.symm
  have hvb' : (G.adj.induce T).Adj ⟨v, hsub ⟨hvn, hvX⟩⟩ ⟨b, hb'⟩ := hvb
  exact ⟨ha', hb', hau.reachable.trans (huv'.trans hvb'.reachable)⟩

end

end MinorDecomp.Wall

module

public import MinorDecomp.Nest.Lemma108MinSideM
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The scan for a vertex next to the source side (a step of `splitEntry`)

Between two rounds of the fan cut, the program adds to the source side `F` a
vertex `w` of `V_H` off `F` next to `F`. `l108Ext` scans the edges of the graph for one, in time
linear in the number of edges. Its answer is `L108ExtAns` (`Lemma108MinSideM.lean`): `w + 1`, or `0`
when no edge leaves `F` into `V_H`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Scan the edges of the graph at `g` for an edge from the mask at `mF` to a vertex of the mask
at `mV` off `mF`. Return `w + 1` for its end `w` off `mF`, or `0` when there is none. -/
wram_def l108Ext (g, mF, mV) {
  m := mem[g + 1]
  for j in 0 .. m {
    a := mem[g + 2 + j + j]
    b := mem[g + 2 + j + j + 1]
    fa := mem[mF + a]
    fb := mem[mF + b]
    va := mem[mV + a]
    vb := mem[mV + b]
    if 0 < fa {
      if fb < 1 {
        if 0 < vb {
          return b + 1
        }
      }
    } else {
      if 0 < fb {
        if 0 < va {
          return a + 1
        }
      }
    }
  }
  return 0
}

/-- `l108Ext` returns an answer of the scan (`L108ExtAns`) and changes nothing. -/
def l108ExtSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ) where
  pre := fun (G, F, V) args => ⨆ (g : ℕ) (mF : ℕ) (mV : ℕ),
    ⌜args = [g, mF, mV] ∧ 1 < 2 ^ w ∧ G.IsValid ∧ F.length = G.n ∧ V.length = G.n ∧
      g + 2 + (G.m + G.m) < 2 ^ w ∧ mF + G.n < 2 ^ w ∧ mV + G.n < 2 ^ w⌝ *
    Assn.list g G.encode * Assn.list mF F * Assn.list mV V
  post := fun (G, F, V) args r => ⨆ (g : ℕ) (mF : ℕ) (mV : ℕ),
    ⌜args = [g, mF, mV] ∧ L108ExtAns G F V r⌝ *
    Assn.list g G.encode * Assn.list mF F * Assn.list mV V

theorem l108ExtC_pair {F V : List ℕ} {a b : ℕ} (ha : a < F.length) (hb : b < F.length)
    (ha' : a < V.length) (hb' : b < V.length) :
    l108ExtC F V (a, b) ↔ (0 < F[a] ∧ F[b] = 0 ∧ 0 < V[b]) ∨ (0 < F[b] ∧ F[a] = 0 ∧ 0 < V[a]) := by
  simp only [l108ExtC, List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb,
    List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb', Nat.pos_iff_ne_zero]

theorem l108ExtHit_pair {F V : List ℕ} {a b r : ℕ} (ha : a < F.length) (hb : b < F.length)
    (ha' : a < V.length) (hb' : b < V.length) :
    l108ExtHit F V (a, b) r ↔ (0 < F[a] ∧ F[b] = 0 ∧ 0 < V[b] ∧ r = b + 1) ∨
      (0 < F[b] ∧ F[a] = 0 ∧ 0 < V[a] ∧ r = a + 1) := by
  simp only [l108ExtHit, List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb,
    List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb', Nat.pos_iff_ne_zero]

/-- `l108Ext` meets `l108ExtSpec` in time `70 m + 30`. -/
theorem l108Ext_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108Ext) :
    Meets w p f ((l108ExtSpec w).withCost fun x _ => 70 * x.1.m + 30) := by
  sep_enter ⟨G, F, V⟩ with hw hG hF hV hg hmF hmV
  have hl : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
  sep_apply Wram.list_encode_eq g G
  sep_step
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[g, mF, mV, G.m, j, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
    j ≤ G.m ∧ ∀ i < j, ¬ l108ExtC F V (G.edges.getD i (0, 0)), 60 * (G.m - j) + 5,
    [(g ↦ G.n), (g + 1 ↦ G.m), Assn.list (g + 1 + 1) (edgeCells G.edges), Assn.list mF F,
      Assn.list mV V]⟩)
    with ⟨a0, b0, fa0, fb0, va0, vb0⟩
  · have hU := edgeCells_getElem_fst (E := G.edges) (i := j) hhi (by wr_omega)
    have hW := edgeCells_getElem_snd (E := G.edges) (i := j) hhi (by wr_omega)
    have hjm : j < G.edges.length := hhi
    have hE := hG _ (List.getElem_mem hjm)
    have hgd : G.edges.getD j (0, 0) = G.edges[j] := List.getD_eq_getElem _ _ hjm
    have hfa : (G.edges.getD j (0, 0)).1 < F.length := by rw [hgd, hF]; exact hE.1
    have hfb : (G.edges.getD j (0, 0)).2 < F.length := by rw [hgd, hF]; exact hE.2
    have hva : (G.edges.getD j (0, 0)).1 < V.length := by rw [hgd, hV]; exact hE.1
    have hvb : (G.edges.getD j (0, 0)).2 < V.length := by rw [hgd, hV]; exact hE.2
    sep_run
    all_goals try (rw [Wram.list_encode_eq g G]; sep_entail)
    all_goals
      have hp : G.edges.getD j (0, 0) = (a, b) := Prod.ext (by rw [ha, hU]) (by rw [hb, hW])
      have ha1 : a < F.length := by rw [ha, hU]; exact hfa
      have hb1 : b < F.length := by rw [hb, hW]; exact hfb
      have ha2 : a < V.length := by rw [ha, hU]; exact hva
      have hb2 : b < V.length := by rw [hb, hW]; exact hvb
    all_goals first
      | exact Or.inr ⟨j, hhi, by rw [hp, l108ExtHit_pair ha1 hb1 ha2 hb2]; wr_omega⟩
      | (intro i hi
         rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
         · exact hinv_1 i hi
         · rw [hi, hp, l108ExtC_pair ha1 hb1 ha2 hb2]; wr_omega)
  · sep_apply (Wram.list_encode_eq g G).symm
    sep_run
    exact Or.inl ⟨rfl, hinv_1⟩

end

end MinorDecomp

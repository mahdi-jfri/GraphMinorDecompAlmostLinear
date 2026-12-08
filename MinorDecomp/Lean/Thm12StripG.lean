module

public import MinorDecomp.Lean.Thm12Iso
public import MinorDecomp.Lean.Thm12PipeMath
public import MinorDecomp.Lean.BodlRecBuild
public import MinorDecomp.Lean.BodlRecCost
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 1.2: removing the vertices without edges, as a program

`thStripG` builds the incidence lists of `G` (Lemma 3.7, `incBuild`), writes the list `I` of the
vertices without edges (`thIso`), and builds `G * I = stripG G 0` (`elBuild`), with the maps `ψ`
(`elPsiL`) and `φ` (`elPhi`) between the old and the new names. Its result is the number of
vertices of `stripG G 0`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The words of the incidence lists: `n + 1` offsets, `2m` neighbours and `2m` edge numbers. -/
abbrev thIncZ (n m : ℕ) : ℕ := n + 1 + (m + m) + (m + m)

/-- The place of the list `I` after the incidence lists, and of the work area of `elBuild` after
it. -/
abbrev thStripA (n m : ℕ) : ℕ := thIncZ n m + n

/-- The words of `thStripG`. -/
abbrev thStripZ (n m : ℕ) : ℕ := thStripA n m + elZ n m 0

/-- Remove the vertices without edges of the graph at `ge`, with the zero area at `h`. -/
wram_def thStripG (incP isoP elbP : ℕ) (ge, h) {
  n := mem[ge]
  m := mem[ge + 1]
  x := incP(ge, h)
  pI := h + n + 1 + (m + m) + (m + m)
  c := isoP(h, n, pI)
  Z := pI + n
  r := elbP(ge, h, h + n + 1, pI, c, 0, Z)
  return r
}

/-- The spec of `thStripG`. Post: the incidence lists of `G` at `h`, the list `I = isoList G` at
`h + thIncZ n m`, and, with `Z = h + thStripA n m`, the names `ψ` at `Z + 2n`, the list `φ` (with
zeros after it) at `Z + 3n`, and `stripG G 0` at `Z + 4n`. -/
def thStripSpec (w : ℕ) : Spec Graph where
  pre := fun G args => ⨆ (ge : ℕ) (h : ℕ),
    ⌜args = [ge, h] ∧ G.IsSimple ∧ ge + 2 < 2 ^ w ∧ h + thStripZ G.n G.m < 2 ^ w ∧ 8 < 2 ^ w⌝ *
    Assn.list ge G.encode * Assn.list h (List.replicate (thStripZ G.n G.m) 0)
  post := fun G args r => ⨆ (ge : ℕ) (h : ℕ),
    ⌜args = [ge, h] ∧ r = stripN G⌝ *
    Assn.list ge G.encode * Assn.adj h (h + G.n + 1) G.n (incNbrList G) *
    Assn.list (h + thIncZ G.n G.m) (isoList G) *
    Assn.list (h + thStripA G.n G.m + G.n + G.n) (elPsiL G.n (isoList G)) *
    Assn.list (h + thStripA G.n G.m + G.n + G.n + G.n)
      (elPhi G.n (isoList G) ++ List.replicate (G.n - stripN G) 0) *
    Assn.list (h + thStripA G.n G.m + G.n + G.n + G.n + G.n) (stripG G 0).encode * Assn.gc

/-- The cost of `thStripG`. -/
def thStripCost (n m : ℕ) : ℕ := 320 * n + 300 * m + 800

lemma elBuildCost_isoList_le (G : Graph) :
    elBuildCost G (isoList G) 0 ≤ 210 * G.n + 110 * G.m + 300 := by
  have h1 := gsBuildCost_le G (elPhi G.n (isoList G)) 0
  have h2 : (isoList G).length ≤ G.n := by
    rw [← isoL_eq_isoList]; exact length_isoL_le _ _
  have h3 : gsRowCost (4 * 0) = 40 := rfl
  rw [h3] at h1
  unfold elBuildCost
  wr_omega

set_option maxHeartbeats 2000000 in
theorem thStripG_meets {w : ℕ} {p : Program} {f incP isoP elbP : ℕ}
    (hp : p.procs[f]? = some (thStripG incP isoP elbP))
    (hinc : Meets w p incP ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hiso : Meets w p isoP ((thIsoSpec w).withCost fun x _ => 60 * x.2 + 30))
    (helb : Meets w p elbP ((elBuildSpec w).withCost fun x _ =>
      elBuildCost x.1 x.2.1 x.2.2)) :
    Meets w p f ((thStripSpec w).withCost fun G _ => thStripCost G.n G.m) := by
  sep_enter G with hG hge hh h8
  have hh' : h + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) + G.n + elZ G.n G.m 0 < 2 ^ w := by
    simp only [thStripZ, thStripA, thIncZ] at hh; wr_omega
  have hcnt : elCnt (isoList G) G.n = stripN G := rfl
  have hGv : G.IsValid := hG.1
  have hel := elBuildCost_isoList_le G
  sep_apply list_encode_eq ge G
  sep_step
  sep_step
  sep_apply (list_encode_eq ge G).symm
  -- Lemma 3.7
  sep_apply (show Assn.list h (List.replicate (thStripZ G.n G.m) 0) =
      Assn.list h (List.replicate (thIncZ G.n G.m) 0) *
      Assn.list (h + thIncZ G.n G.m) (List.replicate G.n 0) *
      Assn.list (h + thStripA G.n G.m) (List.replicate (elZ G.n G.m 0) 0) by
    rw [show thStripZ G.n G.m = thIncZ G.n G.m + G.n + elZ G.n G.m 0 by rfl,
      List.replicate_add, List.replicate_add, Assn.list_append, Assn.list_append,
      List.length_replicate, List.length_append, List.length_replicate, List.length_replicate])
  rw [show thIncZ G.n G.m = G.n + 1 + (G.m + G.m) + (G.m + G.m) + 0 by rfl]
  refine SE.tl_tank_at 1 _ _ rfl ?_
  simp only [List.set_cons_succ, List.set_cons_zero]
  sep_step from ((G, 0) : Graph × ℕ)
  subst hx
  sep_apply incAssn_eq h (h + G.n + 1) (h + G.n + 1 + (G.m + G.m)) G
  sep_apply (adj_eq h (h + G.n + 1) G.n (incNbrList G)).symm
  -- the list `I`
  sep_step
  sep_step from ((incNbrList G, G.n) : (ℕ → List ℕ) × ℕ)
  rw [isoL_eq_isoList] at *
  have hIl : (isoList G).length ≤ G.n := by rw [← isoL_eq_isoList]; exact length_isoL_le _ _
  sep_apply (show Assn.list (h + G.n + 1 + (G.m + G.m) + (G.m + G.m))
      (isoList G ++ List.replicate (G.n - (isoList G).length) 0) =
    Assn.list (h + G.n + 1 + (G.m + G.m) + (G.m + G.m)) (isoList G) *
      Assn.list (h + G.n + 1 + (G.m + G.m) + (G.m + G.m) + (isoList G).length)
        (List.replicate (G.n - (isoList G).length) 0) from Assn.list_append _ _ _)
  sep_apply (adj_eq h (h + G.n + 1) G.n (incNbrList G))
  sep_step
  have hZa : Z = h + thStripA G.n G.m := by subst_vars; simp only [thStripA, thIncZ]; wr_omega
  subst hZa
  -- `elBuild`
  have hlt : ∀ v ∈ isoList G, v < G.n := fun v hv => (mem_isoList.mp hv).1
  have hind := isIndepSet_isoList (G := G)
  have hdeg : ∀ v ∈ isoList G, (incNbrList G v).length ≤ 4 * 0 := fun v hv => by
    rw [(mem_isoList.mp hv).2]; rfl
  sep_step from ((G, isoList G, 0) : Graph × List ℕ × ℕ)
  sep_run
  all_goals try rw [show h + thIncZ G.n G.m = pI by simp only [thIncZ]; wr_omega]
  all_goals try sep_entail
  all_goals (simp only [thStripCost, incBuildCost]; wr_omega)

end MinorDecomp

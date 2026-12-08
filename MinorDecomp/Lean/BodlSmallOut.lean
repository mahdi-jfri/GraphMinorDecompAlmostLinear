module

public import MinorDecomp.Lean.BodlSmallLeaves
public import MinorDecomp.Lean.BodlSmallMath
import MinorDecomp.Wram.FastArithHook

/-!
# Writing the decomposition of Lemma 5.4

`smOut` writes `(smallLiftTD φ N I T D).encode`: the number of bags, the bags of `D` renamed by `φ`
(`lfBags` with no extra vertices), the new leaf bags (`smLeaves`), the number of tree edges, the
tree edges of `D` (copied), and the new tree edges (`smEdges`). It takes time linear in what it
writes.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- With no extra vertices, `lfBags` writes the bags renamed by `φ`. -/
lemma lfFlat_nil_ex (phl Il : List ℕ) (ls : List (List ℕ)) :
    lfFlat phl Il (fun _ => []) ls ls.length =
      (ls.map (List.map fun y => phl.getD y 0)).flatMap encList := by
  unfold lfFlat lfBagsPre lfOut
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [List.getElem?_eq_getElem h1]

lemma length_lfFlat_nil_ex (phl Il : List ℕ) (ls : List (List ℕ)) :
    (lfFlat phl Il (fun _ => []) ls ls.length).length + 1 = (encLists ls).length := by
  rw [length_lfFlat _ _ _ _ (le_refl _), List.take_length]
  simp [encLists, start]

/-- The empty lists of extra vertices, as adjacency arrays: `K + 1` zero offsets. -/
lemma so_adj_nil (E K : ℕ) :
    Assn.list E (List.replicate (K + 1) 0) = Assn.adj E E K (fun _ => []) := by
  rw [← adj_eq]
  have h1 : offsets K (fun _ => ([] : List ℕ)) = List.replicate (K + 1) 0 := by
    apply List.ext_getElem (by simp [offsets])
    intro i h1 _
    simp [offsets, start]
  have h2 : targets K (fun _ => ([] : List ℕ)) = [] := by simp [targets]
  rw [h1, h2, Assn.list_nil, mul_one]

/-- The words of `(smallLiftTD φ N I T D).encode`, piece by piece. -/
lemma smallLiftTD_encode (phl : List ℕ) (N : ℕ → List ℕ) (Il T : List ℕ) (D : TreeDecomp) :
    (smallLiftTD phl N Il T D).encode =
      [D.k + Il.length] ++ (D.bags.map (List.map fun y => phl.getD y 0)).flatMap encList ++
        smCells N Il ++ [D.treeEdges.length + Il.length] ++
        D.treeEdges.flatMap (fun p => [p.1, p.2]) ++ smEdgeCells T D.k Il.length := by
  simp [TreeDecomp.encode, smallLiftTD, encLists, encPairs, smCells, smEdgeCells,
    List.flatMap_map, TreeDecomp.k]

lemma so_join7 (ob : ℕ) (a b c d e f g : List ℕ) (x1 x2 x3 x4 x5 x6 : ℕ) (h1 : a.length = x1)
    (h2 : b.length = x2) (h3 : c.length = x3) (h4 : d.length = x4) (h5 : e.length = x5)
    (h6 : f.length = x6) :
    Assn.list ob a * Assn.list (ob + x1) b * Assn.list (ob + x1 + x2) c *
        Assn.list (ob + x1 + x2 + x3) d * Assn.list (ob + x1 + x2 + x3 + x4) e *
        Assn.list (ob + x1 + x2 + x3 + x4 + x5) f * Assn.list (ob + x1 + x2 + x3 + x4 + x5 + x6) g =
      Assn.list ob (a ++ b ++ c ++ d ++ e ++ f ++ g) := by
  subst h1 h2 h3 h4 h5 h6
  simp only [Assn.list_append, List.length_append, Nat.add_assoc]

/-- Write `(smallLiftTD φ N I T D).encode` at `ob`: `ph` holds `φ`, `dd` holds `D.encode`, `pI`
holds the `KI` vertices of `I`, `off` and `nb` hold the lists `N`, `tw` holds `T`, and `E` holds
`K + 1` zeros. The result is the number of words written. -/
wram_def smOut (bags leaves cp edges : ℕ) (ph, dd, pI, KI, off, nb, tw, E, ob) {
  K := mem[dd]
  mem[ob] := K + KI
  q := bags(ph, dd, K, E, E, pI, ob + 1)
  r := leaves(off, nb, pI, KI, ob + 1 + q)
  s := ob + 1 + q + r
  mT := mem[dd + q + 1]
  mem[s] := mT + KI
  z := cp(dd + q + 2, s + 1, mT + mT)
  z := edges(tw, KI, K, s + 1 + (mT + mT))
  return 1 + q + r + 1 + (mT + mT) + (KI + KI)
}

/-- The argument of `smOut`: the map `φ = phl[·]`, the vertices `Il`, the decomposition `D`, the
lists `N` on `n` vertices, the answers `T`, and the size `L` of the output area. -/
structure SmOutArg where
  phl : List ℕ
  Il : List ℕ
  D : TreeDecomp
  n : ℕ
  N : ℕ → List ℕ
  T : List ℕ
  L : ℕ

/-- The spec of `smOut`. -/
def smOutSpec (w : ℕ) : Spec SmOutArg where
  pre := fun x args => ⨆ (ph : ℕ) (dd : ℕ) (pI : ℕ) (off : ℕ) (nb : ℕ) (tw : ℕ) (E : ℕ) (ob : ℕ),
    ⌜args = [ph, dd, pI, x.Il.length, off, nb, tw, E, ob] ∧
      (∀ b ∈ x.D.bags, ∀ y ∈ b, y < x.phl.length) ∧ (∀ u ∈ x.Il, u < x.n) ∧
      x.T.length = x.Il.length ∧ (smallLiftTD x.phl x.N x.Il x.T x.D).encode.length ≤ x.L ∧
      ob + x.L < 2 ^ w ∧ dd + x.D.encode.length < 2 ^ w ∧ nb + start x.N x.n < 2 ^ w ∧
      x.D.k + x.Il.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list ph x.phl * Assn.list dd x.D.encode * Assn.list pI x.Il *
      Assn.adj off nb x.n x.N * Assn.list tw x.T * Assn.list E (List.replicate (x.D.k + 1) 0) *
      Assn.list ob (List.replicate x.L 0)
  post := fun x args r => ⨆ (ph : ℕ) (dd : ℕ) (pI : ℕ) (off : ℕ) (nb : ℕ) (tw : ℕ) (E : ℕ)
      (ob : ℕ),
    ⌜args = [ph, dd, pI, x.Il.length, off, nb, tw, E, ob] ∧
      r = (smallLiftTD x.phl x.N x.Il x.T x.D).encode.length⌝ *
    Assn.list ph x.phl * Assn.list dd x.D.encode * Assn.list pI x.Il *
      Assn.adj off nb x.n x.N * Assn.list tw x.T * Assn.list E (List.replicate (x.D.k + 1) 0) *
      Assn.list ob ((smallLiftTD x.phl x.N x.Il x.T x.D).encode ++
        List.replicate (x.L - (smallLiftTD x.phl x.N x.Il x.T x.D).encode.length) 0)

/-- The cost of `smOut`. -/
def smOutCost (x : SmOutArg) : ℕ :=
  160 * x.D.encode.length + 30 * (smCells x.N x.Il).length + 130 * x.Il.length + 150

set_option maxHeartbeats 4000000 in
theorem smOut_meets {w : ℕ} {p : Program} {f bags leaves cp edges : ℕ}
    (hp : p.procs[f]? = some (smOut bags leaves cp edges))
    (hbags : Meets w p bags ((lfBagsSpec w).withCost fun x _ =>
      120 * ((encLists x.ls).length + start x.ex x.ls.length) + 40))
    (hleaves : Meets w p leaves ((smLeavesSpec w).withCost fun x _ =>
      30 * (smCells x.F x.Il).length + 80 * x.Il.length + 30))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hedges : Meets w p edges ((smEdgesSpec w).withCost fun x _ => 40 * x.1.length + 20)) :
    Meets w p f ((smOutSpec w).withCost fun x _ => smOutCost x) := by
  sep_enter x with hbl hIl hT hL hob hdd hnb hKI hw1
  have hEn : x.D.encode = encLists x.D.bags ++ encPairs x.D.treeEdges := rfl
  have hLF := length_lfFlat_nil_ex x.phl x.Il x.D.bags
  have hLFe := lfFlat_nil_ex x.phl x.Il x.D.bags
  have hEnc := smallLiftTD_encode x.phl x.N x.Il x.T x.D
  have hcl : (x.D.treeEdges.flatMap fun p => [p.1, p.2]).length =
      x.D.treeEdges.length + x.D.treeEdges.length := by
    have := length_encPairs x.D.treeEdges
    simp only [encPairs, List.length_cons] at this
    wr_omega
  have hec := length_smEdgeCells x.T x.D.k x.Il.length
  have hlen : (smallLiftTD x.phl x.N x.Il x.T x.D).encode.length =
      1 + (lfFlat x.phl x.Il (fun _ => []) x.D.bags x.D.bags.length).length +
        (smCells x.N x.Il).length + 1 + (x.D.treeEdges.length + x.D.treeEdges.length) +
        (x.Il.length + x.Il.length) := by
    rw [hEnc, hLFe]
    simp only [List.length_append, List.length_singleton, hcl, hec]
  have hEl : x.D.encode.length = (encLists x.D.bags).length + (encPairs x.D.treeEdges).length := by
    rw [hEn, List.length_append]
  have hP := length_encPairs x.D.treeEdges
  have hK0 : ∀ h, x.D.encode[0]'h = x.D.k := fun h => by
    simp [TreeDecomp.encode, encLists]; rfl
  have hEpos : 0 < x.D.encode.length := by simp [TreeDecomp.encode, encLists]
  sep_step
  rw [hK0] at hK
  subst hK
  sep_apply (show Assn.list ob (List.replicate x.L 0) = Assn.list ob (List.replicate 1 0) *
      Assn.list (ob + 1) (List.replicate (x.L - 1) 0) by
    rw [← list_replicate_split]; congr 2; wr_omega)
  sep_step
  sep_apply so_adj_nil E x.D.k
  rw [hEn, show x.D.k = x.D.bags.length from rfl]
  sep_step from (⟨x.phl, x.Il, fun _ => [], x.D.bags.length, x.D.bags, encPairs x.D.treeEdges,
    x.L - 1⟩ : LfBagsArg)
  subst hq
  sep_apply Assn.list_append (ob + 1) (lfFlat x.phl x.Il (fun _ => []) x.D.bags x.D.bags.length)
    (List.replicate (x.L - 1 - (lfFlat x.phl x.Il (fun _ => []) x.D.bags x.D.bags.length).length) 0)
  sep_step from (⟨x.n, x.N, x.Il, x.L - 1 -
    (lfFlat x.phl x.Il (fun _ => []) x.D.bags x.D.bags.length).length⟩ : SmLeavesArg)
  subst hr
  sep_step
  subst hs
  generalize hLFg : lfFlat x.phl x.Il (fun _ => []) x.D.bags x.D.bags.length = LF at *
  generalize hSCg : smCells x.N x.Il = SC at *
  sep_apply Assn.list_append (ob + 1 + LF.length) SC
    (List.replicate (x.L - 1 - LF.length - SC.length) 0)
  have hm0 : ∀ h, (encLists x.D.bags ++ encPairs x.D.treeEdges)[LF.length + 1]'h =
      x.D.treeEdges.length := by
    intro h
    rw [List.getElem_append_right (by wr_omega)]
    simp [encPairs, show LF.length + 1 - (encLists x.D.bags).length = 0 by wr_omega]
  sep_step
  rw [hm0] at hmT
  subst hmT
  have hR : x.L - 1 - LF.length - SC.length = 1 + (x.D.treeEdges.length + x.D.treeEdges.length) +
      (x.T.length + x.T.length) + (x.L - (smallLiftTD x.phl x.N x.Il x.T x.D).encode.length) := by
    wr_omega
  rw [hR]
  sep_apply (show Assn.list (ob + 1 + LF.length + SC.length) (List.replicate (1 +
      (x.D.treeEdges.length + x.D.treeEdges.length) + (x.T.length + x.T.length) +
        (x.L - (smallLiftTD x.phl x.N x.Il x.T x.D).encode.length)) 0) =
      Assn.list (ob + 1 + LF.length + SC.length) (List.replicate 1 0) *
      Assn.list (ob + 1 + LF.length + SC.length + 1)
        (List.replicate (x.D.treeEdges.length + x.D.treeEdges.length) 0) *
      Assn.list (ob + 1 + LF.length + SC.length + 1 + (x.D.treeEdges.length + x.D.treeEdges.length))
        (List.replicate (x.T.length + x.T.length) 0) *
      Assn.list (ob + 1 + LF.length + SC.length + 1 + (x.D.treeEdges.length + x.D.treeEdges.length) +
        (x.T.length + x.T.length))
        (List.replicate (x.L - (smallLiftTD x.phl x.N x.Il x.T x.D).encode.length) 0) by
    rw [list_replicate_split, list_replicate_split, list_replicate_split]
    simp only [Nat.add_assoc])
  sep_step
  sep_apply (show Assn.list dd (encLists x.D.bags ++ encPairs x.D.treeEdges) =
      Assn.list dd (encLists x.D.bags ++ [x.D.treeEdges.length]) *
      Assn.list (dd + LF.length + 2) (x.D.treeEdges.flatMap fun p => [p.1, p.2]) by
    rw [show encPairs x.D.treeEdges =
      [x.D.treeEdges.length] ++ x.D.treeEdges.flatMap (fun p => [p.1, p.2]) from rfl,
      ← List.append_assoc, Assn.list_append]
    simp only [List.length_append, List.length_singleton]
    rw [show dd + ((encLists x.D.bags).length + 1) = dd + LF.length + 2 by wr_omega])
  sep_step from ((x.D.treeEdges.flatMap fun p => [p.1, p.2],
    List.replicate (x.D.treeEdges.length + x.D.treeEdges.length) 0) : List ℕ × List ℕ)
  sep_step from ((x.T, x.D.bags.length) : List ℕ × ℕ)
  sep_apply (show Assn.list dd (encLists x.D.bags ++ [x.D.treeEdges.length]) *
      Assn.list (dd + LF.length + 2) (x.D.treeEdges.flatMap fun p => [p.1, p.2]) =
      Assn.list dd x.D.encode by
    rw [hEn, show encPairs x.D.treeEdges =
      [x.D.treeEdges.length] ++ x.D.treeEdges.flatMap (fun p => [p.1, p.2]) from rfl,
      ← List.append_assoc, Assn.list_append (l₁ := encLists x.D.bags ++ [x.D.treeEdges.length])]
    simp only [List.length_append, List.length_singleton]
    rw [show dd + ((encLists x.D.bags).length + 1) = dd + LF.length + 2 by wr_omega])
  sep_apply (so_adj_nil E x.D.bags.length).symm
  rw [show (List.replicate 1 0).set 0 (x.D.bags.length + x.Il.length) =
      [x.D.bags.length + x.Il.length] from rfl,
    show (List.replicate 1 0).set 0 (x.D.treeEdges.length + x.Il.length) =
      [x.D.treeEdges.length + x.Il.length] from rfl]
  sep_apply so_join7 ob [x.D.bags.length + x.Il.length] LF SC [x.D.treeEdges.length + x.Il.length]
    (x.D.treeEdges.flatMap fun p => [p.1, p.2]) (smEdgeCells x.T x.D.bags.length x.T.length)
    (List.replicate (x.L - (smallLiftTD x.phl x.N x.Il x.T x.D).encode.length) 0)
    1 LF.length SC.length 1 (x.D.treeEdges.length + x.D.treeEdges.length)
    (x.T.length + x.T.length) rfl rfl rfl rfl hcl (length_smEdgeCells _ _ _)
  have hfin : [x.D.bags.length + x.Il.length] ++ LF ++ SC ++ [x.D.treeEdges.length + x.Il.length] ++
      (x.D.treeEdges.flatMap fun p => [p.1, p.2]) ++ smEdgeCells x.T x.D.bags.length x.T.length ++
      List.replicate (x.L - (smallLiftTD x.phl x.N x.Il x.T x.D).encode.length) 0 =
      (smallLiftTD x.phl x.N x.Il x.T x.D).encode ++
        List.replicate (x.L - (smallLiftTD x.phl x.N x.Il x.T x.D).encode.length) 0 := by
    rw [hEnc, hLFe, hT]
    rfl
  rw [hfin]
  sep_step
  all_goals
    have hk : x.D.k = x.D.bags.length := rfl
    have hs0 : start (fun _ => ([] : List ℕ)) x.D.bags.length = 0 := by simp [start]
    first
      | wr_omega
      | (unfold smOutCost; rw [hSCg, hs0, hcl, hT]; push_cast; wr_omega)
      | simp

end MinorDecomp

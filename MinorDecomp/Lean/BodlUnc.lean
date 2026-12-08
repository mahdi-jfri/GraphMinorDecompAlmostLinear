module

public import MinorDecomp.Lean.BodlUncBags
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Korhonen's Lemma 5.7 as a program

Lemma 5.7 (`lem:matchinguncontract`): given a graph `G`, a matching `M` of
`G`, and a `k`-lean tree decomposition `𝒯` of `G / M`, compute in time `O(‖G‖ + ‖𝒯‖)` a
`(2k, k)`-unbreakable tree decomposition of `G` with adhesion size `≤ 2k - 2`.

`ucTD` gets the map `π` from `V(G)` onto `V(G / M)` as a list (vertex `v` goes to `pl[v]`) and
`𝒯` as `D.encode`. It builds the table of preimages (`ucInv`), writes the new bags (`ucBags`),
copies the tree edges, and clears its work area. It writes `(uncTD pl n D).encode`, which is
the decomposition of the paper (`uncTD_lift`). Its cost is `O(|V(G)| + |V(G / M)| + |D.encode|)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

lemma length_encPairs (ps : List (ℕ × ℕ)) : (encPairs ps).length = ps.length + ps.length + 1 := by
  induction ps with
  | nil => simp [encPairs]
  | cons p ps ih => simp [encPairs] at ih ⊢; wr_omega

lemma length_encLists (ls : List (List ℕ)) :
    (encLists ls).length = 1 + (ls.flatMap encList).length := by
  simp [encLists]; wr_omega

/-- The bags of a tree decomposition of `G'` hold vertices of `G'`. -/
lemma TreeDecomp.bags_lt {G' : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G') :
    ∀ b ∈ D.bags, ∀ y ∈ b, y < G'.n := by
  intro b hb y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  have hmem : y ∈ D.bag (⟨i, hi⟩ : Fin D.k) := by
    simp only [TreeDecomp.bag, List.mem_toFinset]
    rw [List.getD_eq_getElem _ _ hi]; exact hy
  exact hD.2.2.2.2.1 ⟨i, hi⟩ y hmem

lemma length_encode_uncTD_le (pl : List ℕ) (n : ℕ) (D : TreeDecomp) :
    (uncTD pl n D).encode.length ≤ 2 * D.encode.length := by
  have h := length_encLists_map_uncBag_le pl n D.bags
  have h2 := length_le_flatMap_encList D.bags
  simp only [TreeDecomp.encode, uncTD, List.length_append, length_encLists, length_encPairs]
  wr_omega

private lemma uc_split4 (W n' : ℕ) :
    Assn.list W (List.replicate (n' + n' + n' + 1) 0) =
      Assn.list W (List.replicate n' 0) * Assn.list (W + n') (List.replicate n' 0) *
        Assn.list (W + n' + n') (List.replicate n' 0) * Assn.list (W + n' + n' + n') [0] := by
  rw [List.replicate_add, List.replicate_add, List.replicate_add, Assn.list_append,
    Assn.list_append, Assn.list_append]
  simp [mul_assoc, Nat.add_assoc]

private lemma uc_join4 (W n' : ℕ) (l₁ l₂ l₃ : List ℕ) (v : ℕ) (h₁ : l₁.length = n')
    (h₂ : l₂.length = n') (h₃ : l₃.length = n') :
    Assn.list W l₁ * Assn.list (W + n') l₂ * Assn.list (W + n' + n') l₃ *
        Assn.list (W + n' + n' + n') [v] = Assn.list W (l₁ ++ l₂ ++ l₃ ++ [v]) := by
  rw [Assn.list_append, Assn.list_append, Assn.list_append]
  simp [h₁, h₂, h₃, mul_assoc, Nat.add_assoc]

/-- **Korhonen, Lemma 5.7.** Uncontract the matching in the tree decomposition at `dd`. -/
wram_def ucTD (inv bgs cp fl : ℕ) (pm, n, n', dd, W, ob) {
  c := W
  f1 := W + n'
  f2 := f1 + n'
  rv := f2 + n'
  z := inv(pm, n, c, f1, f2)
  K := mem[dd]
  q := bgs(c, f1, f2, dd, K, ob, rv)
  p := mem[rv]
  e := mem[dd + p]
  z := cp(dd + p, ob + q, e + e + 1)
  z := fl(W, n' + n' + n' + 1, 0)
  return q + e + e + 1
}

/-- The argument of `ucTD`: the graph `G`, the matching `M`, the graph `G' = G / M` with the map
`π = pl`, the integer `k`, the decomposition `D` of `G'`, and the size `L` of the output area. -/
structure UcTDArg where
  G : Graph
  M : Finset (ℕ × ℕ)
  G' : Graph
  pl : List ℕ
  k : ℕ
  D : TreeDecomp
  L : ℕ

/-- The spec of `ucTD` (Lemma 5.7). Pre: `M` is a matching of `G`, `G'` with `π = pl[·]` is
`G / M`, and `D` is a `k`-lean tree decomposition of `G'`, written at `dd`. Post: a
`(2k, k)`-unbreakable tree decomposition `D'` of `G` with adhesion `≤ 2(k - 1)` and
`|D'.encode| ≤ 2 |D.encode|` is written at `ob`; the result is `|D'.encode|`. -/
def ucTDSpec (w : ℕ) : Spec UcTDArg where
  pre := fun x args => ⨆ (pm : ℕ) (dd : ℕ) (W : ℕ) (ob : ℕ),
    ⌜args = [pm, x.G.n, x.G'.n, dd, W, ob] ∧ x.pl.length = x.G.n ∧ x.G.IsValid ∧
      x.G.IsMatching x.M ∧ x.G.IsContractMatching x.M x.G' (fun v => x.pl.getD v 0) ∧
      x.D.IsLean x.G' x.k ∧ 2 * x.D.encode.length ≤ x.L ∧ x.G.n + 1 < 2 ^ w ∧
      pm + x.G.n < 2 ^ w ∧ dd + x.D.encode.length < 2 ^ w ∧
      W + (x.G'.n + x.G'.n + x.G'.n + 1) < 2 ^ w ∧ ob + x.L < 2 ^ w⌝ *
    Assn.list pm x.pl * Assn.list dd x.D.encode *
      Assn.list W (List.replicate (x.G'.n + x.G'.n + x.G'.n + 1) 0) *
      Assn.list ob (List.replicate x.L 0)
  post := fun x args r => ⨆ (pm : ℕ) (dd : ℕ) (W : ℕ) (ob : ℕ),
    ⌜args = [pm, x.G.n, x.G'.n, dd, W, ob] ∧ r = (uncTD x.pl x.G.n x.D).encode.length ∧
      (uncTD x.pl x.G.n x.D).IsTreeDecomposition x.G ∧
      (uncTD x.pl x.G.n x.D).IsUnbreakable x.G (2 * x.k) x.k ∧
      (∀ s t : Fin (uncTD x.pl x.G.n x.D).k, (uncTD x.pl x.G.n x.D).tree.Adj s t →
        ((uncTD x.pl x.G.n x.D).bag s ∩ (uncTD x.pl x.G.n x.D).bag t).card ≤ 2 * (x.k - 1)) ∧
      (uncTD x.pl x.G.n x.D).encode.length ≤ 2 * x.D.encode.length⌝ *
    Assn.list pm x.pl * Assn.list dd x.D.encode *
      Assn.list W (List.replicate (x.G'.n + x.G'.n + x.G'.n + 1) 0) *
      Assn.list ob ((uncTD x.pl x.G.n x.D).encode ++
        List.replicate (x.L - (uncTD x.pl x.G.n x.D).encode.length) 0)

/-- The cost of `ucTD`: linear in `|V(G)|`, `|V(G / M)|` and the length of `D.encode`. -/
def ucTDCost (n n' X : ℕ) : ℕ := 60 * n + 42 * n' + 160 * X + 150

set_option maxHeartbeats 2000000 in
theorem ucTD_meets {w : ℕ} {p : Program} {f inv bgs cp fl : ℕ}
    (hp : p.procs[f]? = some (ucTD inv bgs cp fl))
    (hinv : Meets w p inv ((ucInvSpec w).withCost fun x _ => 60 * x.1.length + 20))
    (hbgs : Meets w p bgs ((ucBagsSpec w).withCost fun x _ => 120 * (encLists x.ls).length + 40))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((ucTDSpec w).withCost fun x _ =>
      ucTDCost x.G.n x.G'.n x.D.encode.length) := by
  sep_enter x with hpl hG hM hc hlean hL hn hpm hdd hW hob
  have hlift := uncTD_lift hG hM hc hlean
  have hlen := length_encode_uncTD_le x.pl x.G.n x.D
  have hplv : ∀ v ∈ x.pl, v < x.G'.n := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have := hc.2.1 i (hpl ▸ hi)
    simp only at this
    rwa [List.getD_eq_getElem _ _ hi] at this
  have hbl := TreeDecomp.bags_lt hlean.1
  have hEn : x.D.encode = encLists x.D.bags ++ encPairs x.D.treeEdges := rfl
  have hEl : x.D.encode.length = (encLists x.D.bags).length + (encPairs x.D.treeEdges).length := by
    rw [hEn, List.length_append]
  have hP := length_encPairs x.D.treeEdges
  have hB := length_encLists x.D.bags
  have hU := length_encLists_map_uncBag_le x.pl x.pl.length x.D.bags
  have hKf := length_le_flatMap_encList x.D.bags
  sep_apply uc_split4 W x.G'.n
  rw [hEn]
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step from ((x.pl, x.G'.n) : List ℕ × ℕ)
  have hK00 : 0 < (encLists x.D.bags ++ encPairs x.D.treeEdges).length := by
    simp [encLists]
  have hK0 : (encLists x.D.bags ++ encPairs x.D.treeEdges)[0] = x.D.bags.length := by
    simp [encLists]
  sep_step
  rw [hK0] at hK
  subst hK
  sep_step from (⟨x.pl, x.G'.n, x.D.bags, encPairs x.D.treeEdges, x.L, 0⟩ : UcBagsArg)
  sep_step
  simp only [List.getElem_cons_zero] at hp_1
  subst hp_1
  have hE0 : (encLists x.D.bags).length < (encLists x.D.bags ++ encPairs x.D.treeEdges).length := by
    simp [encPairs]
  have hE1 : (encLists x.D.bags ++ encPairs x.D.treeEdges)[(encLists x.D.bags).length] =
      x.D.treeEdges.length := by
    rw [List.getElem_append_right (by simp)]; simp [encPairs]
  sep_step
  rw [hE1] at he
  subst he
  subst hq
  rw [hpl]
  wr_set B' := encLists (x.D.bags.map (uncBag x.pl x.G.n)) with hB'
  have hB'l : B'.length + (encPairs x.D.treeEdges).length ≤ x.L := by
    have := length_encode_uncTD_le x.pl x.G.n x.D
    simp only [TreeDecomp.encode, uncTD, List.length_append] at this
    rw [hB']; wr_omega
  sep_apply (show Assn.list ob (B' ++ List.replicate (x.L - B'.length) 0) =
      Assn.list ob B' * Assn.list (ob + B'.length)
        (List.replicate (encPairs x.D.treeEdges).length 0) *
        Assn.list (ob + B'.length + (encPairs x.D.treeEdges).length)
          (List.replicate (x.L - B'.length - (encPairs x.D.treeEdges).length) 0) by
    rw [show x.L - B'.length = (encPairs x.D.treeEdges).length +
        (x.L - B'.length - (encPairs x.D.treeEdges).length) by wr_omega, List.replicate_add,
      Assn.list_append, Assn.list_append, List.length_replicate, mul_assoc,
      Nat.add_sub_cancel_left])
  sep_apply Assn.list_append dd (encLists x.D.bags) (encPairs x.D.treeEdges)
  sep_step from ((encPairs x.D.treeEdges, List.replicate (encPairs x.D.treeEdges).length 0) :
    List ℕ × List ℕ)
  have hj4 := uc_join4 W x.G'.n (ucCnt x.pl x.G'.n x.G.n) (ucF1 x.pl x.G'.n x.G.n)
    (ucF2 x.pl x.G'.n x.G.n) (encLists x.D.bags).length (length_ucCnt _ _ _) (length_ucF1 _ _ _)
    (length_ucF2 _ _ _)
  rw [← hf1, ← hf2, ← hrv] at hj4
  sep_apply hj4
  have hWl : (ucCnt x.pl x.G'.n x.G.n ++ ucF1 x.pl x.G'.n x.G.n ++ ucF2 x.pl x.G'.n x.G.n ++
      [(encLists x.D.bags).length]).length = x.G'.n + x.G'.n + x.G'.n + 1 := by
    simp [length_ucCnt, length_ucF1, length_ucF2]; wr_omega
  sep_step from ((ucCnt x.pl x.G'.n x.G.n ++ ucF1 x.pl x.G'.n x.G.n ++ ucF2 x.pl x.G'.n x.G.n ++
    [(encLists x.D.bags).length], 0) : List ℕ × ℕ)
  rw [hWl]
  sep_apply (Assn.list_append dd (encLists x.D.bags) (encPairs x.D.treeEdges)).symm
  have jo : Assn.list ob B' * Assn.list (ob + B'.length) (encPairs x.D.treeEdges) *
      Assn.list (ob + B'.length + (encPairs x.D.treeEdges).length)
        (List.replicate (x.L - B'.length - (encPairs x.D.treeEdges).length) 0) =
      Assn.list ob ((uncTD x.pl x.G.n x.D).encode ++
        List.replicate (x.L - (uncTD x.pl x.G.n x.D).encode.length) 0) := by
    rw [show (uncTD x.pl x.G.n x.D).encode = B' ++ encPairs x.D.treeEdges from rfl,
      List.append_assoc, Assn.list_append, Assn.list_append, List.length_append, Nat.sub_sub,
      mul_assoc]
  sep_apply jo
  rw [← hEn]
  have hr : (uncTD x.pl x.G.n x.D).encode.length = B'.length + (encPairs x.D.treeEdges).length := by
    rw [show (uncTD x.pl x.G.n x.D).encode = B' ++ encPairs x.D.treeEdges from rfl,
      List.length_append]
  sep_step
  all_goals first
    | exact hlift.1
    | exact hlift.2.1
    | exact hlift.2.2
    | (unfold ucTDCost; push_cast; wr_omega)

/-- The procedures of Lemma 5.7. -/
def ucMod : WordRAM.Module String :=
  ⟨[("ucInv", fun _ => ucInv),
    ("ucBag", fun _ => ucBag),
    ("ucBags", fun idx => ucBags (idx "ucBag")),
    ("ucTD", fun idx => ucTD (idx "ucInv") (idx "ucBags") (idx "copy") (idx "fill"))]⟩

theorem ucMod_noRand : ucMod.NoRand := by
  unfold ucMod
  wram_no_rand

/-- **Korhonen, Lemma 5.7**, in every program that places `ucMod` and `arrayMod`. -/
theorem ucMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (harr : arrayMod.Placed p idx)
    (hp : ucMod.Placed p idx) :
    Meets w p (idx "ucTD") ((ucTDSpec w).withCost fun x _ =>
      ucTDCost x.G.n x.G'.n x.D.encode.length) := by
  have hcp := copy_meets (w := w) (arrayMod_get harr (n := "copy") (by first | mem_step | simp [arrayMod]))
  have hfl := fill_meets (w := w) (arrayMod_get harr (n := "fill") (by first | mem_step | simp [arrayMod]))
  have hinv := ucInv_meets (w := w) (hp.get (n := "ucInv") (b := fun _ => ucInv) (by first | mem_step | simp [ucMod]))
  have hbg := ucBag_meets (w := w) (hp.get (n := "ucBag") (b := fun _ => ucBag) (by first | mem_step | simp [ucMod]))
  have hbgs := ucBags_meets
    (hp.get (n := "ucBags") (b := fun idx => ucBags (idx "ucBag")) (by first | mem_step | simp [ucMod])) hbg
  exact ucTD_meets
    (hp.get (n := "ucTD") (b := fun idx => ucTD (idx "ucInv") (idx "ucBags") (idx "copy")
      (idx "fill")) (by first | mem_step | simp [ucMod])) hinv hbgs hcp hfl

end MinorDecomp

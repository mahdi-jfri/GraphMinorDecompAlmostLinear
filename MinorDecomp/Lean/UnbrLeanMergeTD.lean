module

public import MinorDecomp.Lean.UnbrLeanMergeCopy
public import MinorDecomp.Lean.UnbrLeanStar
import MinorDecomp.Wram.FastArithHook

/-!
# The merged decomposition of Main Lemma 4.9, as a list

Main Lemma 4.9 takes the star decomposition `starTD r ls` of Lemma 15.12,
with root bag `r` and leaf bags `ls`, and replaces leaf `i` by a `k`-lean decomposition `Dᵢ` of the
graph `G ◁ (bag(xᵢ), (V(G) \ bag(xᵢ)) ∪ adh(xᵢ))`, whose vertex `u` is the vertex `φᵢ[u]` of `G`.
The decomposition `Dᵢ` is attached to the root at a node `rᵢ` whose bag holds the adhesion.

`mergeTD r Ls`, with `Ls[i] = (φᵢ, Dᵢ, rᵢ)`, is this decomposition written as lists, in the order
in which the program writes it: node `0` is the root, and the nodes of `Dᵢ` follow those of
`D₀, …, D_{i-1}`. `mergeTD_isLean` is Lemma 15.8 for it: it is a `k`-lean tree decomposition of
`G`. The proof gives the bijection to the nodes of `mergeBag`/`mergeAdj` and uses
`TreeDecomp.isLean_of_mergeShape`.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Offsets in a list of blocks -/

/-- The start of block `i`, when block `j` has length `ks[j]`. -/
def blkOff (ks : List ℕ) (i : ℕ) : ℕ := (ks.take i).sum

lemma blkOff_zero (ks : List ℕ) : blkOff ks 0 = 0 := by simp [blkOff]

lemma blkOff_cons_succ (a : ℕ) (ks : List ℕ) (i : ℕ) :
    blkOff (a :: ks) (i + 1) = a + blkOff ks i := by simp [blkOff]

lemma blkOff_succ {ks : List ℕ} {i : ℕ} (hi : i < ks.length) :
    blkOff ks (i + 1) = blkOff ks i + ks[i] := by
  unfold blkOff
  rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem hi]
  simp

lemma blkOff_mono (ks : List ℕ) {i j : ℕ} (h : i ≤ j) : blkOff ks i ≤ blkOff ks j := by
  unfold blkOff
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← List.take_append_drop i (ks.take (i + d)), List.sum_append, List.take_take,
    min_eq_left (by omega)]
  omega

lemma blkOff_le_sum (ks : List ℕ) (i : ℕ) : blkOff ks i ≤ ks.sum := by
  unfold blkOff
  conv_rhs => rw [← List.take_append_drop i ks]
  rw [List.sum_append]
  omega

lemma blkOff_add_le_sum {ks : List ℕ} {i : ℕ} (hi : i < ks.length) :
    blkOff ks i + ks[i] ≤ ks.sum := by
  rw [← blkOff_succ hi]; exact blkOff_le_sum ks _

/-- Two positions in the blocks are equal only in the same block at the same place. -/
lemma blkOff_inj {ks : List ℕ} {i j u a : ℕ} (hi : i < ks.length) (hj : j < ks.length)
    (hu : u < ks[i]) (ha : a < ks[j]) (h : blkOff ks i + u = blkOff ks j + a) : i = j ∧ u = a := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · have h1 := blkOff_succ hi
    have h2 := blkOff_mono ks (show i + 1 ≤ j by omega)
    omega
  · exact ⟨rfl, by omega⟩
  · have h1 := blkOff_succ hj
    have h2 := blkOff_mono ks (show j + 1 ≤ i by omega)
    omega

/-- Every position below the total length lies in some block. -/
lemma blkOff_surj : ∀ {ks : List ℕ} {j : ℕ}, j < ks.sum →
    ∃ i, ∃ hi : i < ks.length, blkOff ks i ≤ j ∧ j < blkOff ks i + ks[i]
  | [], j, h => by simp at h
  | a :: ks, j, h => by
    by_cases hja : j < a
    · exact ⟨0, by simp, by simp [blkOff_zero], by simpa [blkOff_zero] using hja⟩
    · have h' : j - a < ks.sum := by simp at h; omega
      obtain ⟨i, hi, h1, h2⟩ := blkOff_surj h'
      refine ⟨i + 1, by simpa using hi, ?_, ?_⟩
      · rw [blkOff_cons_succ]; omega
      · rw [blkOff_cons_succ, List.getElem_cons_succ]; omega

/-- The entry at a position of block `i` of a joined list is the entry of block `i`. -/
lemma getD_flatMap_blkOff {α β : Type*} (F : α → List β) (len : α → ℕ)
    (hF : ∀ a, (F a).length = len a) (d : β) :
    ∀ (xs : List α) (i : ℕ) (hi : i < xs.length) (u : ℕ), u < len xs[i] →
      (xs.flatMap F).getD (blkOff (xs.map len) i + u) d = (F xs[i]).getD u d
  | [], i, hi, _, _ => by simp at hi
  | x :: xs, 0, _, u, hu => by
    simp only [List.flatMap_cons, List.map_cons, blkOff_zero, Nat.zero_add, List.getElem_cons_zero]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hF]; simpa using hu),
      ← List.getD_eq_getElem?_getD]
  | x :: xs, i + 1, hi, u, hu => by
    simp only [List.flatMap_cons, List.map_cons, blkOff_cons_succ, List.getElem_cons_succ]
    rw [List.getD_eq_getElem?_getD, Nat.add_assoc, List.getElem?_append_right (by rw [hF]; omega),
      hF, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    exact getD_flatMap_blkOff F len hF d xs i (by simpa using hi) u (by simpa using hu)

/-! ## The merged decomposition -/

/-- The bags of `Dᵢ`, as vertices of `G`. -/
def mgBags (L : List ℕ × TreeDecomp × ℕ) : List (List ℕ) :=
  L.2.1.bags.map (List.map fun u => L.1.getD u 0)

@[simp] lemma length_mgBags (L : List ℕ × TreeDecomp × ℕ) : (mgBags L).length = L.2.1.k := by
  simp [mgBags, TreeDecomp.k]

/-- The tree edges of the merged decomposition, when the nodes of the first leaf start at `o`:
the edge from the root to `rᵢ`, then the edges of `Dᵢ` moved to the nodes of block `i`. -/
def mergeEdges : List (List ℕ × TreeDecomp × ℕ) → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | L :: Ls, o => ((0, o + L.2.2) :: L.2.1.treeEdges.map fun e => (o + e.1, o + e.2)) ++
      mergeEdges Ls (o + L.2.1.k)

/-- The sizes of the leaf decompositions. -/
def mgKs (Ls : List (List ℕ × TreeDecomp × ℕ)) : List ℕ := Ls.map fun L => L.2.1.k

@[simp] lemma length_mgKs (Ls : List (List ℕ × TreeDecomp × ℕ)) : (mgKs Ls).length = Ls.length :=
  by simp [mgKs]

@[simp] lemma getElem_mgKs (Ls : List (List ℕ × TreeDecomp × ℕ)) (i : ℕ) (hi : i < (mgKs Ls).length) :
    (mgKs Ls)[i] = (Ls[i]'(by simpa using hi)).2.1.k := by simp [mgKs]

lemma mem_mergeEdges : ∀ (Ls : List (List ℕ × TreeDecomp × ℕ)) (o : ℕ) (e : ℕ × ℕ),
    e ∈ mergeEdges Ls o ↔ ∃ i, ∃ hi : i < Ls.length,
      e = (0, o + blkOff (mgKs Ls) i + Ls[i].2.2) ∨
      ∃ e' ∈ Ls[i].2.1.treeEdges,
        e = (o + blkOff (mgKs Ls) i + e'.1, o + blkOff (mgKs Ls) i + e'.2)
  | [], o, e => by simp [mergeEdges]
  | L :: Ls, o, e => by
    simp only [mergeEdges, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
    rw [mem_mergeEdges Ls (o + L.2.1.k) e]
    constructor
    · rintro (rfl | ⟨e', he', rfl⟩ | ⟨i, hi, h⟩)
      · exact ⟨0, by simp, Or.inl (by simp [mgKs, blkOff_zero])⟩
      · exact ⟨0, by simp, Or.inr ⟨e', by simpa using he', by simp [mgKs, blkOff_zero]⟩⟩
      · refine ⟨i + 1, by simpa using hi, ?_⟩
        simp only [mgKs, List.map_cons, blkOff_cons_succ, List.getElem_cons_succ] at h ⊢
        rcases h with rfl | ⟨e', he', rfl⟩
        · exact Or.inl (by ext <;> simp; omega)
        · exact Or.inr ⟨e', he', by ext <;> simp <;> omega⟩
    · rintro ⟨i, hi, h⟩
      cases i with
      | zero =>
        simp only [mgKs, List.map_cons, blkOff_zero, List.getElem_cons_zero, Nat.add_zero] at h
        rcases h with rfl | ⟨e', he', rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨e', he', rfl⟩)
      | succ i =>
        refine Or.inr (Or.inr ⟨i, by simpa using hi, ?_⟩)
        simp only [mgKs, List.map_cons, blkOff_cons_succ, List.getElem_cons_succ] at h ⊢
        rcases h with rfl | ⟨e', he', rfl⟩
        · exact Or.inl (by ext <;> simp; omega)
        · exact Or.inr ⟨e', he', by ext <;> simp <;> omega⟩

/-- The decomposition: the root bag `r` at node `0`, then the bags of each `Dᵢ` mapped by `φᵢ`. -/
def mergeTD (r : List ℕ) (Ls : List (List ℕ × TreeDecomp × ℕ)) : TreeDecomp :=
  ⟨r :: Ls.flatMap mgBags, mergeEdges Ls 1⟩

lemma mergeTD_k (r : List ℕ) (Ls : List (List ℕ × TreeDecomp × ℕ)) :
    (mergeTD r Ls).k = 1 + (mgKs Ls).sum := by
  simp only [mergeTD, TreeDecomp.k, List.length_cons, List.length_flatMap, length_mgBags, mgKs]
  omega

lemma mergeTD_bag_zero (r : List ℕ) (Ls : List (List ℕ × TreeDecomp × ℕ)) :
    (mergeTD r Ls).bag 0 = r.toFinset := by
  simp [mergeTD, TreeDecomp.bag]

lemma mergeTD_bag_leaf (r : List ℕ) (Ls : List (List ℕ × TreeDecomp × ℕ)) {i : ℕ}
    (hi : i < Ls.length) {u : ℕ} (hu : u < Ls[i].2.1.k) :
    (mergeTD r Ls).bag (1 + blkOff (mgKs Ls) i + u) =
      (Ls[i].2.1.bag u).image fun v => Ls[i].1.getD v 0 := by
  classical
  have h := getD_flatMap_blkOff mgBags (fun L => L.2.1.k) length_mgBags [] Ls i hi u hu
  simp only [mergeTD, TreeDecomp.bag]
  rw [show 1 + blkOff (mgKs Ls) i + u = blkOff (mgKs Ls) i + u + 1 by omega, List.getD_cons_succ]
  rw [show mgKs Ls = Ls.map fun L => L.2.1.k from rfl, h]
  simp only [mgBags]
  have hu' : u < Ls[i].2.1.bags.length := hu
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hu',
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu']
  ext v; simp

/-- The edges of `mergeEdges` are well formed when those of each `Dᵢ` are and `rᵢ` is a node. -/
lemma mergeEdges_valid {Ls : List (List ℕ × TreeDecomp × ℕ)}
    (hE : ∀ i (hi : i < Ls.length), ∀ e ∈ Ls[i].2.1.treeEdges,
      e.1 < Ls[i].2.1.k ∧ e.2 < Ls[i].2.1.k ∧ e.1 ≠ e.2)
    (hr : ∀ i (hi : i < Ls.length), Ls[i].2.2 < Ls[i].2.1.k) (r : List ℕ) :
    ∀ e ∈ (mergeTD r Ls).treeEdges, e.1 < (mergeTD r Ls).k ∧ e.2 < (mergeTD r Ls).k ∧
      e.1 ≠ e.2 := by
  intro e he
  rw [mergeTD_k]
  change e ∈ mergeEdges Ls 1 at he
  rw [mem_mergeEdges] at he
  obtain ⟨i, hi, rfl | ⟨e', he', rfl⟩⟩ := he
  · have h1 := blkOff_add_le_sum (ks := mgKs Ls) (i := i) (by simpa using hi)
    have h2 := hr i hi
    simp only [getElem_mgKs] at h1
    refine ⟨by omega, by simp only; omega, by simp only; omega⟩
  · have h1 := blkOff_add_le_sum (ks := mgKs Ls) (i := i) (by simpa using hi)
    have h2 := hE i hi e' he'
    simp only [getElem_mgKs] at h1
    refine ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩

/-- The edges of `mergeEdges Ls o` touch only the root and the nodes from `o` on. -/
lemma mergeEdges_ge : ∀ (Ls : List (List ℕ × TreeDecomp × ℕ)) (o : ℕ) (e : ℕ × ℕ),
    e ∈ mergeEdges Ls o → o ≤ e.2 ∧ (e.1 = 0 ∨ o ≤ e.1)
  | [], o, e, he => by simp [mergeEdges] at he
  | L :: Ls, o, e, he => by
    simp only [mergeEdges, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at he
    rcases he with rfl | ⟨e', _, rfl⟩ | he
    · exact ⟨by simp, Or.inl rfl⟩
    · exact ⟨by simp, Or.inr (by simp)⟩
    · have := mergeEdges_ge Ls (o + L.2.1.k) e he
      omega

/-- No edge appears twice in `mergeEdges`, when this holds in each `Dᵢ`. -/
lemma mergeEdges_nodup : ∀ (Ls : List (List ℕ × TreeDecomp × ℕ)) (o : ℕ), 0 < o →
    (∀ i (hi : i < Ls.length), ∀ e ∈ Ls[i].2.1.treeEdges,
      e.1 < Ls[i].2.1.k ∧ e.2 < Ls[i].2.1.k ∧ e.1 ≠ e.2) →
    (∀ i (hi : i < Ls.length), (Ls[i].2.1.treeEdges.map fun e => s(e.1, e.2)).Nodup) →
    (∀ i (hi : i < Ls.length), Ls[i].2.2 < Ls[i].2.1.k) →
    ((mergeEdges Ls o).map fun e => s(e.1, e.2)).Nodup
  | [], _, _, _, _, _ => by simp [mergeEdges]
  | L :: Ls, o, ho, hE, hN, hr => by
    have hE0 := hE 0 (by simp)
    have hN0 := hN 0 (by simp)
    have hr0 := hr 0 (by simp)
    simp only [List.getElem_cons_zero] at hE0 hN0 hr0
    have hrest := mergeEdges_nodup Ls (o + L.2.1.k) (by omega)
      (fun i hi => by
        have := hE (i + 1) (by simpa using hi); simpa only [List.getElem_cons_succ] using this)
      (fun i hi => by
        have := hN (i + 1) (by simpa using hi); simpa only [List.getElem_cons_succ] using this)
      (fun i hi => by
        have := hr (i + 1) (by simpa using hi); simpa only [List.getElem_cons_succ] using this)
    simp only [mergeEdges, List.cons_append, List.map_cons, List.map_append, List.map_map]
    -- the edges of the block of `L`, as unordered pairs
    have hblk : ∀ x ∈ (L.2.1.treeEdges.map ((fun e : ℕ × ℕ => s(e.1, e.2)) ∘
        fun e => (o + e.1, o + e.2))), ∃ a b, x = s(a, b) ∧ o ≤ a ∧ a < o + L.2.1.k ∧
        o ≤ b ∧ b < o + L.2.1.k := by
      intro x hx
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
      have := hE0 e' he'
      exact ⟨o + e'.1, o + e'.2, rfl, by omega, by omega, by omega, by omega⟩
    have hrst : ∀ x ∈ (mergeEdges Ls (o + L.2.1.k)).map fun e => s(e.1, e.2),
        ∃ a b, x = s(a, b) ∧ o + L.2.1.k ≤ b ∧ (a = 0 ∨ o + L.2.1.k ≤ a) := by
      intro x hx
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
      exact ⟨e'.1, e'.2, rfl, mergeEdges_ge Ls _ e' he'⟩
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, ⟨?_, hrest, ?_⟩⟩
    · rw [List.mem_append]
      rintro (hx | hx)
      · obtain ⟨a, b, hx, ha, -, hb, -⟩ := hblk _ hx
        rcases Sym2.eq_iff.mp hx with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
      · obtain ⟨a, b, hx, hb, ha⟩ := hrst _ hx
        rcases Sym2.eq_iff.mp hx with ⟨-, h2⟩ | ⟨h1, h2⟩
        · omega
        · omega
    · have heq : L.2.1.treeEdges.map ((fun e : ℕ × ℕ => s(e.1, e.2)) ∘
          fun e => (o + e.1, o + e.2)) =
          (L.2.1.treeEdges.map fun e => s(e.1, e.2)).map (Sym2.map (o + ·)) := by
        rw [List.map_map]; rfl
      rw [heq]
      exact hN0.map (Sym2.map.injective (add_right_injective o))
    · intro x hx y hy hxy
      subst hxy
      obtain ⟨a, b, hx, ha, ha', hb, hb'⟩ := hblk _ hx
      obtain ⟨c, d, hy, hd, hc⟩ := hrst _ hy
      rw [hx] at hy
      rcases Sym2.eq_iff.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- **Korhonen, Lemma 15.8, for the merged decomposition as the program writes it.** Let `starTD r
ls` be big-star-`k`-lean, and for each leaf `i` let `Ls[i] = (φᵢ, Dᵢ, rᵢ)`, where `Dᵢ` is a `k`-lean
tree decomposition of the clique-cut graph `Gs i = G ◁ (bag(xᵢ), (V(G) \ bag(xᵢ)) ∪ adh(xᵢ))`
with vertex map `φᵢ`, and `rᵢ` is a node of `Dᵢ` whose bag holds the adhesion `bag(xᵢ) ∩ r`. Then
`mergeTD r Ls` is a `k`-lean tree decomposition of `G`. -/
theorem mergeTD_isLean {G : Graph} {s k : ℕ} (hs : k ≤ s) (hk : 1 ≤ k)
    (hunbr : G.IsUnbreakable s k) (hbig : (2 * s) ^ (k + 2) ≤ G.n) {r : List ℕ}
    {ls : List (List ℕ)} (hstar : (starTD r ls).IsBigStarLean G s k (starTD.root r ls))
    (Ls : List (List ℕ × TreeDecomp × ℕ)) (hL : Ls.length = ls.length) (Gs : ℕ → Graph)
    (hGs : ∀ i (hi : i < Ls.length), G.IsCliqueCutGraph (ls.getD i []).toFinset
      ((Finset.range G.n \ (ls.getD i []).toFinset) ∪ ((ls.getD i []).toFinset ∩ r.toFinset))
      (Gs i) (fun u => Ls[i].1.getD u 0))
    (hDs : ∀ i (hi : i < Ls.length), Ls[i].2.1.IsLean (Gs i) k)
    (hrs : ∀ i (hi : i < Ls.length), Ls[i].2.2 < Ls[i].2.1.k)
    (hadh : ∀ i (hi : i < Ls.length), (ls.getD i []).toFinset ∩ r.toFinset ⊆
      (Ls[i].2.1.bag Ls[i].2.2).image fun u => Ls[i].1.getD u 0) :
    (mergeTD r Ls).IsLean G k := by
  classical
  set D := starTD r ls with hDdef
  set t := starTD.root r ls with htdef
  have hDk : D.k = ls.length + 1 := starTD.k_eq
  -- the leaf `x` is block `x - 1`
  have hx : ∀ x : {x : Fin D.k // x ≠ t}, x.1.1 - 1 < Ls.length ∧ x.1.1 = x.1.1 - 1 + 1 := by
    intro x
    have h1 : x.1.1 ≠ 0 := fun h => x.2 (Fin.ext h)
    have h2 := x.1.2
    omega
  let Lx : {x : Fin D.k // x ≠ t} → List ℕ × TreeDecomp × ℕ := fun x => Ls[x.1.1 - 1]'(hx x).1
  let Gx := fun x : {x : Fin D.k // x ≠ t} => Gs (x.1.1 - 1)
  let φx := fun (x : {x : Fin D.k // x ≠ t}) (u : ℕ) => (Lx x).1.getD u 0
  let Dx := fun x : {x : Fin D.k // x ≠ t} => (Lx x).2.1
  let rx : ∀ x : {x : Fin D.k // x ≠ t}, Fin (Dx x).k := fun x => ⟨(Lx x).2.2, hrs _ (hx x).1⟩
  have hbx : ∀ x : {x : Fin D.k // x ≠ t}, D.bag x.1 = (ls.getD (x.1.1 - 1) []).toFinset := by
    intro x
    conv_lhs => rw [(hx x).2]
    exact starTD.bag_succ _
  have hbt : D.bag t = r.toFinset := starTD.bag_zero
  have hGx : ∀ x : {x : Fin D.k // x ≠ t}, G.IsCliqueCutGraph (D.bag x.1)
      ((Finset.range G.n \ D.bag x.1) ∪ (D.bag x.1 ∩ D.bag t)) (Gx x) (φx x) := fun x => by
    rw [hbx, hbt]; exact hGs _ (hx x).1
  have hDx : ∀ x : {x : Fin D.k // x ≠ t}, (Dx x).IsLean (Gx x) k := fun x => hDs _ (hx x).1
  have hrx : ∀ x : {x : Fin D.k // x ≠ t}, D.bag x.1 ∩ D.bag t ⊆
      ((Dx x).bag (rx x)).image (φx x) := fun x => by
    rw [hbx, hbt]; exact hadh _ (hx x).1
  have hEi : ∀ i (hi : i < Ls.length), ∀ e ∈ Ls[i].2.1.treeEdges,
      e.1 < Ls[i].2.1.k ∧ e.2 < Ls[i].2.1.k ∧ e.1 ≠ e.2 := fun i hi => (hDs i hi).1.1
  have hNi : ∀ i (hi : i < Ls.length), (Ls[i].2.1.treeEdges.map fun e => s(e.1, e.2)).Nodup :=
    fun i hi => (hDs i hi).1.2.1
  -- the positions of the nodes
  have hpos : ∀ x : {x : Fin D.k // x ≠ t}, ∀ u : Fin (Dx x).k,
      1 + blkOff (mgKs Ls) (x.1.1 - 1) + u.1 < (mergeTD r Ls).k := by
    intro x u
    rw [mergeTD_k]
    have h1 := blkOff_add_le_sum (ks := mgKs Ls) (i := x.1.1 - 1) (by simpa using (hx x).1)
    have hu : u.1 < (Ls[x.1.1 - 1]'(hx x).1).2.1.k := u.2
    simp only [getElem_mgKs] at h1
    omega
  have h0 : 0 < (mergeTD r Ls).k := by rw [mergeTD_k]; omega
  let f : MergeIdx D t Dx → Fin (mergeTD r Ls).k := fun z => match z with
    | none => ⟨0, h0⟩
    | some ⟨x, u⟩ => ⟨1 + blkOff (mgKs Ls) (x.1.1 - 1) + u.1, hpos x u⟩
  -- two leaf nodes at the same position are the same
  have hsame : ∀ (x₁ : {x : Fin D.k // x ≠ t}) (u₁ : ℕ) (hu₁ : u₁ < (Dx x₁).k) (i : ℕ)
      (hi : i < Ls.length) (a : ℕ) (ha : a < Ls[i].2.1.k),
      1 + blkOff (mgKs Ls) (x₁.1.1 - 1) + u₁ = 1 + blkOff (mgKs Ls) i + a →
      x₁.1.1 - 1 = i ∧ u₁ = a := by
    intro x₁ u₁ hu₁ i hi a ha h
    have hu₁' : u₁ < (Ls[x₁.1.1 - 1]'(hx x₁).1).2.1.k := hu₁
    exact blkOff_inj (ks := mgKs Ls) (by simpa using (hx x₁).1) (by simpa using hi)
      (by simpa using hu₁') (by simpa using ha) (by omega)
  have hxeq : ∀ x₁ x₂ : {x : Fin D.k // x ≠ t}, x₁.1.1 - 1 = x₂.1.1 - 1 → x₁ = x₂ := by
    intro x₁ x₂ h
    have h1 := (hx x₁).2
    have h2 := (hx x₂).2
    exact Subtype.ext (Fin.ext (by omega))
  have hf : Function.Bijective f := by
    constructor
    · rintro (_ | ⟨x₁, u₁⟩) (_ | ⟨x₂, u₂⟩) h <;> simp only [f, Fin.mk.injEq] at h
      · rfl
      · omega
      · omega
      · obtain ⟨hi, hu⟩ := hsame x₁ u₁.1 u₁.2 _ (hx x₂).1 u₂.1 u₂.2 h
        obtain rfl := hxeq x₁ x₂ hi
        obtain rfl : u₁ = u₂ := Fin.ext hu
        rfl
    · intro j
      by_cases hj : j.1 = 0
      · exact ⟨none, Fin.ext hj.symm⟩
      · have hj' : j.1 - 1 < (mgKs Ls).sum := by
          have := j.2; have := mergeTD_k r Ls; omega
        obtain ⟨i, hi, h1, h2⟩ := blkOff_surj hj'
        have hi' : i < Ls.length := by simpa using hi
        let x : {x : Fin D.k // x ≠ t} := ⟨⟨i + 1, by omega⟩, fun h => by
          have := congrArg Fin.val h; simp [htdef, starTD.root] at this⟩
        have hxi : x.1.1 - 1 = i := rfl
        have hu : j.1 - 1 - blkOff (mgKs Ls) i < (Dx x).k := by
          simp only [getElem_mgKs] at h2
          change _ < (Ls[i]'hi').2.1.k
          omega
        refine ⟨some ⟨x, ⟨j.1 - 1 - blkOff (mgKs Ls) i, hu⟩⟩, Fin.ext ?_⟩
        change 1 + blkOff (mgKs Ls) (x.1.1 - 1) + (j.1 - 1 - blkOff (mgKs Ls) i) = j.1
        rw [hxi]; omega
  have hbag : ∀ z, (mergeTD r Ls).bag (f z) = mergeBag D t Dx φx z := by
    rintro (_ | ⟨x, u⟩)
    · change (mergeTD r Ls).bag 0 = D.bag t
      rw [mergeTD_bag_zero, hbt]
    · change (mergeTD r Ls).bag (1 + blkOff (mgKs Ls) (x.1.1 - 1) + u.1) = ((Dx x).bag u).image (φx x)
      exact mergeTD_bag_leaf r Ls (hx x).1 u.2
  have hadj : ∀ z z', (mergeTD r Ls).tree.Adj (f z) (f z') ↔ mergeAdj D t Dx rx z z' := by
    rintro (_ | ⟨x₁, u₁⟩) (_ | ⟨x₂, u₂⟩)
    · exact ⟨fun h => h.1 rfl, fun h => h.elim⟩
    · change (_ ∧ ∃ e ∈ mergeEdges Ls 1, Joins e 0 (1 + blkOff (mgKs Ls) (x₂.1.1 - 1) + u₂.1)) ↔
        u₂ = rx x₂
      constructor
      · rintro ⟨-, e, he, hj⟩
        obtain ⟨i, hi, rfl | ⟨e', he', rfl⟩⟩ := (mem_mergeEdges Ls 1 e).mp he
        · rcases hj with ⟨-, h⟩ | ⟨h, -⟩
          · obtain ⟨hii, hu⟩ := hsame x₂ u₂.1 u₂.2 i hi _ (hrs i hi) (by simpa using h.symm)
            subst hii
            exact Fin.ext hu
          · simp only at h; omega
        · rcases hj with ⟨h, -⟩ | ⟨-, h⟩ <;> simp only at h <;> omega
      · intro h
        refine ⟨fun h' => by simp [f, Fin.ext_iff] at h'; omega, _,
          (mem_mergeEdges Ls 1 _).mpr ⟨x₂.1.1 - 1, (hx x₂).1, Or.inl rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
        rw [h]
    · change (_ ∧ ∃ e ∈ mergeEdges Ls 1, Joins e (1 + blkOff (mgKs Ls) (x₁.1.1 - 1) + u₁.1) 0) ↔
        u₁ = rx x₁
      constructor
      · rintro ⟨-, e, he, hj⟩
        obtain ⟨i, hi, rfl | ⟨e', he', rfl⟩⟩ := (mem_mergeEdges Ls 1 e).mp he
        · rcases hj with ⟨h, -⟩ | ⟨-, h⟩
          · simp only at h; omega
          · obtain ⟨hii, hu⟩ := hsame x₁ u₁.1 u₁.2 i hi _ (hrs i hi) (by simpa using h.symm)
            subst hii
            exact Fin.ext hu
        · rcases hj with ⟨-, h⟩ | ⟨h, -⟩ <;> simp only at h <;> omega
      · intro h
        refine ⟨fun h' => by simp [f, Fin.ext_iff] at h', _,
          (mem_mergeEdges Ls 1 _).mpr ⟨x₁.1.1 - 1, (hx x₁).1, Or.inl rfl⟩, Or.inr ⟨rfl, ?_⟩⟩
        rw [h]
    · change (_ ∧ ∃ e ∈ mergeEdges Ls 1, Joins e (1 + blkOff (mgKs Ls) (x₁.1.1 - 1) + u₁.1)
        (1 + blkOff (mgKs Ls) (x₂.1.1 - 1) + u₂.1)) ↔
        ∃ h : x₁ = x₂, (Dx x₂).tree.Adj (h ▸ u₁) u₂
      constructor
      · rintro ⟨hne, e, he, hj⟩
        obtain ⟨i, hi, rfl | ⟨e', he', rfl⟩⟩ := (mem_mergeEdges Ls 1 e).mp he
        · rcases hj with ⟨h, -⟩ | ⟨h, -⟩ <;> simp only at h <;> omega
        · have hv := hEi i hi e' he'
          have key : ∀ (a b : ℕ), a < Ls[i].2.1.k → b < Ls[i].2.1.k →
              1 + blkOff (mgKs Ls) i + a = 1 + blkOff (mgKs Ls) (x₁.1.1 - 1) + u₁.1 →
              1 + blkOff (mgKs Ls) i + b = 1 + blkOff (mgKs Ls) (x₂.1.1 - 1) + u₂.1 →
              (a, b) ∈ Ls[i].2.1.treeEdges ∨ (b, a) ∈ Ls[i].2.1.treeEdges →
              ∃ h : x₁ = x₂, (Dx x₂).tree.Adj (h ▸ u₁) u₂ := by
            intro a b ha hb h1 h2 hab
            obtain ⟨hi1, hu1⟩ := hsame x₁ u₁.1 u₁.2 i hi a ha h1.symm
            obtain ⟨hi2, hu2⟩ := hsame x₂ u₂.1 u₂.2 i hi b hb h2.symm
            obtain rfl := hxeq x₁ x₂ (hi1.trans hi2.symm)
            subst hi1
            refine ⟨rfl, fun h => hne (by have h' : u₁ = u₂ := h; rw [h']), ?_⟩
            rcases hab with hab | hab
            · exact ⟨(a, b), hab, Or.inl ⟨hu1.symm, hu2.symm⟩⟩
            · exact ⟨(b, a), hab, Or.inr ⟨hu2.symm, hu1.symm⟩⟩
          rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact key e'.1 e'.2 hv.1 hv.2.1 h1 h2 (Or.inl (by simpa using he'))
          · exact key e'.2 e'.1 hv.2.1 hv.1 h2 h1 (Or.inr (by simpa using he'))
      · rintro ⟨rfl, hne, e', he', hj⟩
        refine ⟨fun h => hne (Fin.ext ?_), _, (mem_mergeEdges Ls 1 _).mpr
          ⟨x₁.1.1 - 1, (hx x₁).1, Or.inr ⟨e', he', rfl⟩⟩, ?_⟩
        · have := congrArg Fin.val h
          change 1 + blkOff (mgKs Ls) (x₁.1.1 - 1) + u₁.1 =
            1 + blkOff (mgKs Ls) (x₁.1.1 - 1) + u₂.1 at this
          change u₁.1 = u₂.1
          omega
        · rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by simp only [f]; rw [h1], by simp only [f]; rw [h2]⟩
          · exact Or.inr ⟨by simp only [f]; rw [h1], by simp only [f]; rw [h2]⟩
  exact TreeDecomp.isLean_of_mergeShape hs hk hunbr hbig hstar Gx φx hGx Dx hDx rx hrx
    (mergeTD r Ls) (mergeEdges_valid hEi hrs r) (mergeEdges_nodup Ls 1 one_pos hEi hNi hrs) f hf
    hbag hadj

end MinorDecomp

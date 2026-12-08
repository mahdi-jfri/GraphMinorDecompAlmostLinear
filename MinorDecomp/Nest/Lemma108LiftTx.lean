module

public import MinorDecomp.Nest.Lemma108Derive
import MinorDecomp.Wram.FastArithHook

/-!
# Lifting child linkages, transactions and crosses to the parent

Part of the derivation of `DiskSplitHyp` from `Lemma108Statement` (Lemma 10.8).
A linkage of a child on its radial paths that is supported at the last child cycle extends by the
legs to a linkage of the parent on the parent radial paths (`Lemma108Out.lift_linkage`, from
`Lemma108Out.extend_paths` with nothing in the other child). Each parent path lies in the lift of
its child path (`Lemma108Out.liftPaths_sub`).

* A transaction of the child that agrees with its radial paths outside the last child cycle is such
  a linkage: its ends are ends of selected radial paths (`IsRays.site_of_coterminal`), and each
  selected radial ends at an end of the transaction, since its end is a society vertex outside the
  cycle. The lift is a transaction of the parent with the same crossings (`Lemma108Out.lift_tx`).
* A cross of the child is such a linkage on its four radial paths (`Lemma108Out.lift_cross`).
-/

namespace MinorDecomp

@[expose] public section

/-! ## Paths and lists -/

theorem Path.mem_append_verts_sub {P₁ P₂ : Path} {v : ℕ} (h : v ∈ (P₁.append P₂).verts) :
    v ∈ P₁.verts ∨ v ∈ P₂.verts := by
  rcases List.mem_append.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_of_mem_tail h)

/-- The vertices of a leg extension lie on the first leg, in the image, or on the second leg. -/
theorem mem_legExtend_verts {legs : ℕ → Path} {vEmb eEmb : ℕ → ℕ} {f : Path} {q : ℕ × ℕ}
    {v : ℕ} (h : v ∈ (legExtend legs vEmb eEmb f q).verts) :
    v ∈ (legs q.1).verts ∨ (∃ a ∈ f.verts, vEmb a = v) ∨ v ∈ (legs q.2).verts := by
  unfold legExtend at h
  rcases Path.mem_append_verts_sub h with h | h
  · rcases Path.mem_append_verts_sub h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (List.mem_map.mp h))
  · exact Or.inr (Or.inr (List.mem_reverse.mp h))

theorem mem_selectedRays_iff {K : ℕ} {P : Fin K → Path} {pairs : List (ℕ × ℕ)} {ρ : Path} :
    ρ ∈ selectedRays P pairs ↔
      ∃ q ∈ pairs, ∃ h : q.1 < K ∧ q.2 < K, ρ = P ⟨q.1, h.1⟩ ∨ ρ = P ⟨q.2, h.2⟩ := by
  simp only [selectedRays, List.mem_flatMap]
  constructor
  · rintro ⟨q, hq, hρ⟩
    split_ifs at hρ with h
    · exact ⟨q, hq, h, by simpa using hρ⟩
    · simp at hρ
  · rintro ⟨q, hq, h, hρ⟩
    refine ⟨q, hq, ?_⟩
    simp only [h, and_self, ↓reduceDIte]
    rcases hρ with hρ | hρ <;> simp [hρ]

/-- The ends of pairwise disjoint paths, each with two different ends, are all different. -/
theorem ends_nodup {L : List Path} (hne : ∀ P ∈ L, P.first ≠ P.last)
    (hdisj : ∀ i j : Fin L.length, i ≠ j → ∀ v ∈ L[i].verts, v ∉ L[j].verts)
    (hfirst : ∀ P ∈ L, P.first ∈ P.verts) (hlast : ∀ P ∈ L, P.last ∈ P.verts) :
    (L.flatMap fun P => [P.first, P.last]).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun P hP => by simpa using hne P hP, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hd := hdisj ⟨i, hi⟩ ⟨j, hj⟩ (fun h => by simp [Fin.ext_iff] at h; wr_omega)
  intro v hv hv'
  have hvi : v ∈ L[i].verts := by
    rcases List.mem_pair.mp hv with rfl | rfl
    · exact hfirst _ (List.getElem_mem _)
    · exact hlast _ (List.getElem_mem _)
  have hvj : v ∈ L[j].verts := by
    rcases List.mem_pair.mp hv' with rfl | rfl
    · exact hfirst _ (List.getElem_mem _)
    · exact hlast _ (List.getElem_mem _)
  exact hd v hvi hvj

/-- The radial paths selected by pairs that cover the indices `sel i` are the radial paths
`G (sel i)`. -/
theorem pairs_cover_iff {N m : ℕ} {α : Type*} (G : Fin N → α) {pairs : List (ℕ × ℕ)}
    (sel : Fin m → Fin N) (hix : ∀ n : ℕ, (∃ p ∈ pairs, n = p.1 ∨ n = p.2) ↔ ∃ i, n = (sel i).1)
    (ρ : α) :
    (∃ p ∈ pairs, ∃ h : p.1 < N ∧ p.2 < N, ρ = G ⟨p.1, h.1⟩ ∨ ρ = G ⟨p.2, h.2⟩) ↔
      ∃ i, ρ = G (sel i) := by
  constructor
  · rintro ⟨p, hp, h, hρ | hρ⟩
    · obtain ⟨i, hi⟩ := (hix p.1).mp ⟨p, hp, Or.inl rfl⟩
      exact ⟨i, hρ.trans (congrArg G (Fin.ext hi))⟩
    · obtain ⟨i, hi⟩ := (hix p.2).mp ⟨p, hp, Or.inr rfl⟩
      exact ⟨i, hρ.trans (congrArg G (Fin.ext hi))⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨p, hp, hpi⟩ := (hix (sel i).1).mpr ⟨i, rfl⟩
    have h1 : p.1 < N := by
      obtain ⟨j, hj⟩ := (hix p.1).mp ⟨p, hp, Or.inl rfl⟩
      rw [hj]; exact (sel j).2
    have h2 : p.2 < N := by
      obtain ⟨j, hj⟩ := (hix p.2).mp ⟨p, hp, Or.inr rfl⟩
      rw [hj]; exact (sel j).2
    refine ⟨p, hp, ⟨h1, h2⟩, ?_⟩
    rcases hpi with hpi | hpi
    · exact Or.inl (congrArg G (Fin.ext hpi))
    · exact Or.inr (congrArg G (Fin.ext hpi))

/-- A society vertex lies in the outer graph of every cycle. -/
theorem BankedCylinder.site_outer {S : Society} {t : ℕ} (cy : BankedCylinder S t) (i : Fin t)
    {v : ℕ} (hv : v ∈ S.sites) : v ∈ (cy.outerAt i).verts := by
  have hΓ := cy.T.fullTrace_isCycle cy.hR (cy.hN.grounded i) (cy.hN.avoids_center i)
  obtain ⟨-, -, -, -, -, -, hsitesO, -, -⟩ :=
    cy.T.inner_outer_partition cy.hR cy.hCyl cy.arcChoice hΓ (cy.hN.separates i)
  exact hsitesO v hv

namespace Lemma108Out

variable {B x : ℕ} {S : Society} {t : ℕ} {cyl : BankedCylinder S t} {ht : 2 ≤ t} {hx : 1 ≤ x}
  {u : ℕ} {π : Equiv.Perm (Fin u)} {M : ℕ} (out : Lemma108Out B x cyl ht hx π M)

/-! ## Child linkages -/

/-- The parent pairs of a list of pairs of child radial paths. -/
def liftPairs (c : Fin 2) (pairs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  pairs.map fun q => (gapIndex (out.pray c) q.1, gapIndex (out.pray c) q.2)

/-- The parent paths of a child linkage: each child path extended by the legs of its radial paths.
-/
def liftPaths (c : Fin 2) (pairs : List (ℕ × ℕ)) (L : List Path) : List Path :=
  List.zipWith (legExtend (legAt (out.legs c)) (out.emb c).vEmb (out.emb c).eEmb) L pairs

/-- A linkage of child `c` on its radial paths, supported at the last child cycle. -/
def ChildLinkage (c : Fin 2) (pairs : List (ℕ × ℕ)) (L : List Path) : Prop :=
  IsPartialMatching x pairs ∧
    RealizesMatching (out.Sc c).graph (out.cfl c) pairs L ∧
    (∀ j < pairs.length, ∀ v ∈ (L.getD j ⟨[], []⟩).inner, v ∉ (out.Sc c).sites) ∧
    IsSupportedAt L (selectedRays (out.cylc c).allRadials pairs)
      ((out.cylc c).closedInnerAt (lastIdx hx)) ((out.cylc c).C (lastIdx hx))

/-- **A child linkage lifts to a linkage of the parent**: this is
`extend_paths` with no paths in the other child. -/
theorem lift_linkage (c : Fin 2) {pairs : List (ℕ × ℕ)} {L : List Path}
    (h : out.ChildLinkage c pairs L) :
    IsRayLinkage S cyl.allRadials (out.liftPairs c pairs) (out.liftPaths c pairs L)
      (cyl.outerAt ⟨t - 2, by wr_omega⟩) := by
  classical
  have hnil : ∀ c' : Fin 2, IsPartialMatching x ([] : List (ℕ × ℕ)) ∧
      RealizesMatching (out.Sc c').graph
        (List.ofFn fun idx => ((out.cylc c').allRadials idx).first) [] [] ∧
      (∀ j < ([] : List (ℕ × ℕ)).length, ∀ v ∈ (([] : List Path).getD j ⟨[], []⟩).inner,
        v ∉ (out.Sc c').sites) ∧
      IsSupportedAt [] (selectedRays (out.cylc c').allRadials [])
        ((out.cylc c').closedInnerAt ⟨x - 1, by wr_omega⟩) ((out.cylc c').C ⟨x - 1, by wr_omega⟩) := by
    intro c'
    refine ⟨⟨by simp, by simp⟩, ⟨rfl, by simp, by simp⟩, by simp, ?_⟩
    simp [IsSupportedAt, selectedRays, unionPaths]
  have hE := out.extend_paths (fun c' => if c' = c then pairs else [])
    (fun c' => if c' = c then L else []) (fun c' => by
      by_cases hc : c' = c
      · subst hc
        simp only [↓reduceIte]
        exact h
      · simp only [hc, ↓reduceIte]
        exact hnil c')
  obtain rfl | rfl : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  all_goals
    simp only [liftPairs, liftPaths]
    delta Lemma108Out.pray
    simpa [List.ofFn_succ] using hE

theorem cfl_getD (c : Fin 2) (i : Fin x) : (out.cfl c).getD i.1 0 = out.cfirst c i := by
  simp [cfl]

theorem cfl_idxOf (c : Fin 2) (i : Fin x) : (out.cfl c).idxOf (out.cfirst c i) = i.1 := by
  have h := List.Nodup.idxOf_getElem (out.cfl_nodup c) i.1 (by simp [cfl])
  simpa [cfl] using h

theorem liftPaths_getD (c : Fin 2) {pairs : List (ℕ × ℕ)} {L : List Path}
    (hlen : L.length = pairs.length) (k : ℕ) (hk : k < pairs.length) :
    (out.liftPaths c pairs L).getD k ⟨[], []⟩ =
      legExtend (legAt (out.legs c)) (out.emb c).vEmb (out.emb c).eEmb (L[k]'(by wr_omega))
        pairs[k] := by
  unfold liftPaths
  rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_zipWith]

theorem liftPaths_length (c : Fin 2) {pairs : List (ℕ × ℕ)} {L : List Path}
    (hlen : L.length = pairs.length) : (out.liftPaths c pairs L).length = pairs.length := by
  simp [liftPaths, hlen]

/-- A vertex of a supported child linkage lies in the supported region. -/
theorem mem_suppV_of_supported (c : Fin 2) {pairs : List (ℕ × ℕ)} {L : List Path}
    (h : IsSupportedAt L (selectedRays (out.cylc c).allRadials pairs)
      ((out.cylc c).closedInnerAt (lastIdx hx)) ((out.cylc c).C (lastIdx hx)))
    {P : Path} (hP : P ∈ L) {a : ℕ} (ha : a ∈ P.verts) : a ∈ out.suppV c := by
  rcases h.1 a ⟨P, hP, ha⟩ with h1 | ⟨ρ', hρ', ha'⟩
  · exact Or.inl h1
  · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hρ'
    obtain ⟨q, -, hq, hρ⟩ := mem_selectedRays_iff.mp hρ
    rcases hρ with rfl | rfl
    · exact Or.inr ⟨_, ha'⟩
    · exact Or.inr ⟨_, ha'⟩

/-- The ends of a lifted path are the ends of the parent radial paths of its pair. -/
theorem liftPaths_ends (c : Fin 2) {pairs : List (ℕ × ℕ)} {L : List Path}
    (h : out.ChildLinkage c pairs L) (k : ℕ) (hk : k < pairs.length) :
    ∃ i j : Fin x, (pairs[k]).1 = i.1 ∧ (pairs[k]).2 = j.1 ∧
      (L.getD k ⟨[], []⟩).first = out.cfirst c i ∧ (L.getD k ⟨[], []⟩).last = out.cfirst c j ∧
      ((out.liftPaths c pairs L).getD k ⟨[], []⟩).first = out.pfirst c i ∧
      ((out.liftPaths c pairs L).getD k ⟨[], []⟩).last = out.pfirst c j := by
  have h' := h
  obtain ⟨hpm, hrm, -, -⟩ := h
  have hlen := hrm.1
  obtain ⟨hpath, hfirst, hlast, -⟩ := hrm.2.1 k hk
  obtain ⟨h1, h2, -⟩ := hpm.1 _ (List.getElem_mem hk)
  refine ⟨⟨_, h1⟩, ⟨_, h2⟩, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hfirst]; exact out.cfl_getD c ⟨_, h1⟩
  · rw [hlast]; exact out.cfl_getD c ⟨_, h2⟩
  · have hL := (out.lift_linkage c h').2.1.2.1 k (by simp [liftPairs]; exact hk)
    rw [hL.2.1]
    simp [liftPairs, gapIndex, h1, pfirst]
  · have hL := (out.lift_linkage c h').2.1.2.1 k (by simp [liftPairs]; exact hk)
    rw [hL.2.2.1]
    simp [liftPairs, gapIndex, h2, pfirst]

theorem mem_selectedRays_liftPairs (c : Fin 2) {pairs : List (ℕ × ℕ)}
    (hp : ∀ p ∈ pairs, p.1 < x ∧ p.2 < x) {ρ : Path} :
    ρ ∈ selectedRays cyl.allRadials (out.liftPairs c pairs) ↔
      ∃ p ∈ pairs, ∃ h : p.1 < x ∧ p.2 < x,
        ρ = cyl.allRadials (out.pray c ⟨p.1, h.1⟩) ∨
          ρ = cyl.allRadials (out.pray c ⟨p.2, h.2⟩) := by
  rw [mem_selectedRays_iff]
  constructor
  · rintro ⟨p', hp', h', hρ⟩
    obtain ⟨p, hp0, rfl⟩ := List.mem_map.mp hp'
    have h := hp p hp0
    refine ⟨p, hp0, h, ?_⟩
    simpa only [gapIndex, h.1, h.2, ↓reduceDIte, Fin.eta] using hρ
  · rintro ⟨p, hp0, h, hρ⟩
    have e1 : gapIndex (out.pray c) p.1 = (out.pray c ⟨p.1, h.1⟩).1 := by
      simp only [gapIndex, h.1, ↓reduceDIte]
    have e2 : gapIndex (out.pray c) p.2 = (out.pray c ⟨p.2, h.2⟩).1 := by
      simp only [gapIndex, h.2, ↓reduceDIte]
    refine ⟨_, List.mem_map_of_mem hp0, ⟨by simp only [e1]; exact (out.pray c _).2,
      by simp only [e2]; exact (out.pray c _).2⟩, ?_⟩
    simpa only [e1, e2, Fin.eta] using hρ

/-- **Each lifted path lies in the lift of its child path.** -/
theorem liftPaths_sub (c : Fin 2) {pairs : List (ℕ × ℕ)} {L : List Path}
    (h : out.ChildLinkage c pairs L) (k : ℕ) (hk : k < pairs.length) :
    {v | v ∈ ((out.liftPaths c pairs L).getD k ⟨[], []⟩).verts} ⊆
      out.liftV c {w | w ∈ (L.getD k ⟨[], []⟩).verts} := by
  obtain ⟨i, j, hi, hj, hfi, hlj, -, -⟩ := out.liftPaths_ends c h k hk
  have hlen := h.2.1.1
  have hkL : k < L.length := by wr_omega
  have hpath := (h.2.1.2.1 k hk).1
  rw [List.getD_eq_getElem _ _ hkL] at hfi hlj hpath ⊢
  rw [out.liftPaths_getD c hlen k hk]
  intro v hv
  rcases mem_legExtend_verts hv with h1 | ⟨a, ha, rfl⟩ | h3
  · rw [hi] at h1
    simp only [legAt, i.2, ↓reduceDIte, Fin.eta] at h1
    exact Or.inr ⟨i, by rw [← hfi]; exact Path.first_mem_verts hpath.1, h1⟩
  · exact Or.inl ⟨a, ⟨ha, out.mem_suppV_of_supported c h.2.2.2 (List.getElem_mem _) ha⟩, rfl⟩
  · rw [hj] at h3
    simp only [legAt, j.2, ↓reduceDIte, Fin.eta] at h3
    exact Or.inr ⟨j, by rw [← hlj]; exact Path.last_mem_verts hpath.1, h3⟩

/-! ## Transactions -/

/-- The pairs of child radial paths of a family of child paths: the positions of their ends among
the ends of the child radial paths. -/
def endPairs (c : Fin 2) (L : List Path) : List (ℕ × ℕ) :=
  L.map fun P => ((out.cfl c).idxOf P.first, (out.cfl c).idxOf P.last)

/-- **A transaction of a child on some of its radial paths is a supported child linkage.** Its ends
are ends of selected radial paths (`IsRays.site_of_coterminal`), and the end of each selected radial
path is a society vertex outside the last cycle, so it lies on the transaction, at an end. -/
theorem tx_childLinkage (hx2 : 2 ≤ x) (c : Fin 2) {L : List Path} {m : ℕ} (sel : Fin m → Fin x)
    (htx : (Transaction.mk L).IsTransaction (out.Sc c))
    (hcot : IsCoterminal L (List.ofFn fun i : Fin m => (out.cylc c).allRadials (sel i))
      ((out.cylc c).outerAt ⟨x - 1, by wr_omega⟩)) :
    out.ChildLinkage c (out.endPairs c L) L ∧
      ∀ n : ℕ, (∃ p ∈ out.endPairs c L, n = p.1 ∨ n = p.2) ↔ ∃ i, n = (sel i).1 := by
  classical
  obtain ⟨hLp, hLdisj, A, B', hA, hB, hAB, hsp⟩ := htx
  have hLp' : ∀ P ∈ L, P.IsPathIn (out.Sc c).graph {v | v < (out.Sc c).graph.n}
      {j | j < (out.Sc c).graph.m} ∧ ∀ v ∈ P.inner, v ∉ (out.Sc c).sites := hLp
  have hsp' : ∀ P ∈ L, (P.first ∈ A ∧ P.last ∈ B') ∨ (P.first ∈ B' ∧ P.last ∈ A) := hsp
  have hfs : ∀ P ∈ L, P.first ∈ (out.Sc c).sites := fun P hP => by
    rcases hsp' P hP with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hA.mem_sites h1
    · exact hB.mem_sites h1
  have hls : ∀ P ∈ L, P.last ∈ (out.Sc c).sites := fun P hP => by
    rcases hsp' P hP with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact hB.mem_sites h2
    · exact hA.mem_sites h2
  have hne : ∀ P ∈ L, P.first ≠ P.last := fun P hP he => by
    rcases hsp' P hP with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Set.disjoint_left.mp hAB h1 (he ▸ h2)
    · exact Set.disjoint_left.mp hAB (he ▸ h2) h1
  have hrs : ∀ ρ ∈ (List.ofFn fun i : Fin m => (out.cylc c).allRadials (sel i)),
      ∃ k, ρ = (out.cylc c).allRadials k := by
    intro ρ hρ
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hρ
    exact ⟨sel i, rfl⟩
  -- Each end is the end of a selected radial path.
  have hend : ∀ P ∈ L, ∀ v, v = P.first ∨ v = P.last →
      ∃ i, v = out.cfirst c (sel i) ∧ (out.cfl c).idxOf v = (sel i).1 := by
    intro P hP v hv
    have hsite : v ∈ (out.Sc c).sites := by
      rcases hv with rfl | rfl
      exacts [hfs P hP, hls P hP]
    have hvP : v ∈ P.verts := by
      rcases hv with rfl | rfl
      exacts [Path.first_mem_verts (hLp' P hP).1.1, Path.last_mem_verts (hLp' P hP).1.1]
    obtain ⟨k, hk, hvk⟩ := (out.cylc c).isRays.site_of_coterminal (out.cylc c).hCyl hx2 hcot
      hrs hsite ⟨P, hP, hvP⟩
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hk
    have hv' : v = out.cfirst c (sel i) := hvk.trans (congrArg Path.first hi.symm)
    exact ⟨i, hv', by rw [hv']; exact out.cfl_idxOf c _⟩
  -- The pairs cover exactly the selected radial paths.
  have hix : ∀ n : ℕ, (∃ p ∈ out.endPairs c L, n = p.1 ∨ n = p.2) ↔ ∃ i, n = (sel i).1 := by
    intro n
    constructor
    · rintro ⟨p, hp, hn⟩
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hp
      rcases hn with rfl | rfl
      · obtain ⟨i, -, hi⟩ := hend P hP _ (Or.inl rfl)
        exact ⟨i, hi⟩
      · obtain ⟨i, -, hi⟩ := hend P hP _ (Or.inr rfl)
        exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      have hsite : out.cfirst c (sel i) ∈ (out.Sc c).sites :=
        (out.cfl_order c).subset _ (out.cfirst_mem c _)
      have hO := (out.cylc c).site_outer ⟨x - 1, by wr_omega⟩ hsite
      have hR : out.cfirst c (sel i) ∈
          (unionPaths (List.ofFn fun i : Fin m => (out.cylc c).allRadials (sel i))).verts :=
        ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, Path.first_mem_verts (out.crad_path c _).1⟩
      have hmem : out.cfirst c (sel i) ∈
          (unionPaths (List.ofFn fun i : Fin m => (out.cylc c).allRadials (sel i))).verts ∩
            ((out.cylc c).outerAt ⟨x - 1, by wr_omega⟩).verts := ⟨hR, hO⟩
      rw [← hcot.1] at hmem
      obtain ⟨P, hP, hvP⟩ := hmem.1
      have hv : out.cfirst c (sel i) = P.first ∨ out.cfirst c (sel i) = P.last := by
        rcases Path.mem_verts_cases hvP with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd hsite ((hLp' P hP).2 _ h)
      refine ⟨_, List.mem_map_of_mem hP, ?_⟩
      rcases hv with hv | hv
      · left; rw [← hv]; exact (out.cfl_idxOf c _).symm
      · right; rw [← hv]; exact (out.cfl_idxOf c _).symm
  have hlt : ∀ p ∈ out.endPairs c L, p.1 < x ∧ p.2 < x := by
    intro p hp
    obtain ⟨i, hi⟩ := (hix p.1).mp ⟨p, hp, Or.inl rfl⟩
    obtain ⟨j, hj⟩ := (hix p.2).mp ⟨p, hp, Or.inr rfl⟩
    exact ⟨hi ▸ (sel i).2, hj ▸ (sel j).2⟩
  have hPM : IsPartialMatching x (out.endPairs c L) := by
    refine ⟨fun p hp => ?_, ?_⟩
    · refine ⟨(hlt p hp).1, (hlt p hp).2, ?_⟩
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hp
      obtain ⟨i, hi, hi'⟩ := hend P hP _ (Or.inl rfl)
      obtain ⟨j, hj, hj'⟩ := hend P hP _ (Or.inr rfl)
      dsimp only
      rw [hi', hj']
      intro he
      exact hne P hP (by rw [hi, hj, show sel i = sel j from Fin.ext he])
    · have e : ((out.endPairs c L).flatMap fun p => [p.1, p.2]) =
          (L.flatMap fun P => [P.first, P.last]).map (out.cfl c).idxOf := by
        simp [endPairs, List.flatMap_map, List.map_flatMap]
      rw [e]
      refine List.Nodup.map_on ?_ (ends_nodup hne hLdisj
        (fun P hP => Path.first_mem_verts (hLp' P hP).1.1)
        (fun P hP => Path.last_mem_verts (hLp' P hP).1.1))
      intro a ha b hb hab
      obtain ⟨P, hP, ha'⟩ := List.mem_flatMap.mp ha
      obtain ⟨i, hi, -⟩ := hend P hP a (List.mem_pair.mp ha')
      rw [hi] at hab ⊢
      exact ((List.idxOf_inj (out.cfirst_mem c _)).mp hab)
  have hRM : RealizesMatching (out.Sc c).graph (out.cfl c) (out.endPairs c L) L := by
    refine ⟨by simp [endPairs], fun k hk => ?_, ?_⟩
    · have hkL : k < L.length := by simpa [endPairs] using hk
      dsimp only
      simp only [endPairs, List.getElem_map, List.getD_eq_getElem _ _ hkL]
      have hP := List.getElem_mem hkL
      obtain ⟨i, hi, hi'⟩ := hend _ hP _ (Or.inl rfl)
      obtain ⟨j, hj, hj'⟩ := hend _ hP _ (Or.inr rfl)
      refine ⟨(hLp' _ hP).1, ?_, ?_, fun w hw hwX => (hLp' _ hP).2 w hw
        ((out.cfl_order c).subset _ hwX)⟩
      · rw [hi', hi]; exact (out.cfl_getD c _).symm
      · rw [hj', hj]; exact (out.cfl_getD c _).symm
    · intro k₁ hk₁ k₂ hk₂ hk
      have h1 : k₁ < L.length := by simpa [endPairs] using hk₁
      have h2 : k₂ < L.length := by simpa [endPairs] using hk₂
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, Set.disjoint_left]
      exact fun v hv => hLdisj ⟨k₁, h1⟩ ⟨k₂, h2⟩ (fun h => hk (by simpa using h)) v hv
  have hin : ∀ j < (out.endPairs c L).length, ∀ v ∈ (L.getD j ⟨[], []⟩).inner,
      v ∉ (out.Sc c).sites := by
    intro k hk v hv
    have hkL : k < L.length := by simpa [endPairs] using hk
    rw [List.getD_eq_getElem _ _ hkL] at hv
    exact (hLp' _ (List.getElem_mem hkL)).2 v hv
  refine ⟨⟨hPM, hRM, hin, ?_⟩, hix⟩
  -- Support at the last cycle, from the agreement outside it.
  have hcot' : IsCoterminal L (selectedRays (out.cylc c).allRadials (out.endPairs c L))
      ((out.cylc c).outerAt ⟨x - 1, by wr_omega⟩) := by
    unfold IsCoterminal
    rw [unionPaths_congr (l₁ := selectedRays (out.cylc c).allRadials (out.endPairs c L))
      (l₂ := List.ofFn fun i : Fin m => (out.cylc c).allRadials (sel i))
      (fun ρ => by
        rw [mem_selectedRays_iff, List.mem_ofFn,
          pairs_cover_iff (out.cylc c).allRadials sel hix ρ]
        exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩)]
    exact hcot
  exact TracedMap.IsRayLinkage.supported (out.cylc c).hCyl (out.cylc c).isRays
    (i := ⟨x - 1, by wr_omega⟩) (k := lastIdx hx) ⟨hPM, hRM, hin, hcot'⟩ le_rfl

/-- **A transaction of a child lifts to a transaction of the parent with the same crossings**. Its
paths lie in the lifts of the child paths, and it agrees outside `O_{t-1}` with the parent radial
paths of the selected child radial paths. -/
theorem lift_tx (hS : S.sites.Nodup) (hx2 : 2 ≤ x) (c : Fin 2) (q : ℕ) (Q₁ Q₂ : Fin q → Path)
    (sel : Fin (4 * q) → Fin x)
    (htx : (Transaction.mk (List.ofFn Q₁ ++ List.ofFn Q₂)).IsTransaction (out.Sc c))
    (hcr : ∀ j : Fin q, Crosses (out.Sc c).sites (Q₁ j).first (Q₁ j).last (Q₂ j).first
      (Q₂ j).last)
    (hcot : IsCoterminal (List.ofFn Q₁ ++ List.ofFn Q₂)
      (List.ofFn fun i : Fin (4 * q) => (out.cylc c).allRadials (sel i))
      ((out.cylc c).outerAt ⟨x - 1, by wr_omega⟩)) :
    ∃ (Q₁' Q₂' : Fin q → Path),
      (Transaction.mk (List.ofFn Q₁' ++ List.ofFn Q₂')).IsTransaction S ∧
      (∀ j : Fin q, {v | v ∈ (Q₁' j).verts} ⊆ out.liftV c {v | v ∈ (Q₁ j).verts} ∧
        {v | v ∈ (Q₂' j).verts} ⊆ out.liftV c {v | v ∈ (Q₂ j).verts}) ∧
      (∀ j : Fin q, Crosses S.sites (Q₁' j).first (Q₁' j).last (Q₂' j).first (Q₂' j).last) ∧
      IsCoterminal (List.ofFn Q₁' ++ List.ofFn Q₂')
        (List.ofFn fun i : Fin (4 * q) => cyl.allRadials (out.pray c (sel i)))
        (cyl.outerAt ⟨t - 2, by wr_omega⟩) := by
  classical
  have htx0 := htx
  obtain ⟨-, -, A, B', hA, hB, hAB, hsp⟩ := htx0
  wr_set L := List.ofFn Q₁ ++ List.ofFn Q₂ with hL
  have hsp' : ∀ P ∈ L, (P.first ∈ A ∧ P.last ∈ B') ∨ (P.first ∈ B' ∧ P.last ∈ A) := hsp
  have hLlen : L.length = q + q := by simp [hL]
  obtain ⟨hCL, hix⟩ := out.tx_childLinkage hx2 c sel htx hcot
  wr_set pairs := out.endPairs c L with hpairs
  have hplen : pairs.length = q + q := by simp [hpairs, endPairs, hLlen]
  have hRL := out.lift_linkage c hCL
  wr_set L' := out.liftPaths c pairs L with hL'
  have hL'len : L'.length = q + q := by rw [hL', out.liftPaths_length c hCL.2.1.1, hplen]
  have hlp : (out.liftPairs c pairs).length = q + q := by simp [liftPairs, hplen]
  have hQ₁ : ∀ j : Fin q, L.getD j.1 ⟨[], []⟩ = Q₁ j := by
    intro j
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    simp only [hL]
    rw [List.getElem_append_left (by simp), List.getElem_ofFn]
  have hQ₂ : ∀ j : Fin q, L.getD (q + j.1) ⟨[], []⟩ = Q₂ j := by
    intro j
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    simp only [hL]
    rw [List.getElem_append_right (by simp), List.getElem_ofFn]
    congr 1
    ext
    simp
  have hL'eq : ((List.ofFn fun j : Fin q => L'.getD j.1 ⟨[], []⟩) ++
      List.ofFn fun j : Fin q => L'.getD (q + j.1) ⟨[], []⟩) = L' := by
    apply List.ext_getElem (by simp [hL'len])
    intro n h1 h2
    by_cases hn : n < q
    · rw [List.getElem_append_left (by simpa using hn), List.getElem_ofFn,
        List.getD_eq_getElem _ _ h2]
    · rw [List.getElem_append_right (by simpa using hn), List.getElem_ofFn,
        List.getD_eq_getElem _ _ (by simp at h1; wr_omega)]
      congr 1
      simp at h1 ⊢
      wr_omega
  refine ⟨fun j => L'.getD j.1 ⟨[], []⟩, fun j => L'.getD (q + j.1) ⟨[], []⟩, ?_⟩
  rw [hL'eq]
  have hpl : (Transaction.mk L').paths.length = q + q := hL'len
  have hends := fun k hk => out.liftPaths_ends c hCL k hk
  obtain ⟨-, hrm', hin', hcot'⟩ := hRL
  refine ⟨⟨fun P hP => ?_, ?_, ?_⟩, fun j => ⟨?_, ?_⟩, fun j => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hP
    have hk' : k < (out.liftPairs c pairs).length := by wr_omega
    have h1 := (hrm'.2.1 k hk').1
    rw [List.getD_eq_getElem _ _ hk] at h1
    refine ⟨h1, fun v hv => ?_⟩
    exact hin' k hk' v (by rw [List.getD_eq_getElem _ _ hk]; exact hv)
  · intro i j hij v hvi hvj
    have hi : i.1 < (out.liftPairs c pairs).length := by have := i.2; simp at this; wr_omega
    have hj : j.1 < (out.liftPairs c pairs).length := by have := j.2; simp at this; wr_omega
    have h := hrm'.2.2 i.1 hi j.1 hj (fun h => hij (Fin.ext h))
    rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] at h
    exact Set.disjoint_left.mp h hvi hvj
  · let Send : Finset ℕ := (L.flatMap fun P => [P.first, P.last]).toFinset
    have hmemS : ∀ k (hk : k < L.length), ∀ v, v = L[k].first ∨ v = L[k].last → v ∈ Send :=
      fun k hk v hv => List.mem_toFinset.mpr
        (List.mem_flatMap.mpr ⟨_, List.getElem_mem hk, List.mem_pair.mpr hv⟩)
    have hSend : ∀ v ∈ Send, v ∈ A ∨ v ∈ B' := by
      intro v hv
      obtain ⟨P, hP, hv'⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
      rcases List.mem_pair.mp hv' with rfl | rfl <;>
        rcases hsp' P hP with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr h1
      · exact Or.inr h2
      · exact Or.inl h2
    have hendc : ∀ v ∈ Send, v ∈ out.cfl c := by
      intro v hv
      obtain ⟨P, hP, hv'⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hP
      obtain ⟨i, j, -, -, hfi, hlj, -, -⟩ := hends k (by wr_omega)
      rw [List.getD_eq_getElem _ _ hk] at hfi hlj
      rcases List.mem_pair.mp hv' with rfl | rfl
      · rw [hfi]; exact out.cfirst_mem c i
      · rw [hlj]; exact out.cfirst_mem c j
    obtain ⟨as, bs, hab, has, hbs⟩ :=
      exists_cyclicSublist_of_disjoint_segments (out.valid c).2.1 hA hB hAB Send hSend
    have hab' : CyclicSublist (as ++ bs) (out.cfl c) :=
      CyclicSublist.of_subset (out.valid c).2.1 hab (out.cfl_order c) (fun y hy => by
        rcases List.mem_append.mp hy with hy | hy
        · exact hendc y ((has y).mp hy).1
        · exact hendc y ((hbs y).mp hy).1)
    obtain ⟨A', B'', hA', hB'', hAB', hasA, hbsB⟩ := out.seg_transfer hS c hab'
    refine ⟨A', B'', hA', hB'', hAB', fun P hP => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hP
    have hkL : k < L.length := by wr_omega
    obtain ⟨i, j, -, -, hfi, hlj, hfi', hlj'⟩ := hends k (by wr_omega)
    rw [List.getD_eq_getElem _ _ hk] at hfi' hlj'
    rw [List.getD_eq_getElem _ _ hkL] at hfi hlj
    rw [hfi', hlj', ← out.phi_cfirst c i, ← out.phi_cfirst c j, ← hfi, ← hlj]
    rcases hsp' _ (List.getElem_mem hkL) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hasA _ ((has _).mpr ⟨hmemS k hkL _ (Or.inl rfl), h1⟩),
        hbsB _ ((hbs _).mpr ⟨hmemS k hkL _ (Or.inr rfl), h2⟩)⟩
    · exact Or.inr ⟨hbsB _ ((hbs _).mpr ⟨hmemS k hkL _ (Or.inl rfl), h1⟩),
        hasA _ ((has _).mpr ⟨hmemS k hkL _ (Or.inr rfl), h2⟩)⟩
  · have h := out.liftPaths_sub c hCL j.1 (by wr_omega)
    rwa [hQ₁ j] at h
  · have h := out.liftPaths_sub c hCL (q + j.1) (by wr_omega)
    rwa [hQ₂ j] at h
  · obtain ⟨i₁, j₁, he1, he2, hf1, hl1, hf1', hl1'⟩ := hends j.1 (by wr_omega)
    obtain ⟨i₂, j₂, -, -, hf2, hl2, hf2', hl2'⟩ := hends (q + j.1) (by wr_omega)
    rw [hQ₁ j] at hf1 hl1
    rw [hQ₂ j] at hf2 hl2
    dsimp only
    rw [hf1', hl1', hf2', hl2']
    have hij : i₁ ≠ j₁ := fun h =>
      (hCL.1.1 _ (List.getElem_mem (by wr_omega : j.1 < pairs.length))).2.2 (by rw [he1, he2, h])
    refine (out.cross_transfer hS c i₁ j₁ i₂ j₂ hij).mp ?_
    rw [← hf1, ← hl1, ← hf2, ← hl2]
    exact hcr j
  · unfold IsCoterminal at hcot' ⊢
    rwa [unionPaths_congr (l₁ := selectedRays cyl.allRadials (out.liftPairs c pairs))
      (l₂ := List.ofFn fun i : Fin (4 * q) => cyl.allRadials (out.pray c (sel i)))
      (fun ρ => (out.mem_selectedRays_liftPairs c
        (fun p hp => ⟨(hCL.1.1 p hp).1, (hCL.1.1 p hp).2.1⟩)).trans
        ((pairs_cover_iff (fun k => cyl.allRadials (out.pray c k)) sel hix ρ).trans
          ⟨fun ⟨i, h⟩ => List.mem_ofFn.mpr ⟨i, h.symm⟩,
            fun h => by obtain ⟨i, h⟩ := List.mem_ofFn.mp h; exact ⟨i, h.symm⟩⟩))] at hcot'

/-! ## Crosses -/

theorem prad_red (c : Fin 2) (i : Fin (x / 2)) :
    cyl.allRadials (out.pray c ⟨i.1, by have := i.2; wr_omega⟩) = cyl.red (out.rMap c i) := by
  rw [out.pray_red c i]
  exact cyl.allRadials_red _

theorem prad_blue (c : Fin 2) (j : Fin (x / 2)) :
    cyl.allRadials (out.pray c ⟨x / 2 + j.1, by
      have := j.2; have := (out.cylc c).ht_even; wr_omega⟩) = cyl.blue (out.bMap c j) := by
  rw [out.pray_blue c j]
  exact cyl.allRadials_blue _

theorem rMap_injective (c : Fin 2) : Function.Injective (out.rMap c) := by
  rcases out.bank_order c with h | h
  exacts [h.1.injective, h.1.injective]

theorem bMap_injective (c : Fin 2) : Function.Injective (out.bMap c) := by
  rcases out.bank_order c with h | h
  exacts [h.2.injective, h.2.injective]

/-- **A cross of a child lifts to a cross of the parent** on the parent radial paths of its four
radial paths. -/
theorem lift_cross (hS : S.sites.Nodup) (hx2 : 2 ≤ x) (c : Fin 2)
    (cw : CrossWitness (out.Sc c) (out.cylc c)) :
    ∃ cw' : CrossWitness S cyl,
      {v | v ∈ cw'.P₁.verts} ⊆ out.liftV c {v | v ∈ cw.P₁.verts} ∧
      {v | v ∈ cw'.P₂.verts} ⊆ out.liftV c {v | v ∈ cw.P₂.verts} ∧
      cw'.r₁ = out.rMap c cw.r₁ ∧ cw'.r₂ = out.rMap c cw.r₂ ∧
      cw'.b₁ = out.bMap c cw.b₁ ∧ cw'.b₂ = out.bMap c cw.b₂ := by
  classical
  have hxe := (out.cylc c).ht_even
  have hr1 := cw.r₁.2
  have hr2 := cw.r₂.2
  have hb1 := cw.b₁.2
  have hb2 := cw.b₂.2
  wr_set pairs : List (ℕ × ℕ) := [(cw.r₁.1, x / 2 + cw.b₁.1), (cw.r₂.1, x / 2 + cw.b₂.1)]
    with hpairs
  wr_set L : List Path := [cw.P₁, cw.P₂] with hL
  have hrne : cw.r₁.1 ≠ cw.r₂.1 := fun h => cw.hr_ne (Fin.ext h)
  have hbne : cw.b₁.1 ≠ cw.b₂.1 := fun h => cw.hb_ne (Fin.ext h)
  have hPM : IsPartialMatching x pairs := by
    refine ⟨fun p hp => ?_, ?_⟩
    · simp only [hpairs, List.mem_cons] at hp
      rcases hp with rfl | rfl | hp
      · exact ⟨by dsimp only; wr_omega, by dsimp only; wr_omega, by dsimp only; wr_omega⟩
      · exact ⟨by dsimp only; wr_omega, by dsimp only; wr_omega, by dsimp only; wr_omega⟩
      · simp at hp
    · simp [hpairs]
      wr_omega
  have hcfr : ∀ i : Fin (x / 2), out.cfirst c ⟨i.1, by wr_omega⟩ = ((out.cylc c).red i).first :=
    fun i => by unfold cfirst; rw [(out.cylc c).allRadials_red i]
  have hcfb : ∀ j : Fin (x / 2),
      out.cfirst c ⟨x / 2 + j.1, by wr_omega⟩ = ((out.cylc c).blue j).first :=
    fun j => by unfold cfirst; rw [(out.cylc c).allRadials_blue j]
  have hRM : RealizesMatching (out.Sc c).graph (out.cfl c) pairs L := by
    refine ⟨rfl, fun k hk => ?_, fun k₁ hk₁ k₂ hk₂ hne => ?_⟩
    · have hk2 : k < 2 := hk
      interval_cases k
      · refine ⟨cw.hP₁, ?_, ?_, fun w hw hwX => cw.hP₁_proper w hw
          ((out.cfl_order c).subset _ hwX)⟩
        · show cw.P₁.first = (out.cfl c).getD cw.r₁.1 0
          rw [out.cfl_getD c ⟨cw.r₁.1, by wr_omega⟩, hcfr cw.r₁, cw.hP₁_ends.1]
        · show cw.P₁.last = (out.cfl c).getD (x / 2 + cw.b₁.1) 0
          rw [out.cfl_getD c ⟨x / 2 + cw.b₁.1, by wr_omega⟩, hcfb cw.b₁, cw.hP₁_ends.2]
      · refine ⟨cw.hP₂, ?_, ?_, fun w hw hwX => cw.hP₂_proper w hw
          ((out.cfl_order c).subset _ hwX)⟩
        · show cw.P₂.first = (out.cfl c).getD cw.r₂.1 0
          rw [out.cfl_getD c ⟨cw.r₂.1, by wr_omega⟩, hcfr cw.r₂, cw.hP₂_ends.1]
        · show cw.P₂.last = (out.cfl c).getD (x / 2 + cw.b₂.1) 0
          rw [out.cfl_getD c ⟨x / 2 + cw.b₂.1, by wr_omega⟩, hcfb cw.b₂, cw.hP₂_ends.2]
    · have h1 : k₁ < 2 := hk₁
      have h2 : k₂ < 2 := hk₂
      interval_cases k₁ <;> interval_cases k₂
      · exact absurd rfl hne
      · exact cw.hdisj
      · exact cw.hdisj.symm
      · exact absurd rfl hne
  have hin : ∀ j < pairs.length, ∀ v ∈ (L.getD j ⟨[], []⟩).inner, v ∉ (out.Sc c).sites := by
    intro k hk
    have hk2 : k < 2 := hk
    interval_cases k
    · exact cw.hP₁_proper
    · exact cw.hP₂_proper
  have hsel : selectedRays (out.cylc c).allRadials pairs = [(out.cylc c).red cw.r₁,
      (out.cylc c).blue cw.b₁, (out.cylc c).red cw.r₂, (out.cylc c).blue cw.b₂] := by
    have h1 : cw.r₁.1 < x ∧ x / 2 + cw.b₁.1 < x := ⟨by wr_omega, by wr_omega⟩
    have h2 : cw.r₂.1 < x ∧ x / 2 + cw.b₂.1 < x := ⟨by wr_omega, by wr_omega⟩
    simp only [hpairs, selectedRays, List.flatMap_cons, List.flatMap_nil, h1, h2, and_self,
      ↓reduceDIte, List.cons_append, List.nil_append, List.append_nil,
      (out.cylc c).allRadials_red, (out.cylc c).allRadials_blue]
  have hRL : IsRayLinkage (out.Sc c) (out.cylc c).allRadials pairs L
      ((out.cylc c).outerAt ⟨x - 2, by wr_omega⟩) :=
    ⟨hPM, hRM, hin, by rw [hsel]; exact cw.hcot hx2⟩
  have hsupp := TracedMap.IsRayLinkage.supported (out.cylc c).hCyl (out.cylc c).isRays
    (i := ⟨x - 2, by wr_omega⟩) (k := lastIdx hx) hRL
    (Fin.mk_le_mk.mpr (by wr_omega) : (⟨x - 2, by wr_omega⟩ : Fin x) ≤ ⟨x - 1, by wr_omega⟩)
  have hCL : out.ChildLinkage c pairs L := ⟨hPM, hRM, hin, hsupp⟩
  obtain ⟨-, hrm', hin', hcot'⟩ := out.lift_linkage c hCL
  have hlp : (out.liftPairs c pairs).length = 2 := rfl
  obtain ⟨i₁, j₁, hi₁, hj₁, hf₁, hl₁, hf₁', hl₁'⟩ :=
    out.liftPaths_ends c hCL 0 (by show 0 < 2; decide)
  obtain ⟨i₂, j₂, hi₂, hj₂, hf₂, hl₂, hf₂', hl₂'⟩ :=
    out.liftPaths_ends c hCL 1 (by show 1 < 2; decide)
  have ei₁ : i₁ = ⟨cw.r₁.1, by wr_omega⟩ := Fin.ext (hi₁.symm.trans rfl)
  have ej₁ : j₁ = ⟨x / 2 + cw.b₁.1, by wr_omega⟩ := Fin.ext (hj₁.symm.trans rfl)
  have ei₂ : i₂ = ⟨cw.r₂.1, by wr_omega⟩ := Fin.ext (hi₂.symm.trans rfl)
  have ej₂ : j₂ = ⟨x / 2 + cw.b₂.1, by wr_omega⟩ := Fin.ext (hj₂.symm.trans rfl)
  have hpr : ∀ i : Fin (x / 2), out.pfirst c ⟨i.1, by wr_omega⟩ = (cyl.red (out.rMap c i)).first :=
    fun i => by unfold pfirst; rw [out.prad_red c i]
  have hpb : ∀ j : Fin (x / 2),
      out.pfirst c ⟨x / 2 + j.1, by wr_omega⟩ = (cyl.blue (out.bMap c j)).first :=
    fun j => by unfold pfirst; rw [out.prad_blue c j]
  have hij : i₁ ≠ j₁ := by
    rw [ei₁, ej₁]
    intro h
    have := congrArg Fin.val h
    simp at this
    wr_omega
  have hg : ∀ k (hk : k < x), gapIndex (out.pray c) k = (out.pray c ⟨k, hk⟩).1 :=
    fun k hk => by simp only [gapIndex, hk, ↓reduceDIte]
  have hselP : selectedRays cyl.allRadials (out.liftPairs c pairs) =
      [cyl.red (out.rMap c cw.r₁), cyl.blue (out.bMap c cw.b₁), cyl.red (out.rMap c cw.r₂),
        cyl.blue (out.bMap c cw.b₂)] := by
    simp only [liftPairs, hpairs, List.map_cons, List.map_nil,
      hg _ (show cw.r₁.1 < x by wr_omega), hg _ (show x / 2 + cw.b₁.1 < x by wr_omega),
      hg _ (show cw.r₂.1 < x by wr_omega), hg _ (show x / 2 + cw.b₂.1 < x by wr_omega),
      selectedRays, List.flatMap_cons, List.flatMap_nil, Fin.is_lt, and_self, ↓reduceDIte,
      Fin.eta, List.cons_append, List.nil_append, List.append_nil]
    rw [out.prad_red c cw.r₁, out.prad_blue c cw.b₁, out.prad_red c cw.r₂,
      out.prad_blue c cw.b₂]
  have hL'eq : out.liftPaths c pairs L = [(out.liftPaths c pairs L).getD 0 ⟨[], []⟩,
      (out.liftPaths c pairs L).getD 1 ⟨[], []⟩] := by
    simp [liftPaths, hL, hpairs]
  refine ⟨{
    P₁ := (out.liftPaths c pairs L).getD 0 ⟨[], []⟩
    P₂ := (out.liftPaths c pairs L).getD 1 ⟨[], []⟩
    r₁ := out.rMap c cw.r₁
    r₂ := out.rMap c cw.r₂
    b₁ := out.bMap c cw.b₁
    b₂ := out.bMap c cw.b₂
    hr_ne := fun h => cw.hr_ne (out.rMap_injective c h)
    hb_ne := fun h => cw.hb_ne (out.bMap_injective c h)
    hP₁ := (hrm'.2.1 0 (by show 0 < 2; decide)).1
    hP₂ := (hrm'.2.1 1 (by show 1 < 2; decide)).1
    hP₁_ends := ⟨by rw [hf₁', ei₁, hpr cw.r₁], by rw [hl₁', ej₁, hpb cw.b₁]⟩
    hP₂_ends := ⟨by rw [hf₂', ei₂, hpr cw.r₂], by rw [hl₂', ej₂, hpb cw.b₂]⟩
    hP₁_proper := hin' 0 (by show 0 < 2; decide)
    hP₂_proper := hin' 1 (by show 1 < 2; decide)
    hdisj := hrm'.2.2 0 (by show 0 < 2; decide) 1 (by show 1 < 2; decide) (by decide)
    hcross := by
      rw [hf₁', hl₁', hf₂', hl₂']
      refine (out.cross_transfer hS c i₁ j₁ i₂ j₂ hij).mp ?_
      rw [← hf₁, ← hl₁, ← hf₂, ← hl₂]
      exact cw.hcross
    hcot := fun _ => by
      have h := hcot'
      rw [hselP, hL'eq] at h
      exact h }, out.liftPaths_sub c hCL 0 (by show 0 < 2; decide),
    out.liftPaths_sub c hCL 1 (by show 1 < 2; decide),
    rfl, rfl, rfl, rfl⟩

end Lemma108Out

end

end MinorDecomp

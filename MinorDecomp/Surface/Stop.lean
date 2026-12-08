module

public import MinorDecomp.Surface.Stage
public import MinorDecomp.Nest.Lemma109
public import MinorDecomp.Nest.CylGrid
import MinorDecomp.Wram.FastArithHook

/-!
# No stage reaches a surface that admits `H`

The proof of Lemma 10.1 (`lem:r5g-local`) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026): "If a hit first
made such a surface, take just the saved paths, now forming a word on the original wall in their
order of installation. They agree with the original radial paths on `O_{s_0}`. The extra `M + 2`
cycles supply the mesh in Lemma 10.9 by Lemma 10.3, so `H` would be a minor of `G`."

`Stage.not_embeds` applies the invariant of a stage to the empty family: the saved paths form a
linkage on the radial paths of the wall disk with the pairs of the mesh of the word. Lemma 10.3
(part 4) on the `M` cycles after `t0` gives the mesh as a minor, and Lemma 10.9 gives `H` as a minor
of the mesh when the surface of the word admits `H`.
-/

namespace MinorDecomp

public section

/-- In a partial matching, distinct pairs have distinct first ends. -/
theorem IsPartialMatching.fst_injective {a : ℕ} {pairs : List (ℕ × ℕ)}
    (h : IsPartialMatching a pairs) {i j : ℕ} (hi : i < pairs.length) (hj : j < pairs.length)
    (hij : pairs[i].1 = pairs[j].1) : i = j := by
  obtain ⟨-, hpw⟩ := List.nodup_flatMap.mp h.2
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · have := List.pairwise_iff_getElem.mp hpw i j hi hj hlt
    exact absurd (List.mem_cons_self ..)
      (this (by simp only; rw [hij]; exact List.mem_cons_self ..))
  · exact heq
  · have := List.pairwise_iff_getElem.mp hpw j i hj hi hgt
    exact absurd (List.mem_cons_self ..)
      (this (by simp only; rw [← hij]; exact List.mem_cons_self ..))

private theorem blockCount_pos {w : SurfaceWord} (hw : w ≠ []) : 2 ≤ SurfaceWord.blockCount w := by
  obtain ⟨ℓ, rest, rfl⟩ := List.exists_cons_of_ne_nil hw
  rw [show ℓ :: rest = [ℓ] ++ rest from rfl, SurfaceWord.blockCount_append,
    SurfaceWord.blockCount_singleton]
  cases ℓ
  · simp only [letterFamilies]; wr_omega
  · simp [letterFamilies]

private theorem ofFn_getD_eq {L : List Path} {n : ℕ} (h : L.length = n) :
    List.ofFn (fun m : Fin n => L.getD m.1 ⟨[], []⟩) = L := by
  subst h
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

namespace Stage

variable {G : Graph} {σ : ℕ} {WD : WorkDisk σ} {t0 : Fin σ}
  {keep : List (List ℕ × List ℕ × List ℕ)} {j s a : ℕ}

/-- **Stop before the surface admits `H`** (Lemma 10.1). Let `H` be a nonplanar
simple graph that is not a minor of `G`, and let `M` be its mesh order (Lemma 10.9). If every minor
of the working disk is a minor of `G`, the `M` cycles after `t0` exist, and the stage has at most
`C(|V(H)|, 2)` letters, then `H` does not embed in the surface of the stage. -/
theorem not_embeds {H : Graph} (hHs : H.IsSimple) (hnp : ¬ H.EmbedsIn 2 True)
    (hHG : ¬ H.HasMinor G) (hWG : ∀ K : Graph, K.HasMinor WD.S.graph → K.HasMinor G) {M : ℕ}
    (hM : M = surfaceMeshBound H.encode) (St : Stage G WD t0 M keep j s a)
    (hj : j ≤ H.n.choose 2) (ht0 : t0.1 + M < σ) :
    ¬ H.EmbedsIn (SurfaceWord.eulerChar St.w) (SurfaceWord.isOrientable St.w = true) := by
  classical
  obtain ⟨-, hL109⟩ := lemma_10_9
  obtain ⟨-, hM4, hmesh⟩ := hL109 H hHs hnp
  rw [← hM] at hM4 hmesh
  by_cases hw0 : St.w = []
  · rw [hw0]
    simpa [SurfaceWord.eulerChar, SurfaceWord.eulerGenus, SurfaceWord.numHandles,
      SurfaceWord.numCrosscaps, SurfaceWord.isOrientable] using hnp
  intro hemb
  apply hHG
  have hHmesh : H.HasMinor (surfaceMesh St.w M) :=
    hmesh St.w (by rw [St.hw]; exact hj) hemb
  -- The saved paths of the letters of `w`.
  obtain ⟨sel, φ, hsel, -, -, htrans⟩ := St.inv
  obtain ⟨F₀, hF₀⟩ := htrans [] [] (IsRayLinkage.nil _ _ _)
  simp only [List.map_nil, List.append_nil] at hF₀
  have hlt := surfaceWordPairs_lt St.w M
  have hF := IsRayLinkage.unreindex (P := WD.P) (f := sel) hlt hF₀
  -- The mesh of `w` from Lemma 10.3, part 4.
  wr_set pairs := surfaceWordPairs St.w M with hpairs
  wr_set p' := pairs.length with hp'
  have h2p : 2 * p' = SurfaceWord.blockCount St.w * M := surfaceWordPairs_length St.w M
  have hbc := blockCount_pos hw0
  have hp'pos : 0 < p' := by
    have : 2 * 4 ≤ SurfaceWord.blockCount St.w * M := Nat.mul_le_mul (by wr_omega) hM4
    wr_omega
  have hm := isPartialMatching_surfaceWordPairs St.w M
  obtain ⟨⟨hm1, hm2⟩, ⟨hlen, hpath, hdisj⟩, -, hcot⟩ := hF
  let P'' : Fin (2 * p') → Path := fun c => WD.P (sel (Fin.cast h2p c))
  have hsel' : StrictMono fun c : Fin (2 * p') => sel (Fin.cast h2p c) :=
    fun a b hab => hsel (show (Fin.cast h2p a).1 < (Fin.cast h2p b).1 from hab)
  have hrays := WD.hP.comp _ hsel'
  let L : Fin p' → Path := fun m => F₀.getD m.1 ⟨[], []⟩
  have hpA : ∀ m : Fin p', pairs[m.1].1 < 2 * p' := fun m => by
    rw [h2p]; exact (hlt _ (List.getElem_mem m.2)).1
  have hpB : ∀ m : Fin p', pairs[m.1].2 < 2 * p' := fun m => by
    rw [h2p]; exact (hlt _ (List.getElem_mem m.2)).2
  let pairA : Fin p' → Fin (2 * p') := fun m => ⟨pairs[m.1].1, hpA m⟩
  let pairB : Fin p' → Fin (2 * p') := fun m => ⟨pairs[m.1].2, hpB m⟩
  have hX : ∀ x (hx : x < SurfaceWord.blockCount St.w * M),
      (List.ofFn fun i => (WD.P (sel i)).first).getD x 0 = (WD.P (sel ⟨x, hx⟩)).first :=
    fun x hx => by
      rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_ofFn]
  have hunion : unionPaths (List.ofFn P'') =
      unionPaths (selectedRays (fun i => WD.P (sel i)) pairs) := by
    rw [TracedMap.unionPaths_selectedRays_of_cover hlt (surfaceWordPairs_cover St.w M)]
    congr 1
    exact List.ofFn_congr h2p _
  obtain ⟨-, -, -, -, -, Mm, hMm, -⟩ := TracedMap.lemma_10_3_part4 WD.T WD.hR WD.hCyl WD.hS.2.1
    WD.arcChoice WD.hσ WD.hN (t := t0) (h := M) (by wr_omega) ht0 hp'pos P'' hrays.1 hrays.2.1
    hrays.2.2 L pairA pairB
    (fun m he => (hm1 _ (List.getElem_mem m.2)).2.2 (congrArg Fin.val he))
    (fun m₁ m₂ he => Fin.ext (hm.fst_injective m₁.2 m₂.2 (congrArg Fin.val he)))
    (fun m => (hpath m.1 m.2).1)
    (fun m => by
      obtain ⟨-, h1, h2, -⟩ := hpath m.1 m.2
      exact ⟨by rw [h1, hX _ (hlt _ (List.getElem_mem m.2)).1]; rfl,
        by rw [h2, hX _ (hlt _ (List.getElem_mem m.2)).2]; rfl⟩)
    (fun m₁ m₂ hne => hdisj m₁.1 m₁.2 m₂.1 m₂.2 (fun he => hne (Fin.ext he)))
    (by
      unfold IsCoterminal
      rw [ofFn_getD_eq hlen, hunion]
      exact hcot)
  have hgraph : cylGridWithMatching M (2 * p') (List.ofFn fun m => ((pairA m).1, (pairB m).1)) =
      surfaceMesh St.w M := by
    have hofFn : (List.ofFn fun m : Fin p' => ((pairA m).1, (pairB m).1)) = pairs := by
      apply List.ext_getElem (by simp [hp'])
      intro i h1 h2
      simp [pairA, pairB]
    rw [hofFn, h2p]
    rfl
  rw [hgraph] at hMm
  exact Graph.HasMinor.trans hHs.1 hHmesh (hWG _ ⟨Mm, hMm⟩)

end Stage

end

end MinorDecomp

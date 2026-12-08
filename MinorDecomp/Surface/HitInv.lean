module

public import MinorDecomp.Surface.Stage
import MinorDecomp.Wram.FastArithHook

/-!
# A hit keeps the invariant

The proof of Lemma 10.1 (`lem:r5g-local`) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026): on a hit, Lemma
10.7 draws the band of a letter `ℓ` and returns `n` gap radial paths, `n` complete middle paths per
family of the letter (the paths), and legs that extend every family on the gap radial paths. "In the
parent the extensions agree with their radial paths on `O_{g+3n+3}` and the middle paths already do
so on `O_c`. Since `g + 3n + 3 ≤ c + Dn < s_j - 1`, the combined family has parent support at
`C_{s_j-1}`. The old fixed legs therefore extend it, including the saved paths of this letter."

`hit_inv` proves this step for linkages. The paths `M` per family are the paths of the letter
linkage at the positions `railPos`. Joined with the extension of a family on the gap radial paths,
they form a linkage on the radial paths of the stage, which the invariant of the stage extends to
the wall disk. Its pairs are the mesh pairs of the word with the new letter, read through the new
choice of columns (`letterCol`), then the pairs of the family on the gap radial paths.
-/

namespace MinorDecomp

public section

/-- **A hit keeps the invariant** (Lemma 10.1). Let `P` be the `s` radial paths of a stage
with word `w` and invariant `hinv`, and `L` a letter linkage of width `r` on the first radial paths,
agreeing with them outside cycle `c < s - 1`. Let the gap radial paths `gap k = T₀ + k` come after
the letter, and `sel107 φ` choose `n ≥ M` paths of family `φ`. Suppose every linkage on the radial
paths `P'` of the next stage extends (`hext`) to a linkage on the gap radial paths that agrees with
its radial paths on `O_{s-1}` and misses the paths. Then the next stage has the invariant for the
word `w ++ [ℓ]`. -/
theorem hit_inv {σ : ℕ} {WD : WorkDisk σ} {t0 : Fin σ} {M : ℕ} {w : SurfaceWord}
    {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
    (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool} {s : ℕ} (hs : 0 < s)
    {C : Fin s → Cycle} {hN : T.IsNest hR C} {P : Fin s → Path}
    (hP : T.IsRays hR arcChoice hN hs P)
    (hinv : StageInv WD t0 M w S P (T.ringOuter hR arcChoice hN ⟨s - 1, by wr_omega⟩))
    {ℓ : SurfaceLetter} {r n T₀ : ℕ} (hr : 0 < r) (hn : 0 < n) (hMn : M ≤ n)
    (hT₀ : SurfaceWord.blockCount [ℓ] * r ≤ T₀)
    {c : Fin s} (hcs : c.1 < s - 1) {L : List Path}
    (hL : IsRayLinkage S P (surfaceWordPairs [ℓ] r) L (T.ringOuter hR arcChoice hN c))
    (gap : Fin n → Fin s) (hgap : ∀ k, (gap k).1 = T₀ + k.1)
    (sel107 : Fin (letterFamilies ℓ) → Fin n → Fin r) (hsel107 : ∀ φ, StrictMono (sel107 φ))
    {S' : Society} {P' : Fin n → Path} {O' : Subgraph}
    (hext : ∀ (pairs' : List (ℕ × ℕ)) (F' : List Path), IsRayLinkage S' P' pairs' F' O' →
      ∃ Fx : List Path,
        IsRayLinkage S P (pairs'.map fun q => (gapIndex gap q.1, gapIndex gap q.2)) Fx
          (T.ringOuter hR arcChoice hN ⟨s - 1, by wr_omega⟩) ∧
        ∀ f ∈ Fx, ∀ φ t,
          Disjoint {v | v ∈ f.verts} {v | v ∈ (letterPath L r φ.1 (sel107 φ t).1).verts}) :
    StageInv WD t0 M (w ++ [ℓ]) S' P' O' := by
  classical
  obtain ⟨sel, φ, hsel, hφ, hselφ, htrans⟩ := hinv
  have hfam : 0 < letterFamilies ℓ := by cases ℓ <;> decide
  have hT₀s : T₀ < s := by have := (gap ⟨0, hn⟩).2; rw [hgap] at this; wr_omega
  -- The paths of family `f`, as a function on `ℕ`.
  let selN : ℕ → ℕ → ℕ := fun f t =>
    if h : t < n then (sel107 ⟨min f (letterFamilies ℓ - 1), by wr_omega⟩ ⟨t, h⟩).1 else 0
  have hselN_lt : ∀ f t, selN f t < r := fun f t => by
    simp only [selN]
    split_ifs
    · exact (sel107 _ _).2
    · exact hr
  have hselN_mono : ∀ f t u, t < u → u < M → selN f t < selN f u := fun f t u htu hu => by
    simp only [selN, show t < n by wr_omega, show u < n by wr_omega, ↓reduceDIte]
    exact hsel107 _ (show (⟨t, by wr_omega⟩ : Fin n) < ⟨u, by wr_omega⟩ from htu)
  have hcol_lt : ∀ x, letterCol ℓ M r selN x < s := fun x =>
    lt_of_lt_of_le (letterCol_lt ℓ hselN_lt x) (by wr_omega)
  have hbc_app : SurfaceWord.blockCount (w ++ [ℓ]) * M =
      SurfaceWord.blockCount w * M + SurfaceWord.blockCount [ℓ] * M := by
    rw [SurfaceWord.blockCount_append, Nat.add_mul]
  -- The new choices of columns and of live radial paths.
  let sel' : Fin (SurfaceWord.blockCount (w ++ [ℓ]) * M) → Fin σ := fun x =>
    if h : x.1 < SurfaceWord.blockCount w * M then sel ⟨x.1, h⟩
    else φ ⟨letterCol ℓ M r selN (x.1 - SurfaceWord.blockCount w * M), hcol_lt _⟩
  let φ' : Fin n → Fin σ := fun k => φ (gap k)
  refine ⟨sel', φ', ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have hy : y.1 < (SurfaceWord.blockCount w * M) + SurfaceWord.blockCount [ℓ] * M :=
      lt_of_lt_of_eq y.2 hbc_app
    simp only [sel']
    split_ifs with hx hy' hy'
    · exact hsel (Fin.mk_lt_mk.mpr hxy)
    · exact hselφ _ _
    · have := Fin.lt_def.mp hxy; wr_omega
    · refine hφ (Fin.mk_lt_mk.mpr ?_)
      exact letterCol_strictMono ℓ hselN_lt hselN_mono
        (show x.1 - SurfaceWord.blockCount w * M < y.1 - SurfaceWord.blockCount w * M by
          have := Fin.lt_def.mp hxy; wr_omega) (by wr_omega)
  · intro a b hab
    refine hφ (Fin.lt_def.mpr ?_)
    rw [hgap, hgap]
    have := Fin.lt_def.mp hab
    wr_omega
  · intro a b
    simp only [sel', φ']
    split_ifs
    · exact hselφ _ _
    · refine hφ (Fin.lt_def.mpr ?_)
      rw [hgap]
      have := letterCol_lt ℓ (M := M) hselN_lt (a.1 - SurfaceWord.blockCount w * M)
      simp only
      wr_omega
  -- The transfer of a family on the next radial paths.
  intro pairs' F' hF'
  have hpairs'_lt : ∀ q ∈ pairs', q.1 < n ∧ q.2 < n := fun q hq =>
    ⟨(hF'.1.1 q hq).1, (hF'.1.1 q hq).2.1⟩
  obtain ⟨Fx, hFx, hFxdisj⟩ := hext pairs' F' hF'
  -- The letter linkage on the first `K'` radial paths.
  wr_set K' := SurfaceWord.blockCount [ℓ] * r with hK'def
  have hK' : K' ≤ s := by wr_omega
  let Pf : Fin K' → Path := fun i => P (Fin.castLE hK' i)
  have hPf : T.IsRays hR arcChoice hN hs Pf := hP.comp _ (fun a b h => h)
  have hlt' := surfaceWordPairs_lt [ℓ] r
  have hmapid : ∀ l : List (ℕ × ℕ), (∀ q ∈ l, q.1 < K' ∧ q.2 < K') →
      l.map (fun q => (gapIndex (Fin.castLE hK') q.1, gapIndex (Fin.castLE hK') q.2)) = l := by
    intro l hl
    conv_rhs => rw [← List.map_id l]
    refine List.map_congr_left fun q hq => ?_
    rw [gapIndex_of_lt _ (hl q hq).1, gapIndex_of_lt _ (hl q hq).2]
    rfl
  have hLf : IsRayLinkage S Pf (surfaceWordPairs [ℓ] r) L (T.ringOuter hR arcChoice hN c) :=
    IsRayLinkage.unreindex (P := P) (f := Fin.castLE hK') hlt' (by rw [hmapid _ hlt']; exact hL)
  -- The paths: `M` complete middle paths per family.
  let idx := (List.range (letterFamilies ℓ * M)).map (railPos M r selN)
  have hidx_nd : idx.Nodup := List.Nodup.map_on
    (fun x hx y _ hxy => railPos_injOn ℓ hselN_lt hselN_mono (List.mem_range.mp hx) hxy)
    List.nodup_range
  have hidx_lt : ∀ a ∈ idx, a < (surfaceWordPairs [ℓ] r).length := fun a ha => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    exact railPos_lt ℓ hselN_lt (List.mem_range.mp hk)
  have hrails := TracedMap.IsRayLinkage.sub hCyl hPf hLf (j := ⟨s - 1, by wr_omega⟩)
    (Fin.mk_lt_mk.mpr hcs) (surfaceWordPairs_cover [ℓ] r) hidx_nd hidx_lt
  wr_set railpairs := idx.map fun a => (surfaceWordPairs [ℓ] r).getD a (0, 0) with hrailpairs
  wr_set rails := idx.map fun a => L.getD a ⟨[], []⟩ with hrails_def
  have hrail_lt : ∀ q ∈ railpairs, q.1 < K' ∧ q.2 < K' := fun q hq => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    rw [List.getD_eq_getElem _ _ (hidx_lt a ha)]
    exact hlt' _ (List.getElem_mem _)
  have hrailsP : IsRayLinkage S P railpairs rails
      (T.ringOuter hR arcChoice hN ⟨s - 1, by wr_omega⟩) := by
    have := IsRayLinkage.reindex (P := P) (f := Fin.castLE hK') (Fin.castLE_injective _)
      (fun i => hP.first_mem_sites i) hrails
    rwa [hmapid _ hrail_lt] at this
  -- The paths and the extension form one linkage on the radial paths of the stage.
  have hrail_disj : ∀ a ∈ rails, ∀ b ∈ Fx, Disjoint {v | v ∈ a.verts} {v | v ∈ b.verts} := by
    intro a ha b hb
    obtain ⟨_, hk, rfl⟩ := List.mem_map.mp ha
    obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hk
    have hk'' := List.mem_range.mp hk'
    have hM : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · simp [h0] at hk''
      · exact h0
    have hq : k / M < letterFamilies ℓ := by rw [Nat.div_lt_iff_lt_mul hM]; wr_linarith
    have hm : k % M < n := lt_of_lt_of_le (Nat.mod_lt _ hM) hMn
    have hrail : L.getD (railPos M r selN k) ⟨[], []⟩ =
        letterPath L r (⟨k / M, hq⟩ : Fin (letterFamilies ℓ)).1
          (sel107 ⟨k / M, hq⟩ ⟨k % M, hm⟩).1 := by
      have hfin : (⟨min (k / M) (letterFamilies ℓ - 1), by wr_omega⟩ : Fin (letterFamilies ℓ)) =
          ⟨k / M, hq⟩ := Fin.ext (min_eq_left (by wr_omega))
      simp only [letterPath, railPos, selN, hm, ↓reduceDIte, hfin]
    rw [hrail]
    exact (hFxdisj b hb _ _).symm
  have hT₀gap : ∀ q ∈ pairs', T₀ ≤ gapIndex gap q.1 ∧ T₀ ≤ gapIndex gap q.2 := fun q hq => by
    rw [gapIndex_of_lt gap (hpairs'_lt q hq).1, gapIndex_of_lt gap (hpairs'_lt q hq).2, hgap,
      hgap]
    wr_omega
  have hnd : ((railpairs ++ pairs'.map fun q => (gapIndex gap q.1, gapIndex gap q.2)).flatMap
      fun q => [q.1, q.2]).Nodup := by
    rw [List.flatMap_append, List.nodup_append]
    refine ⟨hrailsP.1.2, hFx.1.2, fun x hx y hy hxy => ?_⟩
    obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp hx
    obtain ⟨q', hq', hyq'⟩ := List.mem_flatMap.mp hy
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq'
    have h1 := hrail_lt q hq
    have h2 := hT₀gap q₀ hq₀
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxq hyq'
    subst hxy
    rcases hxq with rfl | rfl <;> rcases hyq' with h | h <;> wr_omega
  have hcomb := hrailsP.append (hFx) hnd hrail_disj
  obtain ⟨F₀, hF₀⟩ := htrans _ _ hcomb
  refine ⟨F₀, ?_⟩
  -- The pairs are the mesh pairs of `w ++ [ℓ]`, then the pairs on the next radial paths.
  convert hF₀ using 1
  have hpart1 : (surfaceWordPairs w M).map (fun q => (gapIndex sel' q.1, gapIndex sel' q.2)) =
      (surfaceWordPairs w M).map (fun q => (gapIndex sel q.1, gapIndex sel q.2)) := by
    refine List.map_congr_left fun q hq => ?_
    have hq' := surfaceWordPairs_lt w M q hq
    have e1 : gapIndex sel' q.1 = gapIndex sel q.1 := by
      rw [gapIndex_of_lt sel hq'.1, gapIndex_of_lt sel' (by rw [hbc_app]; wr_omega)]
      simp only [sel', show q.1 < (SurfaceWord.blockCount w * M) from hq'.1, ↓reduceDIte]
    have e2 : gapIndex sel' q.2 = gapIndex sel q.2 := by
      rw [gapIndex_of_lt sel hq'.2, gapIndex_of_lt sel' (by rw [hbc_app]; wr_omega)]
      simp only [sel', show q.2 < (SurfaceWord.blockCount w * M) from hq'.2, ↓reduceDIte]
    rw [e1, e2]
  have hpart2 : ((surfaceWordPairs [ℓ] M).map (shiftPair (SurfaceWord.blockCount w * M))).map
        (fun q => (gapIndex sel' q.1, gapIndex sel' q.2)) =
      railpairs.map (fun q => (gapIndex φ q.1, gapIndex φ q.2)) := by
    have hrp : railpairs = (surfaceWordPairs [ℓ] M).map
        (fun q => (letterCol ℓ M r selN q.1, letterCol ℓ M r selN q.2)) := by
      rw [letterCol_pairs ℓ hselN_lt, hrailpairs, List.map_map]
      rfl
    rw [hrp, List.map_map, List.map_map]
    refine List.map_congr_left fun q hq => ?_
    have hq' := surfaceWordPairs_lt [ℓ] M q hq
    have e : ∀ x, x < SurfaceWord.blockCount [ℓ] * M →
        gapIndex sel' (SurfaceWord.blockCount w * M + x) =
          gapIndex φ (letterCol ℓ M r selN x) := fun x hx => by
      rw [gapIndex_of_lt sel' (by rw [hbc_app]; wr_omega), gapIndex_of_lt φ (hcol_lt x)]
      simp only [sel', show ¬ SurfaceWord.blockCount w * M + x < SurfaceWord.blockCount w * M by
        wr_omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    simp only [Function.comp, shiftPair]
    rw [e _ hq'.1, e _ hq'.2]
  have hpart3 : (pairs'.map fun q => (gapIndex gap q.1, gapIndex gap q.2)).map
        (fun q => (gapIndex φ q.1, gapIndex φ q.2)) =
      pairs'.map (fun q => (gapIndex φ' q.1, gapIndex φ' q.2)) := by
    rw [List.map_map]
    refine List.map_congr_left fun q hq => ?_
    have hq' := hpairs'_lt q hq
    simp only [Function.comp]
    rw [gapIndex_of_lt gap hq'.1, gapIndex_of_lt gap hq'.2, gapIndex_of_lt φ (gap _).2,
      gapIndex_of_lt φ (gap _).2, gapIndex_of_lt φ' hq'.1, gapIndex_of_lt φ' hq'.2]
  rw [surfaceWordPairs_append, List.map_append, hpart1, hpart2, List.map_append, hpart3,
    List.append_assoc]

end

end MinorDecomp

module

public import MinorDecomp.Surface.StageWords
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The steps of a stage of Lemma 10.1 on words

The program of Lemma 10.1 (`lem:r5g-local`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), keeps one stage in memory as words (`Surface/StageWords.lean`). This file gives the facts
that the program of a hit uses (step 4), and one small program.

* `mapThrough`: write `S[I[0]], S[I[1]], …`, the entries of a list `S` at the positions in a list
  `I` (`mapThroughSpec`, time `25 |I| + 12`). The program moves the deletions and the embedding
  lists of Lemma 10.7 into `G` with it.
* `Lemma107Out.mono`: the outputs of Lemma 10.7 for a constant `D` are outputs for a larger one.
* `Stage.idx107`, `Stage.idx107_pre`: the input of Lemma 10.7 at a hit, and its hypotheses.
* `Stage.hitStep`: an answer of Lemma 10.7 at a hit is written as its parts, the paste of the band
  can run, and each answer of the paste gives the next stage, with the words the program builds.
* `Stage.nodup_append_moved`: the deletions stay without repeats.
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-- Write `S[I[0]], S[I[1]], …` at `dst`. -/
wram_def mapThrough (src, ip, n, dst) {
  for i in 0 .. n {
    x := mem[ip + i]
    mem[dst + i] := mem[src + x]
  }
  return 0
}

/-- `mapThrough` writes the entries of `S` at the positions `I`, over a list `Y` of the length of
`I`. -/
def mapThroughSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (S, I, Y) args => ⨆ (s : ℕ) (ip : ℕ) (d : ℕ),
    ⌜args = [s, ip, I.length, d] ∧ Y.length = I.length ∧ (∀ x ∈ I, x < S.length) ∧
      1 < 2 ^ w⌝ * Assn.list s S * Assn.list ip I * Assn.list d Y
  post := fun (S, I, _) args v => ⨆ (s : ℕ) (ip : ℕ) (d : ℕ),
    ⌜args = [s, ip, I.length, d] ∧ v = 0⌝ *
      Assn.list s S * Assn.list ip I * Assn.list d (I.map fun x => S.getD x 0)

theorem mapThrough_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some mapThrough) :
    Meets w p f ((mapThroughSpec w).withCost fun x _ => 25 * x.2.1.length + 12) := by
  sep_enter ⟨S, I, Y⟩ with hY hI hw
  sep_for (fun i (x : ℕ) => ⟨[s, ip, I.length, d, i, x], i ≤ I.length,
    14 * (I.length - i) + 2, [Assn.list s S, Assn.list ip I,
      Assn.list d ((I.map fun x => S.getD x 0).take i ++ Y.drop i)]⟩) with x0
  · have hx := hI _ (List.getElem_mem hhi)
    sep_step
    sep_step
    exact set_take_append_drop (by simp; wr_omega) (by simp; wr_omega)
      (by rw [List.getElem_map, List.getD_eq_getElem _ _ hx])
  · sep_run
    rw [List.take_of_length_le (by simp), List.drop_of_length_le (by wr_omega), List.append_nil]


open Classical in
/-- Lemma 10.7 with a larger constant gives the same outputs. -/
theorem Lemma107Out.mono {D D' : ℕ → ℕ} (hle : ∀ q, D q ≤ D' q) {p : ℕ} {n : ℕ} {hn : 10 ≤ n}
    {S : Society} {R : Rendition}
    {T : TracedMap S R} {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
    {ℓ : SurfaceLetter} {r : ℕ} {L : List Path} {gap : Fin n → Fin K}
    {Z : Finset ℕ} {B : Rendition} {hBc : B.center < B.cells.length} {g : ℕ}
    {hg : g + 3 * n + 3 < s} {S' : Society}
    {e : SocietyEmbed S' S.graph {v | v ∈ B.cells[B.center].verts}
      {j | j ∈ B.cells[B.center].edges} B.cells[B.center].ports}
    {R' : Rendition} {T' : TracedMap S' R'} {hR' : R'.IsRendition S'}
    {arcChoice' : Fin R'.cells.length → Bool} {C' : Fin (3 * n) → Cycle}
    {hN' : T'.IsNest hR' C'} {P' : Fin n → Path}
    {sel : Fin (letterFamilies ℓ) → Fin n → Fin r} {legs : Fin n → Path}
    (h : Lemma107Out D p hn T hR arcChoice hN P c ℓ r L gap Z B hBc g hg S' e R' T' hR'
      arcChoice' C' hN' P' sel legs) :
    Lemma107Out D' p hn T hR arcChoice hN P c ℓ r L gap Z B hBc g hg S' e R' T' hR'
      arcChoice' C' hN' P' sel legs := by
  obtain ⟨hZ, hZ2, hB, hBχ, hBor, hBord, hcg, hgle, rest⟩ := h
  have hpn : D p * n ≤ D' p * n := Nat.mul_le_mul_right n (hle p)
  exact ⟨hZ.trans (hle p), hZ2, hB, hBχ, hBor, hBord, hcg, by wr_omega, rest⟩

namespace Stage

variable {G : Graph} {σ : ℕ} {WD : WorkDisk σ} {t0 : Fin σ} {M : ℕ}
  {keep : List (List ℕ × List ℕ × List ℕ)} {j s a : ℕ}

/-- The index of Lemma 10.7 at a hit of a stage: the cylinder of the current disk, the restriction
cycle `c`, the letter `ℓ` of width `r` with linkage `L`, and the gap radial paths
`T₀, …, T₀ + n - 1`. -/
noncomputable def idx107 (St : Stage G WD t0 M keep j s a) (p n T₀ c : ℕ) (hT₀n : T₀ + n ≤ s)
    (ℓ : SurfaceLetter) (r : ℕ) (L : List Path) (rem : ℕ) : Lemma107Idx :=
  ⟨p, n, St.S, St.Rc, St.T, St.hRc, St.arcChoice, s, St.C, St.hN, s, St.P, c, ℓ, r, L,
    fun k => ⟨T₀ + k.1, by wr_omega⟩, rem⟩

/-- The hypotheses of Lemma 10.7 hold at a hit of a stage (as in `Stage.hitWith`). -/
theorem idx107_pre {D : ℕ → ℕ} (St : Stage G WD t0 M keep j s a) {p n T₀ c : ℕ} (hp : 5 ≤ p)
    (hKp : ¬ (completeGraph p).HasMinor G) (hn : 10 ≤ n)
    (hT₀ : 4 * (surfaceD D p * n) ≤ T₀) (hT₀n : T₀ + n ≤ s)
    (hc : c + surfaceD D p * n + 2 ≤ s) {ℓ : SurfaceLetter} {L : List Path}
    (hL : IsRayLinkage St.S St.P (surfaceWordPairs [ℓ] (surfaceD D p * n)) L
      (St.T.ringOuter St.hRc St.arcChoice St.hN ⟨c, by wr_omega⟩)) (rem : ℕ) :
    Lemma107Pre D (St.idx107 p n T₀ c hT₀n ℓ (surfaceD D p * n) L rem) := by
  have hbc : SurfaceWord.blockCount [ℓ] * (surfaceD D p * n) ≤ 4 * (surfaceD D p * n) := by
    rw [SurfaceWord.blockCount_singleton]
    apply Nat.mul_le_mul_right
    cases ℓ <;> simp only [letterFamilies] <;> wr_omega
  have hDn : D p * n ≤ surfaceD D p * n := Nat.mul_le_mul_right n (le_max_left _ _)
  refine ⟨hp, hn, St.hS, St.kpFree hKp, St.hCyl, St.hs, by show c < s; wr_omega, St.hP,
    by show c + D p * n < s; wr_omega, hDn,
    by show SurfaceWord.blockCount [ℓ] * (surfaceD D p * n) ≤ s; wr_omega, hL,
    fun x y hxy => Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hxy; wr_omega),
    fun k => by show SurfaceWord.blockCount [ℓ] * (surfaceD D p * n) ≤ T₀ + k.1; wr_omega⟩

set_option maxHeartbeats 800000 in
/-- **The hit step on words** (Lemma 10.1, step 4). An answer of Lemma 10.7 at a
hit of a listed stage is written as the deletions `Zl`, the band `B`, the lists `vE` and `eE` of
the embedding of the child society, and the child cylinder `cd`. The paste of `B` into the
current cell can run, and each answer of the paste gives the next stage, listed, with the words
that the program builds from these parts. -/
theorem hitStep {D : ℕ → ℕ} (St : Stage G WD t0 M keep j s a) (hLst : St.IsListed)
    {p n T₀ c : ℕ} (hn : 10 ≤ n) (hMn : M ≤ n)
    (hT₀ : 4 * (surfaceD D p * n) ≤ T₀) (hT₀n : T₀ + n ≤ s)
    (hc : c + surfaceD D p * n + 2 ≤ s) {ℓ : SurfaceLetter} {L : List Path}
    (hL : IsRayLinkage St.S St.P (surfaceWordPairs [ℓ] (surfaceD D p * n)) L
      (St.T.ringOuter St.hRc St.arcChoice St.hN ⟨c, by wr_omega⟩)) {rem107 : ℕ} {out : List ℕ}
    (h107 : IsLemma107Answer D (St.idx107 p n T₀ c hT₀n ℓ (surfaceD D p * n) L rem107) out) :
    ∃ (Zl : List ℕ) (B : Rendition) (vE eE : List ℕ) (cd : CylData),
      out = lemma107Words Zl B vE eE cd.enc ∧ n ≤ cd.s ∧ n ≤ cd.K ∧
      (∀ z ∈ Zl, z < St.S.graph.n ∧ z ∉ St.S.sites) ∧ (∀ x ∈ vE, x < St.S.graph.n) ∧
      (∀ x ∈ eE, x < St.S.graph.m) ∧ Zl.Nodup ∧
      (∀ rem, CellPastePre (St.pasteIdx Zl B rem)) ∧
      ∀ rem outP, IsCellPasteAnswer (St.pasteIdx Zl B rem) outP →
        ∃ St' : Stage G WD t0 M keep (j + 1) n (a + surfaceD D p), St'.IsListed ∧
          St'.R.words = outP ∧
          St'.A = St.A ∪ (Zl.map fun z => St.emb.vList.getD z 0).toFinset ∧
          St'.emb.vList = vE.map (fun x => St.emb.vList.getD x 0) ∧
          St'.emb.eList = eE.map (fun x => St.emb.eList.getD x 0) ∧
          St'.cylWords = cd.restrictWords n n ∧
          St'.i₀.1 = St.R.cells.length - 1 + B.center := by
  classical
  obtain ⟨hn', Z, B, hBc, g, hg, S', e, R', T', hR', ac', C', hN', P', sel, legs, Zl, hout,
    hZnd, hZeq, hw⟩ := h107
  subst hZeq
  have hout' := Lemma107Out.mono (D' := surfaceD D) (fun q => le_max_left _ _) hout
  have hD : 0 < surfaceD D p := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  obtain ⟨-, hBrel⟩ := St.pasteBand hout.2.1 hout.2.2.1
  have himg : (Zl.map fun z => St.emb.vList.getD z 0).toFinset = Zl.toFinset.image St.emb.vEmb := by
    rw [hLst.1]; ext x; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  refine ⟨Zl, B, List.ofFn fun u : Fin S'.graph.n => e.vEmb u,
    List.ofFn fun i : Fin S'.graph.m => e.eEmb i,
    ⟨S', R', T', hR', ac', 3 * n, C', hN', n, P'⟩, hw, by show n ≤ 3 * n; wr_omega, le_rfl,
    fun z hz => hout.2.1 z (List.mem_toFinset.mpr hz), ?_, ?_, hZnd,
    fun rem => St.pasteIdx_pre hLst rem hout.2.1 hBrel, ?_⟩
  · intro x hx
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hx
    exact e.hv_lt u u.2
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact e.he_lt i i.2
  · intro rem outP hP
    obtain ⟨R'', hw'', hR'', hχ, hor, hdata⟩ := St.pasteIdx_answer hLst hP
    refine ⟨(St.hitWith hn hMn hD hT₀ hT₀n hc hL hout' R'' hR'' hχ hor hdata).listed,
      listed_isListed _, hw''.symm, ?_, ?_, ?_, ?_, ?_⟩
    · show St.A ∪ Zl.toFinset.image St.emb.vEmb = _
      rw [himg]
    · rw [listed_vList]
      show (List.ofFn fun u : Fin S'.graph.n => St.emb.vEmb (e.vEmb u)) = _
      rw [List.map_ofFn, hLst.1]
      rfl
    · rw [listed_eList]
      show (List.ofFn fun i : Fin S'.graph.m => St.emb.eEmb (e.eEmb i)) = _
      rw [List.map_ofFn, hLst.2]
      rfl
    · show encodeCylinder _ _ _ _ _ = _
      rw [CylData.restrictWords_eq _ (by simp only; wr_omega) le_rfl]
      rfl
    · show (St.R.cells.eraseIdx St.i₀).length + B.center = _
      rw [List.length_eraseIdx_of_lt St.i₀.2]

/-- The deletions after a hit, `Al` followed by the deletions of the band moved into `G`, have no
repeats. -/
theorem nodup_append_moved (St : Stage G WD t0 M keep j s a) {Al Zl : List ℕ} (hAl : Al.Nodup)
    (hAeq : Al.toFinset = St.A) (hZnd : Zl.Nodup)
    (hZ : ∀ z ∈ Zl, z < St.S.graph.n ∧ z ∉ St.S.sites) :
    (Al ++ Zl.map fun z => St.emb.vList.getD z 0).Nodup := by
  classical
  rw [List.nodup_append]
  refine ⟨hAl, ?_, ?_⟩
  · refine hZnd.map_on fun x hx y hy hxy => ?_
    rw [SocietyEmbed.vList_getD _ (hZ x hx).1, SocietyEmbed.vList_getD _ (hZ y hy).1] at hxy
    exact St.emb.hv_inj (hZ x hx).1 (hZ y hy).1 hxy
  · intro x hx y hy hxy
    subst hxy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have hcell := St.image_mem_cell (Z := Zl.toFinset)
      (fun z hz => hZ z (List.mem_toFinset.mp hz)) (St.emb.vEmb z)
      (Finset.mem_image.mpr ⟨z, List.mem_toFinset.mpr hz, rfl⟩)
    rw [← SocietyEmbed.vList_getD _ (hZ z hz).1] at hcell
    have hV := (St.hRen.2.2.1 _ (List.getElem_mem St.i₀.2)).2.2.1 _ hcell.1
    rw [Finset.mem_sdiff] at hV
    exact hV.2 (hAeq ▸ List.mem_toFinset.mpr hx)

end Stage

end MinorDecomp

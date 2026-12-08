module

public import MinorDecomp.Surface.MeshOrderChecks
public import MinorDecomp.Nest.Lemma109
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The embedding test of Lemma 10.9

The program of the mesh order `M` of Lemma 10.9 must decide, for the fixed graph `H` and a
surface word, whether `H` embeds in the surface of the word. By `embedsIn_iff_exists_bounded`
(Section 4) an embedding exists exactly when one exists in a map with at most
`4 (n + m + g + 1)` flags, where `g` is the Euler genus. So the test tries all small maps.

* A candidate with `F` flags lists three flag tables and one flag for each vertex and each edge
  of `H` (`EmbedCand`). `exists_embedCand_iff` says that an accepted candidate exists exactly
  when `H` embeds.
* `embedCandTest` checks one candidate with the checks of `MeshOrderChecks`.
* `embedTest` runs the depth search over all candidates for `F = 1, …, 4 (n + m + g + 1)`.
  Its time `embedTestCost` depends only on `H` and `g`.
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

private lemma graph_encode_getD'' (H : Graph) :
    H.encode.getD 0 0 = H.n ∧
    H.encode.getD 1 0 = H.m ∧
    H.encode.length = 2 + 2 * H.m ∧
    (∀ j : Fin H.m, H.encode.getD (2 + 2 * j.1) 0 = (H.edge j).1 ∧
      H.encode.getD (2 + 2 * j.1 + 1) 0 = (H.edge j).2) := by
  have hflat : ∀ (ps : List (ℕ × ℕ)),
      (ps.flatMap fun p => [p.1, p.2]).length = 2 * ps.length ∧
      ∀ (j : Fin ps.length),
        (ps.flatMap fun p => [p.1, p.2]).getD (2 * j.1) 0 = (ps[j.1]'j.2).1 ∧
        (ps.flatMap fun p => [p.1, p.2]).getD (2 * j.1 + 1) 0 = (ps[j.1]'j.2).2 := by
    intro ps; induction ps with
    | nil => exact ⟨rfl, fun j => Fin.elim0 j⟩
    | cons p tl ih =>
      refine ⟨by simp [List.flatMap_cons, ih.1]; wr_omega, fun ⟨j, hj⟩ => ?_⟩
      cases j with
      | zero => simp [List.flatMap_cons]
      | succ j =>
        have hj' : j < tl.length := by simp at hj; wr_omega
        have h := ih.2 ⟨j, hj'⟩
        simpa [List.flatMap_cons, show 2 * (j + 1) = (2 * j) + 2 by wr_omega,
          show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by wr_omega] using h
  have hf := hflat H.edges
  refine ⟨rfl, rfl, by simp [Graph.encode, encPairs, Graph.m, hf.1]; wr_omega, fun j => ?_⟩
  have h := hf.2 j
  have h1 : H.encode.getD (2 + 2 * j.1) 0 =
      (H.edges.flatMap fun p => [p.1, p.2]).getD (2 * j.1) 0 := by
    simp only [Graph.encode, encPairs, show 2 + 2 * j.1 = (2 * j.1) + 2 by wr_omega]; rfl
  have h2 : H.encode.getD (2 + 2 * j.1 + 1) 0 =
      (H.edges.flatMap fun p => [p.1, p.2]).getD (2 * j.1 + 1) 0 := by
    simp only [Graph.encode, encPairs, show 2 + 2 * j.1 + 1 = (2 * j.1 + 1) + 2 by wr_omega]; rfl
  exact ⟨h1.trans h.1, h2.trans h.2⟩

/-- The map whose flag tables are `xs`, `ys` and `zs`, with each entry read modulo `F`. -/
def tableMap (F : ℕ) (xs ys zs : List ℕ) : Map where
  F := F
  t0 i := ⟨xs.getD i 0 % F, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  t1 i := ⟨ys.getD i 0 % F, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  t2 i := ⟨zs.getD i 0 % F, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- A table of `F` entries below `F` is read back from its map. -/
theorem ofFn_getD_mod {F : ℕ} {xs : List ℕ} (hl : xs.length = F) (hv : ∀ i < F, xs.getD i 0 < F) :
    List.ofFn (fun i : Fin F => xs.getD i 0 % F) = xs := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.getElem_ofFn]
  have := hv i (by simpa using h1)
  rw [Nat.mod_eq_of_lt this, List.getD_eq_getElem _ _ h2]

/-- A map is the map of its own flag tables. -/
theorem tableMap_ofFn (M : Map) :
    tableMap M.F (List.ofFn fun i => (M.t0 i).val) (List.ofFn fun i => (M.t1 i).val)
      (List.ofFn fun i => (M.t2 i).val) = M := by
  have g : ∀ (f : Fin M.F → Fin M.F) (i : Fin M.F),
      (List.ofFn fun i => (f i).val).getD i 0 % M.F = (f i).val := by
    intro f i
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, Nat.mod_eq_of_lt (f i).isLt]
  rcases M with ⟨F, t0, t1, t2⟩
  simp only [tableMap, Map.mk.injEq, heq_eq_eq, true_and]
  refine ⟨funext fun i => Fin.ext (g t0 i), funext fun i => Fin.ext (g t1 i),
    funext fun i => Fin.ext (g t2 i)⟩


private theorem flagPair_iff' {n : ℕ} (f g : Fin n → Fin n) :
    (∀ i < (List.ofFn fun j => (f j).val).length,
      ValidFlagPair (List.ofFn fun j => (f j).val) (List.ofFn fun j => (g j).val) i) ↔
      ∀ x, f (g x) = g (f x) ∧ f x ≠ g x := by
  let xs := List.ofFn fun j => (f j).val
  let ys := List.ofFn fun j => (g j).val
  have hl : xs.length = n := List.length_ofFn
  have getX (x : Fin n) : xs.getD x.val 0 = (f x).val := by
    rw [List.getD_eq_getElem _ _ (by rw [hl]; exact x.isLt)]
    simp [xs]
  have getY (x : Fin n) : ys.getD x.val 0 = (g x).val := by
    rw [List.getD_eq_getElem _ _ (by simp [ys])]
    simp [ys]
  change (∀ i < xs.length, ValidFlagPair xs ys i) ↔ _
  constructor
  · intro h x
    have he := h x.val (by rw [hl]; exact x.isLt)
    unfold ValidFlagPair at he
    rw [getX x, getY x, getX (g x), getY (f x)] at he
    exact ⟨Fin.ext he.2, fun h => he.1 (congrArg Fin.val h)⟩
  · intro h i hi
    let x : Fin n := ⟨i, hl ▸ hi⟩
    change xs.getD x.val 0 ≠ ys.getD x.val 0 ∧
      xs.getD (ys.getD x.val 0) 0 = ys.getD (xs.getD x.val 0) 0
    rw [getX x, getY x, getX (g x), getY (f x)]
    exact ⟨fun he => (h x).2 (Fin.ext he), congrArg Fin.val (h x).1⟩

/-- A candidate for the embedding test with `F` flags: three flag tables of `F` entries, then
one flag for each vertex and one for each edge of `H`. -/
def EmbedCand (H : Graph) (F g : ℕ) (ori : Bool) (ws : List ℕ) : Prop :=
  ws.length = 3 * F + H.n + H.m ∧
  (∀ i < (ws.take F).length, ValidFlagImage (ws.take F) i) ∧
  (∀ i < ((ws.drop F).take F).length, ValidFlagImage ((ws.drop F).take F) i) ∧
  (∀ i < ((ws.drop (2 * F)).take F).length, ValidFlagImage ((ws.drop (2 * F)).take F) i) ∧
  (∀ i < (ws.take F).length, ValidFlagPair (ws.take F) ((ws.drop (2 * F)).take F) i) ∧
  MapConds H (tableMap F (ws.take F) ((ws.drop F).take F) ((ws.drop (2 * F)).take F))
    (ws.drop (3 * F)) g ori

/-- A table that passes `checkedFlagInvolution` is the table of its map. -/
private theorem ofFn_of_valid {F : ℕ} {xs : List ℕ} (hl : xs.length = F)
    (hv : ∀ i < xs.length, ValidFlagImage xs i) :
    List.ofFn (fun i : Fin F => xs.getD i 0 % F) = xs :=
  ofFn_getD_mod hl fun i hi => hl ▸ (hv i (hl ▸ hi)).1

private theorem getD_take_of_lt {l : List ℕ} {n u : ℕ} (hu : u < n) :
    (l.take n).getD u 0 = l.getD u 0 := by
  simp [List.getD_eq_getElem?_getD, hu]

private theorem getD_drop' {l : List ℕ} {n i : ℕ} :
    (l.drop n).getD i 0 = l.getD (n + i) 0 := by
  simp [List.getD_eq_getElem?_getD]

/-- An accepted candidate gives an embedding, and an embedding with few flags gives an
accepted candidate whose entries are flags. This is the embedding test of Lemma 10.9 with the
bound of `embedsIn_iff_exists_bounded`. -/
theorem exists_embedCand_iff {H : Graph} (hV : H.IsValid) (g : ℕ) (ori : Bool) :
    (∃ F, 0 < F ∧ F ≤ 4 * (H.n + H.m + g + 1) ∧ ∃ ws : List ℕ, ws.length = 3 * F + H.n + H.m ∧
      (∀ v ∈ ws, v < F) ∧ EmbedCand H F g ori ws) ↔ H.EmbedsIn (2 - (g : ℤ)) (ori = true) := by
  constructor
  · rintro ⟨F, hF, -, ws, -, -, hlen, hv0, hv1, hv2, hp, hc⟩
    wr_set M := tableMap F (ws.take F) ((ws.drop F).take F) ((ws.drop (2 * F)).take F) with hM
    wr_set tl := ws.drop (3 * F) with htl
    have hl0 : (ws.take F).length = F := by simp; wr_omega
    have hl1 : ((ws.drop F).take F).length = F := by simp; wr_omega
    have hl2 : ((ws.drop (2 * F)).take F).length = F := by simp; wr_omega
    have htll : tl.length = H.n + H.m := by simp [htl]; wr_omega
    have e0 : List.ofFn (fun i => (M.t0 i).val) = ws.take F := ofFn_of_valid hl0 hv0
    have e1 : List.ofFn (fun i => (M.t1 i).val) = (ws.drop F).take F := ofFn_of_valid hl1 hv1
    have e2 : List.ofFn (fun i => (M.t2 i).val) = (ws.drop (2 * F)).take F :=
      ofFn_of_valid hl2 hv2
    have i0 := (flagImages_iff M.t0).mp (by rw [e0]; exact hv0)
    have i1 := (flagImages_iff M.t1).mp (by rw [e1]; exact hv1)
    have i2 := (flagImages_iff M.t2).mp (by rw [e2]; exact hv2)
    have ip := (flagPair_iff' M.t0 M.t2).mp (by rw [e0, e2]; exact hp)
    obtain ⟨hbel, heul, hinj1, hinj2, hends, hori, hconn⟩ := hc
    have hlt : ∀ i < H.n + H.m, tl.getD i 0 < F := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact hbel _ (List.getElem_mem _)
    let φ : ℕ → Fin M.F := fun u => ⟨tl.getD u 0 % F, Nat.mod_lt _ hF⟩
    let ψ : Fin H.m → Fin M.F := fun j => ⟨tl.getD (H.n + j) 0 % F, Nat.mod_lt _ hF⟩
    have hφ : ∀ u < H.n, (φ u).val = tl.getD u 0 := fun u hu =>
      Nat.mod_eq_of_lt (hlt u (by wr_omega))
    have hψ : ∀ j : Fin H.m, (ψ j).val = tl.getD (H.n + j) 0 := fun j =>
      Nat.mod_eq_of_lt (hlt _ (by wr_omega))
    refine ⟨M, ⟨hF, fun x => ⟨i0.1 x, i1.1 x, i2.1 x⟩, fun x => ⟨i0.2 x, i1.2 x, i2.2 x⟩, ip,
      hconn⟩, heul, hori, φ, ψ, ?_, ?_, ?_⟩
    · intro u hu v hv hsame
      exact hinj1 u (by simp; wr_omega) v (by simp; wr_omega) (φ u) (φ v)
        (by rw [getD_take_of_lt hu, hφ u hu]) (by rw [getD_take_of_lt hv, hφ v hv])
        (Quot.eqvGen_exact hsame)
    · intro i j hsame
      exact Fin.ext (hinj2 i.val (by simp; wr_omega) j.val (by simp; wr_omega) (ψ i) (ψ j)
        (by rw [getD_drop', hψ i]) (by rw [getD_drop', hψ j]) (Quot.eqvGen_exact hsame))
    · intro j
      have hv1 : (H.edge j).1 < H.n := (hV _ (List.getElem_mem j.isLt)).1
      have hv2 : (H.edge j).2 < H.n := (hV _ (List.getElem_mem j.isLt)).2
      have h := hends j (ψ j) (φ (H.edge j).1) (φ (H.edge j).2) (hψ j).symm
        (hφ _ hv1).symm (hφ _ hv2).symm
      exact ⟨Quot.eqvGen_sound h.1, Quot.eqvGen_sound h.2⟩
  · intro hemb
    obtain ⟨M, hMF, hcl, hχ, ho, φ, ψ, hvi, hei, hends⟩ :=
      (embedsIn_iff_exists_bounded hV (show (2 : ℤ) - g ≤ 2 by wr_omega) ori).mp hemb
    have hg : (2 - ((2 : ℤ) - g)).toNat = g := by wr_omega
    rw [hg] at hMF
    obtain ⟨hF, hinv, hfix, hpair, hconn⟩ := hcl
    let A := List.ofFn fun i => (M.t0 i).val
    let B := List.ofFn fun i => (M.t1 i).val
    let C := List.ofFn fun i => (M.t2 i).val
    let P := List.ofFn (n := H.n) fun u => (φ u).val
    let Q := List.ofFn fun j => (ψ j).val
    have hA : A.length = M.F := List.length_ofFn
    have hB : B.length = M.F := List.length_ofFn
    have hC : C.length = M.F := List.length_ofFn
    have hP : P.length = H.n := List.length_ofFn
    have hQ : Q.length = H.m := List.length_ofFn
    have t0 : (A ++ (B ++ (C ++ (P ++ Q)))).take M.F = A := List.take_left' hA
    have d1 : (A ++ (B ++ (C ++ (P ++ Q)))).drop M.F = B ++ (C ++ (P ++ Q)) :=
      List.drop_left' hA
    have d2 : (A ++ (B ++ (C ++ (P ++ Q)))).drop (2 * M.F) = C ++ (P ++ Q) := by
      rw [two_mul, ← List.drop_drop, d1, List.drop_left' hB]
    have d3 : (A ++ (B ++ (C ++ (P ++ Q)))).drop (3 * M.F) = P ++ Q := by
      rw [show 3 * M.F = 2 * M.F + M.F by wr_omega, ← List.drop_drop, d2, List.drop_left' hC]
    have t1 : ((A ++ (B ++ (C ++ (P ++ Q)))).drop M.F).take M.F = B := by
      rw [d1, List.take_left' hB]
    have t2 : ((A ++ (B ++ (C ++ (P ++ Q)))).drop (2 * M.F)).take M.F = C := by
      rw [d2, List.take_left' hC]
    have hPQ : ∀ i < H.n, (P ++ Q).getD i 0 = (φ i).val := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by simp [hP, hQ]; wr_omega), List.getElem_append_left (by wr_omega)]
      simp [P]
    have hPQ' : ∀ j : Fin H.m, (P ++ Q).getD (H.n + j) 0 = (ψ j).val := fun j => by
      rw [List.getD_eq_getElem _ _ (by simp [hP, hQ]), List.getElem_append_right (by wr_omega)]
      simp [Q, hP]
    refine ⟨M.F, hF, hMF, A ++ (B ++ (C ++ (P ++ Q))), by simp [hA, hB, hC, hP, hQ]; wr_omega,
      fun v hv => ?_, by simp [hA, hB, hC, hP, hQ]; wr_omega, ?_⟩
    · simp only [List.mem_append, List.mem_ofFn, A, B, C, P, Q] at hv
      rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> exact Fin.isLt _
    rw [t0, t1, t2, d3, tableMap_ofFn]
    refine ⟨(flagImages_iff M.t0).mpr ⟨fun x => (hinv x).1, fun x => (hfix x).1⟩,
      (flagImages_iff M.t1).mpr ⟨fun x => (hinv x).2.1, fun x => (hfix x).2.1⟩,
      (flagImages_iff M.t2).mpr ⟨fun x => (hinv x).2.2, fun x => (hfix x).2.2⟩,
      (flagPair_iff' M.t0 M.t2).mpr hpair, ?_, hχ, ?_, ?_, ?_, ho, hconn⟩
    · intro v hv
      simp only [List.mem_append, List.mem_ofFn, P, Q] at hv
      rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> exact Fin.isLt _
    · rw [List.take_left' hP]
      intro u hu v hv x y hx hy hxy
      rw [hP] at hu hv
      have ex : x = φ u := Fin.ext (by rw [← hx]; simp [P, hu])
      have ey : y = φ v := Fin.ext (by rw [← hy]; simp [P, hv])
      subst ex ey
      exact hvi u hu v hv (Quot.eqvGen_sound hxy)
    · rw [List.drop_left' hP]
      intro i hi j hj x y hx hy hxy
      rw [hQ] at hi hj
      have ex : x = ψ ⟨i, hi⟩ :=
        Fin.ext (by rw [← hx]; simp [Q, hi])
      have ey : y = ψ ⟨j, hj⟩ :=
        Fin.ext (by rw [← hy]; simp [Q, hj])
      subst ex ey
      exact congrArg Fin.val (hei _ _ (Quot.eqvGen_sound hxy))
    · intro j x y z hx hy hz
      have hv1 : (H.edge j).1 < H.n := (hV _ (List.getElem_mem j.isLt)).1
      have hv2 : (H.edge j).2 < H.n := (hV _ (List.getElem_mem j.isLt)).2
      have ex : x = ψ j := Fin.ext (by rw [← hx, hPQ'])
      have ey : y = φ (H.edge j).1 := Fin.ext (by rw [← hy, hPQ _ hv1])
      have ez : z = φ (H.edge j).2 := Fin.ext (by rw [← hz, hPQ _ hv2])
      subst ex ey ez
      exact ⟨Quot.eqvGen_exact (hends j).1, Quot.eqvGen_exact (hends j).2⟩


/-- The graph, the number of flags, the surface and the work memory of one round of the
embedding test. -/
structure EmbedData (w : ℕ) where
  H : Graph
  F : ℕ
  g : ℕ
  ori : Bool
  hPtr : ℕ
  wk : ℕ
  hV : H.IsValid
  hF : 0 < F
  hh : hPtr + H.encode.length < 2 ^ w
  hwk : wk + 7 * F + 5 < 2 ^ w
  hfit : 3 * F + H.n + H.m + g + 2 < 2 ^ w

/-- The record at `info` and the memory it points at. -/
def embedFrame {w : ℕ} (d : EmbedData w) (info : ℕ) : Assn :=
  ⌜info + 5 < 2 ^ w⌝ * Assn.list info [d.hPtr, d.F, d.g, d.ori.toNat, d.wk] *
  Assn.list d.hPtr d.H.encode * embedMapWork d.wk d.F

/-- The time of `embedCandTest`. -/
def embedCandCost (F n m : ℕ) : ℕ :=
  3 * (70 * F + 30) + (85 * F + 30) + embedMapCost F n m + 150

/-- Test one candidate of the embedding test. -/
wram_def embedCandTest (inv pair mapTest : ℕ) (info, a, len) {
  hPtr := mem[info]
  nf := mem[info + 1]
  g := mem[info + 2]
  ori := mem[info + 3]
  wk := mem[info + 4]
  hn := mem[hPtr]
  hm := mem[hPtr + 1]
  if len == 3 * nf + hn + hm { skip } else { return 0 }
  b := a + nf
  c := b + nf
  tl := c + nf
  r := inv(a, nf)
  if r == 0 { return 0 }
  r := inv(b, nf)
  if r == 0 { return 0 }
  r := inv(c, nf)
  if r == 0 { return 0 }
  r := pair(a, c, nf)
  if r == 0 { return 0 }
  r := mapTest(hPtr, a, b, c, nf, tl, g, ori, wk)
  return r
}

set_option maxHeartbeats 1600000 in
theorem embedCandTest_meets {w : ℕ} {p : Program} {f inv pair mapTest : ℕ}
    (hp : p.procs[f]? = some (embedCandTest inv pair mapTest))
    (hInv : Meets w p inv (checkedFlagInvolutionSpec w))
    (hPair : Meets w p pair (checkedFlagPairSpec w))
    (hMap : Meets w p mapTest (embedMapTestSpec w)) :
    Meets w p f (depthCandidateSpec w (embedFrame (w := w))
      (fun d ws => EmbedCand d.H d.F d.g d.ori ws) (fun d _ => embedCandCost d.F d.H.n d.H.m)) := by
  sep_enter ⟨d, info, ws⟩ with ha
  sep_apply (show embedFrame d info = ⌜info + 5 < 2 ^ w⌝ *
    Assn.list info [d.hPtr, d.F, d.g, d.ori.toNat, d.wk] *
    Assn.list d.hPtr d.H.encode * embedMapWork d.wk d.F from rfl)
  have hinfo : info + 5 < 2 ^ w := by assumption
  have hV := d.hV
  have hF := d.hF
  have hh := d.hh
  have hwk := d.hwk
  have hfit := d.hfit
  obtain ⟨e0, e1, elen, -⟩ := graph_encode_getD'' d.H
  have g0 : d.H.encode[0]'(by wr_omega) = d.H.n := by rw [← e0, List.getD_eq_getElem]
  have g1 : d.H.encode[1]'(by wr_omega) = d.H.m := by rw [← e1, List.getD_eq_getElem]
  have hEM : 300 ≤ embedMapCost d.F d.H.n d.H.m := by unfold embedMapCost; wr_omega
  unfold embedCandCost
  sep_step; simp only [List.getElem_cons_zero] at hhPtr; subst hhPtr
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hnf; subst hnf
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hg; subst hg
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hori; subst hori
  sep_step; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hwk_1; subst hwk_1
  sep_step
  have hhn' := hhn.trans g0
  subst hhn'
  sep_step
  have hhm' := hhm.trans g1
  subst hhm'
  sep_step
  · have hlen : ws.length = 3 * d.F + d.H.n + d.H.m := by assumption
    have hl0 : (ws.take d.F).length = d.F := by simp; wr_omega
    have hl1 : ((ws.drop d.F).take d.F).length = d.F := by simp; wr_omega
    have hl2 : ((ws.drop (2 * d.F)).take d.F).length = d.F := by simp; wr_omega
    have hl3 : (ws.drop (3 * d.F)).length = d.H.n + d.H.m := by simp; wr_omega
    have hws : ws.take d.F ++ ((ws.drop d.F).take d.F ++ ((ws.drop (2 * d.F)).take d.F ++
        ws.drop (3 * d.F))) = ws := by
      have f2 : ws.drop (3 * d.F) = (ws.drop (2 * d.F)).drop d.F := by
        rw [List.drop_drop]; congr 1; wr_omega
      have f1 : ws.drop (2 * d.F) = (ws.drop d.F).drop d.F := by
        rw [List.drop_drop]; congr 1; wr_omega
      rw [f2, List.take_append_drop, f1, List.take_append_drop, List.take_append_drop]
    have hsplit : Assn.list a ws = Assn.list a (ws.take d.F) *
        (Assn.list (a + d.F) ((ws.drop d.F).take d.F) *
        (Assn.list (a + d.F + d.F) ((ws.drop (2 * d.F)).take d.F) *
        Assn.list (a + d.F + d.F + d.F) (ws.drop (3 * d.F)))) := by
      conv_lhs => rw [← hws]
      rw [Assn.list_append, Assn.list_append, Assn.list_append, hl0, hl1, hl2]
    sep_apply hsplit
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step from (ws.take d.F) with _ hr0 hv0
    sep_step
    · sep_apply hsplit.symm
      sep_run
      all_goals first
        | exact ⟨fun h => by wr_omega, fun h => by have := hv0.mpr h.2.1; wr_omega⟩
        | (unfold embedFrame; sep_entail)
    have hV0 := hv0.mp (by wr_omega)
    sep_step
    sep_step from ((ws.drop d.F).take d.F) with _ hr1 hv1
    sep_step
    · sep_apply hsplit.symm
      sep_run
      all_goals first
        | exact ⟨fun h => by wr_omega, fun h => by have := hv1.mpr h.2.2.1; wr_omega⟩
        | (unfold embedFrame; sep_entail)
    have hV1 := hv1.mp (by wr_omega)
    sep_step
    sep_step from ((ws.drop (2 * d.F)).take d.F) with _ hr2 hv2
    sep_step
    · sep_apply hsplit.symm
      sep_run
      all_goals first
        | exact ⟨fun h => by wr_omega, fun h => by have := hv2.mpr h.2.2.2.1; wr_omega⟩
        | (unfold embedFrame; sep_entail)
    have hV2 := hv2.mp (by wr_omega)
    sep_step
    sep_step from (ws.take d.F, (ws.drop (2 * d.F)).take d.F) with _ hr3 hvp
    sep_step
    · sep_apply hsplit.symm
      sep_run
      all_goals first
        | exact ⟨fun h => by wr_omega, fun h => by have := hvp.mpr h.2.2.2.2.1; wr_omega⟩
        | (unfold embedFrame; sep_entail)
    have hVP := hvp.mp (by wr_omega)
    sep_step
    wr_set M := tableMap d.F (ws.take d.F) ((ws.drop d.F).take d.F) ((ws.drop (2 * d.F)).take d.F)
      with hM
    have e0 : List.ofFn (fun i => (M.t0 i).val) = ws.take d.F := ofFn_of_valid hl0 hV0
    have e1 : List.ofFn (fun i => (M.t1 i).val) = (ws.drop d.F).take d.F := ofFn_of_valid hl1 hV1
    have e2 : List.ofFn (fun i => (M.t2 i).val) = (ws.drop (2 * d.F)).take d.F :=
      ofFn_of_valid hl2 hV2
    have i0 := (flagImages_iff M.t0).mp (by rw [e0]; exact hV0)
    have i1 := (flagImages_iff M.t1).mp (by rw [e1]; exact hV1)
    have i2 := (flagImages_iff M.t2).mp (by rw [e2]; exact hV2)
    have hMF : M.F = d.F := rfl
    sep_apply (show Assn.list a (ws.take d.F) = Assn.list a (List.ofFn fun i => (M.t0 i).val) by
      rw [e0])
    sep_apply (show Assn.list (a + d.F) ((ws.drop d.F).take d.F) =
      Assn.list (a + d.F) (List.ofFn fun i => (M.t1 i).val) by rw [e1])
    sep_apply (show Assn.list (a + d.F + d.F) ((ws.drop (2 * d.F)).take d.F) =
      Assn.list (a + d.F + d.F) (List.ofFn fun i => (M.t2 i).val) by rw [e2])
    have hI0 : Function.Involutive M.t0 := i0.1
    have hI1 : Function.Involutive M.t1 := i1.1
    have hI2 : Function.Involutive M.t2 := i2.1
    sep_step from (d.H, M, ws.drop (3 * d.F), d.g, d.ori) with _ hr4 hmap
    sep_apply (show Assn.list a (List.ofFn fun i => (M.t0 i).val) = Assn.list a (ws.take d.F) by
      rw [e0])
    sep_apply (show Assn.list (a + d.F) (List.ofFn fun i => (M.t1 i).val) =
      Assn.list (a + d.F) ((ws.drop d.F).take d.F) by rw [e1])
    sep_apply (show Assn.list (a + d.F + d.F) (List.ofFn fun i => (M.t2 i).val) =
      Assn.list (a + d.F + d.F) ((ws.drop (2 * d.F)).take d.F) by rw [e2])
    sep_apply hsplit.symm
    simp only [hMF, hl0, hl1, hl2]
    sep_run
    all_goals first
      | exact ⟨fun h => ⟨hlen, hV0, hV1, hV2, hVP, hmap.mp h⟩, fun h => hmap.mpr h.2.2.2.2.2⟩
      | (unfold embedFrame; sep_entail)
  · sep_run
    all_goals first
      | (unfold embedFrame; sep_entail)
      | exact ⟨fun h => by wr_omega, fun h => absurd h.1 (by assumption)⟩


/-- The five work blocks of `embedMapTest` form one block of `7 * F + 5` words. -/
theorem embedMapWork_eq (wk F : ℕ) : embedMapWork wk F = Assn.block wk (7 * F + 5) := by
  have h1 := Assn.block_add wk (F + 1) (3 * F + (2 * F + (4 + F)))
  have h2 := Assn.block_add (wk + (F + 1)) (3 * F) (2 * F + (4 + F))
  have h3 := Assn.block_add (wk + (F + 1) + 3 * F) (2 * F) (4 + F)
  have h4 := Assn.block_add (wk + (F + 1) + 3 * F + 2 * F) 4 F
  rw [show 7 * F + 5 = F + 1 + (3 * F + (2 * F + (4 + F))) by ring, h1, h2, h3, h4,
    show wk + (F + 1) = wk + F + 1 by ring, show wk + F + 1 + 3 * F = wk + 4 * F + 1 by ring,
    show wk + 4 * F + 1 + 2 * F = wk + 6 * F + 1 by ring,
    show wk + 6 * F + 1 + 4 = wk + 6 * F + 5 by ring]
  unfold embedMapWork
  simp only [mul_assoc]

/-- The number of words of work memory of `embedTest`. -/
def embedSpace (n m g : ℕ) : ℕ :=
  5 + (3 * (4 * (n + m + g + 1)) + n + m) + (7 * (4 * (n + m + g + 1)) + 5)

/-- The time of the round of `embedTest` with `F` flags. -/
def embedRoundCost (F n m : ℕ) : ℕ :=
  14 * (3 * F + n + m) + 10 +
    ((embedCandCost F n m + 70 * (3 * F + n + m) + 160) * F ^ (3 * F + n + m) + 50) + 60

/-- The time of `embedTest`. -/
def embedTestCost (n m g : ℕ) : ℕ :=
  (embedRoundCost (4 * (n + m + g + 1)) n m + 10) * (4 * (n + m + g + 1)) + 200

theorem embedRoundCost_mono {F B n m : ℕ} (h : F ≤ B) (hF : 0 < F) :
    embedRoundCost F n m ≤ embedRoundCost B n m := by
  unfold embedRoundCost embedCandCost embedMapCost
  have hB : 1 ≤ B := by wr_omega
  gcongr


/-- Decide whether `H` embeds in the surface of Euler genus `g` that is orientable exactly when
`ori = 1`: try the candidates with `F` flags for `F = 1, …, 4 (n + m + g + 1)`. -/
wram_def embedTest (fill scanE : ℕ) (hPtr, g, ori, work) {
  hn := mem[hPtr]
  hm := mem[hPtr + 1]
  lim := 4 * (hn + hm + g + 1)
  cand := work + 5
  wk := cand + 3 * lim + hn + hm
  t := fill(work, 5, 0)
  mem[work] := hPtr
  mem[work + 2] := g
  mem[work + 3] := ori
  mem[work + 4] := wk
  for k in 0 .. lim {
    nf := k + 1
    mem[work + 1] := nf
    len := 3 * nf + hn + hm
    t := fill(cand, len, 0)
    r := scanE(work, cand, len, nf)
    if r == 1 { return 1 }
  }
  return 0
}

/-- The embedding test decides `Graph.EmbedsIn` (Section 4) for the surface of Euler genus `g`. -/
def embedTestSpec (w : ℕ) : Spec (Graph × ℕ × Bool) where
  pre := fun (H, g, ori) args => ⨆ (hPtr : ℕ) (work : ℕ),
    ⌜args = [hPtr, g, ori.toNat, work] ∧ H.IsValid ∧ hPtr + H.encode.length < 2 ^ w ∧
      work + embedSpace H.n H.m g + 1 < 2 ^ w⌝ *
    Assn.list hPtr H.encode * Assn.block work (embedSpace H.n H.m g) *
    $ (embedTestCost H.n H.m g : ℤ)
  post := fun (H, g, ori) args r => ⨆ (hPtr : ℕ) (work : ℕ),
    ⌜args = [hPtr, g, ori.toNat, work] ∧ r ≤ 1 ∧
      (r = 1 ↔ H.EmbedsIn (2 - (g : ℤ)) (ori = true))⌝ *
    Assn.list hPtr H.encode * Assn.block work (embedSpace H.n H.m g)

set_option maxHeartbeats 1600000 in
theorem embedTest_meets {w : ℕ} {p : Program} {f fill scanE : ℕ}
    (hp : p.procs[f]? = some (embedTest fill scanE))
    (hFill : p.procs[fill]? = some WordRAM.Std.fill)
    (hScan : Meets w p scanE (scanDepthCandidatesSpec w (embedFrame (w := w))
      (fun d ws => EmbedCand d.H d.F d.g d.ori ws) (fun d _ => embedCandCost d.F d.H.n d.H.m))) :
    Meets w p f (embedTestSpec w) := by
  have hFillSpec := WordRAM.Std.fill_meets (w := w) hFill
  sep_enter ⟨H, g, ori⟩ with hV hh hwork
  obtain ⟨e0, e1, elen, -⟩ := graph_encode_getD'' H
  have g0 : H.encode[0]'(by wr_omega) = H.n := by rw [← e0, List.getD_eq_getElem]
  have g1 : H.encode[1]'(by wr_omega) = H.m := by rw [← e1, List.getD_eq_getElem]
  wr_set B := 4 * (H.n + H.m + g + 1) with hB
  have hsp : embedSpace H.n H.m g = 5 + ((3 * B + H.n + H.m) + (7 * B + 5)) := by
    unfold embedSpace; wr_omega
  have hsplit0 : Assn.block work (embedSpace H.n H.m g) = Assn.block work 5 *
      (Assn.block (work + 5) (3 * B + H.n + H.m) *
      Assn.block (work + 5 + (3 * B + H.n + H.m)) (7 * B + 5)) := by
    rw [hsp, Assn.block_add, Assn.block_add, Nat.add_assoc]
  sep_apply hsplit0
  unfold embedTestCost
  sep_step
  have hhn' := hhn.trans g0
  subst hhn'
  sep_step
  have hhm' := hhm.trans g1
  subst hhm'
  sep_step
  sep_step
  sep_step
  rw [← hB] at hlim
  subst hlim hwk
  simp only [← hB]
  sep_apply (show Assn.block work 5 = ⨆ rs : List ℕ, ⌜rs.length = 5⌝ * Assn.list work rs from rfl)
  have hrs : rs.length = 5 := by assumption
  sep_step from (rs, 0)
  rw [hrs]
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply (show Assn.list work (((((List.replicate 5 0).set 0 hPtr).set 2 g).set 3 ori.toNat).set 4
      (work + 5 + 3 * B + H.n + H.m)) =
      Assn.list work [hPtr, 0, g, ori.toNat, work + 5 + 3 * B + H.n + H.m] from rfl)
  have hRB : (0 : ℤ) ≤ embedRoundCost B H.n H.m := by positivity
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[hPtr, g, ori.toNat, work, H.n, H.m, B, work + 5, work + 5 + 3 * B + H.n + H.m, st.1, k,
        st.2.1, st.2.2.1, st.2.2.2],
      k ≤ B ∧ ∀ F, 0 < F → F ≤ k → ∀ ws : List ℕ, ws.length = 3 * F + H.n + H.m →
        (∀ v ∈ ws, v < F) → ¬ EmbedCand H F g ori ws,
      embedRoundCost B H.n H.m * (B - k) + 5,
      [Assn.list hPtr H.encode, Assn.block (work + 5) (3 * B + H.n + H.m),
        Assn.block (work + 5 + (3 * B + H.n + H.m)) (7 * B + 5),
        Assn.list work [hPtr, k, g, ori.toNat, work + 5 + 3 * B + H.n + H.m]]⟩)
    with ⟨oldT, oldNf, oldLen, oldR⟩
  · have hFB : k + 1 ≤ B := by wr_omega
    have hRF := embedRoundCost_mono (n := H.n) (m := H.m) hFB (by wr_omega)
    have hsp' := hsp
    sep_step
    sep_step
    sep_step
    sep_apply (show Assn.list work ([hPtr, k, g, ori.toNat, work + 5 + 3 * B + H.n + H.m].set 1
        (k + 1)) = Assn.list work [hPtr, k + 1, g, ori.toNat, work + 5 + 3 * B + H.n + H.m]
        from rfl)
    have hsplitC : Assn.block (work + 5) (3 * B + H.n + H.m) =
        Assn.block (work + 5) (3 * (k + 1) + H.n + H.m) *
        Assn.block (work + 5 + (3 * (k + 1) + H.n + H.m))
          (3 * B + H.n + H.m - (3 * (k + 1) + H.n + H.m)) := by
      rw [← Assn.block_add]; congr 1; wr_omega
    have hsplitW : Assn.block (work + 5 + (3 * B + H.n + H.m)) (7 * B + 5) =
        embedMapWork (work + 5 + 3 * B + H.n + H.m) (k + 1) *
        Assn.block (work + 5 + 3 * B + H.n + H.m + (7 * (k + 1) + 5))
          (7 * B + 5 - (7 * (k + 1) + 5)) := by
      rw [embedMapWork_eq, ← Assn.block_add, show work + 5 + (3 * B + H.n + H.m) =
        work + 5 + 3 * B + H.n + H.m by wr_omega]
      congr 1; wr_omega
    sep_apply hsplitC
    sep_apply hsplitW
    sep_apply (show Assn.block (work + 5) (3 * (k + 1) + H.n + H.m) = ⨆ cs : List ℕ,
      ⌜cs.length = 3 * (k + 1) + H.n + H.m⌝ * Assn.list (work + 5) cs from rfl)
    have hcs : cs.length = 3 * (k + 1) + H.n + H.m := by assumption
    sep_step from (cs, 0)
    rw [hcs]
    let d : EmbedData w := ⟨H, k + 1, g, ori, hPtr, work + 5 + 3 * B + H.n + H.m, hV,
      by wr_omega, hh, by wr_omega, by wr_omega⟩
    sep_apply (show Assn.list work [hPtr, k + 1, g, ori.toNat, work + 5 + 3 * B + H.n + H.m] *
        Assn.list hPtr H.encode * embedMapWork (work + 5 + 3 * B + H.n + H.m) (k + 1) ≤
        embedFrame d work by unfold embedFrame; sep_entail)
    sep_step from (d, work, 3 * (k + 1) + H.n + H.m, k + 1) with _ hr hgood
    sep_apply (show embedFrame d work = ⌜work + 5 < 2 ^ w⌝ *
      Assn.list work [hPtr, k + 1, g, ori.toNat, work + 5 + 3 * B + H.n + H.m] *
      Assn.list hPtr H.encode * embedMapWork (work + 5 + 3 * B + H.n + H.m) (k + 1) from rfl)
    sep_apply hsplitC.symm
    sep_apply hsplitW.symm
    have hcost : (((embedCandCost (k + 1) H.n H.m + 70 * (3 * (k + 1) + H.n + H.m) + 160) *
        (k + 1) ^ (3 * (k + 1) + H.n + H.m) + 50 : ℕ) : ℤ) + 14 * (3 * (k + 1) + H.n + H.m) + 10 +
        60 ≤ embedRoundCost B H.n H.m := by
      have h : (embedRoundCost (k + 1) H.n H.m : ℤ) ≤ embedRoundCost B H.n H.m := by
        exact_mod_cast hRF
      have e : (embedRoundCost (k + 1) H.n H.m : ℤ) =
          (((embedCandCost (k + 1) H.n H.m + 70 * (3 * (k + 1) + H.n + H.m) + 160) *
          (k + 1) ^ (3 * (k + 1) + H.n + H.m) + 50 : ℕ) : ℤ) + 14 * (3 * (k + 1) + H.n + H.m) +
          10 + 60 := by
        unfold embedRoundCost; push_cast; ring
      wr_linarith
    have hd : (1 : ℤ) ≤ B - k := by wr_omega
    have hm := mul_le_mul_of_nonneg_left hd hRB
    have hdF : d.F = k + 1 := rfl
    have hdH : d.H = H := rfl
    sep_step
    · sep_apply (Assn.list_le_block (a := work)
        (show [hPtr, k + 1, g, ori.toNat, work + 5 + 3 * B + H.n + H.m].length = 5 from rfl))
      sep_apply hsplit0.symm
      sep_run
      all_goals first
        | (refine ⟨fun _ => ?_, fun _ => rfl⟩
           obtain ⟨ws, hl, hv, hc⟩ := hgood.mp (by assumption)
           exact (exists_embedCand_iff hV g ori).mp ⟨k + 1, by wr_omega, hFB, ws, hl, hv, hc⟩)
        | (simp only [hdF, hdH]; push_cast at hcost ⊢; wr_nlinarith only [hcost, hm])
    · sep_run
      all_goals first
        | (intro F hF hFk ws hl hv hc
           rcases Nat.lt_or_eq_of_le hFk with hlt | rfl
           · exact hinv_1 F hF (by wr_omega) ws hl hv hc
           · exact (by assumption : r ≠ 1) (hgood.mpr ⟨ws, hl, hv, hc⟩))
        | (simp only [hdF, hdH]; push_cast at hcost ⊢; wr_nlinarith only [hcost, hm])
  · sep_apply (Assn.list_le_block (a := work)
      (show [hPtr, B, g, ori.toNat, work + 5 + 3 * B + H.n + H.m].length = 5 from rfl))
    sep_apply hsplit0.symm
    sep_run
    refine ⟨fun h => by wr_omega, fun h => False.elim ?_⟩
    obtain ⟨F, hF, hFB, ws, hl, hv, hc⟩ := (exists_embedCand_iff hV g ori).mpr h
    exact hinv_1 F hF hFB ws hl hv hc

end MinorDecomp

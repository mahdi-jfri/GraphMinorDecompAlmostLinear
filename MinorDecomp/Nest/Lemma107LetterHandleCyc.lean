module

public import MinorDecomp.Nest.Lemma107LetterHandleLayers
public import MinorDecomp.Nest.Lemma107LetterHandleRun
import all MinorDecomp.Nest.PlanarLayersMixed
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# The level cycles of a handle exist

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) draws the level cycles of a
handle from the middles of four paths and four arcs of a cycle (`LetterHandleCycles`). Here we build
them, as for a crosscap (`letterCrossCycles_exists`).

Around the cycle of level `i` the radial paths meet it in the order of `letterHandleAll`: the `X`
radial paths of `A`, those of `B`, the `Y` radial paths of `A` backwards, those of `B` backwards,
and the gap radial paths (`lemma_10_3_part2_order`). With paths `a = 2 + i` and `b = 8n - 3 - i`,
the eight contacts used by the cycle come in the order

`XA(a) < XA(b) < XB(a) < XB(b) < YA(b) < YA(a) < YB(b) < YB(a)`.

The four arcs run from `XA(b)` to `XB(a)`, from `XB(b)` to `YA(b)`, from `YA(a)` to `YB(b)`, and
from `YB(a)` around to `XA(a)`. So the arcs are disjoint, and each holds exactly two of the eight
contacts, its ends.

To see that the eight parts of the cycle meet only at their ends, we give each part a range of
places on the cycle and, for a middle, its path. A point of a part other than its last point lies
on the cycle only at a place in the range of the part, and off the cycle only on the path of the
part. The ranges are disjoint and the paths are distinct.
-/

namespace MinorDecomp

private theorem letterHandle_Pmid_sub_full {radX radY pushRail : Path} {a1 bx b1 by_ : ℕ}
    (ha1 : a1 < bx) (hb1 : b1 < by_)
    (hbx : bx + 1 < radX.verts.length) (hby : by_ + 1 < radY.verts.length)
    (hrail_ne : pushRail.verts ≠ [])
    (hrail_f : pushRail.first = radX.verts[bx]'(Nat.lt_of_succ_lt hbx))
    (hrail_l : pushRail.last = radY.verts[by_]'(Nat.lt_of_succ_lt hby))
    {v : ℕ} (hv : v ∈ (radX.subpath a1 bx).verts ∨ v ∈ pushRail.verts ∨ v ∈ (radY.subpath b1 by_).verts) :
    v ∈ (letterMid radX 0 bx pushRail radY 0 by_).verts := by
  have hPa0 : (radX.subpath 0 bx).verts ≠ [] := fun h => by
    have := congrArg List.length h; simp [Path.subpath_verts_length] at this
  have hPb0 : (radY.subpath 0 by_).reverse.verts ≠ [] := fun h => by
    have := congrArg List.length h; simp [Path.reverse, Path.subpath_verts_length] at this
  have hPa_l : (radX.subpath 0 bx).last = pushRail.first :=
    (Path.subpath_last (Nat.zero_le _) (Nat.lt_of_succ_lt hbx)).trans hrail_f.symm
  have hPm_l : ((radX.subpath 0 bx).append pushRail).last = (radY.subpath 0 by_).reverse.first := by
    rw [Path.append_last hPa0 hrail_ne hPa_l, Path.reverse_first (by
        intro h; have := congrArg List.length h; simp [Path.subpath_verts_length] at this),
      Path.subpath_last (Nat.zero_le _) (Nat.lt_of_succ_lt hby)]
    exact hrail_l
  have hPaPm_ne : ((radX.subpath 0 bx).append pushRail).verts ≠ [] := fun h => by
    have := congrArg List.length h
    simp only [Path.append, List.length_append, List.length_nil] at this
    exact hPa0 (List.eq_nil_of_length_eq_zero (by wr_omega))
  change v ∈ (((radX.subpath 0 bx).append pushRail).append (radY.subpath 0 by_).reverse).verts
  rw [Path.mem_append_verts_iff hPaPm_ne hPb0 hPm_l, Path.mem_append_verts_iff hPa0 hrail_ne hPa_l]
  rcases hv with h1 | h2 | h3
  · left; left
    obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt ha1) (Nat.lt_of_succ_lt hbx) v).mp h1
    exact (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt hbx) _).mpr
      ⟨q, Nat.zero_le q, hq2, hqlt, rfl⟩
  · exact Or.inl (Or.inr h2)
  · right; simp only [Path.reverse, List.mem_reverse]
    obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt hb1) (Nat.lt_of_succ_lt hby) v).mp h3
    exact (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt hby) _).mpr
      ⟨q, Nat.zero_le q, hq2, hqlt, rfl⟩

private theorem letterHandle_full_sub {radX radY pushRail : Path} {bx by_ v : ℕ}
    (hv : v ∈ (letterMid radX 0 bx pushRail radY 0 by_).verts) :
    v ∈ (radX.subpath 0 bx).verts ∨ v ∈ pushRail.verts ∨ v ∈ (radY.subpath 0 by_).verts := by
  have h1 : ∀ P Q : Path, v ∈ (P.append Q).verts → v ∈ P.verts ∨ v ∈ Q.verts := fun P Q h => by
    simp only [Path.append, List.mem_append] at h
    exact h.elim Or.inl (fun h' => Or.inr ((List.tail_sublist _).subset h'))
  rcases h1 _ _ hv with h12 | h3
  · rcases h1 _ _ h12 with h1' | h2'
    · exact Or.inl h1'
    · exact Or.inr (Or.inl h2')
  · exact Or.inr (Or.inr (List.mem_reverse.mp h3))

private theorem letterHandle_mid_E {radX radY pushRail : Path} {a1 bx b1 by_ : ℕ}
    {OgE Er : Set ℕ}
    (ha1 : a1 < bx) (hb1 : b1 < by_)
    (hbx_e : bx ≤ radX.edges.length) (hby_e : by_ ≤ radY.edges.length)
    (hbx_E : ∀ e ∈ (radX.subpath 0 bx).edges, e ∈ OgE ∨ e ∈ Er)
    (hby_E : ∀ e ∈ (radY.subpath 0 by_).edges, e ∈ OgE ∨ e ∈ Er)
    (hrail_E : ∀ e ∈ pushRail.edges, e ∈ Er) :
    ∀ e ∈ (letterMid radX a1 bx pushRail radY b1 by_).edges, e ∈ OgE ∨ e ∈ Er := by
  intro e he
  simp only [letterMid, Path.append, Path.reverse, List.mem_append, List.mem_reverse] at he
  rcases he with (h1 | h2) | h3
  · obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_edges_iff (le_of_lt ha1) hbx_e e).mp h1
    exact hbx_E _ ((Path.mem_subpath_edges_iff (Nat.zero_le _) hbx_e _).mpr ⟨q, Nat.zero_le _, hq2, hqlt, rfl⟩)
  · exact Or.inr (hrail_E e h2)
  · obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_edges_iff (le_of_lt hb1) hby_e e).mp h3
    exact hby_E _ ((Path.mem_subpath_edges_iff (Nat.zero_le _) hby_e _).mpr ⟨q, Nat.zero_le _, hq2, hqlt, rfl⟩)

private theorem list8_mem_iff {α : Type*} (M0A M0B M1A M1B A1 A2 A3 A4 : Path) (f : Path → List α) (x : α)
    (hf_rev : ∀ P : Path, x ∈ f P.reverse ↔ x ∈ f P) :
    (∃ P ∈ [M0A, A3, M1B.reverse, A2, M0B.reverse, A1, M1A, A4], x ∈ f P) ↔
    (x ∈ f M0A ∨ x ∈ f M0B ∨ x ∈ f M1A ∨ x ∈ f M1B) ∨ ∃ P ∈ [A1, A2, A3, A4], x ∈ f P := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, hf_rev]
  tauto

private lemma handle_cbucket4_eq {qX0A qX0B qX1A qX1B qY0B qY0A qY1B qY1A : ℕ}
    (h12 : qX0A < qX0B) (h23 : qX0B < qX1A) (h34 : qX1A < qX1B)
    (h45 : qX1B < qY0B) (h56 : qY0B < qY0A) (h67 : qY0A < qY1B) (h78 : qY1B < qY1A)
    (m : Fin 4) (q : ℕ)
    (hm : (![fun q => qX0B ≤ q ∧ q ≤ qX1A, fun q => qX1B ≤ q ∧ q ≤ qY0B,
             fun q => qY0A ≤ q ∧ q ≤ qY1B, fun q => qY1A ≤ q ∨ q ≤ qX0A] : Fin 4 → ℕ → Prop) m q) :
    (if q ≤ qX0A then (3 : Fin 4)
     else if q ≤ qX1A then 0
     else if q ≤ qY0B then 1
     else if q ≤ qY1B then 2
     else 3) = m := by
  fin_cases m <;> simp at hm <;> split_ifs <;> first | rfl | wr_omega

private lemma handle_bucket8_eq {qX0A qX0B qX1A qX1B qY0B qY0A qY1B qY1A : ℕ}
    (h12 : qX0A < qX0B) (h23 : qX0B < qX1A) (h34 : qX1A < qX1B)
    (h45 : qX1B < qY0B) (h56 : qY0B < qY0A) (h67 : qY0A < qY1B) (h78 : qY1B < qY1A)
    (j : Fin 8) (q : ℕ)
    (hj : (![fun q => q = qX0A, fun q => qY0A ≤ q ∧ q < qY1B, fun q => q = qY1B,
             fun q => qX1B ≤ q ∧ q < qY0B, fun q => q = qY0B, fun q => qX0B ≤ q ∧ q < qX1A,
             fun q => q = qX1A, fun q => qY1A ≤ q ∨ q < qX0A] : Fin 8 → ℕ → Prop) j q) :
    (if q < qX0A then (7 : Fin 8)
     else if q ≤ qX0A then 0
     else if q < qX1A then 5
     else if q ≤ qX1A then 6
     else if q < qY0B then 3
     else if q ≤ qY0B then 4
     else if q < qY1B then 1
     else if q ≤ qY1B then 2
     else 7) = j := by
  have hT : ∀ {p : Prop} [Decidable p] {x y : Fin 8}, p → (if p then x else y) = x :=
    fun h => by simp [h]
  have hF : ∀ {p : Prop} [Decidable p] {x y : Fin 8}, ¬ p → (if p then x else y) = y :=
    fun h => by simp [h]
  fin_cases j <;> simp at hj
  · rw [hF (by wr_omega), hT (by wr_omega)]; rfl
  · rw [hF (by wr_omega), hF (by wr_omega), hF (by wr_omega), hF (by wr_omega),
        hF (by wr_omega), hF (by wr_omega), hT (by wr_omega)]; rfl
  · rw [hF (by wr_omega), hF (by wr_omega), hF (by wr_omega), hF (by wr_omega),
        hF (by wr_omega), hF (by wr_omega), hF (by wr_omega), hT (by wr_omega)]; rfl
  · rw [hF (by wr_omega), hF (by wr_omega), hF (by wr_omega), hF (by wr_omega),
        hT (by wr_omega)]; rfl
  · rw [hF (by wr_omega), hF (by wr_omega), hF (by wr_omega), hF (by wr_omega),
        hF (by wr_omega), hT (by wr_omega)]; rfl
  · rw [hF (by wr_omega), hF (by wr_omega), hT (by wr_omega)]; rfl
  · rw [hF (by wr_omega), hF (by wr_omega), hF (by wr_omega), hT (by wr_omega)]; rfl
  · rcases hj with h | h
    · rw [hF (by wr_omega), hF (by wr_omega), hF (by wr_omega), hF (by wr_omega),
          hF (by wr_omega), hF (by wr_omega), hF (by wr_omega), hF (by wr_omega)]; rfl
    · rw [hT h]; rfl

private lemma handle_arc_gap_no {qX0A qX0B qX1A qX1B qY0B qY0A qY1B qY1A : ℕ}
    (h12 : qX0A < qX0B) (h23 : qX0B < qX1A) (h34 : qX1A < qX1B)
    (h45 : qX1B < qY0B) (h56 : qY0B < qY0A) (h67 : qY0A < qY1B) (h78 : qY1B < qY1A)
    (m : Fin 4) (q : ℕ)
    (hm : (![fun q => qX0B ≤ q ∧ q ≤ qX1A, fun q => qX1B ≤ q ∧ q ≤ qY0B,
             fun q => qY0A ≤ q ∧ q ≤ qY1B, fun q => qY1A ≤ q ∨ q ≤ qX0A] : Fin 4 → ℕ → Prop) m q)
    {q1 q2 : ℕ}
    (hq : (q1 = qX0A ∧ q2 = qX0B) ∨ (q1 = qX1A ∧ q2 = qX1B) ∨
          (q1 = qY0B ∧ q2 = qY0A) ∨ (q1 = qY1B ∧ q2 = qY1A))
    (h1 : q1 < q) (h2 : q < q2) : False := by
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases m <;> simp at hm <;> wr_omega

private lemma mem_fin2_pair_iff {α : Type*} {kA kB : α} (P : Fin 2 → α → Prop) :
    (P 0 kA ∨ P 0 kB ∨ P 1 kA ∨ P 1 kB) ↔ ∃ φ : Fin 2, ∃ k ∈ ([kA, kB] : List α), P φ k := by
  constructor
  · rintro (h | h | h | h)
    · exact ⟨0, kA, List.mem_cons_self .., h⟩
    · exact ⟨0, kB, List.mem_cons_of_mem _ (List.mem_cons_self ..), h⟩
    · exact ⟨1, kA, List.mem_cons_self .., h⟩
    · exact ⟨1, kB, List.mem_cons_of_mem _ (List.mem_cons_self ..), h⟩
  · rintro ⟨φ, k, hk, hm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    fin_cases φ <;> rcases hk with rfl | rfl
    · exact Or.inl hm
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr (Or.inl hm))
    · exact Or.inr (Or.inr (Or.inr hm))

private structure HandleLevelProps (G : Graph) (Cori : Cycle) (CrV CrE : List ℕ) (rot : ℕ)
    (qX0A qX0B qX1A qX1B qY0B qY0A qY1B qY1A : ℕ)
    (M0A M0B M1A M1B arc1 arc2 arc3 arc4 : Path) (D : Cycle) : Prop where
  harc_all : ∀ m : Fin 4,
    let A := (![arc1, arc2, arc3, arc4] : Fin 4 → Path) m
    A.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
    2 ≤ A.verts.length ∧
    (∀ v ∈ A.verts, v ∈ CrV) ∧
    (∀ e ∈ A.edges, e ∈ CrE)
  harc_pos : ∀ (m : Fin 4) v, v ∈ ((![arc1, arc2, arc3, arc4] : Fin 4 → Path) m).verts ↔
    ∃ (q : ℕ) (hq : q < Cori.verts.length),
      (![fun q => qX0B ≤ q ∧ q ≤ qX1A,
         fun q => qX1B ≤ q ∧ q ≤ qY0B,
         fun q => qY0A ≤ q ∧ q ≤ qY1B,
         fun q => qY1A ≤ q ∨ q ≤ qX0A] : Fin 4 → ℕ → Prop) m q ∧
      (Cori.verts.rotate rot)[q]'(by rw [List.length_rotate]; exact hq) = v
  harc1 : arc1.first = M0B.first ∧ arc1.last = M1A.first
  harc2 : arc2.first = M1B.first ∧ arc2.last = M0B.last
  harc3 : arc3.first = M0A.last ∧ arc3.last = M1B.last
  harc4 : arc4.first = M1A.last ∧ arc4.last = M0A.first
  harc_vdisj : ∀ m m' : Fin 4, m ≠ m' →
    Disjoint {v | v ∈ ((![arc1, arc2, arc3, arc4] : Fin 4 → Path) m).verts}
             {v | v ∈ ((![arc1, arc2, arc3, arc4] : Fin 4 → Path) m').verts}
  hD_cyc : D.IsCycleIn G
  hD_verts : ∀ v, v ∈ D.verts ↔
    (v ∈ M0A.verts ∨ v ∈ M0B.verts ∨ v ∈ M1A.verts ∨ v ∈ M1B.verts) ∨
    ∃ P ∈ [arc1, arc2, arc3, arc4], v ∈ P.verts
  hD_edges : ∀ e, e ∈ D.edges ↔
    (e ∈ M0A.edges ∨ e ∈ M0B.edges ∨ e ∈ M1A.edges ∨ e ∈ M1B.edges) ∨
    ∃ P ∈ [arc1, arc2, arc3, arc4], e ∈ P.edges

private theorem letterHandle_one_level {G : Graph} {Cori : Cycle} {CrV CrE : List ℕ} {rot : ℕ}
    {qX0A qX0B qX1A qX1B qY0B qY0A qY1B qY1A : ℕ}
    {M0A M0B M1A M1B : Path} {F0A F0B F1A F1B : Set ℕ}
    (hCori : Cori.IsCycleIn G)
    (hCori_v : ∀ v, v ∈ Cori.verts ↔ v ∈ CrV)
    (hCori_e : ∀ e, e ∈ Cori.edges ↔ e ∈ CrE)
    (hc12 : qX0A < qX0B) (hc23 : qX0B < qX1A) (hc34 : qX1A < qX1B)
    (hc45 : qX1B < qY0B) (hc56 : qY0B < qY0A) (hc67 : qY0A < qY1B)
    (hc78 : qY1B < qY1A) (hc8L : qY1A < Cori.verts.length)
    (hM_path : ∀ m : Fin 4, ((![M0A, M0B, M1A, M1B] : Fin 4 → Path) m).IsPathIn G {v | v < G.n} {e | e < G.m})
    (hM_len2 : ∀ m : Fin 4, 2 ≤ ((![M0A, M0B, M1A, M1B] : Fin 4 → Path) m).verts.length)
    (hM_fl :
      M0A.first = (Cori.verts.rotate rot)[qX0A]'(by rw [List.length_rotate]; wr_omega) ∧
      M0A.last  = (Cori.verts.rotate rot)[qY0A]'(by rw [List.length_rotate]; wr_omega) ∧
      M0B.first = (Cori.verts.rotate rot)[qX0B]'(by rw [List.length_rotate]; wr_omega) ∧
      M0B.last  = (Cori.verts.rotate rot)[qY0B]'(by rw [List.length_rotate]; wr_omega) ∧
      M1A.first = (Cori.verts.rotate rot)[qX1A]'(by rw [List.length_rotate]; wr_omega) ∧
      M1A.last  = (Cori.verts.rotate rot)[qY1A]'(by rw [List.length_rotate]; wr_omega) ∧
      M1B.first = (Cori.verts.rotate rot)[qX1B]'(by rw [List.length_rotate]; wr_omega) ∧
      M1B.last  = (Cori.verts.rotate rot)[qY1B]'(by rw [List.length_rotate]; wr_omega))
    (hM_in : ∀ m : Fin 4, ∀ v ∈ ((![M0A, M0B, M1A, M1B] : Fin 4 → Path) m).inner, v ∉ CrV)
    (hM_e : ∀ m : Fin 4, ∀ e ∈ ((![M0A, M0B, M1A, M1B] : Fin 4 → Path) m).edges, e ∉ CrE)
    (hM_sub : ∀ m : Fin 4, ∀ v ∈ ((![M0A, M0B, M1A, M1B] : Fin 4 → Path) m).verts,
      v ∈ (![F0A, F0B, F1A, F1B] : Fin 4 → Set ℕ) m)
    (hF_disj : ∀ a b : Fin 4, a ≠ b →
      Disjoint ((![F0A, F0B, F1A, F1B] : Fin 4 → Set ℕ) a)
               ((![F0A, F0B, F1A, F1B] : Fin 4 → Set ℕ) b)) :
    let arc1 := cycleArcPath Cori ((rot + qX0B) % Cori.verts.length) ((rot + qX1A) % Cori.verts.length)
    let arc2 := cycleArcPath Cori ((rot + qX1B) % Cori.verts.length) ((rot + qY0B) % Cori.verts.length)
    let arc3 := cycleArcPath Cori ((rot + qY0A) % Cori.verts.length) ((rot + qY1B) % Cori.verts.length)
    let arc4 := cycleArcPath Cori ((rot + qY1A) % Cori.verts.length) ((rot + qX0A) % Cori.verts.length)
    let D := gluePathsToCycle [M0A, arc3, M1B.reverse, arc2, M0B.reverse, arc1, M1A, arc4]
    HandleLevelProps G Cori CrV CrE rot qX0A qX0B qX1A qX1B qY0B qY0A qY1B qY1A
      M0A M0B M1A M1B arc1 arc2 arc3 arc4 D := by
  dsimp only
  let arc1 := cycleArcPath Cori ((rot + qX0B) % Cori.verts.length) ((rot + qX1A) % Cori.verts.length)
  let arc2 := cycleArcPath Cori ((rot + qX1B) % Cori.verts.length) ((rot + qY0B) % Cori.verts.length)
  let arc3 := cycleArcPath Cori ((rot + qY0A) % Cori.verts.length) ((rot + qY1B) % Cori.verts.length)
  let arc4 := cycleArcPath Cori ((rot + qY1A) % Cori.verts.length) ((rot + qX0A) % Cori.verts.length)
  have h1_props := rotArcFwd_props hCori rot hc23 (by wr_omega)
  have h2_props := rotArcFwd_props hCori rot hc45 (by wr_omega)
  have h3_props := rotArcFwd_props hCori rot hc67 (by wr_omega)
  have h4_props := rotArcWrap_props hCori rot (show qX0A < qY1A by wr_omega) hc8L
  have hrot_inj : ∀ (q q' : ℕ) (hq : q < (Cori.verts.rotate rot).length)
      (hq' : q' < (Cori.verts.rotate rot).length),
      (Cori.verts.rotate rot)[q]'hq = (Cori.verts.rotate rot)[q']'hq' → q = q' :=
    fun q q' hq hq' h => (List.Nodup.getElem_inj_iff (List.nodup_rotate.mpr hCori.2.2.1)).mp h
  let arcs : Fin 4 → Path := ![arc1, arc2, arc3, arc4]
  let crng : Fin 4 → ℕ → Prop := ![
    fun q => qX0B ≤ q ∧ q ≤ qX1A,
    fun q => qX1B ≤ q ∧ q ≤ qY0B,
    fun q => qY0A ≤ q ∧ q ≤ qY1B,
    fun q => qY1A ≤ q ∨ q ≤ qX0A]
  let qend : Fin 4 → ℕ := ![qX1A, qY0B, qY1B, qX0A]
  have hqend_lt : ∀ m, qend m < Cori.verts.length := fun m => by fin_cases m <;> simp [qend] <;> wr_omega
  have harc_pos : ∀ (m : Fin 4) v, v ∈ (arcs m).verts ↔
      ∃ (q : ℕ) (hq : q < Cori.verts.length), crng m q ∧
        (Cori.verts.rotate rot)[q]'(by rw [List.length_rotate]; exact hq) = v := fun m v => by
    fin_cases m
    · exact (h1_props.2.2.2.2.1 v).trans (by simp [crng, and_assoc])
    · exact (h2_props.2.2.2.2.1 v).trans (by simp [crng, and_assoc])
    · exact (h3_props.2.2.2.2.1 v).trans (by simp [crng, and_assoc])
    · exact h4_props.2.2.2.2.1 v
  have harc_last : ∀ m, (arcs m).last =
      (Cori.verts.rotate rot)[qend m]'(by rw [List.length_rotate]; exact hqend_lt m) := fun m => by
    fin_cases m
    exacts [h1_props.2.2.2.1, h2_props.2.2.2.1, h3_props.2.2.2.1, h4_props.2.2.2.1]
  have harc_path : ∀ m, (arcs m).IsPathIn G {v | v < G.n} {e | e < G.m} := fun m => by
    fin_cases m; exacts [h1_props.1, h2_props.1, h3_props.1, h4_props.1]
  have harc_len2 : ∀ m, 2 ≤ (arcs m).verts.length := fun m => by
    fin_cases m; exacts [h1_props.2.1, h2_props.2.1, h3_props.2.1, h4_props.2.1]
  have harc_eC : ∀ m, ∀ e ∈ (arcs m).edges, e ∈ CrE := fun m e he => (hCori_e e).mp (by
    fin_cases m; exacts [h1_props.2.2.2.2.2 e he, h2_props.2.2.2.2.2 e he,
      h3_props.2.2.2.2.2 e he, h4_props.2.2.2.2.2 e he])
  have harc_inC : ∀ m, ∀ v ∈ (arcs m).verts, v ∈ CrV := fun m v hv => by
    obtain ⟨q, hq, _, rfl⟩ := (harc_pos m v).mp hv
    exact (hCori_v _).mp (List.mem_rotate.mp (List.getElem_mem _))
  have hcrng_disj : ∀ (m m' : Fin 4) q, crng m q → crng m' q → m = m' := fun m m' q hm hm' =>
    (handle_cbucket4_eq hc12 hc23 hc34 hc45 hc56 hc67 hc78 m q hm).symm.trans
      (handle_cbucket4_eq hc12 hc23 hc34 hc45 hc56 hc67 hc78 m' q hm')
  have harc_vdisj : ∀ (m m' : Fin 4), m ≠ m' →
      Disjoint {v | v ∈ (arcs m).verts} {v | v ∈ (arcs m').verts} := fun m m' hmm =>
    Set.disjoint_left.mpr fun v h1 h2 => hmm (by
      obtain ⟨q, hq, hqm, hqv⟩ := (harc_pos m v).mp h1
      obtain ⟨q', hq', hqm', hqv'⟩ := (harc_pos m' v).mp h2
      have := hrot_inj _ _ _ _ (hqv.trans hqv'.symm); subst this
      exact hcrng_disj m m' q hqm hqm')
  have harc_drop : ∀ m v, v ∈ (arcs m).verts.dropLast →
      ∃ (q : ℕ) (hq : q < Cori.verts.length), crng m q ∧ q ≠ qend m ∧
        (Cori.verts.rotate rot)[q]'(by rw [List.length_rotate]; exact hq) = v := fun m v hv => by
    obtain ⟨hv1, hne⟩ := letter_mem_dropLast (harc_path m).2.1 (harc_path m).1 hv
    obtain ⟨q, hq, hqm, hqv⟩ := (harc_pos m v).mp hv1
    refine ⟨q, hq, hqm, fun h => hne ?_, hqv⟩
    rw [harc_last, ← hqv]; subst h; rfl
  let Ms : Fin 4 → Path := ![M0A, M0B, M1A, M1B]
  let Fs : Fin 4 → Set ℕ := ![F0A, F0B, F1A, F1B]
  let qM_f : Fin 4 → ℕ := ![qX0A, qX0B, qX1A, qX1B]
  let qM_l : Fin 4 → ℕ := ![qY0A, qY0B, qY1A, qY1B]
  have hM_f : ∀ m : Fin 4, (Ms m).first =
      (Cori.verts.rotate rot)[qM_f m]'(by rw [List.length_rotate]; fin_cases m <;> simp [qM_f] <;> wr_omega) :=
    fun m => by fin_cases m <;> simp [Ms, qM_f, hM_fl]
  have hM_l : ∀ m : Fin 4, (Ms m).last =
      (Cori.verts.rotate rot)[qM_l m]'(by rw [List.length_rotate]; fin_cases m <;> simp [qM_l] <;> wr_omega) :=
    fun m => by fin_cases m <;> simp [Ms, qM_l, hM_fl]
  have hM_C_only : ∀ (m : Fin 4) v, v ∈ (Ms m).verts → v ∈ CrV → v = (Ms m).first ∨ v = (Ms m).last :=
    fun m v hv hC => by
      by_cases hf : v = (Ms m).first
      · exact Or.inl hf
      · by_cases hl : v = (Ms m).last
        · exact Or.inr hl
        · exact (hM_in m v ((Path.mem_inner_iff (hM_path m).2.1 (hM_path m).1 v).mpr ⟨hv, hf, hl⟩) hC).elim
  have hmidF : ∀ (m : Fin 4) v, v ∈ (Ms m).verts.dropLast →
      (v ∈ CrV → ∃ (q : ℕ) (hq : q < Cori.verts.length), q = qM_f m ∧
        (Cori.verts.rotate rot)[q]'(by rw [List.length_rotate]; exact hq) = v) ∧ v ∈ Fs m := fun m v hv => by
    obtain ⟨hv1, hne⟩ := letter_mem_dropLast (hM_path m).2.1 (hM_path m).1 hv
    refine ⟨fun hC => ?_, hM_sub m v hv1⟩
    rcases hM_C_only m v hv1 hC with hf | hl
    · exact ⟨qM_f m, by fin_cases m <;> simp [qM_f] <;> wr_omega, rfl, (hM_f m).symm.trans hf.symm⟩
    · exact (hne hl).elim
  have hmidR : ∀ (m : Fin 4) v, v ∈ (Ms m).reverse.verts.dropLast →
      (v ∈ CrV → ∃ (q : ℕ) (hq : q < Cori.verts.length), q = qM_l m ∧
        (Cori.verts.rotate rot)[q]'(by rw [List.length_rotate]; exact hq) = v) ∧ v ∈ Fs m := fun m v hv => by
    have hrp := Path.reverse_isPathIn (hM_path m)
    obtain ⟨hv1, hne⟩ := letter_mem_dropLast hrp.2.1 hrp.1 hv
    have hv1' : v ∈ (Ms m).verts := List.mem_reverse.mp hv1
    refine ⟨fun hC => ?_, hM_sub m v hv1'⟩
    rcases hM_C_only m v hv1' hC with hf | hl
    · exact (hne (hf.trans (Path.reverse_last (hM_path m).1).symm)).elim
    · exact ⟨qM_l m, by fin_cases m <;> simp [qM_l] <;> wr_omega, rfl, (hM_l m).symm.trans hl.symm⟩
  let segs : List Path := [M0A, arc3, M1B.reverse, arc2, M0B.reverse, arc1, M1A, arc4]
  let rng : Fin 8 → ℕ → Prop := ![
    fun q => q = qX0A,
    fun q => qY0A ≤ q ∧ q < qY1B,
    fun q => q = qY1B,
    fun q => qX1B ≤ q ∧ q < qY0B,
    fun q => q = qY0B,
    fun q => qX0B ≤ q ∧ q < qX1A,
    fun q => q = qX1A,
    fun q => qY1A ≤ q ∨ q < qX0A]
  let rail : Fin 8 → Option (Fin 4) := ![some 0, none, some 3, none, some 1, none, some 2, none]
  let arcOf : Fin 8 → Option (Fin 4) := ![none, some 2, none, some 1, none, some 0, none, some 3]
  have hseg : ∀ (j : Fin 8) v, v ∈ (segs[j.1]'j.2).verts.dropLast →
      (v ∈ CrV → ∃ (q : ℕ) (hq : q < Cori.verts.length), rng j q ∧
        (Cori.verts.rotate rot)[q]'(by rw [List.length_rotate]; exact hq) = v) ∧
      (v ∉ CrV → ∃ r, rail j = some r ∧ v ∈ Fs r) := fun j v hv => by
    fin_cases j
    · obtain ⟨h1, h2⟩ := hmidF 0 v hv; exact ⟨h1, fun _ => ⟨0, rfl, h2⟩⟩
    · refine ⟨fun _ => ?_, fun hC => (hC (harc_inC 2 v ((List.dropLast_sublist _).subset hv))).elim⟩
      obtain ⟨q, hq, ⟨h1, h2⟩, h3, h4⟩ := harc_drop 2 v hv
      exact ⟨q, hq, ⟨h1, lt_of_le_of_ne h2 h3⟩, h4⟩
    · obtain ⟨h1, h2⟩ := hmidR 3 v hv; exact ⟨h1, fun _ => ⟨3, rfl, h2⟩⟩
    · refine ⟨fun _ => ?_, fun hC => (hC (harc_inC 1 v ((List.dropLast_sublist _).subset hv))).elim⟩
      obtain ⟨q, hq, ⟨h1, h2⟩, h3, h4⟩ := harc_drop 1 v hv
      exact ⟨q, hq, ⟨h1, lt_of_le_of_ne h2 h3⟩, h4⟩
    · obtain ⟨h1, h2⟩ := hmidR 1 v hv; exact ⟨h1, fun _ => ⟨1, rfl, h2⟩⟩
    · refine ⟨fun _ => ?_, fun hC => (hC (harc_inC 0 v ((List.dropLast_sublist _).subset hv))).elim⟩
      obtain ⟨q, hq, ⟨h1, h2⟩, h3, h4⟩ := harc_drop 0 v hv
      exact ⟨q, hq, ⟨h1, lt_of_le_of_ne h2 h3⟩, h4⟩
    · obtain ⟨h1, h2⟩ := hmidF 2 v hv; exact ⟨h1, fun _ => ⟨2, rfl, h2⟩⟩
    · refine ⟨fun _ => ?_, fun hC => (hC (harc_inC 3 v ((List.dropLast_sublist _).subset hv))).elim⟩
      obtain ⟨q, hq, h1 | h1, h3, h4⟩ := harc_drop 3 v hv
      · exact ⟨q, hq, Or.inl h1, h4⟩
      · exact ⟨q, hq, Or.inr (lt_of_le_of_ne h1 h3), h4⟩
  have hrng_disj : ∀ (a b : Fin 8) q, rng a q → rng b q → a = b := fun a b q ha hb =>
    (handle_bucket8_eq hc12 hc23 hc34 hc45 hc56 hc67 hc78 a q ha).symm.trans
      (handle_bucket8_eq hc12 hc23 hc34 hc45 hc56 hc67 hc78 b q hb)
  have hrail_inv : ∀ (a : Fin 8) r, rail a = some r → a = (![0, 4, 6, 2] : Fin 4 → Fin 8) r := fun a r ha => by
    fin_cases a <;> simp [rail] at ha <;> subst ha <;> rfl
  have hrail_inj : ∀ (a b : Fin 8) r, rail a = some r → rail b = some r → a = b :=
    fun a b r ha hb => (hrail_inv a r ha).trans (hrail_inv b r hb).symm
  have harcOf_inv : ∀ (a : Fin 8) m, arcOf a = some m → a = (![5, 3, 1, 7] : Fin 4 → Fin 8) m := fun a m ha => by
    fin_cases a <;> simp [arcOf] at ha <;> subst ha <;> rfl
  have harcOf_inj : ∀ (a b : Fin 8) m, arcOf a = some m → arcOf b = some m → a = b :=
    fun a b m ha hb => (harcOf_inv a m ha).trans (harcOf_inv b m hb).symm
  have hV : ∀ a b : Fin 8, a ≠ b →
      Disjoint {v | v ∈ (segs[a.1]'a.2).verts.dropLast} {v | v ∈ (segs[b.1]'b.2).verts.dropLast} := fun a b hab =>
    Set.disjoint_left.mpr fun v ha hb => by
      have ha' := hseg a v ha; have hb' := hseg b v hb
      by_cases hC : v ∈ CrV
      · obtain ⟨q, hq, hqa, hqv⟩ := ha'.1 hC
        obtain ⟨q', hq', hqb, hqv'⟩ := hb'.1 hC
        have := hrot_inj q q' _ _ (hqv.trans hqv'.symm); subst this
        exact hab (hrng_disj a b q hqa hqb)
      · obtain ⟨r, hr, hvr⟩ := ha'.2 hC
        obtain ⟨r', hr', hvr'⟩ := hb'.2 hC
        by_cases hrr : r = r'
        · subst hrr; exact hab (hrail_inj a b r hr hr')
        · exact Set.disjoint_left.mp (hF_disj r r' hrr) hvr hvr'
  have hseg_e : ∀ (j : Fin 8) e, e ∈ (segs[j.1]'j.2).edges →
      (∃ m, arcOf j = some m ∧ e ∈ (arcs m).edges) ∨ (∃ r, rail j = some r ∧ e ∈ (Ms r).edges) := fun j e he => by
    fin_cases j
    · exact Or.inr ⟨0, rfl, he⟩
    · exact Or.inl ⟨2, rfl, he⟩
    · exact Or.inr ⟨3, rfl, List.mem_reverse.mp he⟩
    · exact Or.inl ⟨1, rfl, he⟩
    · exact Or.inr ⟨1, rfl, List.mem_reverse.mp he⟩
    · exact Or.inl ⟨0, rfl, he⟩
    · exact Or.inr ⟨2, rfl, he⟩
    · exact Or.inl ⟨3, rfl, he⟩
  have hedge_disj : ∀ {P Q : Path} {V1 E1 V2 E2 : Set ℕ}, P.IsPathIn G V1 E1 → Q.IsPathIn G V2 E2 →
      Disjoint {v | v ∈ P.verts} {v | v ∈ Q.verts} → Disjoint {e | e ∈ P.edges} {e | e ∈ Q.edges} :=
    fun hP hQ hd => Set.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp h1
      exact disjoint_paths_no_shared_edge hP hQ hd h2 ⟨q, hq⟩ rfl
  have hE : ∀ a b : Fin 8, a ≠ b →
      Disjoint {e | e ∈ (segs[a.1]'a.2).edges} {e | e ∈ (segs[b.1]'b.2).edges} := fun a b hab =>
    Set.disjoint_left.mpr fun e ha hb => by
      rcases hseg_e a e ha with ⟨m, hm, hem⟩ | ⟨r, hr, her⟩ <;>
        rcases hseg_e b e hb with ⟨m', hm', hem'⟩ | ⟨r', hr', her'⟩
      · by_cases hmm : m = m'
        · subst hmm; exact hab (harcOf_inj a b m hm hm')
        · exact Set.disjoint_left.mp (hedge_disj (harc_path m) (harc_path m') (harc_vdisj m m' hmm)) hem hem'
      · exact hM_e r' e her' (harc_eC m e hem)
      · exact hM_e r e her (harc_eC m' e hem')
      · by_cases hrr : r = r'
        · subst hrr; exact hab (hrail_inj a b r hr hr')
        · exact Set.disjoint_left.mp (hedge_disj (hM_path r) (hM_path r')
            (Set.disjoint_left.mpr fun v h1 h2 => Set.disjoint_left.mp (hF_disj r r' hrr) (hM_sub r v h1) (hM_sub r' v h2)))
            her her'
  have hD_props := gluePathsToCycle_isCycleIn (segs := segs) (by show 2 ≤ 8; wr_omega)
    (fun idx => by
      fin_cases idx
      · exact hM_path 0
      · exact harc_path 2
      · exact Path.reverse_isPathIn (hM_path 3)
      · exact harc_path 1
      · exact Path.reverse_isPathIn (hM_path 1)
      · exact harc_path 0
      · exact hM_path 2
      · exact harc_path 3)
    (fun idx => by
      fin_cases idx
      · exact hM_len2 0
      · exact h3_props.2.1
      · show 2 ≤ M1B.reverse.verts.length; rw [show M1B.reverse.verts.length = M1B.verts.length from List.length_reverse]; exact hM_len2 3
      · exact h2_props.2.1
      · show 2 ≤ M0B.reverse.verts.length; rw [show M0B.reverse.verts.length = M0B.verts.length from List.length_reverse]; exact hM_len2 1
      · exact h1_props.2.1
      · exact hM_len2 2
      · exact h4_props.2.1)
    (fun idx => by
      fin_cases idx
      · exact hM_fl.2.1.trans h3_props.2.2.1.symm
      · exact h3_props.2.2.2.1.trans (hM_fl.2.2.2.2.2.2.2.symm.trans (Path.reverse_first (hM_path 3).1).symm)
      · exact (Path.reverse_last (hM_path 3).1).trans (hM_fl.2.2.2.2.2.2.1.trans h2_props.2.2.1.symm)
      · exact h2_props.2.2.2.1.trans (hM_fl.2.2.2.1.symm.trans (Path.reverse_first (hM_path 1).1).symm)
      · exact (Path.reverse_last (hM_path 1).1).trans (hM_fl.2.2.1.trans h1_props.2.2.1.symm)
      · exact h1_props.2.2.2.1.trans hM_fl.2.2.2.2.1.symm
      · exact hM_fl.2.2.2.2.2.1.trans h4_props.2.2.1.symm
      · simp only [segs, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMod, List.getElem_cons_zero]
        exact h4_props.2.2.2.1.trans hM_fl.1.symm)
    (fun a b hab => hV ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ (fun h => hab (Fin.ext (Fin.mk.inj h))))
    (fun a b hab => hE ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ (fun h => hab (Fin.ext (Fin.mk.inj h))))
  refine ⟨fun m => ⟨harc_path m, harc_len2 m, harc_inC m, harc_eC m⟩, harc_pos,
    ⟨h1_props.2.2.1.trans hM_fl.2.2.1.symm, h1_props.2.2.2.1.trans hM_fl.2.2.2.2.1.symm⟩,
    ⟨h2_props.2.2.1.trans hM_fl.2.2.2.2.2.2.1.symm, h2_props.2.2.2.1.trans hM_fl.2.2.2.1.symm⟩,
    ⟨h3_props.2.2.1.trans hM_fl.2.1.symm, h3_props.2.2.2.1.trans hM_fl.2.2.2.2.2.2.2.symm⟩,
    ⟨h4_props.2.2.1.trans hM_fl.2.2.2.2.2.1.symm, h4_props.2.2.2.1.trans hM_fl.1.symm⟩,
    harc_vdisj, hD_props.1,
    fun v => (hD_props.2.1 v).trans (list8_mem_iff M0A M0B M1A M1B arc1 arc2 arc3 arc4 Path.verts v fun _ => List.mem_reverse),
    fun e => (hD_props.2.2 e).trans (list8_mem_iff M0A M0B M1A M1B arc1 arc2 arc3 arc4 Path.edges e fun _ => List.mem_reverse)⟩

@[expose] public section

/-- **The level cycles of a handle exist** (`ABA^RB^R`, Lemma 10.7). The input is
that of `letterCrossCycles_exists` for two families, with the radial paths around the society in the
order of `letterHandleAll`. For each level we take the contacts of all radial paths with the cycle
in order (`lemma_10_3_part2_order`), the middles of the four paths at the cycle
(`railMiddleAtRing_mixed`), and the four arcs of the cycle between them. -/
theorem letterHandleCycles_exists {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s n : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {g : Fin s} (hg_room : g.1 + 3 * n + 3 < s)
    (rc : RingCropData T hR arcChoice hN g)
    (radX radY : Fin 2 → Fin (8 * n) → Path)
    (hRadX_orth : ∀ φ (k : Fin (8 * n)), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX φ k))
    (hRadY_orth : ∀ φ (k : Fin (8 * n)), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY φ k))
    (bx by_ : Fin 2 → Fin (8 * n) → ℕ)
    (hbx : ∀ φ k, bx φ k + 1 < (radX φ k).verts.length)
    (hby : ∀ φ k, by_ φ k + 1 < (radY φ k).verts.length)
    (hbx_Cg : ∀ φ k, (radX φ k).verts[bx φ k]'(Nat.lt_of_succ_lt (hbx φ k)) ∈ (C g).verts)
    (hby_Cg : ∀ φ k, (radY φ k).verts[by_ φ k]'(Nat.lt_of_succ_lt (hby φ k)) ∈ (C g).verts)
    (E_rect : Fin 2 → Set ℕ)
    (hbx_E : ∀ φ (k : Fin (8 * n)), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ ((radX φ k).subpath 0 (bx φ k)).edges,
        e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect φ)
    (hby_E : ∀ φ (k : Fin (8 * n)), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ ((radY φ k).subpath 0 (by_ φ k)).edges,
        e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect φ)
    (railSub : Fin 2 → Fin (8 * n) → Path)
    (hrailSub_path : ∀ φ k, (railSub φ k).IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n}
      {e | e < rc.S_g.graph.m})
    (hrailSub_proper : ∀ φ k, ∀ v ∈ (railSub φ k).inner, v ∉ rc.S_g.sites)
    (hrailSub_first : ∀ φ k, rc.emb.vEmb (railSub φ k).first =
      (radX φ k).verts[bx φ k]'(Nat.lt_of_succ_lt (hbx φ k)))
    (hrailSub_last : ∀ φ k, rc.emb.vEmb (railSub φ k).last =
      (radY φ k).verts[by_ φ k]'(Nat.lt_of_succ_lt (hby φ k)))
    (hrailSub_Erect : ∀ φ (k : Fin (8 * n)), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ (rc.emb.pushPath (railSub φ k)).edges, e ∈ E_rect φ)
    (hbx_disj_self : ∀ φ k, ∀ v ∈ ((radX φ k).subpath 0 (bx φ k)).verts,
      v ∈ (rc.emb.pushPath (railSub φ k)).verts →
        v = (radX φ k).verts[bx φ k]'(Nat.lt_of_succ_lt (hbx φ k)))
    (hby_disj_self : ∀ φ k, ∀ v ∈ ((radY φ k).subpath 0 (by_ φ k)).verts,
      v ∈ (rc.emb.pushPath (railSub φ k)).verts →
        v = (radY φ k).verts[by_ φ k]'(Nat.lt_of_succ_lt (hby φ k)))
    (hfull_disj : ∀ φ ψ (k₁ k₂ : Fin (8 * n)), (φ ≠ ψ ∨ k₁ ≠ k₂) →
      Disjoint {v | v ∈ (letterMid (radX φ k₁) 0 (bx φ k₁) (rc.emb.pushPath (railSub φ k₁))
        (radY φ k₁) 0 (by_ φ k₁)).verts}
        {v | v ∈ (letterMid (radX ψ k₂) 0 (bx ψ k₂) (rc.emb.pushPath (railSub ψ k₂))
          (radY ψ k₂) 0 (by_ ψ k₂)).verts})
    {gG : ℕ} (radG : Fin gG → Path)
    (hG_orth : ∀ j : Fin gG, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG j))
    (hAll_disj : ∀ a b : Fin (letterHandleAll radX radY radG).length, a ≠ b →
      Disjoint {v | v ∈ (letterHandleAll radX radY radG)[a].verts}
        {v | v ∈ (letterHandleAll radX radY radG)[b].verts})
    (hAll_cyc : CyclicSublist ((letterHandleAll radX radY radG).map Path.first) S.sites) :
    Nonempty (LetterHandleCycles T hR arcChoice hn hN hg_room rc radX radY bx by_ hbx hby
      (fun φ k => rc.emb.pushPath (railSub φ k)) E_rect radG) := by
  classical
  let fullRail (φ : Fin 2) (k : Fin (8 * n)) : Path :=
    letterMid (radX φ k) 0 (bx φ k) (rc.emb.pushPath (railSub φ k)) (radY φ k) 0 (by_ φ k)
  let K := 4 * (8 * n) + gG
  have hK_pos : 0 < K := by wr_omega
  have hall_len : (letterHandleAll radX radY radG).length = K := letterHandleAll_length _ _ _
  let R_all : Fin K → Path := fun t => (letterHandleAll radX radY radG)[t.1]'(hall_len.symm ▸ t.2)
  have hget : ∀ (a b : ℕ) (ha : a < (letterHandleAll radX radY radG).length)
      (hb : b < (letterHandleAll radX radY radG).length), a = b →
      (letterHandleAll radX radY radG)[a]'ha = (letterHandleAll radX radY radG)[b]'hb := by
    intros; subst_vars; rfl
  let idxX (φ : Fin 2) (k : Fin (8 * n)) : Fin K := ⟨φ.1 * (8 * n) + k.1, by
    have := k.2; have : φ.1 * (8 * n) ≤ 1 * (8 * n) := Nat.mul_le_mul_right _ (by wr_omega); wr_omega⟩
  let idxY (φ : Fin 2) (k : Fin (8 * n)) : Fin K := ⟨(2 + φ.1) * (8 * n) + (8 * n - 1 - k.1), by
    have := k.2; have : (2 + φ.1) * (8 * n) ≤ 3 * (8 * n) := Nat.mul_le_mul_right _ (by wr_omega); wr_omega⟩
  let idxG (j : Fin gG) : Fin K := ⟨4 * (8 * n) + j.1, by have := j.2; wr_omega⟩
  have hX0 : ∀ k, (idxX 0 k).1 = k.1 := fun k => by simp [idxX]
  have hX1 : ∀ k, (idxX 1 k).1 = 8 * n + k.1 := fun k => by simp [idxX]
  have hY0 : ∀ k, (idxY 0 k).1 = 2 * (8 * n) + (8 * n - 1 - k.1) := fun k => by simp [idxY]
  have hY1 : ∀ k, (idxY 1 k).1 = 3 * (8 * n) + (8 * n - 1 - k.1) := fun k => by simp [idxY]
  have hR_X : ∀ φ k, R_all (idxX φ k) = radX φ k := fun φ k => by
    fin_cases φ
    · exact (hget _ _ _ _ (by simp [idxX])).trans (letterHandleAll_getX0 k)
    · exact (hget _ _ _ _ (by simp [idxX])).trans (letterHandleAll_getX1 k)
  have hR_Y : ∀ φ k, R_all (idxY φ k) = radY φ k := fun φ k => by
    fin_cases φ
    · exact (hget _ _ _ _ (by simp [idxY])).trans (letterHandleAll_getY0 k)
    · exact (hget _ _ _ _ (by simp [idxY])).trans (letterHandleAll_getY1 k)
  have hR_G : ∀ j, R_all (idxG j) = radG j := fun j => letterHandleAll_getG j
  have hR_orth : ∀ t : Fin K, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_all t) := fun t => by
    have hP : R_all t ∈ letterHandleAll radX radY radG := List.getElem_mem _
    simp only [letterHandleAll, List.mem_append, List.mem_reverse, List.mem_ofFn] at hP
    rcases hP with (((⟨k, h⟩ | ⟨k, h⟩) | ⟨k, h⟩) | ⟨k, h⟩) | ⟨j, h⟩
    · rw [← h]; exact hRadX_orth 0 k
    · rw [← h]; exact hRadX_orth 1 k
    · rw [← h]; exact hRadY_orth 0 k
    · rw [← h]; exact hRadY_orth 1 k
    · rw [← h]; exact hG_orth j
  have hR_disj : ∀ a b : Fin K, a ≠ b → Disjoint {v | v ∈ (R_all a).verts} {v | v ∈ (R_all b).verts} :=
    fun a b hab => hAll_disj ⟨a.1, hall_len.symm ▸ a.2⟩ ⟨b.1, hall_len.symm ▸ b.2⟩
      (fun h => hab (Fin.ext (Fin.mk.inj h)))
  have hR_cyc : CyclicSublist (List.ofFn fun t : Fin K => (R_all t).first) S.sites := by
    have heq : List.ofFn (fun t : Fin K => (R_all t).first) = (letterHandleAll radX radY radG).map Path.first :=
      List.ext_getElem (by rw [List.length_ofFn, List.length_map, hall_len]) fun i _ _ => by
        simp only [R_all, List.getElem_ofFn, List.getElem_map]
    rw [heq]; exact hAll_cyc
  have hXY_disj : ∀ φ k, Disjoint {v | v ∈ (radX φ k).verts} {v | v ∈ (radY φ k).verts} := fun φ k => by
    have := hR_disj (idxX φ k) (idxY φ k) (fun h => by
      have h1 := congrArg Fin.val h; dsimp only [idxX, idxY] at h1
      have := k.2; have : φ.1 * (8 * n) ≤ 1 * (8 * n) := Nat.mul_le_mul_right _ (by wr_omega)
      have : 2 * (8 * n) ≤ (2 + φ.1) * (8 * n) := Nat.mul_le_mul_right _ (by wr_omega); wr_omega)
    rwa [hR_X, hR_Y] at this
  have hΓg_cyc : T.map.IsCycle rc.Γ_g :=
    rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  have htrim : ∀ j : Fin gG, ∃ (fg : ℕ) (hfg : fg < (radG j).verts.length),
      let Pout := (radG j).subpath 0 fg
      (radG j).verts[fg]'hfg ∈ rc.Ω_g ∧ (radG j).verts[fg]'hfg ∈ (C g).verts ∧
      (∀ t (ht : t < fg), (radG j).verts[t]'(Nat.lt_trans ht hfg) ∉ rc.Ω_g) ∧
      Pout.IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
      (∀ r : Fin s, g < r → IsOrthogonalToCycle Pout (C r) ∧
        (∀ v, (v ∈ Pout.verts ∧ v ∈ (C r).verts) ↔ (v ∈ (radG j).verts ∧ v ∈ (C r).verts))) := fun j => by
    obtain ⟨fg, hfg, hΩ, hCg, hPout, _, _, hnotI, hr⟩ :=
      trimGapRadialAtCrop T hR hCyl arcChoice hs hN rc (hG_orth j)
    refine ⟨fg, hfg, hΩ, hCg, fun t ht hvΩ => hnotI t ht
      ((T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep).2.2.1 ▸ (rc.hΩ_track _).mp hvΩ).1,
      hPout, fun r hgr => ⟨(hr r hgr).1, (hr r hgr).2.1⟩⟩
  choose fg hfg hfg_Ω hfg_Cg hfg_pre hG_out hG_rings using htrim
  let ringAt (i : Fin (3 * n + 3)) : Fin s := ⟨g.1 + 1 + i.1, by have := i.2; wr_omega⟩
  have hring_gt : ∀ i : Fin (3 * n + 3), g < ringAt i := fun i => Fin.mk_lt_mk.mpr (by wr_omega)
  let Cori (i : Fin (3 * n + 3)) : Cycle :=
    T.orientedCycle hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i))
  have hCori_cyc : ∀ i, (Cori i).IsCycleIn S.graph := fun i =>
    T.orientedCycle_isCycleIn hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i))
  have hCori_verts_iff : ∀ i v, v ∈ (Cori i).verts ↔ v ∈ (C (ringAt i)).verts := fun i v => by
    change v ∈ (T.orientedCycle hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i))).verts ↔ _
    rw [T.orientedCycle_verts]; unfold TracedMap.orientedVerts; split_ifs <;> simp
  have hCori_edges_iff : ∀ i e, e ∈ (Cori i).edges ↔ e ∈ (C (ringAt i)).edges := fun i e =>
    T.mem_orientedCycle_edges_iff hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i)) e
  have horder_i : ∀ i : Fin (3 * n + 3),
      ∃ (rot : ℕ) (lo hi : Fin K → ℕ),
        (∀ t : Fin K, lo t ≤ hi t ∧ hi t < (Cori i).verts.length) ∧
        (∀ t₁ t₂ : Fin K, t₁ < t₂ → hi t₁ < lo t₂) ∧
        (∀ t : Fin K, ∀ v : ℕ, (v ∈ (R_all t).verts ∧ v ∈ (C (ringAt i)).verts) ↔
          ∃ q, lo t ≤ q ∧ q ≤ hi t ∧ ∃ hq : q < ((Cori i).verts.rotate rot).length,
            ((Cori i).verts.rotate rot)[q]'hq = v) := fun i => by
    obtain ⟨⟨rot, lo, hi, _, hle, hlt, hiff⟩, _⟩ :=
      T.lemma_10_3_part2_order hR hCyl hS.2.1 arcChoice hs hN hK_pos R_all hR_orth hR_disj hR_cyc (ringAt i)
    exact ⟨rot, lo, hi, hle, hlt, hiff⟩
  choose rot lo hi hlo_le hhi_lt hcontact_iff using horder_i
  have hmid := fun (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) =>
    railMiddleAtRing_mixed T hR hCyl arcChoice hs hN (hring_gt i) rc Set.univ (hRadX_orth φ k)
      (hRadY_orth φ k) (hXY_disj φ k) (hbx φ k) (hby φ k) (hbx_Cg φ k) (hby_Cg φ k)
      (fun _ _ => Or.inr trivial) (fun _ _ => Or.inr trivial)
      (hrailSub_path φ k) (hrailSub_first φ k) (hrailSub_last φ k) (hbx_disj_self φ k) (hby_disj_self φ k)
  choose a1 b1 ha1_lt hb1_lt ha1_C hb1_C hPmid_path hPmid_len2 hPmid_f hPmid_l hPmid_v hPmid_I
    hPmid_in hPmid_e using hmid
  let Pmid (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) : Path :=
    letterMid (radX φ k) (a1 i φ k) (bx φ k) (rc.emb.pushPath (railSub φ k)) (radY φ k) (b1 i φ k) (by_ φ k)
  have hPmid_sub_full : ∀ i φ k v, v ∈ (Pmid i φ k).verts → v ∈ (fullRail φ k).verts := fun i φ k v hv => by
    refine letterHandle_Pmid_sub_full (ha1_lt i φ k) (hb1_lt i φ k) (hbx φ k) (hby φ k)
      (by simp [SocietyEmbed.pushPath, (hrailSub_path φ k).1]) ?_ ?_ ((hPmid_v i φ k v).mp hv)
    · cases hv' : (railSub φ k).verts with
      | nil => exact ((hrailSub_path φ k).1 hv').elim
      | cons x xs => simpa [SocietyEmbed.pushPath, Path.first, hv'] using hrailSub_first φ k
    · have hpos := List.length_pos_of_ne_nil (hrailSub_path φ k).1
      have hll : (rc.emb.pushPath (railSub φ k)).last = rc.emb.vEmb (railSub φ k).last := by
        rw [path_last_eq_end' (by simp [SocietyEmbed.pushPath]; exact hpos), path_last_eq_end' hpos]
        simp [SocietyEmbed.pushPath]
      exact hll.trans (hrailSub_last φ k)
  have hqX_ex : ∀ i φ k, ∃ q, lo i (idxX φ k) ≤ q ∧ q ≤ hi i (idxX φ k) ∧
      ∃ hq : q < ((Cori i).verts.rotate (rot i)).length,
        ((Cori i).verts.rotate (rot i))[q]'hq = (radX φ k).verts[a1 i φ k]'(Nat.lt_trans
          (ha1_lt i φ k) (Nat.lt_of_succ_lt (hbx φ k))) :=
    fun i φ k => (hcontact_iff i (idxX φ k) _).mp ⟨by rw [hR_X φ k]; exact List.getElem_mem _, ha1_C i φ k⟩
  have hqY_ex : ∀ i φ k, ∃ q, lo i (idxY φ k) ≤ q ∧ q ≤ hi i (idxY φ k) ∧
      ∃ hq : q < ((Cori i).verts.rotate (rot i)).length,
        ((Cori i).verts.rotate (rot i))[q]'hq = (radY φ k).verts[b1 i φ k]'(Nat.lt_trans
          (hb1_lt i φ k) (Nat.lt_of_succ_lt (hby φ k))) :=
    fun i φ k => (hcontact_iff i (idxY φ k) _).mp ⟨by rw [hR_Y φ k]; exact List.getElem_mem _, hb1_C i φ k⟩
  choose qX hqX_lo hqX_hi hqX_lt hqX_eq using hqX_ex
  choose qY hqY_lo hqY_hi hqY_lt hqY_eq using hqY_ex
  have hqY_ltL : ∀ i φ k, qY i φ k < (Cori i).verts.length := fun i φ k => by
    have := hqY_lt i φ k; rwa [List.length_rotate] at this
  let kA (i : Fin (3 * n + 3)) : Fin (8 * n) := letterRailA hn i
  let kB (i : Fin (3 * n + 3)) : Fin (8 * n) := letterRailB hn i
  have hAB : ∀ i, (kA i).1 < (kB i).1 := fun i => by
    have := i.2; dsimp only [kA, kB, letterRailA, letterRailB]; wr_omega
  have hpos_lt : ∀ i (t₁ t₂ : Fin K) (q₁ q₂ : ℕ), t₁.1 < t₂.1 → q₁ ≤ hi i t₁ → lo i t₂ ≤ q₂ → q₁ < q₂ :=
    fun i t₁ t₂ q₁ q₂ h h1 h2 => by have := hhi_lt i t₁ t₂ (Fin.lt_def.mpr h); wr_omega
  have hc12 : ∀ i, qX i 0 (kA i) < qX i 0 (kB i) := fun i =>
    hpos_lt i _ _ _ _ (by rw [hX0, hX0]; exact hAB i) (hqX_hi i 0 _) (hqX_lo i 0 _)
  have hc23 : ∀ i, qX i 0 (kB i) < qX i 1 (kA i) := fun i =>
    hpos_lt i _ _ _ _ (by rw [hX0, hX1]; have := (kB i).2; wr_omega) (hqX_hi i 0 _) (hqX_lo i 1 _)
  have hc34 : ∀ i, qX i 1 (kA i) < qX i 1 (kB i) := fun i =>
    hpos_lt i _ _ _ _ (by rw [hX1, hX1]; have := hAB i; wr_omega) (hqX_hi i 1 _) (hqX_lo i 1 _)
  have hc45 : ∀ i, qX i 1 (kB i) < qY i 0 (kB i) := fun i =>
    hpos_lt i _ _ _ _ (by rw [hX1, hY0]; have := (kB i).2; wr_omega) (hqX_hi i 1 _) (hqY_lo i 0 _)
  have hc56 : ∀ i, qY i 0 (kB i) < qY i 0 (kA i) := fun i =>
    hpos_lt i _ _ _ _ (by rw [hY0, hY0]; have := (kB i).2; have := hAB i; wr_omega) (hqY_hi i 0 _) (hqY_lo i 0 _)
  have hc67 : ∀ i, qY i 0 (kA i) < qY i 1 (kB i) := fun i =>
    hpos_lt i _ _ _ _ (by rw [hY0, hY1]; have := (kB i).2; wr_omega) (hqY_hi i 0 _) (hqY_lo i 1 _)
  have hc78 : ∀ i, qY i 1 (kB i) < qY i 1 (kA i) := fun i =>
    hpos_lt i _ _ _ _ (by rw [hY1, hY1]; have := (kB i).2; have := hAB i; wr_omega) (hqY_hi i 1 _) (hqY_lo i 1 _)
  have hc8L : ∀ i, qY i 1 (kA i) < (Cori i).verts.length := fun i => hqY_ltL i 1 _
  -- Build each level via `letterHandle_one_level`!
  let arc1 (i : Fin (3 * n + 3)) : Path :=
    cycleArcPath (Cori i) ((rot i + qX i 0 (kB i)) % (Cori i).verts.length)
      ((rot i + qX i 1 (kA i)) % (Cori i).verts.length)
  let arc2 (i : Fin (3 * n + 3)) : Path :=
    cycleArcPath (Cori i) ((rot i + qX i 1 (kB i)) % (Cori i).verts.length)
      ((rot i + qY i 0 (kB i)) % (Cori i).verts.length)
  let arc3 (i : Fin (3 * n + 3)) : Path :=
    cycleArcPath (Cori i) ((rot i + qY i 0 (kA i)) % (Cori i).verts.length)
      ((rot i + qY i 1 (kB i)) % (Cori i).verts.length)
  let arc4 (i : Fin (3 * n + 3)) : Path :=
    cycleArcPath (Cori i) ((rot i + qY i 1 (kA i)) % (Cori i).verts.length)
      ((rot i + qX i 0 (kA i)) % (Cori i).verts.length)
  let D (i : Fin (3 * n + 3)) : Cycle :=
    gluePathsToCycle [Pmid i 0 (kA i), arc3 i, (Pmid i 1 (kB i)).reverse, arc2 i,
      (Pmid i 0 (kB i)).reverse, arc1 i, Pmid i 1 (kA i), arc4 i]
  have hLev : ∀ i : Fin (3 * n + 3),
      HandleLevelProps S.graph (Cori i) (C (ringAt i)).verts (C (ringAt i)).edges (rot i)
        (qX i 0 (kA i)) (qX i 0 (kB i)) (qX i 1 (kA i)) (qX i 1 (kB i))
        (qY i 0 (kB i)) (qY i 0 (kA i)) (qY i 1 (kB i)) (qY i 1 (kA i))
        (Pmid i 0 (kA i)) (Pmid i 0 (kB i)) (Pmid i 1 (kA i)) (Pmid i 1 (kB i))
        (arc1 i) (arc2 i) (arc3 i) (arc4 i) (D i) := fun i =>
    letterHandle_one_level (hCori_cyc i) (hCori_verts_iff i) (hCori_edges_iff i)
      (hc12 i) (hc23 i) (hc34 i) (hc45 i) (hc56 i) (hc67 i) (hc78 i) (hc8L i)
      (fun m => by fin_cases m <;> exact hPmid_path i _ _)
      (fun m => by fin_cases m <;> exact hPmid_len2 i _ _)
      ⟨(hPmid_f i 0 (kA i)).trans (hqX_eq i 0 (kA i)).symm,
       (hPmid_l i 0 (kA i)).trans (hqY_eq i 0 (kA i)).symm,
       (hPmid_f i 0 (kB i)).trans (hqX_eq i 0 (kB i)).symm,
       (hPmid_l i 0 (kB i)).trans (hqY_eq i 0 (kB i)).symm,
       (hPmid_f i 1 (kA i)).trans (hqX_eq i 1 (kA i)).symm,
       (hPmid_l i 1 (kA i)).trans (hqY_eq i 1 (kA i)).symm,
       (hPmid_f i 1 (kB i)).trans (hqX_eq i 1 (kB i)).symm,
       (hPmid_l i 1 (kB i)).trans (hqY_eq i 1 (kB i)).symm⟩
      (fun m v hv => by fin_cases m <;> exact (hPmid_in i _ _ v hv).1)
      (fun m e he => by fin_cases m <;> exact (hPmid_e i _ _ e he).2.1)
      (F0A := {v | v ∈ (fullRail 0 (kA i)).verts}) (F0B := {v | v ∈ (fullRail 0 (kB i)).verts})
      (F1A := {v | v ∈ (fullRail 1 (kA i)).verts}) (F1B := {v | v ∈ (fullRail 1 (kB i)).verts})
      (fun m v hv => by fin_cases m <;> exact hPmid_sub_full i _ _ v hv)
      (fun a b hab => by
        have hneAB : kA i ≠ kB i := fun h => by have := congrArg Fin.val h; have := hAB i; wr_omega
        fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim |
          exact hfull_disj _ _ _ _ (by simp [hneAB, hneAB.symm]))
  let arcs (i : Fin (3 * n + 3)) : Fin 4 → Path := ![arc1 i, arc2 i, arc3 i, arc4 i]
  have hD_cases : ∀ i v, v ∈ (D i).verts →
      (∃ φ k, (k = kA i ∨ k = kB i) ∧ v ∈ (Pmid i φ k).verts) ∨ ∃ m, v ∈ (arcs i m).verts := fun i v hv => by
    rcases ((hLev i).hD_verts v).mp hv with (h | h | h | h) | ⟨P, hP, hm⟩
    · exact Or.inl ⟨0, kA i, Or.inl rfl, h⟩
    · exact Or.inl ⟨0, kB i, Or.inr rfl, h⟩
    · exact Or.inl ⟨1, kA i, Or.inl rfl, h⟩
    · exact Or.inl ⟨1, kB i, Or.inr rfl, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl
      · exact Or.inr ⟨0, hm⟩
      · exact Or.inr ⟨1, hm⟩
      · exact Or.inr ⟨2, hm⟩
      · exact Or.inr ⟨3, hm⟩
  have hD_ecases : ∀ i e, e ∈ (D i).edges →
      (∃ φ k, (k = kA i ∨ k = kB i) ∧ e ∈ (Pmid i φ k).edges) ∨ ∃ m, e ∈ (arcs i m).edges := fun i e he => by
    rcases ((hLev i).hD_edges e).mp he with (h | h | h | h) | ⟨P, hP, hm⟩
    · exact Or.inl ⟨0, kA i, Or.inl rfl, h⟩
    · exact Or.inl ⟨0, kB i, Or.inr rfl, h⟩
    · exact Or.inl ⟨1, kA i, Or.inl rfl, h⟩
    · exact Or.inl ⟨1, kB i, Or.inr rfl, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl
      · exact Or.inr ⟨0, hm⟩
      · exact Or.inr ⟨1, hm⟩
      · exact Or.inr ⟨2, hm⟩
      · exact Or.inr ⟨3, hm⟩
  have hfull_C_iff : ∀ i φ k v, v ∈ (fullRail φ k).verts → v ∈ (C (ringAt i)).verts →
      v ∈ (radX φ k).verts ∨ v ∈ (radY φ k).verts := fun i φ k v hv hC => by
    rcases letterHandle_full_sub hv with h1 | h2 | h3
    · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx φ k)) v).mp h1
      exact Or.inl (List.getElem_mem hqlt)
    · exfalso
      have hvIg := posTrace_inner_to_fullTrace_inner_m T hR arcChoice hN rc
        ((rc.emb.pushPath_isPathIn (hrailSub_path φ k)).2.2.2.1 v h2)
      exact Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (hring_gt i)).1 (Or.inl hvIg) (Or.inr hC)
    · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hby φ k)) v).mp h3
      exact Or.inr (List.getElem_mem hqlt)
  have hCr_edges_Og : ∀ i e, e ∈ (C (ringAt i)).edges → e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges := fun i e he => by
    obtain ⟨_, _, _, _, _, hE_union, _, _, _⟩ := T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    have hu : (C (ringAt i)).edges[k]'hk ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges ∪
        (T.outerSubgraph arcChoice rc.Γ_g).edges := by rw [hE_union]; exact ((hN.grounded (ringAt i)).1.2.2.2.2.2 ⟨k, hk⟩).1
    refine hu.resolve_left fun heI => Set.disjoint_left.mp
      (T.lemma_10_3_part1 hR hCyl arcChoice hN (hring_gt i)).2 ?_ (Or.inr (List.getElem_mem hk))
    left; rcases heI with ⟨idx, hd, hm⟩
    exact ⟨idx, (T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ hd), hm⟩
  have hrot_inj : ∀ i (q q' : ℕ) (hq : q < ((Cori i).verts.rotate (rot i)).length)
      (hq' : q' < ((Cori i).verts.rotate (rot i)).length),
      ((Cori i).verts.rotate (rot i))[q]'hq = ((Cori i).verts.rotate (rot i))[q']'hq' → q = q' :=
    fun i q q' _ _ h => (List.Nodup.getElem_inj_iff (List.nodup_rotate.mpr (hCori_cyc i).2.2.1)).mp h
  have hrail_arc_miss : ∀ i (k : Fin (8 * n)), (kA i).1 < k.1 → k.1 < (kB i).1 → ∀ m (φ : Fin 2),
      Disjoint {v | v ∈ (arcs i m).verts} {v | v ∈ (radX φ k).verts} ∧
      Disjoint {v | v ∈ (arcs i m).verts} {v | v ∈ (radY φ k).verts} := by
    intro i k hlo hhi m
    have := hc12 i; have := hc23 i; have := hc34 i; have := hc45 i; have := hc56 i
    have := hc67 i; have := hc78 i
    have hk := k.2; have hB := (kB i).2
    have hmiss : ∀ (t t1 t2 : Fin K) (q1 q2 : ℕ), t1 < t → t < t2 → q1 ≤ hi i t1 → lo i t2 ≤ q2 →
        (∀ q, (![fun q => qX i 0 (kB i) ≤ q ∧ q ≤ qX i 1 (kA i),
                 fun q => qX i 1 (kB i) ≤ q ∧ q ≤ qY i 0 (kB i),
                 fun q => qY i 0 (kA i) ≤ q ∧ q ≤ qY i 1 (kB i),
                 fun q => qY i 1 (kA i) ≤ q ∨ q ≤ qX i 0 (kA i)] : Fin 4 → ℕ → Prop) m q →
          q1 < q → q < q2 → False) →
        Disjoint {v | v ∈ (arcs i m).verts} {v | v ∈ (R_all t).verts} := fun t t1 t2 q1 q2 h1 h2 hq1 hq2 hno =>
      Set.disjoint_left.mpr fun v hva hvt => by
        obtain ⟨q, hq, hqm, hqv⟩ := ((hLev i).harc_pos m v).mp hva
        obtain ⟨q', hq'lo, hq'hi, _, hq'eq⟩ := (hcontact_iff i t v).mp ⟨hvt, ((hLev i).harc_all m).2.2.1 v hva⟩
        have := hrot_inj i _ _ _ _ (hqv.trans hq'eq.symm)
        have := hhi_lt i t1 t h1; have := hhi_lt i t t2 h2
        exact hno q hqm (by wr_omega) (by wr_omega)
    have hno := fun (q1 q2 : ℕ) hq q hm h1 h2 =>
      handle_arc_gap_no (hc12 i) (hc23 i) (hc34 i) (hc45 i) (hc56 i) (hc67 i) (hc78 i) m q hm (q1 := q1) (q2 := q2) hq h1 h2
    refine Fin.forall_fin_two.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [← hR_X 0 k]
      exact hmiss _ (idxX 0 (kA i)) (idxX 0 (kB i)) _ _
        (Fin.lt_def.mpr (by rw [hX0, hX0]; wr_omega)) (Fin.lt_def.mpr (by rw [hX0, hX0]; wr_omega))
        (hqX_hi i 0 _) (hqX_lo i 0 _) (hno _ _ (Or.inl ⟨rfl, rfl⟩))
    · rw [← hR_Y 0 k]
      exact hmiss _ (idxY 0 (kB i)) (idxY 0 (kA i)) _ _
        (Fin.lt_def.mpr (by rw [hY0, hY0]; wr_omega)) (Fin.lt_def.mpr (by rw [hY0, hY0]; wr_omega))
        (hqY_hi i 0 _) (hqY_lo i 0 _) (hno _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · rw [← hR_X 1 k]
      exact hmiss _ (idxX 1 (kA i)) (idxX 1 (kB i)) _ _
        (Fin.lt_def.mpr (by rw [hX1, hX1]; wr_omega)) (Fin.lt_def.mpr (by rw [hX1, hX1]; wr_omega))
        (hqX_hi i 1 _) (hqX_lo i 1 _) (hno _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · rw [← hR_Y 1 k]
      exact hmiss _ (idxY 1 (kB i)) (idxY 1 (kA i)) _ _
        (Fin.lt_def.mpr (by rw [hY1, hY1]; wr_omega)) (Fin.lt_def.mpr (by rw [hY1, hY1]; wr_omega))
        (hqY_hi i 1 _) (hqY_lo i 1 _) (hno _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have hfull_miss_D : ∀ (i : Fin (3 * n + 3)) φ (k : Fin (8 * n)), (kA i).1 < k.1 →
      k.1 < (kB i).1 → Disjoint {v | v ∈ (fullRail φ k).verts} {v | v ∈ (D i).verts} := fun i φ k hlo hhi =>
    Set.disjoint_left.mpr fun v hvf hvD => by
      rcases hD_cases i v hvD with ⟨ψ, k', hk', hm⟩ | ⟨m, ha⟩
      · refine Set.disjoint_left.mp (hfull_disj φ ψ k k' (Or.inr fun h => ?_)) hvf (hPmid_sub_full i ψ k' v hm)
        rcases hk' with h' | h' <;> (have := congrArg Fin.val (h.trans h'); wr_omega)
      · rcases hfull_C_iff i φ k v hvf (((hLev i).harc_all m).2.2.1 v ha) with hX | hY
        · exact Set.disjoint_left.mp (hrail_arc_miss i k hlo hhi m φ).1 ha hX
        · exact Set.disjoint_left.mp (hrail_arc_miss i k hlo hhi m φ).2 ha hY
  have hD_out_r : ∀ i (r : Fin s), g.1 + 1 + i.1 < r.1 →
      Disjoint {v | v ∈ (D i).verts} {v | v ∈ (C r).verts} ∧
      ∀ v ∈ (D i).verts, v ∈ (T.innerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts := fun i r hr => by
    have hlt : ringAt i < r := Fin.mk_lt_mk.mpr hr
    have hpart := T.lemma_10_3_part1 hR hCyl arcChoice hN hlt
    have hD_closed : ∀ v ∈ (D i).verts, v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i))) (C (ringAt i))).verts := fun v hv => by
      rcases hD_cases i v hv with ⟨φ, k, -, hm⟩ | ⟨m, ha⟩
      · exact Or.inl (hPmid_I i φ k v hm)
      · exact Or.inr (((hLev i).harc_all m).2.2.1 v ha)
    refine ⟨Set.disjoint_left.mpr fun v hvD hvC => Set.disjoint_left.mp hpart.1 (hD_closed v hvD) (Or.inr hvC), fun v hv => ?_⟩
    have hmono := hN.fullTrace_inner_mono arcChoice (le_of_lt hlt)
    rcases hD_cases i v hv with ⟨φ, k, -, hm⟩ | ⟨m, ha⟩
    · exact hmono.1 (hPmid_I i φ k v hm)
    · have hw := ((hLev i).harc_all m).2.2.1 v ha
      have hΓn_cyc := T.fullTrace_isCycle hR (hN.grounded r) (hN.avoids_center r)
      have hV := (T.inner_outer_partition hR hCyl arcChoice hΓn_cyc (hN.separates r)).2.2.2.1
      have hu : v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts ∪
          (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r) (hN.avoids_center r))).verts :=
        hV.symm ▸ (hN.grounded (ringAt i)).1.2.2.2.2.1 v hw
      exact hu.resolve_right fun hO => Set.disjoint_left.mp hpart.1 (Or.inr hw) (Or.inl hO)
  have hD_disj : ∀ i j : Fin (3 * n + 3), i ≠ j → Disjoint {v | v ∈ (D i).verts} {v | v ∈ (D j).verts} := by
    have hpair : ∀ a b : Fin (3 * n + 3), a.1 < b.1 → Disjoint {v | v ∈ (D a).verts} {v | v ∈ (D b).verts} :=
      fun a b hab => Set.disjoint_left.mpr fun v hva hvb => by
        have hb2 := b.2
        rcases hD_cases b v hvb with ⟨φ, k, hk, hm⟩ | ⟨m, ha⟩
        · have hk' : (kA a).1 < k.1 ∧ k.1 < (kB a).1 := by
            rcases hk with rfl | rfl <;> dsimp only [kA, kB, letterRailA, letterRailB] <;> exact ⟨by wr_omega, by wr_omega⟩
          exact Set.disjoint_left.mp (hfull_miss_D a φ k hk'.1 hk'.2) (hPmid_sub_full b φ k v hm) hva
        · exact Set.disjoint_left.mp (hD_out_r a (ringAt b) (by dsimp only [ringAt]; wr_omega)).1 hva
            (((hLev b).harc_all m).2.2.1 v ha)
    intro i j hij
    rcases lt_or_gt_of_ne (fun h : i.1 = j.1 => hij (Fin.ext h)) with h | h
    · exact hpair i j h
    · exact (hpair j i h).symm
  have hgapM : ∀ φ (k : Fin (8 * n)) (j : Fin gG),
      Disjoint {v | v ∈ (fullRail φ k).verts} {v | v ∈ ((radG j).subpath 0 (fg j)).verts} := fun φ k j => by
    have hφ := φ.2; have hk2 := k.2; have hj2 := j.2
    have h1 : φ.1 * (8 * n) ≤ 1 * (8 * n) := Nat.mul_le_mul_right _ (by wr_omega)
    have h2 : (2 + φ.1) * (8 * n) ≤ 3 * (8 * n) := Nat.mul_le_mul_right _ (by wr_omega)
    have hdX : Disjoint {v | v ∈ (radG j).verts} {v | v ∈ (radX φ k).verts} := by
      have := hR_disj (idxG j) (idxX φ k) (fun h => by have := congrArg Fin.val h; dsimp only [idxG, idxX] at this; wr_omega)
      rwa [hR_G, hR_X] at this
    have hdY : Disjoint {v | v ∈ (radG j).verts} {v | v ∈ (radY φ k).verts} := by
      have := hR_disj (idxG j) (idxY φ k) (fun h => by have := congrArg Fin.val h; dsimp only [idxG, idxY] at this; wr_omega)
      rwa [hR_G, hR_Y] at this
    refine Set.disjoint_left.mpr fun v hvf hvG => ?_
    have hvRg : v ∈ (radG j).verts := by
      obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (hfg j) v).mp hvG
      exact List.getElem_mem hqlt
    rcases letterHandle_full_sub hvf with h1 | h2 | h3
    · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx φ k)) v).mp h1
      exact Set.disjoint_left.mp hdX hvRg (List.getElem_mem hqlt)
    · rcases pushRail_inter_outer_m T hR hCyl arcChoice hN rc (hrailSub_path φ k) (hrailSub_proper φ k) h2
        ((hG_out j).2.2.2.1 v hvG) with h | h
      · exact Set.disjoint_left.mp hdX hvRg ((h.trans (hrailSub_first φ k)) ▸ List.getElem_mem _)
      · exact Set.disjoint_left.mp hdY hvRg ((h.trans (hrailSub_last φ k)) ▸ List.getElem_mem _)
    · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hby φ k)) v).mp h3
      exact Set.disjoint_left.mp hdY hvRg (List.getElem_mem hqlt)
  have hc18 : ∀ i, qX i 0 (kA i) < qY i 1 (kA i) := fun i => by
    have := hc12 i; have := hc23 i; have := hc34 i; have := hc45 i; have := hc56 i
    have := hc67 i; have := hc78 i; wr_omega
  have hGidx : ∀ i (j : Fin gG), qY i 1 (kA i) < lo i (idxG j) := fun i j =>
    lt_of_le_of_lt (hqY_hi i 1 (kA i)) (hhi_lt i (idxY 1 (kA i)) (idxG j)
      (Fin.lt_def.mpr (by rw [hY1]; have := (kA i).2; show _ < 4 * (8 * n) + j.1; wr_omega)))
  have hG_V : ∀ i (j : Fin gG) v, (v ∈ ((radG j).subpath 0 (fg j)).verts ∧ v ∈ (D i).verts) ↔
      (v ∈ (radG j).verts ∧ v ∈ (C (ringAt i)).verts) := fun i j v => by
    constructor
    · rintro ⟨hvP, hvD⟩
      rcases hD_cases i v hvD with ⟨φ, k, -, hm⟩ | ⟨m, ha⟩
      · exact (Set.disjoint_left.mp (hgapM φ k j) (hPmid_sub_full i φ k v hm) hvP).elim
      · exact ((hG_rings j (ringAt i) (hring_gt i)).2 v).mp ⟨hvP, ((hLev i).harc_all m).2.2.1 v ha⟩
    · intro hRC
      have hvP := ((hG_rings j (ringAt i) (hring_gt i)).2 v).mpr hRC |>.1
      obtain ⟨q, hq_lo, _, hq_lt, hq_eq⟩ := (hcontact_iff i (idxG j) v).mp ⟨by rw [hR_G]; exact hRC.1, hRC.2⟩
      have := hGidx i j
      refine ⟨hvP, ((hLev i).hD_verts v).mpr (Or.inr ⟨arc4 i, by simp, ?_⟩)⟩
      exact ((hLev i).harc_pos 3 v).mpr ⟨q, by rwa [List.length_rotate] at hq_lt, Or.inl (by wr_omega), hq_eq⟩
  have hDe_or : ∀ i (j : Fin gG), ∀ e ∈ (D i).edges, e ∈ (Cori i).edges ∨
      ∀ q : Fin ((radG j).subpath 0 (fg j)).edges.length, ((radG j).subpath 0 (fg j)).edges[q] ≠ e := fun i j e heD => by
    rcases hD_ecases i e heD with ⟨φ, k, -, hm⟩ | ⟨m, ha⟩
    · have hmiss : Disjoint {v | v ∈ ((radG j).subpath 0 (fg j)).verts} {v | v ∈ (Pmid i φ k).verts} :=
        Set.disjoint_left.mpr fun v hvG hvM => Set.disjoint_left.mp (hgapM φ k j) (hPmid_sub_full i φ k v hvM) hvG
      exact Or.inr fun q heq => disjoint_paths_no_shared_edge (hG_out j) (hPmid_path i φ k) hmiss hm q heq
    · exact Or.inl ((hCori_edges_iff i e).mpr (((hLev i).harc_all m).2.2.2 e ha))
  refine ⟨{
    ax := a1, ay := b1, hax := ha1_lt, hay := hb1_lt, hax_C := ha1_C, hay_C := hb1_C
    hmid := fun i φ k => ⟨hPmid_path i φ k, hPmid_len2 i φ k, hPmid_f i φ k, hPmid_l i φ k,
      hPmid_I i φ k, fun v hv => (hPmid_in i φ k v hv).1, fun e he => (hPmid_e i φ k e he).2.1⟩
    hmid_verts := hPmid_v
    arc1 := arc1, arc2 := arc2, arc3 := arc3, arc4 := arc4
    harc := fun i P hP => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      have ha := fun m => (hLev i).harc_all m
      rcases hP with rfl | rfl | rfl | rfl
      · exact ⟨(ha 0).1, (ha 0).2.1, (ha 0).2.2.1, (ha 0).2.2.2, fun e he => hCr_edges_Og i e ((ha 0).2.2.2 e he)⟩
      · exact ⟨(ha 1).1, (ha 1).2.1, (ha 1).2.2.1, (ha 1).2.2.2, fun e he => hCr_edges_Og i e ((ha 1).2.2.2 e he)⟩
      · exact ⟨(ha 2).1, (ha 2).2.1, (ha 2).2.2.1, (ha 2).2.2.2, fun e he => hCr_edges_Og i e ((ha 2).2.2.2 e he)⟩
      · exact ⟨(ha 3).1, (ha 3).2.1, (ha 3).2.2.1, (ha 3).2.2.2, fun e he => hCr_edges_Og i e ((ha 3).2.2.2 e he)⟩
    harc1 := fun i => ⟨(hLev i).harc1.1.trans (hPmid_f i 0 (kB i)), (hLev i).harc1.2.trans (hPmid_f i 1 (kA i))⟩
    harc2 := fun i => ⟨(hLev i).harc2.1.trans (hPmid_f i 1 (kB i)), (hLev i).harc2.2.trans (hPmid_l i 0 (kB i))⟩
    harc3 := fun i => ⟨(hLev i).harc3.1.trans (hPmid_l i 0 (kA i)), (hLev i).harc3.2.trans (hPmid_l i 1 (kB i))⟩
    harc4 := fun i => ⟨(hLev i).harc4.1.trans (hPmid_l i 1 (kA i)), (hLev i).harc4.2.trans (hPmid_f i 0 (kA i))⟩
    harc_disj := fun i => by
      have h := (hLev i).harc_vdisj
      refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil))) <;>
        intro Q hQ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      · rcases hQ with rfl | rfl | rfl; exacts [h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide)]
      · rcases hQ with rfl | rfl; exacts [h 1 2 (by decide), h 1 3 (by decide)]
      · subst hQ; exact h 2 3 (by decide)
    D := D, hD_eq := fun _ => rfl, hD_cyc := fun i => (hLev i).hD_cyc
    hD_verts := fun i v => ((hLev i).hD_verts v).trans (or_congr_left
      (mem_fin2_pair_iff (fun φ k => v ∈ (Pmid i φ k).verts)))
    hD_edges := fun i e => ((hLev i).hD_edges e).trans (or_congr_left
      (mem_fin2_pair_iff (fun φ k => e ∈ (Pmid i φ k).edges)))
    hD_E := fun i e he => by
      rcases hD_ecases i e he with ⟨φ, k, hk, hm⟩ | ⟨m, ha⟩
      · have hr : 2 ≤ k.1 ∧ k.1 ≤ 8 * n - 3 := by
          have := i.2; rcases hk with rfl | rfl <;> dsimp only [kA, kB, letterRailA, letterRailB] <;> exact ⟨by wr_omega, by wr_omega⟩
        exact (letterHandle_mid_E (ha1_lt i φ k) (hb1_lt i φ k)
          (by have := (hRadX_orth φ k).1.1.2.2.1; have := hbx φ k; wr_omega)
          (by have := (hRadY_orth φ k).1.1.2.2.1; have := hby φ k; wr_omega)
          (hbx_E φ k hr.1 hr.2) (hby_E φ k hr.1 hr.2) (hrailSub_Erect φ k hr.1 hr.2) e hm).imp_right fun h => ⟨φ, h⟩
      · exact Or.inl (hCr_edges_Og i e (((hLev i).harc_all m).2.2.2 e ha))
    hD_disj := hD_disj, hD_out := hD_out_r, hfull_miss := hfull_miss_D
    fg := fg, hfg := hfg
    hG_trim := fun j => ⟨hfg_Ω j, hfg_Cg j, hfg_pre j, hG_out j, fun i => by
      have hL := (hCori_cyc i).1
      obtain ⟨hne_ar, hsteps_ar, hmod_ar⟩ := rotArc_mod_wrap hL (rot i) (hc18 i) (hc8L i)
      refine ⟨gapRadial_orth_to_arcCycle (hCori_cyc i) (hCori_edges_iff i) (hG_out j)
        (hG_rings j (ringAt i) (hring_gt i)).1
        (fun v => (hG_V i j v).trans ((hG_rings j (ringAt i) (hring_gt i)).2 v).symm)
        (hDe_or i j) (Nat.mod_lt _ hL) (Nat.mod_lt _ hL) hne_ar
        (fun e he => ((hLev i).hD_edges e).mpr (Or.inr ⟨arc4 i, by simp, he⟩))
        (fun v hvP hvC => ?_), hG_V i j⟩
      have hvR := ((hG_rings j (ringAt i) (hring_gt i)).2 v).mp ⟨hvP, hvC⟩ |>.1
      obtain ⟨qu, hqu_lo, _, hqu_lt, hqu_eq⟩ := (hcontact_iff i (idxG j) v).mp ⟨hR_G j ▸ hvR, hvC⟩
      have hqu_ltL : qu < (Cori i).verts.length := by rwa [List.length_rotate] at hqu_lt
      have := hGidx i j
      refine ⟨qu - qY i 1 (kA i), by rw [hsteps_ar]; wr_omega, ?_⟩
      rw [← hqu_eq, List.getElem_rotate, Nat.add_comm qu (rot i)]
      congr 1
      rw [hmod_ar (qu - qY i 1 (kA i)) (by wr_omega),
        show qY i 1 (kA i) + (qu - qY i 1 (kA i)) = qu by wr_omega, Nat.mod_eq_of_lt hqu_ltL]⟩
    hG_order := fun i w hw =>
      gap_sublist_arcWrap_m (hCori_cyc i) (rot i) (hc18 i) (hc8L i) R_all
        (lo i) (hi i) (hhi_lt i) (hcontact_iff i) idxG (fun _ _ h => Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp h; wr_omega))
        (hGidx i) w (fun j => by rw [hR_G]; exact (hG_V i j (w j)).mp (hw j))
    hgap_miss := hgapM }⟩

end

end MinorDecomp

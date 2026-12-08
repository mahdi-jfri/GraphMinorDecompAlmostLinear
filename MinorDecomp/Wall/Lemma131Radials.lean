module

public import MinorDecomp.Wall.Lemma131Parts
import MinorDecomp.Wram.FastArithHook

/-!
# Lifting, path-trimming, and row-interval helpers for Lemma 13.1

This file supplies the modular geometric and graph-theoretic helpers used to assemble Lemma 13.1
(`MinorDecomp/Wall/Lemma131.lean`):

1. **Proper subwall transitivity and row containment** (`Wall.IsProperSubwall.trans`,
   `Wall.toDeleteVerts_rowVerts`).
2. **Contiguous segment intervals of `Subdivision.liftElemPath`** (`liftElemPath_segment_interval`),
   specialised to `Wall.rowSubpathLeft` meeting `Wall.layerCycle` along a single subdivided
   horizontal edge (`rowSubpathLeft_layer_interval`) and to left-column boundary order
   (`layerCycle_left_row_idxOf_mono`).
3. **Lifting annulus cycles and paths into the working cylinder** (`liftCycleWork`, `liftPathWork`,
   and their `IsCycleIn` / `IsGrounded` / `AvoidsCenter` / `IsPathIn` specifications), plus
   annulus-side reachability (`annulus_reach_side`) and extending a path to a boundary track node
   inside the annulus (`path_to_track_in_annulus`).
-/

namespace MinorDecomp

open scoped Classical

public section

/-! ## Section 1: Proper subwall row containment -/

/-- Passing to `B.toDeleteVerts hdisjZ` preserves every row vertex set verbatim. -/
lemma Wall.toDeleteVerts_rowVerts {G : Graph} {h r : ℕ} (B : Wall G h r)
    {Z : Finset ℕ} (hdisjZ : Disjoint B.verts (Z : Set ℕ)) {i : ℕ} (hi : i < h) :
    (B.toDeleteVerts hdisjZ).rowVerts i = B.rowVerts i := by
  ext x
  have hsub : ∀ u ∈ elemWallRow h r i, u ∈ elemWallVerts h r := fun u hu => by
    obtain ⟨j, rfl, hj, hc⟩ := mem_elemWallRow_iff.mp hu
    exact gridVertex_mem_elemWallVerts hi hj hc
  simp only [Wall.rowVerts, Set.mem_ofPred_eq]
  constructor <;> rintro (⟨u, hu, hEq⟩ | ⟨u, hu, v, hv, hadj, hm⟩)
  · exact Or.inl ⟨u, hu, by rwa [B.toDeleteVerts_vertMap hdisjZ] at hEq⟩
  · refine Or.inr ⟨u, hu, v, hv, hadj, ?_⟩
    rwa [B.toDeleteVerts_edgePath_verts hdisjZ (hsub u hu) (hsub v hv) hadj] at hm
  · exact Or.inl ⟨u, hu, by rwa [B.toDeleteVerts_vertMap hdisjZ]⟩
  · refine Or.inr ⟨u, hu, v, hv, hadj, ?_⟩
    rwa [B.toDeleteVerts_edgePath_verts hdisjZ (hsub u hu) (hsub v hv) hadj]

private lemma list_getLast_eq_getLastD' {α : Type*} (d : α) {l : List α} (hne : l ≠ []) :
    l.getLast hne = l.getLastD d := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b s => exact ih (List.cons_ne_nil _ _)

private lemma list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ## Section 2: Segment intervals of `Subdivision.liftElemPath` and `Wall.rowSubpathLeft` -/

private lemma orientEdgePath_spec {H : SimpleGraph ℕ} {VH : Finset ℕ} {G : Graph}
    (S : Subdivision H VH G) {u v : ℕ} (hu : u ∈ VH) (hv : v ∈ VH) (hadj : H.Adj u v) :
    let P := S.orientEdgePath u v
    P.IsPathIn G {x | x < G.n} {e | e < G.m} ∧
    P.first = S.vertMap u ∧ P.last = S.vertMap v ∧
    P.verts.length ≥ 2 ∧
    (∀ x, x ∈ P.verts ↔ x ∈ (S.edgePath s(u, v)).verts) ∧
    (∀ e, e ∈ P.edges ↔ e ∈ (S.edgePath s(u, v)).edges) := by
  have hP := S.edgePath_valid u hu v hv hadj
  have hu_ne_v : S.vertMap u ≠ S.vertMap v := fun heq =>
    hadj.ne (S.vertMap_inj u hu v hv heq)
  have hlen2 : (S.edgePath s(u, v)).verts.length ≥ 2 := by
    have hfl : (S.edgePath s(u, v)).first ≠ (S.edgePath s(u, v)).last := by
      rcases hP.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2]]
      · exact hu_ne_v
      · exact hu_ne_v.symm
    have hne := hP.1.1
    by_contra hlt
    have h1 : (S.edgePath s(u, v)).verts.length = 1 := by
      have := List.length_pos_of_ne_nil hne; wr_omega
    have hf := path_verts_getElem_zero' hne
    have hl := path_verts_getElem_last' hne
    rw [← hf, ← hl] at hfl
    exact hfl (by congr 1; wr_omega)
  dsimp only [Subdivision.orientEdgePath]
  split_ifs with hf
  · rcases hP.2 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ⟨hP.1, hf, h2, hlen2, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    · exact (hu_ne_v (hf.symm.trans h1)).elim
  · rcases hP.2 with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact (hf h1).elim
    · have hrev : (S.edgePath s(u, v)).rev.IsPathIn G {x | x < G.n} {e | e < G.m} := by
        refine ⟨by simp [Path.rev, hP.1.1], by simp [Path.rev, hP.1.2.1],
          by simp [Path.rev, hP.1.2.2.1], fun x hx => hP.1.2.2.2.1 x (by simpa [Path.rev] using hx),
          fun i => ?_⟩
        have hlen_e : (S.edgePath s(u, v)).rev.edges.length = (S.edgePath s(u, v)).edges.length :=
          List.length_reverse
        have hi : i.1 < (S.edgePath s(u, v)).edges.length := hlen_e ▸ i.2
        have hrev_i : (S.edgePath s(u, v)).edges.length - 1 - i.1 < (S.edgePath s(u, v)).edges.length := by wr_omega
        obtain ⟨helt, hmem, hjoins⟩ := hP.1.2.2.2.2 ⟨(S.edgePath s(u, v)).edges.length - 1 - i.1, hrev_i⟩
        have he' : (S.edgePath s(u, v)).rev.edges[i] =
            (S.edgePath s(u, v)).edges[(S.edgePath s(u, v)).edges.length - 1 - i.1]'hrev_i := by
          rw [Fin.getElem_fin]; simp only [Path.rev, List.getElem_reverse]
        have helt' : (S.edgePath s(u, v)).rev.edges[i] < G.m := by rw [he']; exact helt
        refine ⟨helt', helt', ?_⟩
        have hvlen := hP.1.2.2.1
        have h1' : (S.edgePath s(u, v)).rev.verts.getD i.1 0 =
            (S.edgePath s(u, v)).verts.getD ((S.edgePath s(u, v)).edges.length - 1 - i.1 + 1) 0 := by
          rw [list_getD_eq_getElem _ _ (by simp [Path.rev]; wr_omega),
              list_getD_eq_getElem _ _ (by wr_omega)]
          simp only [Path.rev, List.getElem_reverse]; congr 1; wr_omega
        have h2' : (S.edgePath s(u, v)).rev.verts.getD (i.1 + 1) 0 =
            (S.edgePath s(u, v)).verts.getD ((S.edgePath s(u, v)).edges.length - 1 - i.1) 0 := by
          rw [list_getD_eq_getElem _ _ (by simp [Path.rev]; wr_omega),
              list_getD_eq_getElem _ _ (by wr_omega)]
          simp only [Path.rev, List.getElem_reverse]; congr 1; wr_omega
        rw [h1', h2']
        have hge : G.edge ⟨(S.edgePath s(u, v)).rev.edges[i], helt'⟩ =
            G.edge ⟨(S.edgePath s(u, v)).edges[(S.edgePath s(u, v)).edges.length - 1 - i.1]'hrev_i, helt⟩ := by
          congr 1; exact Fin.ext he'
        rw [hge]
        rcases hjoins with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact Or.inl ⟨ha, hb⟩
      have hrf : (S.edgePath s(u, v)).rev.first = S.vertMap u := by
        rw [← path_verts_getElem_zero' hrev.1]
        simp only [Path.rev, List.getElem_reverse, Nat.sub_zero]
        rw [path_verts_getElem_last' hP.1.1]; exact h2
      have hrl : (S.edgePath s(u, v)).rev.last = S.vertMap v := by
        rw [← path_verts_getElem_last' hrev.1]
        simp only [Path.rev, List.length_reverse, List.getElem_reverse, Nat.sub_self]
        rw [path_verts_getElem_zero' hP.1.1]; exact h1
      exact ⟨hrev, hrf, hrl, by simpa [Path.rev] using hlen2,
        fun x => by simp [Path.rev], fun e => by simp [Path.rev]⟩

/-- For a valid simple elementary vertex list `vs`, each step `m` (`m + 1 < vs.length`) occupies a
nonempty contiguous interval `[s m, e m]` inside `(S.liftElemPath vs).verts` (and edges `[s m, e m)`),
with `s m < e m`, `e m = s (m + 1)`, and every vertex/edge of `S.edgePath s(vs[m], vs[m+1])` occurring
precisely at indices in `[s m, e m]` (resp. `[s m, e m)`). -/
lemma liftElemPath_segment_intervals {H : SimpleGraph ℕ} {VH : Finset ℕ} {G : Graph}
    (S : Subdivision H VH G) (vs : List ℕ)
    (hvs_ne : vs ≠ []) (hvs_V : ∀ u ∈ vs, u ∈ VH) (hvs_nd : vs.Nodup)
    (hvs_adj : ∀ i (hi : i + 1 < vs.length), H.Adj (vs[i]'(by wr_omega)) (vs[i + 1]'hi)) :
    let P := S.liftElemPath vs
    ∃ pos : Fin vs.length → ℕ,
      pos ⟨0, List.length_pos_of_ne_nil hvs_ne⟩ = 0 ∧
      pos ⟨vs.length - 1, by have := List.length_pos_of_ne_nil hvs_ne; wr_omega⟩ = P.verts.length - 1 ∧
      StrictMono pos ∧
      (∀ i : Fin vs.length, ∃ hlt : pos i < P.verts.length,
        P.verts[pos i]'hlt = S.vertMap (vs[i.1]'i.2)) ∧
      (∀ (m : ℕ) (hm : m + 1 < vs.length),
        let a := pos ⟨m, by wr_omega⟩
        let b := pos ⟨m + 1, hm⟩
        (∀ k (hk : k < P.verts.length),
          P.verts[k]'hk ∈ (S.edgePath s(vs[m]'(by wr_omega), vs[m + 1]'hm)).verts ↔ a ≤ k ∧ k ≤ b) ∧
        (∀ k (hk : k < P.edges.length),
          P.edges[k]'hk ∈ (S.edgePath s(vs[m]'(by wr_omega), vs[m + 1]'hm)).edges ↔ a ≤ k ∧ k < b)) := by
  induction vs with
  | nil => exact (hvs_ne rfl).elim
  | cons u rest ih =>
    cases rest with
    | nil =>
      refine ⟨fun _ => 0, rfl, rfl, fun i j hij => by
          have hi : i.1 < 1 := i.2; have hj : j.1 < 1 := j.2
          have : i.1 < j.1 := hij; wr_omega,
        fun i => ⟨by simp [Subdivision.liftElemPath], by
          simp [Subdivision.liftElemPath]⟩,
        fun m hm => by simp at hm⟩
    | cons v tl =>
      have huV : u ∈ VH := hvs_V u (List.mem_cons_self ..)
      have hvV : v ∈ VH := hvs_V v (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hadj0 : H.Adj u v := hvs_adj 0 (by simp)
      have hP0 := orientEdgePath_spec S huV hvV hadj0
      wr_set P0 := S.orientEdgePath u v
      wr_set Q := S.liftElemPath (v :: tl)
      have htl_V : ∀ w ∈ v :: tl, w ∈ VH := fun w hw => hvs_V w (List.mem_cons_of_mem _ hw)
      have htl_nd : (v :: tl).Nodup := (List.nodup_cons.mp hvs_nd).2
      have htl_adj : ∀ i (hi : i + 1 < (v :: tl).length),
          H.Adj ((v :: tl)[i]'(by wr_omega)) ((v :: tl)[i + 1]'hi) :=
        fun i hi => hvs_adj (i + 1) (by simpa using hi)
      obtain ⟨posQ, hposQ0, hposQl, hposQ_mono, hposQ_v, hposQ_seg⟩ :=
        ih (List.cons_ne_nil _ _) htl_V htl_nd htl_adj
      have hQspec := S.liftElemPath_spec (v :: tl) (List.cons_ne_nil _ _) htl_V htl_nd htl_adj
      have hPspec := S.liftElemPath_spec (u :: v :: tl) hvs_ne hvs_V hvs_nd hvs_adj
      have hshift : P0.verts.dropLast.length = P0.edges.length := by
        rw [List.length_dropLast]; have := hP0.1.2.2.1; wr_omega
      have hshift_pos : 0 < P0.verts.dropLast.length := by
        rw [List.length_dropLast]; have := hP0.2.2.2.1; wr_omega
      let d := P0.verts.dropLast.length
      let pos : Fin (u :: v :: tl).length → ℕ := fun i =>
        match i with
        | ⟨0, _⟩ => 0
        | ⟨k + 1, hk⟩ => d + posQ ⟨k, by simpa using hk⟩
      have hP_eq : S.liftElemPath (u :: v :: tl) = ⟨P0.verts.dropLast ++ Q.verts, P0.edges ++ Q.edges⟩ := rfl
      have hPv_len : (S.liftElemPath (u :: v :: tl)).verts.length = d + Q.verts.length := by
        rw [hP_eq]; exact List.length_append
      have hPe_len : (S.liftElemPath (u :: v :: tl)).edges.length = d + Q.edges.length := by
        rw [hP_eq, List.length_append]; dsimp only [d]; rw [hshift]
      have hQne : Q.verts ≠ [] := hQspec.1.1
      have hQpos : 0 < Q.verts.length := List.length_pos_of_ne_nil hQne
      have hP_nodup : (S.liftElemPath (u :: v :: tl)).verts.Nodup := hPspec.1.2.1
      have hpos_v : ∀ i : Fin (u :: v :: tl).length,
          ∃ hlt : pos i < (S.liftElemPath (u :: v :: tl)).verts.length,
          (S.liftElemPath (u :: v :: tl)).verts[pos i]'hlt = S.vertMap ((u :: v :: tl)[i.1]'i.2) := by
        intro ⟨n, hn⟩
        cases n with
        | zero =>
          refine ⟨by change 0 < _; wr_omega, ?_⟩
          simp only [pos, hP_eq, List.getElem_append_left hshift_pos, List.getElem_dropLast]
          exact (path_verts_getElem_zero' hP0.1.1).trans hP0.2.1
        | succ k =>
          have hkQ : k < (v :: tl).length := by simpa using hn
          obtain ⟨hltQ, hgetQ⟩ := hposQ_v ⟨k, hkQ⟩
          refine ⟨by change d + posQ ⟨k, hkQ⟩ < _; wr_omega, ?_⟩
          simp only [pos, hP_eq]
          rw [List.getElem_append_right (Nat.le_add_right d _)]
          simpa only [d, Nat.add_sub_cancel_left, List.getElem_cons_succ] using hgetQ
      have hleft_P0 : ∀ k (hk : k < d),
          (S.liftElemPath (u :: v :: tl)).verts[k]'(by wr_omega) = P0.verts[k]'(by
            have : d = P0.verts.length - 1 := by dsimp only [d]; rw [List.length_dropLast]
            wr_omega) := by
        intro k hk
        simp only [hP_eq, List.getElem_append_left hk, List.getElem_dropLast]
      have hright_Q : ∀ r (hr : r < Q.verts.length),
          (S.liftElemPath (u :: v :: tl)).verts[d + r]'(by wr_omega) = Q.verts[r]'hr := by
        intro r hr
        simp only [hP_eq, d, List.getElem_append_right (Nat.le_add_right _ r), Nat.add_sub_cancel_left]
      have hright_Qe : ∀ r (hr : r < Q.edges.length),
          (S.liftElemPath (u :: v :: tl)).edges[d + r]'(by wr_omega) = Q.edges[r]'hr := by
        intro r hr
        have hle : P0.edges.length ≤ d + r := by wr_omega
        simp only [hP_eq, List.getElem_append_right hle]
        congr 1; wr_omega
      have hpos1_eq : pos ⟨1, by simp⟩ = d := by
        change d + posQ ⟨0, by simp⟩ = d; rw [hposQ0]; wr_omega
      have hP0_last_eq : (S.liftElemPath (u :: v :: tl)).verts[d]'(by wr_omega) = S.vertMap v := by
        obtain ⟨hlt1, hget1⟩ := hpos_v ⟨1, by simp⟩
        have heq : (S.liftElemPath (u :: v :: tl)).verts[d]'(by wr_omega) =
            (S.liftElemPath (u :: v :: tl)).verts[pos ⟨1, by simp⟩]'hlt1 := by
          congr 1; exact hpos1_eq.symm
        rw [heq]; exact hget1
      refine ⟨pos, rfl, ?_, ?_, hpos_v, ?_⟩
      · have hfin : (⟨(u :: v :: tl).length - 1, by have := List.length_pos_of_ne_nil hvs_ne; wr_omega⟩ :
            Fin (u :: v :: tl).length) =
            ⟨((v :: tl).length - 1) + 1, by simp⟩ := Fin.ext (by simp)
        rw [hfin]; simp only [pos, hposQl, hPv_len]; wr_omega
      · intro ⟨n1, h1⟩ ⟨n2, h2⟩ hlt
        cases n1 with
        | zero =>
          cases n2 with
          | zero => exact (Nat.lt_irrefl 0 hlt).elim
          | succ k2 => simp only [pos]; wr_omega
        | succ k1 =>
          cases n2 with
          | zero => exact (Nat.not_lt_zero _ hlt).elim
          | succ k2 =>
            simp only [pos]
            have : posQ ⟨k1, by simpa using h1⟩ < posQ ⟨k2, by simpa using h2⟩ :=
              hposQ_mono (Fin.mk_lt_mk.mpr (Nat.lt_of_succ_lt_succ hlt))
            wr_omega
      · intro m hm
        cases m with
        | zero =>
          -- Segment 0: `s(u, v)`, interval `[0, d]` for verts, `[0, d)` for edges.
          have ha0 : pos ⟨0, by simp⟩ = 0 := rfl
          have hb0 : pos ⟨1, hm⟩ = d := hpos1_eq
          rw [ha0, hb0]
          constructor
          · intro k hk
            constructor
            · intro hmem
              refine ⟨Nat.zero_le k, ?_⟩
              by_contra hgt
              have hkd : d < k := by wr_omega
              -- `P.verts[k]` is in `Q.verts` at index `k - d > 0`, contradicting `P.verts.Nodup` or `edgePath` membership!
              have hmemP0 : (S.liftElemPath (u :: v :: tl)).verts[k]'hk ∈ P0.verts :=
                (hP0.2.2.2.2.1 _).mpr hmem
              rcases List.mem_iff_getElem.mp hmemP0 with ⟨r, hr, hreq⟩
              by_cases hr_last : r = P0.verts.length - 1
              · have heq_v : (S.liftElemPath (u :: v :: tl)).verts[k]'hk =
                    (S.liftElemPath (u :: v :: tl)).verts[d]'(by wr_omega) := by
                  rw [hP0_last_eq, ← hP0.2.2.1, ← path_verts_getElem_last' hP0.1.1, ← hreq]
                  congr 1
                have := (List.Nodup.getElem_inj_iff hP_nodup).mp heq_v; wr_omega
              · have hrd : r < d := by dsimp only [d]; rw [List.length_dropLast]; wr_omega
                have heq_r : (S.liftElemPath (u :: v :: tl)).verts[k]'hk =
                    (S.liftElemPath (u :: v :: tl)).verts[r]'(by wr_omega) := by
                  rw [hleft_P0 r hrd, hreq]
                have := (List.Nodup.getElem_inj_iff hP_nodup).mp heq_r; wr_omega
            · rintro ⟨_, hk_le⟩
              by_cases hkd : k < d
              · rw [hleft_P0 k hkd]
                exact (hP0.2.2.2.2.1 _).mp (List.getElem_mem _)
              · have hkeq : k = d := by wr_omega
                subst hkeq
                rw [hP0_last_eq, ← hP0.2.2.1, ← path_verts_getElem_last' hP0.1.1]
                exact (hP0.2.2.2.2.1 _).mp (List.getElem_mem _)
          · intro k hk
            constructor
            · intro hmem
              refine ⟨Nat.zero_le k, ?_⟩
              by_contra hge
              have hkd : d ≤ k := by wr_omega
              have hends := hPspec.1.2.2.2.2 ⟨k, hk⟩
              have he_in_P0 : (S.liftElemPath (u :: v :: tl)).edges[k]'hk ∈ P0.edges :=
                (hP0.2.2.2.2.2 _).mpr hmem
              rcases List.mem_iff_getElem.mp he_in_P0 with ⟨r, hr, hreq⟩
              have hends0 := hP0.1.2.2.2.2 ⟨r, hr⟩
              have hjeq : G.edge ⟨(S.liftElemPath (u :: v :: tl)).edges[k]'hk, hends.1⟩ =
                  G.edge ⟨P0.edges[r]'hr, hends0.1⟩ := by congr 1; exact Fin.ext hreq.symm
              have hjoins := hends.2.2
              simp only [Fin.getElem_fin] at hjoins
              rw [hjeq] at hjoins
              have hk1_lt : k + 1 < (S.liftElemPath (u :: v :: tl)).verts.length := by
                have := hPspec.1.2.2.1; wr_omega
              have hr_lt : r < P0.verts.length := by have := hP0.1.2.2.1; wr_omega
              have hr1_lt : r + 1 < P0.verts.length := by have := hP0.1.2.2.1; wr_omega
              rw [list_getD_eq_getElem _ _ (by wr_omega : k < (S.liftElemPath (u :: v :: tl)).verts.length),
                  list_getD_eq_getElem _ _ hk1_lt] at hjoins
              have hjoins0 := hends0.2.2
              simp only [Fin.getElem_fin] at hjoins0
              rw [list_getD_eq_getElem _ _ hr_lt, list_getD_eq_getElem _ _ hr1_lt] at hjoins0
              have hk1_in : (S.liftElemPath (u :: v :: tl)).verts[k + 1]'hk1_lt ∈ P0.verts := by
                rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hjoins0 with ⟨g1, g2⟩ | ⟨g1, g2⟩
                · rw [← h2, g2]; exact List.getElem_mem _
                · rw [← h2, g2]; exact List.getElem_mem _
                · rw [← h1, g1]; exact List.getElem_mem _
                · rw [← h1, g1]; exact List.getElem_mem _
              rcases List.mem_iff_getElem.mp hk1_in with ⟨r', hr', hr'eq⟩
              by_cases hr'l : r' = P0.verts.length - 1
              · have heq_v : (S.liftElemPath (u :: v :: tl)).verts[k + 1]'hk1_lt =
                    (S.liftElemPath (u :: v :: tl)).verts[d]'(by wr_omega) := by
                  rw [hP0_last_eq, ← hP0.2.2.1, ← path_verts_getElem_last' hP0.1.1, ← hr'eq]
                  congr 1
                have := (List.Nodup.getElem_inj_iff hP_nodup).mp heq_v; wr_omega
              · have hr'd : r' < d := by dsimp only [d]; rw [List.length_dropLast]; wr_omega
                have heq_r : (S.liftElemPath (u :: v :: tl)).verts[k + 1]'hk1_lt =
                    (S.liftElemPath (u :: v :: tl)).verts[r']'(by wr_omega) := by
                  rw [hleft_P0 r' hr'd, hr'eq]
                have := (List.Nodup.getElem_inj_iff hP_nodup).mp heq_r; wr_omega
            · rintro ⟨_, hkd⟩
              have hkP0 : k < P0.edges.length := by wr_omega
              have heq : (S.liftElemPath (u :: v :: tl)).edges[k]'hk = P0.edges[k]'hkP0 := by
                simp only [hP_eq, List.getElem_append_left hkP0]
              rw [heq]; exact (hP0.2.2.2.2.2 _).mp (List.getElem_mem hkP0)
        | succ m' =>
          have hm' : m' + 1 < (v :: tl).length := by simpa using hm
          have hsegQ := hposQ_seg m' hm'
          dsimp only at hsegQ
          have ha_eq : pos ⟨m' + 1, by wr_omega⟩ = d + posQ ⟨m', by wr_omega⟩ := rfl
          have hb_eq : pos ⟨m' + 2, hm⟩ = d + posQ ⟨m' + 1, hm'⟩ := rfl
          change (∀ k (hk : k < (S.liftElemPath (u :: v :: tl)).verts.length),
              (S.liftElemPath (u :: v :: tl)).verts[k]'hk ∈
                (S.edgePath s((v :: tl)[m']'(by wr_omega), (v :: tl)[m' + 1]'hm')).verts ↔
                d + posQ ⟨m', by wr_omega⟩ ≤ k ∧ k ≤ d + posQ ⟨m' + 1, hm'⟩) ∧
            (∀ k (hk : k < (S.liftElemPath (u :: v :: tl)).edges.length),
              (S.liftElemPath (u :: v :: tl)).edges[k]'hk ∈
                (S.edgePath s((v :: tl)[m']'(by wr_omega), (v :: tl)[m' + 1]'hm')).edges ↔
                d + posQ ⟨m', by wr_omega⟩ ≤ k ∧ k < d + posQ ⟨m' + 1, hm'⟩)
          constructor
          · intro k hk
            by_cases hkd : k < d
            · constructor
              · intro hmem
                have hQmem : (S.liftElemPath (u :: v :: tl)).verts[k]'hk ∈ Q.verts := by
                  rw [hQspec.2.2.2.1]
                  exact Or.inr ⟨m', hm', hmem⟩
                rcases List.mem_iff_getElem.mp hQmem with ⟨r, hr, hreq⟩
                have heq : (S.liftElemPath (u :: v :: tl)).verts[k]'hk =
                    (S.liftElemPath (u :: v :: tl)).verts[d + r]'(by wr_omega) :=
                  hreq.symm.trans (hright_Q r hr).symm
                have := (List.Nodup.getElem_inj_iff hP_nodup).mp heq; wr_omega
              · intro ⟨h1, _⟩; wr_omega
            · have hkQ : k - d < Q.verts.length := by wr_omega
              have hget : (S.liftElemPath (u :: v :: tl)).verts[k]'hk = Q.verts[k - d]'hkQ := by
                have h1 := hright_Q (k - d) hkQ
                have h2 : d + (k - d) = k := by wr_omega
                simpa only [h2] using h1
              rw [hget, hsegQ.1 (k - d) hkQ]; wr_omega
          · intro k hk
            by_cases hkd : k < d
            · constructor
              · intro hmem
                have hends := hPspec.1.2.2.2.2 ⟨k, hk⟩
                have hEP := S.edgePath_valid _ (htl_V _ (List.getElem_mem (by wr_omega : m' < (v :: tl).length)))
                  _ (htl_V _ (List.getElem_mem hm')) (htl_adj m' hm')
                rcases List.mem_iff_getElem.mp hmem with ⟨r, hr, hreq⟩
                have hendsE := hEP.1.2.2.2.2 ⟨r, hr⟩
                have hjeq : G.edge ⟨(S.liftElemPath (u :: v :: tl)).edges[k]'hk, hends.1⟩ =
                    G.edge ⟨(S.edgePath s((v :: tl)[m']'(by wr_omega), (v :: tl)[m' + 1]'hm')).edges[r]'hr, hendsE.1⟩ := by
                  congr 1; exact Fin.ext hreq.symm
                have hjoins := hends.2.2
                simp only [Fin.getElem_fin] at hjoins
                rw [hjeq] at hjoins
                have hk_lt : k < (S.liftElemPath (u :: v :: tl)).verts.length := by have := hPspec.1.2.2.1; wr_omega
                have hlenE := hEP.1.2.2.1
                have hr_lt : r < (S.edgePath s((v :: tl)[m']'(by wr_omega), (v :: tl)[m' + 1]'hm')).verts.length := by
                  wr_omega
                have hr1_lt : r + 1 < (S.edgePath s((v :: tl)[m']'(by wr_omega), (v :: tl)[m' + 1]'hm')).verts.length := by
                  wr_omega
                rw [list_getD_eq_getElem _ _ hk_lt, list_getD_eq_getElem _ _ (by wr_omega : k + 1 < (S.liftElemPath (u :: v :: tl)).verts.length)] at hjoins
                have hjoinsE := hendsE.2.2
                simp only [Fin.getElem_fin] at hjoinsE
                rw [list_getD_eq_getElem _ _ hr_lt, list_getD_eq_getElem _ _ hr1_lt] at hjoinsE
                have hk_in_ep : (S.liftElemPath (u :: v :: tl)).verts[k]'hk_lt ∈
                    (S.edgePath s((v :: tl)[m']'(by wr_omega), (v :: tl)[m' + 1]'hm')).verts := by
                  rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hjoinsE with ⟨g1, g2⟩ | ⟨g1, g2⟩
                  · rw [← h1, g1]; exact List.getElem_mem _
                  · rw [← h1, g1]; exact List.getElem_mem _
                  · rw [← h2, g2]; exact List.getElem_mem _
                  · rw [← h2, g2]; exact List.getElem_mem _
                have hQmem : (S.liftElemPath (u :: v :: tl)).verts[k]'hk_lt ∈ Q.verts :=
                  hQspec.2.2.2.1 _ |>.mpr (Or.inr ⟨m', hm', hk_in_ep⟩)
                rcases List.mem_iff_getElem.mp hQmem with ⟨r', hr', hr'eq⟩
                have heq : (S.liftElemPath (u :: v :: tl)).verts[k]'hk_lt =
                    (S.liftElemPath (u :: v :: tl)).verts[d + r']'(by wr_omega) :=
                  hr'eq.symm.trans (hright_Q r' hr').symm
                have := (List.Nodup.getElem_inj_iff hP_nodup).mp heq; wr_omega
              · intro ⟨h1, _⟩; wr_omega
            · have hkQ : k - d < Q.edges.length := by wr_omega
              have hget : (S.liftElemPath (u :: v :: tl)).edges[k]'hk = Q.edges[k - d]'hkQ := by
                have h1 := hright_Qe (k - d) hkQ
                have h2 : d + (k - d) = k := by wr_omega
                simpa only [h2] using h1
              rw [hget, hsegQ.2 (k - d) hkQ]; wr_omega

/-- In an odd `h × h` wall `W`, for `0 < r < h - 1`, `jLo ≤ jHi < 2 * h`, and any layer `ℓ` with
`2 * ℓ + 2 < h`, `ℓ < r < h - 1 - ℓ`, `jLo ≤ 2 * ℓ`, and `2 * ℓ + 1 ≤ jHi < 2 * (h - 1 - ℓ)`,
`W.rowSubpathLeft r jHi jLo` meets `W.layerCycle ℓ` in an exact nonempty contiguous sub-interval
`[a₀, a₁]` (vertices in `[a₀, a₁]`, edges in `[a₀, a₁)`), and these intervals are strictly
ordered from largest `ℓ` to smallest `ℓ` along the leftward row subpath. -/
lemma rowSubpathLeft_layer_intervals {G : Graph} {h r jHi jLo : ℕ}
    (hodd : Odd h) (hr0 : 0 < r) (hrh : r + 1 < h) (hlo : jLo ≤ jHi) (hhi : jHi < 2 * h)
    (W : Wall G h h) :
    let P := W.rowSubpathLeft r jHi jLo
    ∃ pos : Fin (jHi - jLo + 1) → ℕ,
      pos ⟨0, by wr_omega⟩ = 0 ∧
      pos ⟨jHi - jLo, by wr_omega⟩ = P.verts.length - 1 ∧
      StrictMono pos ∧
      (∀ t : Fin (jHi - jLo + 1), ∃ hlt : pos t < P.verts.length,
        P.verts[pos t]'hlt = W.subdiv.vertMap (gridVertex (2 * h) r (jHi - t.1))) ∧
      (∀ ℓ (hl : 2 * ℓ + 2 < h) (hr1 : ℓ < r) (hr2 : r < h - 1 - ℓ)
          (hloℓ : jLo ≤ 2 * ℓ) (hhi1 : 2 * ℓ + 1 ≤ jHi) (hhi2 : jHi < 2 * (h - 1 - ℓ)),
        let m := jHi - (2 * ℓ + 1)
        let a := pos ⟨m, by wr_omega⟩
        let b := pos ⟨m + 1, by wr_omega⟩
        (∀ k (hk : k < P.verts.length), P.verts[k]'hk ∈ (W.layerCycle ℓ).verts ↔ a ≤ k ∧ k ≤ b) ∧
        (∀ k (hk : k < P.edges.length), P.edges[k]'hk ∈ (W.layerCycle ℓ).edges ↔ a ≤ k ∧ k < b)) := by
  let vs := (List.range (jHi - jLo + 1)).map fun k => gridVertex (2 * h) r (jHi - k)
  have hvs_len : vs.length = jHi - jLo + 1 := by simp [vs]
  have hnc : ∀ j < 2 * h, isElemWallCorner h h r j = false := fun j _ => by
    rw [isElemWallCorner_eq_false_iff]; split_ifs <;> exact ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨_, _⟩ => by wr_omega⟩
  have hvs_V : ∀ u ∈ vs, u ∈ elemWallVerts h h := fun u hu => by
    simp only [vs, List.mem_map, List.mem_range] at hu
    rcases hu with ⟨k, hk, rfl⟩
    exact gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) (hnc _ (by wr_omega))
  have hvs_nd : vs.Nodup :=
    List.nodup_range.map_on fun a ha b hb hab => by
      simp only [List.mem_range] at ha hb
      have := (gridVertex_inj (by wr_omega) (by wr_omega) hab).2; wr_omega
  have hvs_adj : ∀ i (hi : i + 1 < vs.length), (elemWallAdj h h).Adj (vs[i]'(by wr_omega)) (vs[i + 1]'hi) := by
    intro i hi
    simp only [vs, List.length_map, List.length_range] at hi
    simp only [vs, List.getElem_map, List.getElem_range]
    exact ⟨r, jHi - i, r, jHi - (i + 1), rfl, rfl, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      hnc _ (by wr_omega), hnc _ (by wr_omega), Or.inl ⟨rfl, Or.inr (by wr_omega)⟩⟩
  obtain ⟨pos0, h0, hl, hmono, hv, hseg⟩ :=
    liftElemPath_segment_intervals W.subdiv vs (by simp [vs]) hvs_V hvs_nd hvs_adj
  let pos : Fin (jHi - jLo + 1) → ℕ := fun t => pos0 ⟨t.1, hvs_len.symm ▸ t.2⟩
  have hPspec := W.rowSubpathLeft_spec hr0 hrh hlo hhi
  refine ⟨pos, h0, ?_, fun a b hab => hmono (Fin.mk_lt_mk.mpr hab), fun t => ?_, ?_⟩
  · have : (⟨jHi - jLo, hvs_len.symm ▸ (by wr_omega : jHi - jLo < jHi - jLo + 1)⟩ : Fin vs.length) =
        ⟨vs.length - 1, by wr_omega⟩ := Fin.ext (by dsimp only; wr_omega)
    dsimp only [pos]; rw [this]; exact hl
  · obtain ⟨hlt, hget⟩ := hv ⟨t.1, hvs_len.symm ▸ t.2⟩
    refine ⟨hlt, ?_⟩
    change (W.subdiv.liftElemPath vs).verts[pos0 ⟨t.1, hvs_len.symm ▸ t.2⟩]'hlt = _
    simpa [vs] using hget
  · intro ℓ hℓ hr1 hr2 hloℓ hhi1 hhi2
    wr_set m := jHi - (2 * ℓ + 1)
    have hm : m + 1 < vs.length := by wr_omega
    have hsm := hseg m hm
    have hvsm1 : vs[m]'(by wr_omega) = gridVertex (2 * h) r (2 * ℓ + 1) := by
      simp only [vs, List.getElem_map, List.getElem_range]; congr 1; wr_omega
    have hvsm2 : vs[m + 1]'hm = gridVertex (2 * h) r (2 * ℓ) := by
      simp only [vs, List.getElem_map, List.getElem_range]; congr 1; wr_omega
    dsimp only at hsm
    simp only [hvsm1, hvsm2] at hsm
    -- Show that the horizontal edge `s((r, 2*ℓ+1), (r, 2*ℓ))` is one of the edges of `elemWallLayerVerts h ℓ`!
    have hpair_in_layer : ∃ idx : ℕ, ∃ hidx : idx < (elemWallLayerVerts h ℓ).length,
        s((elemWallLayerVerts h ℓ)[idx]'hidx,
          (elemWallLayerVerts h ℓ)[(idx + 1) % (elemWallLayerVerts h ℓ).length]'(Nat.mod_lt _ (by wr_omega))) =
        s(gridVertex (2 * h) r (2 * ℓ + 1), gridVertex (2 * h) r (2 * ℓ)) := by
      -- Look at `left` in `elemWallLayerCoords h ℓ`: row `r` gives `[(r, 2*ℓ+p), (r, 2*ℓ+q)]` or `[(r, 2*ℓ+q), (r, 2*ℓ+p)]`!
      let t := ℓ
      let b := h - 1 - ℓ
      let p := ℓ % 2
      let q := 1 - p
      let top := (List.range (2 * b - 2 * t + 1)).map fun k => (t, 2 * t + p + k)
      let right := (List.range (b - t - 1)).flatMap fun k =>
        let i := t + 1 + k
        if i % 2 = p then [(i, 2 * b + q), (i, 2 * b + p)] else [(i, 2 * b + p), (i, 2 * b + q)]
      let bottom := (List.range (2 * b - 2 * t + 1)).map fun k => (b, 2 * b + q - k)
      let left := (List.range (b - t - 1)).flatMap fun k =>
        let i := b - 1 - k
        if i % 2 = p then [(i, 2 * t + p), (i, 2 * t + q)] else [(i, 2 * t + q), (i, 2 * t + p)]
      have hcoords_eq : elemWallLayerCoords h ℓ = top ++ right ++ bottom ++ left := rfl
      have hleft_len : ∀ n (f : ℕ → List (ℕ × ℕ)), (∀ k < n, (f k).length = 2) →
          ((List.range n).flatMap f).length = 2 * n := by
        intro n f hf
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
            ihm (fun k hk => hf k (by wr_omega)), hf m (by wr_omega)]; wr_omega
      have hleft_get : ∀ (n : ℕ) (f : ℕ → List (ℕ × ℕ)) (hf : ∀ k < n, (f k).length = 2) (k : ℕ) (hk : k < n),
          ((List.range n).flatMap f)[2 * k]'(by rw [hleft_len n f hf]; wr_omega) = (f k)[0]'(by rw [hf k hk]; wr_omega) ∧
          ((List.range n).flatMap f)[2 * k + 1]'(by rw [hleft_len n f hf]; wr_omega) = (f k)[1]'(by rw [hf k hk]; wr_omega) := by
        intro n f hf
        induction n with
        | zero => intro k hk; wr_omega
        | succ m ihm =>
          intro k hk
          have hlen_m := hleft_len m f (fun j hj => hf j (by wr_omega))
          by_cases hkm : k < m
          · have ihk := ihm (fun j hj => hf j (by wr_omega)) k hkm
            constructor
            · simp only [List.range_succ, List.flatMap_append, List.getElem_append_left (by wr_omega : 2 * k < ((List.range m).flatMap f).length)]
              exact ihk.1
            · simp only [List.range_succ, List.flatMap_append, List.getElem_append_left (by wr_omega : 2 * k + 1 < ((List.range m).flatMap f).length)]
              exact ihk.2
          · have hkeq : k = m := by wr_omega
            subst hkeq
            constructor
            · simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
                List.getElem_append_right (by wr_omega : ((List.range k).flatMap f).length ≤ 2 * k)]
              congr 1; wr_omega
            · simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
                List.getElem_append_right (by wr_omega : ((List.range k).flatMap f).length ≤ 2 * k + 1)]
              congr 1; wr_omega
      let fL : ℕ → List (ℕ × ℕ) := fun k =>
        let i := b - 1 - k
        if i % 2 = p then [(i, 2 * t + p), (i, 2 * t + q)] else [(i, 2 * t + q), (i, 2 * t + p)]
      have hfL : ∀ k < b - t - 1, (fL k).length = 2 := fun k _ => by dsimp only [fL]; split_ifs <;> rfl
      have hkr : b - 1 - r < b - t - 1 := by wr_omega
      have hgetL := hleft_get (b - t - 1) fL hfL (b - 1 - r) hkr
      wr_set pref := (top ++ right ++ bottom).length
      wr_set idx := pref + 2 * (b - 1 - r)
      have hleft_L : left.length = 2 * (b - t - 1) := hleft_len _ fL hfL
      have hidx_lt : idx < (elemWallLayerCoords h ℓ).length := by
        rw [hcoords_eq, List.length_append]; wr_omega
      have hidx1_lt : idx + 1 < (elemWallLayerCoords h ℓ).length := by
        rw [hcoords_eq, List.length_append]; wr_omega
      have hle0 : (top ++ right ++ bottom).length ≤ idx := by dsimp only [idx, pref]; wr_omega
      have hle1 : (top ++ right ++ bottom).length ≤ idx + 1 := by dsimp only [idx, pref]; wr_omega
      have hc0 : (elemWallLayerCoords h ℓ)[idx]'hidx_lt = (fL (b - 1 - r))[0]'(by rw [hfL _ hkr]; wr_omega) := by
        simp only [hcoords_eq, List.getElem_append_right hle0]
        have hsub : idx - (top ++ right ++ bottom).length = 2 * (b - 1 - r) := by dsimp only [idx, pref]; wr_omega
        simpa only [left, hsub] using hgetL.1
      have hc1 : (elemWallLayerCoords h ℓ)[idx + 1]'hidx1_lt = (fL (b - 1 - r))[1]'(by rw [hfL _ hkr]; wr_omega) := by
        simp only [hcoords_eq, List.getElem_append_right hle1]
        have hsub : idx + 1 - (top ++ right ++ bottom).length = 2 * (b - 1 - r) + 1 := by dsimp only [idx, pref]; wr_omega
        simpa only [left, hsub] using hgetL.2
      have hvlen : (elemWallLayerVerts h ℓ).length = (elemWallLayerCoords h ℓ).length := List.length_map _
      refine ⟨idx, hvlen.symm ▸ hidx_lt, ?_⟩
      have hmod : (elemWallLayerVerts h ℓ)[(idx + 1) % (elemWallLayerVerts h ℓ).length]'(Nat.mod_lt _ (by wr_omega)) =
          (elemWallLayerVerts h ℓ)[idx + 1]'(hvlen.symm ▸ hidx1_lt) := by
        congr 1; exact Nat.mod_eq_of_lt (hvlen.symm ▸ hidx1_lt)
      rw [hmod]
      simp only [elemWallLayerVerts, List.getElem_map, hc0, hc1]
      have hsub_r : b - 1 - (b - 1 - r) = r := by wr_omega
      have hfl_r : fL (b - 1 - r) =
          if r % 2 = p then [(r, 2 * t + p), (r, 2 * t + q)] else [(r, 2 * t + q), (r, 2 * t + p)] := by
        dsimp only [fL]; rw [hsub_r]
      simp only [hfl_r]
      split_ifs <;> rcases Nat.mod_two_eq_zero_or_one ℓ with hℓ2 | hℓ2 <;>
        simp [t, p, q, hℓ2, Sym2.eq_swap]
    obtain ⟨idx, hidx, hpair_eq⟩ := hpair_in_layer
    have hLspec := W.layerCycle_spec hodd hℓ
    constructor
    · intro k hk
      rw [← hsm.1 k hk]
      constructor
      · intro hmem
        exact W.rowSubpathLeft_inter_layerCycle hodd hℓ hr1 hr2 hloℓ hhi1 hhi2 (List.getElem_mem hk) hmem
      · intro hmem
        exact hLspec.2.1 _ |>.mpr (Or.inr ⟨idx, hidx, hpair_eq.symm ▸ hmem⟩)
    · intro k hk
      rw [← hsm.2 k hk]
      constructor
      · intro hmem
        -- Both endpoints of `P.edges[k]` lie in `P.verts ∩ (W.layerCycle ℓ).verts`, hence in `[a, b]`!
        have hk1 : k < (W.rowSubpathLeft r jHi jLo).verts.length := by have := hPspec.1.2.2.1; wr_omega
        have hk2 : k + 1 < (W.rowSubpathLeft r jHi jLo).verts.length := by have := hPspec.1.2.2.1; wr_omega
        have hEP_spec := hPspec.1.2.2.2.2 ⟨k, hk⟩
        rcases List.mem_iff_getElem.mp hmem with ⟨rE, hrE, hrE_eq⟩
        obtain ⟨hLc_lt, hjoinsL⟩ := hLspec.1.2.2.2.2.2 ⟨rE, hrE⟩
        have hjeq : G.edge ⟨(W.rowSubpathLeft r jHi jLo).edges[k]'hk, hEP_spec.1⟩ =
            G.edge ⟨(W.layerCycle ℓ).edges[rE]'hrE, hLc_lt⟩ := by
          congr 1; exact Fin.ext hrE_eq.symm
        have hjoins := hEP_spec.2.2
        simp only [Fin.getElem_fin] at hjoins hjoinsL
        rw [hjeq, list_getD_eq_getElem _ _ hk1, list_getD_eq_getElem _ _ hk2] at hjoins
        have hrE_v : rE < (W.layerCycle ℓ).verts.length := hLspec.1.2.1 ▸ hrE
        have hrE_v2 : (rE + 1) % (W.layerCycle ℓ).verts.length < (W.layerCycle ℓ).verts.length :=
          Nat.mod_lt _ (by wr_omega)
        rw [list_getD_eq_getElem _ _ hrE_v, list_getD_eq_getElem _ _ hrE_v2] at hjoinsL
        have hv1L : (W.rowSubpathLeft r jHi jLo).verts[k]'hk1 ∈ (W.layerCycle ℓ).verts := by
          rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hjoinsL with ⟨g1, g2⟩ | ⟨g1, g2⟩
          · rw [← h1, g1]; exact List.getElem_mem _
          · rw [← h1, g1]; exact List.getElem_mem _
          · rw [← h2, g2]; exact List.getElem_mem _
          · rw [← h2, g2]; exact List.getElem_mem _
        have hv2L : (W.rowSubpathLeft r jHi jLo).verts[k + 1]'hk2 ∈ (W.layerCycle ℓ).verts := by
          rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hjoinsL with ⟨g1, g2⟩ | ⟨g1, g2⟩
          · rw [← h2, g2]; exact List.getElem_mem _
          · rw [← h2, g2]; exact List.getElem_mem _
          · rw [← h1, g1]; exact List.getElem_mem _
          · rw [← h1, g1]; exact List.getElem_mem _
        have h1ab := (hsm.1 k hk1).mp (W.rowSubpathLeft_inter_layerCycle hodd hℓ hr1 hr2 hloℓ hhi1 hhi2
          (List.getElem_mem hk1) hv1L)
        have h2ab := (hsm.1 (k + 1) hk2).mp (W.rowSubpathLeft_inter_layerCycle hodd hℓ hr1 hr2 hloℓ hhi1 hhi2
          (List.getElem_mem hk2) hv2L)
        exact (hsm.2 k hk).mpr ⟨h1ab.1, by wr_omega⟩
      · intro hmem
        exact hLspec.2.2 _ |>.mpr ⟨idx, hidx, hpair_eq.symm ▸ hmem⟩

/-- On the left side of layer `ℓ` (`2 * ℓ + 2 < h`), `elemWallLayerCoords` traverses rows from bottom
to top (strictly decreasing row index). Hence for `ℓ < r₂ < r₁ < h - 1 - ℓ`, every vertex on the
left-side horizontal edge of row `r₁` appears strictly before every vertex on the left-side
horizontal edge of row `r₂` in `(W.layerCycle ℓ).verts`. -/
lemma layerCycle_left_row_idxOf_mono {G : Graph} {h ℓ r₁ r₂ : ℕ}
    (hodd : Odd h) (hl : 2 * ℓ + 2 < h) (hr2 : ℓ < r₂) (h21 : r₂ < r₁) (hr1 : r₁ < h - 1 - ℓ)
    (W : Wall G h h) {v₁ v₂ : ℕ}
    (hv1 : v₁ ∈ (W.subdiv.edgePath s(gridVertex (2 * h) r₁ (2 * ℓ + 1), gridVertex (2 * h) r₁ (2 * ℓ))).verts)
    (hv2 : v₂ ∈ (W.subdiv.edgePath s(gridVertex (2 * h) r₂ (2 * ℓ + 1), gridVertex (2 * h) r₂ (2 * ℓ))).verts) :
    v₁ ∈ (W.layerCycle ℓ).verts ∧ v₂ ∈ (W.layerCycle ℓ).verts ∧
    (W.layerCycle ℓ).verts.idxOf v₁ < (W.layerCycle ℓ).verts.idxOf v₂ := by
  let t := ℓ
  let b := h - 1 - ℓ
  let p := ℓ % 2
  let q := 1 - p
  let top := (List.range (2 * b - 2 * t + 1)).map fun k => (t, 2 * t + p + k)
  let right := (List.range (b - t - 1)).flatMap fun k =>
    let i := t + 1 + k
    if i % 2 = p then [(i, 2 * b + q), (i, 2 * b + p)] else [(i, 2 * b + p), (i, 2 * b + q)]
  let bottom := (List.range (2 * b - 2 * t + 1)).map fun k => (b, 2 * b + q - k)
  let fL : ℕ → List (ℕ × ℕ) := fun k =>
    let i := b - 1 - k
    if i % 2 = p then [(i, 2 * t + p), (i, 2 * t + q)] else [(i, 2 * t + q), (i, 2 * t + p)]
  let left := (List.range (b - t - 1)).flatMap fL
  have hcoords_eq : elemWallLayerCoords h ℓ = top ++ right ++ bottom ++ left := rfl
  have hfL : ∀ k < b - t - 1, (fL k).length = 2 := fun k _ => by dsimp only [fL]; split_ifs <;> rfl
  have hleft_len : ∀ n (f : ℕ → List (ℕ × ℕ)), (∀ k < n, (f k).length = 2) →
      ((List.range n).flatMap f).length = 2 * n := by
    intro n f hf; induction n with
    | zero => simp
    | succ m ihm =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        ihm (fun k hk => hf k (by wr_omega)), hf m (by wr_omega)]; wr_omega
  have hleft_get : ∀ (n : ℕ) (f : ℕ → List (ℕ × ℕ)) (hf : ∀ k < n, (f k).length = 2) (k : ℕ) (hk : k < n),
      ((List.range n).flatMap f)[2 * k]'(by rw [hleft_len n f hf]; wr_omega) = (f k)[0]'(by rw [hf k hk]; wr_omega) ∧
      ((List.range n).flatMap f)[2 * k + 1]'(by rw [hleft_len n f hf]; wr_omega) = (f k)[1]'(by rw [hf k hk]; wr_omega) := by
    intro n f hf; induction n with
    | zero => intro k hk; wr_omega
    | succ m ihm =>
      intro k hk
      have hlen_m := hleft_len m f (fun j hj => hf j (by wr_omega))
      by_cases hkm : k < m
      · have ihk := ihm (fun j hj => hf j (by wr_omega)) k hkm
        exact ⟨by simp only [List.range_succ, List.flatMap_append,
            List.getElem_append_left (by wr_omega : 2 * k < ((List.range m).flatMap f).length)]; exact ihk.1,
          by simp only [List.range_succ, List.flatMap_append,
            List.getElem_append_left (by wr_omega : 2 * k + 1 < ((List.range m).flatMap f).length)]; exact ihk.2⟩
      · have hkeq : k = m := by wr_omega
        subst hkeq
        exact ⟨by simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
            List.getElem_append_right (by wr_omega : ((List.range k).flatMap f).length ≤ 2 * k)]; congr 1; wr_omega,
          by simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
            List.getElem_append_right (by wr_omega : ((List.range k).flatMap f).length ≤ 2 * k + 1)]; congr 1; wr_omega⟩
  wr_set vs := elemWallLayerVerts h ℓ
  wr_set pref := (top ++ right ++ bottom).length
  have hLlen : left.length = 2 * (b - t - 1) := hleft_len _ fL hfL
  have hvs_len : vs.length = (elemWallLayerCoords h ℓ).length := List.length_map _
  have hcoords_len : (elemWallLayerCoords h ℓ).length = pref + 2 * (b - t - 1) := by
    rw [hcoords_eq, List.length_append, hLlen]
  -- Helper: for any `r` with `ℓ < r < h - 1 - ℓ`, every vertex `v` of `edgePath s((r, 2*ℓ+1), (r, 2*ℓ))`
  -- lies in block `idx(r)` OR block `idx(r) + 1` of the `flatMap` defining `(W.layerCycle ℓ).verts`!
  let idxOfRow (r : ℕ) : ℕ := pref + 2 * (b - 1 - r)
  let seg (i : Fin vs.length) : List ℕ :=
    (W.subdiv.orientEdgePath (vs[i.1]'i.2)
      (vs[(i.1 + 1) % vs.length]'(Nat.mod_lt _ (Fin.pos i)))).verts.dropLast
  have hCy_eq : (W.layerCycle ℓ).verts = (List.finRange vs.length).flatMap seg := rfl
  have hCy_nd : (W.layerCycle ℓ).verts.Nodup := (W.layerCycle_spec hodd hl).1.2.2.1
  have hmem_block : ∀ r (hrA : ℓ < r) (hrB : r < h - 1 - ℓ) (v : ℕ),
      v ∈ (W.subdiv.edgePath s(gridVertex (2 * h) r (2 * ℓ + 1), gridVertex (2 * h) r (2 * ℓ))).verts →
      ∃ j : Fin vs.length, (j.1 = idxOfRow r ∨ j.1 = idxOfRow r + 1) ∧ v ∈ seg j := by
    intro r hrA hrB v hv
    have hkr : b - 1 - r < b - t - 1 := by wr_omega
    have hj0 : idxOfRow r < vs.length := by dsimp only [idxOfRow]; wr_omega
    have hj1 : idxOfRow r + 1 < vs.length := by dsimp only [idxOfRow]; wr_omega
    have hgetL := hleft_get (b - t - 1) fL hfL (b - 1 - r) hkr
    have hle0 : (top ++ right ++ bottom).length ≤ idxOfRow r := by dsimp only [idxOfRow, pref]; wr_omega
    have hle1 : (top ++ right ++ bottom).length ≤ idxOfRow r + 1 := by dsimp only [idxOfRow, pref]; wr_omega
    have hc0 : (elemWallLayerCoords h ℓ)[idxOfRow r]'(by wr_omega) = (fL (b - 1 - r))[0]'(by rw [hfL _ hkr]; wr_omega) := by
      simp only [hcoords_eq, List.getElem_append_right hle0]
      have hsub : idxOfRow r - (top ++ right ++ bottom).length = 2 * (b - 1 - r) := by dsimp only [idxOfRow, pref]; wr_omega
      simpa only [left, hsub] using hgetL.1
    have hc1 : (elemWallLayerCoords h ℓ)[idxOfRow r + 1]'(by wr_omega) = (fL (b - 1 - r))[1]'(by rw [hfL _ hkr]; wr_omega) := by
      simp only [hcoords_eq, List.getElem_append_right hle1]
      have hsub : idxOfRow r + 1 - (top ++ right ++ bottom).length = 2 * (b - 1 - r) + 1 := by dsimp only [idxOfRow, pref]; wr_omega
      simpa only [left, hsub] using hgetL.2
    have hpair : s(vs[idxOfRow r]'hj0, vs[(idxOfRow r + 1) % vs.length]'(Nat.mod_lt _ (by wr_omega))) =
        s(gridVertex (2 * h) r (2 * ℓ + 1), gridVertex (2 * h) r (2 * ℓ)) := by
      have hmod : vs[(idxOfRow r + 1) % vs.length]'(Nat.mod_lt _ (by wr_omega)) = vs[idxOfRow r + 1]'hj1 := by
        congr 1; exact Nat.mod_eq_of_lt hj1
      rw [hmod]
      simp only [vs, elemWallLayerVerts, List.getElem_map, hc0, hc1]
      have hsub_r : b - 1 - (b - 1 - r) = r := by wr_omega
      have hfl_r : fL (b - 1 - r) =
          if r % 2 = p then [(r, 2 * t + p), (r, 2 * t + q)] else [(r, 2 * t + q), (r, 2 * t + p)] := by
        dsimp only [fL]; rw [hsub_r]
      simp only [hfl_r]
      split_ifs <;> rcases Nat.mod_two_eq_zero_or_one ℓ with hℓ2 | hℓ2 <;>
        simp [t, p, q, hℓ2, Sym2.eq_swap]
    have hP0 := orientEdgePath_spec W.subdiv
      (elemWallLayerVerts_mem_verts hodd hl (List.getElem_mem hj0))
      (elemWallLayerVerts_mem_verts hodd hl (List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt hj0))))
      (elemWallLayerVerts_adj hodd hl (idxOfRow r) hj0)
    have hv_in_P0 : v ∈ (W.subdiv.orientEdgePath (vs[idxOfRow r]'hj0)
        (vs[(idxOfRow r + 1) % vs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj0)))).verts :=
      (hP0.2.2.2.2.1 v).mpr (hpair.symm ▸ hv)
    wr_set Q0 := W.subdiv.orientEdgePath (vs[idxOfRow r]'hj0)
      (vs[(idxOfRow r + 1) % vs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj0)))
    have hsplitQ : Q0.verts = Q0.verts.dropLast ++ [Q0.last] := by
      have hne := hP0.1.1
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      exact congrArg (Q0.verts.dropLast ++ ·) (congrArg (fun x => [x]) (list_getLast_eq_getLastD' 0 hne))
    rw [hsplitQ, List.mem_append, List.mem_singleton] at hv_in_P0
    rcases hv_in_P0 with hdl | rfl
    · exact ⟨⟨idxOfRow r, hj0⟩, Or.inl rfl, hdl⟩
    · refine ⟨⟨idxOfRow r + 1, hj1⟩, Or.inr rfl, ?_⟩
      have hP1 := orientEdgePath_spec W.subdiv
        (elemWallLayerVerts_mem_verts hodd hl (List.getElem_mem hj1))
        (elemWallLayerVerts_mem_verts hodd hl (List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt hj1))))
        (elemWallLayerVerts_adj hodd hl (idxOfRow r + 1) hj1)
      have hfirst1 : (W.subdiv.orientEdgePath (vs[idxOfRow r + 1]'hj1)
          (vs[(idxOfRow r + 1 + 1) % vs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj1)))).verts[0]'(by have := hP1.2.2.2.1; wr_omega) =
          Q0.last := by
        rw [path_verts_getElem_zero' hP1.1.1, hP1.2.1, hP0.2.2.1]
        congr 2; exact (Nat.mod_eq_of_lt hj1).symm
      have h0lt : 0 < (seg ⟨idxOfRow r + 1, hj1⟩).length := by
        dsimp only [seg]; rw [List.length_dropLast]; have := hP1.2.2.2.1; wr_omega
      have hget0 : (seg ⟨idxOfRow r + 1, hj1⟩)[0]'h0lt = Q0.last := by
        dsimp only [seg]; rw [List.getElem_dropLast]; exact hfirst1
      rw [← hget0]; exact List.getElem_mem h0lt
  have hflat_idxOf : ∀ (j₁ j₂ : Fin vs.length) (x₁ x₂ : ℕ),
      j₁.1 < j₂.1 → x₁ ∈ seg j₁ → x₂ ∈ seg j₂ →
      x₁ ∈ (W.layerCycle ℓ).verts ∧ x₂ ∈ (W.layerCycle ℓ).verts ∧
      (W.layerCycle ℓ).verts.idxOf x₁ < (W.layerCycle ℓ).verts.idxOf x₂ := by
    intro j₁ j₂ x₁ x₂ hj12 hx1 hx2
    have hm1 : x₁ ∈ (W.layerCycle ℓ).verts := List.mem_flatMap.mpr ⟨j₁, List.mem_finRange j₁, hx1⟩
    have hm2 : x₂ ∈ (W.layerCycle ℓ).verts := List.mem_flatMap.mpr ⟨j₂, List.mem_finRange j₂, hx2⟩
    refine ⟨hm1, hm2, ?_⟩
    have hsplit : (W.layerCycle ℓ).verts =
        ((List.finRange vs.length).take j₂.1).flatMap seg ++
        ((List.finRange vs.length).drop j₂.1).flatMap seg := by
      rw [hCy_eq, ← List.flatMap_append, List.take_append_drop]
    have hx1_L : x₁ ∈ ((List.finRange vs.length).take j₂.1).flatMap seg := by
      refine List.mem_flatMap.mpr ⟨j₁, ?_, hx1⟩
      rw [List.mem_iff_getElem]
      refine ⟨j₁.1, by simp; wr_omega, by simp⟩
    have hx2_R : x₂ ∈ ((List.finRange vs.length).drop j₂.1).flatMap seg := by
      refine List.mem_flatMap.mpr ⟨j₂, ?_, hx2⟩
      rw [List.mem_iff_getElem]
      refine ⟨0, by simp, by simp⟩
    have hnd_split : (((List.finRange vs.length).take j₂.1).flatMap seg ++
        ((List.finRange vs.length).drop j₂.1).flatMap seg).Nodup := hsplit ▸ hCy_nd
    obtain ⟨hndL, _, hdisj⟩ := List.nodup_append.mp hnd_split
    have hx2_notL : x₂ ∉ ((List.finRange vs.length).take j₂.1).flatMap seg :=
      fun h => hdisj x₂ h x₂ hx2_R rfl
    have h1 := List.idxOf_lt_length_iff.mpr hx1_L
    have h2 : (((List.finRange vs.length).take j₂.1).flatMap seg ++
        ((List.finRange vs.length).drop j₂.1).flatMap seg).idxOf x₁ =
        (((List.finRange vs.length).take j₂.1).flatMap seg).idxOf x₁ := by
      rw [List.idxOf_append_of_mem hx1_L]
    have h3 : (((List.finRange vs.length).take j₂.1).flatMap seg ++
        ((List.finRange vs.length).drop j₂.1).flatMap seg).idxOf x₂ =
        (((List.finRange vs.length).take j₂.1).flatMap seg).length +
        (((List.finRange vs.length).drop j₂.1).flatMap seg).idxOf x₂ := by
      rw [List.idxOf_append_of_notMem hx2_notL]
    rw [hsplit, h2, h3]; wr_omega
  obtain ⟨j₁, hj1_eq, hv1_seg⟩ := hmem_block r₁ (by wr_omega) hr1 v₁ hv1
  obtain ⟨j₂, hj2_eq, hv2_seg⟩ := hmem_block r₂ hr2 (by wr_omega) v₂ hv2
  have hj12 : j₁.1 < j₂.1 := by
    have : idxOfRow r₁ + 1 < idxOfRow r₂ := by dsimp only [idxOfRow]; wr_omega
    rcases hj1_eq with h1 | h1 <;> rcases hj2_eq with h2 | h2 <;> wr_omega
  exact hflat_idxOf j₁ j₂ v₁ v₂ hj12 hv1_seg hv2_seg

/-! ## Section 3: Annulus reachability and lifting cycles/paths into `S_work` -/

/-- If `v ∈ B_Z.compassVerts` is reachable from `C_comp 3` in `B_Z.compassGraph` avoiding both
`T.trackNodes Γ_e` and `T.trackNodes Γ_w`, then every cell `c` of `R_cyl` containing `v` lies in
the annulus (`T.onDiskSide Γ_e` and `T.onOuterSide Γ_w`). -/
lemma annulus_reach_side {G : Graph} {σ : ℕ} (hσ : 10 ≤ σ)
    {Z : Finset ℕ} (B : Wall G (6 * σ + 21) (6 * σ + 21)) (hdisjZ : Disjoint B.verts (Z : Set ℕ))
    {R_cyl : Rendition}
    (hR_cyl : R_cyl.IsRendition (B.toDeleteVerts hdisjZ).compassSociety)
    (hCyl : R_cyl.IsCylindrical)
    (T : TracedMap (B.toDeleteVerts hdisjZ).compassSociety R_cyl)
    {C_e C_3 C_w : Cycle}
    (hCe_v : C_e.verts = ((B.toDeleteVerts hdisjZ).layerCycle 2).verts)
    (hC3_v : C_3.verts = ((B.toDeleteVerts hdisjZ).layerCycle 3).verts)
    (hC3_c : C_3.IsCycleIn (B.toDeleteVerts hdisjZ).compassGraph)
    (hCw_v : C_w.verts = ((B.toDeleteVerts hdisjZ).layerCycle (σ + 5)).verts)
    (hGe : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl C_e)
    (hAve : Rendition.AvoidsCenter R_cyl C_e)
    (hG3 : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl C_3)
    (hAv3 : Rendition.AvoidsCenter R_cyl C_3)
    (hGw : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl C_w)
    (hAvw : Rendition.AvoidsCenter R_cyl C_w)
    (hlab_3 : ∀ c ∈ T.fullTrace hR_cyl hG3 hAv3, ∃ v, T.map.lab c = some v)
    (h3_in_e : ∀ z ∈ T.fullTrace hR_cyl hG3 hAv3, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) z)
    {u₀ v : ℕ} (hu0 : u₀ ∈ C_3.verts)
    (hr_e : Relation.ReflTransGen (AdjAvoid T (T.fullTrace hR_cyl hGe hAve)) u₀ v)
    (hr_w : Relation.ReflTransGen (AdjAvoid T (T.fullTrace hR_cyl hGw hAvw)) u₀ v) :
    let Γ_e := T.fullTrace hR_cyl hGe hAve
    let Γ_w := T.fullTrace hR_cyl hGw hAvw
    v ∉ T.trackNodes Γ_e ∧ v ∉ T.trackNodes Γ_w ∧
    (∀ c : Fin R_cyl.cells.length, v ∈ R_cyl.cells[c].verts →
      T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) c) ∧
      T.onOuterSide Γ_w (T.shrunkFace (fun _ => false) c)) := by
  let B_Z := B.toDeleteVerts hdisjZ
  let h := 6 * σ + 21
  have hodd : Odd h := ⟨3 * σ + 10, by wr_omega⟩
  wr_set Γ_e := T.fullTrace hR_cyl hGe hAve
  wr_set Γ_3 := T.fullTrace hR_cyl hG3 hAv3
  wr_set Γ_w := T.fullTrace hR_cyl hGw hAvw
  have hΓe_cyc := T.fullTrace_isCycle hR_cyl hGe hAve
  have hΓ3_cyc := T.fullTrace_isCycle hR_cyl hG3 hAv3
  have hΓw_cyc := T.fullTrace_isCycle hR_cyl hGw hAvw
  -- Anchor `v₀ ∈ C_3.verts` from flag `Γ_3[0]`!
  have hz0_mem : Γ_3[0]'hΓ3_cyc.1 ∈ Γ_3 := List.getElem_mem _
  obtain ⟨v₀, hv0_lab⟩ := hlab_3 _ hz0_mem
  have hv0_C3 : v₀ ∈ C_3.verts := T.trackNodes_fullTrace_subset hR_cyl hG3 hAv3 ⟨_, hz0_mem, hv0_lab⟩
  have hC3_nt_e : ∀ x ∈ C_3.verts, x ∉ T.trackNodes Γ_e := fun x hx htr =>
    Set.disjoint_left.mp (B_Z.layerCycle_disjoint hodd (by wr_omega : 2 * 3 + 2 < h) (by wr_omega : 2 * 2 + 2 < h) (by wr_omega))
      (hC3_v ▸ hx) (hCe_v ▸ T.trackNodes_fullTrace_subset hR_cyl hGe hAve htr)
  have hC3_nt_w : ∀ x ∈ C_3.verts, x ∉ T.trackNodes Γ_w := fun x hx htr =>
    Set.disjoint_left.mp (B_Z.layerCycle_disjoint hodd (by wr_omega : 2 * 3 + 2 < h) (by wr_omega : 2 * (σ + 5) + 2 < h) (by wr_omega))
      (hC3_v ▸ hx) (hCw_v ▸ T.trackNodes_fullTrace_subset hR_cyl hGw hAvw htr)
  have hr_e' : Relation.ReflTransGen (AdjAvoid T Γ_e) v₀ v :=
    (adjAvoid_of_cycle T hC3_c hC3_nt_e hv0_C3 hu0).trans hr_e
  have hres_e := reach_avoids_track_on_side hR_cyl hCyl T hΓe_cyc (fun _ => false)
    (hC3_nt_e v₀ hv0_C3) hv0_lab (h3_in_e _ hz0_mem).symm hr_e'
  have hC3_out_w := Wall.layer_on_outer_side_of_deeper hσ B_Z hR_cyl hCyl T (by wr_omega : 1 ≤ 3)
    (by wr_omega : 3 < σ + 5) (by wr_omega) hC3_v hC3_c hCw_v hGw hAvw
  have hres_w := reach_avoids_track_on_side hR_cyl hCyl T hΓw_cyc (fun _ => false)
    (hC3_nt_w v₀ hv0_C3) hv0_lab ((hC3_out_w v₀ hv0_C3).2.1 _ hv0_lab).symm
    ((adjAvoid_of_cycle T hC3_c hC3_nt_w hv0_C3 hu0).trans hr_w)
  exact ⟨hres_e.1, hres_w.1, fun c hvc => ⟨(hres_e.2.2 c hvc).symm, (hres_w.2.2 c hvc).symm⟩⟩

/-- Lift a grounded cycle `C` in `B_Z.compassGraph` whose every edge belongs to an annulus cell
into `D.S_work.graph`. -/
@[expose] noncomputable def liftCycleWork {G : Graph} {σ : ℕ} {Z : Finset ℕ}
    {B : Wall G (6 * σ + 21) (6 * σ + 21)} {hdisjZ : Disjoint B.verts (Z : Set ℕ)}
    {R_cyl : Rendition} {T : TracedMap (B.toDeleteVerts hdisjZ).compassSociety R_cyl}
    {Γ_e Γ_w : List (Fin T.map.F)}
    (D : WallSphereData Z B hdisjZ T Γ_e Γ_w) (C : Cycle) : Cycle where
  verts := C.verts.map D.vs_work.idxOf
  edges := C.edges.map fun e =>
    if he : e < (B.toDeleteVerts hdisjZ).compassGraph.m then D.annEdgeMap ⟨e, he⟩ else 0

lemma liftCycleWork_spec {G : Graph} {σ : ℕ} {Z : Finset ℕ}
    {B : Wall G (6 * σ + 21) (6 * σ + 21)} {hdisjZ : Disjoint B.verts (Z : Set ℕ)}
    {R_cyl : Rendition} (hR_cyl : R_cyl.IsRendition (B.toDeleteVerts hdisjZ).compassSociety)
    {T : TracedMap (B.toDeleteVerts hdisjZ).compassSociety R_cyl}
    {Γ_e Γ_w : List (Fin T.map.F)}
    (D : WallSphereData Z B hdisjZ T Γ_e Γ_w)
    {C : Cycle} (hG : Rendition.IsGrounded (B.toDeleteVerts hdisjZ).compassSociety R_cyl C)
    (hann : ∀ (e : Fin (B.toDeleteVerts hdisjZ).compassGraph.m), e.1 ∈ C.edges →
      let i := Rendition.cellOfEdge hR_cyl e.2
      T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i) ∧
      T.onOuterSide Γ_w (T.shrunkFace (fun _ => false) i)) :
    let C' := liftCycleWork D C
    (∀ v ∈ C.verts, v ∈ D.vs_work) ∧
    C'.IsCycleIn D.S_work.graph ∧
    Rendition.IsGrounded D.S_work D.R_work C' ∧
    Rendition.AvoidsCenter D.R_work C' := by
  let B_Z := B.toDeleteVerts hdisjZ
  have hC := hG.1
  have hv_mem : ∀ v ∈ C.verts, v ∈ D.vs_work := by
    intro v hv
    rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
    have hke : k < C.edges.length := hC.2.1 ▸ hk
    obtain ⟨helt, hjoins⟩ := hC.2.2.2.2.2 ⟨k, hke⟩
    have ha := hann ⟨C.edges[k]'hke, helt⟩ (List.getElem_mem hke)
    obtain ⟨_, h1, h2, _, _⟩ := D.hannEdgeMap_spec hR_cyl ⟨C.edges[k]'hke, helt⟩ ha.1 ha.2
    rw [list_getD_eq_getElem _ _ hk] at hjoins
    rcases hjoins with ⟨g1, _⟩ | ⟨_, g2⟩
    · rw [← g1]; exact h1
    · rw [← g2]; exact h2
  have hrel_inj : ∀ {u v}, u ∈ D.vs_work → v ∈ D.vs_work → D.vs_work.idxOf u = D.vs_work.idxOf v → u = v := by
    intro u v hu hv heq
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hu)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)
    rw [← h1, ← h2]; congr 1
  have hC'_cyc : (liftCycleWork D C).IsCycleIn D.S_work.graph := by
    refine ⟨by simp [liftCycleWork, hC.1], by simp [liftCycleWork, hC.2.1],
      hC.2.2.1.map_on fun a ha b hb heq => hrel_inj (hv_mem a ha) (hv_mem b hb) heq,
      ?_, fun v hv => by
        rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        rw [D.hS_work_n]; exact List.idxOf_lt_length_iff.mpr (hv_mem u hu),
      ?_⟩
    · rw [List.nodup_iff_injective_getElem]
      intro a b hab
      have ha : a.1 < C.edges.length := by simpa [liftCycleWork] using a.2
      have hb : b.1 < C.edges.length := by simpa [liftCycleWork] using b.2
      have hea : C.edges[a.1]'ha < (B.toDeleteVerts hdisjZ).compassGraph.m := (hC.2.2.2.2.2 ⟨a.1, ha⟩).choose
      have heb : C.edges[b.1]'hb < (B.toDeleteVerts hdisjZ).compassGraph.m := (hC.2.2.2.2.2 ⟨b.1, hb⟩).choose
      simp only [liftCycleWork, List.getElem_map, hea, heb, ↓reduceDIte] at hab
      have ha_ann := hann ⟨C.edges[a.1]'ha, hea⟩ (List.getElem_mem ha)
      have hb_ann := hann ⟨C.edges[b.1]'hb, heb⟩ (List.getElem_mem hb)
      have heq_f := D.hannEdgeMap_inj hR_cyl ⟨_, hea⟩ ⟨_, heb⟩ ha_ann.1 ha_ann.2 hb_ann.1 hb_ann.2 hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hC.2.2.2.1).mp (congrArg Fin.val heq_f))
    · intro k
      have hk : k.1 < C.edges.length := by simpa [liftCycleWork] using k.2
      obtain ⟨hek, hjoins⟩ := hC.2.2.2.2.2 ⟨k.1, hk⟩
      have hek' : C.edges[k.1]'hk < (B.toDeleteVerts hdisjZ).compassGraph.m := hek
      have hann_k := hann ⟨_, hek'⟩ (List.getElem_mem hk)
      obtain ⟨hlt, _, _, hedge_eq, _⟩ := D.hannEdgeMap_spec hR_cyl ⟨_, hek'⟩ hann_k.1 hann_k.2
      have hval : (liftCycleWork D C).edges[k] = D.annEdgeMap ⟨_, hek'⟩ := by
        rw [Fin.getElem_fin]; simp only [liftCycleWork, List.getElem_map, hek', ↓reduceDIte]
      refine ⟨by rw [hval]; exact hlt, ?_⟩
      have hedge : D.S_work.graph.edge ⟨(liftCycleWork D C).edges[k], by rw [hval]; exact hlt⟩ =
          (D.vs_work.idxOf (B_Z.compassGraph.edge ⟨C.edges[k.1]'hk, hek'⟩).1,
           D.vs_work.idxOf (B_Z.compassGraph.edge ⟨C.edges[k.1]'hk, hek'⟩).2) := by
        have hfin : (⟨(liftCycleWork D C).edges[k], by rw [hval]; exact hlt⟩ : Fin D.S_work.graph.m) =
            ⟨D.annEdgeMap ⟨_, hek'⟩, hlt⟩ := Fin.ext hval
        rw [hfin]; exact hedge_eq
      change Joins (D.S_work.graph.edge _) _ _
      rw [hedge]
      have hk_v : k.1 < C.verts.length := hC.2.1 ▸ hk
      have hk1_v : (k.1 + 1) % C.verts.length < C.verts.length := Nat.mod_lt _ (by wr_omega)
      rw [list_getD_eq_getElem _ _ hk_v, list_getD_eq_getElem _ _ hk1_v] at hjoins
      rw [list_getD_eq_getElem _ _ (by simp [liftCycleWork]; wr_omega),
          list_getD_eq_getElem _ _ (by simp [liftCycleWork]; exact hk1_v)]
      simp only [liftCycleWork, List.getElem_map, List.length_map]
      rcases hjoins with ⟨g1, g2⟩ | ⟨g1, g2⟩
      · exact Or.inl ⟨congrArg D.vs_work.idxOf g1, congrArg D.vs_work.idxOf g2⟩
      · exact Or.inr ⟨congrArg D.vs_work.idxOf g1, congrArg D.vs_work.idxOf g2⟩
  have hAv' : Rendition.AvoidsCenter D.R_work (liftCycleWork D C) := by
    intro hctr e he he0
    rcases List.mem_map.mp he with ⟨e0, he0C, rfl⟩
    rcases List.mem_iff_getElem.mp he0C with ⟨k, hk, rfl⟩
    have hek : C.edges[k]'hk < (B.toDeleteVerts hdisjZ).compassGraph.m := (hC.2.2.2.2.2 ⟨k, hk⟩).choose
    simp only [hek, ↓reduceDIte] at he0
    have hann_k := hann ⟨_, hek⟩ (List.getElem_mem hk)
    have hnot0 := (D.hannEdgeMap_spec hR_cyl ⟨_, hek⟩ hann_k.1 hann_k.2).2.2.2.2
    have hceq : D.R_work.cells[D.R_work.center]'hctr = D.R_work.cells[0]'(by rw [← D.hcenter_zero]; exact D.hCyl_work.1) := by
      congr 1; exact D.hcenter_zero
    exact hnot0 (hceq ▸ he0)
  have hG' : Rendition.IsGrounded D.S_work D.R_work (liftCycleWork D C) := by
    refine ⟨hC'_cyc, ?_, ?_⟩
    · intro e he c hc hec
      rcases List.mem_iff_getElem.mp hc with ⟨idx, hidx, rfl⟩
      by_cases hi0 : idx = D.R_work.center
      · exact (hAv' (hi0 ▸ hidx) e he (by simpa [hi0] using hec)).elim
      · exact D.hCyl_work.2 ⟨idx, hidx⟩ hi0
    · obtain ⟨i₁, i₂, hi12, ⟨e₁, he₁, hc₁⟩, ⟨e₂, he₂, hc₂⟩⟩ := hG.2.2
      rcases List.mem_iff_getElem.mp he₁ with ⟨k1, hk1, rfl⟩
      rcases List.mem_iff_getElem.mp he₂ with ⟨k2, hk2, rfl⟩
      have he1_lt : C.edges[k1]'hk1 < (B.toDeleteVerts hdisjZ).compassGraph.m := (hC.2.2.2.2.2 ⟨k1, hk1⟩).choose
      have he2_lt : C.edges[k2]'hk2 < (B.toDeleteVerts hdisjZ).compassGraph.m := (hC.2.2.2.2.2 ⟨k2, hk2⟩).choose
      have ha1 := hann ⟨_, he1_lt⟩ (List.getElem_mem hk1)
      have ha2 := hann ⟨_, he2_lt⟩ (List.getElem_mem hk2)
      have hne_c : Rendition.cellOfEdge hR_cyl he1_lt ≠ Rendition.cellOfEdge hR_cyl he2_lt := by
        rw [(Rendition.cellOfEdge_unique hR_cyl he1_lt hc₁).symm,
            (Rendition.cellOfEdge_unique hR_cyl he2_lt hc₂).symm]; exact hi12
      obtain ⟨hk1', _, _, _, _⟩ := D.hannEdgeMap_spec hR_cyl ⟨_, he1_lt⟩ ha1.1 ha1.2
      obtain ⟨hk2', _, _, _, _⟩ := D.hannEdgeMap_spec hR_cyl ⟨_, he2_lt⟩ ha2.1 ha2.2
      have hne_w := D.hannEdgeMap_diff_cell hR_cyl ⟨_, he1_lt⟩ ⟨_, he2_lt⟩ ha1.1 ha1.2 ha2.1 ha2.2 hne_c hk1' hk2'
      refine ⟨Rendition.cellOfEdge D.hR_work hk1', Rendition.cellOfEdge D.hR_work hk2', hne_w,
        ⟨D.annEdgeMap ⟨_, he1_lt⟩, List.mem_map.mpr ⟨_, List.getElem_mem hk1, by simp only [he1_lt, ↓reduceDIte]⟩,
          Rendition.cellOfEdge_mem D.hR_work hk1'⟩,
        ⟨D.annEdgeMap ⟨_, he2_lt⟩, List.mem_map.mpr ⟨_, List.getElem_mem hk2, by simp only [he2_lt, ↓reduceDIte]⟩,
          Rendition.cellOfEdge_mem D.hR_work hk2'⟩⟩
  exact ⟨hv_mem, hC'_cyc, hG', hAv'⟩

/-- Lift a nontrivial simple path `P` in `B_Z.compassGraph` whose every edge lies in an annulus
cell into `D.S_work.graph`. -/
@[expose] noncomputable def liftPathWork {G : Graph} {σ : ℕ} {Z : Finset ℕ}
    {B : Wall G (6 * σ + 21) (6 * σ + 21)} {hdisjZ : Disjoint B.verts (Z : Set ℕ)}
    {R_cyl : Rendition} {T : TracedMap (B.toDeleteVerts hdisjZ).compassSociety R_cyl}
    {Γ_e Γ_w : List (Fin T.map.F)}
    (D : WallSphereData Z B hdisjZ T Γ_e Γ_w) (P : Path) : Path where
  verts := P.verts.map D.vs_work.idxOf
  edges := P.edges.map fun e =>
    if he : e < (B.toDeleteVerts hdisjZ).compassGraph.m then D.annEdgeMap ⟨e, he⟩ else 0

lemma liftPathWork_spec {G : Graph} {σ : ℕ} {Z : Finset ℕ}
    {B : Wall G (6 * σ + 21) (6 * σ + 21)} {hdisjZ : Disjoint B.verts (Z : Set ℕ)}
    {R_cyl : Rendition} (hR_cyl : R_cyl.IsRendition (B.toDeleteVerts hdisjZ).compassSociety)
    {T : TracedMap (B.toDeleteVerts hdisjZ).compassSociety R_cyl}
    {Γ_e Γ_w : List (Fin T.map.F)}
    (D : WallSphereData Z B hdisjZ T Γ_e Γ_w)
    {P : Path}
    (hP : P.IsPathIn (B.toDeleteVerts hdisjZ).compassGraph
      {v | v < (B.toDeleteVerts hdisjZ).compassGraph.n} {e | e < (B.toDeleteVerts hdisjZ).compassGraph.m})
    (hP_ne : P.edges ≠ [])
    (hann : ∀ (e : Fin (B.toDeleteVerts hdisjZ).compassGraph.m), e.1 ∈ P.edges →
      let i := Rendition.cellOfEdge hR_cyl e.2
      T.onDiskSide Γ_e (T.shrunkFace (fun _ => false) i) ∧
      T.onOuterSide Γ_w (T.shrunkFace (fun _ => false) i)) :
    let P' := liftPathWork D P
    (∀ v ∈ P.verts, v ∈ D.vs_work) ∧
    P'.IsPathIn D.S_work.graph {v | v < D.S_work.graph.n} {e | e < D.S_work.graph.m} ∧
    P'.edges ≠ [] ∧
    P'.first = D.vs_work.idxOf P.first ∧
    P'.last = D.vs_work.idxOf P.last ∧
    (∀ e ∈ P'.edges, e ∉ (D.R_work.cells[0]'(by rw [← D.hcenter_zero]; exact D.hCyl_work.1)).edges) := by
  let B_Z := B.toDeleteVerts hdisjZ
  have hepos : 0 < P.edges.length := List.length_pos_of_ne_nil hP_ne
  have hv_mem : ∀ v ∈ P.verts, v ∈ D.vs_work := by
    intro v hv
    rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
    by_cases hke : k < P.edges.length
    · obtain ⟨helt, _, hjoins⟩ := hP.2.2.2.2 ⟨k, hke⟩
      have ha := hann ⟨_, helt⟩ (List.getElem_mem hke)
      obtain ⟨_, h1, h2, _, _⟩ := D.hannEdgeMap_spec hR_cyl ⟨_, helt⟩ ha.1 ha.2
      rw [list_getD_eq_getElem _ _ hk] at hjoins
      rcases hjoins with ⟨g1, _⟩ | ⟨_, g2⟩
      · rw [← g1]; exact h1
      · rw [← g2]; exact h2
    · have hk1 : k - 1 < P.edges.length := by have := hP.2.2.1; wr_omega
      have hk_eq : k - 1 + 1 = k := by wr_omega
      obtain ⟨helt, _, hjoins⟩ := hP.2.2.2.2 ⟨k - 1, hk1⟩
      have ha := hann ⟨_, helt⟩ (List.getElem_mem hk1)
      obtain ⟨_, h1, h2, _, _⟩ := D.hannEdgeMap_spec hR_cyl ⟨_, helt⟩ ha.1 ha.2
      rw [show (k - 1) + 1 = k from hk_eq, list_getD_eq_getElem _ _ hk] at hjoins
      rcases hjoins with ⟨_, g2⟩ | ⟨g1, _⟩
      · rw [← g2]; exact h2
      · rw [← g1]; exact h1
  have hrel_inj : ∀ {u v}, u ∈ D.vs_work → v ∈ D.vs_work → D.vs_work.idxOf u = D.vs_work.idxOf v → u = v := by
    intro u v hu hv heq
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hu)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)
    rw [← h1, ← h2]; congr 1
  have hP'_in : (liftPathWork D P).IsPathIn D.S_work.graph {v | v < D.S_work.graph.n} {e | e < D.S_work.graph.m} := by
    refine ⟨by simp [liftPathWork, hP.1],
      hP.2.1.map_on fun a ha b hb heq => hrel_inj (hv_mem a ha) (hv_mem b hb) heq,
      by simp [liftPathWork, hP.2.2.1],
      fun v hv => by
        rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        rw [D.hS_work_n]; exact List.idxOf_lt_length_iff.mpr (hv_mem u hu),
      fun k => ?_⟩
    have hk : k.1 < P.edges.length := by simpa [liftPathWork] using k.2
    obtain ⟨hek, _, hjoins⟩ := hP.2.2.2.2 ⟨k.1, hk⟩
    have hek' : P.edges[k.1]'hk < (B.toDeleteVerts hdisjZ).compassGraph.m := hek
    have ha := hann ⟨_, hek'⟩ (List.getElem_mem hk)
    obtain ⟨hlt, _, _, hedge_eq, _⟩ := D.hannEdgeMap_spec hR_cyl ⟨_, hek'⟩ ha.1 ha.2
    have hval : (liftPathWork D P).edges[k] = D.annEdgeMap ⟨_, hek'⟩ := by
      rw [Fin.getElem_fin]; simp only [liftPathWork, List.getElem_map, hek', ↓reduceDIte]
    refine ⟨by rw [hval]; exact hlt, by rw [hval]; exact hlt, ?_⟩
    have hedge : D.S_work.graph.edge ⟨(liftPathWork D P).edges[k], by rw [hval]; exact hlt⟩ =
        (D.vs_work.idxOf (B_Z.compassGraph.edge ⟨P.edges[k.1]'hk, hek'⟩).1,
         D.vs_work.idxOf (B_Z.compassGraph.edge ⟨P.edges[k.1]'hk, hek'⟩).2) := by
      have hfin : (⟨(liftPathWork D P).edges[k], by rw [hval]; exact hlt⟩ : Fin D.S_work.graph.m) =
          ⟨D.annEdgeMap ⟨_, hek'⟩, hlt⟩ := Fin.ext hval
      rw [hfin]; exact hedge_eq
    change Joins (D.S_work.graph.edge _) _ _
    rw [hedge]
    have hkv1 : k.1 < P.verts.length := by have := hP.2.2.1; wr_omega
    have hkv2 : k.1 + 1 < P.verts.length := by have := hP.2.2.1; wr_omega
    rw [list_getD_eq_getElem _ _ hkv1, list_getD_eq_getElem _ _ hkv2] at hjoins
    rw [list_getD_eq_getElem _ _ (by simp [liftPathWork]; exact hkv1),
        list_getD_eq_getElem _ _ (by simp [liftPathWork]; exact hkv2)]
    simp only [liftPathWork, List.getElem_map]
    rcases hjoins with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact Or.inl ⟨congrArg D.vs_work.idxOf g1, congrArg D.vs_work.idxOf g2⟩
    · exact Or.inr ⟨congrArg D.vs_work.idxOf g1, congrArg D.vs_work.idxOf g2⟩
  refine ⟨hv_mem, hP'_in, by simp [liftPathWork, hP_ne], ?_, ?_, ?_⟩
  · rw [← path_verts_getElem_zero' hP'_in.1, ← path_verts_getElem_zero' hP.1]
    simp only [liftPathWork, List.getElem_map]
  · rw [← path_verts_getElem_last' hP'_in.1, ← path_verts_getElem_last' hP.1]
    simp only [liftPathWork, List.length_map, List.getElem_map]
  · intro e he
    rcases List.mem_map.mp he with ⟨e0, he0P, rfl⟩
    rcases List.mem_iff_getElem.mp he0P with ⟨k, hk, rfl⟩
    have hek : P.edges[k]'hk < (B.toDeleteVerts hdisjZ).compassGraph.m := (hP.2.2.2.2 ⟨k, hk⟩).1
    simp only [hek, ↓reduceDIte]
    have ha := hann ⟨_, hek⟩ (List.getElem_mem hk)
    exact (D.hannEdgeMap_spec hR_cyl ⟨_, hek⟩ ha.1 ha.2).2.2.2.2

/-- Subpath `P[a..b]` of a simple path `P` (`a ≤ b < P.verts.length`). -/
@[expose] def pathSlice (P : Path) (a b : ℕ) : Path where
  verts := (P.verts.drop a).take (b - a + 1)
  edges := (P.edges.drop a).take (b - a)

lemma pathSlice_spec {G : Graph} {P : Path}
    (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m}) {a b : ℕ} (hab : a ≤ b) (hb : b < P.verts.length) :
    let Q := pathSlice P a b
    Q.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
    Q.verts.length = b - a + 1 ∧
    Q.edges.length = b - a ∧
    (∀ k (hk : k < Q.verts.length), Q.verts[k]'hk = P.verts[a + k]'(by simp [Q, pathSlice] at hk; wr_omega)) ∧
    (∀ k (hk : k < Q.edges.length), Q.edges[k]'hk = P.edges[a + k]'(by simp [Q, pathSlice] at hk; have := hP.2.2.1; wr_omega)) ∧
    Q.first = P.verts[a]'(by wr_omega) ∧
    Q.last = P.verts[b]'hb := by
  have hvl : (pathSlice P a b).verts.length = b - a + 1 := by
    simp only [pathSlice, List.length_take, List.length_drop]; wr_omega
  have hel : (pathSlice P a b).edges.length = b - a := by
    simp only [pathSlice, List.length_take, List.length_drop]; have := hP.2.2.1; wr_omega
  have hvg : ∀ k (hk : k < (pathSlice P a b).verts.length),
      (pathSlice P a b).verts[k]'hk = P.verts[a + k]'(by wr_omega) := fun k hk => by
    simp only [pathSlice, List.getElem_take, List.getElem_drop]
  have heg : ∀ k (hk : k < (pathSlice P a b).edges.length),
      (pathSlice P a b).edges[k]'hk = P.edges[a + k]'(by have := hP.2.2.1; wr_omega) := fun k hk => by
    simp only [pathSlice, List.getElem_take, List.getElem_drop]
  have hQin : (pathSlice P a b).IsPathIn G {v | v < G.n} {e | e < G.m} := by
    refine ⟨List.ne_nil_of_length_pos (by wr_omega),
      (hP.2.1.sublist (List.drop_sublist a P.verts)).sublist (List.take_sublist _ _),
      by wr_omega,
      fun v hv => hP.2.2.2.1 v (List.mem_of_mem_drop (List.mem_of_mem_take hv)),
      fun k => ?_⟩
    have hke : a + k.1 < P.edges.length := by have := hP.2.2.1; wr_omega
    obtain ⟨helt, hmem, hjoins⟩ := hP.2.2.2.2 ⟨a + k.1, hke⟩
    have heq : (pathSlice P a b).edges[k] = P.edges[a + k.1]'hke := by
      rw [Fin.getElem_fin]; exact heg k.1 k.2
    refine ⟨by rw [heq]; exact helt, by rw [heq]; exact hmem, ?_⟩
    have h1 : (pathSlice P a b).verts.getD k.1 0 = P.verts.getD (a + k.1) 0 := by
      rw [list_getD_eq_getElem _ _ (by wr_omega), list_getD_eq_getElem _ _ (by wr_omega)]
      exact hvg k.1 (by wr_omega)
    have h2 : (pathSlice P a b).verts.getD (k.1 + 1) 0 = P.verts.getD (a + k.1 + 1) 0 := by
      rw [list_getD_eq_getElem _ _ (by wr_omega), list_getD_eq_getElem _ _ (by wr_omega)]
      simpa [Nat.add_assoc] using hvg (k.1 + 1) (by wr_omega)
    have hedge : G.edge ⟨(pathSlice P a b).edges[k], by rw [heq]; exact helt⟩ =
        G.edge ⟨P.edges[a + k.1]'hke, helt⟩ := by congr 1; exact Fin.ext heq
    change Joins (G.edge _) _ _
    rw [hedge, h1, h2]; exact hjoins
  refine ⟨hQin, hvl, hel, hvg, heg, ?_, ?_⟩
  · rw [← path_verts_getElem_zero' hQin.1, hvg 0 (by wr_omega)]; simp
  · rw [← path_verts_getElem_last' hQin.1, hvg ((pathSlice P a b).verts.length - 1) (by wr_omega)]
    congr 1; wr_omega

/-- Given a simple path `Q` in `B_Z.compassGraph` from `u₀` (not on `C_target` and not on `C_other`)
to `u₁ ∈ C_target.verts` whose vertices before `u₁` avoid `C_target.verts` and whose entire vertex
set avoids `C_other.verts`, extend `Q` along `C_target` to a first node `v_t ∈ T.trackNodes Γ_t` so
that every vertex before `v_t` avoids `T.trackNodes Γ_t ∪ T.trackNodes Γ_other`. -/
lemma extend_path_to_boundary_track {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (T : TracedMap S R)
    {C_t : Cycle} (hGt : Rendition.IsGrounded S R C_t) (hAvt : Rendition.AvoidsCenter R C_t)
    {Q : Path} (hQ : Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hQ_ne : Q.edges ≠ [])
    (hQl : Q.last ∈ C_t.verts)
    (hQ_miss : ∀ k (hk : k + 1 < Q.verts.length), Q.verts[k]'(by wr_omega) ∉ C_t.verts) :
    let Γ_t := T.fullTrace hR hGt hAvt
    ∃ P : Path,
      P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      P.edges ≠ [] ∧
      P.first = Q.first ∧
      P.last ∈ T.trackNodes Γ_t ∧
      (∀ v ∈ P.verts, v ∈ Q.verts ∨ v ∈ C_t.verts) ∧
      (∀ k (hk : k + 1 < P.verts.length), P.verts[k]'(by wr_omega) ∉ T.trackNodes Γ_t) := by
  let Γ_t := T.fullTrace hR hGt hAvt
  have hCt := hGt.1
  have htrack_sub : T.trackNodes Γ_t ⊆ {v | v ∈ C_t.verts} := T.trackNodes_fullTrace_subset hR hGt hAvt
  by_cases hl_tr : Q.last ∈ T.trackNodes Γ_t
  · refine ⟨Q, hQ, hQ_ne, rfl, hl_tr, fun v hv => Or.inl hv, fun k hk htr => ?_⟩
    exact hQ_miss k hk (htrack_sub htr)
  · -- `Q.last ∈ C_t.verts \ T.trackNodes Γ_t`. Walk forward along `C_t` from `Q.last` to the first track node!
    rcases List.mem_iff_getElem.mp hQl with ⟨p₀, hp₀, hp₀_eq⟩
    have hΓt_ne := (T.fullTrace_isCycle hR hGt hAvt).1
    have htr_ex : ∃ v ∈ C_t.verts, v ∈ T.trackNodes Γ_t := by
      have hm : Γ_t[0]'hΓt_ne ∈ Γ_t := List.getElem_mem _
      have hlab_ex : ∃ v, T.map.lab (Γ_t[0]'hΓt_ne) = some v := by
        have hmem := (T.fullTrace_labs hR hGt hAvt).1 ▸ List.mem_map.mpr ⟨_, hm, rfl⟩
        rcases List.mem_map.mp hmem with ⟨v, _, hv⟩; exact ⟨v, hv.symm⟩
      obtain ⟨v, hv⟩ := hlab_ex
      exact ⟨v, htrack_sub ⟨_, hm, hv⟩, ⟨_, hm, hv⟩⟩
    obtain ⟨v_any, hv_anyC, hv_anyT⟩ := htr_ex
    rcases List.mem_iff_getElem.mp hv_anyC with ⟨p₁, hp₁, rfl⟩
    have hstep_ex : ∃ d < C_t.verts.length,
        C_t.verts[(p₀ + d) % C_t.verts.length]'(Nat.mod_lt _ (by wr_omega)) ∈ T.trackNodes Γ_t := by
      let d := (p₁ + C_t.verts.length - p₀) % C_t.verts.length
      refine ⟨d, Nat.mod_lt _ (by wr_omega), ?_⟩
      have hmod : (p₀ + d) % C_t.verts.length = p₁ := by
        dsimp only [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : p₀ + (p₁ + C_t.verts.length - p₀) = p₁ + C_t.verts.length := by wr_omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hp₁]
      simpa only [hmod] using hv_anyT
    let d₀ := Nat.find hstep_ex
    have hd₀_lt : d₀ < C_t.verts.length := (Nat.find_spec hstep_ex).1
    have hd₀_tr : C_t.verts[(p₀ + d₀) % C_t.verts.length]'(Nat.mod_lt _ (by wr_omega)) ∈ T.trackNodes Γ_t :=
      (Nat.find_spec hstep_ex).2
    have hd₀_pos : 0 < d₀ := by
      by_contra h0
      have hd0 : d₀ = 0 := by wr_omega
      simp only [hd0, Nat.add_zero, Nat.mod_eq_of_lt hp₀, hp₀_eq] at hd₀_tr
      exact hl_tr hd₀_tr
    have hd₀_min : ∀ s < d₀,
        C_t.verts[(p₀ + s) % C_t.verts.length]'(Nat.mod_lt _ (by wr_omega)) ∉ T.trackNodes Γ_t :=
      fun s hs => fun h => Nat.find_min hstep_ex hs ⟨by wr_omega, h⟩
    -- Build the cyclic arc `A` of `C_t` of length `d₀ + 1` starting at `p₀`!
    let A : Path :=
      { verts := (List.range (d₀ + 1)).map fun s => C_t.verts[(p₀ + s) % C_t.verts.length]'(Nat.mod_lt _ (by wr_omega))
        edges := (List.range d₀).map fun s => C_t.edges[(p₀ + s) % C_t.edges.length]'(Nat.mod_lt _ (by rw [hCt.2.1]; wr_omega)) }
    have hA_in : A.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := by
      refine ⟨by simp [A],
        List.nodup_range.map_on fun s₁ hs₁ s₂ hs₂ heq => by
          simp only [List.mem_range] at hs₁ hs₂
          have hmod := (List.Nodup.getElem_inj_iff hCt.2.2.1).mp heq
          have : (p₀ + s₁) % C_t.verts.length = (p₀ + s₂) % C_t.verts.length := hmod
          by_cases h1 : p₀ + s₁ < C_t.verts.length <;> by_cases h2 : p₀ + s₂ < C_t.verts.length
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this; wr_omega
          · rw [Nat.mod_eq_of_lt h1, show (p₀ + s₂) % C_t.verts.length = p₀ + s₂ - C_t.verts.length by
              rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)]] at this; wr_omega
          · rw [Nat.mod_eq_of_lt h2, show (p₀ + s₁) % C_t.verts.length = p₀ + s₁ - C_t.verts.length by
              rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)]] at this; wr_omega
          · rw [show (p₀ + s₁) % C_t.verts.length = p₀ + s₁ - C_t.verts.length by
              rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)],
              show (p₀ + s₂) % C_t.verts.length = p₀ + s₂ - C_t.verts.length by
              rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)]] at this; wr_omega,
        by simp [A],
        fun v hv => by
          simp only [A, List.mem_map, List.mem_range] at hv
          rcases hv with ⟨s, _, rfl⟩; exact hCt.2.2.2.2.1 _ (List.getElem_mem _),
        fun k => ?_⟩
      have hk : k.1 < d₀ := by simpa [A] using k.2
      have hk_e : (p₀ + k.1) % C_t.edges.length < C_t.edges.length := Nat.mod_lt _ (by rw [hCt.2.1]; wr_omega)
      obtain ⟨helt, hjoins⟩ := hCt.2.2.2.2.2 ⟨(p₀ + k.1) % C_t.edges.length, hk_e⟩
      have he_val : A.edges[k] = C_t.edges[(p₀ + k.1) % C_t.edges.length]'hk_e := by
        rw [Fin.getElem_fin]; simp [A]
      refine ⟨by rw [he_val]; exact helt, by rw [he_val]; exact helt, ?_⟩
      have hlen_eq : C_t.edges.length = C_t.verts.length := hCt.2.1
      have h1 : A.verts.getD k.1 0 = C_t.verts.getD ((p₀ + k.1) % C_t.edges.length) 0 := by
        rw [list_getD_eq_getElem _ _ (by simp [A]; wr_omega),
            list_getD_eq_getElem _ _ (by rw [← hlen_eq]; exact hk_e)]
        simp only [A, List.getElem_map, List.getElem_range]
        congr 1; exact congrArg ((p₀ + k.1) % ·) hlen_eq.symm
      have h2 : A.verts.getD (k.1 + 1) 0 =
          C_t.verts.getD ((((p₀ + k.1) % C_t.edges.length) + 1) % C_t.verts.length) 0 := by
        rw [list_getD_eq_getElem _ _ (by simp [A]; wr_omega),
            list_getD_eq_getElem _ _ (Nat.mod_lt _ (by wr_omega))]
        simp only [A, List.getElem_map, List.getElem_range]
        congr 1
        have hmod_e : (p₀ + k.1) % C_t.edges.length = (p₀ + k.1) % C_t.verts.length :=
          congrArg ((p₀ + k.1) % ·) hlen_eq
        rw [hmod_e, ← Nat.add_assoc, Nat.add_mod (p₀ + k.1) 1, Nat.add_mod ((p₀ + k.1) % C_t.verts.length) 1,
          Nat.mod_mod]
      have hedge : S.graph.edge ⟨A.edges[k], by rw [he_val]; exact helt⟩ =
          S.graph.edge ⟨C_t.edges[(p₀ + k.1) % C_t.edges.length]'hk_e, helt⟩ := by
        congr 1; exact Fin.ext he_val
      change Joins (S.graph.edge _) _ _
      rw [hedge, h1, h2]
      exact hjoins
    have hAf : A.first = Q.last := by
      rw [← path_verts_getElem_zero' hA_in.1]
      simp only [A, List.getElem_map, List.getElem_range, Nat.add_zero, Nat.mod_eq_of_lt hp₀]
      exact hp₀_eq
    have hAl : A.last = C_t.verts[(p₀ + d₀) % C_t.verts.length]'(Nat.mod_lt _ (by wr_omega)) := by
      rw [← path_verts_getElem_last' hA_in.1]
      simp [A]
    let P : Path := ⟨Q.verts.dropLast ++ A.verts, Q.edges ++ A.edges⟩
    have hQA_disj : ∀ v ∈ Q.verts.dropLast, v ∉ A.verts := by
      intro v hvQ hvA
      rcases List.mem_iff_getElem.mp hvQ with ⟨k, hk, rfl⟩
      rw [List.length_dropLast] at hk
      have hvC : Q.verts[k]'(by wr_omega) ∈ C_t.verts := by
        simp only [A, List.mem_map, List.mem_range] at hvA
        rcases hvA with ⟨s, _, hs⟩
        rw [← List.getElem_dropLast (h := by rw [List.length_dropLast]; wr_omega)]
        rw [← hs]; exact List.getElem_mem _
      exact hQ_miss k (by wr_omega) hvC
    have hQdl_len : Q.verts.dropLast.length = Q.edges.length := by
      rw [List.length_dropLast]; have := hQ.2.2.1; wr_omega
    have hP_in : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := by
      refine ⟨by simp [P, hA_in.1],
        List.nodup_append.mpr ⟨hQ.2.1.sublist (List.dropLast_sublist _), hA_in.2.1,
          fun a ha b hb heq => hQA_disj a ha (heq ▸ hb)⟩,
        by simp only [P, List.length_append, hQdl_len]; have := hA_in.2.2.1; wr_omega,
        fun v hv => by
          rcases List.mem_append.mp hv with h1 | h2
          · exact hQ.2.2.2.1 v (List.mem_of_mem_dropLast h1)
          · exact hA_in.2.2.2.1 v h2,
        fun k => ?_⟩
      by_cases hk : k.1 < Q.edges.length
      · obtain ⟨helt, hmem, hjoins⟩ := hQ.2.2.2.2 ⟨k.1, hk⟩
        have he_val : P.edges[k] = Q.edges[k.1]'hk := by
          rw [Fin.getElem_fin]; simp only [P, List.getElem_append_left hk]
        refine ⟨by rw [he_val]; exact helt, by rw [he_val]; exact hmem, ?_⟩
        have hP_vlen : P.verts.length = Q.edges.length + A.verts.length := by
          simp only [P, List.length_append, hQdl_len]
        have hv1 : P.verts.getD k.1 0 = Q.verts.getD k.1 0 := by
          rw [list_getD_eq_getElem _ _ (by have := List.length_pos_of_ne_nil hA_in.1; wr_omega),
              list_getD_eq_getElem _ _ (by have := hQ.2.2.1; wr_omega)]
          simp only [P, List.getElem_append_left (by wr_omega : k.1 < Q.verts.dropLast.length), List.getElem_dropLast]
        have hv2 : P.verts.getD (k.1 + 1) 0 = Q.verts.getD (k.1 + 1) 0 := by
          rw [list_getD_eq_getElem _ _ (by have := List.length_pos_of_ne_nil hA_in.1; wr_omega),
              list_getD_eq_getElem _ _ (by have := hQ.2.2.1; wr_omega)]
          by_cases hk1 : k.1 + 1 < Q.edges.length
          · simp only [P, List.getElem_append_left (by wr_omega : k.1 + 1 < Q.verts.dropLast.length), List.getElem_dropLast]
          · simp only [P, List.getElem_append_right (by wr_omega : Q.verts.dropLast.length ≤ k.1 + 1)]
            have h0 : k.1 + 1 - Q.verts.dropLast.length = 0 := by wr_omega
            simp only [h0, path_verts_getElem_zero' hA_in.1, hAf]
            rw [← path_verts_getElem_last' hQ.1]; congr 1; have := hQ.2.2.1; wr_omega
        have hedge : S.graph.edge ⟨P.edges[k], by rw [he_val]; exact helt⟩ = S.graph.edge ⟨Q.edges[k.1]'hk, helt⟩ := by
          congr 1; exact Fin.ext he_val
        change Joins (S.graph.edge _) _ _
        rw [hedge, hv1, hv2]; exact hjoins
      · have hkA : k.1 - Q.edges.length < A.edges.length := by
          have := k.2; simp only [P, List.length_append] at this; wr_omega
        obtain ⟨helt, hmem, hjoins⟩ := hA_in.2.2.2.2 ⟨k.1 - Q.edges.length, hkA⟩
        have he_val : P.edges[k] = A.edges[k.1 - Q.edges.length]'hkA := by
          rw [Fin.getElem_fin]; simp only [P, List.getElem_append_right (by wr_omega : Q.edges.length ≤ k.1)]
        refine ⟨by rw [he_val]; exact helt, by rw [he_val]; exact hmem, ?_⟩
        have hP_vlen : P.verts.length = Q.edges.length + A.verts.length := by
          simp only [P, List.length_append, hQdl_len]
        have hv1 : P.verts.getD k.1 0 = A.verts.getD (k.1 - Q.edges.length) 0 := by
          rw [list_getD_eq_getElem _ _ (by have := hA_in.2.2.1; wr_omega),
              list_getD_eq_getElem _ _ (by have := hA_in.2.2.1; wr_omega)]
          simp only [P, List.getElem_append_right (by wr_omega : Q.verts.dropLast.length ≤ k.1), hQdl_len]
        have hv2 : P.verts.getD (k.1 + 1) 0 = A.verts.getD (k.1 - Q.edges.length + 1) 0 := by
          rw [list_getD_eq_getElem _ _ (by have := hA_in.2.2.1; wr_omega),
              list_getD_eq_getElem _ _ (by have := hA_in.2.2.1; wr_omega)]
          simp only [P, List.getElem_append_right (by wr_omega : Q.verts.dropLast.length ≤ k.1 + 1), hQdl_len]
          congr 1; wr_omega
        have hedge : S.graph.edge ⟨P.edges[k], by rw [he_val]; exact helt⟩ =
            S.graph.edge ⟨A.edges[k.1 - Q.edges.length]'hkA, helt⟩ := by
          congr 1; exact Fin.ext he_val
        change Joins (S.graph.edge _) _ _
        rw [hedge, hv1, hv2]; exact hjoins
    refine ⟨P, hP_in, by simp [P, hQ_ne], ?_, ?_, ?_, ?_⟩
    · rw [← path_verts_getElem_zero' hP_in.1, ← path_verts_getElem_zero' hQ.1]
      have h0 : 0 < Q.verts.dropLast.length := by rw [hQdl_len]; exact List.length_pos_of_ne_nil hQ_ne
      simp only [P, List.getElem_append_left h0, List.getElem_dropLast]
    · rw [← path_verts_getElem_last' hP_in.1]
      have hlP : P.verts.length - 1 = Q.verts.dropLast.length + (A.verts.length - 1) := by
        simp only [P, List.length_append]; have := List.length_pos_of_ne_nil hA_in.1; wr_omega
      simp only [P, hlP, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      rw [path_verts_getElem_last' hA_in.1, hAl]; exact hd₀_tr
    · intro v hv
      rcases List.mem_append.mp hv with h1 | h2
      · exact Or.inl (List.mem_of_mem_dropLast h1)
      · right; simp only [A, List.mem_map, List.mem_range] at h2
        rcases h2 with ⟨s, _, rfl⟩; exact List.getElem_mem _
    · intro k hk
      by_cases hkq : k < Q.verts.dropLast.length
      · simp only [P, List.getElem_append_left hkq, List.getElem_dropLast]
        exact fun htr => hQ_miss k (by rw [List.length_dropLast] at hkq; wr_omega) (htrack_sub htr)
      · simp only [P, List.getElem_append_right (by wr_omega : Q.verts.dropLast.length ≤ k)]
        have hkA : k - Q.verts.dropLast.length < d₀ := by
          simp only [P, List.length_append] at hk
          have hAlen : A.verts.length = d₀ + 1 := by simp [A]
          wr_omega
        simp only [A, List.getElem_map, List.getElem_range]
        exact hd₀_min (k - Q.verts.dropLast.length) hkA

end

end MinorDecomp

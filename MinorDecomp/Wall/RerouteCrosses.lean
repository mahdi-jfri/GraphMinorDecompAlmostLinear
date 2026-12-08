module

public import MinorDecomp.Nest.KTW45
public import MinorDecomp.Society.Disk
import MinorDecomp.Nest.KTW44
import MinorDecomp.Nest.Lemma103
import MinorDecomp.Bridge.Menger
import MinorDecomp.Crooked.CyclicOrder
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Perm
import MinorDecomp.Wram.FastArithHook

/-!
# Rerouting crosses onto prescribed radial paths (`[GSW, Lemma 3.5]`)

This file formalizes Lemma 3.5 (`lemma:reroute_crosses`) of Gorsky, Seweryn, and Wiederrecht,
*Polynomial bounds for the Graph Minor Structure Theorem* (`arXiv:2504.02532v1`, `[GSW]`),
built on `MinorDecomp/Nest/KTW45.lean` (`[KTW, Lemma 4.5]` at `r = 2`),
`MinorDecomp/Nest/KTW44.lean` (`[KTW, Lemma 4.4]`), `MinorDecomp/Nest/Lemma103.lean`,
`MinorDecomp/Society/Disk.lean` (`lemma_8_3_iff`), and `MinorDecomp/Bridge/Menger.lean`:

* `reroute_crosses`: in a valid society `S` with a cylindrical rendition `R`, a nest
  `C : Fin s → Cycle` (`16 ≤ s`), `10` pairwise vertex-disjoint orthogonal radial paths `P`, and `4`
  pairwise vertex-disjoint orthogonal radial paths `Q` whose society endpoints appear in cyclic
  order along `S.sites`, if `S` admits no vortex-free disk rendition (`¬ S.HasOrdinaryRendition`),
  then `S` contains two vertex-disjoint proper paths linking `(Q 0).first` to `(Q 2).first` and
  `(Q 1).first` to `(Q 3).first`.
-/

namespace MinorDecomp

namespace Wall

/-! ## Basic `Path`, `Walk`, and `Cycle` arc operations -/

private lemma mem_support_append {G : SimpleGraph ℕ} {u v w x : ℕ}
    {p : G.Walk u v} {q : G.Walk v w} (h : x ∈ (p.append q).support) :
    x ∈ p.support ∨ x ∈ q.support := by
  induction p with
  | nil => exact Or.inr h
  | @cons a b c hab rest ih =>
    simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.support_cons, List.mem_cons] at h ⊢
    rcases h with rfl | hr
    · exact Or.inl (Or.inl rfl)
    · rcases ih hr with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2

private lemma walk_getElem_support_zero {G : SimpleGraph ℕ} {u v : ℕ} (w : G.Walk u v) :
    w.support[0]'(List.length_pos_of_ne_nil w.support_ne_nil) = u := by
  cases w <;> rfl

private lemma walk_adj_getElem_succ {G : SimpleGraph ℕ} {u v : ℕ} (w : G.Walk u v)
    (i : ℕ) (hi : i + 1 < w.support.length) :
    G.Adj (w.support[i]'(by omega)) (w.support[i + 1]'hi) := by
  induction w generalizing i with
  | nil => simp at hi
  | @cons a b c hab rest ih =>
    cases i with
    | zero =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [walk_getElem_support_zero rest]
      exact hab
    | succ i' =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
      exact ih i' (by simpa using hi)

private lemma path_verts_zero {P : Path} (hne : P.verts ≠ []) :
    P.verts[0]'(List.length_pos_of_ne_nil hne) = P.first := by
  have h0 : ∀ (l : List ℕ) (hl : l ≠ []), l[0]'(List.length_pos_of_ne_nil hl) = l.headD 0 := by
    intro l hl; cases l with | nil => exact (hl rfl).elim | cons a as => rfl
  exact h0 P.verts hne

private lemma path_verts_last {P : Path} (hne : P.verts ≠ []) :
    P.verts[P.verts.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) = P.last := by
  have hgl : ∀ (l : List ℕ) (hl : l ≠ []), l.getLastD 0 = l.getLast hl := by
    intro l
    induction l with
    | nil => intro h; exact (h rfl).elim
    | cons a t ih =>
      intro _
      cases t with
      | nil => rfl
      | cons b t' => exact ih (List.cons_ne_nil b t')
  unfold Path.last
  rw [hgl P.verts hne, List.getLast_eq_getElem]

private lemma path_first_mem {P : Path} (hne : P.verts ≠ []) : P.first ∈ P.verts := by
  rw [← path_verts_zero hne]; exact List.getElem_mem _

private lemma path_last_mem {P : Path} (hne : P.verts ≠ []) : P.last ∈ P.verts := by
  rw [← path_verts_last hne]; exact List.getElem_mem _

private lemma mem_path_inner_iff {P : Path} (hne : P.verts ≠ []) (hnd : P.verts.Nodup) (v : ℕ) :
    v ∈ P.inner ↔ v ∈ P.verts ∧ v ≠ P.first ∧ v ≠ P.last := by
  have hpos : 0 < P.verts.length := List.length_pos_of_ne_nil hne
  constructor
  · intro hv
    unfold Path.inner at hv
    rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
    rw [List.length_dropLast, List.length_tail] at hk
    rw [List.getElem_dropLast, List.getElem_tail]
    have hlt : k + 1 < P.verts.length := by omega
    refine ⟨List.getElem_mem hlt, ?_, ?_⟩
    · intro h
      rw [← path_verts_zero hne] at h
      have := (hnd.getElem_inj_iff).mp h; omega
    · intro h
      rw [← path_verts_last hne] at h
      have := (hnd.getElem_inj_iff).mp h; omega
  · rintro ⟨hv, hnf, hnl⟩
    rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => hnf (by
      rw [← path_verts_zero hne]; congr 1)
    have hkl : k + 1 < P.verts.length := by
      by_contra hge
      have hkeq : k = P.verts.length - 1 := by omega
      apply hnl; rw [← path_verts_last hne]; congr 1
    unfold Path.inner
    rw [List.mem_iff_getElem]
    refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
    rw [List.getElem_dropLast, List.getElem_tail]
    congr 1; omega

/-- Reverse a `Path`. -/
private def pathRev (P : Path) : Path where
  verts := P.verts.reverse
  edges := P.edges.reverse

private lemma pathRev_first {P : Path} (hne : P.verts ≠ []) : (pathRev P).first = P.last := by
  have hne' : (pathRev P).verts ≠ [] := List.reverse_ne_nil_iff.mpr hne
  rw [← path_verts_zero hne', ← path_verts_last hne]
  simp [pathRev]

private lemma pathRev_last {P : Path} (hne : P.verts ≠ []) : (pathRev P).last = P.first := by
  have hne' : (pathRev P).verts ≠ [] := List.reverse_ne_nil_iff.mpr hne
  rw [← path_verts_last hne', ← path_verts_zero hne]
  simp [pathRev]

private lemma pathRev_mem_verts {P : Path} (v : ℕ) : v ∈ (pathRev P).verts ↔ v ∈ P.verts :=
  List.mem_reverse

private lemma pathRev_mem_edges {P : Path} (e : ℕ) : e ∈ (pathRev P).edges ↔ e ∈ P.edges :=
  List.mem_reverse

private lemma pathRev_isPathIn {G : Graph} {V E : Set ℕ} {P : Path} (hP : P.IsPathIn G V E) :
    (pathRev P).IsPathIn G V E := by
  rcases hP with ⟨hne, hnd, hlen, hv, he⟩
  refine ⟨List.reverse_ne_nil_iff.mpr hne, List.nodup_reverse.mpr hnd,
    by simpa [pathRev] using hlen, fun v h => hv v (List.mem_reverse.mp h), ?_⟩
  intro ⟨i, hi⟩
  have hi' : i < P.edges.length := by simpa [pathRev] using hi
  let j := P.edges.length - 1 - i
  have hj : j < P.edges.length := by omega
  obtain ⟨hm, hE, hjoin⟩ := he ⟨j, hj⟩
  have hedge : (pathRev P).edges[i]'hi = P.edges[j]'hj := by
    simp [pathRev, List.getElem_reverse, j]
  refine ⟨hedge ▸ hm, hedge ▸ hE, ?_⟩
  have hge : G.edge ⟨(pathRev P).edges[i]'hi, hedge ▸ hm⟩ = G.edge ⟨P.edges[j]'hj, hm⟩ := by
    congr 1; exact Fin.ext hedge
  change Joins (G.edge ⟨(pathRev P).edges[i]'hi, hedge ▸ hm⟩)
    ((pathRev P).verts.getD i 0) ((pathRev P).verts.getD (i + 1) 0)
  rw [hge]
  rw [List.getD_eq_getElem _ _ (by simp [pathRev]; omega : i < (pathRev P).verts.length),
      List.getD_eq_getElem _ _ (by simp [pathRev]; omega : i + 1 < (pathRev P).verts.length)]
  rw [List.getD_eq_getElem _ _ (by omega : j < P.verts.length),
      List.getD_eq_getElem _ _ (by omega : j + 1 < P.verts.length)] at hjoin
  simp only [pathRev, List.getElem_reverse]
  have h1 : P.verts.length - 1 - i = j + 1 := by omega
  have h2 : P.verts.length - 1 - (i + 1) = j := by omega
  simp only [h1, h2]
  exact hjoin.symm

/-- Contiguous subpath of `P` from index `lo` to index `hi` (`lo ≤ hi < P.verts.length`). -/
private def pathSub (P : Path) (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < P.verts.length)
    (hlen : P.edges.length + 1 = P.verts.length) : Path where
  verts := List.ofFn fun k : Fin (hi - lo + 1) => P.verts[lo + k.1]'(by omega)
  edges := List.ofFn fun k : Fin (hi - lo) => P.edges[lo + k.1]'(by omega)

private lemma pathSub_verts_mem {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length)
    (hlen : P.edges.length + 1 = P.verts.length) (v : ℕ) :
    v ∈ (pathSub P lo hi hlo hhi hlen).verts ↔
      ∃ k : ℕ, lo ≤ k ∧ k ≤ hi ∧ ∃ hk : k < P.verts.length, P.verts[k]'hk = v := by
  simp only [pathSub, List.mem_ofFn]
  constructor
  · rintro ⟨⟨d, hd⟩, rfl⟩; exact ⟨lo + d, by omega, by omega, by omega, rfl⟩
  · rintro ⟨k, hk1, hk2, _, rfl⟩; exact ⟨⟨k - lo, by omega⟩, by dsimp; congr 1; omega⟩

private lemma pathSub_edges_mem {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length)
    (hlen : P.edges.length + 1 = P.verts.length) (e : ℕ) :
    e ∈ (pathSub P lo hi hlo hhi hlen).edges ↔
      ∃ k : ℕ, lo ≤ k ∧ k < hi ∧ ∃ hk : k < P.edges.length, P.edges[k]'hk = e := by
  simp only [pathSub, List.mem_ofFn]
  constructor
  · rintro ⟨⟨d, hd⟩, rfl⟩; exact ⟨lo + d, by omega, by omega, by omega, rfl⟩
  · rintro ⟨k, hk1, hk2, _, rfl⟩; exact ⟨⟨k - lo, by omega⟩, by dsimp; congr 1; omega⟩

private lemma pathSub_first {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length)
    (hlen : P.edges.length + 1 = P.verts.length) :
    (pathSub P lo hi hlo hhi hlen).first = P.verts[lo]'(by omega) := by
  have hne : (pathSub P lo hi hlo hhi hlen).verts ≠ [] :=
    List.ne_nil_of_length_pos (by simp [pathSub])
  rw [← path_verts_zero hne]
  simp [pathSub]

private lemma pathSub_last {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length)
    (hlen : P.edges.length + 1 = P.verts.length) :
    (pathSub P lo hi hlo hhi hlen).last = P.verts[hi]'hhi := by
  have hne : (pathSub P lo hi hlo hhi hlen).verts ≠ [] :=
    List.ne_nil_of_length_pos (by simp [pathSub])
  rw [← path_verts_last hne]
  simp only [pathSub, List.length_ofFn, List.getElem_ofFn]
  congr 1; omega

private lemma pathSub_isPathIn {G : Graph} {V E : Set ℕ} {P : Path} (hP : P.IsPathIn G V E)
    {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length) :
    (pathSub P lo hi hlo hhi hP.2.2.1).IsPathIn G V E := by
  have hlen := hP.2.2.1
  refine ⟨List.ne_nil_of_length_pos (by simp [pathSub]), ?_, by simp [pathSub], ?_, ?_⟩
  · rw [pathSub, List.nodup_ofFn]
    intro a b hab
    have := (hP.2.1.getElem_inj_iff).mp hab
    exact Fin.ext (by omega)
  · intro v hv
    rcases (pathSub_verts_mem hlo hhi hlen v).mp hv with ⟨k, _, _, hk, rfl⟩
    exact hP.2.2.2.1 _ (List.getElem_mem hk)
  · intro ⟨i, hi_e⟩
    have hi_d : i < hi - lo := by simpa [pathSub] using hi_e
    have hlo_e : lo + i < P.edges.length := by omega
    obtain ⟨hm, hE, hjoin⟩ := hP.2.2.2.2 ⟨lo + i, hlo_e⟩
    have hedge : (pathSub P lo hi hlo hhi hlen).edges[i]'hi_e = P.edges[lo + i]'hlo_e := by
      simp [pathSub]
    refine ⟨hedge ▸ hm, hedge ▸ hE, ?_⟩
    have hge : G.edge ⟨(pathSub P lo hi hlo hhi hlen).edges[i]'hi_e, hedge ▸ hm⟩ =
        G.edge ⟨P.edges[lo + i]'hlo_e, hm⟩ := by congr 1; exact Fin.ext hedge
    change Joins (G.edge ⟨(pathSub P lo hi hlo hhi hlen).edges[i]'hi_e, hedge ▸ hm⟩)
      ((pathSub P lo hi hlo hhi hlen).verts.getD i 0) ((pathSub P lo hi hlo hhi hlen).verts.getD (i + 1) 0)
    rw [hge]
    rw [List.getD_eq_getElem _ _ (by simp [pathSub]; omega : i < (pathSub P lo hi hlo hhi hlen).verts.length),
        List.getD_eq_getElem _ _ (by simp [pathSub]; omega : i + 1 < (pathSub P lo hi hlo hhi hlen).verts.length)]
    rw [List.getD_eq_getElem _ _ (by omega : lo + i < P.verts.length),
        List.getD_eq_getElem _ _ (by omega : lo + i + 1 < P.verts.length)] at hjoin
    simp only [pathSub, List.getElem_ofFn]
    convert hjoin using 2

/-- Splice two paths `P₁` and `P₂` meeting only at `P₁.last = P₂.first`. -/
private def pathSplice (P₁ P₂ : Path) : Path where
  verts := P₁.verts ++ P₂.verts.tail
  edges := P₁.edges ++ P₂.edges

private lemma pathSplice_verts_mem {P₁ P₂ : Path} (h1 : P₁.verts ≠ []) (h2 : P₂.verts ≠ [])
    (hjoin : P₁.last = P₂.first) (v : ℕ) :
    v ∈ (pathSplice P₁ P₂).verts ↔ v ∈ P₁.verts ∨ v ∈ P₂.verts := by
  cases hp2 : P₂.verts with
  | nil => exact (h2 hp2).elim
  | cons a as =>
    have ha : a = P₁.last := by
      have : P₂.first = a := by simp [Path.first, hp2]
      exact this.symm.trans hjoin.symm
    simp only [pathSplice, hp2, List.tail_cons, List.mem_append, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | rfl | h)
      · exact Or.inl h
      · exact Or.inl (ha ▸ path_last_mem h1)
      · exact Or.inr h

private lemma pathSplice_edges_mem (P₁ P₂ : Path) (e : ℕ) :
    e ∈ (pathSplice P₁ P₂).edges ↔ e ∈ P₁.edges ∨ e ∈ P₂.edges :=
  List.mem_append

private lemma pathSplice_first {P₁ P₂ : Path} (h1 : P₁.verts ≠ []) :
    (pathSplice P₁ P₂).first = P₁.first := by
  cases hp1 : P₁.verts with
  | nil => exact (h1 hp1).elim
  | cons a as => simp [pathSplice, Path.first, hp1]

private lemma pathSplice_last {P₁ P₂ : Path} (h1 : P₁.verts ≠ []) (h2 : P₂.verts ≠ [])
    (hjoin : P₁.last = P₂.first) :
    (pathSplice P₁ P₂).last = P₂.last := by
  cases hp2 : P₂.verts with
  | nil => exact (h2 hp2).elim
  | cons a as =>
    cases as with
    | nil =>
      simp only [pathSplice, hp2, List.tail_cons, List.append_nil]
      have hpf : P₂.first = a := by simp [Path.first, hp2]
      have hpl : P₂.last = a := by simp [Path.last, hp2]
      exact hjoin.trans (hpf.trans hpl.symm)
    | cons b bs =>
      have hne_s : (pathSplice P₁ P₂).verts ≠ [] := by
        intro h; exact h1 (List.append_eq_nil_iff.mp h).1
      have hpos1 : 0 < P₁.verts.length := List.length_pos_of_ne_nil h1
      rw [← path_verts_last hne_s, ← path_verts_last h2]
      simp only [pathSplice, hp2, List.tail_cons, List.length_append, List.length_cons]
      rw [List.getElem_append_right (by omega)]
      have hidx : P₁.verts.length + (bs.length + 1) - 1 - P₁.verts.length = bs.length := by omega
      have hidx2 : bs.length + 1 + 1 - 1 = bs.length + 1 := by omega
      simp only [hidx, hidx2, List.getElem_cons_succ]

private lemma pathSplice_isPathIn {G : Graph} {V E : Set ℕ} {P₁ P₂ : Path}
    (h₁ : P₁.IsPathIn G V E) (h₂ : P₂.IsPathIn G V E)
    (hjoin : P₁.last = P₂.first)
    (hinter : ∀ v, v ∈ P₁.verts → v ∈ P₂.verts → v = P₁.last) :
    (pathSplice P₁ P₂).IsPathIn G V E := by
  cases hp2 : P₂.verts with
  | nil => exact (h₂.1 hp2).elim
  | cons a as =>
    have ha_eq : a = P₁.last := by
      have : P₂.first = a := by simp [Path.first, hp2]
      exact this.symm.trans hjoin.symm
    have hnd2 := List.nodup_cons.mp (hp2 ▸ h₂.2.1)
    have hne_s : (pathSplice P₁ P₂).verts ≠ [] := by
      intro h; exact h₁.1 (List.append_eq_nil_iff.mp h).1
    have hnd_s : (pathSplice P₁ P₂).verts.Nodup := by
      simp only [pathSplice, hp2, List.tail_cons, List.nodup_append]
      refine ⟨h₁.2.1, hnd2.2, fun u hu v hv heq => ?_⟩
      subst heq
      have hu2 : u ∈ P₂.verts := by rw [hp2]; exact List.mem_cons_of_mem a hv
      have hua : u = a := (hinter u hu hu2).trans ha_eq.symm
      exact hnd2.1 (hua ▸ hv)
    have hlen_s : (pathSplice P₁ P₂).edges.length + 1 = (pathSplice P₁ P₂).verts.length := by
      have h1l := h₁.2.2.1
      have h2l := h₂.2.2.1
      simp only [hp2, List.length_cons] at h2l
      simp only [pathSplice, hp2, List.tail_cons, List.length_append]; omega
    refine ⟨hne_s, hnd_s, hlen_s, ?_, ?_⟩
    · intro v hv
      rcases (pathSplice_verts_mem h₁.1 h₂.1 hjoin v).mp hv with h | h
      · exact h₁.2.2.2.1 v h
      · exact h₂.2.2.2.1 v h
    · intro ⟨i, hi⟩
      have hi_len : i < P₁.edges.length + P₂.edges.length := by
        simpa [pathSplice, List.length_append] using hi
      by_cases hlt : i < P₁.edges.length
      · obtain ⟨hm, hE, hj⟩ := h₁.2.2.2.2 ⟨i, hlt⟩
        have hedge : (pathSplice P₁ P₂).edges[i]'hi = P₁.edges[i]'hlt := by
          simp [pathSplice, List.getElem_append_left hlt]
        refine ⟨hedge ▸ hm, hedge ▸ hE, ?_⟩
        have hge : G.edge ⟨(pathSplice P₁ P₂).edges[i]'hi, hedge ▸ hm⟩ =
            G.edge ⟨P₁.edges[i]'hlt, hm⟩ := by congr 1; exact Fin.ext hedge
        change Joins (G.edge ⟨(pathSplice P₁ P₂).edges[i]'hi, hedge ▸ hm⟩)
          ((pathSplice P₁ P₂).verts.getD i 0) ((pathSplice P₁ P₂).verts.getD (i + 1) 0)
        rw [hge]
        have h1l := h₁.2.2.1
        rw [List.getD_eq_getElem _ _ (by omega : i < (pathSplice P₁ P₂).verts.length),
            List.getD_eq_getElem _ _ (by omega : i + 1 < (pathSplice P₁ P₂).verts.length)]
        rw [List.getD_eq_getElem _ _ (by omega : i < P₁.verts.length),
            List.getD_eq_getElem _ _ (by omega : i + 1 < P₁.verts.length)] at hj
        simp only [pathSplice, List.getElem_append_left (by omega : i < P₁.verts.length),
          List.getElem_append_left (by omega : i + 1 < P₁.verts.length)]
        exact hj
      · let j := i - P₁.edges.length
        have hj_lt : j < P₂.edges.length := by omega
        obtain ⟨hm, hE, hj⟩ := h₂.2.2.2.2 ⟨j, hj_lt⟩
        have hedge : (pathSplice P₁ P₂).edges[i]'hi = P₂.edges[j]'hj_lt := by
          simp [pathSplice, List.getElem_append_right (by omega : P₁.edges.length ≤ i), j]
        refine ⟨hedge ▸ hm, hedge ▸ hE, ?_⟩
        have hge : G.edge ⟨(pathSplice P₁ P₂).edges[i]'hi, hedge ▸ hm⟩ =
            G.edge ⟨P₂.edges[j]'hj_lt, hm⟩ := by congr 1; exact Fin.ext hedge
        change Joins (G.edge ⟨(pathSplice P₁ P₂).edges[i]'hi, hedge ▸ hm⟩)
          ((pathSplice P₁ P₂).verts.getD i 0) ((pathSplice P₁ P₂).verts.getD (i + 1) 0)
        rw [hge]
        have h1l := h₁.2.2.1
        have h2l := h₂.2.2.1
        rw [List.getD_eq_getElem _ _ (by omega : i < (pathSplice P₁ P₂).verts.length),
            List.getD_eq_getElem _ _ (by omega : i + 1 < (pathSplice P₁ P₂).verts.length)]
        rw [List.getD_eq_getElem _ _ (by omega : j < P₂.verts.length),
            List.getD_eq_getElem _ _ (by omega : j + 1 < P₂.verts.length)] at hj
        have hv1 : (pathSplice P₁ P₂).verts[i]'(by omega) = P₂.verts[j]'(by omega) := by
          by_cases hj0 : j = 0
          · have hi_eq : i = P₁.verts.length - 1 := by omega
            have hget : (pathSplice P₁ P₂).verts[i]'(by omega) = P₁.verts[P₁.verts.length - 1]'(by omega) := by
              simp only [pathSplice, List.getElem_append_left (by omega : i < P₁.verts.length)]
              congr 1
            rw [hget, path_verts_last h₁.1]
            simp only [hj0, hp2, List.getElem_cons_zero, ha_eq]
          · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
            have hlen2 : P₂.verts.length = as.length + 1 := by simp [hp2]
            simp only [pathSplice, hp2, List.tail_cons,
              List.getElem_append_right (by omega : P₁.verts.length ≤ i)]
            have hget_rhs : (a :: as)[j]'(by simp; omega) = as[j']'(by omega) := by
              simp only [hj', List.getElem_cons_succ]
            rw [hget_rhs]
            congr 1; omega
        have hv2 : (pathSplice P₁ P₂).verts[i + 1]'(by omega) = P₂.verts[j + 1]'(by omega) := by
          simp only [pathSplice, hp2, List.tail_cons,
            List.getElem_append_right (by omega : P₁.verts.length ≤ i + 1), List.getElem_cons_succ]
          congr 1; omega
        rw [hv1, hv2]
        exact hj

/-- Convert a simple walk in `G.adj` supported inside `V` into a `Path` in `G`. -/
private lemma walk_to_path {G : Graph} {V : Set ℕ} {u v : ℕ}
    (p : G.adj.Walk u v) (hp : p.IsPath) (hV : ∀ w ∈ p.support, w ∈ V) :
    ∃ P : Path, P.IsPathIn G V {e | e < G.m} ∧ P.verts = p.support ∧ P.first = u ∧ P.last = v := by
  classical
  have hstep : ∀ i : Fin (p.support.length - 1),
      ∃ j : Fin G.m, Joins (G.edge j) (p.support[i.1]'(by omega)) (p.support[i.1 + 1]'(by omega)) := by
    intro ⟨i, hi⟩
    have hadj : G.adj.Adj (p.support[i]'(by omega)) (p.support[i + 1]'(by omega)) :=
      walk_adj_getElem_succ p i (by omega)
    rcases hadj with ⟨_, e, he, hjoin⟩
    rcases List.mem_iff_getElem.mp he with ⟨j, hj, hgj⟩
    exact ⟨⟨j, hj⟩, by change Joins (G.edges[j]'hj) _ _; rwa [hgj]⟩
  let P : Path := ⟨p.support, List.ofFn fun i : Fin (p.support.length - 1) => (hstep i).choose.1⟩
  have hne : p.support ≠ [] := SimpleGraph.Walk.support_ne_nil p
  have hpos : 0 < p.support.length := List.length_pos_of_ne_nil hne
  refine ⟨P, ⟨hne, hp.support_nodup, by simp [P], hV, ?_⟩, rfl, ?_, ?_⟩
  · intro ⟨i, hi⟩
    have hi' : i < p.support.length - 1 := by simpa [P] using hi
    have hget : P.edges[i]'hi = (hstep ⟨i, hi'⟩).choose.1 := by simp [P]
    have hlt := (hstep ⟨i, hi'⟩).choose.2
    refine ⟨hget ▸ hlt, hget ▸ hlt, ?_⟩
    have hed : G.edge ⟨P.edges[i]'hi, hget ▸ hlt⟩ = G.edge (hstep ⟨i, hi'⟩).choose := by
      congr 1; exact Fin.ext hget
    change Joins (G.edge ⟨P.edges[i]'hi, hget ▸ hlt⟩) (P.verts.getD i 0) (P.verts.getD (i + 1) 0)
    rw [hed]
    rw [List.getD_eq_getElem _ _ (by dsimp only [P]; omega : i < P.verts.length),
        List.getD_eq_getElem _ _ (by dsimp only [P]; omega : i + 1 < P.verts.length)]
    exact (hstep ⟨i, hi'⟩).choose_spec
  · rw [← path_verts_zero hne]; exact walk_getElem_support_zero p
  · rw [← path_verts_last hne]
    have : p.support[p.support.length - 1]'(by omega) = p.support.getLast hne :=
      (List.getLast_eq_getElem hne).symm
    change p.support[p.support.length - 1]'(by omega) = _
    rw [this]
    exact p.getLast_support

/-- Forward arc along cycle `C` from index `p` to index `q` (`d` steps). -/
private def cycleArc (C : Cycle) (p d : ℕ) (hL : 0 < C.verts.length)
    (hlen : C.edges.length = C.verts.length) : Path where
  verts := List.ofFn fun k : Fin (d + 1) => C.verts[(p + k.1) % C.verts.length]'(Nat.mod_lt _ hL)
  edges := List.ofFn fun k : Fin d => C.edges[(p + k.1) % C.verts.length]'(by rw [hlen]; exact Nat.mod_lt _ hL)

private lemma cycleArc_isPathIn {G : Graph} {C : Cycle} (hC : C.IsCycleIn G)
    {p d : ℕ} (hd : d < C.verts.length) :
    let A := cycleArc C p d hC.1 hC.2.1
    A.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
    A.first = C.verts[p % C.verts.length]'(Nat.mod_lt _ hC.1) ∧
    A.last = C.verts[(p + d) % C.verts.length]'(Nat.mod_lt _ hC.1) ∧
    (∀ v, v ∈ A.verts ↔ ∃ k ≤ d, C.verts[(p + k) % C.verts.length]'(Nat.mod_lt _ hC.1) = v) ∧
    (∀ e ∈ A.edges, e ∈ C.edges) := by
  intro A
  have hL := hC.1
  have hlen := hC.2.1
  have hne : A.verts ≠ [] := List.ne_nil_of_length_pos (by simp [A, cycleArc])
  have hnd : A.verts.Nodup := by
    dsimp only [A, cycleArc]
    rw [List.nodup_ofFn]
    intro a b hab
    by_contra hne_ab
    have hcontra : ∀ x y : Fin (d + 1), x.1 < y.1 →
        C.verts[(p + x.1) % C.verts.length]'(Nat.mod_lt _ hL) =
        C.verts[(p + y.1) % C.verts.length]'(Nat.mod_lt _ hL) → False := by
      intro x y hlt hxy
      have hmod := (hC.2.2.1.getElem_inj_iff).mp hxy
      have hdiv : C.verts.length ∣ (p + y.1) - (p + x.1) :=
        (Nat.modEq_iff_dvd' (by omega : p + x.1 ≤ p + y.1)).mp hmod
      have hle := Nat.le_of_dvd (by omega : 0 < (p + y.1) - (p + x.1)) hdiv
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ab) with hlt | hlt
    · exact hcontra a b hlt hab
    · exact hcontra b a hlt hab.symm
  refine ⟨⟨hne, hnd, by simp [A, cycleArc], ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro v hv
    simp only [A, cycleArc, List.mem_ofFn] at hv
    rcases hv with ⟨k, rfl⟩
    exact hC.2.2.2.2.1 _ (List.getElem_mem _)
  · intro ⟨i, hi⟩
    have hi' : i < d := by simpa [A, cycleArc] using hi
    let q := (p + i) % C.verts.length
    have hq : q < C.edges.length := by rw [hlen]; exact Nat.mod_lt _ hL
    have hlt := hC.edge_lt ⟨q, hq⟩
    have hj := hC.edge_joins ⟨q, hq⟩
    have hedge : A.edges[i]'hi = C.edges[q]'hq := by simp [A, cycleArc, q]
    refine ⟨hedge ▸ hlt, hedge ▸ hlt, ?_⟩
    have hge : G.edge ⟨A.edges[i]'hi, hedge ▸ hlt⟩ = G.edge ⟨C.edges[q]'hq, hlt⟩ := by
      congr 1; exact Fin.ext hedge
    change Joins (G.edge ⟨A.edges[i]'hi, hedge ▸ hlt⟩) (A.verts.getD i 0) (A.verts.getD (i + 1) 0)
    rw [hge]
    rw [List.getD_eq_getElem _ _ (by simp [A, cycleArc]; omega : i < A.verts.length),
        List.getD_eq_getElem _ _ (by simp [A, cycleArc]; omega : i + 1 < A.verts.length)]
    simp only [A, cycleArc, List.getElem_ofFn]
    have hmod1 : (q + 1) % C.verts.length = (p + (i + 1)) % C.verts.length := by
      dsimp only [q]; rw [Nat.mod_add_mod, Nat.add_assoc]
    simpa only [Fin.getElem_fin, hmod1] using hj
  · rw [← path_verts_zero hne]; simp [A, cycleArc]
  · rw [← path_verts_last hne]
    simp only [A, cycleArc, List.length_ofFn, List.getElem_ofFn, Nat.add_sub_cancel]
  · intro v
    simp only [A, cycleArc, List.mem_ofFn]
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩; exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, by omega⟩, rfl⟩
  · intro e he
    simp only [A, cycleArc, List.mem_ofFn] at he
    rcases he with ⟨k, rfl⟩
    exact List.getElem_mem _

private lemma sublist_idxOf_strictMono' {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (hsub : l₁.Sublist l₂) (hnd : l₂.Nodup) :
    ∀ i j (hi : i < l₁.length) (hj : j < l₁.length), i < j →
      l₂.idxOf (l₁[i]'hi) < l₂.idxOf (l₁[j]'hj) := by
  induction hsub with
  | slnil => intro _ _ hi; simp at hi
  | @cons l₁ l₂ a hsub' ih =>
    intro i j hi hj hij
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hne_i : l₁[i]'hi ≠ a := fun h => hnot (h ▸ hsub'.subset (List.getElem_mem hi))
    have hne_j : l₁[j]'hj ≠ a := fun h => hnot (h ▸ hsub'.subset (List.getElem_mem hj))
    rw [List.idxOf_cons_ne _ hne_i.symm, List.idxOf_cons_ne _ hne_j.symm]
    exact Nat.succ_lt_succ (ih hnd' i j hi hj hij)
  | @cons_cons l₁ l₂ a hsub' ih =>
    intro i j hi hj hij
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.idxOf_cons_self]
        have hne_j : l₁[j']'(by simpa using hj) ≠ a := fun h =>
          hnot (h ▸ hsub'.subset (List.getElem_mem _))
        rw [List.idxOf_cons_ne _ hne_j.symm]
        exact Nat.zero_lt_succ _
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        have hne_i : l₁[i']'(by simpa using hi) ≠ a := fun h =>
          hnot (h ▸ hsub'.subset (List.getElem_mem _))
        have hne_j : l₁[j']'(by simpa using hj) ≠ a := fun h =>
          hnot (h ▸ hsub'.subset (List.getElem_mem _))
        rw [List.idxOf_cons_ne _ hne_i.symm, List.idxOf_cons_ne _ hne_j.symm]
        exact Nat.succ_lt_succ (ih hnd' i' j' (by simpa using hi) (by simpa using hj) (by omega))

/-- Given 4 vertices `u : Fin 4 → ℕ` appearing in cyclic order along a simple cycle `C`
(`CyclicSublist [u 0, u 1, u 2, u 3] C.verts`), both opposite arc pairings
`{(u 0 → u 1), (u 2 → u 3)}` and `{(u 1 → u 2), (u 3 → u 0)}` exist as vertex-disjoint
subpaths of `C` avoiding the other two vertices. -/
private lemma cycle_two_disjoint_arcs {G : Graph} {C : Cycle} (hC : C.IsCycleIn G)
    (u : Fin 4 → ℕ) (hcyc : CyclicSublist (List.ofFn u) C.verts) :
    (∃ A B : Path,
      A.IsPathIn G {v | v < G.n} {e | e < G.m} ∧ B.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
      A.first = u 0 ∧ A.last = u 1 ∧ B.first = u 2 ∧ B.last = u 3 ∧
      (∀ v, v ∈ A.verts → v ∉ B.verts) ∧
      (∀ v ∈ A.verts, v ∈ C.verts) ∧ (∀ v ∈ B.verts, v ∈ C.verts) ∧
      (∀ e ∈ A.edges, e ∈ C.edges) ∧ (∀ e ∈ B.edges, e ∈ C.edges)) ∧
    (∃ A B : Path,
      A.IsPathIn G {v | v < G.n} {e | e < G.m} ∧ B.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
      A.first = u 1 ∧ A.last = u 2 ∧ B.first = u 3 ∧ B.last = u 0 ∧
      (∀ v, v ∈ A.verts → v ∉ B.verts) ∧
      (∀ v ∈ A.verts, v ∈ C.verts) ∧ (∀ v ∈ B.verts, v ∈ C.verts) ∧
      (∀ e ∈ A.edges, e ∈ C.edges) ∧ (∀ e ∈ B.edges, e ∈ C.edges)) := by
  have hbuild : ∀ (w : Fin 4 → ℕ), CyclicSublist (List.ofFn w) C.verts →
      ∃ A B : Path,
        A.IsPathIn G {v | v < G.n} {e | e < G.m} ∧ B.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
        A.first = w 0 ∧ A.last = w 1 ∧ B.first = w 2 ∧ B.last = w 3 ∧
        (∀ v, v ∈ A.verts → v ∉ B.verts) ∧
        (∀ v ∈ A.verts, v ∈ C.verts) ∧ (∀ v ∈ B.verts, v ∈ C.verts) ∧
        (∀ e ∈ A.edges, e ∈ C.edges) ∧ (∀ e ∈ B.edges, e ∈ C.edges) := by
    intro w hw
    rcases hw with ⟨r, hr⟩
    have hrot_nd : (C.verts.rotate r).Nodup := List.nodup_rotate.mpr hC.2.2.1
    have hmem : ∀ i : Fin 4, w i ∈ C.verts.rotate r := fun i =>
      hr.subset (List.mem_ofFn.mpr ⟨i, rfl⟩)
    let pos : Fin 4 → ℕ := fun i => (C.verts.rotate r).idxOf (w i)
    have hpos_lt : ∀ i : Fin 4, pos i < C.verts.length := fun i => by
      have := List.idxOf_lt_length_iff.mpr (hmem i)
      rwa [List.length_rotate] at this
    have hpos_sm : ∀ i j : Fin 4, i < j → pos i < pos j := by
      intro i j hij
      have hsm := sublist_idxOf_strictMono' hr hrot_nd i.1 j.1 (by rw [List.length_ofFn]; exact i.2)
        (by rw [List.length_ofFn]; exact j.2) hij
      have hget : ∀ k : Fin 4, (List.ofFn w)[k.1]'(by rw [List.length_ofFn]; exact k.2) = w k :=
        fun k => List.getElem_ofFn ..
      simpa only [pos, hget] using hsm
    have hpos_get : ∀ i : Fin 4, C.verts[(r + pos i) % C.verts.length]'(Nat.mod_lt _ hC.1) = w i := by
      intro i
      have hlt : pos i < (C.verts.rotate r).length := by rw [List.length_rotate]; exact hpos_lt i
      have h1 := List.getElem_idxOf hlt
      rw [List.getElem_rotate] at h1
      have hcomm : (pos i + r) % C.verts.length = (r + pos i) % C.verts.length := by
        congr 1; omega
      simpa only [pos, hcomm] using h1
    have h01 : pos 0 < pos 1 := hpos_sm 0 1 (by decide)
    have h12 : pos 1 < pos 2 := hpos_sm 1 2 (by decide)
    have h23 : pos 2 < pos 3 := hpos_sm 2 3 (by decide)
    have h3L : pos 3 < C.verts.length := hpos_lt 3
    let A := cycleArc C (r + pos 0) (pos 1 - pos 0) hC.1 hC.2.1
    let B := cycleArc C (r + pos 2) (pos 3 - pos 2) hC.1 hC.2.1
    obtain ⟨hA_p, hA_f, hA_l, hA_v, hA_e⟩ := cycleArc_isPathIn hC (p := r + pos 0) (d := pos 1 - pos 0) (by omega)
    obtain ⟨hB_p, hB_f, hB_l, hB_v, hB_e⟩ := cycleArc_isPathIn hC (p := r + pos 2) (d := pos 3 - pos 2) (by omega)
    refine ⟨A, B, hA_p, hB_p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hA_e, hB_e⟩
    · exact hA_f.trans (hpos_get 0)
    · rw [hA_l]; convert hpos_get 1 using 2; congr 1; omega
    · exact hB_f.trans (hpos_get 2)
    · rw [hB_l]; convert hpos_get 3 using 2; congr 1; omega
    · intro v hvA hvB
      rcases (hA_v v).mp hvA with ⟨k₁, hk₁, rfl⟩
      rcases (hB_v _).mp hvB with ⟨k₂, hk₂, heq⟩
      have hmod := (hC.2.2.1.getElem_inj_iff).mp heq
      have hlt1 : pos 0 + k₁ < pos 2 + k₂ := by omega
      have hlt2 : (pos 2 + k₂) - (pos 0 + k₁) < C.verts.length := by omega
      have hdiv : C.verts.length ∣ (r + pos 2 + k₂) - (r + pos 0 + k₁) := by
        have := (Nat.modEq_iff_dvd' (by omega : r + pos 0 + k₁ ≤ r + pos 2 + k₂)).mp hmod.symm
        exact this
      have hle := Nat.le_of_dvd (by omega) hdiv
      omega
    · intro v hvA; rcases (hA_v v).mp hvA with ⟨_, _, rfl⟩; exact List.getElem_mem _
    · intro v hvB; rcases (hB_v v).mp hvB with ⟨_, _, rfl⟩; exact List.getElem_mem _
  refine ⟨hbuild u hcyc, ?_⟩
  let u' : Fin 4 → ℕ := fun i => match i with | 0 => u 1 | 1 => u 2 | 2 => u 3 | 3 => u 0
  have hrot : List.ofFn u' = (List.ofFn u).rotate 1 := by
    simp [u', List.ofFn_succ, List.rotate]
  have hcyc' : CyclicSublist (List.ofFn u') C.verts := by
    rw [hrot]; exact hcyc.rotate 1
  simpa [u'] using hbuild u' hcyc'

/-! ## Extracting inner cross cores from a coterminal crooked transaction -/

/-- Follow a prefix of an orthogonal radial path inside a coterminal transaction. -/
private lemma coterminal_prefix_eq {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {C : Cycle} (hG : Rendition.IsGrounded S R C) (hAv : Rendition.AvoidsCenter R C)
    (hsep : T.SeparatesCenter (T.fullTrace hR hG hAv))
    {Rs : Fin 4 → Path}
    (hRs_p : ∀ i, (Rs i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hRs_f : ∀ i, (Rs i).first ∈ S.sites)
    (hRs_in : ∀ i, ∀ v ∈ (Rs i).inner, v ∉ S.sites)
    (hRs_l : ∀ i, (Rs i).last ∈ (T.innerSubgraph arcChoice (T.fullTrace hR hG hAv)).verts)
    (hRs_orth : ∀ i, IsOrthogonalToCycle (Rs i) C)
    (hRs_disj : ∀ i j : Fin 4, i ≠ j → Disjoint {v | v ∈ (Rs i).verts} {v | v ∈ (Rs j).verts})
    {Ls : List Path}
    (hLs_p : ∀ B ∈ Ls, B.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hcot : IsCoterminal Ls (List.ofFn Rs) (T.outerSubgraph arcChoice (T.fullTrace hR hG hAv)))
    {B : Path} (hB_mem : B ∈ Ls) (hB_fl : B.first ≠ B.last) (hB_last_site : B.last ∈ S.sites)
    {i₀ : Fin 4} (hstart : B.first = (Rs i₀).first)
    {a₀ : ℕ} (ha₀_lt : a₀ < (Rs i₀).verts.length)
    (ha₀_out : ∀ k (hk : k < a₀), (Rs i₀).verts[k]'(by omega) ∉
      (T.closedInnerSubgraph arcChoice (T.fullTrace hR hG hAv) C).verts) :
    ∃ hlen : a₀ < B.verts.length, ∀ k (hk : k ≤ a₀),
      B.verts[k]'(by omega) = (Rs i₀).verts[k]'(by omega) := by
  let Γ := T.fullTrace hR hG hAv
  let CI := T.closedInnerSubgraph arcChoice Γ C
  have hI_sub := (T.inner_outer_partition hR hCyl arcChoice (T.fullTrace_isCycle hR hG hAv) hsep).1
  have hCI_edge_ends : ∀ e ∈ CI.edges, ∃ h : e < S.graph.m,
      (S.graph.edge ⟨e, h⟩).1 ∈ CI.verts ∧ (S.graph.edge ⟨e, h⟩).2 ∈ CI.verts := by
    intro e he
    rcases he with heI | heC
    · obtain ⟨hm, h1, h2⟩ := hI_sub.2 e heI
      exact ⟨hm, Or.inl h1, Or.inl h2⟩
    · rcases List.mem_iff_getElem.mp heC with ⟨k, hk, rfl⟩
      have hm := hG.1.edge_lt ⟨k, hk⟩
      have hj := hG.1.edge_joins ⟨k, hk⟩
      simp only [Fin.getElem_fin] at hj
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨hm, Or.inr (h1 ▸ List.getElem_mem _), Or.inr (h2 ▸ List.getElem_mem _)⟩
      · exact ⟨hm, Or.inr (h1 ▸ List.getElem_mem _), Or.inr (h2 ▸ List.getElem_mem _)⟩
  have hcot_pref := T.coterminal_includes_prefix hR hCyl arcChoice
    (T.fullTrace_isCycle hR hG hAv) hsep (T.trackNodes_fullTrace_subset hR hG hAv)
    hcot hLs_p (fun P hP => by
      rcases List.mem_ofFn.mp hP with ⟨i, rfl⟩
      exact ⟨hRs_p i, hRs_f i, hRs_l i, hRs_orth i⟩)
  have hB_p := hLs_p B hB_mem
  have hstep : ∀ k (hk : k ≤ a₀), ∃ hkb : k < B.verts.length,
      B.verts[k]'hkb = (Rs i₀).verts[k]'(by omega) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind n ih =>
    cases n with
    | zero =>
      intro _
      have hposB : 0 < B.verts.length := List.length_pos_of_ne_nil hB_p.1
      refine ⟨hposB, ?_⟩
      rw [path_verts_zero hB_p.1, path_verts_zero (hRs_p i₀).1, hstart]
    | succ k =>
      intro hk1
      obtain ⟨hkb, hveq⟩ := ih k (by omega) (by omega)
      have hnot_last : k + 1 < B.verts.length := by
        by_contra hge
        have hkeq : k = B.verts.length - 1 := by omega
        have hBl : B.last = (Rs i₀).verts[k]'(by omega) := by
          rw [← path_verts_last hB_p.1]; convert hveq using 2; omega
        by_cases hk0 : k = 0
        · subst hk0; rw [path_verts_zero (hRs_p i₀).1] at hBl
          exact hB_fl (hstart.trans hBl.symm)
        · have hkl : k < (Rs i₀).verts.length - 1 := by omega
          have hmem_in : (Rs i₀).verts[k]'(by omega) ∈ (Rs i₀).inner := by
            rw [mem_path_inner_iff (hRs_p i₀).1 (hRs_p i₀).2.1]
            refine ⟨List.getElem_mem _, ?_, ?_⟩
            · intro h; rw [← path_verts_zero (hRs_p i₀).1] at h
              have := ((hRs_p i₀).2.1.getElem_inj_iff).mp h; omega
            · intro h; rw [← path_verts_last (hRs_p i₀).1] at h
              have := ((hRs_p i₀).2.1.getElem_inj_iff).mp h; omega
          exact hRs_in i₀ _ hmem_in (hBl ▸ hB_last_site)
      refine ⟨hnot_last, ?_⟩
      have hke : k < B.edges.length := by have := hB_p.2.2.1; omega
      obtain ⟨hm, _, hjoinB⟩ := hB_p.2.2.2.2 ⟨k, hke⟩
      rw [List.getD_eq_getElem _ _ hkb, List.getD_eq_getElem _ _ hnot_last] at hjoinB
      have he_notCI : B.edges[k]'hke ∉ CI.edges := by
        intro heCI
        obtain ⟨hm', h1, h2⟩ := hCI_edge_ends _ heCI
        have hjoinB' : Joins (S.graph.edge ⟨B.edges[k]'hke, hm'⟩) (B.verts[k]'hkb) (B.verts[k + 1]'hnot_last) := hjoinB
        have hv_in : B.verts[k]'hkb ∈ CI.verts := by
          rcases hjoinB' with ⟨h1', _⟩ | ⟨_, h2'⟩
          · exact h1' ▸ h1
          · exact h2' ▸ h2
        exact ha₀_out k (by omega) (hveq ▸ hv_in)
      have he_in_Rs : B.edges[k]'hke ∈ (unionPaths (List.ofFn Rs)).edges := by
        have hmem : B.edges[k]'hke ∈ (unionPaths Ls).edges \ CI.edges :=
          ⟨⟨B, hB_mem, List.getElem_mem hke⟩, he_notCI⟩
        rw [hcot_pref.2.2] at hmem
        exact hmem.1
      rcases he_in_Rs with ⟨P, hP_mem, heP⟩
      rcases List.mem_ofFn.mp hP_mem with ⟨j, rfl⟩
      rcases List.mem_iff_getElem.mp heP with ⟨m, hm_e, hm_eq⟩
      obtain ⟨hmR, _, hjoinR⟩ := (hRs_p j).2.2.2.2 ⟨m, hm_e⟩
      have hRm_len := (hRs_p j).2.2.1
      rw [List.getD_eq_getElem _ _ (by omega : m < (Rs j).verts.length),
          List.getD_eq_getElem _ _ (by omega : m + 1 < (Rs j).verts.length)] at hjoinR
      have hgeR : S.graph.edge ⟨(Rs j).edges[m]'hm_e, hmR⟩ =
          S.graph.edge ⟨B.edges[k]'hke, hm⟩ := by congr 1; exact Fin.ext hm_eq
      change Joins (S.graph.edge ⟨(Rs j).edges[m]'hm_e, hmR⟩) _ _ at hjoinR
      rw [hgeR] at hjoinR
      change Joins (S.graph.edge ⟨B.edges[k]'hke, hm⟩) _ _ at hjoinB
      have hBk_in_Rj : B.verts[k]'hkb ∈ (Rs j).verts := by
        rcases hjoinB with ⟨h1, _⟩ | ⟨_, h2⟩ <;> rcases hjoinR with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · exact (h1.symm.trans r1) ▸ List.getElem_mem _
        · exact (h1.symm.trans r1) ▸ List.getElem_mem _
        · exact (h2.symm.trans r2) ▸ List.getElem_mem _
        · exact (h2.symm.trans r2) ▸ List.getElem_mem _
      have hj_eq : j = i₀ := by
        by_contra hne
        exact Set.disjoint_left.mp (hRs_disj j i₀ hne) hBk_in_Rj (hveq ▸ List.getElem_mem _)
      subst j
      have hpair : (B.verts[k]'hkb = (Rs i₀).verts[m]'(by omega) ∧
          B.verts[k + 1]'hnot_last = (Rs i₀).verts[m + 1]'(by omega)) ∨
        (B.verts[k]'hkb = (Rs i₀).verts[m + 1]'(by omega) ∧
          B.verts[k + 1]'hnot_last = (Rs i₀).verts[m]'(by omega)) := by
        rcases hjoinB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hjoinR with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · exact Or.inl ⟨h1.symm.trans r1, h2.symm.trans r2⟩
        · exact Or.inr ⟨h1.symm.trans r1, h2.symm.trans r2⟩
        · exact Or.inr ⟨h2.symm.trans r2, h1.symm.trans r1⟩
        · exact Or.inl ⟨h2.symm.trans r2, h1.symm.trans r1⟩
      rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hmk : m = k := ((hRs_p i₀).2.1.getElem_inj_iff).mp (ha.symm.trans hveq)
        subst hmk; exact hb
      · have hmk : m + 1 = k := ((hRs_p i₀).2.1.getElem_inj_iff).mp (ha.symm.trans hveq)
        have hprev := (ih m (by omega) (by omega)).2
        have hBk1 : B.verts[k + 1]'hnot_last = B.verts[m]'(by omega) := by
          rw [hb, ← hprev]
        have := (hB_p.2.1.getElem_inj_iff).mp hBk1
        omega
  exact ⟨(hstep a₀ le_rfl).1, fun k hk => (hstep k hk).2⟩

/-! ## Purely combinatorial crossing-preservation lemma on `Fin 4` -/

private def cb4 (i j k : Fin 4) : Bool :=
  if i.1 < j.1 then decide (i.1 < k.1 ∧ k.1 < j.1) else decide (i.1 < k.1 ∨ k.1 < j.1)

private def crosses4 (a b c d : Fin 4) : Bool :=
  (cb4 a b c && cb4 b a d) || (cb4 a b d && cb4 b a c)

private lemma cb4_eq_true_iff (i j k : Fin 4) : cb4 i j k = true ↔ CyclicBetween i.1 j.1 k.1 := by
  unfold cb4 CyclicBetween
  split_ifs <;> simp

private lemma crosses4_eq_true_iff (a b c d : Fin 4) :
    crosses4 a b c d = true ↔ Crosses [0, 1, 2, 3] a.1 b.1 c.1 d.1 := by
  have hidx : ∀ x : Fin 4, ([0, 1, 2, 3] : List ℕ).idxOf x.1 = x.1 := by
    intro x; fin_cases x <;> rfl
  unfold crosses4 Crosses
  rw [hidx a, hidx b, hidx c, hidx d]
  simp only [Bool.or_eq_true, Bool.and_eq_true, cb4_eq_true_iff]

private lemma fin4_perm_crossing_or_opposite (π : Equiv.Perm (Fin 4)) :
    ((π 0 = 0 ∧ π 2 = 2) ∨ (π 0 = 2 ∧ π 2 = 0) ∨ (π 0 = 1 ∧ π 2 = 3) ∨ (π 0 = 3 ∧ π 2 = 1)) ∨
    Crosses [0, 1, 2, 3] (π 0).1 (π 1).1 (π 2).1 (π 3).1 ∨
    Crosses [0, 1, 2, 3] (π 1).1 (π 2).1 (π 3).1 (π 0).1 := by
  have hbool : ∀ a b c d : Fin 4,
      (a != b && a != c && a != d && b != c && b != d && c != d) = true →
      ((a == 0 && c == 2) || (a == 2 && c == 0) || (a == 1 && c == 3) || (a == 3 && c == 1) ||
        crosses4 a b c d || crosses4 b c d a) = true := by
    decide
  have hne : (π 0 != π 1 && π 0 != π 2 && π 0 != π 3 && π 1 != π 2 && π 1 != π 3 && π 2 != π 3) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨⟨⟨⟨π.injective.ne (by decide), π.injective.ne (by decide)⟩, π.injective.ne (by decide)⟩,
      π.injective.ne (by decide)⟩, π.injective.ne (by decide)⟩, π.injective.ne (by decide)⟩
  have hres := hbool (π 0) (π 1) (π 2) (π 3) hne
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, crosses4_eq_true_iff] at hres
  tauto

/-! ## Helper: building a crooked order-2 transaction from a proper cross -/

private lemma transaction_of_properCross {S : Society} (hS : S.IsValid)
    {P₁ P₂ : Path}
    (hP₁ : P₁.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧ ∀ v ∈ P₁.inner, v ∉ S.sites)
    (hP₂ : P₂.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧ ∀ v ∈ P₂.inner, v ∉ S.sites)
    (hdisj : ∀ v, v ∈ P₁.verts → v ∉ P₂.verts)
    (h1ne : P₁.first ≠ P₁.last) (h2ne : P₂.first ≠ P₂.last)
    (h1f : P₁.first ∈ S.sites) (h1l : P₁.last ∈ S.sites)
    (h2f : P₂.first ∈ S.sites) (h2l : P₂.last ∈ S.sites)
    (hcr : Crosses S.sites P₁.first P₁.last P₂.first P₂.last) :
    let Q : Transaction := ⟨[P₁, P₂]⟩
    Q.IsTransaction S ∧ Q.IsCrooked S.sites ∧ Q.paths.length = 2 := by
  intro Q
  have hdistinct : P₁.first ≠ P₂.first ∧ P₁.first ≠ P₂.last ∧ P₁.last ≠ P₂.first ∧ P₁.last ≠ P₂.last :=
    ⟨fun h => hdisj _ (path_first_mem hP₁.1.1) (h ▸ path_first_mem hP₂.1.1),
     fun h => hdisj _ (path_first_mem hP₁.1.1) (h ▸ path_last_mem hP₂.1.1),
     fun h => hdisj _ (path_last_mem hP₁.1.1) (h ▸ path_first_mem hP₂.1.1),
     fun h => hdisj _ (path_last_mem hP₁.1.1) (h ▸ path_last_mem hP₂.1.1)⟩
  -- Find a cyclic order of the 4 endpoints `[P₁.first, x₂, P₁.last, y₂]` as a `CyclicSublist` of `S.sites`.
  obtain ⟨x₂, y₂, hxy_eq, hcyc4⟩ :
      ∃ x₂ y₂ : ℕ, ((x₂ = P₂.first ∧ y₂ = P₂.last) ∨ (x₂ = P₂.last ∧ y₂ = P₂.first)) ∧
        CyclicSublist [P₁.first, x₂, P₁.last, y₂] S.sites := by
    have hi1f := List.idxOf_lt_length_iff.mpr h1f
    have hi1l := List.idxOf_lt_length_iff.mpr h1l
    have hi2f := List.idxOf_lt_length_iff.mpr h2f
    have hi2l := List.idxOf_lt_length_iff.mpr h2l
    have hidx_ne : ∀ {a b : ℕ}, a ∈ S.sites → b ∈ S.sites → a ≠ b →
        S.sites.idxOf a ≠ S.sites.idxOf b := fun ha hb hne heq => by
      have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
      have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)
      exact hne (by rw [← h1, ← h2]; congr 1)
    have hmake : ∀ a b : ℕ, a ∈ S.sites → b ∈ S.sites →
        CyclicBetween (S.sites.idxOf P₁.first) (S.sites.idxOf P₁.last) (S.sites.idxOf a) →
        CyclicBetween (S.sites.idxOf P₁.last) (S.sites.idxOf P₁.first) (S.sites.idxOf b) →
        CyclicSublist [P₁.first, a, P₁.last, b] S.sites := by
      intro a b ha hb hba hbb
      let r := S.sites.idxOf P₁.first
      have hr : r < S.sites.length := hi1f
      have hia := List.idxOf_lt_length_iff.mpr ha
      have hib := List.idxOf_lt_length_iff.mpr hb
      have hne1 : S.sites.idxOf P₁.first ≠ S.sites.idxOf P₁.last := hidx_ne h1f h1l h1ne
      have hd_a := (cyclicBetween_iff_mod hr hi1l hia hne1).mp hba
      have hd_b := (cyclicBetween_iff_mod hi1l hr hib hne1.symm).mp hbb
      let L := S.sites.length
      let da := (S.sites.idxOf a + L - r) % L
      let d1 := (S.sites.idxOf P₁.last + L - r) % L
      let db := (S.sites.idxOf b + L - r) % L
      have h0_da : 0 < da := hd_a.1
      have hda_d1 : da < d1 := hd_a.2
      have hd1_db : d1 < db := by
        have hposL : 0 < L := by omega
        have hrot_b : (S.sites.idxOf b + L - S.sites.idxOf P₁.last) % L <
            (r + L - S.sites.idxOf P₁.last) % L := hd_b.2
        have hsum1 : d1 + (r + L - S.sites.idxOf P₁.last) % L = L := by
          dsimp only [d1, r]
          by_cases hlt : S.sites.idxOf P₁.first < S.sites.idxOf P₁.last
          · rw [show (S.sites.idxOf P₁.last + L - S.sites.idxOf P₁.first) % L = S.sites.idxOf P₁.last - S.sites.idxOf P₁.first by
                  have : S.sites.idxOf P₁.last + L - S.sites.idxOf P₁.first = (S.sites.idxOf P₁.last - S.sites.idxOf P₁.first) + L := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
                Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega),
                show (S.sites.idxOf P₁.first + L - S.sites.idxOf P₁.last) % L = S.sites.idxOf P₁.first - S.sites.idxOf P₁.last by
                  have : S.sites.idxOf P₁.first + L - S.sites.idxOf P₁.last = (S.sites.idxOf P₁.first - S.sites.idxOf P₁.last) + L := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]; omega
        have hmod_db : db = d1 + (S.sites.idxOf b + L - S.sites.idxOf P₁.last) % L := by
          have hadd : (d1 + (S.sites.idxOf b + L - S.sites.idxOf P₁.last) % L) % L = db := by
            rw [Nat.add_mod_mod]
            have h1 : (d1 + (S.sites.idxOf b + L - S.sites.idxOf P₁.last)) % L =
                ((S.sites.idxOf P₁.last + L - r) + (S.sites.idxOf b + L - S.sites.idxOf P₁.last)) % L := by
              rw [Nat.mod_add_mod]
            rw [h1]
            have h2 : (S.sites.idxOf P₁.last + L - r) + (S.sites.idxOf b + L - S.sites.idxOf P₁.last) =
                (S.sites.idxOf b + L - r) + L := by omega
            rw [h2, Nat.add_mod_right]
          rw [← hadd, Nat.mod_eq_of_lt (by omega)]
        have hpos_b : 0 < (S.sites.idxOf b + L - S.sites.idxOf P₁.last) % L := hd_b.1
        omega
      have hdb_L : db < L := Nat.mod_lt _ (by omega)
      refine ⟨r, ?_⟩
      have hget_rot : ∀ x (hx : x ∈ S.sites),
          (S.sites.rotate r)[(S.sites.idxOf x + L - r) % L]'(by rw [List.length_rotate]; exact Nat.mod_lt _ (by omega)) = x := by
        intro x hx
        rw [List.getElem_rotate]
        have hix : S.sites.idxOf x < L := List.idxOf_lt_length_iff.mpr hx
        have hmod : ((S.sites.idxOf x + L - r) % L + r) % L = S.sites.idxOf x := by
          rw [Nat.mod_add_mod]
          have : S.sites.idxOf x + L - r + r = S.sites.idxOf x + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hix]
        exact (by congr 1 : S.sites[((S.sites.idxOf x + L - r) % L + r) % L]'_ = S.sites[S.sites.idxOf x]'hix).trans (List.getElem_idxOf hix)
      have hsub_of_idx : ∀ (l : List ℕ) (i0 i1 i2 i3 : ℕ) (h0 : i0 < i1) (h1 : i1 < i2) (h2 : i2 < i3)
          (h3 : i3 < l.length),
          [l[i0]'(by omega), l[i1]'(by omega), l[i2]'(by omega), l[i3]'h3].Sublist l := by
        intro l i0 i1 i2 i3 h0 h1 h2 h3
        induction l generalizing i0 i1 i2 i3 with
        | nil => simp at h3
        | cons x xs ih =>
          cases i0 with
          | zero =>
            simp only [List.getElem_cons_zero]
            have h3sub : ∀ (ys : List ℕ) (j1 j2 j3 : ℕ) (h1 : j1 < j2) (h2 : j2 < j3) (h3 : j3 < ys.length),
                [ys[j1]'(by omega), ys[j2]'(by omega), ys[j3]'h3].Sublist ys := by
              intro ys
              induction ys with
              | nil => intro _ _ _ _ _ h; simp at h
              | cons y ys' ihy =>
                intro j1 j2 j3 h1' h2' h3'
                cases j1 with
                | zero =>
                  simp only [List.getElem_cons_zero]
                  have h2sub : ∀ (zs : List ℕ) (k2 k3 : ℕ) (h2 : k2 < k3) (h3 : k3 < zs.length),
                      [zs[k2]'(by omega), zs[k3]'h3].Sublist zs := by
                    intro zs
                    induction zs with
                    | nil => intro _ _ _ h; simp at h
                    | cons z zs' ihz =>
                      intro k2 k3 h2'' h3''
                      cases k2 with
                      | zero =>
                        simp only [List.getElem_cons_zero]
                        have hk3 : k3 - 1 < zs'.length := by simp at h3''; omega
                        have : (z :: zs')[k3]'h3'' = zs'[k3 - 1]'hk3 := by
                          cases k3 with | zero => omega | succ k => rfl
                        rw [this]
                        exact List.Sublist.cons_cons z (List.singleton_sublist.mpr (List.getElem_mem hk3))
                      | succ k2' =>
                        cases k3 with
                        | zero => omega
                        | succ k3' =>
                          exact List.Sublist.cons z (ihz k2' k3' (by omega) (by simpa using h3''))
                  cases j2 with
                  | zero => omega
                  | succ j2' =>
                    cases j3 with
                    | zero => omega
                    | succ j3' =>
                      exact List.Sublist.cons_cons y (h2sub ys' j2' j3' (by omega) (by simpa using h3'))
                | succ j1' =>
                  cases j2 with
                  | zero => omega
                  | succ j2' =>
                    cases j3 with
                    | zero => omega
                    | succ j3' =>
                      exact List.Sublist.cons y (ihy j1' j2' j3' (by omega) (by omega) (by simpa using h3'))
            cases i1 with
            | zero => omega
            | succ i1' =>
              cases i2 with
              | zero => omega
              | succ i2' =>
                cases i3 with
                | zero => omega
                | succ i3' =>
                  exact List.Sublist.cons_cons x (h3sub xs i1' i2' i3' (by omega) (by omega) (by simpa using h3))
          | succ i0' =>
            cases i1 with
            | zero => omega
            | succ i1' =>
              cases i2 with
              | zero => omega
              | succ i2' =>
                cases i3 with
                | zero => omega
                | succ i3' =>
                  exact List.Sublist.cons x (ih i0' i1' i2' i3' (by omega) (by omega) (by omega) (by simpa using h3))
      have hsub := hsub_of_idx (S.sites.rotate r) 0 da d1 db h0_da hda_d1 hd1_db (by rw [List.length_rotate]; exact hdb_L)
      have hg0 : (S.sites.rotate r)[0]'(by rw [List.length_rotate]; omega) = P₁.first := by
        have h0eq : (S.sites.idxOf P₁.first + L - r) % L = 0 := by
          dsimp only [r]; simp
        simpa only [h0eq] using hget_rot P₁.first h1f
      have hga : (S.sites.rotate r)[da]'(by rw [List.length_rotate]; omega) = a := hget_rot a ha
      have hgd1 : (S.sites.rotate r)[d1]'(by rw [List.length_rotate]; omega) = P₁.last := hget_rot P₁.last h1l
      have hgb : (S.sites.rotate r)[db]'(by rw [List.length_rotate]; omega) = b := hget_rot b hb
      simpa only [hg0, hga, hgd1, hgb] using hsub
    rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨P₂.first, P₂.last, Or.inl ⟨rfl, rfl⟩, hmake P₂.first P₂.last h2f h2l h1 h2⟩
    · exact ⟨P₂.last, P₂.first, Or.inr ⟨rfl, rfl⟩, hmake P₂.last P₂.first h2l h2f h1 h2⟩
  obtain ⟨A, B, hA, hB, hAB, hmemA, hmemB⟩ :=
    CyclicSublist.exists_disjoint_segments hS.2.1 (as := [P₁.first, x₂]) (bs := [P₁.last, y₂]) hcyc4
  refine ⟨⟨?_, ?_, A, B, hA, hB, hAB, ?_⟩, ?_, rfl⟩
  · intro P hP
    simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl <;> [exact hP₁; exact hP₂]
  · intro i j hij v hvi hvj
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hdisj v hvi hvj
    · exact hdisj v hvj hvi
    · exact (hij rfl).elim
  · intro P hP
    simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · exact Or.inl ⟨hmemA _ (by simp), hmemB _ (by simp)⟩
    · rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hmemA _ (by simp), hmemB _ (by simp)⟩
      · exact Or.inr ⟨hmemB _ (by simp), hmemA _ (by simp)⟩
  · -- Crookedness: `[P₁.first, x₂, P₁.last, y₂]` has `P₁` at indices `(0, 2)` and `P₂` at `(1, 3)`!
    have hnd4 : [P₁.first, x₂, P₁.last, y₂].Nodup := hcyc4.nodup hS.2.1
    have hends_eq : ∀ z, z ∈ Q.ends ↔ z ∈ [P₁.first, x₂, P₁.last, y₂] := by
      intro z
      simp only [Q, Transaction.ends, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    intro P hP hcon
    simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with hP1 | hP2
    · rw [hP1] at hcon
      rw [hcyc4.consecutiveIn_iff hS.2.1 hends_eq (by simp) (by simp),
          consecutiveIn_self_iff hnd4 (by simp) (by simp) h1ne] at hcon
      have hi0 : [P₁.first, x₂, P₁.last, y₂].idxOf P₁.first = 0 :=
        List.Nodup.idxOf_getElem hnd4 0 (by simp)
      have hi2 : [P₁.first, x₂, P₁.last, y₂].idxOf P₁.last = 2 :=
        List.Nodup.idxOf_getElem hnd4 2 (by simp)
      rw [hi0, hi2] at hcon; simp at hcon
    · rw [hP2] at hcon
      rw [hcyc4.consecutiveIn_iff hS.2.1 hends_eq (by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
            (by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp),
          consecutiveIn_self_iff hnd4 (by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
            (by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) h2ne] at hcon
      have hi1 : [P₁.first, x₂, P₁.last, y₂].idxOf x₂ = 1 :=
        List.Nodup.idxOf_getElem hnd4 1 (by simp)
      have hi3 : [P₁.first, x₂, P₁.last, y₂].idxOf y₂ = 3 :=
        List.Nodup.idxOf_getElem hnd4 3 (by simp)
      rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (rw [hi1, hi3] at hcon; simp at hcon)

/-! ## Factored steps for `[GSW, Lemma 3.5]` (`reroute_crosses`) -/

private lemma orth_ray_decomp_ring {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (X : Path)
    (hX : T.IsOrthogonal arcChoice hs (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C X)
    (m : Fin s) :
    ∃ a₀ a₁ : ℕ, ∃ ha01 : a₀ ≤ a₁, ∃ ha1lt : a₁ < X.verts.length,
      (∀ k : Fin X.verts.length, X.verts[k] ∈ (C m).verts ↔ a₀ ≤ k.1 ∧ k.1 ≤ a₁) ∧
      (∀ k (hk : k ≤ a₀), X.verts[k]'(by omega) ∈ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded m) (hN.avoids_center m))).verts) ∧
      (∀ k (hk : k < a₀), X.verts[k]'(by omega) ∉ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded m) (hN.avoids_center m))).verts) ∧
      (∀ k (hk : k < X.verts.length), a₁ ≤ k → X.verts[k]'hk ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded m) (hN.avoids_center m))).verts) ∧
      (∀ k (hk : k < X.verts.length), a₁ < k → X.verts[k]'hk ∉ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded m) (hN.avoids_center m))).verts) := by
  have hlast_m : X.last ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded m) (hN.avoids_center m))).verts :=
    (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ m from Nat.zero_le m.1)).1 hX.1.2.2.1
  obtain ⟨a₀, a₁, ha01, ha1lt, hV, _, hpV, _, hnotI, hsV, _, hnotO, _, _⟩ :=
    T.orthogonal_ray_decomp hR hCyl arcChoice
      (T.fullTrace_isCycle hR (hN.grounded m) (hN.avoids_center m)) (hN.separates m)
      (T.trackNodes_fullTrace_subset hR (hN.grounded m) (hN.avoids_center m))
      hX.1.1 hX.1.2.1 hlast_m (hX.2 m)
  exact ⟨a₀, a₁, ha01, ha1lt, hV, hpV, hnotI, hsV, hnotO⟩

private lemma orth_ray_ring_ord {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (X : Path)
    (hX : T.IsOrthogonal arcChoice hs (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C X)
    {m₁ m₂ : Fin s} (hm : m₁ < m₂) {a₀₁ a₁₁ a₀₂ a₁₂ : ℕ}
    (ha01₁ : a₀₁ ≤ a₁₁) (ha1lt₁ : a₁₁ < X.verts.length)
    (ha01₂ : a₀₂ ≤ a₁₂) (ha1lt₂ : a₁₂ < X.verts.length)
    (hV₁ : ∀ k : Fin X.verts.length, X.verts[k] ∈ (C m₁).verts ↔ a₀₁ ≤ k.1 ∧ k.1 ≤ a₁₁)
    (hV₂ : ∀ k : Fin X.verts.length, X.verts[k] ∈ (C m₂).verts ↔ a₀₂ ≤ k.1 ∧ k.1 ≤ a₁₂) :
    a₁₂ < a₀₁ := by
  obtain ⟨b0i, b1i, b0j, b1j, hb01j, hblt, hb01i, hb1lti, hVi, hVj, _, _⟩ :=
    T.lemma_10_3_part2_prefix hR hCyl arcChoice hs hN hX hm
  have h1 : b0i = a₀₁ := by
    have hle1 : a₀₁ ≤ b0i := ((hV₁ ⟨b0i, by omega⟩).mp ((hVi ⟨b0i, by omega⟩).mpr ⟨le_rfl, hb01i⟩)).1
    have hle2 : b0i ≤ a₀₁ := ((hVi ⟨a₀₁, by omega⟩).mp ((hV₁ ⟨a₀₁, by omega⟩).mpr ⟨le_rfl, ha01₁⟩)).1
    omega
  have h2 : b1j = a₁₂ := by
    have hle1 : a₁₂ ≤ b1j := ((hVj ⟨a₁₂, ha1lt₂⟩).mp ((hV₂ ⟨a₁₂, ha1lt₂⟩).mpr ⟨ha01₂, le_rfl⟩)).2
    have hle2 : b1j ≤ a₁₂ := ((hV₂ ⟨b1j, by omega⟩).mp ((hVj ⟨b1j, by omega⟩).mpr ⟨hb01j, le_rfl⟩)).2
    omega
  omega

/-- Steps 1–2 of `[GSW, Lemma 3.5]`: extract 4 cyclically ordered radial paths `R'` from `P` and two
disjoint inner cross cores `B0_mid` (`u 0 → u 2`) and `B1_mid` (`u 1 → u 3`) inside `CI10`. -/
private lemma reroute_extract_cores {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 16 ≤ s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (P : Fin 10 → Path)
    (hP_orth : ∀ j : Fin 10, T.IsOrthogonal arcChoice (by omega)
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (P j))
    (hP_disj : ∀ j₁ j₂ : Fin 10, j₁ ≠ j₂ →
      Disjoint {v | v ∈ (P j₁).verts} {v | v ∈ (P j₂).verts})
    (hnot : ¬ S.HasOrdinaryRendition) :
    let r10 : Fin s := ⟨10, by omega⟩
    let Γ := fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)
    let CI10 := T.closedInnerSubgraph arcChoice (Γ r10) (C r10)
    ∃ (R' : Fin 4 → Path) (rA0_10 : Fin 4 → ℕ) (hrA0_lt : ∀ k, rA0_10 k < (R' k).verts.length)
      (B0_mid B1_mid : Path),
      (∀ k : Fin 4, T.IsOrthogonal arcChoice (by omega) Γ C (R' k)) ∧
      (∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → Disjoint {v | v ∈ (R' k₁).verts} {v | v ∈ (R' k₂).verts}) ∧
      CyclicSublist (List.ofFn fun k : Fin 4 => (R' k).first) S.sites ∧
      (∀ k : Fin 4, ((R' k).verts[rA0_10 k]'(hrA0_lt k)) ∈ (C r10).verts ∧
        (∀ t (ht : t ≤ rA0_10 k), (R' k).verts[t]'(by have := hrA0_lt k; omega) ∈ (T.outerSubgraph arcChoice (Γ r10)).verts) ∧
        (∀ t (ht : t < rA0_10 k), (R' k).verts[t]'(by have := hrA0_lt k; omega) ∉ CI10.verts)) ∧
      B0_mid.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      B1_mid.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      B0_mid.first = (R' 0).verts[rA0_10 0]'(hrA0_lt 0) ∧
      B0_mid.last = (R' 2).verts[rA0_10 2]'(hrA0_lt 2) ∧
      B1_mid.first = (R' 1).verts[rA0_10 1]'(hrA0_lt 1) ∧
      B1_mid.last = (R' 3).verts[rA0_10 3]'(hrA0_lt 3) ∧
      (∀ v, v ∈ B0_mid.verts → v ∉ B1_mid.verts) ∧
      (∀ v ∈ B0_mid.verts, v ∈ CI10.verts) ∧
      (∀ v ∈ B1_mid.verts, v ∈ CI10.verts) := by
  classical
  intro r10 Γ CI10
  have hpc : S.HasProperCross := by
    by_contra hnc; exact hnot ((lemma_8_3_iff hS).mpr hnc)
  rcases hpc with ⟨X₁, X₂, hX₁, hX₂, hXdisj, h1ne, h2ne, h1f, h1l, h2f, h2l, hXcr⟩
  obtain ⟨hQ₀_tx, hQ₀_cr, hQ₀_len⟩ :=
    transaction_of_properCross hS hX₁ hX₂ hXdisj h1ne h2ne h1f h1l h2f h2l hXcr
  obtain ⟨Q_tx, sel, hQtx, hQcr, hQge, hQle, _hsel_inj, hends, hcot⟩ :=
    ktw_lemma_4_5 T hS hR hCyl arcChoice (r := 2) (by omega) (by omega) hN P hP_orth hP_disj
      hQ₀_tx hQ₀_cr (by omega)
  have hQlen2 : Q_tx.paths.length = 2 := by simp at hQle; omega
  cases hQp : Q_tx.paths with
  | nil => simp [hQp] at hQlen2
  | cons B₀ rest =>
    cases rest with
    | nil => simp [hQp] at hQlen2
    | cons B₁ rest2 =>
      cases rest2 with
      | cons _ _ => simp [hQp] at hQlen2
      | nil =>
        let O10 := T.outerSubgraph arcChoice (Γ r10)
        have hB₀_mem : B₀ ∈ Q_tx.paths := by rw [hQp]; simp
        have hB₁_mem : B₁ ∈ Q_tx.paths := by rw [hQp]; simp
        have hB₀_p := hQtx.1 B₀ hB₀_mem
        have hB₁_p := hQtx.1 B₁ hB₁_mem
        have hB_disj : ∀ v, v ∈ B₀.verts → v ∉ B₁.verts := fun v hv0 hv1 =>
          hQtx.2.1 ⟨0, by rw [hQp]; simp⟩ ⟨1, by rw [hQp]; simp⟩
            (fun h => by have := congrArg Fin.val h; simp at this) v
            (by simpa [hQp] using hv0) (by simpa [hQp] using hv1)
        have hB_sites : B₀.first ∈ S.sites ∧ B₀.last ∈ S.sites ∧ B₁.first ∈ S.sites ∧ B₁.last ∈ S.sites ∧
            B₀.first ≠ B₀.last ∧ B₁.first ≠ B₁.last := by
          rcases hQtx.2.2 with ⟨A, B, hA, hB, hAB, hmem⟩
          have h0 := hmem B₀ hB₀_mem
          have h1 := hmem B₁ hB₁_mem
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · rcases h0 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hA.mem_sites h; exact hB.mem_sites h]
          · rcases h0 with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact hB.mem_sites h; exact hA.mem_sites h]
          · rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hA.mem_sites h; exact hB.mem_sites h]
          · rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact hB.mem_sites h; exact hA.mem_sites h]
          · rcases h0 with ⟨ha, hb⟩ | ⟨hb, ha⟩
            · exact fun h => Set.disjoint_left.mp hAB ha (h ▸ hb)
            · exact fun h => Set.disjoint_left.mp hAB ha (h.symm ▸ hb)
          · rcases h1 with ⟨ha, hb⟩ | ⟨hb, ha⟩
            · exact fun h => Set.disjoint_left.mp hAB ha (h ▸ hb)
            · exact fun h => Set.disjoint_left.mp hAB ha (h.symm ▸ hb)
        have hB_cross : Crosses S.sites B₀.first B₀.last B₁.first B₁.last := by
          have hnc0 := hQcr B₀ hB₀_mem
          unfold ConsecutiveIn at hnc0
          push Not at hnc0
          rcases hnc0 with ⟨⟨z₁, hz₁, hcb1⟩, ⟨z₂, hz₂, hcb2⟩⟩
          have hz_cases : ∀ z ∈ Q_tx.ends,
              z = B₀.first ∨ z = B₀.last ∨ z = B₁.first ∨ z = B₁.last := by
            intro z hz
            simp only [Transaction.ends, hQp, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
            tauto
          have hz₁' : z₁ = B₁.first ∨ z₁ = B₁.last := by
            rcases hz_cases z₁ hz₁ with rfl | rfl | h | h
            · exact (cyclicBetween_irrefl_left hcb1).elim
            · exact (cyclicBetween_irrefl_right hcb1).elim
            · exact Or.inl h
            · exact Or.inr h
          have hz₂' : z₂ = B₁.first ∨ z₂ = B₁.last := by
            rcases hz_cases z₂ hz₂ with rfl | rfl | h | h
            · exact (cyclicBetween_irrefl_right hcb2).elim
            · exact (cyclicBetween_irrefl_left hcb2).elim
            · exact Or.inl h
            · exact Or.inr h
          have hne_i : S.sites.idxOf B₀.first ≠ S.sites.idxOf B₀.last := fun h =>
            hB_sites.2.2.2.2.1 (by
              have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hB_sites.1)
              have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hB_sites.2.1)
              exact h1.symm.trans ((by congr 1 : S.sites[S.sites.idxOf B₀.first]'_ = S.sites[S.sites.idxOf B₀.last]'_).trans h2))
          have hnot_both : ∀ x, x ∈ S.sites → x ≠ B₀.first → x ≠ B₀.last →
              ¬ (CyclicBetween (S.sites.idxOf B₀.first) (S.sites.idxOf B₀.last) (S.sites.idxOf x) ∧
                 CyclicBetween (S.sites.idxOf B₀.last) (S.sites.idxOf B₀.first) (S.sites.idxOf x)) := by
            intro x hx hx1 hx2 ⟨ha, hb⟩
            have hxi1 : S.sites.idxOf x ≠ S.sites.idxOf B₀.first := fun h => hx1 (by
              have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx)
              have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hB_sites.1)
              exact h1.symm.trans ((by congr 1 : S.sites[S.sites.idxOf x]'_ = S.sites[S.sites.idxOf B₀.first]'_).trans h2))
            have hxi2 : S.sites.idxOf x ≠ S.sites.idxOf B₀.last := fun h => hx2 (by
              have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx)
              have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hB_sites.2.1)
              exact h1.symm.trans ((by congr 1 : S.sites[S.sites.idxOf x]'_ = S.sites[S.sites.idxOf B₀.last]'_).trans h2))
            exact (cyclicBetween_not_symm hne_i hxi1 hxi2).mp ha hb
          rcases hz₁' with rfl | rfl <;> rcases hz₂' with rfl | rfl
          · exfalso; exact hnot_both B₁.first hB_sites.2.2.1
              (fun h => hB_disj _ (path_first_mem hB₀_p.1.1) (h ▸ path_first_mem hB₁_p.1.1))
              (fun h => hB_disj _ (path_last_mem hB₀_p.1.1) (h ▸ path_first_mem hB₁_p.1.1)) ⟨hcb1, hcb2⟩
          · exact Or.inl ⟨hcb1, hcb2⟩
          · exact Or.inr ⟨hcb1, hcb2⟩
          · exfalso; exact hnot_both B₁.last hB_sites.2.2.2.1
              (fun h => hB_disj _ (path_first_mem hB₀_p.1.1) (h ▸ path_last_mem hB₁_p.1.1))
              (fun h => hB_disj _ (path_last_mem hB₀_p.1.1) (h ▸ path_last_mem hB₁_p.1.1)) ⟨hcb1, hcb2⟩
        obtain ⟨B₁', hB₁'_eq, hB_cyc4⟩ : ∃ B₁' : Path,
            (B₁' = B₁ ∨ B₁' = pathRev B₁) ∧
            CyclicSublist [B₀.first, B₁'.first, B₀.last, B₁'.last] S.sites := by
          have hne_i : S.sites.idxOf B₀.first ≠ S.sites.idxOf B₀.last := fun h =>
            hB_sites.2.2.2.2.1 (by
              have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hB_sites.1)
              have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hB_sites.2.1)
              exact h1.symm.trans ((by congr 1 : S.sites[S.sites.idxOf B₀.first]'_ = S.sites[S.sites.idxOf B₀.last]'_).trans h2))
          have hmake : ∀ a b : ℕ, a ∈ S.sites → b ∈ S.sites →
              CyclicBetween (S.sites.idxOf B₀.first) (S.sites.idxOf B₀.last) (S.sites.idxOf a) →
              CyclicBetween (S.sites.idxOf B₀.last) (S.sites.idxOf B₀.first) (S.sites.idxOf b) →
              CyclicSublist [B₀.first, a, B₀.last, b] S.sites := by
            intro a b ha hb hba hbb
            let r := S.sites.idxOf B₀.first
            let L := S.sites.length
            have hr : r < L := List.idxOf_lt_length_iff.mpr hB_sites.1
            have hi1l : S.sites.idxOf B₀.last < L := List.idxOf_lt_length_iff.mpr hB_sites.2.1
            have hia : S.sites.idxOf a < L := List.idxOf_lt_length_iff.mpr ha
            have hib : S.sites.idxOf b < L := List.idxOf_lt_length_iff.mpr hb
            have hd_a := (cyclicBetween_iff_mod hr hi1l hia hne_i).mp hba
            have hd_b := (cyclicBetween_iff_mod hi1l hr hib hne_i.symm).mp hbb
            let da := (S.sites.idxOf a + L - r) % L
            let d1 := (S.sites.idxOf B₀.last + L - r) % L
            let db := (S.sites.idxOf b + L - r) % L
            have hsum1 : d1 + (r + L - S.sites.idxOf B₀.last) % L = L := by
              dsimp only [d1, r]
              by_cases hlt : S.sites.idxOf B₀.first < S.sites.idxOf B₀.last
              · rw [show (S.sites.idxOf B₀.last + L - S.sites.idxOf B₀.first) % L = S.sites.idxOf B₀.last - S.sites.idxOf B₀.first by
                      have : S.sites.idxOf B₀.last + L - S.sites.idxOf B₀.first = (S.sites.idxOf B₀.last - S.sites.idxOf B₀.first) + L := by omega
                      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
                    Nat.mod_eq_of_lt (by omega)]; omega
              · rw [Nat.mod_eq_of_lt (by omega),
                    show (S.sites.idxOf B₀.first + L - S.sites.idxOf B₀.last) % L = S.sites.idxOf B₀.first - S.sites.idxOf B₀.last by
                      have : S.sites.idxOf B₀.first + L - S.sites.idxOf B₀.last = (S.sites.idxOf B₀.first - S.sites.idxOf B₀.last) + L := by omega
                      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]; omega
            have hd1_db : d1 < db := by
              have hadd : (d1 + (S.sites.idxOf b + L - S.sites.idxOf B₀.last) % L) % L = db := by
                rw [Nat.add_mod_mod]
                have h1 : (d1 + (S.sites.idxOf b + L - S.sites.idxOf B₀.last)) % L =
                    ((S.sites.idxOf B₀.last + L - r) + (S.sites.idxOf b + L - S.sites.idxOf B₀.last)) % L := by
                  rw [Nat.mod_add_mod]
                rw [h1]
                have h2 : (S.sites.idxOf B₀.last + L - r) + (S.sites.idxOf b + L - S.sites.idxOf B₀.last) =
                    (S.sites.idxOf b + L - r) + L := by omega
                rw [h2, Nat.add_mod_right]
              have hmod_db : db = d1 + (S.sites.idxOf b + L - S.sites.idxOf B₀.last) % L := by
                rw [← hadd, Nat.mod_eq_of_lt (by omega)]
              have := hd_b.1; omega
            have hdb_L : db < L := Nat.mod_lt _ (by omega)
            refine ⟨r, ?_⟩
            have hget_rot : ∀ x (hx : x ∈ S.sites),
                (S.sites.rotate r)[(S.sites.idxOf x + L - r) % L]'(by rw [List.length_rotate]; exact Nat.mod_lt _ (by omega)) = x := by
              intro x hx
              rw [List.getElem_rotate]
              have hix : S.sites.idxOf x < L := List.idxOf_lt_length_iff.mpr hx
              have hmod : ((S.sites.idxOf x + L - r) % L + r) % L = S.sites.idxOf x := by
                rw [Nat.mod_add_mod]
                have : S.sites.idxOf x + L - r + r = S.sites.idxOf x + L := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hix]
              exact (by congr 1 : S.sites[((S.sites.idxOf x + L - r) % L + r) % L]'_ = S.sites[S.sites.idxOf x]'hix).trans (List.getElem_idxOf hix)
            have hsub4 : ∀ (l : List ℕ) (i0 i1 i2 i3 : ℕ) (h0 : i0 < i1) (h1 : i1 < i2) (h2 : i2 < i3) (h3 : i3 < l.length),
                [l[i0]'(by omega), l[i1]'(by omega), l[i2]'(by omega), l[i3]'h3].Sublist l := by
              intro l
              induction l with
              | nil => intro _ _ _ _ _ _ _ h; simp at h
              | cons x xs ih =>
                intro i0 i1 i2 i3 h0 h1 h2 h3
                cases i0 with
                | zero =>
                  cases i1 with
                  | zero => omega
                  | succ i1' =>
                    cases i2 with
                    | zero => omega
                    | succ i2' =>
                      cases i3 with
                      | zero => omega
                      | succ i3' =>
                        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                        have hsub3 : ∀ (ys : List ℕ) (j1 j2 j3 : ℕ) (hj1 : j1 < j2) (hj2 : j2 < j3) (hj3 : j3 < ys.length),
                            [ys[j1]'(by omega), ys[j2]'(by omega), ys[j3]'hj3].Sublist ys := by
                          intro ys
                          induction ys with
                          | nil => intro _ _ _ _ _ h; simp at h
                          | cons y ys' ihy =>
                            intro j1 j2 j3 hj1 hj2 hj3
                            cases j1 with
                            | zero =>
                              cases j2 with
                              | zero => omega
                              | succ j2' =>
                                cases j3 with
                                | zero => omega
                                | succ j3' =>
                                  simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                                  have hsub2 : ∀ (zs : List ℕ) (k2 k3 : ℕ) (hk2 : k2 < k3) (hk3 : k3 < zs.length),
                                      [zs[k2]'(by omega), zs[k3]'hk3].Sublist zs := by
                                    intro zs
                                    induction zs with
                                    | nil => intro _ _ _ h; simp at h
                                    | cons z zs' ihz =>
                                      intro k2 k3 hk2 hk3
                                      cases k2 with
                                      | zero =>
                                        cases k3 with
                                        | zero => omega
                                        | succ k3' =>
                                          exact List.Sublist.cons_cons z
                                            (List.singleton_sublist.mpr (List.getElem_mem (by simpa using hk3)))
                                      | succ k2' =>
                                        cases k3 with
                                        | zero => omega
                                        | succ k3' =>
                                          exact List.Sublist.cons z (ihz k2' k3' (by omega) (by simpa using hk3))
                                  exact List.Sublist.cons_cons y (hsub2 ys' j2' j3' (by omega) (by simpa using hj3))
                            | succ j1' =>
                              cases j2 with
                              | zero => omega
                              | succ j2' =>
                                cases j3 with
                                | zero => omega
                                | succ j3' =>
                                  exact List.Sublist.cons y (ihy j1' j2' j3' (by omega) (by omega) (by simpa using hj3))
                        exact List.Sublist.cons_cons x (hsub3 xs i1' i2' i3' (by omega) (by omega) (by simpa using h3))
                | succ i0' =>
                  cases i1 with
                  | zero => omega
                  | succ i1' =>
                    cases i2 with
                    | zero => omega
                    | succ i2' =>
                      cases i3 with
                      | zero => omega
                      | succ i3' =>
                        exact List.Sublist.cons x (ih i0' i1' i2' i3' (by omega) (by omega) (by omega) (by simpa using h3))
            have hs4 := hsub4 (S.sites.rotate r) 0 da d1 db hd_a.1 hd_a.2 hd1_db (by rw [List.length_rotate]; exact hdb_L)
            have hg0 : (S.sites.rotate r)[0]'(by rw [List.length_rotate]; omega) = B₀.first := by
              have h0eq : (S.sites.idxOf B₀.first + L - r) % L = 0 := by dsimp only [r]; simp
              simpa only [h0eq] using hget_rot B₀.first hB_sites.1
            dsimp only [da, d1, db] at hs4
            simpa only [hg0, hget_rot a ha, hget_rot B₀.last hB_sites.2.1, hget_rot b hb] using hs4
          rcases hB_cross with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨B₁, Or.inl rfl, hmake B₁.first B₁.last hB_sites.2.2.1 hB_sites.2.2.2.1 h1 h2⟩
          · refine ⟨pathRev B₁, Or.inr rfl, ?_⟩
            rw [pathRev_first hB₁_p.1.1, pathRev_last hB₁_p.1.1]
            exact hmake B₁.last B₁.first hB_sites.2.2.2.1 hB_sites.2.2.1 h1 h2
        have hB₁'_p : B₁'.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧ ∀ v ∈ B₁'.inner, v ∉ S.sites := by
          rcases hB₁'_eq with rfl | rfl
          · exact hB₁_p
          · refine ⟨pathRev_isPathIn hB₁_p.1, fun v hv => ?_⟩
            rw [mem_path_inner_iff (pathRev_isPathIn hB₁_p.1).1 (pathRev_isPathIn hB₁_p.1).2.1,
                pathRev_mem_verts, pathRev_first hB₁_p.1.1, pathRev_last hB₁_p.1.1] at hv
            exact hB₁_p.2 v ((mem_path_inner_iff hB₁_p.1.1 hB₁_p.1.2.1 v).mpr ⟨hv.1, hv.2.2, hv.2.1⟩)
        have hB'_disj : ∀ v, v ∈ B₀.verts → v ∉ B₁'.verts := by
          intro v hv0 hv1
          rcases hB₁'_eq with rfl | rfl
          · exact hB_disj v hv0 hv1
          · exact hB_disj v hv0 (List.mem_reverse.mp hv1)
        have hB₁'_ends : (B₁'.first = B₁.first ∧ B₁'.last = B₁.last) ∨ (B₁'.first = B₁.last ∧ B₁'.last = B₁.first) := by
          rcases hB₁'_eq with rfl | rfl
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨pathRev_first hB₁_p.1.1, pathRev_last hB₁_p.1.1⟩
        let end4 : Fin 4 → ℕ := fun k => match k with | 0 => B₀.first | 1 => B₁'.first | 2 => B₀.last | 3 => B₁'.last
        have hend4_mem : ∀ k : Fin 4, ∃ i : Fin (2 * Q_tx.paths.length), end4 k = (P (sel i)).first := by
          intro k
          have hmem_e : end4 k ∈ Q_tx.ends := by
            simp only [Transaction.ends, hQp, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            rcases hB₁'_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> fin_cases k <;> simp [end4, h1, h2]
          exact (hends (end4 k)).mp hmem_e
        choose idx4 hidx4 using hend4_mem
        let R' : Fin 4 → Path := fun k => P (sel (idx4 k))
        have hR'_orth : ∀ k : Fin 4, T.IsOrthogonal arcChoice (by omega) Γ C (R' k) :=
          fun k => hP_orth (sel (idx4 k))
        have hR'_first : ∀ k : Fin 4, (R' k).first = end4 k := fun k => (hidx4 k).symm
        have hofFn_end4 : List.ofFn end4 = [B₀.first, B₁'.first, B₀.last, B₁'.last] := by
          simp [List.ofFn_succ, end4]
        have hR'_disj : ∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → Disjoint {v | v ∈ (R' k₁).verts} {v | v ∈ (R' k₂).verts} := by
          intro k₁ k₂ hne
          have hsel_ne : sel (idx4 k₁) ≠ sel (idx4 k₂) := by
            intro heq
            have hfeq : end4 k₁ = end4 k₂ := (hR'_first k₁).symm.trans (by dsimp [R']; rw [heq]; exact hR'_first k₂)
            have hnd4 : (List.ofFn end4).Nodup := hofFn_end4 ▸ hB_cyc4.nodup hS.2.1
            have hget : ∀ k : Fin 4, (List.ofFn end4)[k.1]'(by rw [List.length_ofFn]; exact k.2) = end4 k :=
              fun k => List.getElem_ofFn ..
            have hk_eq := (hnd4.getElem_inj_iff (hi := by rw [List.length_ofFn]; exact k₁.2)
              (hj := by rw [List.length_ofFn]; exact k₂.2)).mp ((hget k₁).trans (hfeq.trans (hget k₂).symm))
            exact hne (Fin.ext hk_eq)
          exact hP_disj _ _ hsel_ne
        have hR'_cyc : CyclicSublist (List.ofFn fun k : Fin 4 => (R' k).first) S.sites := by
          have : (List.ofFn fun k : Fin 4 => (R' k).first) = [B₀.first, B₁'.first, B₀.last, B₁'.last] := by
            simpa only [hR'_first] using hofFn_end4
          rwa [this]
        have hidx4_bij : Function.Bijective idx4 := by
          have hinj : Function.Injective idx4 := by
            intro a b hab
            by_contra hne
            have hfeq : end4 a = end4 b := (hR'_first a).symm.trans (by dsimp [R']; rw [hab]; exact hR'_first b)
            have hnd4 : (List.ofFn end4).Nodup := hofFn_end4 ▸ hB_cyc4.nodup hS.2.1
            have hget : ∀ k : Fin 4, (List.ofFn end4)[k.1]'(by rw [List.length_ofFn]; exact k.2) = end4 k :=
              fun k => List.getElem_ofFn ..
            have hk_eq := (hnd4.getElem_inj_iff (hi := by rw [List.length_ofFn]; exact a.2)
              (hj := by rw [List.length_ofFn]; exact b.2)).mp ((hget a).trans (hfeq.trans (hget b).symm))
            exact hne (Fin.ext hk_eq)
          have hcard : Fintype.card (Fin 4) = Fintype.card (Fin (2 * Q_tx.paths.length)) := by
            simp [hQlen2]
          exact (Fintype.bijective_iff_injective_and_card idx4).mpr ⟨hinj, hcard⟩
        have hsub_ext : ∀ A B : Subgraph, A.verts = B.verts → A.edges = B.edges → A = B := by
          rintro ⟨_, _⟩ ⟨_, _⟩ rfl rfl; rfl
        have hcot_R' : IsCoterminal [B₀, B₁'] (List.ofFn R') O10 := by
          have hU_L : unionPaths [B₀, B₁'] = unionPaths Q_tx.paths := by
            cases hB₁'_eq with
            | inl h => subst h; rw [hQp]
            | inr h =>
              subst h; rw [hQp]
              apply hsub_ext
              · ext v; simp [unionPaths, pathRev_mem_verts]
              · ext e; simp [unionPaths, pathRev_mem_edges]
          have hU_R : unionPaths (List.ofFn R') = unionPaths (List.ofFn fun i : Fin (2 * Q_tx.paths.length) => P (sel i)) := by
            apply hsub_ext
            · ext v
              simp only [unionPaths, Set.mem_ofPred_eq, List.mem_ofFn]
              constructor
              · rintro ⟨_, ⟨k, rfl⟩, hv⟩; exact ⟨_, ⟨idx4 k, rfl⟩, hv⟩
              · rintro ⟨_, ⟨i, rfl⟩, hv⟩
                obtain ⟨k, rfl⟩ := hidx4_bij.2 i
                exact ⟨_, ⟨k, rfl⟩, hv⟩
            · ext e
              simp only [unionPaths, Set.mem_ofPred_eq, List.mem_ofFn]
              constructor
              · rintro ⟨_, ⟨k, rfl⟩, he⟩; exact ⟨_, ⟨idx4 k, rfl⟩, he⟩
              · rintro ⟨_, ⟨i, rfl⟩, he⟩
                obtain ⟨k, rfl⟩ := hidx4_bij.2 i
                exact ⟨_, ⟨k, rfl⟩, he⟩
          unfold IsCoterminal
          rw [hU_L, hU_R]
          exact hcot
        choose rA0_10 rA1_10 hr01_10 hr1lt_10 hrV_10 hrpV_10 hrnotI_10 hrsV_10 _hrnotO_10 using
          fun k : Fin 4 => orth_ray_decomp_ring T hR hCyl arcChoice (by omega) hN (R' k) (hR'_orth k) r10
        have hrA0_lt : ∀ k : Fin 4, rA0_10 k < (R' k).verts.length := fun k => by
          have := hr01_10 k; have := hr1lt_10 k; omega
        have hcot_apply : ∀ (B : Path) (hBm : B ∈ ([B₀, B₁'] : List Path))
            (hfl : B.first ≠ B.last) (hBs : B.last ∈ S.sites) (k : Fin 4) (hf : B.first = (R' k).first),
            ∃ hlen : rA0_10 k < B.verts.length, ∀ t (ht : t ≤ rA0_10 k),
              B.verts[t]'(by omega) = (R' k).verts[t]'(by have := hrA0_lt k; omega) := by
          intro B hBm hfl hBs k hf
          exact coterminal_prefix_eq T hR hCyl arcChoice (hN.grounded r10) (hN.avoids_center r10)
            (hN.separates r10) (fun i => (hR'_orth i).1.1) (fun i => (hR'_orth i).1.2.1)
            (fun i => (hR'_orth i).1.2.2.2)
            (fun i => (hN.fullTrace_inner_mono arcChoice (show (⟨0, by omega⟩ : Fin s) ≤ r10 from Nat.zero_le _)).1
              (hR'_orth i).1.2.2.1)
            (fun i => (hR'_orth i).2 r10) hR'_disj
            (fun X hX => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
                            rcases hX with rfl | rfl <;> [exact hB₀_p.1; exact hB₁'_p.1])
            hcot_R' hBm hfl hBs hf (hrA0_lt k)
            (fun t ht hmem => by
              rcases hmem with htI | htC
              · exact hrnotI_10 k t ht htI
              · have := ((hrV_10 k ⟨t, by have := hrA0_lt k; omega⟩).mp htC).1; dsimp at this; omega)
        have hcot_rev_apply : ∀ (B : Path) (hBm : B ∈ ([B₀, B₁'] : List Path))
            (hfl : B.first ≠ B.last) (hBs : B.first ∈ S.sites) (k : Fin 4) (hl : B.last = (R' k).first),
            ∃ hlen : rA0_10 k < B.verts.length, ∀ t (ht : t ≤ rA0_10 k),
              B.verts[B.verts.length - 1 - t]'(by omega) =
                (R' k).verts[t]'(by have := hrA0_lt k; omega) := by
          intro B hBm hfl hBs k hl
          have hBp : B.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hBm
            rcases hBm with rfl | rfl <;> [exact hB₀_p.1; exact hB₁'_p.1]
          let Ls' := [B₀, B₁'].map (fun X => if X = B then pathRev X else X)
          have hU_eq : unionPaths Ls' = unionPaths [B₀, B₁'] := by
            apply hsub_ext
            · ext v
              simp only [Ls', unionPaths, Set.mem_ofPred_eq, List.mem_map]
              constructor
              · rintro ⟨_, ⟨X, hX, rfl⟩, hv⟩
                split_ifs at hv
                · exact ⟨X, hX, (pathRev_mem_verts v).mp hv⟩
                · exact ⟨X, hX, hv⟩
              · rintro ⟨X, hX, hv⟩
                refine ⟨if X = B then pathRev X else X, ⟨X, hX, rfl⟩, ?_⟩
                split_ifs
                · exact (pathRev_mem_verts v).mpr hv
                · exact hv
            · ext e
              simp only [Ls', unionPaths, Set.mem_ofPred_eq, List.mem_map]
              constructor
              · rintro ⟨_, ⟨X, hX, rfl⟩, he⟩
                split_ifs at he
                · exact ⟨X, hX, (pathRev_mem_edges e).mp he⟩
                · exact ⟨X, hX, he⟩
              · rintro ⟨X, hX, he⟩
                refine ⟨if X = B then pathRev X else X, ⟨X, hX, rfl⟩, ?_⟩
                split_ifs
                · exact (pathRev_mem_edges e).mpr he
                · exact he
          have hcot' : IsCoterminal Ls' (List.ofFn R') O10 := by
            unfold IsCoterminal; rw [hU_eq]; exact hcot_R'
          have hrev_mem : pathRev B ∈ Ls' := List.mem_map.mpr ⟨B, hBm, by simp⟩
          obtain ⟨hlen', hEq⟩ := coterminal_prefix_eq T hR hCyl arcChoice (hN.grounded r10) (hN.avoids_center r10)
            (hN.separates r10) (fun i => (hR'_orth i).1.1) (fun i => (hR'_orth i).1.2.1)
            (fun i => (hR'_orth i).1.2.2.2)
            (fun i => (hN.fullTrace_inner_mono arcChoice (show (⟨0, by omega⟩ : Fin s) ≤ r10 from Nat.zero_le _)).1
              (hR'_orth i).1.2.2.1)
            (fun i => (hR'_orth i).2 r10) hR'_disj
            (fun X hX => by
              rcases List.mem_map.mp hX with ⟨Y, hY, rfl⟩
              have hYp : Y.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
                rcases hY with rfl | rfl <;> [exact hB₀_p.1; exact hB₁'_p.1]
              split_ifs
              · exact pathRev_isPathIn hYp
              · exact hYp)
            hcot' hrev_mem
            (by rw [pathRev_first hBp.1, pathRev_last hBp.1]; exact hfl.symm)
            (by rw [pathRev_last hBp.1]; exact hBs)
            (by rw [pathRev_first hBp.1]; exact hl)
            (hrA0_lt k)
            (fun t ht hmem => by
              rcases hmem with htI | htC
              · exact hrnotI_10 k t ht htI
              · have := ((hrV_10 k ⟨t, by have := hrA0_lt k; omega⟩).mp htC).1; dsimp at this; omega)
          refine ⟨by simpa [pathRev] using hlen', fun t ht => ?_⟩
          have h1 := hEq t ht
          simpa [pathRev, List.getElem_reverse] using h1
        have hB₁'_sites : B₁'.first ∈ S.sites ∧ B₁'.last ∈ S.sites ∧ B₁'.first ≠ B₁'.last := by
          rcases hB₁'_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1 ▸ hB_sites.2.2.1, h2 ▸ hB_sites.2.2.2.1, h1 ▸ h2 ▸ hB_sites.2.2.2.2.2⟩
          · exact ⟨h1 ▸ hB_sites.2.2.2.1, h2 ▸ hB_sites.2.2.1, h1 ▸ h2 ▸ hB_sites.2.2.2.2.2.symm⟩
        obtain ⟨hB0_p0_lt, hB0_p0⟩ := hcot_apply B₀ (by simp) hB_sites.2.2.2.2.1 hB_sites.2.1 0 (hR'_first 0).symm
        obtain ⟨hB0_p2_lt, hB0_p2⟩ := hcot_rev_apply B₀ (by simp) hB_sites.2.2.2.2.1 hB_sites.1 2 (hR'_first 2).symm
        obtain ⟨hB1_p1_lt, hB1_p1⟩ := hcot_apply B₁' (by simp) hB₁'_sites.2.2 hB₁'_sites.2.1 1 (hR'_first 1).symm
        obtain ⟨hB1_p3_lt, hB1_p3⟩ := hcot_rev_apply B₁' (by simp) hB₁'_sites.2.2 hB₁'_sites.1 3 (hR'_first 3).symm
        have hB0_mid_le : rA0_10 0 < B₀.verts.length - 1 - rA0_10 2 := by
          by_contra hge
          have hle : B₀.verts.length - 1 - rA0_10 2 ≤ rA0_10 0 := by omega
          have h1 := hB0_p0 (B₀.verts.length - 1 - rA0_10 2) hle
          have h2 := hB0_p2 (rA0_10 2) le_rfl
          have heq : (R' 0).verts[B₀.verts.length - 1 - rA0_10 2]'(by have := hrA0_lt 0; omega) =
              (R' 2).verts[rA0_10 2]'(hrA0_lt 2) := h1.symm.trans h2
          have hm2 : (R' 2).verts[rA0_10 2]'(hrA0_lt 2) ∈ (R' 2).verts := List.getElem_mem _
          exact Set.disjoint_left.mp (hR'_disj 0 2 (by decide)) (List.getElem_mem _) (heq.symm ▸ hm2)
        have hB1_mid_le : rA0_10 1 < B₁'.verts.length - 1 - rA0_10 3 := by
          by_contra hge
          have hle : B₁'.verts.length - 1 - rA0_10 3 ≤ rA0_10 1 := by omega
          have h1 := hB1_p1 (B₁'.verts.length - 1 - rA0_10 3) hle
          have h2 := hB1_p3 (rA0_10 3) le_rfl
          have heq : (R' 1).verts[B₁'.verts.length - 1 - rA0_10 3]'(by have := hrA0_lt 1; omega) =
              (R' 3).verts[rA0_10 3]'(hrA0_lt 3) := h1.symm.trans h2
          have hm3 : (R' 3).verts[rA0_10 3]'(hrA0_lt 3) ∈ (R' 3).verts := List.getElem_mem _
          exact Set.disjoint_left.mp (hR'_disj 1 3 (by decide)) (List.getElem_mem _) (heq.symm ▸ hm3)
        let B0_mid : Path := pathSub B₀ (rA0_10 0) (B₀.verts.length - 1 - rA0_10 2)
          (by omega) (by omega) hB₀_p.1.2.2.1
        let B1_mid : Path := pathSub B₁' (rA0_10 1) (B₁'.verts.length - 1 - rA0_10 3)
          (by omega) (by omega) hB₁'_p.1.2.2.1
        have hBmid_disj : ∀ v, v ∈ B0_mid.verts → v ∉ B1_mid.verts := by
          intro v hv0 hv1
          rcases (pathSub_verts_mem _ _ _ v).mp hv0 with ⟨k0, _, _, hk0, rfl⟩
          rcases (pathSub_verts_mem _ _ _ _).mp hv1 with ⟨k1, _, _, hk1, heq⟩
          exact hB'_disj _ (List.getElem_mem hk0) (heq ▸ List.getElem_mem hk1)
        have hcot_outV := (T.coterminal_includes_prefix hR hCyl arcChoice
          (T.fullTrace_isCycle hR (hN.grounded r10) (hN.avoids_center r10)) (hN.separates r10)
          (T.trackNodes_fullTrace_subset hR (hN.grounded r10) (hN.avoids_center r10))
          hcot_R'
          (fun X hX => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
                          rcases hX with rfl | rfl <;> [exact hB₀_p.1; exact hB₁'_p.1])
          (fun P hP => by rcases List.mem_ofFn.mp hP with ⟨i, rfl⟩
                          exact ⟨(hR'_orth i).1.1, (hR'_orth i).1.2.1,
                            (hN.fullTrace_inner_mono arcChoice (show (⟨0, by omega⟩ : Fin s) ≤ r10 from Nat.zero_le _)).1
                              (hR'_orth i).1.2.2.1, (hR'_orth i).2 r10⟩)).2.1
        have hBmid_in_CI10 : (∀ v ∈ B0_mid.verts, v ∈ CI10.verts) ∧ (∀ v ∈ B1_mid.verts, v ∈ CI10.verts) := by
          have hall : ∀ (idx : Fin 2) (v : ℕ),
              (if idx = 0 then v ∈ B0_mid.verts else v ∈ B1_mid.verts) → v ∈ CI10.verts := by
            intro idx v hv
            by_contra hv_not
            have hv_Ls : v ∈ (unionPaths [B₀, B₁']).verts \ CI10.verts := by
              refine ⟨?_, hv_not⟩
              fin_cases idx
              · rcases (pathSub_verts_mem _ _ _ v).mp hv with ⟨k, _, _, hk, rfl⟩
                exact ⟨B₀, by simp, List.getElem_mem hk⟩
              · rcases (pathSub_verts_mem _ _ _ v).mp hv with ⟨k, _, _, hk, rfl⟩
                exact ⟨B₁', by simp, List.getElem_mem hk⟩
            rw [hcot_outV] at hv_Ls
            rcases hv_Ls.1 with ⟨_, hP_mem, hvP⟩
            rcases List.mem_ofFn.mp hP_mem with ⟨j, rfl⟩
            rcases List.mem_iff_getElem.mp hvP with ⟨t, ht, rfl⟩
            have ht_lt : t < rA0_10 j := by
              by_contra hge
              by_cases hle : t ≤ rA1_10 j
              · exact hv_not (Or.inr ((hrV_10 j ⟨t, ht⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩))
              · exact hv_not (Or.inl (hrsV_10 j t ht (by omega)))
            fin_cases idx <;> fin_cases j
            · have ht0 : t < rA0_10 0 := ht_lt
              rcases (pathSub_verts_mem _ _ _ _).mp hv with ⟨k, hk1, hk2, hk, hgk⟩
              have h1 : B₀.verts[t]'(by omega) = B₀.verts[k]'hk := (hB0_p0 t (by omega)).trans hgk.symm
              have := (hB₀_p.1.2.1.getElem_inj_iff).mp h1; omega
            · have ht1 : t < rA0_10 1 := ht_lt
              rcases (pathSub_verts_mem _ _ _ _).mp hv with ⟨k, _, _, hk, hgk⟩
              have hm1 : B₁'.verts[t]'(by omega) ∈ B₁'.verts := List.getElem_mem _
              rw [hB1_p1 t (by omega)] at hm1
              exact hB'_disj _ (List.getElem_mem hk) (hgk.symm ▸ hm1)
            · have ht2 : t < rA0_10 2 := ht_lt
              rcases (pathSub_verts_mem _ _ _ _).mp hv with ⟨k, hk1, hk2, hk, hgk⟩
              have h1 : B₀.verts[B₀.verts.length - 1 - t]'(by omega) = B₀.verts[k]'hk := (hB0_p2 t (by omega)).trans hgk.symm
              have := (hB₀_p.1.2.1.getElem_inj_iff).mp h1; omega
            · have ht3 : t < rA0_10 3 := ht_lt
              rcases (pathSub_verts_mem _ _ _ _).mp hv with ⟨k, _, _, hk, hgk⟩
              have hm3 : B₁'.verts[B₁'.verts.length - 1 - t]'(by omega) ∈ B₁'.verts := List.getElem_mem _
              rw [hB1_p3 t (by omega)] at hm3
              exact hB'_disj _ (List.getElem_mem hk) (hgk.symm ▸ hm3)
            · have ht0 : t < rA0_10 0 := ht_lt
              rcases (pathSub_verts_mem _ _ _ _).mp hv with ⟨k, _, _, hk, hgk⟩
              have hm0 : B₀.verts[t]'(by omega) ∈ B₀.verts := List.getElem_mem _
              rw [hB0_p0 t (by omega)] at hm0
              exact hB'_disj _ (hgk.symm ▸ hm0) (List.getElem_mem hk)
            · have ht1 : t < rA0_10 1 := ht_lt
              rcases (pathSub_verts_mem _ _ _ _).mp hv with ⟨k, hk1, hk2, hk, hgk⟩
              have h1 : B₁'.verts[t]'(by omega) = B₁'.verts[k]'hk := (hB1_p1 t (by omega)).trans hgk.symm
              have := (hB₁'_p.1.2.1.getElem_inj_iff).mp h1; omega
            · have ht2 : t < rA0_10 2 := ht_lt
              rcases (pathSub_verts_mem _ _ _ _).mp hv with ⟨k, _, _, hk, hgk⟩
              have hm2 : B₀.verts[B₀.verts.length - 1 - t]'(by omega) ∈ B₀.verts := List.getElem_mem _
              rw [hB0_p2 t (by omega)] at hm2
              exact hB'_disj _ (hgk.symm ▸ hm2) (List.getElem_mem hk)
            · have ht3 : t < rA0_10 3 := ht_lt
              rcases (pathSub_verts_mem _ _ _ _).mp hv with ⟨k, hk1, hk2, hk, hgk⟩
              have h1 : B₁'.verts[B₁'.verts.length - 1 - t]'(by omega) = B₁'.verts[k]'hk := (hB1_p3 t (by omega)).trans hgk.symm
              have := (hB₁'_p.1.2.1.getElem_inj_iff).mp h1; omega
          exact ⟨fun v hv => hall 0 v hv, fun v hv => hall 1 v hv⟩
        refine ⟨R', rA0_10, hrA0_lt, B0_mid, B1_mid, hR'_orth, hR'_disj, hR'_cyc, fun k => ?_,
          pathSub_isPathIn hB₀_p.1 (by omega) (by omega),
          pathSub_isPathIn hB₁'_p.1 (by omega) (by omega),
          (pathSub_first _ _ _).trans (hB0_p0 _ le_rfl),
          (pathSub_last _ _ _).trans (hB0_p2 _ le_rfl),
          (pathSub_first _ _ _).trans (hB1_p1 _ le_rfl),
          (pathSub_last _ _ _).trans (hB1_p3 _ le_rfl),
          hBmid_disj, hBmid_in_CI10.1, hBmid_in_CI10.2⟩
        refine ⟨(hrV_10 k ⟨rA0_10 k, hrA0_lt k⟩).mpr ⟨le_rfl, hr01_10 k⟩,
          fun t ht => hrpV_10 k t ht, fun t ht hCI => ?_⟩
        rcases hCI with hI | hC
        · exact hrnotI_10 k t ht hI
        · have := ((hrV_10 k ⟨t, by have := hrA0_lt k; omega⟩).mp hC).1; dsimp at this; omega

/-- Step 3 of `[GSW, Lemma 3.5]`: Menger in the annulus between `C r11` and `C r14` yields 4
vertex-disjoint paths `L k` connecting the last `C r11`-contact of `R' k` to the first
`C r14`-contact of `Q (π k)` for a permutation `π : Equiv.Perm (Fin 4)`. -/
private lemma reroute_annulus_menger {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 16 ≤ s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (R' Q : Fin 4 → Path)
    (hR'_orth : ∀ k : Fin 4, T.IsOrthogonal arcChoice (by omega)
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R' k))
    (hR'_disj : ∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → Disjoint {v | v ∈ (R' k₁).verts} {v | v ∈ (R' k₂).verts})
    (hQ_orth : ∀ j : Fin 4, T.IsOrthogonal arcChoice (by omega)
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (Q j))
    (hQ_disj : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ → Disjoint {v | v ∈ (Q j₁).verts} {v | v ∈ (Q j₂).verts}) :
    let r11 : Fin s := ⟨11, by omega⟩
    let r14 : Fin s := ⟨14, by omega⟩
    let Γ := fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)
    let O11 := T.outerSubgraph arcChoice (Γ r11)
    let CI14 := T.closedInnerSubgraph arcChoice (Γ r14) (C r14)
    ∃ (rA1_11 qA0_14 : Fin 4 → ℕ)
      (hr1lt : ∀ k, rA1_11 k < (R' k).verts.length)
      (hq0lt : ∀ j, qA0_14 j < (Q j).verts.length)
      (π : Equiv.Perm (Fin 4)) (L : Fin 4 → Path),
      (∀ k, (R' k).verts[rA1_11 k]'(hr1lt k) ∈ (C r11).verts ∧
        (∀ t (ht : t < (R' k).verts.length), rA1_11 k ≤ t → (R' k).verts[t]'ht ∈ (T.innerSubgraph arcChoice (Γ r11)).verts) ∧
        (∀ t (ht : t < (R' k).verts.length), rA1_11 k < t → (R' k).verts[t]'ht ∉ (O11.union (C r11).toSubgraph).verts)) ∧
      (∀ j, (Q j).verts[qA0_14 j]'(hq0lt j) ∈ (C r14).verts ∧
        (∀ t (ht : t ≤ qA0_14 j), (Q j).verts[t]'(by have := hq0lt j; omega) ∈ (T.outerSubgraph arcChoice (Γ r14)).verts) ∧
        (∀ t (ht : t < qA0_14 j), (Q j).verts[t]'(by have := hq0lt j; omega) ∉ CI14.verts) ∧
        qA0_14 j < (Q j).verts.length - 1) ∧
      (∀ k, (L k).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}) ∧
      (∀ k, (L k).first = (R' k).verts[rA1_11 k]'(hr1lt k)) ∧
      (∀ k, (L k).last = (Q (π k)).verts[qA0_14 (π k)]'(hq0lt (π k))) ∧
      (∀ k, ∀ v ∈ (L k).verts, v ∈ CI14.verts ∧ v ∈ (O11.union (C r11).toSubgraph).verts) ∧
      (∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → ∀ v, v ∈ (L k₁).verts → v ∉ (L k₂).verts) := by
  classical
  intro r11 r14 Γ O11 CI14
  let O14 := T.outerSubgraph arcChoice (Γ r14)
  choose rA0_11 rA1_11 hr01_11 hr1lt_11 hrV_11 hrpV_11 _hrnotI_11 hrsV_11 hrnotO_11 using
    fun k : Fin 4 => orth_ray_decomp_ring T hR hCyl arcChoice (by omega) hN (R' k) (hR'_orth k) r11
  choose rA0_14 rA1_14 hr01_14 hr1lt_14 hrV_14 _hrpV_14 _hrnotI_14 hrsV_14 _hrnotO_14 using
    fun k : Fin 4 => orth_ray_decomp_ring T hR hCyl arcChoice (by omega) hN (R' k) (hR'_orth k) r14
  choose qA0_11 qA1_11 hq01_11 hq1lt_11 hqV_11 hqpV_11 _hqnotI_11 _hqsV_11 _hqnotO_11 using
    fun j : Fin 4 => orth_ray_decomp_ring T hR hCyl arcChoice (by omega) hN (Q j) (hQ_orth j) r11
  choose qA0_14 qA1_14 hq01_14 hq1lt_14 hqV_14 hqpV_14 hqnotI_14 hqsV_14 _hqnotO_14 using
    fun j : Fin 4 => orth_ray_decomp_ring T hR hCyl arcChoice (by omega) hN (Q j) (hQ_orth j) r14
  have hr_14_11 : ∀ k : Fin 4, rA1_14 k < rA0_11 k := fun k =>
    orth_ray_ring_ord T hR hCyl arcChoice (by omega) hN (R' k) (hR'_orth k) (Fin.mk_lt_mk.mpr (by omega))
      (hr01_11 k) (hr1lt_11 k) (hr01_14 k) (hr1lt_14 k) (hrV_11 k) (hrV_14 k)
  have hq_14_11 : ∀ j : Fin 4, qA1_14 j < qA0_11 j := fun j =>
    orth_ray_ring_ord T hR hCyl arcChoice (by omega) hN (Q j) (hQ_orth j) (Fin.mk_lt_mk.mpr (by omega))
      (hq01_11 j) (hq1lt_11 j) (hq01_14 j) (hq1lt_14 j) (hqV_11 j) (hqV_14 j)
  have hq0lt : ∀ j : Fin 4, qA0_14 j < (Q j).verts.length := fun j => by
    have := hq01_14 j; have := hq1lt_14 j; omega
  let a : Fin 4 → ℕ := fun k => (R' k).verts[rA1_11 k]'(hr1lt_11 k)
  let b : Fin 4 → ℕ := fun j => (Q j).verts[qA0_14 j]'(hq0lt j)
  let rSeg : Fin 4 → Path := fun k =>
    pathSub (R' k) (rA0_14 k) (rA1_11 k) (by have := hr01_14 k; have := hr_14_11 k; have := hr01_11 k; omega)
      (hr1lt_11 k) (hR'_orth k).1.1.2.2.1
  let qSeg : Fin 4 → Path := fun j =>
    pathSub (Q j) (qA0_14 j) (qA1_11 j) (by have := hq01_14 j; have := hq_14_11 j; have := hq01_11 j; omega)
      (hq1lt_11 j) (hQ_orth j).1.1.2.2.1
  let rings4 : Fin 4 → Fin s := fun m => ⟨11 + m.1, by omega⟩
  let V_ann : Finset ℕ :=
    (Finset.univ.biUnion fun m : Fin 4 => (C (rings4 m)).verts.toFinset) ∪
    (Finset.univ.biUnion fun k : Fin 4 => (rSeg k).verts.toFinset) ∪
    (Finset.univ.biUnion fun j : Fin 4 => (qSeg j).verts.toFinset)
  let A_set : Finset ℕ := Finset.univ.image a
  let B_set : Finset ℕ := Finset.univ.image b
  have hV_ann_bounds : ∀ v ∈ V_ann,
      v ∈ CI14.verts ∧ v ∈ (O11.union (C r11).toSubgraph).verts := by
    intro v hv
    simp only [V_ann, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      List.mem_toFinset] at hv
    rcases hv with (⟨m, hvm⟩ | ⟨k, hvk⟩) | ⟨j, hvj⟩
    · have h1 : v ∈ CI14.verts := by
        by_cases hm3 : m.1 = 3
        · have heq : rings4 m = r14 := Fin.ext (by change 11 + m.1 = 14; omega)
          exact Or.inr (heq ▸ hvm)
        · have hlt : rings4 m < r14 := Fin.mk_lt_mk.mpr (by omega)
          have hdisj := (T.lemma_10_3_part1 hR hCyl arcChoice hN hlt).1
          have hv_lt := (hN.grounded (rings4 m)).1.2.2.2.2.1 v hvm
          have hio := (T.inner_outer_partition hR hCyl arcChoice
            (T.fullTrace_isCycle hR (hN.grounded r14) (hN.avoids_center r14)) (hN.separates r14)).2.2.2.1
          have hmem_io : v ∈ (T.innerSubgraph arcChoice (Γ r14)).verts ∪ O14.verts := by rw [hio]; exact hv_lt
          have hnotO : v ∉ O14.verts := fun hO => Set.disjoint_left.mp hdisj (Or.inr hvm) (Or.inl hO)
          exact Or.inl (hmem_io.resolve_right hnotO)
      have h2 : v ∈ (O11.union (C r11).toSubgraph).verts := by
        by_cases hm0 : m.1 = 0
        · have heq : rings4 m = r11 := Fin.ext (by change 11 + m.1 = 11; omega)
          exact Or.inr (heq ▸ hvm)
        · have hlt : r11 < rings4 m := Fin.mk_lt_mk.mpr (by omega)
          have hdisj := (T.lemma_10_3_part1 hR hCyl arcChoice hN hlt).1
          have hv_lt := (hN.grounded (rings4 m)).1.2.2.2.2.1 v hvm
          have hio := (T.inner_outer_partition hR hCyl arcChoice
            (T.fullTrace_isCycle hR (hN.grounded r11) (hN.avoids_center r11)) (hN.separates r11)).2.2.2.1
          have hmem_io : v ∈ (T.innerSubgraph arcChoice (Γ r11)).verts ∪ O11.verts := by rw [hio]; exact hv_lt
          have hnotI : v ∉ (T.innerSubgraph arcChoice (Γ r11)).verts := fun hI =>
            Set.disjoint_left.mp hdisj (Or.inl hI) (Or.inr hvm)
          exact Or.inl (hmem_io.resolve_left hnotI)
      exact ⟨h1, h2⟩
    · rcases (pathSub_verts_mem _ _ _ v).mp hvk with ⟨t, ht1, ht2, ht, rfl⟩
      refine ⟨?_, ?_⟩
      · by_cases hle : t ≤ rA1_14 k
        · exact Or.inr ((hrV_14 k ⟨t, ht⟩).mpr ⟨ht1, hle⟩)
        · exact Or.inl (hrsV_14 k t ht (by omega))
      · by_cases hle : t ≤ rA0_11 k
        · exact Or.inl (hrpV_11 k t hle)
        · exact Or.inr ((hrV_11 k ⟨t, ht⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩)
    · rcases (pathSub_verts_mem _ _ _ v).mp hvj with ⟨t, ht1, ht2, ht, rfl⟩
      refine ⟨?_, ?_⟩
      · by_cases hle : t ≤ qA1_14 j
        · exact Or.inr ((hqV_14 j ⟨t, ht⟩).mpr ⟨ht1, hle⟩)
        · exact Or.inl (hqsV_14 j t ht (by omega))
      · by_cases hle : t ≤ qA0_11 j
        · exact Or.inl (hqpV_11 j t hle)
        · exact Or.inr ((hqV_11 j ⟨t, ht⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩)
  have hpath_reach_ann : ∀ (X : Path), X.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
      ∀ (v₁ v₂ : ℕ), v₁ ∈ X.verts → v₂ ∈ X.verts →
      ∃ w : S.graph.adj.Walk v₁ v₂, ∀ z ∈ w.support, z ∈ X.verts := by
    intro X hXp v₁ v₂ hv₁ hv₂
    have hsub_walk : ∀ (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < X.verts.length),
        ∃ w : S.graph.adj.Walk (X.verts[lo]'(by omega)) (X.verts[hi]'hhi),
          ∀ z ∈ w.support, z ∈ X.verts := by
      intro lo hi hlo hhi
      induction hi with
      | zero =>
        have : lo = 0 := by omega
        subst this; exact ⟨.nil, fun z hz => by simp at hz; subst hz; exact List.getElem_mem _⟩
      | succ hi ih =>
        by_cases heq : lo = hi + 1
        · subst heq; exact ⟨.nil, fun z hz => by simp at hz; subst hz; exact List.getElem_mem _⟩
        · obtain ⟨w, hw⟩ := ih (by omega) (by omega)
          have he_lt : hi < X.edges.length := by have := hXp.2.2.1; omega
          obtain ⟨hm, _, hj⟩ := hXp.2.2.2.2 ⟨hi, he_lt⟩
          rw [List.getD_eq_getElem _ _ (by omega : hi < X.verts.length),
              List.getD_eq_getElem _ _ hhi] at hj
          have hne : X.verts[hi]'(by omega) ≠ X.verts[hi + 1]'hhi := fun h => by
            have := (hXp.2.1.getElem_inj_iff).mp h; omega
          have hadj : S.graph.adj.Adj (X.verts[hi]'(by omega)) (X.verts[hi + 1]'hhi) :=
            ⟨hne, S.graph.edge ⟨X.edges[hi]'he_lt, hm⟩, List.getElem_mem hm, hj⟩
          refine ⟨w.append (.cons hadj .nil), fun z hz => ?_⟩
          rcases mem_support_append hz with h | h
          · exact hw z h
          · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl <;> exact List.getElem_mem _
    rcases List.mem_iff_getElem.mp hv₁ with ⟨i₁, hi₁, rfl⟩
    rcases List.mem_iff_getElem.mp hv₂ with ⟨i₂, hi₂, rfl⟩
    by_cases hle : i₁ ≤ i₂
    · exact hsub_walk i₁ i₂ hle hi₂
    · obtain ⟨w, hw⟩ := hsub_walk i₂ i₁ (by omega) hi₁
      exact ⟨w.reverse, fun z hz => hw z (by rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz; exact hz)⟩
  have hcyc_reach : ∀ (Cy : Cycle), Cy.IsCycleIn S.graph →
      ∀ (v₁ v₂ : ℕ), v₁ ∈ Cy.verts → v₂ ∈ Cy.verts →
      ∃ w : S.graph.adj.Walk v₁ v₂, ∀ z ∈ w.support, z ∈ Cy.verts := by
    intro Cy hCy v₁ v₂ hv₁ hv₂
    rcases List.mem_iff_getElem.mp hv₁ with ⟨i₁, hi₁, rfl⟩
    rcases List.mem_iff_getElem.mp hv₂ with ⟨i₂, hi₂, rfl⟩
    let L := Cy.verts.length
    let d := (i₂ + L - i₁) % L
    have hd : d < L := Nat.mod_lt _ hCy.1
    obtain ⟨hA_p, hA_f, hA_l, hA_v, _⟩ := cycleArc_isPathIn hCy (p := i₁) (d := d) hd
    have h1 : (cycleArc Cy i₁ d hCy.1 hCy.2.1).first = Cy.verts[i₁]'hi₁ := by
      rw [hA_f]; congr 1; exact Nat.mod_eq_of_lt hi₁
    have h2 : (cycleArc Cy i₁ d hCy.1 hCy.2.1).last = Cy.verts[i₂]'hi₂ := by
      rw [hA_l]; congr 1
      dsimp only [d]; rw [Nat.add_mod_mod]
      have : i₁ + (i₂ + L - i₁) = i₂ + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi₂]
    obtain ⟨w, hw⟩ := hpath_reach_ann (cycleArc Cy i₁ d hCy.1 hCy.2.1) hA_p
      (Cy.verts[i₁]'hi₁) (Cy.verts[i₂]'hi₂) (h1 ▸ path_first_mem hA_p.1) (h2 ▸ path_last_mem hA_p.1)
    refine ⟨w, fun z hz => ?_⟩
    rcases (hA_v z).mp (hw z hz) with ⟨_, _, rfl⟩
    exact List.getElem_mem _
  have hsep4 : ∀ X : Finset ℕ, S.graph.IsSeparatorIn V_ann A_set B_set X → 4 ≤ X.card := by
    intro X hX
    by_contra hlt
    have hXlt : X.card < 4 := by omega
    have hex_k : ∃ k : Fin 4, ∀ v ∈ (rSeg k).verts, v ∉ X := by
      by_contra hall; push Not at hall
      choose f hf_v hf_X using hall
      have hinj : Function.Injective (fun k : Fin 4 => (⟨f k, hf_X k⟩ : X)) := by
        intro k₁ k₂ heq
        by_contra hne
        have hf1 : f k₁ ∈ (R' k₁).verts := by
          rcases (pathSub_verts_mem _ _ _ _).mp (hf_v k₁) with ⟨_, _, _, _, h⟩; exact h ▸ List.getElem_mem _
        have hf2 : f k₂ ∈ (R' k₂).verts := by
          rcases (pathSub_verts_mem _ _ _ _).mp (hf_v k₂) with ⟨_, _, _, _, h⟩; exact h ▸ List.getElem_mem _
        have hveq : f k₁ = f k₂ := congrArg Subtype.val heq
        exact Set.disjoint_left.mp (hR'_disj k₁ k₂ hne) hf1 (hveq ▸ hf2)
      have := Fintype.card_le_of_injective _ hinj; simp at this; omega
    have hex_j : ∃ j : Fin 4, ∀ v ∈ (qSeg j).verts, v ∉ X := by
      by_contra hall; push Not at hall
      choose f hf_v hf_X using hall
      have hinj : Function.Injective (fun j : Fin 4 => (⟨f j, hf_X j⟩ : X)) := by
        intro j₁ j₂ heq
        by_contra hne
        have hf1 : f j₁ ∈ (Q j₁).verts := by
          rcases (pathSub_verts_mem _ _ _ _).mp (hf_v j₁) with ⟨_, _, _, _, h⟩; exact h ▸ List.getElem_mem _
        have hf2 : f j₂ ∈ (Q j₂).verts := by
          rcases (pathSub_verts_mem _ _ _ _).mp (hf_v j₂) with ⟨_, _, _, _, h⟩; exact h ▸ List.getElem_mem _
        have hveq : f j₁ = f j₂ := congrArg Subtype.val heq
        exact Set.disjoint_left.mp (hQ_disj j₁ j₂ hne) hf1 (hveq ▸ hf2)
      have := Fintype.card_le_of_injective _ hinj; simp at this; omega
    have hex_m : ∃ m : Fin 4, ∀ v ∈ (C (rings4 m)).verts, v ∉ X := by
      by_contra hall; push Not at hall
      choose f hf_v hf_X using hall
      have hinj : Function.Injective (fun m : Fin 4 => (⟨f m, hf_X m⟩ : X)) := by
        intro m₁ m₂ heq
        by_contra hne
        have hne' : rings4 m₁ ≠ rings4 m₂ := fun h => hne (Fin.ext (by
          have := congrArg Fin.val h; dsimp [rings4] at this; omega))
        have hveq : f m₁ = f m₂ := congrArg Subtype.val heq
        exact Set.disjoint_left.mp (hN.disjoint _ _ hne') (hf_v m₁) (hveq ▸ hf_v m₂)
      have := Fintype.card_le_of_injective _ hinj; simp at this; omega
    obtain ⟨k₀, hk₀⟩ := hex_k
    obtain ⟨j₀, hj₀⟩ := hex_j
    obtain ⟨m₀, hm₀⟩ := hex_m
    have hr_hit : ∃ x, x ∈ (rSeg k₀).verts ∧ x ∈ (C (rings4 m₀)).verts := by
      obtain ⟨c0, c1, hc01, hc1lt, hcV, _, _, _, _⟩ :=
        orth_ray_decomp_ring T hR hCyl arcChoice (by omega) hN (R' k₀) (hR'_orth k₀) (rings4 m₀)
      have hge : rA0_14 k₀ ≤ c0 := by
        by_cases hm3 : m₀.1 = 3
        · have heq : rings4 m₀ = r14 := Fin.ext (by change 11 + m₀.1 = 14; omega)
          rw [heq] at hcV
          exact ((hrV_14 k₀ ⟨c0, by omega⟩).mp ((hcV ⟨c0, by omega⟩).mpr ⟨le_rfl, hc01⟩)).1
        · have := orth_ray_ring_ord T hR hCyl arcChoice (by omega) hN (R' k₀) (hR'_orth k₀)
            (Fin.mk_lt_mk.mpr (by omega))
            hc01 hc1lt (hr01_14 k₀) (hr1lt_14 k₀) hcV (hrV_14 k₀)
          have := hr01_14 k₀; omega
      have hle : c0 ≤ rA1_11 k₀ := by
        by_cases hm0 : m₀.1 = 0
        · have heq : rings4 m₀ = r11 := Fin.ext (by change 11 + m₀.1 = 11; omega)
          rw [heq] at hcV
          exact ((hrV_11 k₀ ⟨c0, by omega⟩).mp ((hcV ⟨c0, by omega⟩).mpr ⟨le_rfl, hc01⟩)).2
        · have := orth_ray_ring_ord T hR hCyl arcChoice (by omega) hN (R' k₀) (hR'_orth k₀)
            (Fin.mk_lt_mk.mpr (by omega))
            (hr01_11 k₀) (hr1lt_11 k₀) hc01 hc1lt (hrV_11 k₀) hcV
          have := hr01_11 k₀; omega
      exact ⟨(R' k₀).verts[c0]'(by omega),
        (pathSub_verts_mem _ _ _ _).mpr ⟨c0, hge, hle, by omega, rfl⟩,
        (hcV ⟨c0, by omega⟩).mpr ⟨le_rfl, hc01⟩⟩
    have hq_hit : ∃ y, y ∈ (qSeg j₀).verts ∧ y ∈ (C (rings4 m₀)).verts := by
      obtain ⟨c0, c1, hc01, hc1lt, hcV, _, _, _, _⟩ :=
        orth_ray_decomp_ring T hR hCyl arcChoice (by omega) hN (Q j₀) (hQ_orth j₀) (rings4 m₀)
      have hge : qA0_14 j₀ ≤ c0 := by
        by_cases hm3 : m₀.1 = 3
        · have heq : rings4 m₀ = r14 := Fin.ext (by change 11 + m₀.1 = 14; omega)
          rw [heq] at hcV
          exact ((hqV_14 j₀ ⟨c0, by omega⟩).mp ((hcV ⟨c0, by omega⟩).mpr ⟨le_rfl, hc01⟩)).1
        · have := orth_ray_ring_ord T hR hCyl arcChoice (by omega) hN (Q j₀) (hQ_orth j₀)
            (Fin.mk_lt_mk.mpr (by omega))
            hc01 hc1lt (hq01_14 j₀) (hq1lt_14 j₀) hcV (hqV_14 j₀)
          have := hq01_14 j₀; omega
      have hle : c0 ≤ qA1_11 j₀ := by
        by_cases hm0 : m₀.1 = 0
        · have heq : rings4 m₀ = r11 := Fin.ext (by change 11 + m₀.1 = 11; omega)
          rw [heq] at hcV
          exact ((hqV_11 j₀ ⟨c0, by omega⟩).mp ((hcV ⟨c0, by omega⟩).mpr ⟨le_rfl, hc01⟩)).2
        · have := orth_ray_ring_ord T hR hCyl arcChoice (by omega) hN (Q j₀) (hQ_orth j₀)
            (Fin.mk_lt_mk.mpr (by omega))
            (hq01_11 j₀) (hq1lt_11 j₀) hc01 hc1lt (hqV_11 j₀) hcV
          have := hq01_11 j₀; omega
      exact ⟨(Q j₀).verts[c0]'(by omega),
        (pathSub_verts_mem _ _ _ _).mpr ⟨c0, hge, hle, by omega, rfl⟩,
        (hcV ⟨c0, by omega⟩).mpr ⟨le_rfl, hc01⟩⟩
    obtain ⟨x, hxR, hxC⟩ := hr_hit
    obtain ⟨y, hyQ, hyC⟩ := hq_hit
    have ha_mem_rSeg : a k₀ ∈ (rSeg k₀).verts :=
      (pathSub_verts_mem _ _ _ _).mpr ⟨rA1_11 k₀, by have := hr01_14 k₀; have := hr_14_11 k₀; have := hr01_11 k₀; omega, le_rfl, hr1lt_11 k₀, rfl⟩
    have hb_mem_qSeg : b j₀ ∈ (qSeg j₀).verts :=
      (pathSub_verts_mem _ _ _ _).mpr ⟨qA0_14 j₀, le_rfl, by have := hq01_14 j₀; have := hq_14_11 j₀; have := hq01_11 j₀; omega, hq0lt j₀, rfl⟩
    obtain ⟨w₁, hw₁⟩ := hpath_reach_ann (rSeg k₀) (pathSub_isPathIn (hR'_orth k₀).1.1 _ _) (a k₀) x ha_mem_rSeg hxR
    obtain ⟨w₂, hw₂⟩ := hcyc_reach (C (rings4 m₀)) (hN.grounded (rings4 m₀)).1 x y hxC hyC
    obtain ⟨w₃, hw₃⟩ := hpath_reach_ann (qSeg j₀) (pathSub_isPathIn (hQ_orth j₀).1.1 _ _) y (b j₀) hyQ hb_mem_qSeg
    let w := (w₁.append w₂).append w₃
    have hw_V : ∀ z ∈ w.support, z ∈ V_ann := by
      intro z hz
      rcases mem_support_append hz with h12 | h3
      · rcases mem_support_append h12 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨k₀, Finset.mem_univ _, List.mem_toFinset.mpr (hw₁ z h1)⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨m₀, Finset.mem_univ _, List.mem_toFinset.mpr (hw₂ z h2)⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, List.mem_toFinset.mpr (hw₃ z h3)⟩)
    obtain ⟨z, hz_supp, hzX⟩ := (Graph.isSeparatorIn_iff_walk.mp hX).2
      (a k₀) (Finset.mem_image_of_mem a (Finset.mem_univ k₀))
      (b j₀) (Finset.mem_image_of_mem b (Finset.mem_univ j₀)) w hw_V
    rcases mem_support_append hz_supp with h12 | h3
    · rcases mem_support_append h12 with h1 | h2
      · exact hk₀ z (hw₁ z h1) hzX
      · exact hm₀ z (hw₂ z h2) hzX
    · exact hj₀ z (hw₃ z h3) hzX
  obtain ⟨L_xy, hL_V, hL_disj⟩ := Graph.exists_disjointPathsIn_of_separatorIn hsep4
  have hstart_ex : ∀ i : Fin 4, ∃ k : Fin 4, (L_xy i).start = a k := fun i => by
    rcases Finset.mem_image.mp (L_xy i).start_mem with ⟨k, _, hk⟩; exact ⟨k, hk.symm⟩
  have hfin_ex : ∀ i : Fin 4, ∃ j : Fin 4, (L_xy i).finish = b j := fun i => by
    rcases Finset.mem_image.mp (L_xy i).finish_mem with ⟨j, _, hj⟩; exact ⟨j, hj.symm⟩
  choose sIdx hsIdx using hstart_ex
  choose tIdx htIdx using hfin_ex
  have hsIdx_bij : Function.Bijective sIdx := by
    refine (Fintype.bijective_iff_injective_and_card sIdx).mpr ⟨fun i₁ i₂ heq => ?_, rfl⟩
    by_contra hne
    have hst : (L_xy i₁).start = (L_xy i₂).start := (hsIdx i₁).trans (heq ▸ (hsIdx i₂).symm)
    have hm2 : (L_xy i₁).start ∈ (L_xy i₂).walk.support := by rw [hst]; exact (L_xy i₂).walk.start_mem_support
    exact hL_disj i₁ i₂ hne (L_xy i₁).start (L_xy i₁).walk.start_mem_support hm2
  have htIdx_bij : Function.Bijective tIdx := by
    refine (Fintype.bijective_iff_injective_and_card tIdx).mpr ⟨fun i₁ i₂ heq => ?_, rfl⟩
    by_contra hne
    have hst : (L_xy i₁).finish = (L_xy i₂).finish := (htIdx i₁).trans (heq ▸ (htIdx i₂).symm)
    have hm2 : (L_xy i₁).finish ∈ (L_xy i₂).walk.support := by rw [hst]; exact (L_xy i₂).walk.end_mem_support
    exact hL_disj i₁ i₂ hne (L_xy i₁).finish (L_xy i₁).walk.end_mem_support hm2
  let eS : Equiv.Perm (Fin 4) := Equiv.ofBijective sIdx hsIdx_bij
  let eT : Equiv.Perm (Fin 4) := Equiv.ofBijective tIdx htIdx_bij
  let π : Equiv.Perm (Fin 4) := eS.symm.trans eT
  have hL_path_ex : ∀ k : Fin 4, ∃ L : Path,
      L.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      L.first = a k ∧ L.last = b (π k) ∧
      (∀ v ∈ L.verts, v ∈ V_ann) ∧
      L.verts = (L_xy (eS.symm k)).walk.support := by
    intro k
    have hV_lt : ∀ w ∈ (L_xy (eS.symm k)).walk.support, w ∈ ({v : ℕ | v < S.graph.n} : Set ℕ) := fun w hw => by
      have hb_w := hV_ann_bounds w (hL_V (eS.symm k) w hw)
      rcases hb_w.1 with hI | hC
      · exact (T.inner_outer_partition hR hCyl arcChoice
          (T.fullTrace_isCycle hR (hN.grounded r14) (hN.avoids_center r14)) (hN.separates r14)).1.1 w hI
      · exact (hN.grounded r14).1.2.2.2.2.1 w hC
    obtain ⟨L, hLp, hLv, hLf, hLl⟩ := walk_to_path (L_xy (eS.symm k)).walk (L_xy (eS.symm k)).isPath hV_lt
    refine ⟨L, hLp, ?_, ?_, fun v hv => hL_V _ v (hLv ▸ hv), hLv⟩
    · rw [hLf, hsIdx (eS.symm k)]; exact congrArg a (eS.apply_symm_apply k)
    · rw [hLl, htIdx (eS.symm k)]; rfl
  choose L hLp hLf hLl hLV hLsupp using hL_path_ex
  refine ⟨rA1_11, qA0_14, hr1lt_11, hq0lt, π, L, fun k => ?_, fun j => ?_, hLp, hLf, hLl,
    fun k v hv => hV_ann_bounds v (hLV k v hv), fun k₁ k₂ hne v hv1 hv2 => ?_⟩
  · refine ⟨(hrV_11 k ⟨rA1_11 k, hr1lt_11 k⟩).mpr ⟨hr01_11 k, le_rfl⟩, hrsV_11 k, fun t ht hgt hmem => ?_⟩
    rcases hmem with hO | hC
    · exact hrnotO_11 k t ht hgt hO
    · have := ((hrV_11 k ⟨t, ht⟩).mp hC).2; dsimp at this; omega
  · refine ⟨(hqV_14 j ⟨qA0_14 j, hq0lt j⟩).mpr ⟨le_rfl, hq01_14 j⟩, hqpV_14 j, fun t ht hCI => ?_,
      by have := hq01_14 j; have := hq_14_11 j; have := hq01_11 j; have := hq1lt_11 j; omega⟩
    rcases hCI with hI | hC
    · exact hqnotI_14 j t ht hI
    · have := ((hqV_14 j ⟨t, by have := hq0lt j; omega⟩).mp hC).1; dsimp at this; omega
  · rw [hLsupp k₁] at hv1; rw [hLsupp k₂] at hv2
    exact hL_disj (eS.symm k₁) (eS.symm k₂) (eS.symm.injective.ne hne) v hv1 hv2

/-- Steps 4–5 of `[GSW, Lemma 3.5]`: assemble the 4 pairwise vertex-disjoint proper connector
paths `M k` from `(Q (π k)).first` to `u k ∈ C r10`, avoiding `R.center`, and prove via
`[KTW, Lemma 4.4]` that `π` preserves opposite pairs. -/
private lemma reroute_connectors_and_rigidity {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 16 ≤ s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (R' Q : Fin 4 → Path)
    (hR'_orth : ∀ k : Fin 4, T.IsOrthogonal arcChoice (by omega)
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R' k))
    (hR'_disj : ∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → Disjoint {v | v ∈ (R' k₁).verts} {v | v ∈ (R' k₂).verts})
    (hR'_cyc : CyclicSublist (List.ofFn fun k : Fin 4 => (R' k).first) S.sites)
    (hQ_orth : ∀ j : Fin 4, T.IsOrthogonal arcChoice (by omega)
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (Q j))
    (hQ_disj : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ → Disjoint {v | v ∈ (Q j₁).verts} {v | v ∈ (Q j₂).verts})
    (hQ_cyc : CyclicSublist (List.ofFn fun j : Fin 4 => (Q j).first) S.sites)
    (rA0_10 rA1_11 qA0_14 : Fin 4 → ℕ)
    (hr0lt : ∀ k, rA0_10 k < (R' k).verts.length)
    (hr1lt : ∀ k, rA1_11 k < (R' k).verts.length)
    (hq0lt : ∀ j, qA0_14 j < (Q j).verts.length)
    (hr10_props : ∀ k : Fin 4,
      ((R' k).verts[rA0_10 k]'(hr0lt k)) ∈ (C ⟨10, by omega⟩).verts ∧
      (∀ t (ht : t ≤ rA0_10 k), (R' k).verts[t]'(by have := hr0lt k; omega) ∈
        (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨10, by omega⟩) (hN.avoids_center ⟨10, by omega⟩))).verts) ∧
      (∀ t (ht : t < rA0_10 k), (R' k).verts[t]'(by have := hr0lt k; omega) ∉
        (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨10, by omega⟩) (hN.avoids_center ⟨10, by omega⟩)) (C ⟨10, by omega⟩)).verts))
    (hr11_props : ∀ k : Fin 4,
      (R' k).verts[rA1_11 k]'(hr1lt k) ∈ (C ⟨11, by omega⟩).verts ∧
      (∀ t (ht : t < (R' k).verts.length), rA1_11 k ≤ t → (R' k).verts[t]'ht ∈
        (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨11, by omega⟩) (hN.avoids_center ⟨11, by omega⟩))).verts) ∧
      (∀ t (ht : t < (R' k).verts.length), rA1_11 k < t → (R' k).verts[t]'ht ∉
        ((T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨11, by omega⟩) (hN.avoids_center ⟨11, by omega⟩))).union (C ⟨11, by omega⟩).toSubgraph).verts))
    (hq14_props : ∀ j : Fin 4,
      (Q j).verts[qA0_14 j]'(hq0lt j) ∈ (C ⟨14, by omega⟩).verts ∧
      (∀ t (ht : t ≤ qA0_14 j), (Q j).verts[t]'(by have := hq0lt j; omega) ∈
        (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨14, by omega⟩) (hN.avoids_center ⟨14, by omega⟩))).verts) ∧
      (∀ t (ht : t < qA0_14 j), (Q j).verts[t]'(by have := hq0lt j; omega) ∉
        (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨14, by omega⟩) (hN.avoids_center ⟨14, by omega⟩)) (C ⟨14, by omega⟩)).verts) ∧
      qA0_14 j < (Q j).verts.length - 1)
    (π : Equiv.Perm (Fin 4)) (L : Fin 4 → Path)
    (hLp : ∀ k, (L k).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hLf : ∀ k, (L k).first = (R' k).verts[rA1_11 k]'(hr1lt k))
    (hLl : ∀ k, (L k).last = (Q (π k)).verts[qA0_14 (π k)]'(hq0lt (π k)))
    (hL_bounds : ∀ k, ∀ v ∈ (L k).verts,
      v ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨14, by omega⟩) (hN.avoids_center ⟨14, by omega⟩)) (C ⟨14, by omega⟩)).verts ∧
      v ∈ ((T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨11, by omega⟩) (hN.avoids_center ⟨11, by omega⟩))).union (C ⟨11, by omega⟩).toSubgraph).verts)
    (hL_disj' : ∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → ∀ v, v ∈ (L k₁).verts → v ∉ (L k₂).verts) :
    let r10 : Fin s := ⟨10, by omega⟩
    let r14 : Fin s := ⟨14, by omega⟩
    let CI10 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r10) (hN.avoids_center r10)) (C r10)
    let CI14 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r14) (hN.avoids_center r14)) (C r14)
    ∃ (M M_in : Fin 4 → Path),
      (∀ k : Fin 4,
        (M k).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
        (M k).first = (Q (π k)).first ∧
        (M k).last = (R' k).verts[rA0_10 k]'(hr0lt k) ∧
        (∀ v ∈ (M k).verts, v ∈ S.sites → v = (Q (π k)).first) ∧
        (∀ v ∈ (M k).verts, v ∈ CI10.verts → v = (R' k).verts[rA0_10 k]'(hr0lt k))) ∧
      (∀ k : Fin 4,
        (M_in k).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
        (M_in k).first = (Q (π k)).verts[qA0_14 (π k)]'(hq0lt (π k)) ∧
        (M_in k).last = (R' k).verts[rA0_10 k]'(hr0lt k) ∧
        (∀ v ∈ (M_in k).verts, v ∈ CI14.verts) ∧
        (∀ v ∈ (M_in k).verts, v ∈ CI10.verts → v = (R' k).verts[rA0_10 k]'(hr0lt k))) ∧
      (∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → ∀ v, v ∈ (M k₁).verts → v ∉ (M k₂).verts) ∧
      (∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → ∀ v, v ∈ (M_in k₁).verts → v ∉ (M_in k₂).verts) ∧
      ((π 0 = 0 ∧ π 2 = 2) ∨ (π 0 = 2 ∧ π 2 = 0) ∨ (π 0 = 1 ∧ π 2 = 3) ∨ (π 0 = 3 ∧ π 2 = 1)) := by
  classical
  intro r10 r14 CI10 CI14
  let r11 : Fin s := ⟨11, by omega⟩
  let r15 : Fin s := ⟨15, by omega⟩
  let Γ := fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)
  let I10 := T.innerSubgraph arcChoice (Γ r10)
  let O10 := T.outerSubgraph arcChoice (Γ r10)
  let O11 := T.outerSubgraph arcChoice (Γ r11)
  let CI11 := T.closedInnerSubgraph arcChoice (Γ r11) (C r11)
  let O14 := T.outerSubgraph arcChoice (Γ r14)
  let u : Fin 4 → ℕ := fun k => (R' k).verts[rA0_10 k]'(hr0lt k)
  let a : Fin 4 → ℕ := fun k => (R' k).verts[rA1_11 k]'(hr1lt k)
  let b : Fin 4 → ℕ := fun j => (Q j).verts[qA0_14 j]'(hq0lt j)
  have hdisj_10_11 := (T.lemma_10_3_part1 hR hCyl arcChoice hN (show r10 < r11 from Fin.mk_lt_mk.mpr (by omega))).1
  have hdisj_11_14 := (T.lemma_10_3_part1 hR hCyl arcChoice hN (show r11 < r14 from Fin.mk_lt_mk.mpr (by omega))).1
  have hdisj_14_15 := (T.lemma_10_3_part1 hR hCyl arcChoice hN (show r14 < r15 from Fin.mk_lt_mk.mpr (by omega))).1
  have hr_11_10 : ∀ k : Fin 4, rA1_11 k < rA0_10 k := by
    intro k
    obtain ⟨c0, c1, hc01, hc1lt, hcV, _, _, _, _⟩ :=
      orth_ray_decomp_ring T hR hCyl arcChoice (by omega) hN (R' k) (hR'_orth k) r10
    obtain ⟨d0, d1, hd01, hd1lt, hdV, _, _, _, _⟩ :=
      orth_ray_decomp_ring T hR hCyl arcChoice (by omega) hN (R' k) (hR'_orth k) r11
    have hord := orth_ray_ring_ord T hR hCyl arcChoice (by omega) hN (R' k) (hR'_orth k)
      (show r10 < r11 from Fin.mk_lt_mk.mpr (by omega)) hc01 hc1lt hd01 hd1lt hcV hdV
    have hc0_le : c0 ≤ rA0_10 k := ((hcV ⟨rA0_10 k, hr0lt k⟩).mp (hr10_props k).1).1
    have hd1_ge : rA1_11 k ≤ d1 := ((hdV ⟨rA1_11 k, hr1lt k⟩).mp (hr11_props k).1).2
    omega
  let Qpref : Fin 4 → Path := fun j =>
    pathSub (Q j) 0 (qA0_14 j) (Nat.zero_le _) (hq0lt j) (hQ_orth j).1.1.2.2.1
  let Rconn : Fin 4 → Path := fun k =>
    pathSub (R' k) (rA1_11 k) (rA0_10 k) (le_of_lt (hr_11_10 k)) (hr0lt k) (hR'_orth k).1.1.2.2.1
  let M : Fin 4 → Path := fun k =>
    pathSplice (pathSplice (Qpref (π k)) (pathRev (L k))) (Rconn k)
  have hQpref_out_CI14 : ∀ j v, v ∈ (Qpref j).verts → v ∈ CI14.verts → v = b j := by
    intro j v hv hvCI
    rcases (pathSub_verts_mem _ _ _ v).mp hv with ⟨t, _, ht2, _, rfl⟩
    by_cases hlt : t < qA0_14 j
    · exact ((hq14_props j).2.2.1 t hlt hvCI).elim
    · have : t = qA0_14 j := by omega
      subst this; rfl
  have hRconn_out_O11 : ∀ k v, v ∈ (Rconn k).verts → v ∈ (O11.union (C r11).toSubgraph).verts → v = a k := by
    intro k v hv hvO
    rcases (pathSub_verts_mem _ _ _ v).mp hv with ⟨t, ht1, _, ht, rfl⟩
    by_cases hgt : rA1_11 k < t
    · exact ((hr11_props k).2.2 t ht hgt hvO).elim
    · have : t = rA1_11 k := by omega
      subst this; rfl
  have hRconn_out_CI10 : ∀ k v, v ∈ (Rconn k).verts → v ∈ CI10.verts → v = u k := by
    intro k v hv hvCI
    rcases (pathSub_verts_mem _ _ _ v).mp hv with ⟨t, _, ht2, _, rfl⟩
    by_cases hlt : t < rA0_10 k
    · exact ((hr10_props k).2.2 t hlt hvCI).elim
    · have : t = rA0_10 k := by omega
      subst this; rfl
  have hRconn_in_CI11 : ∀ k v, v ∈ (Rconn k).verts → v ∈ CI11.verts := by
    intro k v hv
    rcases (pathSub_verts_mem _ _ _ v).mp hv with ⟨t, ht1, _, ht, rfl⟩
    exact Or.inl ((hr11_props k).2.1 t ht ht1)
  have hQpref_in_O14 : ∀ j v, v ∈ (Qpref j).verts → v ∈ (O14.union (C r14).toSubgraph).verts := by
    intro j v hv
    rcases (pathSub_verts_mem _ _ _ v).mp hv with ⟨t, _, ht2, _, rfl⟩
    exact Or.inl ((hq14_props j).2.1 t ht2)
  have hM_props : ∀ k : Fin 4,
      (M k).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      (M k).first = (Q (π k)).first ∧ (M k).last = u k ∧
      (∀ v, v ∈ (M k).verts ↔ v ∈ (Qpref (π k)).verts ∨ v ∈ (L k).verts ∨ v ∈ (Rconn k).verts) ∧
      (∀ v ∈ (M k).verts, v ∈ S.sites → v = (Q (π k)).first) ∧
      (∀ v ∈ (M k).verts, v ∈ CI10.verts → v = u k) ∧
      (∀ e ∈ (M k).edges, e ∉ (R.cells[R.center]'hCyl.1).edges) := by
    intro k
    have hQp_p := pathSub_isPathIn (hQ_orth (π k)).1.1 (Nat.zero_le _) (hq0lt (π k))
    have hLr_p := pathRev_isPathIn (hLp k)
    have hRc_p := pathSub_isPathIn (hR'_orth k).1.1 (le_of_lt (hr_11_10 k)) (hr0lt k)
    have hQp_f : (Qpref (π k)).first = (Q (π k)).first :=
      (pathSub_first _ _ _).trans (path_verts_zero (hQ_orth (π k)).1.1.1)
    have hQp_l : (Qpref (π k)).last = b (π k) := pathSub_last _ _ _
    have hLr_f : (pathRev (L k)).first = b (π k) := (pathRev_first (hLp k).1).trans (hLl k)
    have hLr_l : (pathRev (L k)).last = a k := (pathRev_last (hLp k).1).trans (hLf k)
    have hRc_f : (Rconn k).first = a k := pathSub_first _ _ _
    have hRc_l : (Rconn k).last = u k := pathSub_last _ _ _
    have hQL_p : (pathSplice (Qpref (π k)) (pathRev (L k))).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      pathSplice_isPathIn hQp_p hLr_p (hQp_l.trans hLr_f.symm) fun v hv1 hv2 =>
        (hQpref_out_CI14 (π k) v hv1 (hL_bounds k v ((pathRev_mem_verts v).mp hv2)).1).trans hQp_l.symm
    have hQL_l : (pathSplice (Qpref (π k)) (pathRev (L k))).last = a k :=
      (pathSplice_last hQp_p.1 hLr_p.1 (hQp_l.trans hLr_f.symm)).trans hLr_l
    have hM_p : (M k).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      pathSplice_isPathIn hQL_p hRc_p (hQL_l.trans hRc_f.symm) fun v hv1 hv2 => by
        rcases (pathSplice_verts_mem hQp_p.1 hLr_p.1 (hQp_l.trans hLr_f.symm) v).mp hv1 with hq | hl
        · exact (Set.disjoint_left.mp hdisj_11_14 (hRconn_in_CI11 k v hv2) (hQpref_in_O14 (π k) v hq)).elim
        · exact (hRconn_out_O11 k v hv2 (hL_bounds k v ((pathRev_mem_verts v).mp hl)).2).trans hQL_l.symm
    have hM_v : ∀ v, v ∈ (M k).verts ↔ v ∈ (Qpref (π k)).verts ∨ v ∈ (L k).verts ∨ v ∈ (Rconn k).verts := by
      intro v
      rw [pathSplice_verts_mem hQL_p.1 hRc_p.1 (hQL_l.trans hRc_f.symm),
          pathSplice_verts_mem hQp_p.1 hLr_p.1 (hQp_l.trans hLr_f.symm), pathRev_mem_verts]
      tauto
    have hnot_site_CI14 : ∀ v ∈ CI14.verts, v ∉ S.sites := fun v hv hvS =>
      Set.disjoint_left.mp hdisj_14_15 hv
        (Or.inl ((T.inner_outer_partition hR hCyl arcChoice
          (T.fullTrace_isCycle hR (hN.grounded r15) (hN.avoids_center r15)) (hN.separates r15)).2.2.2.2.2.2.1 v hvS))
    have hnot_site_CI11 : ∀ v ∈ CI11.verts, v ∉ S.sites := fun v hv hvS =>
      Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (Fin.mk_lt_mk.mpr (by omega : 11 < 15))).1 hv
        (Or.inl ((T.inner_outer_partition hR hCyl arcChoice
          (T.fullTrace_isCycle hR (hN.grounded r15) (hN.avoids_center r15)) (hN.separates r15)).2.2.2.2.2.2.1 v hvS))
    refine ⟨hM_p, (pathSplice_first hQL_p.1).trans ((pathSplice_first hQp_p.1).trans hQp_f),
      (pathSplice_last hQL_p.1 hRc_p.1 (hQL_l.trans hRc_f.symm)).trans hRc_l, hM_v, ?_, ?_, ?_⟩
    · intro v hv hvS
      rcases (hM_v v).mp hv with hq | hl | hr
      · rcases (pathSub_verts_mem _ _ _ v).mp hq with ⟨t, _, ht2, ht, rfl⟩
        by_cases ht0 : t = 0
        · subst ht0; exact path_verts_zero (hQ_orth (π k)).1.1.1
        · exfalso
          have ht_last : t < (Q (π k)).verts.length - 1 := by have := (hq14_props (π k)).2.2.2; omega
          have hin : (Q (π k)).verts[t]'ht ∈ (Q (π k)).inner := by
            rw [mem_path_inner_iff (hQ_orth (π k)).1.1.1 (hQ_orth (π k)).1.1.2.1]
            refine ⟨List.getElem_mem ht, ?_, ?_⟩
            · intro h; rw [← path_verts_zero (hQ_orth (π k)).1.1.1] at h
              have := ((hQ_orth (π k)).1.1.2.1.getElem_inj_iff).mp h; omega
            · intro h; rw [← path_verts_last (hQ_orth (π k)).1.1.1] at h
              have := ((hQ_orth (π k)).1.1.2.1.getElem_inj_iff).mp h; omega
          exact (hQ_orth (π k)).1.2.2.2 _ hin hvS
      · exact (hnot_site_CI14 v (hL_bounds k v hl).1 hvS).elim
      · exact (hnot_site_CI11 v (hRconn_in_CI11 k v hr) hvS).elim
    · intro v hv hvCI
      rcases (hM_v v).mp hv with hq | hl | hr
      · exact (Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (Fin.mk_lt_mk.mpr (by omega : 10 < 14))).1
          hvCI (hQpref_in_O14 (π k) v hq)).elim
      · exact (Set.disjoint_left.mp hdisj_10_11 hvCI (hL_bounds k v hl).2).elim
      · exact hRconn_out_CI10 k v hr hvCI
    · intro e he heC
      have hcent_V := (T.inner_outer_partition hR hCyl arcChoice
        (T.fullTrace_isCycle hR (hN.grounded r10) (hN.avoids_center r10)) (hN.separates r10)).2.2.2.2.2.2.2.1
      have hcent_E := (T.inner_outer_partition hR hCyl arcChoice
        (T.fullTrace_isCycle hR (hN.grounded r10) (hN.avoids_center r10)) (hN.separates r10)).2.2.2.2.2.2.2.2
      have hE_disj := (T.inner_outer_partition hR hCyl arcChoice
        (T.fullTrace_isCycle hR (hN.grounded r10) (hN.avoids_center r10)) (hN.separates r10)).2.2.2.2.1
      have heI10 : e ∈ I10.edges := hcent_E e heC
      obtain ⟨hm_e, h1_c, _⟩ := hR.edge_ends_in_cell (List.getElem_mem hCyl.1) heC
      have h1_I10 : (S.graph.edge ⟨e, hm_e⟩).1 ∈ CI10.verts := Or.inl (hcent_V _ h1_c)
      rw [pathSplice_edges_mem, pathSplice_edges_mem, pathRev_mem_edges] at he
      rcases he with (hq | hl) | hr
      · rcases (pathSub_edges_mem _ _ _ e).mp hq with ⟨t, _, ht2, hte, rfl⟩
        obtain ⟨hm', _, hjoin⟩ := (hQ_orth (π k)).1.1.2.2.2.2 ⟨t, hte⟩
        have h1_in_Qp : (S.graph.edge ⟨(Q (π k)).edges[t]'hte, hm_e⟩).1 ∈ (Qpref (π k)).verts := by
          have hlenQ := (hQ_orth (π k)).1.1.2.2.1
          change Joins (S.graph.edge ⟨(Q (π k)).edges[t]'hte, hm_e⟩)
            ((Q (π k)).verts.getD t 0) ((Q (π k)).verts.getD (t + 1) 0) at hjoin
          rw [List.getD_eq_getElem _ _ (by omega : t < (Q (π k)).verts.length),
              List.getD_eq_getElem _ _ (by omega : t + 1 < (Q (π k)).verts.length)] at hjoin
          rcases hjoin with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (pathSub_verts_mem _ _ _ _).mpr ⟨t, Nat.zero_le _, by omega, by omega, h1.symm⟩
          · exact (pathSub_verts_mem _ _ _ _).mpr ⟨t + 1, Nat.zero_le _, by omega, by omega, h1.symm⟩
        exact Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (Fin.mk_lt_mk.mpr (by omega : 10 < 14))).1
          h1_I10 (hQpref_in_O14 (π k) _ h1_in_Qp)
      · rcases List.mem_iff_getElem.mp hl with ⟨t, hte, rfl⟩
        obtain ⟨hm', _, hjoin⟩ := (hLp k).2.2.2.2 ⟨t, hte⟩
        have h1_in_L : (S.graph.edge ⟨(L k).edges[t]'hte, hm_e⟩).1 ∈ (L k).verts := by
          have hlenL := (hLp k).2.2.1
          change Joins (S.graph.edge ⟨(L k).edges[t]'hte, hm_e⟩)
            ((L k).verts.getD t 0) ((L k).verts.getD (t + 1) 0) at hjoin
          rw [List.getD_eq_getElem _ _ (by omega : t < (L k).verts.length),
              List.getD_eq_getElem _ _ (by omega : t + 1 < (L k).verts.length)] at hjoin
          rcases hjoin with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1 ▸ List.getElem_mem _
          · exact h1 ▸ List.getElem_mem _
        exact Set.disjoint_left.mp hdisj_10_11 h1_I10 (hL_bounds k _ h1_in_L).2
      · rcases (pathSub_edges_mem _ _ _ e).mp hr with ⟨t, _, ht2, hte, rfl⟩
        have hlast10 : (R' k).last ∈ I10.verts :=
          (hN.fullTrace_inner_mono arcChoice (show (⟨0, by omega⟩ : Fin s) ≤ r10 from Nat.zero_le _)).1
            (hR'_orth k).1.2.2.1
        obtain ⟨b0, b1, hb01, hb1lt, hbV, _, _, hprefE, _, _, _, _, _, _⟩ :=
          T.orthogonal_ray_decomp hR hCyl arcChoice
            (T.fullTrace_isCycle hR (hN.grounded r10) (hN.avoids_center r10)) (hN.separates r10)
            (T.trackNodes_fullTrace_subset hR (hN.grounded r10) (hN.avoids_center r10))
            (hR'_orth k).1.1 (hR'_orth k).1.2.1 hlast10 ((hR'_orth k).2 r10)
        have hb0_eq : b0 = rA0_10 k := by
          have h1 : b0 ≤ rA0_10 k := ((hbV ⟨rA0_10 k, hr0lt k⟩).mp (hr10_props k).1).1
          have h2 : rA0_10 k ≤ b0 := by
            by_contra hlt
            exact (hr10_props k).2.2 b0 (by omega) (Or.inr ((hbV ⟨b0, by omega⟩).mpr ⟨le_rfl, hb01⟩))
          omega
        have heO10 : (R' k).edges[t]'hte ∈ O10.edges := hprefE t (by omega)
        exact Set.disjoint_left.mp hE_disj heI10 heO10
  have hM_disj : ∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → ∀ v, v ∈ (M k₁).verts → v ∉ (M k₂).verts := by
    intro k₁ k₂ hne v hv1 hv2
    rcases ((hM_props k₁).2.2.2.1 v).mp hv1 with hq1 | hl1 | hr1 <;>
    rcases ((hM_props k₂).2.2.2.1 v).mp hv2 with hq2 | hl2 | hr2
    · rcases (pathSub_verts_mem _ _ _ v).mp hq1 with ⟨_, _, _, _, rfl⟩
      rcases (pathSub_verts_mem _ _ _ _).mp hq2 with ⟨_, _, _, _, h⟩
      exact Set.disjoint_left.mp (hQ_disj (π k₁) (π k₂) (π.injective.ne hne))
        (List.getElem_mem _) (h ▸ List.getElem_mem _)
    · have hv_eq : v = (L k₁).last := (hQpref_out_CI14 (π k₁) v hq1 (hL_bounds k₂ v hl2).1).trans (hLl k₁).symm
      exact hL_disj' k₁ k₂ hne v (hv_eq ▸ path_last_mem (hLp k₁).1) hl2
    · exact Set.disjoint_left.mp hdisj_11_14 (hRconn_in_CI11 k₂ v hr2) (hQpref_in_O14 (π k₁) v hq1)
    · have hv_eq : v = (L k₂).last := (hQpref_out_CI14 (π k₂) v hq2 (hL_bounds k₁ v hl1).1).trans (hLl k₂).symm
      exact hL_disj' k₁ k₂ hne v hl1 (hv_eq ▸ path_last_mem (hLp k₂).1)
    · exact hL_disj' k₁ k₂ hne v hl1 hl2
    · have hv_eq : v = (L k₂).first := (hRconn_out_O11 k₂ v hr2 (hL_bounds k₁ v hl1).2).trans (hLf k₂).symm
      exact hL_disj' k₁ k₂ hne v hl1 (hv_eq ▸ path_first_mem (hLp k₂).1)
    · exact Set.disjoint_left.mp hdisj_11_14 (hRconn_in_CI11 k₁ v hr1) (hQpref_in_O14 (π k₂) v hq2)
    · have hv_eq : v = (L k₁).first := (hRconn_out_O11 k₁ v hr1 (hL_bounds k₂ v hl2).2).trans (hLf k₁).symm
      exact hL_disj' k₁ k₂ hne v (hv_eq ▸ path_first_mem (hLp k₁).1) hl2
    · rcases (pathSub_verts_mem _ _ _ v).mp hr1 with ⟨_, _, _, _, rfl⟩
      rcases (pathSub_verts_mem _ _ _ _).mp hr2 with ⟨_, _, _, _, h⟩
      exact Set.disjoint_left.mp (hR'_disj k₁ k₂ hne) (List.getElem_mem _) (h ▸ List.getElem_mem _)
  have hu_cyc : CyclicSublist (List.ofFn u) (T.orientedCycle hR (hN.grounded r10) (hN.avoids_center r10)).verts :=
    (T.lemma_10_3_part2_order hR hCyl hS.2.1 arcChoice (by omega) hN (by omega)
      R' hR'_orth hR'_disj hR'_cyc r10).2 u (fun k => ⟨List.getElem_mem _, (hr10_props k).1⟩)
  have hC10_cyc := T.orientedCycle_isCycleIn hR (hN.grounded r10) (hN.avoids_center r10)
  obtain ⟨⟨Arc01, Arc23, hA01_p, hA23_p, hA01_f, hA01_l, hA23_f, hA23_l, hA0123_d,
      hA01_v, hA23_v, hA01_e, hA23_e⟩,
    ⟨Arc12, Arc30, hA12_p, hA30_p, hA12_f, hA12_l, hA30_f, hA30_l, hA1230_d,
      hA12_v, hA30_v, hA12_e, hA30_e⟩⟩ := cycle_two_disjoint_arcs hC10_cyc u hu_cyc
  have hC10_verts_sub : ∀ v ∈ (T.orientedCycle hR (hN.grounded r10) (hN.avoids_center r10)).verts,
      v ∈ CI10.verts := by
    intro v hv
    have hmem : v ∈ (C r10).verts := by
      rw [T.orientedCycle_verts] at hv
      unfold TracedMap.orientedVerts at hv
      split_ifs at hv
      · exact hv
      · exact List.mem_reverse.mp hv
    exact Or.inr hmem
  have hC10_edges_av : ∀ e ∈ (T.orientedCycle hR (hN.grounded r10) (hN.avoids_center r10)).edges,
      e ∉ (R.cells[R.center]'hCyl.1).edges := by
    intro e he
    rw [T.mem_orientedCycle_edges_iff] at he
    exact hN.avoids_center r10 hCyl.1 e he
  have hno_cross_arc : ∀ (i₁ i₂ i₃ i₄ : Fin 4)
      (hne12 : i₁ ≠ i₂) (hne13 : i₁ ≠ i₃) (hne14 : i₁ ≠ i₄)
      (hne23 : i₂ ≠ i₃) (hne24 : i₂ ≠ i₄) (hne34 : i₃ ≠ i₄)
      (ArcA ArcB : Path),
      ArcA.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
      ArcB.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
      ArcA.first = u i₁ → ArcA.last = u i₂ → ArcB.first = u i₃ → ArcB.last = u i₄ →
      (∀ v, v ∈ ArcA.verts → v ∉ ArcB.verts) →
      (∀ v ∈ ArcA.verts, v ∈ CI10.verts) → (∀ v ∈ ArcB.verts, v ∈ CI10.verts) →
      (∀ e ∈ ArcA.edges, e ∉ (R.cells[R.center]'hCyl.1).edges) →
      (∀ e ∈ ArcB.edges, e ∉ (R.cells[R.center]'hCyl.1).edges) →
      ¬ Crosses [0, 1, 2, 3] (π i₁).1 (π i₂).1 (π i₃).1 (π i₄).1 := by
    intro i₁ i₂ i₃ i₄ hne12 hne13 hne14 hne23 hne24 hne34 ArcA ArcB
      hAAp hABp hAAf hAAl hABf hABl hABd hAAv hABv hAAe hABe hcr4
    have hbuild_one : ∀ (k₁ k₂ : Fin 4) (hkne : k₁ ≠ k₂) (Arc : Path),
        Arc.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
        Arc.first = u k₁ → Arc.last = u k₂ →
        (∀ v ∈ Arc.verts, v ∈ CI10.verts) →
        (∀ e ∈ Arc.edges, e ∉ (R.cells[R.center]'hCyl.1).edges) →
        let Z := pathSplice (pathSplice (M k₁) Arc) (pathRev (M k₂))
        Z.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
        (∀ v ∈ Z.inner, v ∉ S.sites) ∧
        Z.first = (Q (π k₁)).first ∧ Z.last = (Q (π k₂)).first ∧
        (∀ v, v ∈ Z.verts ↔ v ∈ (M k₁).verts ∨ v ∈ Arc.verts ∨ v ∈ (M k₂).verts) ∧
        (∀ e ∈ Z.edges, e ∉ (R.cells[R.center]'hCyl.1).edges) := by
      intro k₁ k₂ hkne Arc hAp hAf hAl hAv hAe Z
      have hM1 := hM_props k₁
      have hM2 := hM_props k₂
      have hMA : (pathSplice (M k₁) Arc).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
        pathSplice_isPathIn hM1.1 hAp (hM1.2.2.1.trans hAf.symm) fun v hv1 hv2 =>
          (hM1.2.2.2.2.2.1 v hv1 (hAv v hv2)).trans hM1.2.2.1.symm
      have hMA_l : (pathSplice (M k₁) Arc).last = u k₂ :=
        (pathSplice_last hM1.1.1 hAp.1 (hM1.2.2.1.trans hAf.symm)).trans hAl
      have hM2r := pathRev_isPathIn hM2.1
      have hM2r_f : (pathRev (M k₂)).first = u k₂ := (pathRev_first hM2.1.1).trans hM2.2.2.1
      have hM2r_l : (pathRev (M k₂)).last = (Q (π k₂)).first := (pathRev_last hM2.1.1).trans hM2.2.1
      have hZ_p : Z.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
        pathSplice_isPathIn hMA hM2r (hMA_l.trans hM2r_f.symm) fun v hv1 hv2 => by
          have hv2' : v ∈ (M k₂).verts := (pathRev_mem_verts v).mp hv2
          rcases (pathSplice_verts_mem hM1.1.1 hAp.1 (hM1.2.2.1.trans hAf.symm) v).mp hv1 with hm1 | ha
          · exact (hM_disj k₁ k₂ hkne v hm1 hv2').elim
          · exact (hM2.2.2.2.2.2.1 v hv2' (hAv v ha)).trans hMA_l.symm
      have hZ_v : ∀ v, v ∈ Z.verts ↔ v ∈ (M k₁).verts ∨ v ∈ Arc.verts ∨ v ∈ (M k₂).verts := by
        intro v
        rw [pathSplice_verts_mem hMA.1 hM2r.1 (hMA_l.trans hM2r_f.symm),
            pathSplice_verts_mem hM1.1.1 hAp.1 (hM1.2.2.1.trans hAf.symm), pathRev_mem_verts]
        tauto
      have hZ_f : Z.first = (Q (π k₁)).first :=
        (pathSplice_first hMA.1).trans ((pathSplice_first hM1.1.1).trans hM1.2.1)
      have hZ_l : Z.last = (Q (π k₂)).first :=
        (pathSplice_last hMA.1 hM2r.1 (hMA_l.trans hM2r_f.symm)).trans hM2r_l
      have hnot_site_CI10 : ∀ v ∈ CI10.verts, v ∉ S.sites := fun v hv hvS =>
        Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (Fin.mk_lt_mk.mpr (by omega : 10 < 15))).1 hv
          (Or.inl ((T.inner_outer_partition hR hCyl arcChoice
            (T.fullTrace_isCycle hR (hN.grounded r15) (hN.avoids_center r15)) (hN.separates r15)).2.2.2.2.2.2.1 v hvS))
      refine ⟨hZ_p, fun v hv hvS => ?_, hZ_f, hZ_l, hZ_v, fun e he => ?_⟩
      · rw [mem_path_inner_iff hZ_p.1 hZ_p.2.1, hZ_f, hZ_l] at hv
        rcases (hZ_v v).mp hv.1 with h1 | ha | h2
        · exact hv.2.1 (hM1.2.2.2.2.1 v h1 hvS)
        · exact hnot_site_CI10 v (hAv v ha) hvS
        · exact hv.2.2 (hM2.2.2.2.2.1 v h2 hvS)
      · rw [pathSplice_edges_mem, pathSplice_edges_mem, pathRev_mem_edges] at he
        rcases he with (h1 | ha) | h2
        · exact hM1.2.2.2.2.2.2 e h1
        · exact hAe e ha
        · exact hM2.2.2.2.2.2.2 e h2
    obtain ⟨hZ1p, hZ1in, hZ1f, hZ1l, hZ1v, hZ1e⟩ := hbuild_one i₁ i₂ hne12 ArcA hAAp hAAf hAAl hAAv hAAe
    obtain ⟨hZ2p, hZ2in, hZ2f, hZ2l, hZ2v, _hZ2e⟩ := hbuild_one i₃ i₄ hne34 ArcB hABp hABf hABl hABv hABe
    set Z₁ := pathSplice (pathSplice (M i₁) ArcA) (pathRev (M i₂))
    set Z₂ := pathSplice (pathSplice (M i₃) ArcB) (pathRev (M i₄))
    have hZ_disj : ∀ v, v ∈ Z₁.verts → v ∉ Z₂.verts := by
      intro v hv1 hv2
      rcases (hZ1v v).mp hv1 with h1 | ha | h2 <;> rcases (hZ2v v).mp hv2 with h3 | hb | h4
      · exact hM_disj i₁ i₃ hne13 v h1 h3
      · have hv_eq := (hM_props i₁).2.2.2.2.2.1 v h1 (hABv v hb)
        exact hABd v (hv_eq ▸ (hAAf ▸ path_first_mem hAAp.1)) hb
      · exact hM_disj i₁ i₄ hne14 v h1 h4
      · have hv_eq := (hM_props i₃).2.2.2.2.2.1 v h3 (hAAv v ha)
        exact hABd v ha (hv_eq ▸ (hABf ▸ path_first_mem hABp.1))
      · exact hABd v ha hb
      · have hv_eq := (hM_props i₄).2.2.2.2.2.1 v h4 (hAAv v ha)
        exact hABd v ha (hv_eq ▸ (hABl ▸ path_last_mem hABp.1))
      · exact hM_disj i₂ i₃ hne23 v h2 h3
      · have hv_eq := (hM_props i₂).2.2.2.2.2.1 v h2 (hABv v hb)
        exact hABd v (hv_eq ▸ (hAAl ▸ path_last_mem hAAp.1)) hb
      · exact hM_disj i₂ i₄ hne24 v h2 h4
    have hZ_cr : Crosses S.sites Z₁.first Z₁.last Z₂.first Z₂.last := by
      rw [hZ1f, hZ1l, hZ2f, hZ2l]
      have hqnd : (List.ofFn fun j : Fin 4 => (Q j).first).Nodup := hQ_cyc.nodup hS.2.1
      have hidx_q : ∀ j : Fin 4, (List.ofFn fun j : Fin 4 => (Q j).first).idxOf (Q j).first = j.1 := by
        intro j
        have hget : (List.ofFn fun j : Fin 4 => (Q j).first)[j.1]'(by rw [List.length_ofFn]; exact j.2) = (Q j).first :=
          List.getElem_ofFn (by rw [List.length_ofFn]; exact j.2)
        rw [← hget, List.Nodup.idxOf_getElem hqnd j.1 (by rw [List.length_ofFn]; exact j.2)]
      have hidx_03 : ∀ j : Fin 4, ([0, 1, 2, 3] : List ℕ).idxOf j.1 = j.1 := by
        intro j; fin_cases j <;> rfl
      rw [← Crosses.cyclicSublist_iff hS.2.1 hQ_cyc
        (List.mem_ofFn.mpr ⟨π i₁, rfl⟩) (List.mem_ofFn.mpr ⟨π i₂, rfl⟩)
        (List.mem_ofFn.mpr ⟨π i₃, rfl⟩) (List.mem_ofFn.mpr ⟨π i₄, rfl⟩)]
      unfold Crosses at hcr4 ⊢
      simpa only [hidx_q, hidx_03] using hcr4
    have hq_ne : ∀ a b : Fin 4, a ≠ b → (Q a).first ≠ (Q b).first := fun a b hne heq =>
      Set.disjoint_left.mp (hQ_disj a b hne) (path_first_mem (hQ_orth a).1.1.1)
        (heq ▸ path_first_mem (hQ_orth b).1.1.1)
    obtain ⟨hTtx, hTcr, _⟩ := transaction_of_properCross hS ⟨hZ1p, hZ1in⟩ ⟨hZ2p, hZ2in⟩ hZ_disj
      (by rw [hZ1f, hZ1l]; exact hq_ne _ _ (π.injective.ne hne12))
      (by rw [hZ2f, hZ2l]; exact hq_ne _ _ (π.injective.ne hne34))
      (hZ1f ▸ (hQ_orth (π i₁)).1.2.1) (hZ1l ▸ (hQ_orth (π i₂)).1.2.1)
      (hZ2f ▸ (hQ_orth (π i₃)).1.2.1) (hZ2l ▸ (hQ_orth (π i₄)).1.2.1) hZ_cr
    obtain ⟨e, heZ1, heC⟩ := T.ktw_lemma_4_4 hS hR hCyl hTtx hTcr Z₁ (by simp)
    exact hZ1e e heZ1 heC
  have hπ_opp : (π 0 = 0 ∧ π 2 = 2) ∨ (π 0 = 2 ∧ π 2 = 0) ∨
      (π 0 = 1 ∧ π 2 = 3) ∨ (π 0 = 3 ∧ π 2 = 1) := by
    rcases fin4_perm_crossing_or_opposite π with h | h | h
    · exact h
    · exact (hno_cross_arc 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        Arc01 Arc23 hA01_p hA23_p hA01_f hA01_l hA23_f hA23_l hA0123_d
        (fun v hv => hC10_verts_sub v (hA01_v v hv)) (fun v hv => hC10_verts_sub v (hA23_v v hv))
        (fun e he => hC10_edges_av e (hA01_e e he)) (fun e he => hC10_edges_av e (hA23_e e he)) h).elim
    · exact (hno_cross_arc 1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        Arc12 Arc30 hA12_p hA30_p hA12_f hA12_l hA30_f hA30_l hA1230_d
        (fun v hv => hC10_verts_sub v (hA12_v v hv)) (fun v hv => hC10_verts_sub v (hA30_v v hv))
        (fun e he => hC10_edges_av e (hA12_e e he)) (fun e he => hC10_edges_av e (hA30_e e he)) h).elim
  let M_in : Fin 4 → Path := fun k => pathSplice (pathRev (L k)) (Rconn k)
  have hM_in_props : ∀ k : Fin 4,
      (M_in k).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      (M_in k).first = b (π k) ∧ (M_in k).last = u k ∧
      (∀ v ∈ (M_in k).verts, v ∈ (M k).verts) ∧
      (∀ v ∈ (M_in k).verts, v ∈ CI14.verts) ∧
      (∀ v ∈ (M_in k).verts, v ∈ CI10.verts → v = u k) := by
    intro k
    have hLr_p := pathRev_isPathIn (hLp k)
    have hRc_p := pathSub_isPathIn (hR'_orth k).1.1 (le_of_lt (hr_11_10 k)) (hr0lt k)
    have hLr_f : (pathRev (L k)).first = b (π k) := (pathRev_first (hLp k).1).trans (hLl k)
    have hLr_l : (pathRev (L k)).last = a k := (pathRev_last (hLp k).1).trans (hLf k)
    have hRc_f : (Rconn k).first = a k := pathSub_first _ _ _
    have hRc_l : (Rconn k).last = u k := pathSub_last _ _ _
    have hMin_p : (M_in k).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      pathSplice_isPathIn hLr_p hRc_p (hLr_l.trans hRc_f.symm) fun v hv1 hv2 =>
        (hRconn_out_O11 k v hv2 (hL_bounds k v ((pathRev_mem_verts v).mp hv1)).2).trans hLr_l.symm
    have hMin_sub_M : ∀ v ∈ (M_in k).verts, v ∈ (M k).verts := by
      intro v hv
      rcases (pathSplice_verts_mem hLr_p.1 hRc_p.1 (hLr_l.trans hRc_f.symm) v).mp hv with hl | hr
      · exact ((hM_props k).2.2.2.1 v).mpr (Or.inr (Or.inl ((pathRev_mem_verts v).mp hl)))
      · exact ((hM_props k).2.2.2.1 v).mpr (Or.inr (Or.inr hr))
    have hCI11_sub_CI14 : CI11.verts ⊆ CI14.verts := fun v hv => by
      have hmono := (hN.fullTrace_inner_mono arcChoice (show r11 ≤ r14 from Fin.mk_le_mk.mpr (by omega))).1
      rcases hv with hI | hC
      · exact Or.inl (hmono hI)
      · have hnotO : v ∉ (T.outerSubgraph arcChoice (Γ r14)).verts := fun hO =>
          Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (show r11 < r14 from Fin.mk_lt_mk.mpr (by omega))).1 (Or.inr hC) (Or.inl hO)
        have hlt := (hN.grounded r11).1.2.2.2.2.1 v hC
        have hpart : v ∈ (T.innerSubgraph arcChoice (Γ r14)).verts ∪ (T.outerSubgraph arcChoice (Γ r14)).verts := by
          rw [(T.inner_outer_partition hR hCyl arcChoice
            (T.fullTrace_isCycle hR (hN.grounded r14) (hN.avoids_center r14)) (hN.separates r14)).2.2.2.1]
          exact hlt
        exact Or.inl (hpart.resolve_right hnotO)
    refine ⟨hMin_p, (pathSplice_first hLr_p.1).trans hLr_f,
      (pathSplice_last hLr_p.1 hRc_p.1 (hLr_l.trans hRc_f.symm)).trans hRc_l,
      hMin_sub_M, fun v hv => ?_, fun v hv hvCI => (hM_props k).2.2.2.2.2.1 v (hMin_sub_M v hv) hvCI⟩
    rcases (pathSplice_verts_mem hLr_p.1 hRc_p.1 (hLr_l.trans hRc_f.symm) v).mp hv with hl | hr
    · exact (hL_bounds k v ((pathRev_mem_verts v).mp hl)).1
    · exact hCI11_sub_CI14 (hRconn_in_CI11 k v hr)
  exact ⟨M, M_in, fun k => ⟨(hM_props k).1, (hM_props k).2.1, (hM_props k).2.2.1,
    (hM_props k).2.2.2.2.1, (hM_props k).2.2.2.2.2.1⟩,
    fun k => ⟨(hM_in_props k).1, (hM_in_props k).2.1, (hM_in_props k).2.2.1,
      (hM_in_props k).2.2.2.2.1, (hM_in_props k).2.2.2.2.2⟩,
    hM_disj,
    fun k₁ k₂ hne v hv1 hv2 => hM_disj k₁ k₂ hne v ((hM_in_props k₁).2.2.2.1 v hv1) ((hM_in_props k₂).2.2.2.1 v hv2),
    hπ_opp⟩

/-! ## Main Theorem: `[GSW, Lemma 3.5]` (`reroute_crosses`) -/

public section

/-- **`[GSW, Lemma 3.5]`** (`lemma:reroute_crosses`, `arXiv:2504.02532v1`):
in a valid society `S` with a cylindrical rendition `R`, a nest `C : Fin s → Cycle` of at least
`16` cycles around `R.center`, `10` pairwise vertex-disjoint orthogonal radial paths `P`, and `4`
pairwise vertex-disjoint orthogonal radial paths `Q` whose society endpoints appear in cyclic order
along `S.sites`, if `S` admits no vortex-free disk rendition (`¬ S.HasOrdinaryRendition`), then `S`
contains two vertex-disjoint proper `S`-paths `A₀, A₁` linking `(Q 0).first` to `(Q 2).first`
and `(Q 1).first` to `(Q 3).first`. -/
theorem reroute_crosses {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 16 ≤ s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (P : Fin 10 → Path)
    (hP_orth : ∀ j : Fin 10, T.IsOrthogonal arcChoice (by omega)
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (P j))
    (hP_disj : ∀ j₁ j₂ : Fin 10, j₁ ≠ j₂ →
      Disjoint {v | v ∈ (P j₁).verts} {v | v ∈ (P j₂).verts})
    (Q : Fin 4 → Path)
    (hQ_orth : ∀ j : Fin 4, T.IsOrthogonal arcChoice (by omega)
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (Q j))
    (hQ_disj : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ →
      Disjoint {v | v ∈ (Q j₁).verts} {v | v ∈ (Q j₂).verts})
    (hQ_cyc : CyclicSublist (List.ofFn fun j : Fin 4 => (Q j).first) S.sites)
    (hnot : ¬ S.HasOrdinaryRendition) :
    ∃ A₀ A₁ : Path,
      (A₀.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧ ∀ v ∈ A₀.inner, v ∉ S.sites) ∧
      (A₁.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧ ∀ v ∈ A₁.inner, v ∉ S.sites) ∧
      (∀ v, v ∈ A₀.verts → v ∉ A₁.verts) ∧
      A₀.first = (Q 0).first ∧ A₀.last = (Q 2).first ∧
      A₁.first = (Q 1).first ∧ A₁.last = (Q 3).first := by
  let r10 : Fin s := ⟨10, by omega⟩
  let r15 : Fin s := ⟨15, by omega⟩
  let CI10 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r10) (hN.avoids_center r10)) (C r10)
  obtain ⟨R', rA0_10, hr0lt, B0_mid, B1_mid, hR'_orth, hR'_disj, hR'_cyc, hr10_props,
      hB0_mid_p, hB1_mid_p, hB0_mid_f, hB0_mid_l, hB1_mid_f, hB1_mid_l,
      hBmid_disj, hB0_CI10, hB1_CI10⟩ :=
    reroute_extract_cores T hS hR hCyl arcChoice hs hN P hP_orth hP_disj hnot
  obtain ⟨rA1_11, qA0_14, hr1lt, hq0lt, π, L, hr11_props, hq14_props, hLp, hLf, hLl, hL_bounds, hL_disj'⟩ :=
    reroute_annulus_menger T hR hCyl arcChoice hs hN R' Q hR'_orth hR'_disj hQ_orth hQ_disj
  obtain ⟨M, _, hM_props, _, hM_disj, _, hπ_opp⟩ :=
    reroute_connectors_and_rigidity T hS hR hCyl arcChoice hs hN R' Q hR'_orth hR'_disj hR'_cyc
      hQ_orth hQ_disj hQ_cyc rA0_10 rA1_11 qA0_14 hr0lt hr1lt hq0lt hr10_props hr11_props hq14_props
      π L hLp hLf hLl hL_bounds hL_disj'
  let u : Fin 4 → ℕ := fun k => (R' k).verts[rA0_10 k]'(hr0lt k)
  have hsplice_core : ∀ (k₁ k₂ : Fin 4) (hkne : k₁ ≠ k₂) (Core : Path),
      Core.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
      Core.first = u k₁ → Core.last = u k₂ →
      (∀ v ∈ Core.verts, v ∈ CI10.verts) →
      let Z := pathSplice (pathSplice (M k₁) Core) (pathRev (M k₂))
      Z.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      (∀ v ∈ Z.inner, v ∉ S.sites) ∧
      Z.first = (Q (π k₁)).first ∧ Z.last = (Q (π k₂)).first ∧
      (∀ v, v ∈ Z.verts ↔ v ∈ (M k₁).verts ∨ v ∈ Core.verts ∨ v ∈ (M k₂).verts) := by
    intro k₁ k₂ hkne Core hCp hCf hCl hCv Z
    have hM1 := hM_props k₁
    have hM2 := hM_props k₂
    have hMC : (pathSplice (M k₁) Core).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      pathSplice_isPathIn hM1.1 hCp (hM1.2.2.1.trans hCf.symm) fun v hv1 hv2 =>
        (hM1.2.2.2.2 v hv1 (hCv v hv2)).trans hM1.2.2.1.symm
    have hMC_l : (pathSplice (M k₁) Core).last = u k₂ :=
      (pathSplice_last hM1.1.1 hCp.1 (hM1.2.2.1.trans hCf.symm)).trans hCl
    have hM2r := pathRev_isPathIn hM2.1
    have hM2r_f : (pathRev (M k₂)).first = u k₂ := (pathRev_first hM2.1.1).trans hM2.2.2.1
    have hM2r_l : (pathRev (M k₂)).last = (Q (π k₂)).first := (pathRev_last hM2.1.1).trans hM2.2.1
    have hZ_p : Z.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      pathSplice_isPathIn hMC hM2r (hMC_l.trans hM2r_f.symm) fun v hv1 hv2 => by
        have hv2' : v ∈ (M k₂).verts := (pathRev_mem_verts v).mp hv2
        rcases (pathSplice_verts_mem hM1.1.1 hCp.1 (hM1.2.2.1.trans hCf.symm) v).mp hv1 with hm1 | hc
        · exact (hM_disj k₁ k₂ hkne v hm1 hv2').elim
        · exact (hM2.2.2.2.2 v hv2' (hCv v hc)).trans hMC_l.symm
    have hZ_v : ∀ v, v ∈ Z.verts ↔ v ∈ (M k₁).verts ∨ v ∈ Core.verts ∨ v ∈ (M k₂).verts := by
      intro v
      rw [pathSplice_verts_mem hMC.1 hM2r.1 (hMC_l.trans hM2r_f.symm),
          pathSplice_verts_mem hM1.1.1 hCp.1 (hM1.2.2.1.trans hCf.symm), pathRev_mem_verts]
      tauto
    have hZ_f : Z.first = (Q (π k₁)).first :=
      (pathSplice_first hMC.1).trans ((pathSplice_first hM1.1.1).trans hM1.2.1)
    have hZ_l : Z.last = (Q (π k₂)).first :=
      (pathSplice_last hMC.1 hM2r.1 (hMC_l.trans hM2r_f.symm)).trans hM2r_l
    have hnot_site_CI10 : ∀ v ∈ CI10.verts, v ∉ S.sites := fun v hv hvS =>
      Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (Fin.mk_lt_mk.mpr (by omega : 10 < 15))).1 hv
        (Or.inl ((T.inner_outer_partition hR hCyl arcChoice
          (T.fullTrace_isCycle hR (hN.grounded r15) (hN.avoids_center r15)) (hN.separates r15)).2.2.2.2.2.2.1 v hvS))
    refine ⟨hZ_p, fun v hv hvS => ?_, hZ_f, hZ_l, hZ_v⟩
    rw [mem_path_inner_iff hZ_p.1 hZ_p.2.1, hZ_f, hZ_l] at hv
    rcases (hZ_v v).mp hv.1 with h1 | hc | h2
    · exact hv.2.1 (hM1.2.2.2.1 v h1 hvS)
    · exact hnot_site_CI10 v (hCv v hc) hvS
    · exact hv.2.2 (hM2.2.2.2.1 v h2 hvS)
  obtain ⟨hF0p, hF0in, hF0f, hF0l, hF0v⟩ := hsplice_core 0 2 (by decide) B0_mid hB0_mid_p hB0_mid_f hB0_mid_l hB0_CI10
  obtain ⟨hF1p, hF1in, hF1f, hF1l, hF1v⟩ := hsplice_core 1 3 (by decide) B1_mid hB1_mid_p hB1_mid_f hB1_mid_l hB1_CI10
  set F0 := pathSplice (pathSplice (M 0) B0_mid) (pathRev (M 2))
  set F1 := pathSplice (pathSplice (M 1) B1_mid) (pathRev (M 3))
  have hF_disj : ∀ v, v ∈ F0.verts → v ∉ F1.verts := by
    intro v hv0 hv1
    rcases (hF0v v).mp hv0 with h0 | hc0 | h2 <;> rcases (hF1v v).mp hv1 with h1 | hc1 | h3
    · exact hM_disj 0 1 (by decide) v h0 h1
    · have heq := (hM_props 0).2.2.2.2 v h0 (hB1_CI10 v hc1)
      exact hBmid_disj v (heq ▸ (hB0_mid_f ▸ path_first_mem hB0_mid_p.1)) hc1
    · exact hM_disj 0 3 (by decide) v h0 h3
    · have heq := (hM_props 1).2.2.2.2 v h1 (hB0_CI10 v hc0)
      exact hBmid_disj v hc0 (heq ▸ (hB1_mid_f ▸ path_first_mem hB1_mid_p.1))
    · exact hBmid_disj v hc0 hc1
    · have heq := (hM_props 3).2.2.2.2 v h3 (hB0_CI10 v hc0)
      exact hBmid_disj v hc0 (heq ▸ (hB1_mid_l ▸ path_last_mem hB1_mid_p.1))
    · exact hM_disj 2 1 (by decide) v h2 h1
    · have heq := (hM_props 2).2.2.2.2 v h2 (hB1_CI10 v hc1)
      exact hBmid_disj v (heq ▸ (hB0_mid_l ▸ path_last_mem hB0_mid_p.1)) hc1
    · exact hM_disj 2 3 (by decide) v h2 h3
  have hrev_proper : ∀ {X : Path},
      X.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
      (∀ v ∈ X.inner, v ∉ S.sites) →
      (pathRev X).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      (∀ v ∈ (pathRev X).inner, v ∉ S.sites) := fun {X} hXp hXin =>
    ⟨pathRev_isPathIn hXp, fun v hv => by
      rw [mem_path_inner_iff (pathRev_isPathIn hXp).1 (pathRev_isPathIn hXp).2.1,
          pathRev_mem_verts, pathRev_first hXp.1, pathRev_last hXp.1] at hv
      exact hXin v ((mem_path_inner_iff hXp.1 hXp.2.1 v).mpr ⟨hv.1, hv.2.2, hv.2.1⟩)⟩
  have hπ_13 : ∀ (h02 : (π 0 = 0 ∧ π 2 = 2) ∨ (π 0 = 2 ∧ π 2 = 0)),
      (π 1 = 1 ∧ π 3 = 3) ∨ (π 1 = 3 ∧ π 3 = 1) := by
    intro h02
    have h1_ne0 : π 1 ≠ 0 := by
      rcases h02 with ⟨h, _⟩ | ⟨_, h⟩
      · exact fun heq => (by decide : (1 : Fin 4) ≠ 0) (π.injective (heq.trans h.symm))
      · exact fun heq => (by decide : (1 : Fin 4) ≠ 2) (π.injective (heq.trans h.symm))
    have h1_ne2 : π 1 ≠ 2 := by
      rcases h02 with ⟨_, h⟩ | ⟨h, _⟩
      · exact fun heq => (by decide : (1 : Fin 4) ≠ 2) (π.injective (heq.trans h.symm))
      · exact fun heq => (by decide : (1 : Fin 4) ≠ 0) (π.injective (heq.trans h.symm))
    have h3_ne0 : π 3 ≠ 0 := by
      rcases h02 with ⟨h, _⟩ | ⟨_, h⟩
      · exact fun heq => (by decide : (3 : Fin 4) ≠ 0) (π.injective (heq.trans h.symm))
      · exact fun heq => (by decide : (3 : Fin 4) ≠ 2) (π.injective (heq.trans h.symm))
    have h3_ne2 : π 3 ≠ 2 := by
      rcases h02 with ⟨_, h⟩ | ⟨h, _⟩
      · exact fun heq => (by decide : (3 : Fin 4) ≠ 2) (π.injective (heq.trans h.symm))
      · exact fun heq => (by decide : (3 : Fin 4) ≠ 0) (π.injective (heq.trans h.symm))
    have h13_ne : π 1 ≠ π 3 := π.injective.ne (by decide)
    have h1v := (π 1).2; have h3v := (π 3).2
    by_cases h1 : π 1 = 1
    · left; exact ⟨h1, Fin.ext (by
        have : (π 3).1 ≠ 0 := fun h => h3_ne0 (Fin.ext h)
        have : (π 3).1 ≠ 2 := fun h => h3_ne2 (Fin.ext h)
        have : (π 3).1 ≠ 1 := fun h => h13_ne (h1.trans (Fin.ext h).symm)
        omega)⟩
    · right
      have h1_3 : π 1 = 3 := Fin.ext (by
        have : (π 1).1 ≠ 0 := fun h => h1_ne0 (Fin.ext h)
        have : (π 1).1 ≠ 1 := fun h => h1 (Fin.ext h)
        have : (π 1).1 ≠ 2 := fun h => h1_ne2 (Fin.ext h)
        omega)
      exact ⟨h1_3, Fin.ext (by
        have : (π 3).1 ≠ 0 := fun h => h3_ne0 (Fin.ext h)
        have : (π 3).1 ≠ 2 := fun h => h3_ne2 (Fin.ext h)
        have : (π 3).1 ≠ 3 := fun h => h13_ne (h1_3.trans (Fin.ext h).symm)
        omega)⟩
  have hπ_02 : ∀ (h13 : (π 0 = 1 ∧ π 2 = 3) ∨ (π 0 = 3 ∧ π 2 = 1)),
      (π 1 = 0 ∧ π 3 = 2) ∨ (π 1 = 2 ∧ π 3 = 0) := by
    intro h13
    have h1_ne1 : π 1 ≠ 1 := by
      rcases h13 with ⟨h, _⟩ | ⟨_, h⟩
      · exact fun heq => (by decide : (1 : Fin 4) ≠ 0) (π.injective (heq.trans h.symm))
      · exact fun heq => (by decide : (1 : Fin 4) ≠ 2) (π.injective (heq.trans h.symm))
    have h1_ne3 : π 1 ≠ 3 := by
      rcases h13 with ⟨_, h⟩ | ⟨h, _⟩
      · exact fun heq => (by decide : (1 : Fin 4) ≠ 2) (π.injective (heq.trans h.symm))
      · exact fun heq => (by decide : (1 : Fin 4) ≠ 0) (π.injective (heq.trans h.symm))
    have h3_ne1 : π 3 ≠ 1 := by
      rcases h13 with ⟨h, _⟩ | ⟨_, h⟩
      · exact fun heq => (by decide : (3 : Fin 4) ≠ 0) (π.injective (heq.trans h.symm))
      · exact fun heq => (by decide : (3 : Fin 4) ≠ 2) (π.injective (heq.trans h.symm))
    have h3_ne3 : π 3 ≠ 3 := by
      rcases h13 with ⟨_, h⟩ | ⟨h, _⟩
      · exact fun heq => (by decide : (3 : Fin 4) ≠ 2) (π.injective (heq.trans h.symm))
      · exact fun heq => (by decide : (3 : Fin 4) ≠ 0) (π.injective (heq.trans h.symm))
    have h13_ne : π 1 ≠ π 3 := π.injective.ne (by decide)
    have h1v := (π 1).2; have h3v := (π 3).2
    by_cases h1 : π 1 = 0
    · left; exact ⟨h1, Fin.ext (by
        have : (π 3).1 ≠ 1 := fun h => h3_ne1 (Fin.ext h)
        have : (π 3).1 ≠ 3 := fun h => h3_ne3 (Fin.ext h)
        have : (π 3).1 ≠ 0 := fun h => h13_ne (h1.trans (Fin.ext h).symm)
        omega)⟩
    · right
      have h1_2 : π 1 = 2 := Fin.ext (by
        have : (π 1).1 ≠ 0 := fun h => h1 (Fin.ext h)
        have : (π 1).1 ≠ 1 := fun h => h1_ne1 (Fin.ext h)
        have : (π 1).1 ≠ 3 := fun h => h1_ne3 (Fin.ext h)
        omega)
      exact ⟨h1_2, Fin.ext (by
        have : (π 3).1 ≠ 1 := fun h => h3_ne1 (Fin.ext h)
        have : (π 3).1 ≠ 3 := fun h => h3_ne3 (Fin.ext h)
        have : (π 3).1 ≠ 2 := fun h => h13_ne (h1_2.trans (Fin.ext h).symm)
        omega)⟩
  rcases hπ_opp with h02 | h02 | h13 | h13
  · rcases hπ_13 (Or.inl h02) with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact ⟨F0, F1, ⟨hF0p, hF0in⟩, ⟨hF1p, hF1in⟩, hF_disj,
        h02.1 ▸ hF0f, h02.2 ▸ hF0l, h1 ▸ hF1f, h3 ▸ hF1l⟩
    · exact ⟨F0, pathRev F1, ⟨hF0p, hF0in⟩, hrev_proper hF1p hF1in,
        fun v hv0 hv1 => hF_disj v hv0 ((pathRev_mem_verts v).mp hv1),
        h02.1 ▸ hF0f, h02.2 ▸ hF0l,
        (pathRev_first hF1p.1).trans (h3 ▸ hF1l), (pathRev_last hF1p.1).trans (h1 ▸ hF1f)⟩
  · rcases hπ_13 (Or.inr h02) with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact ⟨pathRev F0, F1, hrev_proper hF0p hF0in, ⟨hF1p, hF1in⟩,
        fun v hv0 hv1 => hF_disj v ((pathRev_mem_verts v).mp hv0) hv1,
        (pathRev_first hF0p.1).trans (h02.2 ▸ hF0l), (pathRev_last hF0p.1).trans (h02.1 ▸ hF0f),
        h1 ▸ hF1f, h3 ▸ hF1l⟩
    · exact ⟨pathRev F0, pathRev F1, hrev_proper hF0p hF0in, hrev_proper hF1p hF1in,
        fun v hv0 hv1 => hF_disj v ((pathRev_mem_verts v).mp hv0) ((pathRev_mem_verts v).mp hv1),
        (pathRev_first hF0p.1).trans (h02.2 ▸ hF0l), (pathRev_last hF0p.1).trans (h02.1 ▸ hF0f),
        (pathRev_first hF1p.1).trans (h3 ▸ hF1l), (pathRev_last hF1p.1).trans (h1 ▸ hF1f)⟩
  · rcases hπ_02 (Or.inl h13) with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact ⟨F1, F0, ⟨hF1p, hF1in⟩, ⟨hF0p, hF0in⟩,
        fun v hv1 hv0 => hF_disj v hv0 hv1,
        h1 ▸ hF1f, h3 ▸ hF1l, h13.1 ▸ hF0f, h13.2 ▸ hF0l⟩
    · exact ⟨pathRev F1, F0, hrev_proper hF1p hF1in, ⟨hF0p, hF0in⟩,
        fun v hv1 hv0 => hF_disj v hv0 ((pathRev_mem_verts v).mp hv1),
        (pathRev_first hF1p.1).trans (h3 ▸ hF1l), (pathRev_last hF1p.1).trans (h1 ▸ hF1f),
        h13.1 ▸ hF0f, h13.2 ▸ hF0l⟩
  · rcases hπ_02 (Or.inr h13) with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact ⟨F1, pathRev F0, ⟨hF1p, hF1in⟩, hrev_proper hF0p hF0in,
        fun v hv1 hv0 => hF_disj v ((pathRev_mem_verts v).mp hv0) hv1,
        h1 ▸ hF1f, h3 ▸ hF1l,
        (pathRev_first hF0p.1).trans (h13.2 ▸ hF0l), (pathRev_last hF0p.1).trans (h13.1 ▸ hF0f)⟩
    · exact ⟨pathRev F1, pathRev F0, hrev_proper hF1p hF1in, hrev_proper hF0p hF0in,
        fun v hv1 hv0 => hF_disj v ((pathRev_mem_verts v).mp hv0) ((pathRev_mem_verts v).mp hv1),
        (pathRev_first hF1p.1).trans (h3 ▸ hF1l), (pathRev_last hF1p.1).trans (h1 ▸ hF1f),
        (pathRev_first hF0p.1).trans (h13.2 ▸ hF0l), (pathRev_last hF0p.1).trans (h13.1 ▸ hF0f)⟩

/-- Inner-disk variant of `[GSW, Lemma 3.5]` (`reroute_crosses`): produces the two vertex-disjoint
crossing paths `A₀, A₁` truncated at the first contacts `qA0_14 j` of `Q j` with cycle `C 14`, so
that `A₀, A₁` stay entirely inside `CI14 = closedInnerSubgraph (C 14)`. -/
theorem reroute_crosses_inner {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 16 ≤ s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (P : Fin 10 → Path)
    (hP_orth : ∀ j : Fin 10, T.IsOrthogonal arcChoice (by omega)
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (P j))
    (hP_disj : ∀ j₁ j₂ : Fin 10, j₁ ≠ j₂ →
      Disjoint {v | v ∈ (P j₁).verts} {v | v ∈ (P j₂).verts})
    (Q : Fin 4 → Path)
    (hQ_orth : ∀ j : Fin 4, T.IsOrthogonal arcChoice (by omega)
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (Q j))
    (hQ_disj : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ →
      Disjoint {v | v ∈ (Q j₁).verts} {v | v ∈ (Q j₂).verts})
    (hQ_cyc : CyclicSublist (List.ofFn fun j : Fin 4 => (Q j).first) S.sites)
    (hnot : ¬ S.HasOrdinaryRendition) :
    let r14 : Fin s := ⟨14, by omega⟩
    let CI14 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r14) (hN.avoids_center r14)) (C r14)
    ∃ (qA0_14 : Fin 4 → ℕ) (hq0lt : ∀ j, qA0_14 j < (Q j).verts.length) (A₀ A₁ : Path),
      (∀ j : Fin 4,
        (Q j).verts[qA0_14 j]'(hq0lt j) ∈ (C r14).verts ∧
        ∀ t (ht : t < qA0_14 j), (Q j).verts[t]'(by have := hq0lt j; omega) ∉ CI14.verts) ∧
      A₀.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      A₁.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      (∀ v, v ∈ A₀.verts → v ∉ A₁.verts) ∧
      (∀ v ∈ A₀.verts, v ∈ CI14.verts) ∧
      (∀ v ∈ A₁.verts, v ∈ CI14.verts) ∧
      A₀.first = (Q 0).verts[qA0_14 0]'(hq0lt 0) ∧ A₀.last = (Q 2).verts[qA0_14 2]'(hq0lt 2) ∧
      A₁.first = (Q 1).verts[qA0_14 1]'(hq0lt 1) ∧ A₁.last = (Q 3).verts[qA0_14 3]'(hq0lt 3) := by
  intro r14 CI14
  let r10 : Fin s := ⟨10, by omega⟩
  let CI10 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r10) (hN.avoids_center r10)) (C r10)
  have hCI10_sub_CI14 : CI10.verts ⊆ CI14.verts := fun v hv => by
    have hmono := (hN.fullTrace_inner_mono arcChoice (show r10 ≤ r14 from Fin.mk_le_mk.mpr (by omega))).1
    rcases hv with hI | hC
    · exact Or.inl (hmono hI)
    · have hnotO : v ∉ (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r14) (hN.avoids_center r14))).verts := fun hO =>
        Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (show r10 < r14 from Fin.mk_lt_mk.mpr (by omega))).1 (Or.inr hC) (Or.inl hO)
      have hlt := (hN.grounded r10).1.2.2.2.2.1 v hC
      have hpart : v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r14) (hN.avoids_center r14))).verts ∪
          (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r14) (hN.avoids_center r14))).verts := by
        rw [(T.inner_outer_partition hR hCyl arcChoice
          (T.fullTrace_isCycle hR (hN.grounded r14) (hN.avoids_center r14)) (hN.separates r14)).2.2.2.1]
        exact hlt
      exact Or.inl (hpart.resolve_right hnotO)
  obtain ⟨R', rA0_10, hr0lt, B0_mid, B1_mid, hR'_orth, hR'_disj, hR'_cyc, hr10_props,
      hB0_mid_p, hB1_mid_p, hB0_mid_f, hB0_mid_l, hB1_mid_f, hB1_mid_l,
      hBmid_disj, hB0_CI10, hB1_CI10⟩ :=
    reroute_extract_cores T hS hR hCyl arcChoice hs hN P hP_orth hP_disj hnot
  obtain ⟨rA1_11, qA0_14, hr1lt, hq0lt, π, L, hr11_props, hq14_props, hLp, hLf, hLl, hL_bounds, hL_disj'⟩ :=
    reroute_annulus_menger T hR hCyl arcChoice hs hN R' Q hR'_orth hR'_disj hQ_orth hQ_disj
  obtain ⟨_, M_in, _, hMin_props, _, hMin_disj, hπ_opp⟩ :=
    reroute_connectors_and_rigidity T hS hR hCyl arcChoice hs hN R' Q hR'_orth hR'_disj hR'_cyc
      hQ_orth hQ_disj hQ_cyc rA0_10 rA1_11 qA0_14 hr0lt hr1lt hq0lt hr10_props hr11_props hq14_props
      π L hLp hLf hLl hL_bounds hL_disj'
  let u : Fin 4 → ℕ := fun k => (R' k).verts[rA0_10 k]'(hr0lt k)
  let b : Fin 4 → ℕ := fun j => (Q j).verts[qA0_14 j]'(hq0lt j)
  have hsplice_core : ∀ (k₁ k₂ : Fin 4) (hkne : k₁ ≠ k₂) (Core : Path),
      Core.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
      Core.first = u k₁ → Core.last = u k₂ →
      (∀ v ∈ Core.verts, v ∈ CI10.verts) →
      let Z := pathSplice (pathSplice (M_in k₁) Core) (pathRev (M_in k₂))
      Z.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      Z.first = b (π k₁) ∧ Z.last = b (π k₂) ∧
      (∀ v, v ∈ Z.verts ↔ v ∈ (M_in k₁).verts ∨ v ∈ Core.verts ∨ v ∈ (M_in k₂).verts) ∧
      (∀ v ∈ Z.verts, v ∈ CI14.verts) := by
    intro k₁ k₂ hkne Core hCp hCf hCl hCv Z
    have hM1 := hMin_props k₁
    have hM2 := hMin_props k₂
    have hMC : (pathSplice (M_in k₁) Core).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      pathSplice_isPathIn hM1.1 hCp (hM1.2.2.1.trans hCf.symm) fun v hv1 hv2 =>
        (hM1.2.2.2.2 v hv1 (hCv v hv2)).trans hM1.2.2.1.symm
    have hMC_l : (pathSplice (M_in k₁) Core).last = u k₂ :=
      (pathSplice_last hM1.1.1 hCp.1 (hM1.2.2.1.trans hCf.symm)).trans hCl
    have hM2r := pathRev_isPathIn hM2.1
    have hM2r_f : (pathRev (M_in k₂)).first = u k₂ := (pathRev_first hM2.1.1).trans hM2.2.2.1
    have hM2r_l : (pathRev (M_in k₂)).last = b (π k₂) := (pathRev_last hM2.1.1).trans hM2.2.1
    have hZ_p : Z.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
      pathSplice_isPathIn hMC hM2r (hMC_l.trans hM2r_f.symm) fun v hv1 hv2 => by
        have hv2' : v ∈ (M_in k₂).verts := (pathRev_mem_verts v).mp hv2
        rcases (pathSplice_verts_mem hM1.1.1 hCp.1 (hM1.2.2.1.trans hCf.symm) v).mp hv1 with hm1 | hc
        · exact (hMin_disj k₁ k₂ hkne v hm1 hv2').elim
        · exact (hM2.2.2.2.2 v hv2' (hCv v hc)).trans hMC_l.symm
    have hZ_v : ∀ v, v ∈ Z.verts ↔ v ∈ (M_in k₁).verts ∨ v ∈ Core.verts ∨ v ∈ (M_in k₂).verts := by
      intro v
      rw [pathSplice_verts_mem hMC.1 hM2r.1 (hMC_l.trans hM2r_f.symm),
          pathSplice_verts_mem hM1.1.1 hCp.1 (hM1.2.2.1.trans hCf.symm), pathRev_mem_verts]
      tauto
    refine ⟨hZ_p, (pathSplice_first hMC.1).trans ((pathSplice_first hM1.1.1).trans hM1.2.1),
      (pathSplice_last hMC.1 hM2r.1 (hMC_l.trans hM2r_f.symm)).trans hM2r_l, hZ_v, fun v hv => ?_⟩
    rcases (hZ_v v).mp hv with h1 | hc | h2
    · exact hM1.2.2.2.1 v h1
    · exact hCI10_sub_CI14 (hCv v hc)
    · exact hM2.2.2.2.1 v h2
  obtain ⟨hF0p, hF0f, hF0l, hF0v, hF0CI⟩ := hsplice_core 0 2 (by decide) B0_mid hB0_mid_p hB0_mid_f hB0_mid_l hB0_CI10
  obtain ⟨hF1p, hF1f, hF1l, hF1v, hF1CI⟩ := hsplice_core 1 3 (by decide) B1_mid hB1_mid_p hB1_mid_f hB1_mid_l hB1_CI10
  set F0 := pathSplice (pathSplice (M_in 0) B0_mid) (pathRev (M_in 2))
  set F1 := pathSplice (pathSplice (M_in 1) B1_mid) (pathRev (M_in 3))
  have hF_disj : ∀ v, v ∈ F0.verts → v ∉ F1.verts := by
    intro v hv0 hv1
    rcases (hF0v v).mp hv0 with h0 | hc0 | h2 <;> rcases (hF1v v).mp hv1 with h1 | hc1 | h3
    · exact hMin_disj 0 1 (by decide) v h0 h1
    · have heq := (hMin_props 0).2.2.2.2 v h0 (hB1_CI10 v hc1)
      exact hBmid_disj v (heq ▸ (hB0_mid_f ▸ path_first_mem hB0_mid_p.1)) hc1
    · exact hMin_disj 0 3 (by decide) v h0 h3
    · have heq := (hMin_props 1).2.2.2.2 v h1 (hB0_CI10 v hc0)
      exact hBmid_disj v hc0 (heq ▸ (hB1_mid_f ▸ path_first_mem hB1_mid_p.1))
    · exact hBmid_disj v hc0 hc1
    · have heq := (hMin_props 3).2.2.2.2 v h3 (hB0_CI10 v hc0)
      exact hBmid_disj v hc0 (heq ▸ (hB1_mid_l ▸ path_last_mem hB1_mid_p.1))
    · exact hMin_disj 2 1 (by decide) v h2 h1
    · have heq := (hMin_props 2).2.2.2.2 v h2 (hB1_CI10 v hc1)
      exact hBmid_disj v (heq ▸ (hB0_mid_l ▸ path_last_mem hB0_mid_p.1)) hc1
    · exact hMin_disj 2 3 (by decide) v h2 h3
  have hπ_13 : ∀ (h02 : (π 0 = 0 ∧ π 2 = 2) ∨ (π 0 = 2 ∧ π 2 = 0)),
      (π 1 = 1 ∧ π 3 = 3) ∨ (π 1 = 3 ∧ π 3 = 1) := by
    intro h02
    have h1_ne0 : π 1 ≠ 0 := by rcases h02 with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact fun heq => (by decide : (1 : Fin 4) ≠ 0) (π.injective (heq.trans h.symm)); exact fun heq => (by decide : (1 : Fin 4) ≠ 2) (π.injective (heq.trans h.symm))]
    have h1_ne2 : π 1 ≠ 2 := by rcases h02 with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact fun heq => (by decide : (1 : Fin 4) ≠ 2) (π.injective (heq.trans h.symm)); exact fun heq => (by decide : (1 : Fin 4) ≠ 0) (π.injective (heq.trans h.symm))]
    have h3_ne0 : π 3 ≠ 0 := by rcases h02 with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact fun heq => (by decide : (3 : Fin 4) ≠ 0) (π.injective (heq.trans h.symm)); exact fun heq => (by decide : (3 : Fin 4) ≠ 2) (π.injective (heq.trans h.symm))]
    have h3_ne2 : π 3 ≠ 2 := by rcases h02 with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact fun heq => (by decide : (3 : Fin 4) ≠ 2) (π.injective (heq.trans h.symm)); exact fun heq => (by decide : (3 : Fin 4) ≠ 0) (π.injective (heq.trans h.symm))]
    have h13_ne : π 1 ≠ π 3 := π.injective.ne (by decide)
    have h1v := (π 1).2; have h3v := (π 3).2
    by_cases h1 : π 1 = 1
    · left; exact ⟨h1, Fin.ext (by
        have : (π 3).1 ≠ 0 := fun h => h3_ne0 (Fin.ext h)
        have : (π 3).1 ≠ 2 := fun h => h3_ne2 (Fin.ext h)
        have : (π 3).1 ≠ 1 := fun h => h13_ne (h1.trans (Fin.ext h).symm); omega)⟩
    · right
      have h1_3 : π 1 = 3 := Fin.ext (by
        have : (π 1).1 ≠ 0 := fun h => h1_ne0 (Fin.ext h)
        have : (π 1).1 ≠ 1 := fun h => h1 (Fin.ext h)
        have : (π 1).1 ≠ 2 := fun h => h1_ne2 (Fin.ext h); omega)
      exact ⟨h1_3, Fin.ext (by
        have : (π 3).1 ≠ 0 := fun h => h3_ne0 (Fin.ext h)
        have : (π 3).1 ≠ 2 := fun h => h3_ne2 (Fin.ext h)
        have : (π 3).1 ≠ 3 := fun h => h13_ne (h1_3.trans (Fin.ext h).symm); omega)⟩
  have hπ_02 : ∀ (h13 : (π 0 = 1 ∧ π 2 = 3) ∨ (π 0 = 3 ∧ π 2 = 1)),
      (π 1 = 0 ∧ π 3 = 2) ∨ (π 1 = 2 ∧ π 3 = 0) := by
    intro h13
    have h1_ne1 : π 1 ≠ 1 := by rcases h13 with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact fun heq => (by decide : (1 : Fin 4) ≠ 0) (π.injective (heq.trans h.symm)); exact fun heq => (by decide : (1 : Fin 4) ≠ 2) (π.injective (heq.trans h.symm))]
    have h1_ne3 : π 1 ≠ 3 := by rcases h13 with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact fun heq => (by decide : (1 : Fin 4) ≠ 2) (π.injective (heq.trans h.symm)); exact fun heq => (by decide : (1 : Fin 4) ≠ 0) (π.injective (heq.trans h.symm))]
    have h3_ne1 : π 3 ≠ 1 := by rcases h13 with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact fun heq => (by decide : (3 : Fin 4) ≠ 0) (π.injective (heq.trans h.symm)); exact fun heq => (by decide : (3 : Fin 4) ≠ 2) (π.injective (heq.trans h.symm))]
    have h3_ne3 : π 3 ≠ 3 := by rcases h13 with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact fun heq => (by decide : (3 : Fin 4) ≠ 2) (π.injective (heq.trans h.symm)); exact fun heq => (by decide : (3 : Fin 4) ≠ 0) (π.injective (heq.trans h.symm))]
    have h13_ne : π 1 ≠ π 3 := π.injective.ne (by decide)
    have h1v := (π 1).2; have h3v := (π 3).2
    by_cases h1 : π 1 = 0
    · left; exact ⟨h1, Fin.ext (by
        have : (π 3).1 ≠ 1 := fun h => h3_ne1 (Fin.ext h)
        have : (π 3).1 ≠ 3 := fun h => h3_ne3 (Fin.ext h)
        have : (π 3).1 ≠ 0 := fun h => h13_ne (h1.trans (Fin.ext h).symm); omega)⟩
    · right
      have h1_2 : π 1 = 2 := Fin.ext (by
        have : (π 1).1 ≠ 0 := fun h => h1 (Fin.ext h)
        have : (π 1).1 ≠ 1 := fun h => h1_ne1 (Fin.ext h)
        have : (π 1).1 ≠ 3 := fun h => h1_ne3 (Fin.ext h); omega)
      exact ⟨h1_2, Fin.ext (by
        have : (π 3).1 ≠ 1 := fun h => h3_ne1 (Fin.ext h)
        have : (π 3).1 ≠ 3 := fun h => h3_ne3 (Fin.ext h)
        have : (π 3).1 ≠ 2 := fun h => h13_ne (h1_2.trans (Fin.ext h).symm); omega)⟩
  have hq14 : ∀ j : Fin 4, (Q j).verts[qA0_14 j]'(hq0lt j) ∈ (C r14).verts ∧
      ∀ t (ht : t < qA0_14 j), (Q j).verts[t]'(by have := hq0lt j; omega) ∉ CI14.verts :=
    fun j => ⟨(hq14_props j).1, (hq14_props j).2.2.1⟩
  rcases hπ_opp with h02 | h02 | h13 | h13
  · rcases hπ_13 (Or.inl h02) with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact ⟨qA0_14, hq0lt, F0, F1, hq14, hF0p, hF1p, hF_disj, hF0CI, hF1CI,
        h02.1 ▸ hF0f, h02.2 ▸ hF0l, h1 ▸ hF1f, h3 ▸ hF1l⟩
    · exact ⟨qA0_14, hq0lt, F0, pathRev F1, hq14, hF0p, pathRev_isPathIn hF1p,
        fun v hv0 hv1 => hF_disj v hv0 ((pathRev_mem_verts v).mp hv1),
        hF0CI, fun v hv => hF1CI v ((pathRev_mem_verts v).mp hv),
        h02.1 ▸ hF0f, h02.2 ▸ hF0l,
        (pathRev_first hF1p.1).trans (h3 ▸ hF1l), (pathRev_last hF1p.1).trans (h1 ▸ hF1f)⟩
  · rcases hπ_13 (Or.inr h02) with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact ⟨qA0_14, hq0lt, pathRev F0, F1, hq14, pathRev_isPathIn hF0p, hF1p,
        fun v hv0 hv1 => hF_disj v ((pathRev_mem_verts v).mp hv0) hv1,
        fun v hv => hF0CI v ((pathRev_mem_verts v).mp hv), hF1CI,
        (pathRev_first hF0p.1).trans (h02.2 ▸ hF0l), (pathRev_last hF0p.1).trans (h02.1 ▸ hF0f),
        h1 ▸ hF1f, h3 ▸ hF1l⟩
    · exact ⟨qA0_14, hq0lt, pathRev F0, pathRev F1, hq14, pathRev_isPathIn hF0p, pathRev_isPathIn hF1p,
        fun v hv0 hv1 => hF_disj v ((pathRev_mem_verts v).mp hv0) ((pathRev_mem_verts v).mp hv1),
        fun v hv => hF0CI v ((pathRev_mem_verts v).mp hv), fun v hv => hF1CI v ((pathRev_mem_verts v).mp hv),
        (pathRev_first hF0p.1).trans (h02.2 ▸ hF0l), (pathRev_last hF0p.1).trans (h02.1 ▸ hF0f),
        (pathRev_first hF1p.1).trans (h3 ▸ hF1l), (pathRev_last hF1p.1).trans (h1 ▸ hF1f)⟩
  · rcases hπ_02 (Or.inl h13) with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact ⟨qA0_14, hq0lt, F1, F0, hq14, hF1p, hF0p, fun v hv1 hv0 => hF_disj v hv0 hv1,
        hF1CI, hF0CI, h1 ▸ hF1f, h3 ▸ hF1l, h13.1 ▸ hF0f, h13.2 ▸ hF0l⟩
    · exact ⟨qA0_14, hq0lt, pathRev F1, F0, hq14, pathRev_isPathIn hF1p, hF0p,
        fun v hv1 hv0 => hF_disj v hv0 ((pathRev_mem_verts v).mp hv1),
        fun v hv => hF1CI v ((pathRev_mem_verts v).mp hv), hF0CI,
        (pathRev_first hF1p.1).trans (h3 ▸ hF1l), (pathRev_last hF1p.1).trans (h1 ▸ hF1f),
        h13.1 ▸ hF0f, h13.2 ▸ hF0l⟩
  · rcases hπ_02 (Or.inr h13) with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact ⟨qA0_14, hq0lt, F1, pathRev F0, hq14, hF1p, pathRev_isPathIn hF0p,
        fun v hv1 hv0 => hF_disj v ((pathRev_mem_verts v).mp hv0) hv1,
        hF1CI, fun v hv => hF0CI v ((pathRev_mem_verts v).mp hv),
        h1 ▸ hF1f, h3 ▸ hF1l,
        (pathRev_first hF0p.1).trans (h13.2 ▸ hF0l), (pathRev_last hF0p.1).trans (h13.1 ▸ hF0f)⟩
    · exact ⟨qA0_14, hq0lt, pathRev F1, pathRev F0, hq14, pathRev_isPathIn hF1p, pathRev_isPathIn hF0p,
        fun v hv1 hv0 => hF_disj v ((pathRev_mem_verts v).mp hv0) ((pathRev_mem_verts v).mp hv1),
        fun v hv => hF1CI v ((pathRev_mem_verts v).mp hv), fun v hv => hF0CI v ((pathRev_mem_verts v).mp hv),
        (pathRev_first hF1p.1).trans (h3 ▸ hF1l), (pathRev_last hF1p.1).trans (h1 ▸ hF1f),
        (pathRev_first hF0p.1).trans (h13.2 ▸ hF0l), (pathRev_last hF0p.1).trans (h13.1 ▸ hF0f)⟩

end

end Wall

end MinorDecomp

module

public import MinorDecomp.Wall.FlatTransAlgoExtrema
public import MinorDecomp.Wall.GallaiJumps
import MinorDecomp.Wram.FastArithHook

/-!
# Meaning of the component attachment tables

The extension search for GSW Lemma 7.1 (arXiv:2504.02532v1) scans
attachments of components outside the terminal sets and the forest. This file
relates the four arrays to the attachments already scanned. An attachment is
stored as a triple `(component, column, terminal vertex)`. An empty component
has minimum equal to the column count and maximum zero. A nonempty component
stores its extreme columns and terminal witnesses. Consequently a wide pair
of extrema gives two genuine attachments in independent columns.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- Representation of the attachment triples already scanned. The minimum of an
empty component is the sentinel `cols`. A real minimum and maximum each have a
stored terminal witness, and enclose every recorded attachment column. -/
def FlatExtremaRep (slots cols : ℕ) (trace : Finset (ℕ × ℕ × ℕ))
    (low high lowSite highSite : List ℕ) : Prop :=
  low.length = slots ∧ high.length = slots ∧ lowSite.length = slots ∧ highSite.length = slots ∧
  ∀ c < slots,
    low.getD c 0 ≤ cols ∧ high.getD c 0 < cols ∧
    (low.getD c 0 = cols → high.getD c 0 = 0) ∧
    (∀ k v, (c, k, v) ∈ trace → low.getD c 0 ≤ k ∧ k ≤ high.getD c 0) ∧
    (low.getD c 0 < cols →
      (c, low.getD c 0, lowSite.getD c 0) ∈ trace ∧
      (c, high.getD c 0, highSite.getD c 0) ∈ trace)

/-- The initialized arrays represent the empty attachment trace. This also gives
an example for every positive column count and every component-table length. -/
theorem flatExtremaRep_initial (slots cols : ℕ) (hcols : 0 < cols) :
    FlatExtremaRep slots cols ∅ (List.replicate slots cols) (List.replicate slots 0)
      (List.replicate slots 0) (List.replicate slots 0) := by
  refine ⟨List.length_replicate, List.length_replicate, List.length_replicate,
    List.length_replicate, ?_⟩
  intro c hc
  have hget (value : ℕ) : (List.replicate slots value).getD c 0 = value := by
    rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_replicate]
  simp only [hget]
  refine ⟨le_rfl, hcols, fun _ => trivial, ?_, ?_⟩
  · intro k v h
    simp at h
  · intro h
    exact (Nat.lt_irrefl _ h).elim

private theorem getD_set_other (xs : List ℕ) {i j v : ℕ} (h : j ≠ i) :
    (xs.set i v).getD j 0 = xs.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm h, ↓reduceIte]

/-- Recording an attachment preserves the component table representation. -/
theorem flatExtremaRep_record {slots cols : ℕ} {trace : Finset (ℕ × ℕ × ℕ)}
    {low high lowSite highSite : List ℕ}
    (hrep : FlatExtremaRep slots cols trace low high lowSite highSite)
    {c k v : ℕ} (hc : c < slots) (hk : k < cols) :
    let s := flatAttachmentExtrema low high lowSite highSite c k v
    FlatExtremaRep slots cols (insert (c, k, v) trace) s.1 s.2.1 s.2.2.1 s.2.2.2 := by
  obtain ⟨hl, hh, hls, hhs, hrep⟩ := hrep
  have lens := flatAttachmentExtrema_lengths low high lowSite highSite c k v
  refine ⟨lens.1.trans hl, lens.2.1.trans hh, lens.2.2.1.trans hls,
    lens.2.2.2.trans hhs, ?_⟩
  intro d hd
  have old := hrep d hd
  by_cases heq : d = c
  · subst d
    have hcl : c < low.length := hl ▸ hc
    have hch : c < high.length := hh ▸ hc
    have hcls : c < lowSite.length := hls ▸ hc
    have hchs : c < highSite.length := hhs ▸ hc
    have get_self (xs : List ℕ) (hx : c < xs.length) (a : ℕ) :
        (xs.set c a).getD c 0 = a := by
      rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_set_self]
    dsimp only [flatAttachmentExtrema]
    split_ifs <;> try simp only [get_self low hcl, get_self high hch,
      get_self lowSite hcls, get_self highSite hchs]
    all_goals
      simp only [Finset.mem_insert]
      refine ⟨by wr_omega, by wr_omega, ?_, ?_, ?_⟩
      · intro h; wr_omega
      · intro a b hab
        rcases hab with hab | hab
        · cases hab; constructor <;> wr_omega
        · have bounds := old.2.2.2.1 a b hab
          constructor <;> wr_omega
      · intro h
        constructor
        all_goals first
          | exact Or.inl trivial
          | solve | exact Or.inr (old.2.2.2.2 (by wr_omega)).1
          | solve | exact Or.inr (old.2.2.2.2 (by wr_omega)).2
  · dsimp only [flatAttachmentExtrema]
    split_ifs <;> try simp only [getD_set_other _ heq]
    all_goals
      refine ⟨old.1, old.2.1, old.2.2.1, ?_, ?_⟩
      · intro a b hab
        rcases Finset.mem_insert.mp hab with hab | hab
        · have : d = c := congrArg Prod.fst hab
          exact (heq this).elim
        · exact old.2.2.2.1 a b hab
      · intro h
        exact ⟨Finset.mem_insert_of_mem (old.2.2.2.2 h).1,
          Finset.mem_insert_of_mem (old.2.2.2.2 h).2⟩

/-- The minimum table fits the wide-component scan whenever the column-count
sentinel and its successor fit in one word. -/
theorem flatExtremaRep_low_fit {slots cols bound : ℕ}
    {trace : Finset (ℕ × ℕ × ℕ)} {low high lowSite highSite : List ℕ}
    (hrep : FlatExtremaRep slots cols trace low high lowSite highSite)
    (hbound : cols + 1 < bound) : ∀ x ∈ low, x + 1 < bound := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hjs : j < slots := hrep.1 ▸ hj
  have h := (hrep.2.2.2.2 j hjs).1
  rw [List.getD_eq_getElem low 0 hj] at h
  wr_omega

/-- Two recorded independent columns force a wide component entry. -/
theorem flatExtremaRep_wide_of_independent {slots cols : ℕ}
    {trace : Finset (ℕ × ℕ × ℕ)} {low high lowSite highSite : List ℕ}
    (hrep : FlatExtremaRep slots cols trace low high lowSite highSite)
    {c : ℕ} (hc : c < slots) {lo hi : Fin cols} {u v : ℕ}
    (hlo : (c, lo.1, u) ∈ trace) (hhi : (c, hi.1, v) ∈ trace)
    (hind : SeqIndep lo hi) : low.getD c 0 + 1 < high.getD c 0 := by
  have h := hrep.2.2.2.2 c hc
  have hl := h.2.2.2.1 lo.1 u hlo
  have hh := h.2.2.2.1 hi.1 v hhi
  rcases hind with hind | hind <;> wr_omega

/-- Wide extrema certify two recorded attachments in independent columns.
The witnesses are the terminal vertices stored by the component scan. -/
theorem flatExtremaRep_wide {slots cols : ℕ} {trace : Finset (ℕ × ℕ × ℕ)}
    {low high lowSite highSite : List ℕ}
    (hrep : FlatExtremaRep slots cols trace low high lowSite highSite)
    {c : ℕ} (hc : c < slots) (hwide : low.getD c 0 + 1 < high.getD c 0) :
    ∃ lo hi : Fin cols, SeqIndep lo hi ∧
      (c, lo.1, lowSite.getD c 0) ∈ trace ∧ (c, hi.1, highSite.getD c 0) ∈ trace := by
  have h := hrep.2.2.2.2 c hc
  have hlo : low.getD c 0 < cols := by wr_omega
  obtain ⟨hlow, hhigh⟩ := h.2.2.2.2 hlo
  exact ⟨⟨low.getD c 0, hlo⟩, ⟨high.getD c 0, h.2.1⟩, Or.inl hwide, hlow, hhigh⟩

end

end MinorDecomp.Wall

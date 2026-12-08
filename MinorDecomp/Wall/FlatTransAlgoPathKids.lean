module

public import MinorDecomp.Wall.FlatTransAlgoForestAttach
import MinorDecomp.Wram.FastArithHook

/-!
# Child counters along an extension path

When a simple path is attached to the Gallai forest in GSW
Lemma 7.1, each path vertex receives at most one new child. This file proves
that later path vertices retain their old counters until their turn. It is
the loop invariant for recording an extension path in the forest arrays.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- Child counters after adding the first `j` directed edges of a path. -/
def flatPathKids (kids verts : List ℕ) : ℕ → List ℕ
  | 0 => kids
  | j + 1 =>
    let old := flatPathKids kids verts j
    let parent := verts.getD j 0
    old.set parent (old.getD parent 0 + 1)

/-- Recording path edges preserves the length of the child-count array. -/
theorem flatPathKids_length (kids verts : List ℕ) (j : ℕ) :
    (flatPathKids kids verts j).length = kids.length := by
  induction j with
  | zero => rfl
  | succ j ih => simpa only [flatPathKids, List.length_set] using ih

private theorem getD_set_other (xs : List ℕ) {i j v : ℕ} (h : j ≠ i) :
    (xs.set i v).getD j 0 = xs.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm h, ↓reduceIte]

/-- A later vertex of a simple path has not yet received its new child. -/
theorem flatPathKids_later {kids verts : List ℕ} (hnd : verts.Nodup)
    {i j : ℕ} (hji : j ≤ i) (hi : i < verts.length) :
    (flatPathKids kids verts j).getD (verts.getD i 0) 0 = kids.getD (verts.getD i 0) 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj : j < verts.length := by wr_omega
    have hne : verts.getD i 0 ≠ verts.getD j 0 := by
      rw [List.getD_eq_getElem verts 0 hi, List.getD_eq_getElem verts 0 hj]
      intro heq
      have := hnd.getElem_inj_iff.mp heq
      wr_omega
    rw [flatPathKids, getD_set_other _ hne]
    exact ih (by wr_omega)

/-- Before each extension edge, its parent still satisfies the initial counter
bound. In particular a bound of two permits the verified single-edge update. -/
theorem flatPathKids_parent_le {bound : ℕ} {kids verts : List ℕ} (hnd : verts.Nodup)
    (hsmall : ∀ v ∈ verts, kids.getD v 0 ≤ bound) {j : ℕ} (hj : j < verts.length) :
    (flatPathKids kids verts j).getD (verts.getD j 0) 0 ≤ bound := by
  rw [flatPathKids_later hnd le_rfl hj]
  apply hsmall
  rw [List.getD_eq_getElem verts 0 hj]
  exact List.getElem_mem hj

end

end MinorDecomp.Wall

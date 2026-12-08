module

public import MinorDecomp.Wall.FlatTransAlgoPathKids
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Recording a Gallai forest extension path

GSW Lemma 7.1 extends a subcubic forest by a simple path, directed
from its attachment to its new leaf. This procedure records each parent link
and increments that parent's child counter. A simple path uses every parent
at most once, so the counter bound needed by each call follows from the
initial counters. The input path and both forest arrays keep their lengths.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Parent links after recording the first `j` edges of the directed path. -/
def flatPathParents (parents verts : List ℕ) : ℕ → List ℕ
  | 0 => parents
  | j + 1 => (flatPathParents parents verts j).set
      (verts.getD (j + 1) 0) (verts.getD j 0)

/-- Recording path edges preserves the parent-array length. -/
theorem flatPathParents_length (parents verts : List ℕ) (j : ℕ) :
    (flatPathParents parents verts j).length = parents.length := by
  induction j with
  | zero => rfl
  | succ j ih => simpa only [flatPathParents, List.length_set] using ih

/-- Record the directed edges of a path in the forest arrays. -/
wram_def flatAttachPath (attachP : ℕ) (vp, len, fp, kp, n) {
  for j in 0 .. len - 1 {
    parent := mem[vp + j]
    child := mem[vp + j + 1]
    unused := attachP(fp, kp, n, child, parent)
    parent := 0
    child := 0
    unused := 0
  }
  return 0
}

/-- The path must be simple, all its vertices must index the forest arrays,
and its vertices initially have at most two children. Each new child count is
therefore at most three. The path itself is preserved. -/
def flatAttachPathSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (verts, parents, kids) args => ⨆ (vp : ℕ) (fp : ℕ) (kp : ℕ),
    ⌜args = [vp, verts.length, fp, kp, kids.length] ∧ verts.Nodup ∧
      (∀ v ∈ verts, v < kids.length ∧ kids.getD v 0 ≤ 2) ∧
      parents.length = kids.length ∧ 3 < 2 ^ w⌝ *
    Assn.list vp verts * Assn.list fp parents * Assn.list kp kids
  post := fun (verts, parents, kids) args ret => ⨆ (vp : ℕ) (fp : ℕ) (kp : ℕ),
    ⌜args = [vp, verts.length, fp, kp, kids.length] ∧ ret = 0⌝ *
    Assn.list vp verts * Assn.list fp (flatPathParents parents verts (verts.length - 1)) *
    Assn.list kp (flatPathKids kids verts (verts.length - 1))

/-- Recording an extension path costs at most `120 * verts.length + 40` steps. -/
theorem flatAttachPath_meets {w : ℕ} {p : Program} {f attachP : ℕ}
    (hproc : p.procs[f]? = some (flatAttachPath attachP))
    (hattach : Meets w p attachP ((flatForestAttachSpec w).withCost fun _ _ => 60)) :
    Meets w p f ((flatAttachPathSpec w).withCost fun x _ => 120 * x.1.length + 40) := by
  sep_enter ⟨verts, parents, kids⟩ with hnd hverts hparents hw
  have hsmall : ∀ v ∈ verts, kids.getD v 0 ≤ 2 := fun v hv => (hverts v hv).2
  sep_for fun j => ⟨[vp, verts.length, fp, kp, kids.length, j, 0, 0, 0],
    j ≤ verts.length - 1, 100 * ((verts.length - 1 : ℕ) - j) + 10,
    [Assn.list vp verts, Assn.list fp (flatPathParents parents verts j),
     Assn.list kp (flatPathKids kids verts j)]⟩
  · have hj : j < verts.length := by wr_omega
    have hnext : j + 1 < verts.length := by wr_omega
    have hg := List.getD_eq_getElem verts 0 hj
    have hgNext := List.getD_eq_getElem verts 0 hnext
    have hpv := hverts _ (List.getElem_mem hj)
    have hcv := hverts _ (List.getElem_mem hnext)
    have hcount := flatPathKids_parent_le hnd hsmall hj
    have hparLen := flatPathParents_length parents verts j
    have hkidsLen := flatPathKids_length kids verts j
    have heqLen : (flatPathParents parents verts j).length =
        (flatPathKids kids verts j).length := by rw [hparLen, hkidsLen, hparents]
    have hparent : verts[j] < (flatPathKids kids verts j).length := hkidsLen ▸ hpv.1
    have hchild : verts[j + 1] < (flatPathKids kids verts j).length := hkidsLen ▸ hcv.1
    rw [hg] at hcount
    sep_step
    sep_step
    sep_step from (flatPathParents parents verts j, flatPathKids kids verts j,
      verts[j + 1]'hnext, verts[j]'hj)
    simp only [flatPathParents, flatPathKids, hg, hgNext]
    sep_run
  · sep_run

/-- A uniform module records forest extension paths. -/
def flatAttachPathMod : Module String :=
  ⟨[("flat_attach_path", fun idx => flatAttachPath (idx "flat_forest_attach")),
    ("flat_forest_attach", fun _ => flatForestAttach)]⟩

/-- Every placing program implements the path recording procedure. -/
theorem flatAttachPathMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flatAttachPathMod.Placed p idx) :
    Meets w p (idx "flat_attach_path")
      ((flatAttachPathSpec w).withCost fun x _ => 120 * x.1.length + 40) := by
  apply flatAttachPath_meets
  · exact hp.get (n := "flat_attach_path")
      (b := fun idx => flatAttachPath (idx "flat_forest_attach")) (by first | mem_step | simp [flatAttachPathMod])
  · exact flatForestAttach_meets (hp.get (n := "flat_forest_attach")
      (b := fun _ => flatForestAttach) (by first | mem_step | simp [flatAttachPathMod]))

/-- Path recording has no random instructions and its procedure names are distinct. -/
theorem flatAttachPathMod_deterministic :
    flatAttachPathMod.NoRand ∧ flatAttachPathMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [flatAttachPathMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · simp [flatAttachPath, forRange, forUp, Stmt.NoRand]
    · exact flatForestAttach_noRand
  · decide

end

end MinorDecomp.Wall

module

public import MinorDecomp.Nest.Lemma102Contract
public import MinorDecomp.Nest.Lemma108ToDiskSplit
import WordRAM.Entry
import WordRAM.Sep.Bridge
import MinorDecomp.Wram.FastArithHook

/-!
# The split of Lemma 10.8 in the form the program of Lemma 10.2 reads

The entry `splitEntry` of `DiskSplitContract` certifies the full output `Lemma108Out` of Lemma 10.8
(`splitEntrySpec`). The program of Lemma 10.2 reads only the part that `DiskSplitHyp.split` gives,
`SplitOutput` (`splitOutSpec`). `Lemma108Out.toSplitOutput` keeps that part, as
`Lemma108Statement.toDiskSplitHyp` does, and `splitOutSpec_of_entry` turns a program that meets
`splitEntrySpec` into one that meets `splitOutSpec`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

@[expose] public section

/-- The part of the output of Lemma 10.8 that the program of Lemma 10.2 reads: the deletions, the
children, the disk, the child cylinders, the boundary maps and the child witnesses
(`Lemma108Out.childWitness`). -/
def Lemma108Out.toSplitOutput {p B x : ℕ} {S : Society} {t : ℕ} {cyl : BankedCylinder S t}
    {ht2 : 2 ≤ t} {hx1 : 1 ≤ x} {u : ℕ} {π : Equiv.Perm (Fin u)} {M : ℕ}
    (out : Lemma108Out B x cyl ht2 hx1 π M) (hS : S.sites.Nodup) (hx2 : 2 ≤ x) :
    SplitOutput p B x M cyl ht2 hx1 where
  Z_del := out.Z
  S₁ := out.Sc 0
  S₂ := out.Sc 1
  V₁ := out.V 0
  E₁ := out.E 0
  V₂ := out.V 1
  E₂ := out.E 1
  Ω₁ := out.Ω 0
  Ω₂ := out.Ω 1
  emb₁ := out.emb 0
  emb₂ := out.emb 1
  D := out.disk
  cyl₁ := out.cylc 0
  cyl₂ := out.cylc 1
  hZdel_card := out.Z_card
  hZdel_ok := out.Z_nonsociety
  hS₁ := out.valid 0
  hS₂ := out.valid 1
  redMap₁ := out.rMap 0
  blueMap₁ := out.bMap 0
  redMap₂ := out.rMap 1
  blueMap₂ := out.bMap 1
  hr1_inj := out.rMap_injective 0
  hb1_inj := out.bMap_injective 0
  hr2_inj := out.rMap_injective 1
  hb2_inj := out.bMap_injective 1
  hw1 := out.childWitness hS hx2 0 ht2 hx1
  hw2 := out.childWitness hS hx2 1 ht2 hx1

/-- **A program that meets `splitEntrySpec` meets `splitOutSpec`.** The pre is the same. In the
post, the output of Lemma 10.8 gives a `SplitOutput` (`Lemma108Out.toSplitOutput`), which needs that
the society vertices of the society are distinct (from the valid society of the pre) and that
`x ≥ 2` (from `m ≤ x` and `m ≥ 128`). -/
theorem splitOutSpec_of_entry {w : ℕ} {prog : Program} {f : ℕ} {m : ℕ → ℕ → ℕ}
    {T_split : ℕ × ℕ × ℕ → ℕ → ℕ}
    {StateRep : ℕ → ℕ → ∀ (t : ℕ) (S : Society), BankedCylinder S t → List ℕ → Prop}
    {GlueRep : ∀ (S S₁ S₂ : Society) (Z_del : Finset ℕ)
      {V₁ E₁ V₂ E₂ : Set ℕ} {Ω₁ Ω₂ : List ℕ},
      SocietyEmbed S₁ S.graph V₁ E₁ Ω₁ → SocietyEmbed S₂ S.graph V₂ E₂ Ω₂ →
      TwoHoleDisk S.graph
        {v | v < S.graph.n ∧ v ∉ Z_del}
        {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
          (S.graph.edge ⟨j, h⟩).1 ∉ Z_del ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z_del}
        S.sites V₁ E₁ Ω₁ V₂ E₂ Ω₂ → List ℕ → Prop}
    (hm_ge : ∀ p B, 5 ≤ p → 2 ≤ B → 128 ≤ m p B)
    (h : Meets w prog f (splitEntrySpec w m T_split StateRep GlueRep)) :
    Meets w prog f (splitOutSpec w m T_split StateRep GlueRep) := by
  refine Meets.weaken h fun idx args _ hh c _ hpre => ⟨idx, hpre, fun v => ?_⟩
  have hfacts : idx.S.IsValid ∧ 2 ≤ idx.x := by
    simp only [splitOutSpec, Assn.iSup_apply, mul_assoc, Assn.pure_mul_apply] at hpre
    obtain ⟨_, _, _, ⟨_, hp5, hB, _, hmx, _, hSv, _⟩, _⟩ := hpre
    exact ⟨hSv, le_trans (by wr_omega) (le_trans (hm_ge _ _ hp5 hB) hmx)⟩
  obtain ⟨hSv, hx2⟩ := hfacts
  refine le_trans ?_ (Assn.le_mul_gc _)
  simp only [splitEntrySpec, splitOutSpec]
  refine iSup_le fun stPtr => iSup_le fun txPtr => iSup_le fun hp => iSup_le fun st1Enc =>
    iSup_le fun st2Enc => iSup_le fun glueEnc => iSup_le fun ht2 => iSup_le fun hx1 =>
    iSup_le fun π => iSup_le fun out => ?_
  refine Assn.le_iSup_of stPtr (Assn.le_iSup_of txPtr (Assn.le_iSup_of hp
    (Assn.le_iSup_of st1Enc (Assn.le_iSup_of st2Enc (Assn.le_iSup_of glueEnc
    (Assn.le_iSup_of ht2 (Assn.le_iSup_of hx1
    (Assn.le_iSup_of (out.toSplitOutput (p := idx.p) hSv.2.1 hx2) ?_))))))))
  gcongr
  rintro h' c' ⟨⟨hargs, h1, h2, -, h3, h4, h5⟩, h0⟩
  exact ⟨⟨hargs, h1, h2, h3, h4, h5⟩, h0⟩

end

end MinorDecomp

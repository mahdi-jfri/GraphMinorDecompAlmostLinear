module

public import MinorDecomp.Nest.L107ChildMainFacts
import MinorDecomp.Wram.FastArithHook

/-!
# Facts for the pack of the ten parts

The children step writes its answer `encParts (x.ansParts c0 c1)`: a header of twelve words,
then the ten parts. The filled host is written first, right after the header. The other nine
parts are then copied one after the other into a list of zeros after the host, and the header
is written last. Here are the facts that this needs: the places of the four lists in the words
of an opening (`l107RegionWords_slice_v` and the next three), the first copy into a list of zeros
(`l107cm_copy_first`), the header (`l107PackHdr`), and the join of the header, the host and the
nine parts into the answer (`l107cm_pack_join`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

public section

/-- The vertices of the vortex cell, inside the words of an opening. -/
theorem l107RegionWords_slice_v (c : ℕ) (vL eL re cy : List ℕ) :
    ((l107RegionWords c vL eL re cy).drop 8).take vL.length = vL := by
  simp [l107RegionWords]

/-- The edges of the vortex cell, inside the words of an opening. -/
theorem l107RegionWords_slice_e (c : ℕ) (vL eL re cy : List ℕ) :
    ((l107RegionWords c vL eL re cy).drop (8 + vL.length)).take eL.length = eL := by
  unfold l107RegionWords
  rw [List.append_assoc _ re cy, List.append_assoc _ eL (re ++ cy), List.drop_left',
    List.take_left']
  all_goals (simp; try wr_omega)

/-- The ends of the gap radial paths, inside the words of an opening. -/
theorem l107RegionWords_slice_re (c : ℕ) (vL eL re cy : List ℕ) :
    ((l107RegionWords c vL eL re cy).drop (8 + vL.length + eL.length)).take re.length = re := by
  unfold l107RegionWords
  rw [List.append_assoc _ re cy, List.drop_left', List.take_left']
  all_goals (simp; try wr_omega)

/-- The child cylinder, inside the words of an opening. -/
theorem l107RegionWords_slice_cy (c : ℕ) (vL eL re cy : List ℕ) :
    ((l107RegionWords c vL eL re cy).drop (8 + vL.length + eL.length + re.length)).take
      cy.length = cy := by
  unfold l107RegionWords
  rw [List.drop_left']
  all_goals (simp; try wr_omega)

/-- Copying a slice to the start of a list of zeros. -/
theorem l107cm_copy_first (A : List ℕ) (i m r : ℕ) :
    (List.replicate r 0).take 0 ++ ((A.drop i).take m ++ (List.replicate r 0).drop (0 + m)) =
      (A.drop i).take m ++ List.replicate (r - m) 0 := by
  simp [List.drop_replicate]

/-- The header of the answer: the number of parts, then where each of the ten parts starts and
where the last one ends, for the lengths `lB` of the filled host, `2` of the holes, and `la`, …,
`lh` of the other eight parts. -/
@[expose] def l107PackHdr (lB la lb lc ld le lf lg lh : ℕ) : List ℕ :=
  [10, 12, 12 + lB, 12 + lB + 2, 12 + lB + 2 + la, 12 + lB + 2 + la + lb,
    12 + lB + 2 + la + lb + lc, 12 + lB + 2 + la + lb + lc + ld,
    12 + lB + 2 + la + lb + lc + ld + le, 12 + lB + 2 + la + lb + lc + ld + le + lf,
    12 + lB + 2 + la + lb + lc + ld + le + lf + lg,
    12 + lB + 2 + la + lb + lc + ld + le + lf + lg + lh]

/-- The header, the host and the nine other parts, written one after the other, are the words of
the ten parts, followed by free memory. -/
theorem l107cm_pack_join (q r : ℕ) (B H a b c d e f g h : List ℕ) (hH : H.length = 2) :
    Assn.list q (l107PackHdr B.length a.length b.length c.length d.length e.length f.length
        g.length h.length) * Assn.list (q + 12) B *
        Assn.list (q + 12 + B.length) (H ++ a ++ b ++ c ++ d ++ e ++ f ++ g ++ h ++
          List.replicate r 0) =
      Assn.list q (encParts [B, H, a, b, c, d, e, f, g, h]) *
        Assn.free (q + (encParts [B, H, a, b, c, d, e, f, g, h]).length) r := by
  have he : encParts [B, H, a, b, c, d, e, f, g, h] =
      l107PackHdr B.length a.length b.length c.length d.length e.length f.length g.length
        h.length ++ B ++ (H ++ a ++ b ++ c ++ d ++ e ++ f ++ g ++ h) := by
    simp only [encParts, partStarts, l107PackHdr, hH, List.length_cons, List.length_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append, List.nil_append,
      List.append_assoc]
  have h12 : (l107PackHdr B.length a.length b.length c.length d.length e.length f.length
      g.length h.length).length = 12 := rfl
  rw [he]
  generalize H ++ a ++ b ++ c ++ d ++ e ++ f ++ g ++ h = P
  rw [Assn.list_append q (_ ++ B) P, Assn.list_append q _ B, Assn.list_append _ P,
    show Assn.free _ r = Assn.list _ (List.replicate r 0) from rfl]
  simp only [List.length_append, h12, mul_assoc, Nat.add_assoc]

end

end MinorDecomp

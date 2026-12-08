module

public import MinorDecomp.Nest.Lemma107LetterHandleInput
import MinorDecomp.Nest.LetterHandleRaysJoin
import MinorDecomp.Nest.LetterRaysSideCommon
import MinorDecomp.Wram.FastArithHook

/-!
# The gap radial paths of a handle band (Lemma 10.7)

Formalizes `letterHandleRays : LetterHandleRaysStatement` for a handle band in Lemma 10.7
(`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026), delegating the
common 1-opening assembly to `letter_rays_assemble` in `LetterRaysSideCommon.lean`.
-/

namespace MinorDecomp

public section

/-- **The gap radial paths of a handle band** (Lemma 10.7). -/
theorem letterHandleRays : LetterHandleRaysStatement :=
  fun {_ _} T hR arcChoice {_ _ _ _} hn _ {_} hN hc_room {_} P _ nG gap _ {_}
    _ _ _ su ch X sph hsM _ hsft hscs _ hD hports Z hZ hM_out_node =>
  letter_rays_assemble (T := T) (hR := hR) (arcChoice := arcChoice) (hN := hN) hn hc_room P
    .handle nG gap sph Z ⟨0, by decide⟩ su.cyc.fg su.cyc.hfg
    (HandleRays.cut_opening su sph hports)
    (HandleRays.contacts su sph hD)
    (HandleRays.ray_off su Z hZ)
    (fun k _ hj hjD hjN => HandleRays.ray_cells su ch X sph hsM hsft hscs hD k hj hjD hjN)
    (fun k _ hj hjD => HandleRays.ray_orth su sph hD k hj hjD)
    (HandleRays.exists_sph_node_on_top su ch X sph hsM hsft hscs hD hports)
    (fun k j hj hjD =>
      (HandleRays.sph_node_iff_out su ch X sph hsM hsft hscs hD k hj hjD).trans <| by
        have hfg := su.cyc.hfg k
        have hj_lt : j < (P (gap ⟨0, by decide⟩ k)).verts.length := lt_of_le_of_lt hj hfg
        rw [List.getD_eq_getElem _ _ hj_lt]
        exact hM_out_node _ ((su.cyc.hG_trim k).2.2.2.1.2.2.2.1 _
          ((Path.mem_subpath_verts_iff (Nat.zero_le _) hfg _).mpr ⟨j, Nat.zero_le _, hj, hj_lt, rfl⟩)))
    (HandleRays.gap_order su sph hD)
    (fun k _ hj hjD => HandleRays.leg_outside su sph hD k hj hjD)

end

end MinorDecomp

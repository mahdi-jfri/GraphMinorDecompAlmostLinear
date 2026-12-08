module

public import MinorDecomp.Nest.Lemma107LetterInput
import MinorDecomp.Nest.LetterCrossInputGraph
import MinorDecomp.Wram.FastArithHook

/-!
# The host input of a crosscap band

Proves `LetterCrossInputStatement` (Lemma 10.7, `lem:band-step`) of M. Hajiaghayi and M.
JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026): given
a crosscap band restriction `su`, its chords `ch`, the cycle `X` of its four pieces, and a traced
sphere `sph` on the child sphere of `X` whose top closed inside misses the society vertices of `S`,
we construct the `LetterCrossHostInput`, enclose `(su.Vout, su.Eout)` inside `T.ringInner` at cycle
`g + 2`, and show that the middle paths `3n + 4, …, 4n + 3` miss `su.Vout`.
-/

namespace MinorDecomp

open CrossInput

/-- **The input of the host of a crosscap band** (Lemma 10.7). Given a crosscap band setup `su`, its
four chords `ch`, the cycle `X` of its four pieces, and a traced sphere `sph` on the child sphere of
`X` whose top closed inside misses the society vertices of `S`, this produces:
* a `LetterCrossHostInput` for `su.Zs`, `su.Vout`, `su.Eout`, and `sph`;
* enclosure of `(su.Vout, su.Eout)` in `T.ringInner` at cycle `c + L + 3`;
* avoidance of `su.Vout` by the middle paths `3n + 4, …, 4n + 3`. -/
public theorem letterCrossInput : LetterCrossInputStatement := by
  unfold LetterCrossInputStatement
  intro S R T hR arcChoice s p n c hn hs C hN hc_room mP g1 g2 P_paths radX₀ radY₀ radG1 radG2
    su ch X sph hsM hsfo hsft hscs hsrefs hD hports hsites
  refine ⟨⟨{
    Ma := Ma su
    fa := su.fa
    fsite := letterOuter su.ext.rc su.msA
    Ωa := su.Ωc
    fa_simple := fa_simple su
    fa_labs := su.hole_labs
    fsite_sites := (letterAnnulus_props su.ext.rc su.msA).2.2.2.2.2.2.1
    fa_fsite := fa_fsite su
    Ma_off := Ma_off su
    Mr := Mr su
    fr := su.fr
    Ωr := su.Λ
    fr_simple := (letterRect_props su.ext.rc su.prep.rect su.msR).2.2.2.2.1
    fr_labs := su.cap_labs
    Mr_off := Mr_off su
    x1 := su.x1'
    xR := su.xR'
    y1 := su.y1'
    yR := su.yR'
    inX := su.inX'
    inY := su.inY'
    inR := su.Rs
    inL := su.Ls
    G1 := su.prep.inG1
    G2 := su.prep.inG2
    shift := 0
    Ωa_eq := Ωa_eq su
    Ωr_eq := su.Λ_eq
    Ωa_nd := su.Ωc_nodup
    Ωr_nd := su.Λ_nodup
    shared := shared su
    shared_edges := shared_edges su
    W1 := ch.W1
    S1 := ch.S1
    W2 := ch.W2
    S2 := ch.S2
    W1_cells := ch.W1_cells
    S1_cells := ch.S1_cells
    W2_cells := ch.W2_cells
    S2_cells := ch.S2_cells
    W1_ends := W1_ends su ch
    S1_ends := S1_ends su ch
    W2_ends := W2_ends su ch
    S2_ends := S2_ends su ch
    order_X := order_X su ch
    order_Y := order_Y su ch
    W_disj := W_disj su ch
    S_disj := S_disj su ch
    far_W1 := far_W1 su ch
    far_W2 := far_W2 su ch
    X := X.toChordRing
    X_Ms := rfl
    X_Ω := rfl
    X_f := HEq.rfl
    X_ch := HEq.rfl
    X_cs := rfl
    X_refs := HEq.rfl
    sph_M := hsM
    sph_fo := hsfo
    sph_ft := hsft
    sph_cells := hscs
    sph_refs := hsrefs
    ft_labs := ft_labs su ch X sph hsM hsft hscs
    ft_top := ft_top su ch sph hD
    ports_src := ports_src su sph hports
    ports_top := ports_top su sph hD hports
    src_Z := src_Z su
    src_Eout := src_Eout su
    Vout_src := Vout_src su sph hports
    Vout_sph := Vout_sph su ch X sph hsM hsft hscs hports
    cover_V := cover_V su
    cover_E := cover_E su
    sites_out := fun v hv => ⟨sites_not_Vout su v hv, hsites v hv⟩ }⟩,
    enclose_out su, mid_rails_not_Vout su⟩

end MinorDecomp

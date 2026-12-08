module

public import MinorDecomp.Nest.Lemma107LetterHandleInput
import MinorDecomp.Nest.LetterHandleInputGraph
import MinorDecomp.Wram.FastArithHook

/-!
# The host input of a handle band

Proves `LetterHandleInputStatement` (Lemma 10.7, `lem:band-step`) of M. Hajiaghayi and M.
JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026): given
a handle band restriction `su`, its eight chords `ch`, the cycle `X` of its eight pieces, and a
traced sphere `sph` on the child sphere of `X` whose top closed inside misses the society vertices
of `S`, we construct the `LetterHandleHostInput`, enclose `(su.Vout, su.Eout)` inside `T.ringInner`
at cycle `g + 2`, and show that the middle paths `3n + 4, …, 4n + 3` of both families miss
`su.Vout`.
-/

namespace MinorDecomp

open HandleInput

/-- **The input of the host of a handle band** (Lemma 10.7). Given a handle band setup `su`, its
eight chords `ch`, the cycle `X` of its eight pieces, and a traced sphere `sph` on the child sphere
of `X` whose top closed inside misses the society vertices of `S`, this produces:
* a `LetterHandleHostInput` for `su.Zs`, `su.Vout`, `su.Eout`, and `sph`;
* enclosure of `(su.Vout, su.Eout)` in `T.ringInner` at cycle `c + L + 3`;
* avoidance of `su.Vout` by the middle paths `3n + 4, …, 4n + 3` of both families. -/
public theorem letterHandleInput : LetterHandleInputStatement := by
  unfold LetterHandleInputStatement
  intro S R T hR arcChoice s p n c hn hs C hN hc_room mP g P_paths radX₀ radY₀ radG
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
    MA := MR su 0
    fA := su.fr 0
    ΩA := su.Λ 0
    fA_simple := (letterRect_props su.ext.rc (su.prep.rect 0) (su.msR 0)).2.2.2.2.1
    fA_labs := su.cap_labs 0
    MA_off := MR_off su 0
    MB := MR su 1
    fB := su.fr 1
    ΩB := su.Λ 1
    fB_simple := (letterRect_props su.ext.rc (su.prep.rect 1) (su.msR 1)).2.2.2.2.1
    fB_labs := su.cap_labs 1
    MB_off := MR_off su 1
    x1A := su.x1' 0
    xRA := su.xR' 0
    y1A := su.y1' 0
    yRA := su.yR' 0
    x1B := su.x1' 1
    xRB := su.xR' 1
    y1B := su.y1' 1
    yRB := su.yR' 1
    inXA := su.inX' 0
    inYA := su.inY' 0
    inRA := su.Rs 0
    inLA := su.Ls 0
    inXB := su.inX' 1
    inYB := su.inY' 1
    inRB := su.Rs 1
    inLB := su.Ls 1
    G1 := su.prep.inG1
    G2 := su.prep.inG2
    G3 := su.prep.inG3
    G4 := su.prep.inG4
    shift := 0
    Ωa_eq := Ωa_eq su
    ΩA_eq := ΩR_eq su 0
    ΩB_eq := ΩR_eq su 1
    Ωa_nd := su.Ωc_nodup
    ΩA_nd := su.Λ_nodup 0
    ΩB_nd := su.Λ_nodup 1
    shared_A := shared_R su 0
    shared_B := shared_R su 1
    shared_AB := shared_AB su
    shared_edges := shared_edges su
    shared_edges_AB := shared_edges_AB su
    W1 := ch.W1
    W2 := ch.W2
    W3 := ch.W3
    W4 := ch.W4
    SA1 := ch.S1 0
    SA2 := ch.S2 0
    SB1 := ch.S1 1
    SB2 := ch.S2 1
    W_cells := ⟨ch.W1_cells, ch.W2_cells, ch.W3_cells, ch.W4_cells⟩
    S_cells := ⟨ch.S1_cells 0, ch.S2_cells 0, ch.S1_cells 1, ch.S2_cells 1⟩
    W1_ends := W1_ends su ch
    W2_ends := W2_ends su ch
    W3_ends := W3_ends su ch
    W4_ends := W4_ends su ch
    SA1_ends := S1_ends su ch 0
    SA2_ends := S2_ends su ch 0
    SB1_ends := S1_ends su ch 1
    SB2_ends := S2_ends su ch 1
    order_XA := order_XA su ch
    order_XB := order_XB su ch
    order_YA := order_YA su ch
    order_YB := order_YB su ch
    W_disj := W_disj su ch
    SA_disj := S_disj su ch 0
    SB_disj := S_disj su ch 1
    far_W1 := far_W1 su ch
    far_W2 := far_W2 su ch
    far_W3 := far_W3 su ch
    far_W4 := far_W4 su ch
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
